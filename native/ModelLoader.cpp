// ============================================================
// ModelLoader.cpp
// 用 UE 4.26 自带的 Autodesk FBX SDK 2020.1.1 加载 FBX
// 导出纯 C 接口，供 C# P/Invoke 调用
// ============================================================
#define _CRT_SECURE_NO_WARNINGS
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <math.h>

#include <fbxsdk.h>

#define ML_API extern "C" __declspec(dllexport)

#pragma pack(push, 4)

typedef struct {
    float px, py, pz;
    float nx, ny, nz;
    float u, v;
} MLVertex;

typedef struct {
    float diffuse[4];
    float specular[4];
    float ambient[4];
    float shininess;
    int   hasTexture;
} MLMaterial;

typedef struct {
    uint32_t startIndex;
    uint32_t indexCount;
    uint32_t materialIndex;
} MLSubMesh;

typedef struct {
    MLVertex*   vertices;
    uint32_t    vertexCount;
    uint32_t*   indices;
    uint32_t    indexCount;
    MLSubMesh*  subMeshes;
    uint32_t    subMeshCount;
    MLMaterial* materials;
    uint32_t    materialCount;
    char**      texturePaths;
    float       bboxMin[3];
    float       bboxMax[3];
} MLModel;

#pragma pack(pop)

static char g_error[2048] = { 0 };

ML_API const char* ML_GetLastError(void) { return g_error; }

ML_API void ML_FreeModel(MLModel* m) {
    if (!m) return;
    if (m->texturePaths) {
        for (uint32_t i = 0; i < m->materialCount; i++)
            if (m->texturePaths[i]) free(m->texturePaths[i]);
        free(m->texturePaths);
    }
    free(m->vertices);
    free(m->indices);
    free(m->subMeshes);
    free(m->materials);
    free(m);
}

static char* ml_strdup(const char* s) {
    if (!s) return NULL;
    size_t n = strlen(s) + 1;
    char* d = (char*)malloc(n);
    if (d) memcpy(d, s, n);
    return d;
}

// FBX 右手系 → D3D 左手系：X 不变，Y 不变，Z 取反
static void ml_convert_pos(const FbxVector4& in, float out[3]) {
    out[0] = (float)in[0];
    out[1] = (float)in[1];
    out[2] = -(float)in[2];
}

// 从贴图路径里抠出文件名
static void ml_clean_tex_name(const char* raw, char* out, size_t outSize) {
    if (!raw || !*raw) { out[0] = 0; return; }
    const char* p = strrchr(raw, '/');
    if (!p) p = strrchr(raw, '\\');
    if (p) p++; else p = raw;
    while (*p == '"' || *p == ' ') p++;
    size_t len = strlen(p);
    while (len > 0 && (p[len - 1] == '"' || p[len - 1] == ' ')) len--;
    if (len >= outSize) len = outSize - 1;
    memcpy(out, p, len);
    out[len] = 0;
}

// 递归统计 mesh 里的三角形数、子网格数
static void ml_count_mesh(FbxNode* node, uint32_t* totalVerts, uint32_t* totalIndices,
                          uint32_t* totalSubs) {
    if (!node) return;
    FbxMesh* mesh = node->GetMesh();
    if (mesh) {
        int polyCount = mesh->GetPolygonCount();
        for (int pi = 0; pi < polyCount; pi++) {
            int vCount = mesh->GetPolygonSize(pi);
            if (vCount >= 3) {
                *totalVerts += vCount;
                *totalIndices += vCount;
                *totalSubs += 1;
            }
        }
    }
    for (int i = 0; i < node->GetChildCount(); i++)
        ml_count_mesh(node->GetChild(i), totalVerts, totalIndices, totalSubs);
}

static void ml_process_mesh(FbxNode* node, FbxScene* scene,
                            MLModel* model, float bmin[3], float bmax[3]) {
    if (!node) return;

    FbxMesh* mesh = node->GetMesh();
    if (mesh) {
        FbxAMatrix globalTransform = scene->GetEvaluator()->GetNodeGlobalTransform(node);

        FbxGeometryElementNormal* normElem = mesh->GetElementNormal();
        bool hasNormals = normElem != NULL;
        FbxGeometryElementNormal::EMappingMode normMapMode =
            hasNormals ? normElem->GetMappingMode() : FbxGeometryElementNormal::eByControlPoint;
        FbxGeometryElementNormal::EReferenceMode normRefMode =
            hasNormals ? normElem->GetReferenceMode() : FbxGeometryElementNormal::eDirect;

        FbxGeometryElementUV* uvElem = mesh->GetElementUV();
        bool hasUV = uvElem != NULL;
        FbxGeometryElementUV::EMappingMode uvMapMode =
            hasUV ? uvElem->GetMappingMode() : FbxGeometryElementUV::eByControlPoint;
        FbxGeometryElementUV::EReferenceMode uvRefMode =
            hasUV ? uvElem->GetReferenceMode() : FbxGeometryElementUV::eDirect;

        int polyCount = mesh->GetPolygonCount();

        for (int pi = 0; pi < polyCount; pi++) {
            int vCount = mesh->GetPolygonSize(pi);
            if (vCount < 3) continue;

            MLSubMesh sub;
            sub.startIndex = model->indexCount;
            sub.indexCount = 0;
            sub.materialIndex = 0;

            int matIdx = 0;
            FbxLayerElementMaterial* matElem = mesh->GetElementMaterial();
            if (matElem && matElem->GetMappingMode() == FbxLayerElementMaterial::eByPolygon) {
                if (matElem->GetIndexArray().GetCount() > pi)
                    matIdx = matElem->GetIndexArray().GetAt(pi);
            }
            sub.materialIndex = (uint32_t)matIdx;

            for (int tri = 0; tri < vCount - 2; tri++) {
                int idx[3] = { 0, tri + 1, tri + 2 };
                for (int k = 0; k < 3; k++) {
                    int ctrlIdx = mesh->GetPolygonVertex(pi, idx[k]);

                    // 位置
                    FbxVector4 pos = globalTransform.MultT(mesh->GetControlPointAt(ctrlIdx));
                    float fpos[3];
                    ml_convert_pos(pos, fpos);

                    // 法线
                    float fnorm[3] = { 0.0f, 1.0f, 0.0f };
                    if (hasNormals) {
                        FbxVector4 n;
                        int vi = pi * vCount + idx[k];
                        if (normMapMode == FbxGeometryElementNormal::eByPolygonVertex) {
                            int di = (normRefMode == FbxGeometryElementNormal::eDirect)
                                ? vi : normElem->GetIndexArray().GetAt(vi);
                            n = normElem->GetDirectArray().GetAt(di);
                        } else {
                            int di = (normRefMode == FbxGeometryElementNormal::eDirect)
                                ? ctrlIdx : normElem->GetIndexArray().GetAt(ctrlIdx);
                            n = normElem->GetDirectArray().GetAt(di);
                        }
                        FbxVector4 nWorld = globalTransform.MultT(FbxVector4(n[0], n[1], n[2], 0));
                        float fn[3];
                        ml_convert_pos(nWorld, fn);
                        float len = sqrtf(fn[0] * fn[0] + fn[1] * fn[1] + fn[2] * fn[2]);
                        if (len > 1e-8f) {
                            fnorm[0] = fn[0] / len;
                            fnorm[1] = fn[1] / len;
                            fnorm[2] = fn[2] / len;
                        }
                    }

                    // UV
                    float fu = 0.0f, fv = 0.0f;
                    if (hasUV) {
                        FbxVector2 uv;
                        int vi = pi * vCount + idx[k];
                        if (uvMapMode == FbxGeometryElementUV::eByPolygonVertex) {
                            int di = (uvRefMode == FbxGeometryElementUV::eDirect)
                                ? vi : uvElem->GetIndexArray().GetAt(vi);
                            uv = uvElem->GetDirectArray().GetAt(di);
                        } else {
                            int di = (uvRefMode == FbxGeometryElementUV::eDirect)
                                ? ctrlIdx : uvElem->GetIndexArray().GetAt(ctrlIdx);
                            uv = uvElem->GetDirectArray().GetAt(di);
                        }
                        fu = (float)uv[0];
                        fv = 1.0f - (float)uv[1];   // V 翻转
                    }

                    uint32_t newIdx = model->vertexCount++;
                    if (newIdx >= 0) {
                        MLVertex* v = &model->vertices[newIdx];
                        v->px = fpos[0]; v->py = fpos[1]; v->pz = fpos[2];
                        v->nx = fnorm[0]; v->ny = fnorm[1]; v->nz = fnorm[2];
                        v->u = fu; v->v = fv;

                        if (fpos[0] < bmin[0]) bmin[0] = fpos[0];
                        if (fpos[1] < bmin[1]) bmin[1] = fpos[1];
                        if (fpos[2] < bmin[2]) bmin[2] = fpos[2];
                        if (fpos[0] > bmax[0]) bmax[0] = fpos[0];
                        if (fpos[1] > bmax[1]) bmax[1] = fpos[1];
                        if (fpos[2] > bmax[2]) bmax[2] = fpos[2];

                        model->indices[model->indexCount++] = newIdx;
                    }
                }
            }
            sub.indexCount = model->indexCount - sub.startIndex;
            model->subMeshes[model->subMeshCount++] = sub;
        }
    }

    for (int i = 0; i < node->GetChildCount(); i++)
        ml_process_mesh(node->GetChild(i), scene, model, bmin, bmax);
}

ML_API int ML_LoadFBX(const char* path, MLModel** outModel) {
    if (!path || !outModel) {
        snprintf(g_error, sizeof(g_error), "Invalid arguments");
        return -1;
    }
    *outModel = NULL;
    g_error[0] = 0;

    FbxManager* manager = FbxManager::Create();
    if (!manager) {
        snprintf(g_error, sizeof(g_error), "FbxManager::Create failed");
        return -2;
    }

    FbxIOSettings* ios = FbxIOSettings::Create(manager, IOSROOT);
    manager->SetIOSettings(ios);

    FbxImporter* importer = FbxImporter::Create(manager, "");
    if (!importer->Initialize(path, -1, manager->GetIOSettings())) {
        snprintf(g_error, sizeof(g_error), "Initialize failed: %s",
                 importer->GetStatus().GetErrorString());
        importer->Destroy();
        manager->Destroy();
        return -3;
    }

    FbxScene* scene = FbxScene::Create(manager, "Scene");
    if (!importer->Import(scene)) {
        snprintf(g_error, sizeof(g_error), "Import failed: %s",
                 importer->GetStatus().GetErrorString());
        scene->Destroy();
        importer->Destroy();
        manager->Destroy();
        return -4;
    }
    importer->Destroy();

    // 三角化
    FbxGeometryConverter converter(manager);
    converter.Triangulate(scene, true);

    uint32_t totalVerts = 0, totalIndices = 0, totalSubs = 0;
    ml_count_mesh(scene->GetRootNode(), &totalVerts, &totalIndices, &totalSubs);

    if (totalVerts == 0) {
        snprintf(g_error, sizeof(g_error), "no triangles found");
        scene->Destroy();
        manager->Destroy();
        return -5;
    }

    MLModel* model = (MLModel*)calloc(1, sizeof(MLModel));
    model->vertices = (MLVertex*)calloc(totalVerts + 16, sizeof(MLVertex));
    model->indices = (uint32_t*)calloc(totalIndices + 16, sizeof(uint32_t));
    model->subMeshes = (MLSubMesh*)calloc(totalSubs + 16, sizeof(MLSubMesh));

    int matCount = scene->GetMaterialCount();
    model->materialCount = (uint32_t)matCount + 1;
    model->materials = (MLMaterial*)calloc(model->materialCount, sizeof(MLMaterial));
    model->texturePaths = (char**)calloc(model->materialCount, sizeof(char*));

    if (!model->vertices || !model->indices || !model->subMeshes ||
        !model->materials || !model->texturePaths) {
        ML_FreeModel(model);
        scene->Destroy();
        manager->Destroy();
        snprintf(g_error, sizeof(g_error), "oom");
        return -6;
    }

    // 材质
    for (int i = 0; i < matCount; i++) {
        FbxSurfaceMaterial* mat = scene->GetMaterial(i);
        MLMaterial* out = &model->materials[i];

        FbxSurfacePhong* phong = FbxCast<FbxSurfacePhong>(mat);
        if (phong) {
            FbxDouble3 d = phong->Diffuse.Get();
            out->diffuse[0] = (float)d[0];
            out->diffuse[1] = (float)d[1];
            out->diffuse[2] = (float)d[2];
            out->diffuse[3] = 1.0f;

            FbxDouble3 s = phong->Specular.Get();
            out->specular[0] = (float)s[0];
            out->specular[1] = (float)s[1];
            out->specular[2] = (float)s[2];
            out->specular[3] = 1.0f;

            out->shininess = (float)phong->Shininess.Get();
        } else {
            FbxSurfaceLambert* lam = FbxCast<FbxSurfaceLambert>(mat);
            if (lam) {
                FbxDouble3 d = lam->Diffuse.Get();
                out->diffuse[0] = (float)d[0];
                out->diffuse[1] = (float)d[1];
                out->diffuse[2] = (float)d[2];
            } else {
                out->diffuse[0] = out->diffuse[1] = out->diffuse[2] = 1.0f;
            }
            out->diffuse[3] = 1.0f;
            out->shininess = 32.0f;
        }

        // Kd=0 → 强制白
        if (out->diffuse[0] < 0.01f && out->diffuse[1] < 0.01f && out->diffuse[2] < 0.01f) {
            out->diffuse[0] = out->diffuse[1] = out->diffuse[2] = 1.0f;
        }

        // 贴图
        FbxProperty prop = mat->FindProperty(FbxSurfaceMaterial::sDiffuse);
        int texCount = prop.GetSrcObjectCount<FbxFileTexture>();
        if (texCount > 0) {
            FbxFileTexture* tex = prop.GetSrcObject<FbxFileTexture>(0);
            if (tex) {
                const char* rawName = tex->GetFileName();
                if (rawName) {
                    char clean[512];
                    ml_clean_tex_name(rawName, clean, sizeof(clean));
                    model->texturePaths[i] = ml_strdup(clean);
                    out->hasTexture = 1;
                }
            }
        }
    }

    // 兜底材质
    model->materials[matCount].diffuse[0] = 1.0f;
    model->materials[matCount].diffuse[1] = 1.0f;
    model->materials[matCount].diffuse[2] = 1.0f;
    model->materials[matCount].diffuse[3] = 1.0f;
    model->materials[matCount].shininess = 32.0f;

    float bmin[3] = { 1e30f, 1e30f, 1e30f };
    float bmax[3] = { -1e30f, -1e30f, -1e30f };
    ml_process_mesh(scene->GetRootNode(), scene, model, bmin, bmax);

    model->bboxMin[0] = bmin[0]; model->bboxMin[1] = bmin[1]; model->bboxMin[2] = bmin[2];
    model->bboxMax[0] = bmax[0]; model->bboxMax[1] = bmax[1]; model->bboxMax[2] = bmax[2];

    scene->Destroy();
    manager->Destroy();

    *outModel = model;
    return 0;
}