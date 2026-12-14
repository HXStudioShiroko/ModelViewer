using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Diagnostics;
using System.Drawing;
using System.Drawing.Imaging;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Versioning;
using System.Security;
using System.Security.Permissions;
using System.Text;
using System.Threading;
using System.Threading.Tasks;
using System.Windows.Forms;
using Microsoft.Win32;
using Silk.NET.Assimp;
using Vortice.D3DCompiler;
using Vortice.DXGI;
using Vortice.Direct3D;
using Vortice.Direct3D11;
using Vortice.Mathematics;

namespace ModelViewer;

internal static class NativeFbx
{
	[StructLayout(LayoutKind.Sequential, Pack = 4)]
	public struct MLVertex
	{
		public float px;

		public float py;

		public float pz;

		public float nx;

		public float ny;

		public float nz;

		public float u;

		public float v;
	}

	[StructLayout(LayoutKind.Sequential, Pack = 4)]
	public struct MLMaterial
	{
		public float d0;

		public float d1;

		public float d2;

		public float d3;

		public float s0;

		public float s1;

		public float s2;

		public float s3;

		public float a0;

		public float a1;

		public float a2;

		public float a3;

		public float shininess;

		public int hasTexture;
	}

	[StructLayout(LayoutKind.Sequential, Pack = 4)]
	public struct MLSubMesh
	{
		public uint startIndex;

		public uint indexCount;

		public uint materialIndex;
	}

	[StructLayout(LayoutKind.Sequential, Pack = 4)]
	public struct MLModel
	{
		public nint vertices;

		public uint vertexCount;

		public nint indices;

		public uint indexCount;

		public nint subMeshes;

		public uint subMeshCount;

		public nint materials;

		public uint materialCount;

		public nint texturePaths;

		public float bminX;

		public float bminY;

		public float bminZ;

		public float bmaxX;

		public float bmaxY;

		public float bmaxZ;
	}

	[DllImport("ModelLoader.dll", CallingConvention = CallingConvention.Cdecl)]
	public static extern int ML_LoadFBX([MarshalAs(UnmanagedType.LPUTF8Str)] string path, out nint outModel);

	[DllImport("ModelLoader.dll", CallingConvention = CallingConvention.Cdecl)]
	public static extern void ML_FreeModel(nint model);

	[DllImport("ModelLoader.dll", CallingConvention = CallingConvention.Cdecl)]
	public static extern nint ML_GetLastError();
}
internal static class Program
{
	private struct Vertex
	{
		public Vector3 Position;

		public Vector3 Normal;

		public Vector2 TexCoord;
	}

	private struct CBTransform
	{
		public Matrix4x4 World;

		public Matrix4x4 View;

		public Matrix4x4 Proj;
	}

	private struct CBLight
	{
		public Vector4 LightDir;

		public Vector4 LightColor;

		public Vector4 AmbientColor;

		public Vector4 CamPos;
	}

	private struct CBMaterial
	{
		public Vector4 Diffuse;

		public Vector4 Specular;

		public float Shininess;

		public Vector3 Pad;
	}

	private sealed class MeshPart
	{
		public int Id;

		public int MeshIndex;

		public string Name = "";

		public ID3D11Buffer VertexBuffer;

		public ID3D11Buffer IndexBuffer;

		public int IndexCount;

		public int VertexCount;

		public Vector3[] CpuPositions;

		public Vertex[] CpuVerts;

		public Vector3 BoundsCenter;

		public float BoundsRadius;

		public bool Hidden;

		public uint[] CpuIndices;

		public ID3D11ShaderResourceView DiffuseSrv;

		public Vector4 DiffuseColor = new Vector4(1f, 1f, 1f, 1f);

		public Vector3 Translation = Vector3.Zero;

		public int TriStartGlobal;

		public Matrix4x4 GetLocalTransform()
		{
			return Matrix4x4.CreateTranslation(Translation);
		}
	}

	private sealed class GlobalTri
	{
		public int PartId;

		public int LocalTri;
	}

	private struct Ray
	{
		public Vector3 origin;

		public Vector3 dir;
	}

	private sealed class MeshRawData
	{
		public int MeshIndex;

		public Vertex[] Verts;

		public uint[] Indices;

		public Vector4 DiffuseColor;

		public string TexPath;

		public ID3D11ShaderResourceView TexSrv;
	}

	private sealed class PartBuildData
	{
		public int MeshIndex;

		public List<Vertex> Verts;

		public List<uint> Indices;

		public ID3D11Buffer VB;

		public ID3D11Buffer IB;

		public ID3D11ShaderResourceView TexSrv;

		public Vector4 DiffuseColor;

		public Vector3 BMin;

		public Vector3 BMax;
	}

	private static readonly StreamWriter _logFile = CreateLogFile();

	private const int Width = 1280;

	private const int Height = 720;

	private const float RotStep = (float)Math.PI / 18f;

	private const double TargetFrameTime = 1.0 / 60.0;

	private const int ParallelPickThreshold = 30000;

	private const int ParallelHighlightThreshold = 5000;

	private static readonly List<MeshPart> Parts = new List<MeshPart>();

	private static readonly List<GlobalTri> g_tris = new List<GlobalTri>();

	private static List<int>[] g_triNeighbors;

	private static readonly HashSet<int> g_selectedTris = new HashSet<int>();

	private static MeshPart _selectedPart = null;

	private static ID3D11Buffer _hlVertexBuffer = null;

	private static ID3D11Buffer _hlIndexBuffer = null;

	private static int _hlVertexCap = 0;

	private static int _hlIndexCap = 0;

	private static int _hlVertexCount = 0;

	private static int _hlIndexCount = 0;

	private static bool _hlDirty = true;

	private const int HighlightTriangleLimit = 300000;

	private static Vector3 _modelCenter = Vector3.Zero;

	private static float _modelRadius = 5f;

	private static float _moveMultiplier = 2f;

	private static ID3D11Device _device;

	private static ID3D11DeviceContext _ctx;

	private static IDXGISwapChain1 _swapChain;

	private static ID3D11RenderTargetView _rtv;

	private static ID3D11Texture2D _depthTex;

	private static ID3D11DepthStencilView _dsv;

	private static ID3D11VertexShader _vs;

	private static ID3D11PixelShader _ps;

	private static ID3D11InputLayout _layout;

	private static byte[] _vsBytecode;

	private static ID3D11Buffer _cbTransform;

	private static ID3D11Buffer _cbLight;

	private static ID3D11Buffer _cbMaterial;

	private static ID3D11SamplerState _sampler;
	private static ID3D11ShaderResourceView _whiteSrv;
	private static ID3D11Buffer _gridVB;
	private static int _gridCount;
	private static ID3D11VertexShader _gridVs;
	private static ID3D11PixelShader _gridPs;
	private static ID3D11InputLayout _gridLayout;

	private static ID3D11RasterizerState _raster;

	private static ID3D11DepthStencilState _depthState;

	private static ID3D11DepthStencilState _depthStateLessEqual;

	private static Vector3 _camPos = new Vector3(0f, 1.5f, -10f);

	private static float _camYaw = 0f;

	private static float _camPitch = 0f;

	private static float _camRoll = 0f;

	private static bool _allPartsIdentity = false;

	private static float _loadScale = 1f;

	private static int _texMax = 0;

	private static bool _noTex = false;

	private static bool _walkMode = false;

	private static Vector3 _modelMin = Vector3.Zero;

	private static float _velY = 0f;

	private static bool _onGround = false;

	private static float _groundY = 0f;

	private static float _lastGroundY = float.MinValue;

	private static float _rotX = 0f;

	private static float _rotY = 0f;

	private static float _rotZ = 0f;

	private static bool _rotating = false;

	private static bool _dragging = false;

	private static bool _vertexDragMode = false;

	private static bool _vdDragging = false;

	private static int _vdPartId = -1;

	private static int _vdLocalTri = -1;

	private static int _vdVert = -1;

	private static Vector3 _vdPlanePoint;

	private static Vector3 _vdPlaneNormal;

	private static Vector3 _dragPlanePoint;

	private static Vector3 _dragPlaneNormal;

	private static Vector3 _dragStartHit;

	private static Vector3 _dragStartTranslation;

	private static readonly HashSet<Keys> KeysDown = new HashSet<Keys>();

	private static readonly HashSet<Keys> KeysPrev = new HashSet<Keys>();

	private static Form _form;

	private static bool _closed;

	private static readonly Stopwatch Clock = Stopwatch.StartNew();

	private static double _lastSeconds;

	private static int _fpsFrameCount = 0;

	private static double _fpsLastUpdate = 0.0;

	private static double _currentFps = 0.0;

	private static readonly ConcurrentDictionary<string, ID3D11ShaderResourceView> _texPathCache = new ConcurrentDictionary<string, ID3D11ShaderResourceView>();

	private static readonly byte[] MatKeyColorDiffuse = Encoding.ASCII.GetBytes("$clr.diffuse\0");

	private const string ShaderSource = "\r\ncbuffer CBTransform : register(b0) { float4x4 World; float4x4 View; float4x4 Proj; };\r\ncbuffer CBLight     : register(b1) { float4 LightDir; float4 LightColor; float4 AmbientColor; float4 CamPos; };\r\ncbuffer CBMaterial  : register(b2) { float4 Diffuse; float4 Specular; float Shininess; float3 _Pad; };\r\n\r\nTexture2D    DiffuseTex : register(t0);\r\nSamplerState LinearSamp : register(s0);\r\n\r\nstruct VSIn  { float3 Pos : POSITION; float3 Normal : NORMAL; float2 Tex : TEXCOORD; };\r\nstruct VSOut { float4 Pos : SV_POSITION; float3 WPos : TEXCOORD0; float3 Normal : TEXCOORD1; float2 Tex : TEXCOORD2; };\r\n\r\nVSOut VS(VSIn input)\r\n{\r\n    VSOut o;\r\n    float4 wpos = mul(float4(input.Pos, 1.0), World);\r\n    o.WPos   = wpos.xyz;\r\n    o.Pos    = mul(mul(wpos, View), Proj);\r\n    o.Normal = normalize(mul(input.Normal, (float3x3)World));\r\n    o.Tex    = input.Tex;\r\n    return o;\r\n}\r\n\r\nfloat4 PS(VSOut input) : SV_Target\r\n{\r\n    float3 N = normalize(input.Normal);\r\n    float3 L = normalize(-LightDir.xyz);\r\n    float3 V = normalize(CamPos.xyz - input.WPos);\r\n    float3 H = normalize(L + V);\r\n\r\n    float3 ambient   = AmbientColor.rgb * Diffuse.rgb;\r\n    float  NdotL     = max(dot(N, L), 0.0);\r\n    float3 diffuseC  = Diffuse.rgb * LightColor.rgb * NdotL;\r\n    float  NdotH     = max(dot(N, H), 0.0);\r\n    float3 specularC = Specular.rgb * LightColor.rgb * pow(NdotH, max(Shininess, 1.0));\r\n\r\n    float4 texColor = DiffuseTex.Sample(LinearSamp, input.Tex);\r\n    return float4((ambient + diffuseC + specularC) * texColor.rgb, texColor.a);\r\n}\r\n";

	[DllImport("kernel32.dll", SetLastError = true)]
	private static extern bool AllocConsole();

	[DllImport("kernel32.dll", CharSet = CharSet.Unicode, SetLastError = true)]
	private static extern bool SetDllDirectory(string lpPathName);

	[DllImport("kernel32.dll", SetLastError = true)]
	private static extern bool SetConsoleOutputCP(uint cp);

	[DllImport("kernel32.dll", SetLastError = true)]
	private static extern bool SetConsoleCP(uint cp);

	private static void InitConsole()
	{
		AllocConsole();
		SetConsoleOutputCP(65001u);
		SetConsoleCP(65001u);
		Console.SetOut(new StreamWriter(Console.OpenStandardOutput(), new UTF8Encoding(encoderShouldEmitUTF8Identifier: false))
		{
			AutoFlush = true
		});
		try
		{
			Console.Title = "ModelViewer - Debug";
		}
		catch
		{
		}
	}

	private static StreamWriter CreateLogFile()
	{
		try
		{
			return new StreamWriter(Path.Combine(AppContext.BaseDirectory, "ModelViewer_log.txt"), append: false, new UTF8Encoding(encoderShouldEmitUTF8Identifier: false))
			{
				AutoFlush = true
			};
		}
		catch
		{
			return null;
		}
	}

	private static void Log(string m)
	{
		string value = $"[{DateTime.Now:HH:mm:ss.fff}] {m}";
		Console.WriteLine(value);
		try
		{
			_logFile?.WriteLine(value);
		}
		catch
		{
		}
	}

	private static void ExtractEmbeddedDll(string name)
	{
		try
		{
			string text = Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData), "ModelViewerApp", "native");
			Directory.CreateDirectory(text);
			string text2 = Path.Combine(text, name);
			using Stream stream = Assembly.GetExecutingAssembly().GetManifestResourceStream(name);
			if (stream == null)
			{
				Log("未找到内嵌资源 " + name + "（跳过解压）");
			}
			else if (!System.IO.File.Exists(text2) || new FileInfo(text2).Length != stream.Length)
			{
				using (FileStream destination = System.IO.File.Create(text2))
				{
					stream.CopyTo(destination);
					Log("已解压 " + name + " → " + text2);
					return;
				}
			}
		}
		catch (Exception ex)
		{
			Log("解压 " + name + " 失败: " + ex.Message);
		}
	}

	// Ground grid shader (y = 0 plane)
	private const string GridShader = @"
cbuffer CBTransform : register(b0) { float4x4 World; float4x4 View; float4x4 Proj; };
struct VSIn { float3 Pos : POSITION; float4 Col : COLOR; };
struct VSOut { float4 Pos : SV_POSITION; float4 Col : COLOR; };
VSOut VS(VSIn i) {
    VSOut o;
    float4 w = mul(float4(i.Pos, 1.0), World);
    o.Pos = mul(mul(w, View), Proj);
    o.Col = i.Col;
    return o;
}
float4 PS(VSOut i) : SV_Target { return i.Col; }
";

	private struct GridVertex
	{
		public Vector3 Pos;
		public Vector4 Col;
	}

	[STAThread]
	private static void Main(string[] args)
	{
		InitConsole();
		try
		{
			Process.GetCurrentProcess().PriorityClass = ProcessPriorityClass.High;
			Process.GetCurrentProcess().PriorityBoostEnabled = true;
		}
		catch
		{
		}
		for (int ai = 0; ai < args.Length; ai++)
		{
			if (args[ai] == "--scale" && ai + 1 < args.Length && float.TryParse(args[ai + 1], out float sc)) _loadScale = sc;
			if (args[ai] == "--texmax" && ai + 1 < args.Length && int.TryParse(args[ai + 1], out int tm)) _texMax = tm;
			if (args[ai] == "--notex") _noTex = true;
		}
		int processorCount = Environment.ProcessorCount;
		try
		{
			ThreadPool.SetMinThreads(processorCount * 2, processorCount * 2);
			ThreadPool.SetMaxThreads(processorCount * 4, processorCount * 4);
		}
		catch
		{
		}
		ExtractEmbeddedDll("ModelLoader.dll");
		ExtractEmbeddedDll("libfbxsdk.dll");
		// 单文件发布：把内嵌的 Assimp64.dll 解出来并加入 DLL 搜索目录
		try
		{
			using RegistryKey gpuKey = Registry.CurrentUser.CreateSubKey(@"Software\Microsoft\DirectX\UserGpuPreferences");
			gpuKey?.SetValue(Application.ExecutablePath, "GpuPreference=2;");
			Log("已设置 GPU 首选项为高性能");
		}
		catch (Exception gex) { Log("设置 GPU 首选项失败: " + gex.Message); }
		ExtractEmbeddedDll("Assimp64.dll");
		try
		{
			string nativeDir = Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData), "ModelViewerApp", "native");
			string p64 = Path.Combine(nativeDir, "Assimp64.dll");
			if (System.IO.File.Exists(p64))
			{
				string palias = Path.Combine(nativeDir, "assimp.dll");
				if (!System.IO.File.Exists(palias)) System.IO.File.Copy(p64, palias, true);
				SetDllDirectory(nativeDir);
				NativeLibrary.Load(p64);
				Log("Assimp64.dll 已加载：" + p64);
			}
		}
		catch (Exception ex) { Log("加载 Assimp64.dll 失败: " + ex.Message); }
		Log("===========================================");
		Log($"ModelViewer 启动  CPU 核心 = {processorCount}");
		Log("===========================================");
		try
		{
			Application.EnableVisualStyles();
			Application.SetCompatibleTextRenderingDefault(defaultValue: false);
			string text = null;
			if (args != null)
			{
				for (int ai = 0; ai < args.Length; ai++)
				{
					if (args[ai] == "--scale") { ai++; continue; }
					if (System.IO.File.Exists(args[ai])) { text = args[ai]; break; }
				}
			}
			if (!string.IsNullOrEmpty(text)) Log("命令行模型：" + text);
			else
			{
				Log("空场景启动：拖拽模型文件到窗口，或 Ctrl+O 打开；Ctrl+S 导出。");
			}
			if (!string.IsNullOrEmpty(text) && !System.IO.File.Exists(text))
			{
				Log("命令行文件不存在，进入空场景。");
				text = null;
			}
			_form = new Form
			{
				Text = "模型查看器 | 左键点三角 | Alt+V 加一圈 | Alt+B 整块 | Shift+WASD 变速 | 左键拖 Part | 右键转视角 | T 换贴图 | R 复位 | Esc 退出",
				ClientSize = new System.Drawing.Size(1280, 720),
				StartPosition = FormStartPosition.CenterScreen,
				KeyPreview = true
			};
			_form.KeyDown += (object? _, KeyEventArgs e) =>
			{
				if (e.KeyCode == Keys.Escape)
				{
					_form.Close();
				}
				if (e.Alt && e.KeyCode == Keys.N)
				{
					_walkMode = false;
					_velY = 0f;
					Log("Alt+N：切换为原版自由移动（无重力）");
					e.Handled = true; return;
				}
				if (e.Alt && e.KeyCode == Keys.M)
				{
					_walkMode = true;
					_velY = 0f;
					Log("Alt+M：切换为重力模式（碰撞 + 落地）");
					e.Handled = true; return;
				}
				if (e.Alt && e.KeyCode == Keys.T)
				{
					TeleportToNearestSurface();
					e.Handled = true;
					return;
				}
				if (e.Control)
				{
					if (e.KeyCode == Keys.P)
					{
						_camYaw += (float)Math.PI;
						Log($"Ctrl+P 左右翻转：相机 yaw = {_camYaw * 180f / (float)Math.PI:F1}°");
						e.Handled = true; return;
					}
					if (e.KeyCode == Keys.I)
					{
						_camYaw += (float)Math.PI / 12f;
						Log($"Ctrl+I 相机水平旋转：yaw = {_camYaw * 180f / (float)Math.PI:F1}°");
						e.Handled = true; return;
					}
					if (e.KeyCode == Keys.U)
					{
						_camPitch += (float)Math.PI / 12f;
						_camPitch = Math.Clamp(_camPitch, -1.5533f, 1.5533f);
						Log($"Ctrl+U 相机绕 X 轴旋转：pitch = {_camPitch * 180f / (float)Math.PI:F1}°");
						e.Handled = true; return;
					}
					if (e.KeyCode == Keys.J)
					{
						_camRoll += (float)Math.PI / 12f;
						Log($"Ctrl+J 相机绕 Z 轴旋转：roll = {_camRoll * 180f / (float)Math.PI:F1}°");
						e.Handled = true; return;
					}
					if (e.KeyCode == Keys.O)
					{
						_camYaw += (float)Math.PI / 2f;
						Log($"Ctrl+O 向右旋转 90°：相机 yaw = {_camYaw * 180f / (float)Math.PI:F1}°");
						e.Handled = true; return;
					}
					if (e.KeyCode == Keys.F) { OpenModelDialog(); e.Handled = true; return; }
					if (e.KeyCode == Keys.L) { AddTriangle(); e.Handled = true; return; }
					if (e.KeyCode == Keys.K) { ToggleVertexDragMode(); e.Handled = true; return; }
					if (e.KeyCode == Keys.S) { SaveModelDialog(); e.Handled = true; return; }
				}
				KeysDown.Add(e.KeyCode);
			};
			_form.KeyUp += (object? _, KeyEventArgs e) =>
			{
				KeysDown.Remove(e.KeyCode);
			};
			_form.FormClosing += (object? _, FormClosingEventArgs _) =>
			{
				_closed = true;
			};
			_form.MouseDown += (object? _, MouseEventArgs e) =>
			{
				if (e.Button == MouseButtons.Left)
				{
					if (_vertexDragMode)
					{
						StartVertexDrag(e.X, e.Y);
						return;
					}
					PickTriangle(e.X, e.Y);
					if (_selectedPart != null)
					{
						StartDrag(e.X, e.Y);
					}
				}
				else if (e.Button == MouseButtons.Right)
				{
					_rotating = true;
					Cursor.Hide();
					Cursor.Position = _form.PointToScreen(new Point(640, 360));
				}
			};
			_form.MouseUp += (object? _, MouseEventArgs e) =>
			{
				if (e.Button == MouseButtons.Left)
				{
					_dragging = false;
					_vdDragging = false;
				}
				else if (e.Button == MouseButtons.Right)
				{
					_rotating = false;
					Cursor.Show();
				}
			};
			_form.MouseMove += (object? _, MouseEventArgs e) =>
			{
				if (_rotating)
				{
					int num = 640;
					int num2 = 360;
					_camYaw += (float)(e.X - num) * 0.003f;
					_camPitch -= (float)(e.Y - num2) * 0.003f;
					if (_camPitch > 1.5533f)
					{
						_camPitch = 1.5533f;
					}
					if (_camPitch < -1.5533f)
					{
						_camPitch = -1.5533f;
					}
					Cursor.Position = _form.PointToScreen(new Point(num, num2));
				}
				else if (_vdDragging)
				{
					UpdateVertexDrag(e.X, e.Y);
				}
				else if (_dragging)
				{
					UpdateDrag(e.X, e.Y);
				}
			};
			_form.AllowDrop = true;
			_form.DragEnter += (object? _, DragEventArgs e) =>
			{
				if (e.Data != null && e.Data.GetDataPresent(DataFormats.FileDrop))
				{
					e.Effect = DragDropEffects.Copy;
				}
			};
			_form.DragDrop += (object? _, DragEventArgs e) =>
			{
				try
				{
					string[] files = e.Data?.GetData(DataFormats.FileDrop) as string[];
					if (files == null || files.Length == 0) return;
					HandleDroppedFile(files[0]);
				}
				catch (Exception ex) { Log("拖拽处理异常：" + ex); }
			};
			_form.Show();
			Log($"窗口创建成功 {1280}x{720}");
			Log("初始化 D3D11...");
			InitD3D(_form.Handle);
			Log("D3D11 初始化完成。");
			_form.Hide();
			Application.DoEvents();
			Stopwatch stopwatch = Stopwatch.StartNew();
			if (!string.IsNullOrEmpty(text))
			{
				Log("开始加载模型...");
				LoadModel(text);
			}
			BuildGrid();
			stopwatch.Stop();
			Log($"场景就绪：{Parts.Count} 个 Part，{g_tris.Count} 个三角形，耗时 {stopwatch.ElapsedMilliseconds} ms");
			_form.Show();
			Application.DoEvents();
			if (Parts.Count > 0)
			{
				_walkMode = _modelRadius > 5000f;
				_camPos = _walkMode
					? new Vector3(_modelCenter.X, _modelMin.Y + 170f, _modelCenter.Z - MathF.Min(_modelRadius * 0.2f, 5000f))
					: _modelCenter + new Vector3(0f, 0f, (0f - _modelRadius) * 1.5f);
				_camYaw = 0f;
				_camPitch = 0f;
				Log($"包围盒中心={_modelCenter}  半径={_modelRadius:F2}  相机={_camPos}");
				Log($"基础移动速度 = {GetBaseMoveSpeed():F2}/秒  当前倍率 = {_moveMultiplier}x  实际速度 = {GetBaseMoveSpeed() * _moveMultiplier:F2}/秒");
				Log("按 Shift+W / Shift+A / Shift+S / Shift+D 可弹出速度选择框");
			}
			else
			{
				_camPos = new Vector3(0f, 2f, -8f);
				_camYaw = 0f;
				_camPitch = 0f;
				Log("空场景：拖拽 FBX/OBJ/GLB/PMX 进来，或 Ctrl+O 打开；Ctrl+L 新建三角面。");
			}
			if (_walkMode) TeleportToNearestSurface();
			_lastSeconds = Clock.Elapsed.TotalSeconds;
			_fpsLastUpdate = _lastSeconds;
			double nextFrameTime = _lastSeconds;
			Application.Idle += (object? _, EventArgs _) =>
			{
				if (!_closed)
				{
					double totalSeconds = Clock.Elapsed.TotalSeconds;
					if (!(totalSeconds < nextFrameTime))
					{
						if (totalSeconds - nextFrameTime > 0.5)
						{
							nextFrameTime = totalSeconds + 1.0 / 60.0;
						}
						else
						{
							nextFrameTime += 1.0 / 60.0;
						}
						float num = (float)(totalSeconds - _lastSeconds);
						_lastSeconds = totalSeconds;
						if (num > 0.1f)
						{
							num = 0.1f;
						}
						Update(num);
						Render();
					}
				}
			};
			Log("进入渲染循环。");
			Application.Run(_form);
		}
		catch (Exception ex)
		{
			Log("!!! 异常：" + ex);
			MessageBox.Show("异常：\n" + ex.Message, "错误", MessageBoxButtons.OK, MessageBoxIcon.Hand);
		}
		finally
		{
			if (_rotating)
			{
				Cursor.Show();
			}
			Cleanup();
			Log("退出。");
		}
	}

	private static string AskOpen(string filter, string title)
	{
		OpenFileDialog openFileDialog = new OpenFileDialog
		{
			Filter = filter,
			Title = title
		};
		try
		{
			return (openFileDialog.ShowDialog() == DialogResult.OK) ? openFileDialog.FileName : null;
		}
		finally
		{
			((IDisposable)(object)openFileDialog)?.Dispose();
		}
	}

	private static float ShowSpeedMultiplierDialog()
	{
		float[] array = new float[5] { 0.5f, 2f, 3f, 4f, 5f };
		float result = _moveMultiplier;
		bool selected = false;
		Form dlg = new Form
		{
			Text = $"选择移动速度倍率（当前 {_moveMultiplier}x）",
			ClientSize = new System.Drawing.Size(330, 90),
			StartPosition = FormStartPosition.CenterParent,
			FormBorderStyle = FormBorderStyle.FixedDialog,
			MaximizeBox = false,
			MinimizeBox = false,
			ShowInTaskbar = false,
			KeyPreview = true,
			TopMost = true
		};
		try
		{
			for (int i = 0; i < array.Length; i++)
			{
				Button button = new Button
				{
					Text = array[i] + "x",
					Location = new Point(10 + i * 63, 20),
					Size = new System.Drawing.Size(58, 45),
					Font = new Font("Microsoft YaHei UI", 10f, FontStyle.Bold),
					FlatStyle = FlatStyle.System
				};
				if (Math.Abs(array[i] - _moveMultiplier) < 0.001f)
				{
					button.BackColor = System.Drawing.Color.LightGreen;
					button.UseVisualStyleBackColor = false;
				}
				float v = array[i];
				button.Click += (object? _, EventArgs _) =>
				{
					result = v;
					selected = true;
					dlg.DialogResult = DialogResult.OK;
					dlg.Close();
				};
				dlg.Controls.Add(button);
			}
			dlg.KeyDown += (object? _, KeyEventArgs e) =>
			{
				if (e.KeyCode == Keys.Escape)
				{
					dlg.DialogResult = DialogResult.Cancel;
					dlg.Close();
				}
			};
			dlg.ShowDialog(_form);
			if (!selected)
			{
				return _moveMultiplier;
			}
			Log($"移动速度倍率改为 {result}x（基础 {GetBaseMoveSpeed():F2}/秒，实际 {GetBaseMoveSpeed() * result:F2}/秒）");
			return result;
		}
		finally
		{
			if (dlg != null)
			{
				((IDisposable)dlg).Dispose();
			}
		}
	}

	private static float GetBaseMoveSpeed()
	{ if (_walkMode) return 170f;
		return MathF.Max(5f, _modelRadius * 0.5f);
	}

	private static Vector3 GetForward()
	{
		return new Vector3(MathF.Sin(_camYaw) * MathF.Cos(_camPitch), MathF.Sin(_camPitch), MathF.Cos(_camYaw) * MathF.Cos(_camPitch));
	}

	private static Vector3 GetRight()
	{
		return new Vector3(MathF.Cos(_camYaw), 0f, 0f - MathF.Sin(_camYaw));
	}

	private static Matrix4x4 GetView()
	{
		Vector3 forward = GetForward();
		Vector3 right = Vector3.Normalize(Vector3.Cross(Vector3.UnitY, forward));
		Vector3 up = Vector3.Normalize(Vector3.Cross(forward, right));
		if (MathF.Abs(_camRoll) > 1e-5f)
		{
			Quaternion roll = Quaternion.CreateFromAxisAngle(forward, _camRoll);
			up = Vector3.Normalize(Vector3.Transform(up, roll));
		}
		return LookAtLH(_camPos, _camPos + forward, up);
	}

	private static Matrix4x4 GetProj()
	{
		float dist = Vector3.Distance(_camPos, _modelCenter);
		float near = MathF.Max(0.05f, MathF.Min(dist * 0.002f, _modelRadius * 0.01f));
		float far = MathF.Max(near + 1f, dist + _modelRadius * 3f);
		return PerspectiveFovLH((float)Math.PI / 3f, 1.7777778f, near, far);
	}

	private static Matrix4x4 LookAtLH(Vector3 eye, Vector3 target, Vector3 up)
	{
		Vector3 vector = Vector3.Normalize(target - eye);
		Vector3 vector2 = Vector3.Normalize(Vector3.Cross(up, vector));
		Vector3 vector3 = Vector3.Cross(vector, vector2);
		return new Matrix4x4(vector2.X, vector3.X, vector.X, 0f, vector2.Y, vector3.Y, vector.Y, 0f, vector2.Z, vector3.Z, vector.Z, 0f, 0f - Vector3.Dot(vector2, eye), 0f - Vector3.Dot(vector3, eye), 0f - Vector3.Dot(vector, eye), 1f);
	}

	private static Matrix4x4 PerspectiveFovLH(float fovY, float aspect, float n, float f)
	{
		float num = 1f / MathF.Tan(fovY * 0.5f);
		return new Matrix4x4(num / aspect, 0f, 0f, 0f, 0f, num, 0f, 0f, 0f, 0f, f / (f - n), 1f, 0f, 0f, (0f - n) * f / (f - n), 0f);
	}

	private static Matrix4x4 GetGlobalRotation()
	{
		return Matrix4x4.CreateRotationX(_rotX) * Matrix4x4.CreateRotationY(_rotY) * Matrix4x4.CreateRotationZ(_rotZ);
	}

	private static Matrix4x4 GetGlobalWorld()
	{
		return Matrix4x4.CreateTranslation(-_modelCenter) * GetGlobalRotation() * Matrix4x4.CreateTranslation(_modelCenter);
	}

	private static void OpenModelDialog()
	{
		string path = AskOpen("模型 (*.pmx;*.obj;*.fbx;*.glb;*.gltf;*.dae)|*.pmx;*.obj;*.fbx;*.glb;*.gltf;*.dae|OBJ (*.obj)|*.obj|FBX (*.fbx)|*.fbx|GLB (*.glb)|*.glb|PMX (*.pmx)|*.pmx|所有文件 (*.*)|*.*", "打开模型文件");
		if (string.IsNullOrEmpty(path)) return;
		LoadScene(path);
	}

	private static void LoadScene(string path)
	{
		try
		{
			ClearScene();
			LoadModel(path);
			BuildGrid();
			if (Parts.Count > 0)
			{
				_walkMode = _modelRadius > 5000f;
				_camPos = _walkMode
					? new Vector3(_modelCenter.X, _modelMin.Y + 170f, _modelCenter.Z - MathF.Min(_modelRadius * 0.2f, 5000f))
					: _modelCenter + new Vector3(0f, 0f, (0f - _modelRadius) * 1.5f);
				_camYaw = 0f;
				_camPitch = 0f;
			}
			Log($"已加载：{path}（{Parts.Count} Part，{g_tris.Count} 三角形）");
			UpdateWindowTitle();
		}
		catch (Exception ex)
		{
			Log("加载失败：" + ex);
			MessageBox.Show("加载失败：\n" + ex.Message, "错误", MessageBoxButtons.OK, MessageBoxIcon.Hand);
		}
	}

	private static void ClearScene()
	{
		foreach (MeshPart p in Parts)
		{
			p.VertexBuffer?.Dispose();
			p.IndexBuffer?.Dispose();
		}
		Parts.Clear();
		g_tris.Clear();
		g_selectedTris.Clear();
		g_triNeighbors = null;
		_selectedPart = null;
		_hlDirty = true;
		_vertexDragMode = false;
		_vdDragging = false;
	}

	private static void HandleDroppedFile(string path)
	{
		if (!System.IO.File.Exists(path)) return;
		string ext = Path.GetExtension(path).ToLowerInvariant();
		if (ext == ".png" || ext == ".jpg" || ext == ".jpeg" || ext == ".bmp" || ext == ".tga" || ext == ".dds")
		{
			ApplyTextureFile(path);
			return;
		}
		if (ext == ".pmx" || ext == ".obj" || ext == ".fbx" || ext == ".glb" || ext == ".gltf" || ext == ".dae")
		{
			LoadScene(path);
			return;
		}
		Log("拖拽文件类型不支持：" + ext);
	}

	private static void ApplyTextureFile(string path)
	{
		if (Parts.Count == 0)
		{
			Log("场景没有模型，先拖入模型。");
			return;
		}
		ID3D11ShaderResourceView srv = TryLoadTexture(path);
		if (srv == null)
		{
			Log("贴图加载失败：" + path);
			return;
		}
		HashSet<int> targetIds = new HashSet<int>();
		foreach (int t in g_selectedTris) targetIds.Add(g_tris[t].PartId);
		if (targetIds.Count == 0)
		{
			for (int i = 0; i < Parts.Count; i++) targetIds.Add(i);
		}
		foreach (int id in targetIds)
		{
			Parts[id].DiffuseSrv = srv;
			Parts[id].DiffuseColor = new Vector4(1f, 1f, 1f, 1f);
		}
		Log($"贴图 {Path.GetFileName(path)} 应用到 {targetIds.Count} 个 Part");
	}

	private static void AddTriangle()
	{
		MeshPart part = _selectedPart;
		if (part == null && Parts.Count > 0) part = Parts[0];
		if (part == null)
		{
			part = new MeshPart
			{
				Id = 0,
				MeshIndex = 0,
				Name = "NewMesh",
				DiffuseColor = new Vector4(0.85f, 0.85f, 0.9f, 1f),
				CpuVerts = Array.Empty<Vertex>(),
				CpuPositions = Array.Empty<Vector3>(),
				CpuIndices = Array.Empty<uint>(),
				TriStartGlobal = 0
			};
			Parts.Add(part);
		}
		if (part.CpuVerts == null || part.CpuVerts.Length != part.CpuPositions.Length)
		{
			Vertex[] fixedVerts = new Vertex[part.CpuPositions.Length];
			for (int k = 0; k < fixedVerts.Length; k++)
				fixedVerts[k] = new Vertex { Position = part.CpuPositions[k], Normal = Vector3.UnitY, TexCoord = Vector2.Zero };
			part.CpuVerts = fixedVerts;
		}

		Vector3 center = (Parts.Count > 1) ? _modelCenter : Vector3.Zero;
		float s = MathF.Max(_modelRadius * 0.12f, 0.4f);
		Vector3 right = Vector3.UnitX;
		Vector3 up = Vector3.UnitY;
		Vector3[] tri =
		{
			center - up * s,
			center - right * s + up * s * 0.6f,
			center + right * s + up * s * 0.6f
		};

		int baseIdx = part.CpuVerts.Length;
		Vertex[] nv = new Vertex[baseIdx + 3];
		Array.Copy(part.CpuVerts, nv, baseIdx);
		Vector3[] np = new Vector3[baseIdx + 3];
		Array.Copy(part.CpuPositions, np, baseIdx);
		for (int i = 0; i < 3; i++)
		{
			nv[baseIdx + i] = new Vertex { Position = tri[i], Normal = Vector3.UnitZ, TexCoord = i == 0 ? new Vector2(0f, 0f) : i == 1 ? new Vector2(1f, 0f) : new Vector2(0.5f, 1f) };
			np[baseIdx + i] = tri[i];
		}
		uint[] ni = new uint[part.CpuIndices.Length + 3];
		Array.Copy(part.CpuIndices, ni, part.CpuIndices.Length);
		ni[^3] = (uint)baseIdx;
		ni[^2] = (uint)(baseIdx + 1);
		ni[^1] = (uint)(baseIdx + 2);

		part.CpuVerts = nv;
		part.CpuPositions = np;
		part.CpuIndices = ni;
		RecomputeNormals(part);
		RebuildPart(part);

		int localTri = (ni.Length / 3) - 1;
		int globalTri = g_tris.Count;
		g_tris.Add(new GlobalTri { PartId = part.Id, LocalTri = localTri });
		g_selectedTris.Clear();
		g_selectedTris.Add(globalTri);
		_selectedPart = part;
		_hlDirty = true;
		BuildAdjacency();
		Log($"Ctrl+L 已新增三角面：Part#{part.Id} 局部#{localTri} 全局#{globalTri}");
		UpdateWindowTitle();
	}

	private static void RecomputeNormals(MeshPart part)
	{
		if (part.CpuVerts == null) return;
		for (int i = 0; i < part.CpuVerts.Length; i++)
		{
			Vertex v = part.CpuVerts[i];
			v.Normal = Vector3.Zero;
			part.CpuVerts[i] = v;
		}
		for (int i = 0; i + 2 < part.CpuIndices.Length; i += 3)
		{
			uint i0 = part.CpuIndices[i], i1 = part.CpuIndices[i + 1], i2 = part.CpuIndices[i + 2];
			Vector3 a = part.CpuVerts[i0].Position;
			Vector3 b = part.CpuVerts[i1].Position;
			Vector3 c = part.CpuVerts[i2].Position;
			Vector3 n = Vector3.Cross(b - a, c - a);
			Vertex v0 = part.CpuVerts[i0]; v0.Normal += n; part.CpuVerts[i0] = v0;
			Vertex v1 = part.CpuVerts[i1]; v1.Normal += n; part.CpuVerts[i1] = v1;
			Vertex v2 = part.CpuVerts[i2]; v2.Normal += n; part.CpuVerts[i2] = v2;
		}
		for (int i = 0; i < part.CpuVerts.Length; i++)
		{
			Vertex v = part.CpuVerts[i];
			v.Normal = v.Normal.LengthSquared() > 1e-12f ? Vector3.Normalize(v.Normal) : Vector3.UnitY;
			part.CpuVerts[i] = v;
			part.CpuPositions[i] = v.Position;
		}
	}

	private static void RebuildPart(MeshPart part)
	{
		if (part.CpuVerts == null || part.CpuVerts.Length == 0 || part.CpuIndices == null || part.CpuIndices.Length == 0) return;
		ID3D11Buffer oldVB = part.VertexBuffer;
		ID3D11Buffer oldIB = part.IndexBuffer;
		part.VertexBuffer = _device.CreateBuffer(part.CpuVerts, BindFlags.VertexBuffer);
		part.IndexBuffer = _device.CreateBuffer(part.CpuIndices, BindFlags.IndexBuffer);
		part.VertexCount = part.CpuVerts.Length;
		part.IndexCount = part.CpuIndices.Length;
		oldVB?.Dispose();
		oldIB?.Dispose();
	}

	private static void ToggleVertexDragMode()
	{
		if (g_selectedTris.Count == 0)
		{
			Log("先左键点选一个三角形，再按 Ctrl+K。");
			return;
		}
		if (_vertexDragMode)
		{
			_vertexDragMode = false;
			_vdDragging = false;
			Log("Ctrl+K：已退出顶点拖拽模式。");
			UpdateWindowTitle();
			return;
		}
		int g = g_selectedTris.First();
		GlobalTri gt = g_tris[g];
		_vdPartId = gt.PartId;
		_vdLocalTri = gt.LocalTri;
		_vdVert = -1;
		_vertexDragMode = true;
		Log("Ctrl+K：顶点拖拽模式已开启。拖动选中三角形的三个顶点之一进行拉伸，再按 Ctrl+K 关闭。");
		UpdateWindowTitle();
	}

	private static Vector3 VertexWorld(MeshPart part, int index)
	{
		return Vector3.Transform(part.CpuPositions[index], part.GetLocalTransform() * GetGlobalWorld());
	}

	private static void StartVertexDrag(int sx, int sy)
	{
		if (!_vertexDragMode || _vdPartId < 0 || _vdPartId >= Parts.Count) return;
		MeshPart part = Parts[_vdPartId];
		if (part.CpuIndices == null || _vdLocalTri * 3 + 2 >= part.CpuIndices.Length) return;
		float best = 40f * 40f;
		int bestVert = -1;
		for (int j = 0; j < 3; j++)
		{
			int vi = (int)part.CpuIndices[_vdLocalTri * 3 + j];
			Vector3 w = VertexWorld(part, vi);
			Vector2 screen = WorldToScreen(w);
			float dx = screen.X - sx, dy = screen.Y - sy;
			float d2 = dx * dx + dy * dy;
			if (d2 < best) { best = d2; bestVert = vi; }
		}
		if (bestVert < 0) return;
		_vdVert = bestVert;
		_vdPlanePoint = VertexWorld(part, bestVert);
		_vdPlaneNormal = Vector3.Normalize(GetForward());
		_vdDragging = true;
		Log($"开始拖动顶点 #{bestVert}（Part#{part.Id}）");
	}

	private static Vector2 WorldToScreen(Vector3 world)
	{
		Vector4 clip = Vector4.Transform(new Vector4(world, 1f), GetView() * GetProj());
		if (MathF.Abs(clip.W) < 1e-6f) return new Vector2(-1000f, -1000f);
		float x = clip.X / clip.W;
		float y = clip.Y / clip.W;
		return new Vector2((x + 1f) * 640f, (1f - y) * 360f);
	}

	private static void UpdateVertexDrag(int sx, int sy)
	{
		if (!_vdDragging || _vdPartId < 0 || _vdPartId >= Parts.Count || _vdVert < 0) return;
		MeshPart part = Parts[_vdPartId];
		Ray ray = BuildRay(sx, sy);
		Vector3 hit = IntersectRayPlane(ray.origin, ray.dir, _vdPlanePoint, _vdPlaneNormal);
		Matrix4x4 inv;
		if (!Matrix4x4.Invert(part.GetLocalTransform() * GetGlobalWorld(), out inv)) return;
		Vector3 local = Vector3.Transform(hit, inv);
		Vertex v = part.CpuVerts[_vdVert];
		v.Position = local;
		part.CpuVerts[_vdVert] = v;
		part.CpuPositions[_vdVert] = local;
		RecomputeNormals(part);
		RebuildPart(part);
		_hlDirty = true;
	}

	private static bool RayHitScene(Vector3 origin, Vector3 dir, out Vector3 hit, out float bestDist)
	{
		hit = Vector3.Zero;
		bestDist = float.MaxValue;
		bool found = false;
		Matrix4x4 gw = GetGlobalWorld();
		foreach (MeshPart part in Parts)
		{
			if (part.Hidden) continue;
			Matrix4x4 w = part.GetLocalTransform() * gw;
			Vector3 c = Vector3.Transform(part.BoundsCenter, w);
			float r = part.BoundsRadius * 1.2f + 1f;
			Vector3 oc = c - origin;
			float tca = Vector3.Dot(oc, dir);
			float d2 = oc.LengthSquared() - tca * tca;
			if (d2 > r * r) continue;
			uint[] idx = part.CpuIndices;
			Vector3[] pos = part.CpuPositions;
			for (int i = 0; i + 2 < idx.Length; i += 3)
			{
				Vector3 a = Vector3.Transform(pos[idx[i]], w);
				Vector3 b = Vector3.Transform(pos[idx[i + 1]], w);
				Vector3 cc = Vector3.Transform(pos[idx[i + 2]], w);
				if (RayTriangle(origin, dir, a, b, cc, out float t) && t > 1f && t < bestDist)
				{
					bestDist = t;
					hit = origin + dir * t;
					found = true;
				}
			}
		}
		return found;
	}

	private static void TeleportToNearestSurface()
	{
		if (Parts.Count == 0) { Log("没有网格体"); return; }
		Vector3 dir = Vector3.Normalize(GetForward());
		if (RayHitScene(_camPos, dir, out Vector3 hit, out _))
		{
			_camPos = hit + new Vector3(0f, 170f, 0f);
			_camPitch = 0f;
			_lastGroundY = hit.Y;
			Log($"Alt+T 传送到前方表面：{hit}");
			return;
		}
		Vector3 top = new Vector3(_camPos.X, _modelCenter.Y + _modelRadius * 2f, _camPos.Z);
		if (RayHitScene(top, -Vector3.UnitY, out hit, out _))
		{
			_camPos = hit + new Vector3(0f, 170f, 0f);
			_camPitch = 0f;
			_lastGroundY = hit.Y;
			Log($"Alt+T 垂直传送到表面：{hit}");
			return;
		}
		float best = float.MaxValue;
		Vector3 bestPoint = _camPos;
		Matrix4x4 gw2 = GetGlobalWorld();
		foreach (MeshPart p2 in Parts)
		{
			if (p2.Hidden) continue;
			Matrix4x4 w2 = p2.GetLocalTransform() * gw2;
			Vector3 c2 = Vector3.Transform(p2.BoundsCenter, w2);
			float d2 = Vector3.Distance(c2, _camPos);
			if (d2 < best) { best = d2; bestPoint = c2; }
		}
		if (best < float.MaxValue)
		{
			_camPos = bestPoint + new Vector3(0f, 300f, 0f);
			_camPitch = 0f;
			Log($"Alt+T：射线未命中，传送到最近网格中心 {bestPoint}（距离 {best:F0}）");
			return;
		}
		Log("Alt+T：附近没有找到网格表面");
	}

	private static void UpdateWalkPhysics(float dt)
	{
		float speed = (Control.ModifierKeys & Keys.Shift) != 0 ? 700f : 340f;
		Vector3 forward = GetForward();
		Vector3 right = GetRight();
		forward.Y = 0f;
		if (forward.LengthSquared() > 1e-6f) forward = Vector3.Normalize(forward);
		right.Y = 0f;
		if (right.LengthSquared() > 1e-6f) right = Vector3.Normalize(right);
		Vector3 move = Vector3.Zero;
		if (KeysDown.Contains(Keys.W)) move += forward;
		if (KeysDown.Contains(Keys.S)) move -= forward;
		if (KeysDown.Contains(Keys.A)) move -= right;
		if (KeysDown.Contains(Keys.D)) move += right;
		if (move.LengthSquared() > 1e-6f) move = Vector3.Normalize(move) * speed * dt;

		if (move.LengthSquared() > 1e-8f)
		{
			Vector3 dir = Vector3.Normalize(move);
			float dist = move.Length();
			if (!(RayHitScene(_camPos, dir, out _, out float hitDist) && hitDist < dist + 45f))
				_camPos += move;
		}

		if (KeysDown.Contains(Keys.Space) && _onGround)
		{
			_velY = 600f;
			_onGround = false;
		}
		_velY -= 980f * dt;
		if (_velY < -3000f) _velY = -3000f;

		Vector3 feet = _camPos - new Vector3(0f, 170f, 0f);
		if (RayHitScene(feet + new Vector3(0f, 60f, 0f), -Vector3.UnitY, out Vector3 ground, out float gdist) && gdist < 2000f)
		{
			_lastGroundY = ground.Y;
			_camPos.Y = ground.Y + 170f;
			_velY = 0f;
			_onGround = true;
		}
		else if (_lastGroundY > float.MinValue && feet.Y <= _lastGroundY + 20f)
		{
			_camPos.Y = _lastGroundY + 170f;
			_velY = 0f;
			_onGround = true;
		}
		else
		{
			_camPos.Y += _velY * dt;
			_onGround = false;
		}
		if (_camPos.Y < _groundY - 100f)
		{
			_camPos.Y = _groundY + 170f;
			_velY = 0f;
			_onGround = true;
		}
	}

	private static void UpdateWindowTitle()
	{
		try
		{
			_form.Text = $"模型查看器 | 拖拽导入/贴图 | Ctrl+L 加三角 | Ctrl+K 顶点拖拽 | Ctrl+S 导出 | Ctrl+P 翻转 | Ctrl+O 右转90° | 左键点选 | Alt+V/B | T 贴图 | R 复位 | Esc 退出";
		}
		catch { }
	}

	private static void SaveModelDialog()
	{
		if (Parts.Count == 0)
		{
			Log("场景为空，没有可保存的内容。");
			return;
		}
		SaveFileDialog dlg = new SaveFileDialog
		{
			Filter = "FBX (*.fbx)|*.fbx|PMX (*.pmx)|*.pmx|OBJ (*.obj)|*.obj|GLB (*.glb)|*.glb",
			Title = "保存当前建模",
			AddExtension = true,
			FileName = "model"
		};
		if (dlg.ShowDialog() != DialogResult.OK) return;
		string path = dlg.FileName;
		string ext = Path.GetExtension(path).ToLowerInvariant();
		try
		{
			switch (ext)
			{
				case ".obj": SaveObj(path); break;
				case ".glb": SaveGlb(path); break;
				case ".pmx": SavePmx(path); break;
				case ".fbx": SaveFbxAscii(path); break;
				default: throw new InvalidOperationException("不支持的导出格式：" + ext);
			}
			Log("Ctrl+S 已保存：" + path);
		}
		catch (Exception ex)
		{
			Log("保存失败：" + ex);
			MessageBox.Show("保存失败：\n" + ex.Message, "错误", MessageBoxButtons.OK, MessageBoxIcon.Hand);
		}
	}

	private sealed class ExportMesh
	{
		public List<Vector3> P = new List<Vector3>();
		public List<Vector3> N = new List<Vector3>();
		public List<Vector2> UV = new List<Vector2>();
		public List<int> I = new List<int>();
	}

	private static ExportMesh BuildExportMesh()
	{
		ExportMesh m = new ExportMesh();
		Matrix4x4 global = GetGlobalWorld();
		foreach (MeshPart part in Parts)
		{
			Matrix4x4 world = part.GetLocalTransform() * global;
			Matrix4x4 normalMat = world;
			int baseIdx = m.P.Count;
			if (part.CpuVerts == null) continue;
			for (int i = 0; i < part.CpuVerts.Length; i++)
			{
				m.P.Add(Vector3.Transform(part.CpuVerts[i].Position, world));
				m.N.Add(Vector3.Normalize(Vector3.TransformNormal(part.CpuVerts[i].Normal, normalMat)));
				m.UV.Add(part.CpuVerts[i].TexCoord);
			}
			for (int i = 0; i + 2 < part.CpuIndices.Length; i += 3)
			{
				m.I.Add(baseIdx + (int)part.CpuIndices[i]);
				m.I.Add(baseIdx + (int)part.CpuIndices[i + 1]);
				m.I.Add(baseIdx + (int)part.CpuIndices[i + 2]);
			}
		}
		return m;
	}

	private static void SaveObj(string path)
	{
		ExportMesh m = BuildExportMesh();
		StringBuilder sb = new StringBuilder();
		sb.AppendLine("# ModelViewer export");
		foreach (Vector3 p in m.P) sb.AppendLine($"v {p.X:F6} {p.Y:F6} {p.Z:F6}");
		foreach (Vector2 uv in m.UV) sb.AppendLine($"vt {uv.X:F6} {uv.Y:F6}");
		foreach (Vector3 n in m.N) sb.AppendLine($"vn {n.X:F6} {n.Y:F6} {n.Z:F6}");
		for (int i = 0; i + 2 < m.I.Count; i += 3)
		{
			int a = m.I[i] + 1, b = m.I[i + 1] + 1, c = m.I[i + 2] + 1;
			sb.AppendLine($"f {a}/{a}/{a} {b}/{b}/{b} {c}/{c}/{c}");
		}
		System.IO.File.WriteAllText(path, sb.ToString(), new UTF8Encoding(false));
	}

	private static void SaveGlb(string path)
	{
		ExportMesh m = BuildExportMesh();
		int n = m.P.Count;
		int tri = m.I.Count;
		byte[] pos = new byte[n * 12];
		byte[] nrm = new byte[n * 12];
		byte[] uv = new byte[n * 8];
		byte[] idx = new byte[tri * 4];
		float minX = float.MaxValue, minY = float.MaxValue, minZ = float.MaxValue;
		float maxX = float.MinValue, maxY = float.MinValue, maxZ = float.MinValue;
		for (int i = 0; i < n; i++)
		{
			Vector3 p = m.P[i];
			BitConverter.GetBytes(p.X).CopyTo(pos, i * 12);
			BitConverter.GetBytes(p.Y).CopyTo(pos, i * 12 + 4);
			BitConverter.GetBytes(p.Z).CopyTo(pos, i * 12 + 8);
			minX = MathF.Min(minX, p.X); minY = MathF.Min(minY, p.Y); minZ = MathF.Min(minZ, p.Z);
			maxX = MathF.Max(maxX, p.X); maxY = MathF.Max(maxY, p.Y); maxZ = MathF.Max(maxZ, p.Z);
			Vector3 nn = m.N[i];
			BitConverter.GetBytes(nn.X).CopyTo(nrm, i * 12);
			BitConverter.GetBytes(nn.Y).CopyTo(nrm, i * 12 + 4);
			BitConverter.GetBytes(nn.Z).CopyTo(nrm, i * 12 + 8);
			Vector2 t = m.UV[i];
			BitConverter.GetBytes(t.X).CopyTo(uv, i * 8);
			BitConverter.GetBytes(t.Y).CopyTo(uv, i * 8 + 4);
		}
		for (int i = 0; i < tri; i++) BitConverter.GetBytes((uint)m.I[i]).CopyTo(idx, i * 4);

		int offPos = 0, offNrm = pos.Length, offUv = offNrm + nrm.Length, offIdx = offUv + uv.Length;
		int binLen = offIdx + idx.Length;
		string json = "{\"asset\":{\"version\":\"2.0\"},\"buffers\":[{\"byteLength\":" + binLen + "}]," +
			"\"bufferViews\":[" +
			"{\"buffer\":0,\"byteOffset\":" + offPos + ",\"byteLength\":" + pos.Length + ",\"target\":34962}," +
			"{\"buffer\":0,\"byteOffset\":" + offNrm + ",\"byteLength\":" + nrm.Length + ",\"target\":34962}," +
			"{\"buffer\":0,\"byteOffset\":" + offUv + ",\"byteLength\":" + uv.Length + ",\"target\":34962}," +
			"{\"buffer\":0,\"byteOffset\":" + offIdx + ",\"byteLength\":" + idx.Length + ",\"target\":34963}]," +
			"\"accessors\":[" +
			"{\"bufferView\":0,\"componentType\":5126,\"count\":" + n + ",\"type\":\"VEC3\",\"max\":[" + maxX.ToString("R") + "," + maxY.ToString("R") + "," + maxZ.ToString("R") + "],\"min\":[" + minX.ToString("R") + "," + minY.ToString("R") + "," + minZ.ToString("R") + "]}," +
			"{\"bufferView\":1,\"componentType\":5126,\"count\":" + n + ",\"type\":\"VEC3\"}," +
			"{\"bufferView\":2,\"componentType\":5126,\"count\":" + n + ",\"type\":\"VEC2\"}," +
			"{\"bufferView\":3,\"componentType\":5125,\"count\":" + tri + ",\"type\":\"SCALAR\"}]," +
			"\"meshes\":[{\"primitives\":[{\"attributes\":{\"POSITION\":0,\"NORMAL\":1,\"TEXCOORD_0\":2},\"indices\":3,\"mode\":4}]}]," +
			"\"nodes\":[{\"mesh\":0}],\"scenes\":[{\"nodes\":[0]}],\"scene\":0}";
		byte[] jsonBytes = Encoding.UTF8.GetBytes(json);
		int jsonPad = (4 - (jsonBytes.Length % 4)) % 4;
		int jsonLen = jsonBytes.Length + jsonPad;
		int binPad = (4 - (binLen % 4)) % 4;
		int binTotal = binLen + binPad;
		int total = 12 + 8 + jsonLen + 8 + binTotal;
		using FileStream fs = new FileStream(path, FileMode.Create, FileAccess.Write);
		using BinaryWriter bw = new BinaryWriter(fs);
		bw.Write(0x46546C67u);
		bw.Write(2u);
		bw.Write((uint)total);
		bw.Write((uint)jsonLen);
		bw.Write(0x4E4F534Au);
		bw.Write(jsonBytes);
		for (int i = 0; i < jsonPad; i++) bw.Write((byte)0x20);
		bw.Write((uint)binTotal);
		bw.Write(0x004E4942u);
		bw.Write(pos);
		bw.Write(nrm);
		bw.Write(uv);
		bw.Write(idx);
		for (int i = 0; i < binPad; i++) bw.Write((byte)0);
	}

	private static void WritePmxString(BinaryWriter bw, string s)
	{
		byte[] b = Encoding.UTF8.GetBytes(s ?? "");
		bw.Write(b.Length);
		bw.Write(b);
	}

	private static void SavePmx(string path)
	{
		ExportMesh m = BuildExportMesh();
		using FileStream fs = new FileStream(path, FileMode.Create, FileAccess.Write);
		using BinaryWriter bw = new BinaryWriter(fs);
		bw.Write(Encoding.ASCII.GetBytes("PMX "));
		bw.Write(2.0f);
		bw.Write((byte)1); // UTF-8
		bw.Write((byte)0); // additional vec4
		bw.Write((byte)4); // vertex index size
		bw.Write((byte)1); // texture index size
		bw.Write((byte)1); // material index size
		bw.Write((byte)1); // bone index size
		bw.Write((byte)1); // morph index size
		bw.Write((byte)1); // rigid body index size
		WritePmxString(bw, "ModelViewer");
		WritePmxString(bw, "ModelViewer");
		bw.Write(m.P.Count);
		for (int i = 0; i < m.P.Count; i++)
		{
			Vector3 p = m.P[i], n = m.N[i], uv = new Vector3(m.UV[i].X, m.UV[i].Y, 0f);
			bw.Write(p.X); bw.Write(-p.Y); bw.Write(-p.Z);
			bw.Write(n.X); bw.Write(-n.Y); bw.Write(-n.Z);
			bw.Write(uv.X); bw.Write(1f - uv.Y);
			bw.Write((byte)0); // BDEF1
			bw.Write((byte)0); // bone 0
			bw.Write(1f);      // edge scale
		}
		bw.Write(m.I.Count);
		for (int i = 0; i < m.I.Count; i++) bw.Write(m.I[i]);
		bw.Write(0); // textures
		bw.Write(1); // materials
		WritePmxString(bw, "Material");
		WritePmxString(bw, "Material");
		bw.Write(1f); bw.Write(1f); bw.Write(1f); bw.Write(1f);
		bw.Write(0.3f); bw.Write(0.3f); bw.Write(0.3f);
		bw.Write(1f);
		bw.Write(1f); bw.Write(1f); bw.Write(1f);
		bw.Write((byte)0);
		bw.Write(0f); bw.Write(0f); bw.Write(0f); bw.Write(1f);
		bw.Write(1f);
		bw.Write((byte)0xFF);
		bw.Write((byte)0xFF);
		bw.Write((byte)0);
		bw.Write((byte)0);
		bw.Write((byte)0);
		WritePmxString(bw, "");
		bw.Write(m.I.Count);
		bw.Write(0); // bones
		bw.Write(0); // morphs
		bw.Write(0); // display frames
		bw.Write(0); // rigid bodies
		bw.Write(0); // joints
	}

	private static void SaveFbxAscii(string path)
	{
		ExportMesh m = BuildExportMesh();
		StringBuilder sb = new StringBuilder();
		sb.AppendLine("; FBX 7.4.0 project file");
		sb.AppendLine("FBXHeaderExtension:  {");
		sb.AppendLine("    FBXHeaderVersion: 1003");
		sb.AppendLine("    FBXVersion: 7400");
		sb.AppendLine("}");
		sb.AppendLine("GlobalSettings:  {");
		sb.AppendLine("    Version: 1000");
		sb.AppendLine("    Properties70:  {");
		sb.AppendLine("        P: \"UpAxis\", \"int\", \"Integer\", \"\",1");
		sb.AppendLine("        P: \"UnitScaleFactor\", \"double\", \"Number\", \"\",1");
		sb.AppendLine("    }");
		sb.AppendLine("}");
		sb.AppendLine("Definitions:  {");
		sb.AppendLine("    Version: 100");
		sb.AppendLine("    Count: 2");
		sb.AppendLine("    ObjectType: \"Geometry\" { Count: 1 }");
		sb.AppendLine("    ObjectType: \"Model\" { Count: 1 }");
		sb.AppendLine("}");
		sb.AppendLine("Objects:  {");
		sb.AppendLine("    Geometry: 1, \"Geometry::mesh\", \"Mesh\" {");
		sb.Append("        Vertices: *" + (m.P.Count * 3) + " {\n            a: ");
		for (int i = 0; i < m.P.Count; i++)
		{
			if (i > 0) sb.Append(',');
			sb.Append(m.P[i].X.ToString("R")).Append(',').Append(m.P[i].Y.ToString("R")).Append(',').Append(m.P[i].Z.ToString("R"));
		}
		sb.AppendLine("\n        }");
		sb.Append("        PolygonVertexIndex: *" + m.I.Count + " {\n            a: ");
		for (int i = 0; i < m.I.Count; i++)
		{
			if (i > 0) sb.Append(',');
			int v = m.I[i];
			sb.Append((i % 3 == 2) ? (~v).ToString() : v.ToString());
		}
		sb.AppendLine("\n        }");
		sb.AppendLine("        LayerElementNormal: 0 {");
		sb.AppendLine("            Version: 101");
		sb.AppendLine("            Name: \"\"");
		sb.AppendLine("            MappingInformationType: \"ByVertice\"");
		sb.AppendLine("            ReferenceInformationType: \"Direct\"");
		sb.Append("            Normals: *" + (m.N.Count * 3) + " {\n                a: ");
		for (int i = 0; i < m.N.Count; i++)
		{
			if (i > 0) sb.Append(',');
			sb.Append(m.N[i].X.ToString("R")).Append(',').Append(m.N[i].Y.ToString("R")).Append(',').Append(m.N[i].Z.ToString("R"));
		}
		sb.AppendLine("\n            }");
		sb.AppendLine("        }");
		sb.AppendLine("    }");
		sb.AppendLine("    Model: 2, \"Model::mesh\", \"Mesh\" {");
		sb.AppendLine("        Version: 232");
		sb.AppendLine("        Properties70:  {");
		sb.AppendLine("            P: \"DefaultAttributeIndex\", \"int\", \"Integer\", \"\",0");
		sb.AppendLine("        }");
		sb.AppendLine("    }");
		sb.AppendLine("}");
		sb.AppendLine("Connections:  {");
		sb.AppendLine("    C: \"OO\",2,0");
		sb.AppendLine("    C: \"OO\",1,2");
		sb.AppendLine("}");
		System.IO.File.WriteAllText(path, sb.ToString(), new UTF8Encoding(false));
	}

	private static void Update(float dt)
	{
		bool flag = (Control.ModifierKeys & Keys.Alt) != 0;
		bool flag2 = (Control.ModifierKeys & Keys.Shift) != 0;
		if (KeysDown.Contains(Keys.Z) && !KeysPrev.Contains(Keys.Z))
		{
			_rotX -= (float)Math.PI / 18f;
			Log($"转X -> {_rotX * 180f / (float)Math.PI:F1}°");
		}
		if (KeysDown.Contains(Keys.X) && !KeysPrev.Contains(Keys.X))
		{
			_rotY -= (float)Math.PI / 18f;
			Log($"转Y -> {_rotY * 180f / (float)Math.PI:F1}°");
		}
		if (KeysDown.Contains(Keys.C) && !KeysPrev.Contains(Keys.C))
		{
			_rotZ -= (float)Math.PI / 18f;
			Log($"转Z -> {_rotZ * 180f / (float)Math.PI:F1}°");
		}
		bool flag3 = KeysDown.Contains(Keys.V) && !KeysPrev.Contains(Keys.V);
		bool flag4 = KeysDown.Contains(Keys.B) && !KeysPrev.Contains(Keys.B);
		if (flag & flag3)
		{
			ExtendSelectionOneHop();
		}
		if (flag & flag4)
		{
			ExpandToConnectivity();
		}
		if (flag2)
		{
			bool num = KeysDown.Contains(Keys.W) && !KeysPrev.Contains(Keys.W);
			bool flag5 = KeysDown.Contains(Keys.A) && !KeysPrev.Contains(Keys.A);
			bool flag6 = KeysDown.Contains(Keys.S) && !KeysPrev.Contains(Keys.S);
			bool flag7 = KeysDown.Contains(Keys.D) && !KeysPrev.Contains(Keys.D);
			if (num | flag5 | flag6 | flag7)
			{
				KeysDown.Clear();
				KeysPrev.Clear();
				_moveMultiplier = ShowSpeedMultiplierDialog();
				KeysPrev.Clear();
				{
					foreach (Keys item in KeysDown)
					{
						KeysPrev.Add(item);
					}
					return;
				}
			}
		}
		if (KeysDown.Contains(Keys.T) && !KeysPrev.Contains(Keys.T))
		{
			ChooseTextureForSelected();
		}
		if (KeysDown.Contains(Keys.R) && !KeysPrev.Contains(Keys.R))
		{
			ResetSelectedPart();
		}
		if (!flag && !flag2)
		{
			if (_walkMode)
			{
				UpdateWalkPhysics(dt);
			}
			else
			{
				float num2 = GetBaseMoveSpeed() * _moveMultiplier * dt;
				Vector3 forward = GetForward();
				Vector3 right = GetRight();
				if (KeysDown.Contains(Keys.W)) _camPos += forward * num2;
				if (KeysDown.Contains(Keys.S)) _camPos -= forward * num2;
				if (KeysDown.Contains(Keys.A)) _camPos -= right * num2;
				if (KeysDown.Contains(Keys.D)) _camPos += right * num2;
				if (KeysDown.Contains(Keys.Space)) _camPos.Y += num2;
				if (KeysDown.Contains(Keys.Q)) _camPos.Y -= num2;
			}
		}
		KeysPrev.Clear();
		foreach (Keys item2 in KeysDown)
		{
			KeysPrev.Add(item2);
		}
	}

	private static void ExtendSelectionOneHop()
	{
		if (g_selectedTris.Count == 0)
		{
			Log("没有选中三角形。");
			return;
		}
		HashSet<int> hashSet = new HashSet<int>();
		foreach (int g_selectedTri in g_selectedTris)
		{
			foreach (int item in g_triNeighbors[g_selectedTri])
			{
				hashSet.Add(item);
			}
		}
		int count = g_selectedTris.Count;
		foreach (int item2 in hashSet)
		{
			g_selectedTris.Add(item2);
		}
		_hlDirty = true;
		Log($"Alt+V 扩展 1 跳：+{g_selectedTris.Count - count}，共 {g_selectedTris.Count} 个三角形");
	}

	private static void ExpandToConnectivity()
	{
		if (g_selectedTris.Count == 0)
		{
			Log("没有选中三角形。");
			return;
		}
		HashSet<int> hashSet = new HashSet<int>();
		foreach (int g_selectedTri in g_selectedTris)
		{
			hashSet.Add(Parts[g_tris[g_selectedTri].PartId].MeshIndex);
		}
		for (int i = 0; i < g_tris.Count; i++)
		{
			if (hashSet.Contains(Parts[g_tris[i].PartId].MeshIndex))
			{
				g_selectedTris.Add(i);
			}
		}
		_hlDirty = true;
		List<string> list = new List<string>();
		foreach (int item in hashSet)
		{
			foreach (MeshPart part in Parts)
			{
				if (part.MeshIndex == item)
				{
					list.Add(part.Name);
					break;
				}
			}
		}
		Log($"Alt+B 选中 {hashSet.Count} 个 mesh：{string.Join(", ", list)}，共 {g_selectedTris.Count} 个三角形");
	}

	private static void ResetSelectedPart()
	{
		if (_selectedPart == null)
		{
			Log("没有选中 Part。");
			return;
		}
		_selectedPart.Translation = Vector3.Zero;
		_hlDirty = true;
		Log($"Part #{_selectedPart.Id} 位置已复位");
	}

	private static void ChooseTextureForSelected()
	{
		if (g_selectedTris.Count == 0)
		{
			Log("没有选中三角形，先左键点击 + Alt+B。");
			return;
		}
		HashSet<int> hashSet = new HashSet<int>();
		foreach (int g_selectedTri in g_selectedTris)
		{
			hashSet.Add(g_tris[g_selectedTri].PartId);
		}
		string text = AskOpen("图片 (*.png;*.jpg;*.jpeg;*.bmp;*.tga;*.dds)|*.png;*.jpg;*.jpeg;*.bmp;*.tga;*.dds|所有文件 (*.*)|*.*", $"为 {hashSet.Count} 个 Part 选择贴图");
		if (string.IsNullOrEmpty(text))
		{
			return;
		}
		ID3D11ShaderResourceView iD3D11ShaderResourceView = TryLoadTexture(text);
		if (iD3D11ShaderResourceView == null)
		{
			Log("贴图加载失败。");
			return;
		}
		foreach (int item in hashSet)
		{
			MeshPart meshPart = Parts[item];
			if (meshPart.DiffuseSrv != null && meshPart.DiffuseSrv != iD3D11ShaderResourceView)
			{
				meshPart.DiffuseSrv.Dispose();
			}
			meshPart.DiffuseSrv = iD3D11ShaderResourceView;
		}
		Log($"贴图 {Path.GetFileName(text)} 应用到 {hashSet.Count} 个 Part");
	}

	private static void PickTriangle(int sx, int sy)
	{
		Ray ray = BuildRay(sx, sy);
		Matrix4x4 world = GetGlobalWorld();
		float bestT = float.MaxValue;
		int bestTri = -1;
		int total = g_tris.Count;
		if (total >= 30000)
		{
			object mergeLock = new object();
			int chunk = Math.Max(1024, total / (Environment.ProcessorCount * 4));
			Parallel.For(0, (total + chunk - 1) / chunk, new ParallelOptions
			{
				MaxDegreeOfParallelism = Environment.ProcessorCount
			}, () => (t: float.MaxValue, tri: -1), (int block, ParallelLoopState _, (float t, int tri) local) =>
			{
				int num5 = block * chunk;
				int num6 = Math.Min(num5 + chunk, total);
				float num7 = local.t;
				int item = local.tri;
				for (int i = num5; i < num6; i++)
				{
					GlobalTri globalTri2 = g_tris[i];
					MeshPart meshPart2 = Parts[globalTri2.PartId];
					Matrix4x4 matrix2 = meshPart2.GetLocalTransform() * world;
					uint num8 = meshPart2.CpuIndices[globalTri2.LocalTri * 3];
					uint num9 = meshPart2.CpuIndices[globalTri2.LocalTri * 3 + 1];
					uint num10 = meshPart2.CpuIndices[globalTri2.LocalTri * 3 + 2];
					Vector3 v4 = Vector3.Transform(meshPart2.CpuPositions[num8], matrix2);
					Vector3 v5 = Vector3.Transform(meshPart2.CpuPositions[num9], matrix2);
					Vector3 v6 = Vector3.Transform(meshPart2.CpuPositions[num10], matrix2);
					if (RayTriangle(ray.origin, ray.dir, v4, v5, v6, out var t2) && t2 < num7)
					{
						num7 = t2;
						item = i;
					}
				}
				local = (t: num7, tri: item);
				return local;
			}, ((float t, int tri) local) =>
			{
				lock (mergeLock)
				{
					if (local.tri >= 0 && local.t < bestT)
					{
						(bestT, bestTri) = local;
					}
				}
			});
		}
		else
		{
			for (int num = 0; num < total; num++)
			{
				GlobalTri globalTri = g_tris[num];
				MeshPart meshPart = Parts[globalTri.PartId];
				Matrix4x4 matrix = meshPart.GetLocalTransform() * world;
				uint num2 = meshPart.CpuIndices[globalTri.LocalTri * 3];
				uint num3 = meshPart.CpuIndices[globalTri.LocalTri * 3 + 1];
				uint num4 = meshPart.CpuIndices[globalTri.LocalTri * 3 + 2];
				Vector3 v = Vector3.Transform(meshPart.CpuPositions[num2], matrix);
				Vector3 v2 = Vector3.Transform(meshPart.CpuPositions[num3], matrix);
				Vector3 v3 = Vector3.Transform(meshPart.CpuPositions[num4], matrix);
				if (RayTriangle(ray.origin, ray.dir, v, v2, v3, out var t) && t < bestT)
				{
					bestT = t;
					bestTri = num;
				}
			}
		}
		g_selectedTris.Clear();
		if (bestTri >= 0)
		{
			g_selectedTris.Add(bestTri);
			_selectedPart = Parts[g_tris[bestTri].PartId];
			_hlDirty = true;
			Log($"选中三角形 #{bestTri}（Part #{_selectedPart.Id}，Mesh#{_selectedPart.MeshIndex}）");
		}
		else
		{
			_selectedPart = null;
			_hlDirty = true;
			Log("未命中，清空选择");
		}
	}

	private static Ray BuildRay(int sx, int sy)
	{
		float x = 2f * (float)sx / 1280f - 1f;
		float y = 1f - 2f * (float)sy / 720f;
		Matrix4x4.Invert(GetView() * GetProj(), out var result);
		Vector4 vector = Vector4.Transform(new Vector4(x, y, 0f, 1f), result);
		Vector4 vector2 = Vector4.Transform(new Vector4(x, y, 1f, 1f), result);
		Vector3 vector3 = new Vector3(vector.X, vector.Y, vector.Z) / vector.W;
		Vector3 vector4 = new Vector3(vector2.X, vector2.Y, vector2.Z) / vector2.W;
		return new Ray
		{
			origin = vector3,
			dir = Vector3.Normalize(vector4 - vector3)
		};
	}

	private static bool RayTriangle(Vector3 o, Vector3 d, Vector3 v0, Vector3 v1, Vector3 v2, out float t)
	{
		t = 0f;
		Vector3 vector = v1 - v0;
		Vector3 vector2 = v2 - v0;
		Vector3 vector3 = Vector3.Cross(d, vector2);
		float num = Vector3.Dot(vector, vector3);
		if (num > -1E-07f && num < 1E-07f)
		{
			return false;
		}
		float num2 = 1f / num;
		Vector3 vector4 = o - v0;
		float num3 = num2 * Vector3.Dot(vector4, vector3);
		if (num3 < 0f || num3 > 1f)
		{
			return false;
		}
		Vector3 vector5 = Vector3.Cross(vector4, vector);
		float num4 = num2 * Vector3.Dot(d, vector5);
		if (num4 < 0f || num3 + num4 > 1f)
		{
			return false;
		}
		t = num2 * Vector3.Dot(vector2, vector5);
		return t > 1E-07f;
	}

	private static void StartDrag(int sx, int sy)
	{
		_allPartsIdentity = false;
		_dragging = true;
		_dragPlaneNormal = Vector3.Normalize(GetForward());
		_dragPlanePoint = _modelCenter;
		Ray ray = BuildRay(sx, sy);
		_dragStartHit = IntersectRayPlane(ray.origin, ray.dir, _dragPlanePoint, _dragPlaneNormal);
		_dragStartTranslation = _selectedPart.Translation;
	}

	private static void UpdateDrag(int sx, int sy)
	{
		if (_selectedPart != null)
		{
			Ray ray = BuildRay(sx, sy);
			Vector3 vector = IntersectRayPlane(ray.origin, ray.dir, _dragPlanePoint, _dragPlaneNormal);
			_selectedPart.Translation = _dragStartTranslation + (vector - _dragStartHit);
			_hlDirty = true;
		}
	}

	private static Vector3 IntersectRayPlane(Vector3 o, Vector3 d, Vector3 p0, Vector3 n)
	{
		float num = Vector3.Dot(n, d);
		if (MathF.Abs(num) < 1E-06f)
		{
			return o;
		}
		float num2 = Vector3.Dot(p0 - o, n) / num;
		return o + d * num2;
	}

	private static unsafe void InitD3D(nint hwnd)
	{
		IDXGIAdapter1 bestAdapter = null;
		long bestScore = -1;
		try
		{
			using IDXGIFactory1 fac = DXGI.CreateDXGIFactory1<IDXGIFactory1>();
			for (uint ai = 0; ; ai++)
			{
				if (fac.EnumAdapters1(ai, out IDXGIAdapter1 ad).Failure) break;
				var adesc = ad.Description;
				long score = (long)adesc.DedicatedVideoMemory;
				string nm = adesc.Description ?? "";
				if (nm.Contains("NVIDIA", StringComparison.OrdinalIgnoreCase)) score += 1L << 40;
				if (nm.Contains("Virtual", StringComparison.OrdinalIgnoreCase)) score -= 1L << 41;
				if (score > bestScore)
				{
					bestAdapter?.Dispose();
					bestAdapter = ad;
					bestScore = score;
					Log("选择 GPU：" + nm + " VRAM=" + (adesc.DedicatedVideoMemory / 1048576) + "MB");
				}
				else ad.Dispose();
			}
		}
		catch (Exception ex) { Log("枚举 GPU 失败: " + ex.Message); }
		_ = bestAdapter;
		bestAdapter?.Dispose();
		D3D11.D3D11CreateDevice(null, DriverType.Hardware, DeviceCreationFlags.BgraSupport, null, out _device, out FeatureLevel _, out _ctx);
		using IDXGIFactory2 iDXGIFactory = DXGI.CreateDXGIFactory2<IDXGIFactory2>(debug: false);
		SwapChainDescription1 desc = new SwapChainDescription1
		{
			Width = 1280u,
			Height = 720u,
			Format = Format.R8G8B8A8_UNorm,
			Stereo = false,
			SampleDescription = new SampleDescription(1u, 0u),
			BufferUsage = Usage.RenderTargetOutput,
			BufferCount = 1u,
			Scaling = Scaling.Stretch,
			SwapEffect = SwapEffect.Discard,
			AlphaMode = AlphaMode.Ignore,
			Flags = SwapChainFlags.None
		};
		_swapChain = iDXGIFactory.CreateSwapChainForHwnd(_device, hwnd, desc);
		using IDXGIFactory2 iDXGIFactory2 = _swapChain.GetParent<IDXGIFactory2>();
		iDXGIFactory2.MakeWindowAssociation(hwnd, WindowAssociationFlags.IgnoreAltEnter);
		try
		{
			using IDXGIDevice iDXGIDevice = _device.QueryInterface<IDXGIDevice>();
			iDXGIDevice.SetGPUThreadPriority(0);
			Log("GPU 优先级设为默认（0）");
		}
		catch (Exception ex)
		{
			Log("设置 GPU 优先级失败：" + ex.Message);
		}
		CreateRtvAndDepth();
		CompileShaders();
		InputElementDescription[] inputElements = new InputElementDescription[3]
		{
			new InputElementDescription("POSITION", 0u, Format.R32G32B32_Float, 0u, 0u),
			new InputElementDescription("NORMAL", 0u, Format.R32G32B32_Float, 12u, 0u),
			new InputElementDescription("TEXCOORD", 0u, Format.R32G32_Float, 24u, 0u)
		};
		_layout = _device.CreateInputLayout(inputElements, _vsBytecode);
		// ground grid shaders
		{
			byte[] gvs = Compiler.Compile(GridShader, null, "VS", "GridShader", "vs_5_0").ToArray();
			byte[] gps = Compiler.Compile(GridShader, null, "PS", "GridShader", "ps_5_0").ToArray();
			_gridVs = _device.CreateVertexShader(gvs);
			_gridPs = _device.CreatePixelShader(gps);
			InputElementDescription[] ge = new InputElementDescription[2]
			{
				new InputElementDescription("POSITION", 0u, Format.R32G32B32_Float, 0u, 0u),
				new InputElementDescription("COLOR", 0u, Format.R32G32B32A32_Float, 12u, 0u)
			};
			_gridLayout = _device.CreateInputLayout(ge, gvs);
		}
		_cbTransform = CreateCb<CBTransform>();
		_cbLight = CreateCb<CBLight>();
		_cbMaterial = CreateCb<CBMaterial>();
		_sampler = _device.CreateSamplerState(new SamplerDescription
		{
			Filter = Filter.MinMagMipLinear,
			AddressU = TextureAddressMode.Wrap,
			AddressV = TextureAddressMode.Wrap,
			AddressW = TextureAddressMode.Wrap,
			ComparisonFunc = ComparisonFunction.Never,
			MinLOD = 0f,
			MaxLOD = float.MaxValue
		});
		// 1x1 white texture: parts without a texture use diffuse color instead of black
		{
			byte[] px = new byte[] { 255, 255, 255, 255 };
			fixed (byte* pp = px)
			{
				Texture2DDescription whiteDesc = new Texture2DDescription
				{
					Width = 1u,
					Height = 1u,
					MipLevels = 1u,
					ArraySize = 1u,
					Format = Format.B8G8R8A8_UNorm,
					SampleDescription = new SampleDescription(1u, 0u),
					Usage = ResourceUsage.Immutable,
					BindFlags = BindFlags.ShaderResource,
					CPUAccessFlags = CpuAccessFlags.None,
					MiscFlags = ResourceOptionFlags.None
				};
				using ID3D11Texture2D whiteTex = _device.CreateTexture2D(in whiteDesc, new SubresourceData[1]
				{
					new SubresourceData((IntPtr)pp, 4u)
				});
				_whiteSrv = _device.CreateShaderResourceView(whiteTex);
			}
		}
		_raster = _device.CreateRasterizerState(new RasterizerDescription
		{
			CullMode = CullMode.None,
			FillMode = FillMode.Solid
		});
		_depthState = _device.CreateDepthStencilState(new DepthStencilDescription
		{
			DepthEnable = true,
			DepthWriteMask = DepthWriteMask.All,
			DepthFunc = ComparisonFunction.Less
		});
		_depthStateLessEqual = _device.CreateDepthStencilState(new DepthStencilDescription
		{
			DepthEnable = true,
			DepthWriteMask = DepthWriteMask.Zero,
			DepthFunc = ComparisonFunction.LessEqual
		});
	}

	private static void CreateRtvAndDepth()
	{
		using ID3D11Texture2D resource = _swapChain.GetBuffer<ID3D11Texture2D>(0u);
		_rtv = _device.CreateRenderTargetView(resource);
		Texture2DDescription description = new Texture2DDescription
		{
			Width = 1280u,
			Height = 720u,
			MipLevels = 1u,
			ArraySize = 1u,
			Format = Format.D24_UNorm_S8_UInt,
			SampleDescription = new SampleDescription(1u, 0u),
			Usage = ResourceUsage.Default,
			BindFlags = BindFlags.DepthStencil,
			CPUAccessFlags = CpuAccessFlags.None,
			MiscFlags = ResourceOptionFlags.None
		};
		_depthTex = _device.CreateTexture2D(in description);
		_dsv = _device.CreateDepthStencilView(_depthTex);
	}

	private static void CompileShaders()
	{
		_vsBytecode = Compiler.Compile("\r\ncbuffer CBTransform : register(b0) { float4x4 World; float4x4 View; float4x4 Proj; };\r\ncbuffer CBLight     : register(b1) { float4 LightDir; float4 LightColor; float4 AmbientColor; float4 CamPos; };\r\ncbuffer CBMaterial  : register(b2) { float4 Diffuse; float4 Specular; float Shininess; float3 _Pad; };\r\n\r\nTexture2D    DiffuseTex : register(t0);\r\nSamplerState LinearSamp : register(s0);\r\n\r\nstruct VSIn  { float3 Pos : POSITION; float3 Normal : NORMAL; float2 Tex : TEXCOORD; };\r\nstruct VSOut { float4 Pos : SV_POSITION; float3 WPos : TEXCOORD0; float3 Normal : TEXCOORD1; float2 Tex : TEXCOORD2; };\r\n\r\nVSOut VS(VSIn input)\r\n{\r\n    VSOut o;\r\n    float4 wpos = mul(float4(input.Pos, 1.0), World);\r\n    o.WPos   = wpos.xyz;\r\n    o.Pos    = mul(mul(wpos, View), Proj);\r\n    o.Normal = normalize(mul(input.Normal, (float3x3)World));\r\n    o.Tex    = input.Tex;\r\n    return o;\r\n}\r\n\r\nfloat4 PS(VSOut input) : SV_Target\r\n{\r\n    float3 N = normalize(input.Normal);\r\n    float3 L = normalize(-LightDir.xyz);\r\n    float3 V = normalize(CamPos.xyz - input.WPos);\r\n    float3 H = normalize(L + V);\r\n\r\n    float3 ambient   = AmbientColor.rgb * Diffuse.rgb;\r\n    float  NdotL     = max(dot(N, L), 0.0);\r\n    float3 diffuseC  = Diffuse.rgb * LightColor.rgb * NdotL;\r\n    float  NdotH     = max(dot(N, H), 0.0);\r\n    float3 specularC = Specular.rgb * LightColor.rgb * pow(NdotH, max(Shininess, 1.0));\r\n\r\n    float4 texColor = DiffuseTex.Sample(LinearSamp, input.Tex);\r\n    return float4((ambient + diffuseC + specularC) * texColor.rgb, texColor.a);\r\n}\r\n", null, "VS", "ViewerShader", "vs_5_0").ToArray();
		ReadOnlyMemory<byte> readOnlyMemory = Compiler.Compile("\r\ncbuffer CBTransform : register(b0) { float4x4 World; float4x4 View; float4x4 Proj; };\r\ncbuffer CBLight     : register(b1) { float4 LightDir; float4 LightColor; float4 AmbientColor; float4 CamPos; };\r\ncbuffer CBMaterial  : register(b2) { float4 Diffuse; float4 Specular; float Shininess; float3 _Pad; };\r\n\r\nTexture2D    DiffuseTex : register(t0);\r\nSamplerState LinearSamp : register(s0);\r\n\r\nstruct VSIn  { float3 Pos : POSITION; float3 Normal : NORMAL; float2 Tex : TEXCOORD; };\r\nstruct VSOut { float4 Pos : SV_POSITION; float3 WPos : TEXCOORD0; float3 Normal : TEXCOORD1; float2 Tex : TEXCOORD2; };\r\n\r\nVSOut VS(VSIn input)\r\n{\r\n    VSOut o;\r\n    float4 wpos = mul(float4(input.Pos, 1.0), World);\r\n    o.WPos   = wpos.xyz;\r\n    o.Pos    = mul(mul(wpos, View), Proj);\r\n    o.Normal = normalize(mul(input.Normal, (float3x3)World));\r\n    o.Tex    = input.Tex;\r\n    return o;\r\n}\r\n\r\nfloat4 PS(VSOut input) : SV_Target\r\n{\r\n    float3 N = normalize(input.Normal);\r\n    float3 L = normalize(-LightDir.xyz);\r\n    float3 V = normalize(CamPos.xyz - input.WPos);\r\n    float3 H = normalize(L + V);\r\n\r\n    float3 ambient   = AmbientColor.rgb * Diffuse.rgb;\r\n    float  NdotL     = max(dot(N, L), 0.0);\r\n    float3 diffuseC  = Diffuse.rgb * LightColor.rgb * NdotL;\r\n    float  NdotH     = max(dot(N, H), 0.0);\r\n    float3 specularC = Specular.rgb * LightColor.rgb * pow(NdotH, max(Shininess, 1.0));\r\n\r\n    float4 texColor = DiffuseTex.Sample(LinearSamp, input.Tex);\r\n    return float4((ambient + diffuseC + specularC) * texColor.rgb, texColor.a);\r\n}\r\n", null, "PS", "ViewerShader", "ps_5_0");
		_vs = _device.CreateVertexShader(_vsBytecode);
		_ps = _device.CreatePixelShader(readOnlyMemory.Span);
		Log($"着色器编译成功 VS={_vsBytecode.Length}B PS={readOnlyMemory.Length}B");
	}

	private static ID3D11Buffer CreateCb<T>() where T : unmanaged
	{
		BufferDescription description = new BufferDescription
		{
			ByteWidth = (uint)Marshal.SizeOf<T>(),
			Usage = ResourceUsage.Dynamic,
			BindFlags = BindFlags.ConstantBuffer,
			CPUAccessFlags = CpuAccessFlags.Write,
			MiscFlags = ResourceOptionFlags.None
		};
		return _device.CreateBuffer(in description);
	}

	private unsafe static void LoadModel(string path)
	{
		Path.GetExtension(path).ToLowerInvariant();
		Assimp api = Assimp.GetApi();
		Log("Assimp.ImportFile ...");
		Stopwatch stopwatch = Stopwatch.StartNew();
		Scene* ptr = api.ImportFile(path, (uint)(PostProcessSteps.Triangulate | PostProcessSteps.GenerateSmoothNormals | PostProcessSteps.FlipUVs | PostProcessSteps.MakeLeftHanded | PostProcessSteps.PreTransformVertices));
		stopwatch.Stop();
		if (ptr == null)
		{
			throw new InvalidOperationException("模型加载失败: " + api.GetErrorStringS());
		}
		Log($"Assimp 解析成功：Mesh={ptr->MNumMeshes}  材质={ptr->MNumMaterials}  耗时 {stopwatch.ElapsedMilliseconds} ms");
		string path2 = Path.GetDirectoryName(path) ?? "";
		List<MeshRawData> raws = new List<MeshRawData>((int)ptr->MNumMeshes);
		AssimpString assimpString = default;
		for (uint num = 0u; num < ptr->MNumMeshes; num++)
		{
			Mesh* ptr2 = ptr->MMeshes[num];
			if (ptr2->MNumVertices == 0 || ptr2->MNumFaces == 0)
			{
				continue;
			}
			Vertex[] array = new Vertex[ptr2->MNumVertices];
			for (uint num2 = 0u; num2 < ptr2->MNumVertices; num2++)
			{
				Vector3 position = ptr2->MVertices[num2];
				array[num2] = new Vertex
				{
					Position = position * _loadScale,
					Normal = ((ptr2->MNormals != null) ? ptr2->MNormals[num2] : new Vector3(0f, 1f, 0f)),
					TexCoord = ((ptr2->MTextureCoords[0] != null) ? new Vector2(ptr2->MTextureCoords[0][num2].X, ptr2->MTextureCoords[0][num2].Y) : Vector2.Zero)
				};
			}
			List<uint> list = new List<uint>((int)(ptr2->MNumFaces * 3));
			for (uint num3 = 0u; num3 < ptr2->MNumFaces; num3++)
			{
				Face face = ptr2->MFaces[num3];
				for (uint num4 = 0u; num4 < face.MNumIndices; num4++)
				{
					list.Add(face.MIndices[num4]);
				}
			}
			Vector4 diffuseColor = new Vector4(1f, 1f, 1f, 1f);
			string texPath = null;
			ID3D11ShaderResourceView embeddedSrv = null;
			if (ptr2->MMaterialIndex < ptr->MNumMaterials)
			{
				Material* ptr3 = ptr->MMaterials[ptr2->MMaterialIndex];
				fixed (byte* matKeyColorDiffuse = MatKeyColorDiffuse)
				{
					api.GetMaterialColor(ptr3, matKeyColorDiffuse, 0u, 0u, &diffuseColor);
				}
				if (api.GetMaterialTexture(ptr3, TextureType.TextureTypeDiffuse, 0u, &assimpString, null, null, null, null, null, null) == Return.ReturnSuccess)
				{
					string asString = assimpString.AsString;
					if (!string.IsNullOrEmpty(asString))
					{
						if (asString[0] == '*' && int.TryParse(asString.Substring(1), out int ti) && ti >= 0 && ti < (int)ptr->MNumTextures)
						{
							if (!_noTex) embeddedSrv = TryLoadEmbeddedTexture(ptr->MTextures[ti]);
						}
						else
						{
							string text = (Path.IsPathRooted(asString) ? asString : Path.Combine(path2, asString));
							if (System.IO.File.Exists(text))
							{
								texPath = text;
							}
						}
					}
				}
			}
			raws.Add(new MeshRawData
			{
				MeshIndex = (int)num,
				Verts = array,
				Indices = list.ToArray(),
				DiffuseColor = diffuseColor,
				TexPath = texPath,
				TexSrv = embeddedSrv
			});
		}
		Log($"阶段 1 完成：{raws.Count} 个 mesh 读入内存");
		Stopwatch stopwatch2 = Stopwatch.StartNew();
		int count = raws.Count;
		List<PartBuildData>[] results = new List<PartBuildData>[count];
		Parallel.For(0, count, new ParallelOptions
		{
			MaxDegreeOfParallelism = Environment.ProcessorCount
		}, (int i) =>
		{
			MeshRawData meshRawData2 = raws[i];
			List<PartBuildData> list3 = new List<PartBuildData>();
			ID3D11ShaderResourceView texSrv = meshRawData2.TexSrv;
			if (texSrv == null && !string.IsNullOrEmpty(meshRawData2.TexPath))
			{
				texSrv = _texPathCache.GetOrAdd(meshRawData2.TexPath, (string p) => TryLoadTexture(p));
			}
			List<(List<Vertex>, List<uint>)> splits = (meshRawData2.Indices.Length > 0)
                ? new List<(List<Vertex>, List<uint>)> { (meshRawData2.Verts.ToList(), meshRawData2.Indices.ToList()) }
                : SplitByConnectivity(meshRawData2.Verts, meshRawData2.Indices);
            foreach (var (list4, list5) in splits)
			{
				if (list4.Count != 0)
				{
					Vector3 bMin = new Vector3(float.MaxValue, float.MaxValue, float.MaxValue);
					Vector3 bMax = new Vector3(float.MinValue, float.MinValue, float.MinValue);
					foreach (Vertex item in list4)
					{
						if (item.Position.X < bMin.X)
						{
							bMin.X = item.Position.X;
						}
						if (item.Position.Y < bMin.Y)
						{
							bMin.Y = item.Position.Y;
						}
						if (item.Position.Z < bMin.Z)
						{
							bMin.Z = item.Position.Z;
						}
						if (item.Position.X > bMax.X)
						{
							bMax.X = item.Position.X;
						}
						if (item.Position.Y > bMax.Y)
						{
							bMax.Y = item.Position.Y;
						}
						if (item.Position.Z > bMax.Z)
						{
							bMax.Z = item.Position.Z;
						}
					}
					Vertex[] data = list4.ToArray();
					uint[] data2 = list5.ToArray();
					ID3D11Buffer vB = _device.CreateBuffer(data, BindFlags.VertexBuffer);
					ID3D11Buffer iB = _device.CreateBuffer(data2, BindFlags.IndexBuffer);
					list3.Add(new PartBuildData
					{
						MeshIndex = meshRawData2.MeshIndex,
						Verts = list4,
						Indices = list5,
						VB = vB,
						IB = iB,
						TexSrv = texSrv,
						DiffuseColor = meshRawData2.DiffuseColor,
						BMin = bMin,
						BMax = bMax
					});
				}
			}
			results[i] = list3;
		});
		stopwatch2.Stop();
		Log($"阶段 2 完成：并行拆分 + 创建 GPU buffer，耗时 {stopwatch2.ElapsedMilliseconds} ms");
		Vector3 vector = new Vector3(float.MaxValue, float.MaxValue, float.MaxValue);
		Vector3 vector2 = new Vector3(float.MinValue, float.MinValue, float.MinValue);
		for (int num5 = 0; num5 < count; num5++)
		{
			List<PartBuildData> list2 = results[num5];
			if (list2 == null)
			{
				continue;
			}
			foreach (PartBuildData item2 in list2)
			{
				if (item2.BMin.X < vector.X)
				{
					vector.X = item2.BMin.X;
				}
				if (item2.BMin.Y < vector.Y)
				{
					vector.Y = item2.BMin.Y;
				}
				if (item2.BMin.Z < vector.Z)
				{
					vector.Z = item2.BMin.Z;
				}
				if (item2.BMax.X > vector2.X)
				{
					vector2.X = item2.BMax.X;
				}
				if (item2.BMax.Y > vector2.Y)
				{
					vector2.Y = item2.BMax.Y;
				}
				if (item2.BMax.Z > vector2.Z)
				{
					vector2.Z = item2.BMax.Z;
				}
				int count2 = Parts.Count;
				MeshPart meshPart = new MeshPart
				{
					Id = count2,
					MeshIndex = item2.MeshIndex,
					Name = $"Mesh{item2.MeshIndex}_P{count2}",
					VertexBuffer = item2.VB,
					IndexBuffer = item2.IB,
					IndexCount = item2.Indices.Count,
					VertexCount = item2.Verts.Count,
					CpuPositions = item2.Verts.Select((Vertex v) => v.Position).ToArray(),
					CpuVerts = item2.Verts.ToArray(),
					CpuIndices = item2.Indices.ToArray(),
					DiffuseColor = ((item2.TexSrv != null) ? new Vector4(1f, 1f, 1f, 1f) : item2.DiffuseColor),
					DiffuseSrv = item2.TexSrv,
					TriStartGlobal = g_tris.Count
				};
				if (meshPart.DiffuseSrv == null && meshPart.DiffuseColor == new Vector4(1f, 1f, 1f, 1f))
				{
					Random random = new Random(count2 * 7919 + 13);
					meshPart.DiffuseColor = new Vector4(0.4f + (float)random.NextDouble() * 0.55f, 0.4f + (float)random.NextDouble() * 0.55f, 0.4f + (float)random.NextDouble() * 0.55f, 1f);
				}
				for (int num6 = 0; num6 < meshPart.IndexCount / 3; num6++)
				{
					g_tris.Add(new GlobalTri
					{
						PartId = count2,
						LocalTri = num6
					});
				}
				if (meshPart.CpuPositions.Length > 0)
				{
					Vector3 bmin = new Vector3(float.MaxValue);
					Vector3 bmax = new Vector3(float.MinValue);
					foreach (Vector3 cp in meshPart.CpuPositions)
					{
						bmin = Vector3.Min(bmin, cp);
						bmax = Vector3.Max(bmax, cp);
					}
					meshPart.BoundsCenter = (bmin + bmax) * 0.5f;
					float r = 0f;
					foreach (Vector3 cp in meshPart.CpuPositions)
						r = MathF.Max(r, Vector3.Distance(cp, meshPart.BoundsCenter));
					meshPart.BoundsRadius = MathF.Max(r, 1e-4f);
				}
				Parts.Add(meshPart);
			}
		}
		for (int num7 = 0; num7 < count; num7++)
		{
			MeshRawData meshRawData = raws[num7];
			int value = results[num7]?.Count ?? 0;
			Log($"Mesh[{meshRawData.MeshIndex}] → {value} 个连通分量，三角形 {meshRawData.Indices.Length / 3}");
		}
		if (Parts.Count > 0 && vector.X < float.MaxValue)
		{
			_modelMin = vector;
			_modelCenter = (vector + vector2) * 0.5f;
			_modelRadius = MathF.Max((vector2 - vector).Length() * 0.5f, 0.1f);
			Log($"包围盒 min={vector}  max={vector2}");
		}
		_allPartsIdentity = Parts.Count > 0 && Parts.All(p => p.Translation == Vector3.Zero);
		if (_allPartsIdentity && Parts.Count > 0)
		{
			var radii = Parts.Select(p => p.BoundsRadius).OrderBy(r => r).ToArray();
			float medianR = radii[radii.Length / 2];
			Vector3 rmin = new Vector3(float.MaxValue);
			Vector3 rmax = new Vector3(float.MinValue);
			int kept = 0;
			foreach (MeshPart rp in Parts)
			{
				if (medianR > 0 && rp.BoundsRadius > medianR * 20f) { /* 保留大地形/大建筑，不再隐藏 */ }
				rmin = Vector3.Min(rmin, rp.BoundsCenter - new Vector3(rp.BoundsRadius));
				rmax = Vector3.Max(rmax, rp.BoundsCenter + new Vector3(rp.BoundsRadius));
				kept++;
			}
			if (kept > 0)
			{
				_modelMin = rmin;
				_modelCenter = (rmin + rmax) * 0.5f;
				_modelRadius = MathF.Max((rmax - rmin).Length() * 0.5f, 0.1f);
				Log($"稳健包围盒（剔除 {Parts.Count - kept} 个异常件）：min={rmin} max={rmax} 半径={_modelRadius:F1}");
				var bottoms = Parts.Where(p => !p.Hidden).Select(p => p.BoundsCenter.Y - p.BoundsRadius).OrderBy(v => v).ToArray();
				if (bottoms.Length > 0) _groundY = bottoms[Math.Min(bottoms.Length - 1, bottoms.Length / 10)];
			}
		}
		if (g_tris.Count <= 2000000)
		{
			Stopwatch stopwatch3 = Stopwatch.StartNew();
			BuildAdjacency();
			stopwatch3.Stop();
			Log($"邻接表构建耗时 {stopwatch3.ElapsedMilliseconds} ms");
		}
		else
		{
			g_triNeighbors = null;
			foreach (MeshPart mp in Parts) mp.CpuVerts = null;
			Log($"三角形数 {g_tris.Count} 超过 200 万，跳过邻接表并释放 CpuVerts 以节省内存");
		}
	}

	private static void LoadModelViaFbxSdk(string path)
	{
		Log("使用 FBX SDK 加载 FBX...");
		string text = Path.Combine(AppContext.BaseDirectory, "ModelLoader.dll");
		if (!System.IO.File.Exists(text))
		{
			text = Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData), "ModelViewerApp", "native", "ModelLoader.dll");
		}
		if (!System.IO.File.Exists(text))
		{
			Log("!!! 找不到 ModelLoader.dll：" + text);
			MessageBox.Show("找不到 ModelLoader.dll。", "错误", MessageBoxButtons.OK, MessageBoxIcon.Hand);
			return;
		}
		try
		{
			NativeLibrary.Load(text);
		}
		catch (Exception ex)
		{
			Log("NativeLibrary.Load 失败: " + ex.Message);
		}
		if (NativeFbx.ML_LoadFBX(path, out var outModel) != 0 || outModel == IntPtr.Zero)
		{
			string text2 = Marshal.PtrToStringUTF8(NativeFbx.ML_GetLastError()) ?? "unknown";
			Log("!!! ML_LoadFBX 失败：" + text2);
			MessageBox.Show("FBX 加载失败：" + text2, "错误", MessageBoxButtons.OK, MessageBoxIcon.Hand);
			return;
		}
		try
		{
			NativeFbx.MLModel model = Marshal.PtrToStructure<NativeFbx.MLModel>(outModel);
			Log($"FBX SDK 解析成功：顶点={model.vertexCount}  索引={model.indexCount}  子网格={model.subMeshCount}  材质={model.materialCount}");
			if (model.vertexCount == 0)
			{
				Log("!!! 模型没有顶点。");
				return;
			}
			Vertex[] verts = new Vertex[model.vertexCount];
			int num = Marshal.SizeOf<NativeFbx.MLVertex>();
			for (int i = 0; i < (int)model.vertexCount; i++)
			{
				NativeFbx.MLVertex mLVertex = Marshal.PtrToStructure<NativeFbx.MLVertex>(model.vertices + i * num);
				verts[i] = new Vertex
				{
					Position = new Vector3(mLVertex.px, mLVertex.py, mLVertex.pz),
					Normal = new Vector3(mLVertex.nx, mLVertex.ny, mLVertex.nz),
					TexCoord = new Vector2(mLVertex.u, mLVertex.v)
				};
			}
			uint[] indices = new uint[model.indexCount];
			for (int j = 0; j < (int)model.indexCount; j++)
			{
				indices[j] = (uint)Marshal.ReadInt32(model.indices, j * 4);
			}
			NativeFbx.MLMaterial[] mats = new NativeFbx.MLMaterial[model.materialCount];
			int num2 = Marshal.SizeOf<NativeFbx.MLMaterial>();
			for (int k = 0; k < (int)model.materialCount; k++)
			{
				mats[k] = Marshal.PtrToStructure<NativeFbx.MLMaterial>(model.materials + k * num2);
			}
			string[] texPaths = new string[model.materialCount];
			string dir = Path.GetDirectoryName(path) ?? "";
			for (int l = 0; l < (int)model.materialCount; l++)
			{
				nint num3 = Marshal.ReadIntPtr(model.texturePaths, l * IntPtr.Size);
				if (num3 != IntPtr.Zero)
				{
					texPaths[l] = Marshal.PtrToStringUTF8(num3);
				}
			}
			NativeFbx.MLSubMesh[] subs = new NativeFbx.MLSubMesh[model.subMeshCount];
			int num4 = Marshal.SizeOf<NativeFbx.MLSubMesh>();
			for (int m = 0; m < (int)model.subMeshCount; m++)
			{
				subs[m] = Marshal.PtrToStructure<NativeFbx.MLSubMesh>(model.subMeshes + m * num4);
			}
			Vector3 vector = new Vector3(model.bminX, model.bminY, model.bminZ);
			Vector3 vector2 = new Vector3(model.bmaxX, model.bmaxY, model.bmaxZ);
			PartBuildData[] partsData = new PartBuildData[model.subMeshCount];
			Parallel.For(0, (int)model.subMeshCount, new ParallelOptions
			{
				MaxDegreeOfParallelism = Environment.ProcessorCount
			}, (int si) =>
			{
				NativeFbx.MLSubMesh mLSubMesh = subs[si];
				if (mLSubMesh.indexCount != 0)
				{
					List<Vertex> list = new List<Vertex>();
					List<uint> list2 = new List<uint>();
					Dictionary<uint, uint> dictionary = new Dictionary<uint, uint>();
					for (uint num8 = 0u; num8 < mLSubMesh.indexCount; num8++)
					{
						uint num9 = indices[mLSubMesh.startIndex + num8];
						if (!dictionary.TryGetValue(num9, out var value))
						{
							value = (dictionary[num9] = (uint)list.Count);
							list.Add(verts[num9]);
						}
						list2.Add(value);
					}
					Vector4 vector3 = new Vector4(1f, 1f, 1f, 1f);
					ID3D11ShaderResourceView iD3D11ShaderResourceView = null;
					if (mLSubMesh.materialIndex < model.materialCount)
					{
						NativeFbx.MLMaterial mLMaterial = mats[mLSubMesh.materialIndex];
						vector3 = new Vector4(mLMaterial.d0, mLMaterial.d1, mLMaterial.d2, mLMaterial.d3);
						string text3 = texPaths[mLSubMesh.materialIndex];
						if (!string.IsNullOrEmpty(text3))
						{
							string text4 = (Path.IsPathRooted(text3) ? text3 : Path.Combine(dir, text3));
							if (System.IO.File.Exists(text4))
							{
								iD3D11ShaderResourceView = _texPathCache.GetOrAdd(text4, (string p) => TryLoadTexture(p));
							}
						}
					}
					Vertex[] data = list.ToArray();
					uint[] data2 = list2.ToArray();
					ID3D11Buffer vB = _device.CreateBuffer(data, BindFlags.VertexBuffer);
					ID3D11Buffer iB = _device.CreateBuffer(data2, BindFlags.IndexBuffer);
					partsData[si] = new PartBuildData
					{
						MeshIndex = si,
						Verts = list,
						Indices = list2,
						VB = vB,
						IB = iB,
						TexSrv = iD3D11ShaderResourceView,
						DiffuseColor = ((iD3D11ShaderResourceView != null) ? new Vector4(1f, 1f, 1f, 1f) : vector3),
						BMin = Vector3.Zero,
						BMax = Vector3.Zero
					};
				}
			});
			int num5 = 0;
			for (int num6 = 0; num6 < (int)model.subMeshCount; num6++)
			{
				PartBuildData partBuildData = partsData[num6];
				if (partBuildData != null)
				{
					MeshPart meshPart = new MeshPart
					{
						Id = num5,
						MeshIndex = partBuildData.MeshIndex,
						Name = $"FBX_Sub{num6}",
						VertexBuffer = partBuildData.VB,
						IndexBuffer = partBuildData.IB,
						IndexCount = partBuildData.Indices.Count,
						VertexCount = partBuildData.Verts.Count,
						CpuPositions = partBuildData.Verts.Select((Vertex v) => v.Position).ToArray(),
						CpuIndices = partBuildData.Indices.ToArray(),
						DiffuseColor = partBuildData.DiffuseColor,
						DiffuseSrv = partBuildData.TexSrv,
						TriStartGlobal = g_tris.Count
					};
					if (meshPart.DiffuseSrv == null && meshPart.DiffuseColor == new Vector4(1f, 1f, 1f, 1f))
					{
						Random random = new Random(num5 * 7919 + 13);
						meshPart.DiffuseColor = new Vector4(0.4f + (float)random.NextDouble() * 0.55f, 0.4f + (float)random.NextDouble() * 0.55f, 0.4f + (float)random.NextDouble() * 0.55f, 1f);
					}
					for (int num7 = 0; num7 < meshPart.IndexCount / 3; num7++)
					{
						g_tris.Add(new GlobalTri
						{
							PartId = num5,
							LocalTri = num7
						});
					}
					Parts.Add(meshPart);
					num5++;
					Log($"FBX SubMesh[{num6}] '{meshPart.Name}' → 顶点={meshPart.VertexCount}, 三角={meshPart.IndexCount / 3}, 贴图={((partBuildData.TexSrv != null) ? "有" : "无")}");
				}
			}
			_modelCenter = (vector + vector2) * 0.5f;
			_modelRadius = MathF.Max((vector2 - vector).Length() * 0.5f, 0.1f);
			BuildAdjacency();
		}
		finally
		{
			NativeFbx.ML_FreeModel(outModel);
		}
	}

	private static List<(List<Vertex>, List<uint>)> SplitByConnectivity(Vertex[] verts, uint[] indices)
	{
		int num = verts.Length;
		Dictionary<(long, long, long), int> dictionary = new Dictionary<(long, long, long), int>(num);
		int[] array = new int[num];
		for (int i = 0; i < num; i++)
		{
			(long, long, long) key = QuantizePos(verts[i].Position);
			if (!dictionary.TryGetValue(key, out var value))
			{
				value = (dictionary[key] = dictionary.Count);
			}
			array[i] = value;
		}
		int count2 = dictionary.Count;
		if (count2 == 0)
		{
			return new List<(List<Vertex>, List<uint>)>();
		}
		int[] parent = new int[count2];
		for (int j = 0; j < count2; j++)
		{
			parent[j] = j;
		}
		for (int k = 0; k < indices.Length; k += 3)
		{
			Union(array[indices[k]], array[indices[k + 1]]);
			Union(array[indices[k]], array[indices[k + 2]]);
		}
		Dictionary<int, List<int>> dictionary2 = new Dictionary<int, List<int>>();
		for (int l = 0; l < indices.Length; l += 3)
		{
			int key2 = Find(array[indices[l]]);
			if (!dictionary2.TryGetValue(key2, out var value2))
			{
				value2 = (dictionary2[key2] = new List<int>());
			}
			value2.Add(l / 3);
		}
		List<(List<Vertex>, List<uint>)> list2 = new List<(List<Vertex>, List<uint>)>();
		foreach (KeyValuePair<int, List<int>> item in dictionary2)
		{
			Dictionary<uint, uint> dictionary3 = new Dictionary<uint, uint>();
			List<Vertex> list3 = new List<Vertex>();
			List<uint> list4 = new List<uint>();
			foreach (int item2 in item.Value)
			{
				for (int m = 0; m < 3; m++)
				{
					uint num2 = indices[item2 * 3 + m];
					if (!dictionary3.TryGetValue(num2, out var value3))
					{
						value3 = (dictionary3[num2] = (uint)list3.Count);
						list3.Add(verts[num2]);
					}
					list4.Add(value3);
				}
			}
			list2.Add((list3, list4));
		}
		return list2;
		int Find(int x)
		{
			while (parent[x] != x)
			{
				parent[x] = parent[parent[x]];
				x = parent[x];
			}
			return x;
		}
		void Union(int a, int b)
		{
			int num3 = Find(a);
			int num4 = Find(b);
			if (num3 != num4)
			{
				parent[num3] = num4;
			}
		}
	}

	private static (long, long, long) QuantizePos(Vector3 p)
	{
		int num = BitConverter.SingleToInt32Bits(p.X);
		int num2 = BitConverter.SingleToInt32Bits(p.Y);
		int num3 = BitConverter.SingleToInt32Bits(p.Z);
		return (num, num2, num3);
	}

	private static void BuildAdjacency()
	{
		g_triNeighbors = new List<int>[g_tris.Count];
		for (int i = 0; i < g_tris.Count; i++)
		{
			g_triNeighbors[i] = new List<int>();
		}
		int num = 0;
		for (int j = 0; j < Parts.Count; j++)
		{
			MeshPart part = Parts[j];
			Dictionary<((long, long, long), (long, long, long)), List<int>> edgeMap = new Dictionary<((long, long, long), (long, long, long)), List<int>>();
			int num2 = part.IndexCount / 3;
			for (int k = 0; k < num2; k++)
			{
				uint num3 = part.CpuIndices[k * 3];
				uint num4 = part.CpuIndices[k * 3 + 1];
				uint num5 = part.CpuIndices[k * 3 + 2];
				AddEdge(num3, num4, k);
				AddEdge(num4, num5, k);
				AddEdge(num5, num3, k);
			}
			int num6 = 0;
			foreach (KeyValuePair<((long, long, long), (long, long, long)), List<int>> item in edgeMap)
			{
				List<int> value = item.Value;
				if (value.Count < 2)
				{
					continue;
				}
				num6++;
				for (int l = 0; l < value.Count; l++)
				{
					for (int m = l + 1; m < value.Count; m++)
					{
						int num7 = part.TriStartGlobal + value[l];
						int num8 = part.TriStartGlobal + value[m];
						g_triNeighbors[num7].Add(num8);
						g_triNeighbors[num8].Add(num7);
					}
				}
			}
			num += num6;
			void AddEdge(uint ia, uint ib, int localTri)
			{
				(long, long, long) tuple = QuantizePos(part.CpuPositions[ia]);
				(long, long, long) tuple2 = QuantizePos(part.CpuPositions[ib]);
				((long, long, long), (long, long, long)) key = ((tuple.CompareTo(tuple2) <= 0) ? (tuple, tuple2) : (tuple2, tuple));
				if (!edgeMap.TryGetValue(key, out var value2))
				{
					value2 = (edgeMap[key] = new List<int>());
				}
				value2.Add(localTri);
			}
		}
		int num9 = 0;
		for (int n = 0; n < g_triNeighbors.Length; n++)
		{
			if (g_triNeighbors[n].Count == 0)
			{
				num9++;
			}
		}
		Log($"邻接表构建完成：共享边 {num}，孤立三角形 {num9} / {g_tris.Count}");
	}

	private static ID3D11ShaderResourceView TryLoadTexture(string path)
	{
		if (string.IsNullOrEmpty(path) || !System.IO.File.Exists(path))
		{
			return null;
		}
		try
		{
			using Bitmap bitmap = new Bitmap(path);
			Rectangle rect = new Rectangle(0, 0, bitmap.Width, bitmap.Height);
			BitmapData bitmapData = bitmap.LockBits(rect, ImageLockMode.ReadOnly, PixelFormat.Format32bppArgb);
			try
			{
				Texture2DDescription description = new Texture2DDescription
				{
					Width = (uint)bitmap.Width,
					Height = (uint)bitmap.Height,
					MipLevels = 1u,
					ArraySize = 1u,
					Format = Format.B8G8R8A8_UNorm,
					SampleDescription = new SampleDescription(1u, 0u),
					Usage = ResourceUsage.Immutable,
					BindFlags = BindFlags.ShaderResource,
					CPUAccessFlags = CpuAccessFlags.None,
					MiscFlags = ResourceOptionFlags.None
				};
				SubresourceData subresourceData = new SubresourceData(bitmapData.Scan0, (uint)bitmapData.Stride);
				using ID3D11Texture2D resource = _device.CreateTexture2D(in description, new SubresourceData[1] { subresourceData });
				return _device.CreateShaderResourceView(resource);
			}
			finally
			{
				bitmap.UnlockBits(bitmapData);
			}
		}
		catch (Exception ex)
		{
			Log("贴图异常：" + ex.Message);
			return null;
		}
	}

	private static ID3D11ShaderResourceView CreateSrvFromBitmap(Bitmap bitmap)
	{
		if (_texMax > 0 && (bitmap.Width > _texMax || bitmap.Height > _texMax))
		{
			float ratio = MathF.Min((float)_texMax / bitmap.Width, (float)_texMax / bitmap.Height);
			int nw = Math.Max(1, (int)(bitmap.Width * ratio));
			int nh = Math.Max(1, (int)(bitmap.Height * ratio));
			using Bitmap resized = new Bitmap(nw, nh, PixelFormat.Format32bppArgb);
			using (Graphics g = Graphics.FromImage(resized))
			{
				g.InterpolationMode = System.Drawing.Drawing2D.InterpolationMode.HighQualityBilinear;
				g.DrawImage(bitmap, 0, 0, nw, nh);
			}
			return CreateSrvFromBitmap(resized);
		}
		Rectangle rect = new Rectangle(0, 0, bitmap.Width, bitmap.Height);
		BitmapData bitmapData = bitmap.LockBits(rect, ImageLockMode.ReadOnly, PixelFormat.Format32bppArgb);
		try
		{
			Texture2DDescription description = new Texture2DDescription
			{
				Width = (uint)bitmap.Width,
				Height = (uint)bitmap.Height,
				MipLevels = 1u,
				ArraySize = 1u,
				Format = Format.B8G8R8A8_UNorm,
				SampleDescription = new SampleDescription(1u, 0u),
				Usage = ResourceUsage.Immutable,
				BindFlags = BindFlags.ShaderResource,
				CPUAccessFlags = CpuAccessFlags.None,
				MiscFlags = ResourceOptionFlags.None
			};
			SubresourceData subresourceData = new SubresourceData(bitmapData.Scan0, (uint)bitmapData.Stride);
			using ID3D11Texture2D resource = _device.CreateTexture2D(in description, new SubresourceData[1] { subresourceData });
			return _device.CreateShaderResourceView(resource);
		}
		finally
		{
			bitmap.UnlockBits(bitmapData);
		}
	}

	private unsafe static ID3D11ShaderResourceView TryLoadEmbeddedTexture(Texture* tex)
	{
		try
		{
			if (tex == null)
			{
				return null;
			}
			if (tex->MHeight == 0u)
			{
				int len = (int)tex->MWidth;
				if (len <= 0 || tex->PcData == null)
				{
					return null;
				}
				byte[] bytes = new byte[len];
				Marshal.Copy((IntPtr)tex->PcData, bytes, 0, len);
				using MemoryStream ms = new MemoryStream(bytes);
				using Bitmap bmp = new Bitmap(ms);
				return CreateSrvFromBitmap(bmp);
			}
			int w = (int)tex->MWidth;
			int h = (int)tex->MHeight;
			if (w <= 0 || h <= 0 || tex->PcData == null)
			{
				return null;
			}
			using Bitmap raw = new Bitmap(w, h, PixelFormat.Format32bppArgb);
			Rectangle rect = new Rectangle(0, 0, w, h);
			BitmapData data = raw.LockBits(rect, ImageLockMode.WriteOnly, PixelFormat.Format32bppArgb);
			try
			{
				for (int y = 0; y < h; y++)
				{
					byte* dst = (byte*)data.Scan0 + y * data.Stride;
					byte* src = (byte*)tex->PcData + (h - 1 - y) * w * 4;
					for (int x = 0; x < w * 4; x++)
					{
						dst[x] = src[x];
					}
				}
			}
			finally
			{
				raw.UnlockBits(data);
			}
			return CreateSrvFromBitmap(raw);
		}
		catch (Exception ex)
		{
			Log("内嵌贴图异常：" + ex.Message);
			return null;
		}
	}

	private static unsafe void BuildGrid()
	{
		_gridCount = 0;
		if (_gridVB != null)
		{
			_gridVB.Dispose();
			_gridVB = null;
		}
		if (_device == null)
		{
			return;
		}
		float extent = MathF.Max(_modelRadius * 3f, 50f);
		float step = MathF.Max(1f, MathF.Round(extent / 40f));
		extent = step * 40f;
		List<GridVertex> verts = new List<GridVertex>();
		Vector4 gray = new Vector4(0.30f, 0.30f, 0.32f, 1f);
		Vector4 gray5 = new Vector4(0.44f, 0.44f, 0.47f, 1f);
		Vector4 xcol = new Vector4(0.85f, 0.25f, 0.25f, 1f);
		Vector4 zcol = new Vector4(0.25f, 0.45f, 0.95f, 1f);
		for (float x = -extent; x <= extent + 0.001f; x += step)
		{
			bool axis = MathF.Abs(x) < 0.001f;
			bool major = MathF.Abs(MathF.IEEERemainder(x, step * 5f)) < 0.001f;
			Vector4 c = (axis ? zcol : (major ? gray5 : gray));
			verts.Add(new GridVertex
			{
				Pos = new Vector3(x, 0f, -extent),
				Col = c
			});
			verts.Add(new GridVertex
			{
				Pos = new Vector3(x, 0f, extent),
				Col = c
			});
		}
		for (float z = -extent; z <= extent + 0.001f; z += step)
		{
			bool axis = MathF.Abs(z) < 0.001f;
			bool major = MathF.Abs(MathF.IEEERemainder(z, step * 5f)) < 0.001f;
			Vector4 c = (axis ? xcol : (major ? gray5 : gray));
			verts.Add(new GridVertex
			{
				Pos = new Vector3(-extent, 0f, z),
				Col = c
			});
			verts.Add(new GridVertex
			{
				Pos = new Vector3(extent, 0f, z),
				Col = c
			});
		}
		_gridCount = verts.Count;
		_gridVB = _device.CreateBuffer(verts.ToArray(), BindFlags.VertexBuffer);
	}

	private static void RenderGrid(Matrix4x4 view, Matrix4x4 proj)
	{
		if (_gridVB == null || _gridCount == 0 || _gridVs == null)
		{
			return;
		}
		UpdateCb<CBTransform>(_cbTransform, new CBTransform
		{
			World = Matrix4x4.Identity,
			View = Matrix4x4.Transpose(view),
			Proj = Matrix4x4.Transpose(proj)
		});
		_ctx.IASetInputLayout(_gridLayout);
		_ctx.IASetPrimitiveTopology(PrimitiveTopology.LineList);
		_ctx.VSSetShader(_gridVs);
		_ctx.PSSetShader(_gridPs);
		_ctx.PSSetShaderResource(0u, null);
		uint stride = (uint)Marshal.SizeOf<GridVertex>();
		_ctx.IASetVertexBuffer(0u, _gridVB, stride);
		_ctx.Draw((uint)_gridCount, 0u);
	}

	private static void Render()
	{
		_fpsFrameCount++;
		double totalSeconds = Clock.Elapsed.TotalSeconds;
		if (totalSeconds - _fpsLastUpdate >= 1.0)
		{
			_currentFps = (double)_fpsFrameCount / (totalSeconds - _fpsLastUpdate);
			_fpsFrameCount = 0;
			_fpsLastUpdate = totalSeconds;
			Log($"FPS = {_currentFps:F1}  速度 = {GetBaseMoveSpeed() * _moveMultiplier:F1}/秒 ({_moveMultiplier}x)  相机={_camPos}");
			try
			{
				_form.Text = $"模型查看器 | FPS {_currentFps:F0} | 拖拽导入/贴图 | Ctrl+L 加三角 | Ctrl+K 顶点拖拽 | Ctrl+S 导出 | Ctrl+P 翻转 | Ctrl+O 右转90° | 左键点选 | Alt+V/B | T 贴图 | R 复位 | Esc 退出";
			}
			catch
			{
			}
		}
		_ctx.OMSetRenderTargets(_rtv, _dsv);
		_ctx.RSSetViewport(new Viewport(0f, 0f, 1280f, 720f, 0f, 1f));
		_ctx.RSSetState(_raster);
		_ctx.OMSetDepthStencilState(_depthState);
		_ctx.ClearRenderTargetView(_rtv, new Color4(0.1f, 0.1f, 0.15f));
		_ctx.ClearDepthStencilView(_dsv, DepthStencilClearFlags.Depth | DepthStencilClearFlags.Stencil, 1f, 0);
		if (Parts.Count == 0)
		{
			Matrix4x4 viewEmpty = GetView();
			Matrix4x4 projEmpty = GetProj();
			RenderGrid(viewEmpty, projEmpty);
			_swapChain.Present(1u, PresentFlags.None);
			return;
		}
		Matrix4x4 globalWorld = GetGlobalWorld();
		Matrix4x4 view = GetView();
		Matrix4x4 proj = GetProj();
		ID3D11Buffer cbLight = _cbLight;
		CBLight data = new CBLight
		{
			LightDir = new Vector4(0.5f, -1f, 0.5f, 0f),
			LightColor = new Vector4(1f, 1f, 1f, 1f),
			AmbientColor = new Vector4(0.55f, 0.55f, 0.6f, 1f),
			CamPos = new Vector4(_camPos, 1f)
		};
		UpdateCb(cbLight, in data);
		_ctx.VSSetConstantBuffer(0u, _cbTransform);
		_ctx.PSSetConstantBuffer(1u, _cbLight);
		_ctx.IASetInputLayout(_layout);
		_ctx.IASetPrimitiveTopology(PrimitiveTopology.TriangleList);
		_ctx.VSSetShader(_vs);
		_ctx.PSSetShader(_ps);
		_ctx.PSSetSampler(0u, _sampler);
		bool baked = _allPartsIdentity;
		if (baked)
		{
			UpdateCb<CBTransform>(_cbTransform, new CBTransform
			{
				World = Matrix4x4.Transpose(globalWorld),
				View = Matrix4x4.Transpose(view),
				Proj = Matrix4x4.Transpose(proj)
			});
			UpdateCb<CBMaterial>(_cbMaterial, new CBMaterial
			{
				Diffuse = new Vector4(1f, 1f, 1f, 1f),
				Specular = new Vector4(0.3f, 0.3f, 0.3f, 1f),
				Shininess = 32f
			});
			_ctx.PSSetConstantBuffer(2u, _cbMaterial);
		}
		foreach (MeshPart part in Parts)
		{
			if (part.Hidden) continue;
			Matrix4x4 world = part.GetLocalTransform() * globalWorld;
			Vector3 wc = Vector3.Transform(part.BoundsCenter, world);
			float dist = MathF.Sqrt(Vector3.DistanceSquared(wc, _camPos));
			float screenSize = part.BoundsRadius / MathF.Max(dist, 0.001f);
			float lodCut = 0.0f;
			if (screenSize < lodCut)
			{
				continue;
			}
			if (!baked)
			{
				UpdateCb<CBTransform>(_cbTransform, new CBTransform
				{
					World = Matrix4x4.Transpose(world),
					View = Matrix4x4.Transpose(view),
					Proj = Matrix4x4.Transpose(proj)
				});
				UpdateCb<CBMaterial>(_cbMaterial, new CBMaterial
				{
					Diffuse = part.DiffuseColor,
					Specular = new Vector4(0.3f, 0.3f, 0.3f, 1f),
					Shininess = 32f
				});
				_ctx.PSSetConstantBuffer(2u, _cbMaterial);
			}
			uint stride = (uint)Marshal.SizeOf<Vertex>();
			_ctx.IASetVertexBuffer(0u, part.VertexBuffer, stride);
			_ctx.IASetIndexBuffer(part.IndexBuffer, Format.R32_UInt, 0u);
			_ctx.PSSetShaderResource(0u, part.DiffuseSrv ?? _whiteSrv);
			_ctx.DrawIndexed((uint)part.IndexCount, 0u, 0);
		}
		RenderGrid(view, proj);
		RenderHighlight(globalWorld, view, proj);
		_swapChain.Present(1u, PresentFlags.None);
	}

	private unsafe static void RenderHighlight(Matrix4x4 globalWorld, Matrix4x4 view, Matrix4x4 proj)
	{
		if (g_selectedTris.Count == 0 || g_selectedTris.Count > 300000)
		{
			return;
		}
		if (_hlDirty)
		{
			int[] triArr = g_selectedTris.ToArray();
			int num = triArr.Length;
			Vertex[] verts = new Vertex[num * 3];
			uint[] indices = new uint[num * 3];
			if (num >= 5000)
			{
				Parallel.For(0, num, new ParallelOptions
				{
					MaxDegreeOfParallelism = Environment.ProcessorCount
				}, (int i) =>
				{
					int index2 = triArr[i];
					GlobalTri globalTri2 = g_tris[index2];
					MeshPart meshPart2 = Parts[globalTri2.PartId];
					Matrix4x4 matrix2 = meshPart2.GetLocalTransform() * globalWorld;
					int num6 = i * 3;
					for (int j = 0; j < 3; j++)
					{
						uint num7 = meshPart2.CpuIndices[globalTri2.LocalTri * 3 + j];
						verts[num6 + j] = new Vertex
						{
							Position = Vector3.Transform(meshPart2.CpuPositions[num7], matrix2),
							Normal = new Vector3(0f, 1f, 0f),
							TexCoord = Vector2.Zero
						};
						indices[num6 + j] = (uint)(num6 + j);
					}
				});
			}
			else
			{
				for (int num2 = 0; num2 < num; num2++)
				{
					int index = triArr[num2];
					GlobalTri globalTri = g_tris[index];
					MeshPart meshPart = Parts[globalTri.PartId];
					Matrix4x4 matrix = meshPart.GetLocalTransform() * globalWorld;
					int num3 = num2 * 3;
					for (int num4 = 0; num4 < 3; num4++)
					{
						uint num5 = meshPart.CpuIndices[globalTri.LocalTri * 3 + num4];
						verts[num3 + num4] = new Vertex
						{
							Position = Vector3.Transform(meshPart.CpuPositions[num5], matrix),
							Normal = new Vector3(0f, 1f, 0f),
							TexCoord = Vector2.Zero
						};
						indices[num3 + num4] = (uint)(num3 + num4);
					}
				}
			}
			if (_hlVertexCap < verts.Length)
			{
				_hlVertexBuffer?.Dispose();
				_hlVertexCap = Math.Max(verts.Length * 2, 4096);
				BufferDescription description = new BufferDescription
				{
					ByteWidth = (uint)(_hlVertexCap * sizeof(Vertex)),
					Usage = ResourceUsage.Dynamic,
					BindFlags = BindFlags.VertexBuffer,
					CPUAccessFlags = CpuAccessFlags.Write,
					MiscFlags = ResourceOptionFlags.None
				};
				_hlVertexBuffer = _device.CreateBuffer(in description);
			}
			if (_hlIndexCap < indices.Length)
			{
				_hlIndexBuffer?.Dispose();
				_hlIndexCap = Math.Max(indices.Length * 2, 4096);
				BufferDescription description2 = new BufferDescription
				{
					ByteWidth = (uint)(_hlIndexCap * 4),
					Usage = ResourceUsage.Dynamic,
					BindFlags = BindFlags.IndexBuffer,
					CPUAccessFlags = CpuAccessFlags.Write,
					MiscFlags = ResourceOptionFlags.None
				};
				_hlIndexBuffer = _device.CreateBuffer(in description2);
			}
			MappedSubresource mappedSubresource = _ctx.Map(_hlVertexBuffer, 0u, MapMode.WriteDiscard);
			fixed (Vertex* source = verts)
			{
				System.Buffer.MemoryCopy(source, (void*)mappedSubresource.DataPointer, (long)verts.Length * (long)sizeof(Vertex), (long)verts.Length * (long)sizeof(Vertex));
			}
			_ctx.Unmap(_hlVertexBuffer, 0u);
			MappedSubresource mappedSubresource2 = _ctx.Map(_hlIndexBuffer, 0u, MapMode.WriteDiscard);
			fixed (uint* source2 = indices)
			{
				System.Buffer.MemoryCopy(source2, (void*)mappedSubresource2.DataPointer, (long)indices.Length * 4L, (long)indices.Length * 4L);
			}
			_ctx.Unmap(_hlIndexBuffer, 0u);
			_hlVertexCount = verts.Length;
			_hlIndexCount = indices.Length;
			_hlDirty = false;
		}
		if (!(_hlVertexBuffer == null) && !(_hlIndexBuffer == null) && _hlIndexCount != 0)
		{
			ID3D11Buffer cbTransform = _cbTransform;
			CBTransform data = new CBTransform
			{
				World = Matrix4x4.Identity,
				View = Matrix4x4.Transpose(view),
				Proj = Matrix4x4.Transpose(proj)
			};
			UpdateCb(cbTransform, in data);
			ID3D11Buffer cbMaterial = _cbMaterial;
			CBMaterial data2 = new CBMaterial
			{
				Diffuse = new Vector4(1f, 0.1f, 0.05f, 1f),
				Specular = new Vector4(0f, 0f, 0f, 0f),
				Shininess = 1f
			};
			UpdateCb(cbMaterial, in data2);
			_ctx.PSSetConstantBuffer(2u, _cbMaterial);
			_ctx.OMSetDepthStencilState(_depthStateLessEqual);
			uint stride = (uint)Marshal.SizeOf<Vertex>();
			_ctx.IASetVertexBuffer(0u, _hlVertexBuffer, stride);
			_ctx.IASetIndexBuffer(_hlIndexBuffer, Format.R32_UInt, 0u);
			_ctx.PSSetShaderResource(0u, null);
			_ctx.DrawIndexed((uint)_hlIndexCount, 0u, 0);
			_ctx.OMSetDepthStencilState(_depthState);
		}
	}

	private unsafe static void UpdateCb<T>(ID3D11Buffer buffer, in T data) where T : unmanaged
	{
		MappedSubresource mappedSubresource = _ctx.Map(buffer, 0u, MapMode.WriteDiscard);
		fixed (T* source = &data)
		{
			System.Buffer.MemoryCopy(source, (void*)mappedSubresource.DataPointer, sizeof(T), sizeof(T));
		}
		_ctx.Unmap(buffer, 0u);
	}

	private static void Cleanup()
	{
		foreach (MeshPart part in Parts)
		{
			part.VertexBuffer?.Dispose();
			part.IndexBuffer?.Dispose();
			part.DiffuseSrv?.Dispose();
		}
		Parts.Clear();
		g_tris.Clear();
		g_selectedTris.Clear();
		_hlVertexBuffer?.Dispose();
		_hlIndexBuffer?.Dispose();
		foreach (KeyValuePair<string, ID3D11ShaderResourceView> item in _texPathCache)
		{
			item.Value?.Dispose();
		}
		_texPathCache.Clear();
		_cbTransform?.Dispose();
		_cbLight?.Dispose();
		_cbMaterial?.Dispose();
		_sampler?.Dispose();
		_raster?.Dispose();
		_depthState?.Dispose();
		_depthStateLessEqual?.Dispose();
		_layout?.Dispose();
		_vs?.Dispose();
		_ps?.Dispose();
		_dsv?.Dispose();
		_depthTex?.Dispose();
		_rtv?.Dispose();
		_swapChain?.Dispose();
		_ctx?.Dispose();
		_device?.Dispose();
	}
}
