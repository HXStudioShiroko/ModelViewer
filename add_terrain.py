import json,os
p=r"E:\AB\MfuamMap\merged\Lake_chunk_ism.json"
s=json.load(open(p,encoding="utf-8"))
terrain=r"UAGame/Content/ArtResource/Levels/GameLevels/GameMap/Release/Lake/HeightMap_Merged.HeightMap_Merged"
if not any(i["asset"]==terrain for i in s["instances"]):
    s["instances"].append({"asset":terrain,"m":[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1]})
json.dump(s,open(r"E:\AB\MfuamMap\merged\Lake_chunk_terrain.json","w",encoding="utf-8"))
print("chunk instances",len(s["instances"]))
