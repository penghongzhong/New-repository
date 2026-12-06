#!/usr/bin/env python3
import json,time,requests
from pathlib import Path
BASE="https://data.stats.gov.cn/dg/website/publicrelease/web/external"
OUT=Path("china_nbs_raw_observations");OUT.mkdir(exist_ok=True)
ROOT="c4d82af16c3d4f0cb4f09d4af7d5888e"
SPECS={
"resident_pension":"fc398d9c94d5453c81ea4a2bdcd64905",
"employee_pension":"87884cea9d4d40b6925a976e47674a36",
"medical_insurance":"b3a0bfe711694f9483c50480bd1628ef",
"consumption":"7dbebcca62794c4da2b9ef9813d14564",
"income":"5c072e1073514e448de4132760308fcf",
"population":"755d5f6efbcf41a6a411ad819aa93c17",
"health_workforce":"e469513e184d43109318f06a51cb436e",
"hospital_visits":"ef417d2730984082b516c5a5bec5e26e",
"hospital_beds":"abc171a8126647abbc1d8b0c69512b12"
}
s=requests.Session();s.headers.update({"User-Agent":"Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 Chrome/124.0 Safari/537.36","Accept":"application/json, text/plain, */*"})
def get(u,**args):
 r=s.get(BASE+u,timeout=70,**args);r.raise_for_status();return r.json()
def post(body):
 r=s.post(BASE+"/stream/esData",json=body,timeout=130,headers={"Content-Type":"application/json"});r.raise_for_status()
 return r.json()
# Read authoritative region catalog, no guessed province codes
cat=get("/getDaCatalogTreeByIndicatorCid",params={"indicatorCid":SPECS["resident_pension"]})
(OUT/"official_region_tree.json").write_text(json.dumps(cat,ensure_ascii=False,indent=2))
print("REGION_TREE",json.dumps(cat,ensure_ascii=False)[:4000])
regions=get("/getDasByDaCatalogId",params={"daCid":"a10dceae75d245008bf4b9a0e6fe1d55"})
(OUT/"official_region_list.json").write_text(json.dumps(regions,ensure_ascii=False,indent=2))
ls=regions.get("data",[]) if isinstance(regions,dict) else regions
print("REGIONS",len(ls),json.dumps(ls[:4],ensure_ascii=False)[:1300])
das=[]
for q in ls:
 code=str(q.get("name_value",q.get("value","")))
 name=str(q.get("show_name",q.get("name","")))
 if len(code)==12 and code[:2] in {"11","12","13","14","15","21","22","23","31","32","33","34","35","36","37","41","42","43","44","45","46","50","51","52","53","54","61","62","63","64","65"}:
  das.append({"text":name,"value":code})
das=list({d["value"]:d for d in das}.values())
if len(das)!=31:
 raise ValueError("Expected 31 mainland provinces; catalog returned "+str(len(das))+" "+str(das[:7]))
for key,cid in SPECS.items():
 indicators=get("/new/queryIndicatorsByCid",params={"cid":cid,"dt":"2015-2024","name":""})
 (OUT/f"{key}_metadata.json").write_text(json.dumps(indicators,ensure_ascii=False,indent=2))
 items=(indicators.get("data") or {}).get("list") or []
 ids=[x["_id"] for x in items]
 print("SERIES",key,len(ids),[x.get("i_showname","") for x in items])
 if not ids:continue
 for yr in range(2015,2025):
  payload={"cid":cid,"indicatorIds":ids,"daCatalogId":"","das":das,"showType":"2","dts":[f"{yr}YY-{yr}YY"],"rootId":ROOT}
  try:
   resp=post(payload)
   if resp.get("success") is not True or len(resp.get("data",[])) != 31:
    raise RuntimeError(f"Unexpected response {yr}: "+str(resp)[:300])
   (OUT/f"{key}_{yr}_data.json").write_text(json.dumps(resp,ensure_ascii=False,indent=2))
   good=sum(1 for a in resp["data"] for v in a.get("values",[]) if str(v.get("value","")).strip())
   print("DATA",key,yr,"regions",len(resp["data"]),"nonmissing_values",good,flush=True)
  except Exception as e: print("FETCH_ERROR",key,yr,type(e).__name__,str(e),flush=True)
  time.sleep(.42)
(OUT/"manifest.json").write_text(json.dumps({"root":ROOT,"provinces":das,"catalogs":SPECS,"years":[2015,2024]},ensure_ascii=False,indent=2))
