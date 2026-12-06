import json,requests
from pathlib import Path
o=Path("nbs_year_mode_probe");o.mkdir(exist_ok=True)
BASE="https://data.stats.gov.cn/dg/website/publicrelease/web/external"
cid="fc398d9c94d5453c81ea4a2bdcd64905"
ids=["53e3fcb58f1e45d3aff9d598c771c863","09123aa56cbc493a8a9fbdb712f1a827"]
regions=[{"text":"北京市","value":"110000000000"},{"text":"天津市","value":"120000000000"}]
checks=[
("type2_range",regions,"2",["2015YY-2024YY"]),
("type2_2015",regions,"2",["2015YY-2015YY"]),
("type2_2020",regions,"2",["2020YY-2020YY"]),
("type2_explicit",regions,"2",["2015YY","2016YY","2024YY"]),
("type1_range_one",[regions[0]],"1",["2015YY-2024YY"]),
("type1_range_many",regions,"1",["2015YY-2024YY"])
]
s=requests.Session();s.headers.update({"User-Agent":"Mozilla/5.0","Accept":"application/json"})
for label,rg,typ,dt in checks:
 body={"cid":cid,"indicatorIds":ids,"daCatalogId":"","das":rg,"showType":typ,"dts":dt,"rootId":"c4d82af16c3d4f0cb4f09d4af7d5888e"}
 try:
  r=s.post(BASE+"/stream/esData",json=body,timeout=90);d=r.json()
  (o/(label+".json")).write_text(json.dumps(d,ensure_ascii=False,indent=2))
  x=d.get("data",[]);u={v.get("dt") for a in x for v in a.get("values",[])}
  print("PROBE",label,r.status_code,d.get("state"),"data",len(x),"years",sorted(u), "sample",str(x)[:280],flush=True)
 except Exception as e:print("PROBEERR",label,str(e),flush=True)
