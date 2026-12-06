#!/usr/bin/env python3
import json,requests,re,time
from pathlib import Path
BASE="https://data.stats.gov.cn/dg/website/publicrelease/web/external"
OUT=Path("china_nbs_probe");OUT.mkdir(exist_ok=True)
s=requests.Session();s.headers.update({"User-Agent":"Mozilla/5.0","Accept":"application/json,text/plain,*/*"})
def save(name,data): (OUT/name).write_text(json.dumps(data,ensure_ascii=False,indent=2))
def get(suffix,params):
 try:
  r=s.get(BASE+suffix,params=params,timeout=30)
  try: val=r.json()
  except:val={"text":r.text[:2000]}
  print("QUERY",suffix,params,"status",r.status_code,"sample",str(val)[:800],flush=True)
  return val
 except Exception as e:print("FAILED",suffix,params,str(e),flush=True);return {"error":str(e)}
roots={
"social_security":"75695c2c1aba4d4faeab51783119d263",
"health":"aad2947cd56047a69a6b17504f227db5",
"public_life":"b8a6a78e15684f47b1c340cdb0ff8a23",
"population":"1b8b3021a931466d99b65cac34d89ee3",
"public_services":"62e80a8c14314a2ea430509ec76a8df7"
}
n=0
for label,cid in roots.items():
 a=get("/new/queryIndexTreeAsync",{"pid":cid,"code":"6"})
 save("children_"+label+".json",a)
 nodes=a.get("data",[]) if isinstance(a,dict) else a
 if not isinstance(nodes,list): continue
 for node in nodes:
  if not isinstance(node,dict):continue
  if node.get("isLeaf") or any(term in str(node.get("name","")) for term in ["养老","保险","医疗","卫生","社会保障","居民"]):
   n+=1
   if n>48:break
   leafid=node.get("_id",node.get("id"))
   if not node.get("isLeaf"):
    sub=get("/new/queryIndexTreeAsync",{"pid":leafid,"code":"6"})
    save("children_"+label+"_"+str(leafid)+".json",sub)
   for nm in ("",): 
    v=get("/new/queryIndicatorsByCid",{"cid":leafid,"dt":"2015-2024","name":nm})
    save("indicators_"+label+"_"+str(leafid)+".json",v)
 time.sleep(.2)
# Direct priority series
for label,cid in [("expenditure","7dbebcca62794c4da2b9ef9813d14564"),("income","5c072e1073514e448de4132760308fcf"),("population","755d5f6efbcf41a6a411ad819aa93c17")]:
 v=get("/new/queryIndicatorsByCid",{"cid":cid,"dt":"2015-2024","name":""})
 save("priority_"+label+".json",v)
for label,path in [("public_chns_studies","https://data.cpc.unc.edu/projects/7/studies/public"),("public_chns_study_lists","https://data.cpc.unc.edu/api/projects/7/studies/public")]:
 try:
  r=s.get(path,timeout=25)
  print("CHNS_PUBLIC",path,r.status_code,r.text[:2000],flush=True)
  save(label+".json",{"status":r.status_code,"content_type":r.headers.get("content-type"),"body":r.text[:30000]})
 except Exception as e: print("CHNS_ERR",path,str(e))
