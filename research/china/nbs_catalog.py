#!/usr/bin/env python3
import json,time,requests
from pathlib import Path
BASE="https://data.stats.gov.cn/dg/website/publicrelease/web/external"
OUT=Path("china_nbs_catalog");OUT.mkdir(exist_ok=True)
s=requests.Session();s.headers.update({"User-Agent":"Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/124.0.0.0 Safari/537.36","Accept":"application/json,text/plain,*/*"})
def tree(pid):
    url=BASE+"/new/queryIndexTreeAsync"
    r=s.get(url,params={"pid":pid,"code":"6"},timeout=40);print("GET",r.status_code,r.url, r.text[:180],flush=True);r.raise_for_status()
    v=r.json()
    return v.get("data",v) if isinstance(v,dict) else v
roots=tree("")
print("ROOT",json.dumps(roots,ensure_ascii=False)[:3000],flush=True)
(o:=OUT/"roots.json").write_text(json.dumps(roots,ensure_ascii=False,indent=2))
nodes=[]
q=[(x,0,["ROOT"]) for x in roots]
visited=set()
while q and len(nodes)<180:
    item,depth,parents=q.pop(0)
    if not isinstance(item,dict):continue
    id_=item.get("_id",item.get("id",""))
    name=item.get("name",item.get("title",item.get("label","")))
    path=parents+[str(name)]
    if id_ in visited:continue
    visited.add(id_)
    nodes.append({"id":id_,"name":name,"depth":depth,"path":path,"type":item.get("type"),"isLeaf":item.get("isLeaf"),"raw":item})
    if depth>=4 or not id_:continue
    # Keep only branches that could contain income, consumption, social security, health, demographic controls.
    if depth>=2 and not any(z in " ".join(path) for z in ["生活","收入","消费","支出","社会","劳动","养老","医疗","卫生","人口","就业","保险","年龄","公共","财政","居民","保健"]):
       continue
    try:
       kids=tree(id_)
       for k in (kids or []):q.append((k,depth+1,path))
    except Exception as e:print("TREE ERROR",str(e))
    time.sleep(.38)
(OUT/"catalog.json").write_text(json.dumps(nodes,ensure_ascii=False,indent=2))
print("CATALOG_NODES",len(nodes))
for node in nodes:
 if any(x in node["name"] for x in ["居民","养老","医疗","卫生","生活","消费","保险","财政","人口","收入","就业","劳动"]):
  print("NODE",node["depth"]," > ".join(node["path"]),node["id"],"leaf",node["isLeaf"])
