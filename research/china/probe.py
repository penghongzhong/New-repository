import json,requests
from pathlib import Path
o=Path("china_public_data_probe");o.mkdir(exist_ok=True)
urls={
"mendeley_metadata":"https://api.data.mendeley.com/datasets/36c3jrdpbs",
"mendeley_files":"https://api.data.mendeley.com/datasets/publics/36c3jrdpbs/files?version=1",
"mendeley_zip":"https://api.data.mendeley.com/datasets/36c3jrdpbs/zip?version=1",
"chns_official":"https://www.cpc.unc.edu/projects/china/data/datasets/data_downloads",
"charls_2023_download":"https://charls.charlsdata.com/documents/2229/download/zh-cn.html"
}
results={}
s=requests.Session()
s.headers.update({"User-Agent":"Academic research dataset provenance check (Mozilla/5.0)"})
for key,url in urls.items():
 try:
  r=s.get(url,timeout=28,allow_redirects=False)
  try:preview=r.json()
  except Exception: preview=r.text[:4000]
  results[key]={"status":r.status_code,"url":r.url,"location":r.headers.get("Location"),
    "content_type":r.headers.get("Content-Type"),"body":str(preview)[:15000]}
 except Exception as exc:results[key]={"error":str(exc)}
 print("PROBE",key,str(results[key])[:10000],flush=True)
(o/"metadata.json").write_text(json.dumps(results,ensure_ascii=False,indent=2))
