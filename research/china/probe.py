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
urls.update({
"chns_longitudinal":"https://chns.cpc.unc.edu/data/datasets/longitudinal/",
"cpc_data_portal":"https://data.cpc.unc.edu/projects/7/view",
"cpc_api_projects":"https://data.cpc.unc.edu/api/projects/7",
"cfps_dataverse_api":"https://opendata.pku.edu.cn/api/datasets/:persistentId/?persistentId=doi:10.18170/DVN/45LCSO",
"icpsr_pensions":"https://www.openicpsr.org/openicpsr/project/111943/version/V1/view"
})
results={}
s=requests.Session()
s.headers.update({"User-Agent":"Academic research dataset provenance check (Mozilla/5.0)"})
for key,url in urls.items():
 try:
  r=s.get(url,timeout=28,allow_redirects=False)
  try:preview=r.json()
  except Exception: preview=r.text[:4000]
  results[key]={"status":r.status_code,"url":r.url,"location":r.headers.get("Location"),
    "content_type":r.headers.get("Content-Type"),"body":str(preview)[:20000]}
 except Exception as exc:results[key]={"error":str(exc)}
 if key in {"cpc_data_portal","chns_longitudinal"}:
    (o/(key+".html")).write_text(r.text if "r" in locals() else "",encoding="utf8")
 print("PROBE",key,str(results[key])[:10000],flush=True)
(o/"metadata.json").write_text(json.dumps(results,ensure_ascii=False,indent=2))
