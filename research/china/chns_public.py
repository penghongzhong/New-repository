#!/usr/bin/env python3
from pathlib import Path
import re,requests,json
out=Path("china_chns_public_portal");out.mkdir(exist_ok=True)
u="https://data.cpc.unc.edu/build/assets/app-7Y333dno.js"
r=requests.get(u,timeout=120);r.raise_for_status()
js=r.text
print("APP",len(js),r.status_code)
(out/"portal.js").write_text(js)
snippets={}
for term in ["project-studies","publicStudies","studies","/datasets","/files","download","public-data","public_studies","publicData","apiBaseUrl","getStudies","/public","datasets/"]:
  starts=[m.start() for m in re.finditer(re.escape(term),js,re.I)]
  snippets[term]=[js[max(0,i-260):i+400] for i in starts[:24]]
  print("KEY",term,len(starts),"SAMPLE",snippets[term][:2])
(out/"endpoint_snippets.json").write_text(json.dumps(snippets,ensure_ascii=False,indent=2))
