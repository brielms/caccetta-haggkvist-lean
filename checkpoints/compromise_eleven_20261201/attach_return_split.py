"""Execute with colab exec. Reusing a job name attaches to its first run."""
import json
import os
from pathlib import Path
import sys

sys.path.insert(0, "/content")
from attach import kit_job

name = "nine-column-return-split"
status = Path(f"/content/kit/status/{name}.json")
if status.exists():
    print(status.read_text())
else:
    command = (
        "import subprocess,sys,json; "
        "r=subprocess.run([sys.executable,'-u','/content/return_split.py',"
        "'60','2','1','2','3','4','5','6','7','8','9']); "
        f"open({str(status)!r},'w').write(json.dumps(dict(exit=r.returncode))); "
        "sys.exit(r.returncode)"
    )
    kit_job(name, [sys.executable, "-c", command], wait=0)
