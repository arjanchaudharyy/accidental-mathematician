import re,sys
from pathlib import Path
names={x.split()[-1] for x in Path(__file__).with_name('Audit.lean').read_text().splitlines()
       if x.startswith('#print axioms')}
reports=set()
for line in sys.stdin:
    print(line,end='')
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line.strip())
    if m:
        extra=set((m[2] or '').split(', '))-{'','propext','Quot.sound','Classical.choice'}
        if extra:raise SystemExit(str(extra))
        reports.add(m[1])
if reports!=names:raise SystemExit(str(reports^names))
print(len(names),'reports passed')
