"""Emit independently replayable partitions of the 307 coloured views.

Each module processes six representatives, except the last. The files
contain the requested interval only. No computed sign enters as input.
"""
from pathlib import Path

target=Path(__file__).resolve().parent/'src/Colours'
width=6

def install(name, source):
    path=target/(name+'.lean')
    data=source.encode('utf8')
    if not path.exists() or path.read_bytes()!=data:
        path.write_bytes(data)

modules=[]
rows=[]
for i in range(0,307,width):
    n=min(width,307-i)
    mod='Part'+str(i).zfill(3)
    modules.append(mod)
    rows.append((i,n,'row'+str(i)))
    install(mod,f"""import Colours.Reorder

namespace L128.Colours.Data

theorem row{i} : Confirmed {i} {n} :=
  confirm (by native_decide)

end L128.Colours.Data
#print axioms L128.Colours.Data.row{i}
""")

text='\n'.join('import Colours.'+s for s in modules)
text+='''

namespace L128.Colours.Data
set_option maxHeartbeats 1700000
'''
serial=0
while len(rows)>1:
    nextrows=[]
    for i in range(0,len(rows),2):
        a,b,h=rows[i]
        if i+1==len(rows):
            nextrows.append(rows[i])
            continue
        c,d,g=rows[i+1]
        if a+b!=c:
            raise ValueError('gap')
        name='pages'+str(serial)
        serial+=1
        text+=f'\ntheorem {name} : Confirmed {a} {b+d} :=\n  gathered (start:={a}) (a:={b}) (b:={d}) {h} {g}\n'
        nextrows.append((a,b+d,name))
    rows=nextrows
if rows[0][:2]!=(0,307):
    raise ValueError('unexpected domain')
text+=f'''
theorem terminal : Terminal (expense witness.weighted) :=
  covered_sound orbit_check (ready_complete count {rows[0][2]})

end L128.Colours.Data
#print axioms L128.Colours.Data.terminal
'''
install('Complete',text)
print(len(modules),'batches cover',rows[0][1],'representatives')
