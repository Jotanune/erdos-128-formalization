"""Fast negative controls. Synthetic fixtures test rejection paths only."""
import json, os, subprocess, sys, tempfile, unittest
from pathlib import Path
import yaml
import continuity
import integrate

class Controls(unittest.TestCase):
    def test_review(self):
        self.assertEqual(integrate.identity('  ReVieWer   One '),integrate.identity('reviewer one'))
        record=integrate.graph()['Bound23.Final']
        integrate.compiler_record(record)
        for invalid in [dict(ok=False),dict(object='missing'),dict(seconds=61),dict(exit=False),dict(threads=True),dict(seconds=True)]:
            with self.assertRaises(ValueError):integrate.compiler_record(record|invalid)

    def test_graph(self):
        d=integrate.graph()
        self.assertEqual(integrate.affected(d,[]),[])
        self.assertEqual(integrate.affected(d,['Bound23.Final']),['Bound23.Final'])
        selected=integrate.affected(d,['data/accord/board.bin'])
        self.assertIn('Bound23.Final',selected)
        self.assertEqual(len(selected),31)
        with self.assertRaises(ValueError):integrate.affected(d,['missing'])

    def test_resume(self):
        with tempfile.TemporaryDirectory() as tmp:
            out=Path(tmp)/'objects'
            (out/'obj').mkdir(parents=True)
            (out/'receipts').mkdir()
            obj=out/'obj/Test.olean'
            obj.write_bytes(b'fixture')
            ref={'object':continuity.sha(obj),'key':'k','dependencies':{},'inputs':{},'source':'s'}
            r=out/'receipts/Test.json'
            r.write_text(json.dumps(dict(ref,module='Test',exit=0,threads=1,seconds=1,ok=True)))
            self.assertEqual(continuity.validate(out,{'Test':ref}),1)
            obj.write_bytes(b'damaged')
            with self.assertRaises(ValueError):continuity.validate(out,{'Test':ref})
            with self.assertRaises(ValueError):integrate.named(out,'../test')

    def test_workflows(self):
        jobs={}
        for path in Path('.github/workflows').glob('*.yml'):
            data=yaml.load(path.read_text('utf-8'),Loader=yaml.BaseLoader)
            self.assertEqual(data['permissions'],{'contents':'read'})
            self.assertNotIn('pull_request_target',data['on'])
            self.assertNotIn('secrets.',path.read_text('utf-8'))
            jobs[path.stem]=data['jobs']
            for job in data['jobs'].values():
                self.assertEqual(job['runs-on'],'ubuntu-24.04')
                self.assertLess(int(job['timeout-minutes']),360)
                for step in job['steps']:
                    if 'uses' in step:
                        self.assertRegex(step['uses'],r'^actions/[\w-]+@[0-9a-f]{40}$')
                        if step['uses'].startswith('actions/checkout@'):
                            self.assertEqual(step['with']['persist-credentials'],'false')
        self.assertEqual(set(jobs),{'quick','arithmetic','formal'})
        stages=jobs['formal']
        self.assertEqual(stages['result']['needs'],['stage'+str(i) for i in range(1,6)])
        code='\n'.join(stages['result']['steps'][0]['run'].strip().splitlines()[1:-1])
        for end in range(1,7):
            cases={'stage'+str(i):{'result':'success' if i<=end else 'skipped',
                   'outputs':{'state':'complete' if i==end else 'partial'}} for i in range(1,6)}
            def run():
                return subprocess.run([sys.executable,'-c',code],env=dict(os.environ,JOBS=json.dumps(cases)),capture_output=True).returncode
            self.assertEqual(run()==0,end<=5)
            cases['stage1']['result']='failure'
            self.assertNotEqual(run(),0)
        for i in range(2,6):
            name='stage'+str(i)
            self.assertEqual(stages[name]['needs'],'stage'+str(i-1))
            self.assertEqual(stages[name]['if'],f"needs.stage{i-1}.outputs.state == 'partial'")

if __name__=='__main__':unittest.main()
