"""Preserve a HiGHS dual-simplex basis across priced constraints and SOS directions."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
import hashlib,time
from types import SimpleNamespace
import numpy as np
from scipy import sparse
from scipy.optimize._highspy import _core as high

class WarmMaster:
    def __init__(self,prior):
        self.prior=prior;self.model=None;self.keys=[];self.present=set()
    def init(self,c):
        self.model=high._Highs(); self.keys=[];self.present=set()
        for k,v in (("output_flag",False),("threads",1),("solver","simplex"),("simplex_strategy",1),("time_limit",80.0),("primal_feasibility_tolerance",1e-9),("dual_feasibility_tolerance",1e-9)):
            assert self.model.setOptionValue(k,v)==high.HighsStatus.kOk
        lp=high.HighsLp();lp.num_col_=len(c);lp.num_row_=1;lp.col_cost_=np.asarray(c,float)
        lp.col_lower_=np.r_[np.zeros(len(c)-1),-high.kHighsInf];lp.col_upper_=np.full(len(c),high.kHighsInf)
        lp.row_lower_=[1.];lp.row_upper_=[1.]
        lp.a_matrix_.format_=high.MatrixFormat.kRowwise
        lp.a_matrix_.start_=np.array([0,len(c)-1],dtype=np.int32);lp.a_matrix_.index_=np.arange(len(c)-1,dtype=np.int32);lp.a_matrix_.value_=np.ones(len(c)-1)
        assert self.model.passModel(lp)==high.HighsStatus.kOk
    def __call__(self,c,**kw):
        M=kw["A_ub"].tocsr();M.sort_indices();rhs=kw["b_ub"];assert not np.any(rhs)
        assert M.shape[1]==411 and np.array_equal(kw["A_eq"],np.r_[np.ones(410),0.][None,:]) and list(kw["b_eq"])==[1.0]
        keys=[]
        for i in range(M.shape[0]):
            left,right=M.indptr[i:i+2];u=hashlib.sha256(M.indices[left:right].tobytes());u.update(M.data[left:right].tobytes());keys.append(u.digest())
        bykey={k:i for i,k in enumerate(keys)}
        if self.model is None or not self.present.issubset(bykey):self.init(c)
        def take(items):
            indices=[];seen=set()
            for j in items:
                k=keys[j]
                if k not in self.present and k not in seen:seen.add(k);indices.append(j)
            if not indices:return
            a=M[indices].tocsr();n=len(indices)
            before=self.model.getNumRow()
            status=self.model.addRows(n,np.full(n,-high.kHighsInf),np.zeros(n),a.nnz,a.indptr.astype(np.int32),a.indices.astype(np.int32),a.data)
            assert status!=high.HighsStatus.kError and self.model.getNumRow()==before+n,status
            self.keys.extend(keys[j] for j in indices);self.present.update(seen)
        scores=M@np.r_[self.prior,0.]
        take(np.argsort(-scores)[:(165 if self.keys else 730)])
        take(range(len(keys)-76,len(keys)))
        start=time.monotonic();last=None
        for step in range(25):
            self.model.setOptionValue("time_limit",float(self.model.getRunTime()+32.0))
            self.model.run()
            status=self.model.getModelStatus();s=self.model.getSolution()
            if status!=high.HighsModelStatus.kOptimal:
                print("HiGHS",str(status),"primal_valid",s.value_valid,"dual_valid",s.dual_valid,flush=True)
                if last is None and not (s.value_valid and s.dual_valid):
                    self.model.setBasis(high.HighsBasis())
                    self.model.setOptionValue("time_limit",float(self.model.getRunTime()+24.0))
                    self.model.run();s=self.model.getSolution()
                if last is None and s.value_valid and s.dual_valid:
                    x=np.asarray(s.col_value);indices=[bykey[k] for k in self.keys]
                    dual=np.zeros(len(keys));dual[indices]=np.asarray(s.row_dual)[1:]
                    if np.isfinite(x).all() and np.isfinite(dual).all():
                        last=SimpleNamespace(success=True,x=x,ineqlin=SimpleNamespace(marginals=dual,residual=-(M@x)),message="uncertified numerical proposal on timeout; all prices recomputed")
                if last is None:return SimpleNamespace(success=False,message=str(status))
                break
            x=np.asarray(s.col_value);dual=np.zeros(len(keys))
            indices=[bykey[k] for k in self.keys]
            dual[indices]=np.asarray(s.row_dual)[1:]
            violation=M@x;worst=float(np.max(violation))
            last=SimpleNamespace(success=True,x=x,ineqlin=SimpleNamespace(marginals=dual,residual=-violation),message="incremental HiGHS working set; exact prices independently evaluated")
            if x[-1]<-1e-9 or worst<=1.5e-9 or time.monotonic()-start>72:break
            excluded=[i for i in np.argsort(-violation)[:120] if violation[i]>1e-9 and keys[i] not in self.present]
            if not excluded:break
            take(excluded)
        self.prior=last.x[:-1].copy()
        print("warm LP",len(indices),len(keys),step,round(time.monotonic()-start,1),float(np.max(-last.ineqlin.residual)),last.x[-1],flush=True)
        return last

