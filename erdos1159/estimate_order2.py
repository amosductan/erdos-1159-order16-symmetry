"""Rough cost of order-2 types by random descent. python estimate_order2.py PLANE LEAF_SIZE LIMIT SECONDS_PER_TYPE HOW_MANY"""
import sys,time,os,tempfile,subprocess,json;sys.path.insert(0,'.')
import split as X,exact as E,classes as K,search as S,sweep as W,numpy as np
def setup(name,c):
    base=name.lstrip('d'); g=np.array(json.load(open('classes.json'))[base][c][1]); L=S.load(name); _,tag,orb,R,_=W.types(name,L)[c]; assert tag=='C2'
    if 'D' in base: H=[h for h in K.full_group(S.load(base)) if (h[g]==g[h]).all()]
    else:
        H=[];T=np.arange(256)
        for a in K.complement(base):
            lhs=a[g]
            for t in T[(lhs[0]^T)==g[a[0]^T]]:
                h=a.copy();h[:256]^=t
                if (h[g]==g[h]).all(): H.append(h)
    if name[0]=='d':
        T0=S.load(base);LI={tuple(sorted(l)):i for i,l in enumerate(T0.tolist())};H=[np.array([LI[tuple(sorted(h[l]))] for l in T0]) for h in H]
    m=R.shape[1];first=np.array([np.nonzero(orb==o)[0][0] for o in range(m)])
    return np.unique(R,axis=0),np.unique(np.array([orb[h[first]] for h in H]),axis=0)
n,D,lim,secs=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4])
cl=json.load(open('classes.json'))[n.lstrip('d')]; rng=np.random.default_rng(1)
for c in [i for i,(k,_) in enumerate(cl) if k==2][:int(sys.argv[5])]:
    t0=time.time();U,Q=setup(n,c);m=U.shape[1];nv,C=E.cnf(U,4);body="".join(" ".join(map(str,k))+" 0\n" for k in C);d=tempfile.mkdtemp();f=d+'/a.cnf'
    print(n,c,'unknowns',m,'symmetry',len(Q),round(time.time()-t0),'s',flush=True)
    t0=time.time();cnt=[];ts=[];wt=[];to=0
    while time.time()-t0<secs:
        x=np.full(m,-1);H=Q;w=1.0
        while True:
            y=x.copy()
            if not X.propagate(U,y): w=0;break
            if len(H)==1 and (y<0).sum()<=D: break
            ch=X.step(U,x,H)
            if ch is None: w=0;break
            if not ch: break
            ch=[z for z in ch if X.propagate(U,z[0].copy())]
            if not ch: w=0;break
            x,H=ch[rng.integers(len(ch))];w*=len(ch)
        cnt.append(w)
        if w==0: wt.append(0);continue
        u=[(o+1) if x[o]==1 else -(o+1) for o in range(m) if x[o]>=0];open(f,'w').write(f"p cnf {nv} {len(C)+len(u)}\n"+body+"".join(f"{v} 0\n" for v in u));t=time.time()
        try: rc=subprocess.run([E.CAD,'-q','-n',f],capture_output=True,timeout=lim,creationflags=0x4000).returncode
        except subprocess.TimeoutExpired: rc=0;to+=1
        if rc==10: print('SAT!!',n,c,"".join(".01"[v+1] for v in x),flush=True)
        ts.append(time.time()-t);wt.append(w*ts[-1])
    print(f"   D={D} probes {len(cnt)} est cases {np.mean(cnt):.3g} cpu-hours {np.mean(wt)/3600:.3g} (se {np.std(wt)/3600/len(wt)**.5:.2g}) timeouts {to}/{len(ts)} median {np.median(ts or [0]):.2f}s",flush=True)
