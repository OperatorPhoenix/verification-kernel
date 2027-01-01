"""Stock extension for the existing exported request client and its immutable parent."""
import hashlib
import shutil
from pathlib import Path
from .source import digest, need, project, read, save
from .discovery import admit, interval
from .assembly import build
from .readback import primitive, recover, rediscover, run


class Runtime:
    def __init__(self,root,parent):
        self.root=Path(root)
        self.parent=parent
        self.manifest=read(self.root/"library.json")
        hashes=read(self.root/"package-files.json")
        need(all(hashlib.sha256((self.root/p).read_bytes()).hexdigest()==v for p,v in hashes.items()),"package content identity")
        self.data=read(self.root/"round-trip.json")
        need(self.manifest["id"]=="recovered-library-"+digest(self.manifest["basis"]) and
             digest(self.data)==self.manifest["basis"]["record"] and
             digest({p:h for p,h in hashes.items() if p!="library.json"})==self.manifest["basis"]["payload"] and
             parent.manifest["id"]==self.manifest["basis"]["parent"],"publication provenance")
        self.registry={r[k]:r for r in self.data["sheets"] for k in ("id","alias")}

    def dispatch(self,action,**q):
        d=self.data
        station=d["station"]
        cert=station["proof"]
        sources=d["sources"]
        dp=d["terminal"]
        whole=d["program"]
        if action=="discover":
            return dict(id=self.manifest["id"],components=d["sheets"],parent=self.parent.request("discover"))
        if action in ("inspect","expand"):
            who=q.get("component")
            if who not in self.registry:return self.parent.request(action,**q)
            sheet=self.registry[who]
            if action=="inspect":return sheet
            key=sheet["alias"]
            if key=="joint-stock/DPR-add":
                return dict(contract=dp,source=sources[dp["source"]],published=self.parent.request("expand",component="DPR-1"))
            if key=="joint-stock/rationed-service":
                return dict(contract=station,source=sources[cert["source"]])
            return dict(program=whole,children=[r["id"] for r in d["sheets"][:2]],source_digests=list(sources))
        if action=="recover":
            result=rediscover(sources[cert["source"]])
            from .discovery import dpr_demand,find
            terminal=find(sources[dp["source"]],dpr_demand())
            return dict(role=digest(result["proof"]),whole=recover(q.get("program",whole),sources,result,terminal),cost=result["attempts"])
        if action=="recover_paid":
            return dict(role=digest(cert),whole=recover(q.get("program",whole),sources,station,dp),
                        cost=dict(fresh_leaf_searches=0,authenticated_leaf_certificates=2,whole_wiring_checks=1))
        if action=="compose":
            need(q.get("components",[r["id"] for r in d["sheets"][:2]])==[r["id"] for r in d["sheets"][:2]],"certified terminals and shared roles required")
            need(q.get("history","actual")=="actual" and q.get("capacity","shared")=="shared","incompatible history or loading")
            price=q.get("price",0)
            need(type(price) is int and -8<=price<=8,"native price")
            plan,_=build(sources[cert["source"]],cert,station["demand"],sources[dp["source"]],dp,price)
            return dict(id=digest(plan),program=plan)
        if action=="regimes":
            return dict(exact_real=interval(cert),native_integer=[i for i in range(-8,9) if self._admits(cert,i)])
        if action=="evaluate":
            price=q.get("price",0)
            r=admit(cert,price)
            physical=primitive(sources[cert["source"]],q["state"],q["event"],price)
            return dict(actual=physical,observed=[project(p,physical["outputs"]) for p in r["ports"]],
                        next_summary=[project(p,physical["after"]) for p in r["state"]])
        if action in ("execute","compare"):
            plan=q.get("plan")
            prog=whole if plan is None else plan["program"]
            if plan is not None:
                need(plan["id"]==digest(prog),"plan identity")
                recover(prog,sources,station,dp)
            def one(case):
                initial=case.get("state",[[0]*len(sources[cert["source"]]["state"]) for _ in range(2)])
                return run(prog,sources,initial,case["events"],lambda original:self.parent.request("execute",values=original))
            if action=="execute": return one(q)
            return dict(left=one(q["left"]),right=one(q["right"]))
        if action=="export":
            dest=Path(q["destination"])
            need(dest.is_absolute() and not dest.exists() and not dest.resolve().is_relative_to(self.root.resolve()),"new separate export destination required")
            shutil.copytree(self.root,dest,ignore=shutil.ignore_patterns("__pycache__"))
            return dict(id=self.manifest["id"],destination=str(dest))
        raise ValueError("unsupported action")

    @staticmethod
    def _admits(cert,i):
        try:admit(cert,i)
        except ValueError:return False
        return True
