"""Reverse a stripped numerical parent from its data flow, without calling the assembler."""
from fractions import Fraction
from itertools import product
import struct
from .source import digest, inside, need, project, states
from .discovery import admit, dpr_demand, find, interval, station_demand
from .equations import station_expansion


def rediscover(source):
    successes=[]
    attempts=[]
    for penalty in (1,2):
        demand=station_demand(max(source["state"]),penalty)
        cert=find(source,demand)
        attempts.append(dict(penalty=penalty,cost=cert["cost"],bindings=len(cert["relations"])))
        if cert["relations"]:
            r=admit(cert,0)
            form=station_expansion(source,r,max(source["state"]),penalty)
            successes.append((demand,cert,form,penalty))
    need(len(successes)==1,"ambiguous or absent controlled service law")
    demand,cert,form,penalty=successes[0]
    return dict(demand=demand,proof=cert,expansion=form,penalty=penalty,attempts=attempts)


def recover(program,sources,role,terminal):
    source_id=role["proof"]["source"]
    src=sources[source_id]
    dpr=sources[terminal["source"]]
    need(digest(src)==source_id and digest(dpr)==terminal["source"],"leaf source changed")
    need(program["abi"]=="two-private-stations/deadline-v1","unsupported enclosing ABI")
    labels=[]
    calls=[]
    def atom(tag): return {tag:1}
    def emitted(call,p): return {("port",call,j):1 for j in p}
    def linear(terms,bias):
        out={("unit",):bias}
        for ix,coeff in terms:
            need(0<=ix<len(labels) and type(coeff) is int,"invalid linear wire")
            for k,v in labels[ix].items():out[k]=out.get(k,0)+v*coeff
        return {k:v for k,v in out.items() if v}
    rel=None
    for i,n in enumerate(program["instructions"]):
        op,*args=n
        if op=="input":
            need(len(args)==1 and args[0] in (0,1,2),"original coordinate")
            labels.append(atom(("input",args[0])))
        elif op=="sum":labels.append(linear(*args))
        elif op=="port":
            c,j=args
            need(c in calls and 0<=j<src["ports"],"unbound observation")
            labels.append(atom(("port",c,j)))
        elif op=="invoke":
            identity,slot,wires,price=args
            need(identity==source_id and slot==len(calls) and slot<2,"distinct actual private owner")
            need(type(price) is int and -8<=price<=8,"unsupported native load")
            candidate=admit(role["proof"],price)
            if rel is not None:need(candidate==rel,"incompatible station binding")
            rel=candidate
            need(len(wires)==2 and all(type(ix) is int and 0<=ix<i for ix in wires),"invocation arity")
            need(labels[wires[0]]==atom(("input",slot)),"arrival not shared with original")
            desired=atom(("input",2))
            if calls:
                desired.update({("port",calls[0],j):-1 for j in rel["ports"][0]})
            need(labels[wires[1]]==desired,"second station must consume actual unused capacity")
            calls.append(i)
            labels.append(atom(("call",i)))
        else: raise ValueError("unknown source instruction")
    need(len(calls)==2 and program["writeback"]==calls,"actual return owner/source instance")
    need(len(program["returns"])==2,"missing station")
    for c,outs in zip(calls,program["returns"]):
        need(len(outs)==3 and [labels[ix] for ix in outs]==[emitted(c,p) for p in rel["ports"]],"wrong emitted observations")
    d=program["deadline"]
    need(d["source"]==terminal["source"] and d["price"]==-2 and d["native_request"]==[1,0,1],"unbound terminal load")
    tr=admit(terminal,-2)
    need(d["prepare"]==[["zero",k,list(rel["state"][0])] for k in range(2)]
         and list(map(list,tr["ports"]))==list(map(list,d["observe"])),"terminal must consume actual cleared-debt records")
    return dict(stations=calls,actual_writeback=calls,station_source=source_id,terminal_source=d["source"],
                station_state=rel["state"],delivered=rel["ports"][0],price=[program["instructions"][k][-1] for k in calls],
                edges=[[calls[0],calls[1],"original capacity minus actual delivery"]],
                terminal="actual zero debts -> DPR original preparation -> work parity and bus carry",
                whole=digest(program))


def primitive(source,state,event,price,check_width=False):
    # Independent source reader. Each product and ordered addition uses IEEE
    # binary32. The optional integer shadow checks each intermediate operation.
    need(type(price) is int and -8<=price<=8,"native price must be an admitted integer")
    original=list(state)+list(event)
    need(len(state)==len(source["state"]) and len(event)==len(source["event"]) and
         all(type(x) is int and 0<=x<=b for x,b in zip(original,source["state"]+source["event"])),"original ABI")
    peak=0
    def native(v):
        nonlocal peak
        f=struct.unpack("!f",struct.pack("!f",v))[0]
        if check_width: need(f==v and abs(v)<2**24,"binary32 exact-integer premise")
        peak=max(peak,abs(int(v)))
        return f
    vs=[]
    for n in source["nodes"]:
        if n[0]=="x": v=native(original[n[1]])
        elif n[0]=="relu":v=native(max(0,vs[n[1]]))
        else:
            v=native(n[2])
            for p,w in n[1]:v=native(v+native(vs[p]*native(w)))
        vs.append(v)
    scores=[native(vs[a]+native(vs[b]*price)) for a,b,_,_ in source["rows"]]
    ties=[j for j in range(len(scores)) if scores[j]==min(scores)]
    j=ties[0]
    _,_,out,after=source["rows"][j]
    return dict(selected=j,ties=ties,scores=list(map(int,scores)),outputs=[int(vs[k]) for k in out],
                after=[int(vs[k]) for k in after],peak=peak)


def run(program,sources,station_state,events,native_terminal=None):
    need(len(station_state)==2,"two original private states required")
    state=[list(s) for s in station_state]
    bound=sources[next(n[1] for n in program["instructions"] if n[0]=="invoke")]["state"]
    need(all(len(s)==len(bound) and all(type(x) is int and 0<=x<=k for x,k in zip(s,bound))
             for s in state),"original station state outside carrier")
    trace=[]
    for event in events:
        need(len(event)==3 and all(type(v) is int and 0<=v<=b for v,b in zip(event,[2,2,3])),"parent event")
        vals=[]
        legs=[]
        for n in program["instructions"]:
            op,*a=n
            if op=="input":v=event[a[0]]
            elif op=="sum":v=a[1]+sum(vals[i]*w for i,w in a[0])
            elif op=="port":v=vals[a[0]]["outputs"][a[1]]
            elif op=="invoke":
                source,slot,indices,price=a
                inp=[vals[i] for i in indices]
                v=primitive(sources[source],state[slot],inp,price)
                legs.append(dict(before=state[slot],event=inp,actual=v))
            else:raise ValueError("unsupported physical node")
            vals.append(v)
        state=[vals[i]["after"] for i in program["writeback"]]
        trace.append(dict(ports=[[vals[i] for i in row] for row in program["returns"]],
                          budget=[leg["event"][1] for leg in legs],raw_state=state,stations=legs))
    t=program["deadline"]
    clear=[int(project(indices,state[k])==0) for _,k,indices in t["prepare"]]
    f=primitive(sources[t["source"]],clear,[],t["price"])
    work,bus=[project(p,f["outputs"]) for p in t["observe"]]
    if native_terminal:
        original=dict(aqa=clear[0],bqa=clear[1],aqb=0,ara=0,arb=0,bqb=0,bra=0,brb=0,r0=1,r1=0,r2=1)
        native=native_terminal(original)["actual"]
        need((work,bus,*f["after"])==(native["work"],native["plan"]["choices"]["bus"],
             native["actual_after"]["aqa"],native["actual_after"]["bqa"]),"published terminal mismatch")
    return dict(trace=trace,clear=clear,work=work,release=bus,after=f["after"],terminal=f,raw_state=state)
