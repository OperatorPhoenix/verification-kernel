"""Synthesize a shared-capacity wire, then emit an anonymous two-station program."""
from fractions import Fraction
from itertools import product
from .source import digest, need, project, projections, transitions, winner
from .discovery import admit, law


def observe(relation,field,values):
    return [project(p,values) for p in relation[field]]


def synthesize(source, contract, demand, price):
    rel=admit(contract,price)
    need(contract["source"]==digest(source) and contract["demand"]==digest(demand),"source or demand differs")
    # All candidates receive the same actual budget. Try the budget itself and every
    # budget +/- a permitted physical projection. Check against the signed load contract.
    probes=[]
    for q,e,rs in transitions(source):
        idx=winner(rs,Fraction(price))[0]
        wanted,_=law(demand,observe(rel,"state",q),e)
        probes.append((e[1],rs[idx][2],e[1]-wanted[0]))
    candidates=[(sign,p) for p in projections(source["ports"]) for sign in (-1,1)]+[(0,())]
    valid=[(s,p) for s,p in candidates if all(c+s*project(p,v)==w for c,v,w in probes)]
    need(valid,"no realized shared-budget wire")
    valid.sort(key=lambda item:(len(item[1]),item))
    return valid,dict(candidates=len(candidates),original_events=len(probes),valid=len(valid))


def build(source, cert, demand, dpr, dp, price=0):
    from .discovery import dpr_demand
    need(dp["source"]==digest(dpr) and dp["demand"]==digest(dpr_demand()),"terminal source provenance")
    r=admit(cert,price)
    t=admit(dp,-2)
    ws,cost=synthesize(source,cert,demand,price)
    sign,wire=ws[0]
    # SSA node numbers are transport addresses only. Both private source states
    # and every emitted numeric port survive in the constituent expansion.
    code=[]
    def op(*args):
        code.append(list(args))
        return len(code)-1
    left,right,cap=[op("input",i) for i in range(3)]
    def invoke(slot,arrival,budget):
        return op("invoke",digest(source),slot,[arrival,budget],price)
    first=invoke(0,left,cap)
    def readport(call,p):
        leaves=[[op("port",call,k),1] for k in p]
        return op("sum",leaves,0)
    debit=readport(first,wire)
    available=op("sum",[[cap,1],[debit,sign]],0)
    second=invoke(1,right,available)
    station_ports=[[readport(call,p) for p in r["ports"]] for call in (first,second)]
    # The originals for DPR are deposited once, after the event word.
    # Terminal procedure starts with this preparation, never a fictitious new
    # clearing of either station's physical memory.
    terminal=dict(source=digest(dpr),price=-2,prepare=[["zero",slot,p] for slot in (0,1) for p in r["state"][:1]],
                  observe=t["ports"],native_request=[1,0,1])
    program=dict(abi="two-private-stations/deadline-v1",instructions=code,
                 returns=station_ports,writeback=[first,second],deadline=terminal)
    return program,cost


def ideal(demand,initial,events):
    state=[list(s) for s in initial]
    trace=[]
    for a,b,c in events:
        left,s1=law(demand,state[0],[a,c])
        residual=c-left[0]
        right,s2=law(demand,state[1],[b,residual])
        state=[s1,s2]
        trace.append(dict(ports=[left,right],budget=[c,residual],state=state))
    clear=[int(s[0]==0) for s in state]
    total=sum(clear)
    return dict(trace=trace,clear=clear,work=total%2,release=total//2,after=[total//2]*2)


def distinguish(demand):
    # Find a causal, delayed distinction. Change only the first common capacity.
    # Require both sides active and neither side cleared on just one of the
    # prefixes, plus a strict later consequence after identical follow-up.
    initial=[[0,0],[0,0]]
    for al,ar in product((2,1),repeat=2):
        for c,d in ((1,2),(2,3),(1,3)):
            for c2 in range(1,4):
                u=[[al,ar,c],[0,0,c2]]
                v=[[al,ar,d],[0,0,c2]]
                x,y=ideal(demand,initial,u),ideal(demand,initial,v)
                if x["release"]!=y["release"] and all(
                    any(s[0]>0 for s in w["trace"][0]["state"]) for w in (x,y)):
                    return dict(initial=initial,left=u,right=v,expected_left=x,expected_right=y)
    raise ValueError("no separating deadline word in frozen search")
