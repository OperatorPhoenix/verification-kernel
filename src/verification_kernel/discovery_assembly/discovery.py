"""Intersect the complete source relations. Neither source IDs nor request names dispatch recovery."""
from itertools import product
from .source import arrangement, digest, encode, inside, need, project, projections, states, transitions


def expr(x, variables):
    if type(x) is int:
        return x
    if isinstance(x,str):
        return variables[x]
    op, *args = x
    a,b = [expr(arg,variables) for arg in args]
    if op == "+": return a+b
    if op == "-": return a-b
    if op == "*": return a*b
    if op == "min": return min(a,b)
    if op == "max": return max(a,b)
    if op == "%": return a%b
    if op == "//": return a//b
    if op == ">=": return int(a>=b)
    raise ValueError("unknown demand operator")


def station_demand(bound, penalty):
    n = ["min",bound,["+","s0","i0"]]
    cap = ["max",0,["-","i1",["*",penalty,"s1"]]]
    grant = ["min",n,cap]
    debt = ["-",n,grant]
    return dict(state=[bound,1], event=[2,3],
                ports=[grant,debt,["-",["+","s0","i0"],n]],
                write=[debt,[">=",grant,2]])


def dpr_demand():
    return dict(state=[2],event=[],ports=[["%","s0",2],["//","s0",2]],write=[["*",2,["//","s0",2]]])


def variables(summary,event):
    return {**{f"s{i}": x for i,x in enumerate(summary)}, **{f"i{i}": x for i,x in enumerate(event)}}


def law(demand, summary,event):
    env = variables(summary,event)
    return ([expr(x,env) for x in demand["ports"]], [expr(x,env) for x in demand["write"]])


def find(source,demand):
    cases = transitions(source)
    need(source["event"]==demand["event"] and len(demand["state"])==len(demand["write"]), "demand ABI")
    cells = arrangement(cases)
    source_states = list(states(source["state"]))
    sp = projections(len(source["state"]))
    choices = [[p for p in sp if max(project(p,s) for s in source_states)==bound] for bound in demand["state"]]
    full = set(states(demand["state"]))
    roles = []
    for binding in product(*choices):
        state = lambda q: tuple(project(p,q) for p in binding)
        if {state(q) for q in source_states} == full:
            roles.append((binding,[law(demand,state(q),e) for q,e,_ in cases]))
    op = projections(source["ports"])
    viable = {}
    current_only = []
    rejected = {}
    signatures = {}
    for j,cell in enumerate(cells):
        sample = cell[-1]
        # Multiplying by the same positive denominator preserves every score and tie.
        winners = tuple(min(range(len(rs)),key=lambda i:rs[i][0]*sample.denominator+rs[i][1]*sample.numerator)
                        for _,_,rs in cases)
        if winners in signatures:
            for key in signatures[winners]:
                viable[key].append(j)
            continue
        accepted = []
        signatures[winners] = accepted
        actual = [rs[i] for (_,_,rs),i in zip(cases,winners)]
        fields = {}
        for p in op:
            fields.setdefault(tuple(project(p,r[2]) for r in actual),[]).append(p)
        for binding,expected in roles:
            matches = [fields.get(tuple(v[0][k] for v in expected),[]) for k in range(len(demand["ports"]))]
            if not all(matches):
                rejected.setdefault("missing joint observation",dict(cell=j,state_binding=binding,
                                    missing_port=next(k for k,x in enumerate(matches) if not x)))
                continue
            failure = next((i for i,(r,v) in enumerate(zip(actual,expected))
                            if [project(p,r[3]) for p in binding]!=v[1]),None)
            if failure is not None:
                if len(current_only)<4:
                    q,e,_ = cases[failure]
                    current_only.append(dict(cell=j,original=q,event=e,state_binding=binding,
                                             actual_writer=actual[failure][3],required=expected[failure][1]))
                continue
            for outputs in product(*matches):
                key = (binding,outputs)
                accepted.append(key)
                viable.setdefault(key,[]).append(j)
    ordered = sorted(viable,key=lambda k:(-len(viable[k]), sum(map(len,k[0]+k[1])), k))
    return dict(source=digest(source), demand=digest(demand), cells=[encode(c) for c in cells],
                relations=[dict(state=k[0],ports=k[1],cells=viable[k]) for k in ordered],
                weak_writer=current_only, refusals=rejected,
                cost=dict(original_events=len(cases),complete_alternatives=sum(len(r) for _,_,r in cases),
                          load_cells=len(cells),distinct_winner_words=len(signatures),state_bindings=len(roles),
                          port_expressions=len(op),exact_signature_values=len(signatures)*len(cases)*len(op)))


def admit(cert, price, relation=0):
    from fractions import Fraction
    need(type(relation) is int and 0<=relation<len(cert["relations"]), "unadmitted binding")
    r = cert["relations"][relation]
    need(any(inside(cert["cells"][j], Fraction(price)) for j in r["cells"]), "load outside discovered contract")
    return r


def interval(cert,relation=0):
    r=cert["relations"][relation]
    runs=[]
    for j in r["cells"]:
        if runs and runs[-1][-1]+1==j: runs[-1].append(j)
        else: runs.append([j])
    return [dict(lo=cert["cells"][u[0]][0],closed_lo=cert["cells"][u[0]][2],
                 hi=cert["cells"][u[-1]][1],closed_hi=cert["cells"][u[-1]][2]) for u in runs]
