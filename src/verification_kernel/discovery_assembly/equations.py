"""Independent signed normal forms. Rectification stays opaque until an owned law applies."""
from .source import need

# A form is a tuple of (atom, coefficient), with a distinct constant atom.
def add(terms, constant=0):
    result={("one",):constant}
    for form,w in terms:
        for atom,v in form:
            result[atom]=result.get(atom,0)+w*v
    return tuple(sorted((a,v) for a,v in result.items() if v))


def lin(*pairs, bias=0):
    return add(pairs,bias)


def pos(x):
    if not x: return ()
    if all(a==("one",) for a,_ in x): return add([],max(0,x[0][1]))
    return ((("positive",x),1),)


def symbol(i):
    return ((("original",i),1),)


def combine(indices,forms):
    return add((forms[j],1) for j in indices)


def forms(source):
    curr=[]
    for node in source["nodes"]:
        if node[0]=="x": curr.append(symbol(node[1]))
        elif node[0]=="sum": curr.append(add(((curr[p],w) for p,w in node[1]),node[2]))
        else: curr.append(pos(curr[node[1]]))
    return curr


def station_expansion(src, relation, bound, penalty):
    f=forms(src)
    originals=[symbol(i) for i in range(len(src["state"]))]
    b,m=[combine(p,originals) for p in relation["state"]]
    a,c=[symbol(len(originals)+i) for i in range(2)]
    n=lin((b,1),(a,1))
    z=lin((c,1),(m,-penalty))
    grant=lin((pos(z),1),(pos(lin((z,1),(n,-1))),-1))
    spill=pos(lin((n,1),bias=-bound))
    owed=lin((n,1),(spill,-1),(grant,-1))
    heat=lin((pos(lin((grant,1),bias=-1)),1),(pos(lin((grant,1),bias=-2)),-1))
    matches=[]
    for j,(_,_,outs,writes) in enumerate(src["rows"]):
        emitted=[combine(p,[f[x] for x in outs]) for p in relation["ports"]]
        returned=[combine(p,[f[x] for x in writes]) for p in relation["state"]]
        if emitted==[grant,owed,spill] and returned==[owed,heat]:
            matches.append(j)
    need(matches,"no expanded source row proves the collective service identity")
    return dict(rows=matches,stock=n,availability=z,delivered=grant,debt=owed,overflow=spill,
                returning_heat=heat,complete_source_retained=True)
