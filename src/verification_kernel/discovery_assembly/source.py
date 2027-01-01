"""Source format: feed-forward integer sums/ReLUs and complete affine-price alternatives."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import json


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def digest(obj):
    return sha256(canonical(obj)).hexdigest()


def read(path):
    return json.loads(Path(path).read_bytes())


def save(path, obj):
    p = Path(path)
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open("xb") as f:
        f.write(canonical(obj) + b"\n")


def need(test, message):
    if not test:
        raise ValueError(message)


class Graph:
    """Build a source without annotations or semantic intermediate names."""
    def __init__(self, width):
        self.nodes = []
        self.memo = {}
        self.inputs = [self.add(["x", i]) for i in range(width)]

    def add(self, node):
        key = canonical(node)
        if key not in self.memo:
            self.memo[key] = len(self.nodes)
            self.nodes.append(node)
        return self.memo[key]

    def lin(self, terms=(), bias=0):
        return self.add(["sum", [[n, w] for n, w in terms if w], bias])

    def pos(self, node):
        return self.add(["relu", node])


def states(bounds):
    return product(*(range(bound + 1) for bound in bounds))


def projections(width):
    return [(i,) for i in range(width)] + [(i, j) for i in range(width) for j in range(i+1,width)]


def project(indices, values):
    return sum(values[i] for i in indices)


def evaluate(graph, original):
    values = []
    for node in graph:
        if node[0] == "x":
            value = original[node[1]]
        elif node[0] == "relu":
            value = max(0, values[node[1]])
        else:
            value = node[2] + sum(w * values[k] for k,w in node[1])
        values.append(value)
    return values


def rows(source, state, event):
    n = evaluate(source["nodes"], tuple(state) + tuple(event))
    return [(n[a], n[b], tuple(n[i] for i in out), tuple(n[i] for i in nxt))
            for a,b,out,nxt in source["rows"]]


def validate(source):
    need(set(source) == {"abi", "state", "event", "nodes", "rows", "ports"} and
         source["abi"] == "affine-menu/integer-relu/v1", "unsupported numerical source")
    bounds = source["state"] + source["event"]
    need(all(type(x) is int and 0 <= x <= 32 for x in bounds), "finite integer ABI")
    length = len(source["nodes"])
    for j,n in enumerate(source["nodes"]):
        def dep(i):
            return type(i) is int and 0 <= i < j
        ok = (n[0] == "x" and len(n) == 2 and type(n[1]) is int and 0 <= n[1] < len(bounds)
              or n[0] == "relu" and len(n) == 2 and dep(n[1])
              or n[0] == "sum" and len(n) == 3 and type(n[2]) is int
              and all(dep(i) and type(w) is int for i,w in n[1]))
        need(ok, "invalid signed source node")
    need(source["rows"] and source["ports"] > 0, "empty numerical menu")
    for a,b,out,nxt in source["rows"]:
        need(len(out) == source["ports"] and len(nxt) == len(source["state"])
             and all(type(i) is int and 0 <= i < length for i in [a,b,*out,*nxt]), "row ABI mismatch")


def transitions(source):
    validate(source)
    cases = []
    for s in states(source["state"]):
        for e in states(source["event"]):
            rs = rows(source,s,e)
            need(all(all(0<=v<=k for v,k in zip(r[3],source["state"])) for r in rs), "writer escapes carrier")
            cases.append((s,e,rs))
    return cases


def winner(rs, load):
    scores = [a+b*load for a,b,_,_ in rs]
    ties = [i for i,v in enumerate(scores) if v == min(scores)]
    return ties[0], ties, scores


def arrangement(cases):
    breaks = set()
    for _,_,rs in cases:
        for i,(a,b,_,_) in enumerate(rs):
            for c,d,_,_ in rs[:i]:
                if b != d:
                    breaks.add(Fraction(c-a,b-d))
    pts = sorted(breaks)
    cells = []
    for i in range(len(pts)+1):
        lo = pts[i-1] if i else None
        hi = pts[i] if i < len(pts) else None
        sample = ((lo+hi)/2 if lo is not None and hi is not None else
                  lo+1 if lo is not None else hi-1 if hi is not None else Fraction(0))
        cells.append((lo,hi,False,sample))
        if hi is not None:
            cells.append((hi,hi,True,hi))
    return cells


def encode(cell):
    lo,hi,point,_ = cell
    return [None if lo is None else str(lo), None if hi is None else str(hi), point]


def inside(cell, x):
    lo,hi,point = cell
    return x==Fraction(lo) if point else (lo is None or Fraction(lo)<x) and (hi is None or x<Fraction(hi))


def step(source,s,e,price):
    need(len(s)==len(source["state"]) and len(e)==len(source["event"]) and
         all(type(x) is int and 0<=x<=hi for x,hi in zip([*s,*e],source["state"]+source["event"])), "original ABI")
    rs = rows(source,s,e)
    ix,ties,scores = winner(rs,Fraction(price))
    return dict(selected=ix,ties=ties,scores=list(map(str,scores)),outputs=rs[ix][2],after=rs[ix][3])
