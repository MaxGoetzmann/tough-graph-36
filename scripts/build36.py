# G36: truncated tetrahedron hubs (4 triangles) + 6 K4 gadgets.
# Equivalent: line graph of the multigraph R obtained from K4 by replacing every edge xy
# with x - p = w = q - y  (p,q degree 3, w degree 4, '=' a double edge).
import itertools, json
V=[]; idx={}
def v(name):
    if name not in idx: idx[name]=len(V); V.append(name)
    return idx[name]
E=set()
def e(a,b):
    a,b=v(a),v(b); E.add((min(a,b),max(a,b)))
pairs=list(itertools.combinations(range(4),2))
# hub vertex h(x,g): the attachment of gadget g at skeleton vertex x
for x in range(4):
    gs=[g for g in pairs if x in g]
    for g1,g2 in itertools.combinations(gs,2): e(('h',x,g1),('h',x,g2))
for g in pairs:
    i,j=g
    B=[('k',g,t) for t in range(4)]  # K4 interior: B0,B1 near i ; B2,B3 near j
    for a,b in itertools.combinations(B,2): e(a,b)
    e(('h',i,g),B[0]); e(('h',i,g),B[1]); e(('h',j,g),B[2]); e(('h',j,g),B[3])
n=len(V); adj=[set() for _ in range(n)]
for a,b in E: adj[a].add(b); adj[b].add(a)
assert all(len(s)==4 for s in adj), [len(s) for s in adj]
print("n",n,"m",len(E))
json.dump({"names":[str(x) for x in V],"adj":[sorted(s) for s in adj]},open("g36.json","w"))
# claw-free
cf=all(any(b in adj[a] for a,b in itertools.combinations(t,2)) for u in range(n) for t in itertools.combinations(adj[u],3))
print("claw-free",cf)
def conn(rem):
    rest=[u for u in range(n) if u not in rem]; seen={rest[0]}; st=[rest[0]]
    while st:
        u=st.pop()
        for w in adj[u]:
            if w not in rem and w not in seen: seen.add(w); st.append(w)
    return len(seen)==len(rest)
print("connected",conn(set()),"2-connected",all(conn({x}) for x in range(n)),
      "3-connected",all(conn({x,y}) for x,y in itertools.combinations(range(n),2)))
with open("g36.txt","w") as f:
    f.write(f"{n}\n")
    for u in range(n): f.write(" ".join(map(str,sorted(adj[u])))+"\n")
