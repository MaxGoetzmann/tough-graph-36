import json,ast,sys
d=json.load(open(sys.argv[1])); names=[ast.literal_eval(x) for x in d['names']]; adj=d['adj']
n=len(adj)
pairs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
isHub=[]; hid=[]; lab=[]
for nm in names:
    if nm[0]=='h': isHub.append('true'); hid.append(nm[1]); lab.append(pairs.index(tuple(nm[2])))
    else: isHub.append('false'); hid.append(0); lab.append(pairs.index(tuple(nm[1])))
def arr(xs): return "#[" + ", ".join(map(str,xs)) + "]"
nbstr = "#[" + ",\n  ".join("[" + ", ".join(map(str,a)) + "]" for a in adj) + "]"
m=max(lab)+1
def bfs(skip):
    start=0 if skip!=0 else 1
    order=[start]; seen={start}
    for u in order:
        for w in adj[u]:
            if w!=skip and w not in seen: seen.add(w); order.append(w)
    assert len(order)==n-(0 if skip is None else 1)
    return order
lst=lambda L:"["+", ".join(map(str,L))+"]"
ord0=lst(bfs(None))
ordarr="#["+",\n  ".join(lst(bfs(x)) for x in range(n))+"]"
out=f'''import HubTough
/-!
# A 4-regular, 1-tough, non-traceable graph on {n} vertices

Construction: take the truncated tetrahedron (4 triangles = "hubs") and replace each of its
6 non-triangle edges `xy` by a copy of K4 `{{b0,b1,b2,b3}}`, joining x to b0,b1 and y to b2,b3.
Equivalently: the line graph of the multigraph obtained from K4 by replacing every edge
`xy` with a path `x - p = w = q - y` whose middle two edges are doubled.

* non-traceable: hub obstruction (4 hubs of size 3, 6 interior labels; 6 > 4 + 1);
* 1-tough: claw-free and 2-connected (Matthews–Sumner).

All finite checks are discharged by `decide +kernel` (checked by the Lean kernel; no
`native_decide`).
-/
namespace HamTough
namespace G{n}

def nbArr : Array (List (Fin {n})) := {nbstr}
def nb (v : Fin {n}) : List (Fin {n}) := nbArr[v.val]!

def isHubArr : Array Bool := {arr(isHub)}
def hidArr : Array Nat := {arr(hid)}
def labArr : Array Nat := {arr(lab)}
def isHub (v : Fin {n}) : Bool := isHubArr[v.val]!
def hid (v : Fin {n}) : Nat := hidArr[v.val]!
def lab (v : Fin {n}) : Nat := labArr[v.val]!
def hubs : List Nat := [0, 1, 2, 3]

/-- simple and 4-regular -/
theorem four_regular : ∀ v : Fin {n}, (nb v).length = 4 ∧ (nb v).Nodup ∧ v ∉ nb v := by
  decide +kernel

theorem hsym : ∀ a b : Fin {n}, Adj nb a b = true → Adj nb b a = true := by decide +kernel

/-! ### non-traceability -/

theorem hE : ∀ u v : Fin {n}, Adj nb u v = true →
    (isHub u = true ∧ isHub v = true ∧ hid u = hid v) ∨
    ((isHub u && isHub v) = false ∧ lab u = lab v) := by decide +kernel

theorem hsz : ∀ h ∈ hubs, (List.finRange {n}).countP (fun v => isHub v && hid v == h) ≤ 3 := by
  decide +kernel

theorem hin : ∀ v : Fin {n}, isHub v = true → hid v ∈ hubs := by decide +kernel

theorem hlab : ∀ i < {m}, ∃ v : Fin {n}, isHub v = false ∧ lab v = i := by decide +kernel

theorem not_traceable : ¬ Traceable nb :=
  not_traceable_of_hubs isHub hid lab hubs {m} hE hsz hin hlab (by decide)

/-! ### 1-toughness -/

theorem cf_ok : clawFreeB nb = true := by decide +kernel

/-- BFS order of `G` (connectivity certificate) -/
def ord0 : List (Fin {n}) := {ord0}

/-- BFS order of `G - x` for each `x` (2-connectivity certificates) -/
def ordArr : Array (List (Fin {n})) := {ordarr}
def ord (x : Fin {n}) : List (Fin {n}) := ordArr[x.val]!

theorem conn_ok : orderCheck nb (fun _ => false) ord0 = true := by decide +kernel

theorem conn2_ok : ∀ x : Fin {n}, orderCheck nb (fun y => decide (y = x)) (ord x) = true := by
  decide +kernel

theorem one_tough : OneTough nb := oneTough_of_orders hsym cf_ok ord0 conn_ok ord conn2_ok

/-- **Main result.** A simple 4-regular graph on {n} vertices that is 1-tough and has no
Hamiltonian path. -/
theorem main_result :
    (∀ v : Fin {n}, (nb v).length = 4 ∧ (nb v).Nodup ∧ v ∉ nb v) ∧
    (∀ a b : Fin {n}, Adj nb a b = true → Adj nb b a = true) ∧
    OneTough nb ∧ ¬ Traceable nb :=
  ⟨four_regular, hsym, one_tough, not_traceable⟩

end G{n}
end HamTough
'''
open(sys.argv[2],'w').write(out)
