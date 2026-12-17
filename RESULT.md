# f(1-tough, ¬traceable) ≤ 36

**Claim.** There is a simple 4-regular, 1-tough graph on 36 vertices with no Hamiltonian path.
This improves the upper bound in Lancia–Pippia–Rinaldi (arXiv:2112.05087, Table 1) from

    22 ≤ f(1-tough, ¬traceable) ≤ 40      to      22 ≤ f(1-tough, ¬traceable) ≤ 36.

## The graph G36

Start from the truncated tetrahedron: 4 triangles (the **hubs**) joined by 6 further edges.
Replace each of those 6 edges `xy` (x and y in different triangles) by a copy of K4
`{b0,b1,b2,b3}`, joining x to b0 and b1, and y to b2 and b3.

* Hub vertices: 4 × 3 = 12. Each has degree 2 (its triangle) + 2 (its K4).
* K4 vertices: 6 × 4 = 24. Each has degree 3 (inside the K4) + 1 (a hub vertex).
* 36 vertices, 72 edges, 4-regular. It is 2-connected but not 3-connected, and claw-free.

Equivalently, G36 = L(R): the line graph of the multigraph R obtained from K4 by
replacing every edge `xy` with a path `x – p = w = q – y` whose two middle edges are doubled.
(So G36 is a line graph of a multigraph, but not of a simple cubic graph.)

Edge list: `data/g36_edges.txt` (vertices 0–11 are hub vertices; 12–35 are the K4s, 4 per gadget).

## Why it is not traceable (hub counting)

Call each K4 an *interior* with its own label (6 labels). Give each hub vertex the label of
the K4 it is attached to. Every edge either lies inside one hub, or joins two vertices with
the same label.

Walk along a Hamiltonian path P. P alternates between runs inside interiors and runs inside
hubs, because no edge joins two different interiors or two different hubs. Suppose the label
changes from i to j ≠ i between consecutive interior runs. Then the hub run in between starts
at a hub vertex labelled i and ends at one labelled j, so it uses **two distinct vertices of a
single hub**. A hub has only 3 vertices, so it can carry at most one label change. P therefore
changes label at most 4 times and sees at most 5 labels. But it must visit all 6 K4s.
Contradiction.

(This is a counting obstruction, but it counts *capacity of triangles*, not components
of G − S. The handoff's lesson 2c, "counting obstructions violate toughness", applies to vertex
cuts and does not cover this. Here G − (all hub vertices) has only 6 components against
|S| = 12.)

## Why it is 1-tough

G36 is claw-free and 2-connected. Matthews–Sumner (1984): a noncomplete connected claw-free
graph has toughness κ/2, so here τ ≥ 1. The direct argument: each component of G − S sees
≥ 2 vertices of S, and each vertex of S sees ≤ 2 components (claw-freeness). Double counting
gives c ≤ |S|.

## Verification

1. **Lean 4 (core, no Mathlib)**: `lean/G36.lean` proves `main_result`: 4-regular, simple,
   symmetric adjacency, `OneTough nb`, and `¬ Traceable nb`. It uses the unchanged target
   definitions (`IsHamPath`, `Traceable`, `Reach`, `OneTough`) from the handoff's `Framework.lean`.
   `lean/HubTough.lean` contains the two general theorems, fully proved with no `sorry`:
   * `not_traceable_of_hubs`: the hub-counting obstruction for any graph;
   * `oneTough_of_clawfree`: Matthews–Sumner for κ = 2, including the double-counting lemma.

   The finite hypotheses (4-regular, edge labelling, hub sizes, claw-free, 2-connected) are
   discharged by `decide +kernel`, so they are checked by the Lean kernel itself. Connectivity
   and 2-connectivity are certified by BFS orders of G and of every G − x. There is **no
   `native_decide`**: `#print axioms main_result` gives only `propext`, `Classical.choice`
   and `Quot.sound`. The instance file checks in about 3 s.
   Build (tested with Lean 4.34.0-rc2):

       lean -o build/Framework.olean Framework.lean
       LEAN_PATH=build lean -o build/HubTough.olean HubTough.lean
       LEAN_PATH=build lean G36.lean

2. **Independent computer checks** (C, in `scripts/`):
   * an exhaustive Hamiltonian-path search (`hp.c`, with pruning) finds none (32M search nodes).
     The same program finds paths in traceable test graphs and in 20 random 2-switch
     perturbations of G36, and confirms the handoff's 30-vertex non-traceable test graph;
   * brute force over **all** vertex subsets S (|S| ≤ 18, about 4.4·10^10 sets) using the
     handoff's `brute_tough.c`: max over c(G−S) ≥ 2 of c(G−S) − |S| is 0, so G36 is 1-tough
     (and τ = 1 exactly).

## How far this method goes (why 36 and not less)

Within hub counting you need #interiors ≥ #hubs + 2. Each interior needs ≥ 2 attachment
vertices (2-connectivity). A hub of size 2k+1 carries at most k changes. That forces at least
4 hubs of size 3, hence 6 interiors on 12 attachments.
* With triangle hubs, each interior is attached by two vertices that send 2 edges each, and
  the smallest such interior is K4. That gives 12 + 24 = 36.
* Path-shaped hubs a–b–c allow cheaper triangle interiors (4 P3 hubs would give 32, 3 give 33,
  2 give 34). But deleting all middle vertices b always leaves more components than |S|. For
  example, the 32-vertex version has |S| = 4 and 6 components. A single P3 hub creates a cut
  vertex.

So going below 36 needs a genuinely different (non-counting) obstruction.

The handoff's suggested route, line graphs of cubic graphs, cannot beat 40 by these methods.
Pure counting needs a cubic graph on ≥ 28 vertices (line graph on 42), and the smallest cubic
"non-traversable" 2-port piece found by hand has 10 vertices. The gain came from allowing
**multigraph** roots: the doubled-edge gadget p=w=q costs 4 line-graph vertices instead of 5.
