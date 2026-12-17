# Process

**Opus 5.5 High** no skills

> Claude, pick a super niche open math problem and solve it with lean. It has to be older than September 2026 and under the radar ideally it's even older, where other people LLMs likely have gotten to it yet like 2021 era

> Brute forcing at this stage is also the wrong path forward. Tell yourself to do more thinking

# A 36-vertex 4-regular 1-tough non-traceable graph

**Result:** f(1-tough, ¬traceable) ≤ 36. There exists a simple 4-regular, 1-tough graph on
36 vertices with no Hamiltonian path.

This improves the upper bound 40 from G. Lancia, E. Pippia, F. Rinaldi, *Proving hamiltonian
properties in connected 4-regular graphs: an ILP-based approach*, arXiv:2112.05087 (2021);
J. Applied & Industrial Math. 16(2):252–266 (2022), Table 1. The known range becomes

    22 ≤ f(1-tough, ¬traceable) ≤ 36

(lower bound 22 from the same paper). The exact value is still open.

Status: machine-checked in Lean 4 (core, no Mathlib, no `sorry`, no `native_decide`;
axioms used are only `propext`, `Classical.choice` and `Quot.sound`). It was also checked
independently by exhaustive computer search. It has not been peer-reviewed.

## Key facts (for quick reference)

| property | value |
|---|---|
| vertices / edges | 36 / 72 |
| regularity | 4-regular, simple |
| toughness | exactly 1 (1-tough; some S has c(G−S) = \|S\|) |
| connectivity | 2-connected, not 3-connected |
| claw-free | yes |
| traceable (has Hamiltonian path) | **no** |
| structure | line graph of a multigraph; truncated tetrahedron with its 6 inter-triangle edges replaced by K4 gadgets |

## Construction

Take the truncated tetrahedron: 4 triangles ("hubs") joined by 6 further edges. Replace each
of those 6 edges `xy` by a copy of K4 `{b0,b1,b2,b3}`, joining x to b0 and b1, and y to b2
and b3.

Equivalently, G = L(R), where R is K4 with every edge `xy` replaced by a path
`x – p = w = q – y` whose two middle edges are doubled.

Edge list (0-indexed; vertices 0–11 are hub vertices, 12–35 are the six K4s, 4 vertices each):
`data/g36_edges.txt`. Adjacency lists: `data/g36.txt`.

## Proof sketch

**Not traceable (hub counting).** Label each K4 with its own label (6 labels), and give each
hub vertex the label of the K4 it touches. Every edge either lies inside one hub or joins two
vertices with the same label. Along a Hamiltonian path, a change of label between consecutive
K4 visits must pass through a single hub and use two distinct vertices of it. A hub has 3
vertices, so it allows at most one change. With 4 hubs the path sees at most 5 labels, but it
must visit all 6 K4s. Contradiction.

General form (Lean theorem `not_traceable_of_hubs`): partition the vertices into labelled
interior vertices and hub vertices, where hubs have at most 3 vertices and every edge is
intra-hub or joins equal labels. If #labels ≥ #hubs + 2, the graph is not traceable.

**1-tough.** G is claw-free and 2-connected. By Matthews–Sumner (J. Graph Theory 8 (1984)),
a noncomplete connected claw-free graph has toughness κ/2 ≥ 1. Lean theorem:
`oneTough_of_clawfree`.

Note: this is a counting obstruction that does not violate toughness. It counts the
transfer capacity of triangles, not components of G − S. Deleting all 12 hub vertices leaves
only 6 components.

## Verification

- `lean/Framework.lean`: target definitions (`IsHamPath`, `Traceable`, `Reach`, `OneTough`).
- `lean/HubTough.lean`: general theorems (hub obstruction; Matthews–Sumner for κ = 2).
- `lean/G36.lean`: the instance, ending in `theorem main_result`.

Build (tested with Lean 4.34.0-rc2):

    lean -o build/Framework.olean Framework.lean
    LEAN_PATH=build lean -o build/HubTough.olean HubTough.lean
    LEAN_PATH=build lean G36.lean

Independent checks (`scripts/`): an exhaustive Hamiltonian-path search (`hp.c`) finds none.
A brute force over all vertex subsets with |S| ≤ 18 confirms 1-toughness.

Full write-up, including why this method cannot go below 36: `RESULT.md`.

## Keywords

4-regular graph, quartic graph, 1-tough, toughness, Chvátal toughness, traceable,
Hamiltonian path, non-traceable, claw-free, line graph, Matthews–Sumner, Lancia–Pippia–Rinaldi,
extremal graph theory, smallest order, Lean 4 formal proof.
