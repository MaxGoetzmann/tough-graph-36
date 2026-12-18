# A 35-vertex 4-regular 1-tough non-traceable graph (H35)

**Result.** f(1-tough, ¬traceable) ≤ 35. The known range becomes **22 ≤ f ≤ 35**.

This improves our previous upper bound of 36 (G36, `RESULT.md`) and the paper's bound of 40
(Lancia–Pippia–Rinaldi, arXiv:2112.05087, Table 1).

**Status.**
- Hand proof below.
- **Machine-checked in Lean 4**: `lean/H35.lean`, `theorem main_result`. Core Lean only: no
  Mathlib, no `sorry`, no `native_decide`. `#print axioms main_result` gives only `propext`,
  `Classical.choice` and `Quot.sound`. See "Lean proof" below.
- Independent computer checks for each property (see "Verification").
- Not peer-reviewed.

## The graph

Build H35 from 35 vertices as follows.
- **K4s:** A = {0,1,2,3}, B = {4,5,6,7}, C = {8,9,10,11}.
- **Single vertices:** x = 12, y = 13, h = 14.
- **Four copies of R5 = K5 − e:** R1 = {15..19}, R2 = {20..24}, R3 = {25..29}, R4 = {30..34}.
  In Ri = {s, s+1, ..., s+4}, the missing edge is s – (s+1). Its two degree-3 vertices are its
  *ports*: s is the "low" port and s+1 the "high" port.

Edges, besides those inside the blocks:
- x = 12 is adjacent to 0, 1 (in A) and 4, 5 (in B).
- y = 13 is adjacent to 2, 3 (in A) and 8, 9 (in C).
- The low ports go to the K4s: 6–15, 7–20 (B to R1, R2) and 10–25, 11–30 (C to R3, R4).
- h = 14 is adjacent to the four high ports 16, 21, 26, 31.

Picture:

    R1  R2         R3  R4          (each Ri also joined to h)
     \  /           \  /
      B  =  x  = A =  y  =  C      (each "=" is two edges into distinct K4 vertices)

The graph is simple and 4-regular, with 70 edges. It has a claw, centred at h (the only
claw centre). Its connectivity is 2, since {x, y} separates A.

Files:
- adjacency lists: `data/n35/H35.txt` (n, then 4 neighbours per line);
- edge list: `data/n35/H35_edges.txt`;
- both are written by `scripts/gen_lean35.py`, which also generates `lean/H35.lean`.

## Proof: not traceable

Let P be a Hamiltonian path.

1. **Each Ri has only two edges to the rest of the graph.** One goes to h, the other to its
   K4. So P does one of three things in Ri:
   - (a) traverses it, using both edges;
   - (b) holds exactly one endpoint, using one edge;
   - (c) holds both endpoints, which forces both edges (P is split into two pieces inside Ri),
     unless P lies entirely inside Ri, which is impossible.
2. **Exactly two Ri are traversed.** h lies on at most 2 edges of P. Every Ri of type (a) or (c)
   uses its edge at h, so at most 2 of the 4 blocks are of type (a) or (c). The other ≥ 2 blocks
   are of type (b) and each hold an endpoint. There are only 2 endpoints, so exactly 2 blocks are
   of type (b), and the other 2 use both edges. Those 2 cannot be of type (c), because the
   endpoints are already taken. So they are traversed, and they fill both of h's path edges. The
   two type-(b) blocks therefore attach to P through their low port, i.e. through B or C.
3. **What is left.** Removing the four Ri and h from P leaves exactly two subpaths. Together they
   cover W = A ∪ B ∪ C ∪ {x, y}, and each runs between two of the four "exit" vertices
   6, 7 (in B) and 10, 11 (in C).
4. **A can only be crossed one way.** No subpath ends in A, because the subpath ends are
   exits in B or C. So every maximal run of P inside A has a vertex on each side, and both of
   those vertices lie in N(A) \ A = {x, y}.
   - The two sides are distinct vertices, since P never repeats a vertex. So each run has the
     form x – (run) – y.
   - A second run would need x a second time. So there is exactly one run.
   - x's other P-neighbour is not in A: it would start a second run. N(x) = A ∪ {4, 5}, so that
     neighbour is in B. Likewise y's other P-neighbour is in C.

   So one subpath runs B … x A y … C, from a B-exit to a C-exit, and it uses both x and y.
5. **Contradiction.**
   - If the subpaths pair the exits as {6,7} and {10,11}, neither crosses from B to C, so A is
     never covered.
   - If they pair the exits as {B-exit, C-exit} twice, both subpaths must get from B to C. But
     every B–C path in W passes through x and y, and the A-covering subpath already uses both.

So H35 has no Hamiltonian path. ∎

## Proof: 1-tough

**Block-reduction lemma.** Let G be 2-connected and built from single vertices, K4 blocks (each
vertex with one outside edge) and R5 blocks (outside edges at the two ports only). If some S
violates 1-toughness, then some nonempty S' made only of single-vertex blocks also violates it.

*Proof.* Move vertices out of S without lowering c(G − S) − |S|:
- **R5 inner vertices.** If not all three are in S, putting them back joins an existing
  component. If all three are, putting them back costs at most 1 component while |S| drops by 3.
- **K4 blocks.** If only j < 4 of its vertices are in S, each one put back merges at most one
  further component. If all 4 are in S, putting the block back merges at most 4 components
  into 1 (or creates one new component) while |S| drops by 4.
- **R5 ports.** Each one put back merges at most one further component.

Each move keeps c − |S| ≥ 1. The process cannot end at S' = ∅: the step before would be
|S| = 1 with c ≥ 2, i.e. a cut vertex. ∎

For H35 the single-vertex blocks are x, y and h. Check every nonempty subset:
- {x}, {y}, {h}, {x,h}, {y,h} leave G connected.
- {x,y} leaves 2 components: A and the rest.
- {x,y,h} leaves 3 components: A, B ∪ R1 ∪ R2, and C ∪ R3 ∪ R4.

So c(G − S) ≤ |S| always, and H35 is 1-tough. Its toughness is exactly 1. ∎

*Shorter route (the one formalized).* h is the only claw centre. Every vertex v ≠ h of S is
therefore adjacent to at most 2 components of G − S, so putting v back loses at most one
component while |S| drops by 1. Since G is 2-connected, any S with c ≥ 2 has |S| ≥ 2, so it
contains such a v, and induction on |S| gives c ≤ |S|.

## Lean proof

Build (tested with Lean 4.34.0-rc2; run inside `lean/`, after `mkdir build`):

    lean -o build/Framework.olean Framework.lean
    LEAN_PATH=build lean -o build/HubTough.olean HubTough.lean
    LEAN_PATH=build lean -o build/CutCount.olean CutCount.lean
    LEAN_PATH=build lean -o build/OneClaw.olean OneClaw.lean
    LEAN_PATH=build lean H35.lean

`H35.lean` checks in about 6 s. `main_result` states: `nb` is 4-regular, simple and symmetric,
`OneTough nb`, and `¬ Traceable nb`. It uses the same target definitions (`IsHamPath`,
`Traceable`, `Reach`, `OneTough`) from `Framework.lean` as the G36 proof.

**Non-traceability (`CutCount.lean`).** The hand proof above is recast as a counting argument.
For a path P and a vertex set X, let cut(X) be the number of P-edges leaving X and ends(X) the
number of endpoints of P in X. Then cut(X) + ends(X) = 2·(number of runs of P in X)
(`cut_ends`), which is even, ≥ 2 when X is nonempty, and exactly 2 when |X| = 1
(`ham_cut_ends`). Also, a path uses any given edge at most once (`pc_ei_le`).

Apply this to the 10 blocks R1..R4, h, x, y, A, B, C and to x∪A, y∪A, x∪y∪A. Every cut splits
into counts c_k of P-edges between the 12 adjacent block pairs (`pc_split`), and the 8 pairs
Ri–h, Ri–K4 are single edges, so c_k ≤ 1 for those. The resulting linear constraints have
no solution:
- The four R5 blocks force both endpoints into R1..R4 and all four low-port edges into P.
- Then x and y each lie on exactly two P-edges, and the parities at B and at C force
  x–B and y–C each to carry an even number of P-edges (0 or 2).
- Then x∪A or y∪A is left by no P-edge, a contradiction.

Both steps are closed by `omega`. The finite facts (block decomposition, single edges) are
checked by `decide +kernel`.

**1-toughness (`OneClaw.lean`).** `oneTough_of_one_claw`: a 2-connected graph that is
claw-free at every vertex except one is 1-tough, by the induction above. For H35 the
hypotheses are `clawFreeExceptB nb 14` and BFS-order certificates of connectivity of G and of
every G − x, all checked by `decide +kernel`.

The proof needs only `Framework.lean` and `HubTough.lean` (reused from G36), plus the two new
general files and the instance `H35.lean`.

## Verification (two independent checks per property)

| property | check 1 | check 2 |
|---|---|---|
| simple, 4-regular | `four_regular` in Lean (kernel) | assertions in `scripts/gen_lean35.py` |
| non-traceable | Lean: `not_traceable` | `scripts/hp.c` (exhaustive DFS on all 35 vertices): no HP; 8.08M nodes, under 1 s |
| 1-tough | Lean: `one_tough` | `scripts/brute_tough.c`, brute force over **all** 2^35 subsets: max (c − \|S\|) over c ≥ 2 is **0** |

The original search session also checked these with programs that are **not in this
repository**:
- `adj2g6.py` and `skel.c` (degree checks);
- `search/dp.c`, a bitmask DP on the 19-vertex graph obtained by contracting each R5 to a
  vertex: NOT traceable;
- the lemma-based toughness test in `skel.c`.

Sanity checks from that session:
- `dp` gives the expected answers on F2 and F13 (traceable) and on F12 (not traceable).
- The contraction "R5 → degree-2 vertex" preserves traceability. R5 has a port-to-port
  Hamiltonian path, a Hamiltonian path from each port, and splits into two port-anchored paths.
  The leftover case, both endpoints inside one R5, corresponds to a Hamiltonian cycle in the
  contracted graph, so that graph is traceable then too.

## How it was found, and minimality within the searched families

(The search programs named here, `search/skel.c`, `search/wsearch.c` and
`search/skel_dump.c`, are not in this repository.)

**1. Block-skeleton search (`search/skel.c`).**
- Skeleton: a 4-regular multigraph with loops (`geng | multig -l4`).
- Node types: single vertex or K4.
- Each skeleton edge is plain or subdivided by an R5; loops must be R5-subdivided and sit on K4
  nodes.
- Toughness is tested with the lemma, over subsets of the single-vertex nodes only.

| k (skeleton nodes) | n range | 2-conn. + 1-tough candidates | non-traceable |
|---|---|---|---|
| ≤ 4 | 18–40 | — | 54, all at n = 40 (F14-type) |
| 5 | 22–35 | 22,934 | 0 |
| 6 | 22–35 | 181,168 | 6, all isomorphic to **H35** |
| 7 | 22–34 | ~0.8M | 0 |
| 8 | 22–34 | 4.56M | 0 |

So H35 is the unique minimum of this family for skeletons with at most 8 nodes. The family
contains F12, F13 and F14, but not G36: G36 needs 18 nodes.

**2. "Hub + 4 R5" frame (`search/wsearch.c`).**
- G = W + four R5 + hub h, where W is any connected graph with Σ(4 − deg) = 4.
- Every W with |W| ≤ 13 (n ≤ 34) was searched; 2.24M graphs at |W| = 13. No 1-tough
  non-traceable G exists.
- So H35 (|W| = 14) is minimum in this frame.

## Lower bound

Unchanged at 22. Combined with the claw-free result of the search session, any example on
fewer than 35 vertices must:
- contain a claw;
- lie outside the block families above.

## Cross-check of the block-reduction lemma

The lemma-based toughness test and brute force (`bt`) were compared on all 9,959 2-connected
block graphs with n ≤ 22 and skeletons of at most 6 nodes (`search/skel_dump.c`).
- Lemma says 1-tough: 9,478 graphs. Lemma says not 1-tough: 481.
- Disagreements: **0**.

(The Lean proof does not use the block-reduction lemma.)
