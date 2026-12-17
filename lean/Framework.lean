/-!
# Generic framework: Hamiltonian paths, toughness, and the two-edge-cut argument

Everything here is proved in core Lean 4 (no Mathlib).  Graphs on `Fin N` are given by
neighbour lists `nb : Fin N → List (Fin N)`.
-/
namespace HamTough

variable {N : Nat}

/-- adjacency from neighbour lists -/
def Adj (nb : Fin N → List (Fin N)) (a b : Fin N) : Bool := (nb a).contains b

/-- consecutive entries are adjacent -/
def Chain (nb : Fin N → List (Fin N)) : List (Fin N) → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => Adj nb a b = true ∧ Chain nb (b :: l)

/-- A Hamiltonian path: every vertex exactly once, consecutive vertices adjacent. -/
def IsHamPath (nb : Fin N → List (Fin N)) (p : List (Fin N)) : Prop :=
  p.Nodup ∧ (∀ v, v ∈ p) ∧ Chain nb p

def Traceable (nb : Fin N → List (Fin N)) : Prop := ∃ p, IsHamPath nb p

/-- `Reach nb S a b`: there is a walk from `a` to `b` avoiding the vertex set `S`. -/
inductive Reach (nb : Fin N → List (Fin N)) (S : Fin N → Bool) : Fin N → Fin N → Prop
  | refl {a} : S a = false → Reach nb S a a
  | step {a b c} : S a = false → Adj nb a b = true → Reach nb S b c → Reach nb S a c

/-- 1-tough (Chvátal): whenever deleting a vertex set `S` leaves at least two components,
it leaves at most `|S|` of them.  Components are witnessed by pairwise disconnected
representatives `T`. -/
def OneTough (nb : Fin N → List (Fin N)) : Prop :=
  ∀ S T : List (Fin N), S.Nodup → T.Nodup → (∀ t ∈ T, t ∉ S) →
    T.Pairwise (fun x y => ¬ Reach nb (fun v => decide (v ∈ S)) x y) →
    2 ≤ T.length → T.length ≤ S.length

/-! ## Reachability -/

theorem Reach.trans {nb : Fin N → List (Fin N)} {S} {a b c : Fin N}
    (h1 : Reach nb S a b) (h2 : Reach nb S b c) : Reach nb S a c := by
  revert h2
  induction h1 with
  | refl _ => exact id
  | step ha hab _ ih => exact fun h2 => .step ha hab (ih h2)

theorem Reach.tail {nb : Fin N → List (Fin N)} {S} {a b c : Fin N}
    (h : Reach nb S a b) (hbc : Adj nb b c = true) (hc : S c = false) : Reach nb S a c := by
  revert hbc
  induction h with
  | refl ha => exact fun hbc => .step ha hbc (.refl hc)
  | step ha hab _ ih => exact fun hbc => .step ha hab (ih hbc)

theorem Reach.symm {nb : Fin N → List (Fin N)} {S}
    (hsym : ∀ a b, Adj nb a b = true → Adj nb b a = true) {a b : Fin N}
    (h : Reach nb S a b) : Reach nb S b a := by
  induction h with
  | refl ha => exact .refl ha
  | step ha hab _ ih => exact Reach.tail ih (hsym _ _ hab) ha

/-! ## Pigeonhole -/

theorem pigeon {α β : Type} [DecidableEq β] (rel : α → β → Prop) :
    ∀ (T : List α) (R : List β), (∀ t ∈ T, ∃ r ∈ R, rel t r) →
      T.Pairwise (fun x y => ∀ r, rel x r → rel y r → False) → T.length ≤ R.length
  | [], _, _, _ => Nat.zero_le _
  | a :: T, R, hcov, hpw => by
    obtain ⟨ra, hra, hrel⟩ := hcov a (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have ih : T.length ≤ (R.erase ra).length := pigeon rel T (R.erase ra) (by
      intro t ht
      obtain ⟨r, hr, hrt⟩ := hcov t (List.mem_cons_of_mem _ ht)
      refine ⟨r, ?_, hrt⟩
      have hne : r ≠ ra := fun h => hpw'.1 t ht ra hrel (h ▸ hrt)
      exact (List.mem_erase_of_ne hne).mpr hr) hpw'.2
    rw [List.length_erase_of_mem hra] at ih
    have hpos : 0 < R.length := List.length_pos_of_mem hra
    simp only [List.length_cons]
    omega

theorem len_le_of_nodup_sub {α : Type} [DecidableEq α] (l1 l2 : List α) (h1 : l1.Nodup)
    (hs : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length :=
  pigeon (fun x y => x = y) l1 l2 (fun t ht => ⟨t, hs t ht, rfl⟩)
    (List.Pairwise.imp (fun hne r h1 h2 => hne (h1.trans h2.symm)) h1)

/-- the key consequence of a root certificate: pairwise-disconnected sets are no larger than `R` -/
theorem roots_bound {nb : Fin N → List (Fin N)} (hsym : ∀ a b, Adj nb a b = true → Adj nb b a = true)
    (S : Fin N → Bool) (R T : List (Fin N))
    (hR : ∀ w, S w = false → ∃ r ∈ R, Reach nb S w r)
    (hT : ∀ t ∈ T, S t = false)
    (hpw : T.Pairwise (fun x y => ¬ Reach nb S x y)) : T.length ≤ R.length :=
  pigeon (fun t r => Reach nb S t r) T R (fun t ht => hR t (hT t ht))
    (List.Pairwise.imp (fun hn r h1 h2 => hn (h1.trans (h2.symm hsym))) hpw)

/-! ## Case A: a vertex `v ∈ S` such that `G - v` has a Hamiltonian path -/

def headFree (S : Fin N → Bool) : List (Fin N) → Nat
  | [] => 0
  | x :: _ => if S x then 0 else 1

theorem pathRoots (nb : Fin N → List (Fin N)) (S : Fin N → Bool) :
    ∀ P : List (Fin N), Chain nb P →
      ∃ R : List (Fin N), R.length ≤ P.countP S + headFree S P ∧
        ∀ w ∈ P, S w = false → ∃ r ∈ R, Reach nb S w r
  | [], _ => ⟨[], by simp [headFree], by simp⟩
  | [x], _ => by
    cases hx : S x
    · refine ⟨[x], by simp [headFree, hx], ?_⟩
      intro w hw hw'
      simp at hw; subst hw
      exact ⟨w, by simp, .refl hw'⟩
    · refine ⟨[], by simp [headFree, hx], ?_⟩
      intro w hw hw'
      simp at hw; subst hw; simp [hx] at hw'
  | x :: y :: l, hc => by
    obtain ⟨R', hlen, hcov⟩ := pathRoots nb S (y :: l) hc.2
    cases hx : S x
    · cases hy : S y
      · refine ⟨R', ?_, ?_⟩
        · simp only [headFree, hy, List.countP_cons, hx] at hlen ⊢; simp at hlen ⊢; omega
        · intro w hw hw'
          rcases List.mem_cons.mp hw with h | h
          · subst h
            obtain ⟨r, hr, hreach⟩ := hcov y (by simp) hy
            exact ⟨r, hr, .step hw' hc.1 hreach⟩
          · exact hcov w h hw'
      · refine ⟨x :: R', ?_, ?_⟩
        · simp only [headFree, hy, List.countP_cons, hx] at hlen ⊢; simp at hlen ⊢; omega
        · intro w hw hw'
          rcases List.mem_cons.mp hw with h | h
          · subst h; exact ⟨w, by simp, .refl hw'⟩
          · obtain ⟨r, hr, hreach⟩ := hcov w h hw'
            exact ⟨r, List.mem_cons_of_mem _ hr, hreach⟩
    · refine ⟨R', ?_, ?_⟩
      · cases hy : S y <;> simp [headFree, List.countP_cons, hx, hy] at hlen ⊢ <;> omega
      · intro w hw hw'
        rcases List.mem_cons.mp hw with h | h
        · subst h; simp [hx] at hw'
        · exact hcov w h hw'

theorem caseA {nb : Fin N → List (Fin N)} (hsym : ∀ a b, Adj nb a b = true → Adj nb b a = true)
    (S T P : List (Fin N)) (v : Fin N)
    (hv : v ∈ S) (hS : S.Nodup) (hPn : P.Nodup) (hPc : Chain nb P) (hvP : v ∉ P)
    (hcov : ∀ w, w ≠ v → w ∈ P) (hT : ∀ t ∈ T, t ∉ S)
    (hpw : T.Pairwise (fun x y => ¬ Reach nb (fun u => decide (u ∈ S)) x y)) :
    T.length ≤ S.length := by
  let S' : Fin N → Bool := fun u => decide (u ∈ S)
  obtain ⟨R, hlen, hR⟩ := pathRoots nb S' P hPc
  have hhf : headFree S' P ≤ 1 := by
    cases P with
    | nil => simp [headFree]
    | cons x _ => simp only [headFree]; split <;> simp
  have hcnt : P.countP S' ≤ S.length - 1 := by
    rw [List.countP_eq_length_filter, ← List.length_erase_of_mem hv]
    apply len_le_of_nodup_sub
    · exact hPn.sublist List.filter_sublist
    · intro x hx
      rw [List.mem_filter] at hx
      have hxv : x ≠ v := fun h => hvP (h ▸ hx.1)
      exact (List.mem_erase_of_ne hxv).mpr (by simpa [S'] using hx.2)
  have hSpos : 0 < S.length := List.length_pos_of_mem hv
  have hTR : T.length ≤ R.length := by
    apply roots_bound hsym S' R T
    · intro w hw
      have hwS : w ∉ S := by simpa [S'] using hw
      have hwv : w ≠ v := fun h => hwS (h ▸ hv)
      exact hR w (hcov w hwv) hw
    · intro t ht; simpa [S'] using hT t ht
    · exact hpw
  omega

/-! ## Case B: root certificates, checked by an iterated closure -/

def stepC (nb : Fin N → List (Fin N)) (S : Fin N → Bool) (f : Fin N → Bool) : Fin N → Bool :=
  fun w => f w || (!S w && (nb w).any f)

def iterC (nb : Fin N → List (Fin N)) (S : Fin N → Bool) (R : List (Fin N)) : Nat → Fin N → Bool
  | 0 => fun w => !S w && R.contains w
  | k + 1 =>
    let tab := Array.ofFn (stepC nb S (iterC nb S R k))
    fun w => tab[w.val]'(by simp [tab])

theorem iterC_sound (nb : Fin N → List (Fin N)) (S : Fin N → Bool) (R : List (Fin N)) :
    ∀ k w, iterC nb S R k w = true → ∃ r ∈ R, Reach nb S w r
  | 0, w, h => by
    simp only [iterC, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨w, List.contains_iff_mem.mp h.2, .refl h.1⟩
  | k + 1, w, h => by
    simp only [iterC, Array.getElem_ofFn] at h
    simp only [stepC, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with h | ⟨hw, hany⟩
    · exact iterC_sound nb S R k w h
    · obtain ⟨y, hy, hfy⟩ := List.any_eq_true.mp hany
      obtain ⟨r, hr, hreach⟩ := iterC_sound nb S R k y hfy
      have hadj : Adj nb w y = true := List.contains_iff_mem.mpr hy
      exact ⟨r, hr, .step hw hadj hreach⟩

/-- untrusted helper: label propagation to pick one root per component -/
def rootsOf (nb : Fin N → List (Fin N)) (S : Fin N → Bool) : List (Fin N) :=
  let init : Array Nat := Array.ofFn (fun w : Fin N => w.val)
  let lab := (List.range N).foldl (fun lab _ => Array.ofFn (fun w : Fin N =>
      if S w then lab[w.val]! else
        (nb w).foldl (fun m y => if S y then m else min m lab[y.val]!) lab[w.val]!)) init
  (List.finRange N).filter (fun w => !S w && lab[w.val]! == w.val)

def checkB (nb : Fin N → List (Fin N)) (S' : List (Fin N)) : Bool :=
  let S : Fin N → Bool := fun u => decide (u ∈ S')
  let R := rootsOf nb S
  let c := iterC nb S R N
  decide (R.length ≤ max 1 S'.length) && (List.finRange N).all (fun w => S w || c w)

theorem checkB_sound {nb : Fin N → List (Fin N)} (hsym : ∀ a b, Adj nb a b = true → Adj nb b a = true)
    (S' T : List (Fin N)) (hc : checkB nb S' = true) (hT : ∀ t ∈ T, t ∉ S')
    (hpw : T.Pairwise (fun x y => ¬ Reach nb (fun u => decide (u ∈ S')) x y)) :
    T.length ≤ max 1 S'.length := by
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hc
  obtain ⟨hlen, hall⟩ := hc
  have := roots_bound hsym (fun u => decide (u ∈ S')) (rootsOf nb (fun u => decide (u ∈ S'))) T
    (by
      intro w hw
      rcases hall w (List.mem_finRange w) with h | h
      · simp at hw; exact absurd h hw
      · exact iterC_sound nb _ _ N w h)
    (by intro t ht; simpa using hT t ht) hpw
  omega

def powerset {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => powerset l ++ (powerset l).map (a :: ·)

theorem filter_mem_powerset {α : Type} (p : α → Bool) : ∀ U : List α, U.filter p ∈ powerset U
  | [] => by simp [powerset]
  | a :: l => by
    have ih := filter_mem_powerset p l
    simp only [List.filter_cons, powerset]
    split
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))
    · exact List.mem_append.mpr (Or.inl ih)

/-- Toughness from: Hamiltonian-path certificates of `G - v` for `v ∈ W`, plus root
certificates for every subset of the remaining vertices `U`. -/
theorem oneTough_of_certs {nb : Fin N → List (Fin N)}
    (hsym : ∀ a b, Adj nb a b = true → Adj nb b a = true)
    (W U : List (Fin N)) (hWU : ∀ v, v ∈ W ∨ v ∈ U) (hU : U.Nodup)
    (cert : Fin N → List (Fin N))
    (hcert : ∀ v ∈ W, (cert v).Nodup ∧ Chain nb (cert v) ∧ v ∉ cert v ∧ ∀ w, w ≠ v → w ∈ cert v)
    (hB : ∀ S' ∈ powerset U, checkB nb S' = true) : OneTough nb := by
  intro S T hS hTn hT hpw h2
  by_cases hW : ∃ v ∈ S, v ∈ W
  · obtain ⟨v, hvS, hvW⟩ := hW
    obtain ⟨c1, c2, c3, c4⟩ := hcert v hvW
    exact caseA hsym S T (cert v) v hvS hS c1 c2 c3 c4 hT hpw
  · have hSU : ∀ x ∈ S, x ∈ U := by
      intro x hx
      rcases hWU x with h | h
      · exact absurd ⟨x, hx, h⟩ hW
      · exact h
    let S' := U.filter (fun u => decide (u ∈ S))
    have hmem : ∀ u, (u ∈ S' ↔ u ∈ S) := by
      intro u; simp only [S', List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hSU u h, h⟩⟩
    have hpred : (fun u => decide (u ∈ S')) = (fun u => decide (u ∈ S)) := by
      funext u; exact decide_eq_decide.mpr (hmem u)
    have hcB := hB S' (filter_mem_powerset _ U)
    have hb := checkB_sound hsym S' T hcB (fun t ht h => hT t ht ((hmem t).mp h)) (hpred ▸ hpw)
    have hlen : S'.length ≤ S.length :=
      len_le_of_nodup_sub S' S (hU.sublist List.filter_sublist) (fun x hx => (hmem x).mp hx)
    omega

/-! ## Block depth-first search -/

/-- `lst x l` = last element of `x :: l` -/
def lst {α : Type} : α → List α → α
  | x, [] => x
  | _, y :: l => lst y l

theorem lst_mem {α : Type} : ∀ (x : α) (l : List α), lst x l ∈ x :: l
  | x, [] => by simp [lst]
  | _, y :: l => by simp only [lst]; exact List.mem_cons_of_mem _ (lst_mem y l)

/-- A Hamiltonian path of the block `{v | blk v}` starting at `x`, ending at a vertex satisfying `endOk`. -/
def BlockHP (nb : Fin N → List (Fin N)) (blk : Fin N → Bool) (x : Fin N) (endOk : Fin N → Bool) : Prop :=
  ∃ rest : List (Fin N), (x :: rest).Nodup ∧ Chain nb (x :: rest) ∧ (∀ v ∈ x :: rest, blk v = true) ∧
    (∀ v, blk v = true → v ∈ x :: rest) ∧ endOk (lst x rest) = true

def covered (blk : Fin N → Bool) (vis : List (Fin N)) : Bool :=
  (List.finRange N).all (fun v => !blk v || vis.contains v)

def dfs (nb : Fin N → List (Fin N)) (blk endOk : Fin N → Bool) : Nat → Fin N → List (Fin N) → Bool
  | 0, cur, vis => endOk cur && covered blk vis
  | k + 1, cur, vis => (endOk cur && covered blk vis) ||
      (nb cur).any (fun y => blk y && !vis.contains y && dfs nb blk endOk k y (y :: vis))

theorem dfs_complete (nb : Fin N → List (Fin N)) (blk endOk : Fin N → Bool) :
    ∀ (rest : List (Fin N)) (cur : Fin N) (vis : List (Fin N)) (k : Nat),
      rest.length ≤ k → rest.Nodup → (∀ v ∈ rest, v ∉ vis) → (∀ v ∈ rest, blk v = true) →
      Chain nb (cur :: rest) → (∀ v, blk v = true → v ∈ vis ∨ v ∈ rest) →
      endOk (lst cur rest) = true → dfs nb blk endOk k cur vis = true
  | [], cur, vis, k, _, _, _, _, _, hcov, hend => by
    have hc : covered blk vis = true := by
      simp only [covered, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      intro v _
      cases hb : blk v
      · exact Or.inl rfl
      · rcases hcov v hb with h | h
        · exact Or.inr (List.contains_iff_mem.mpr h)
        · simp at h
    have he : endOk cur = true := hend
    cases k <;> simp [dfs, he, hc]
  | y :: rest, cur, vis, k, hk, hnd, hdis, hblk, hch, hcov, hend => by
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [dfs, Bool.or_eq_true]
      apply Or.inr
      apply List.any_eq_true.mpr
      refine ⟨y, List.contains_iff_mem.mp hch.1, ?_⟩
      have hyv : y ∉ vis := hdis y (by simp)
      have hnd' := List.nodup_cons.mp hnd
      have ih := dfs_complete nb blk endOk rest y (y :: vis) k (by simp at hk; omega) hnd'.2
        (by
          intro v hv hv'
          rcases List.mem_cons.mp hv' with h | h
          · exact hnd'.1 (h ▸ hv)
          · exact hdis v (List.mem_cons_of_mem _ hv) h)
        (fun v hv => hblk v (List.mem_cons_of_mem _ hv)) hch.2
        (by
          intro v hv
          rcases hcov v hv with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · rcases List.mem_cons.mp h with h' | h'
            · exact Or.inl (h' ▸ List.mem_cons_self ..)
            · exact Or.inr h')
        hend
      simp [hblk y (by simp), hyv, ih]

theorem not_blockHP_of_dfs (nb : Fin N → List (Fin N)) (blk endOk : Fin N → Bool) (x : Fin N)
    (h : dfs nb blk endOk N x [x] = false) : ¬ BlockHP nb blk x endOk := by
  rintro ⟨rest, hnd, hch, hblk, hcov, hend⟩
  have hnd' := List.nodup_cons.mp hnd
  have hlen : rest.length ≤ N := by
    have := len_le_of_nodup_sub (x :: rest) (List.finRange N) hnd (fun v _ => List.mem_finRange v)
    simp at this; omega
  have := dfs_complete nb blk endOk rest x [x] N hlen hnd'.2
    (by intro v hv hv'; simp at hv'; exact hnd'.1 (hv' ▸ hv))
    (fun v hv => hblk v (List.mem_cons_of_mem _ hv)) hch
    (by
      intro v hv
      rcases List.mem_cons.mp (hcov v hv) with h | h
      · exact Or.inl (h ▸ List.mem_cons_self ..)
      · exact Or.inr h)
    hend
  rw [h] at this; exact absurd this (by simp)

/-! ## The two-edge-cut argument -/

theorem tw_all {α : Type} (p : α → Bool) : ∀ (l : List α), ∀ x ∈ l.takeWhile p, p x = true
  | [], x, h => by simp at h
  | a :: l, x, h => by
    cases hpa : p a
    · simp [List.takeWhile, hpa] at h
    · simp only [List.takeWhile, hpa] at h
      rcases List.mem_cons.mp h with h | h
      · subst h; exact hpa
      · exact tw_all p l x h

theorem dw_head {α : Type} (p : α → Bool) :
    ∀ (l : List α) (y : α) (r : List α), l.dropWhile p = y :: r → p y = false
  | [], y, r, h => by simp at h
  | a :: l, y, r, h => by
    cases hpa : p a
    · simp [List.dropWhile, hpa] at h; obtain ⟨rfl, rfl⟩ := h; exact hpa
    · simp only [List.dropWhile, hpa] at h; exact dw_head p l y r h

theorem split_cons (P : Fin N → Bool) (h : Fin N) (t : List (Fin N)) (hh : P h = true) :
    ∃ q r, h :: t = (h :: q) ++ r ∧ (∀ v ∈ h :: q, P v = true) ∧
      (∀ y r', r = y :: r' → P y = false) := by
  refine ⟨t.takeWhile P, t.dropWhile P, ?_, ?_, ?_⟩
  · simp [List.takeWhile_append_dropWhile]
  · intro v hv
    rcases List.mem_cons.mp hv with h' | h'
    · subst h'; exact hh
    · exact tw_all P t v h'
  · intro y r' hr; exact dw_head P t y r' hr

theorem chain_left (nb : Fin N → List (Fin N)) : ∀ (q r : List (Fin N)), Chain nb (q ++ r) → Chain nb q
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: q, r, h => by
    simp only [List.cons_append, Chain] at h ⊢
    exact ⟨h.1, chain_left nb (b :: q) r h.2⟩

theorem chain_right (nb : Fin N → List (Fin N)) : ∀ (q r : List (Fin N)), Chain nb (q ++ r) → Chain nb r
  | [], _, h => h
  | [_], r, h => by
    cases r with
    | nil => trivial
    | cons b r => simp only [List.cons_append, List.nil_append, Chain] at h; exact h.2
  | a :: b :: q, r, h => by
    simp only [List.cons_append, Chain] at h
    exact chain_right nb (b :: q) r h.2

theorem chain_bridge (nb : Fin N → List (Fin N)) :
    ∀ (x : Fin N) (q : List (Fin N)) (y : Fin N) (r : List (Fin N)),
      Chain nb ((x :: q) ++ (y :: r)) → Adj nb (lst x q) y = true
  | x, [], y, r, h => by simp only [List.cons_append, List.nil_append, Chain] at h; exact h.1
  | x, z :: q, y, r, h => by
    simp only [List.cons_append, Chain] at h
    exact chain_bridge nb z q y r h.2

/-- If a graph splits into two sides joined by exactly two edges (`port s i` is the endpoint on
side `s` of cut edge `i`), and the block searches rule out each way a Hamiltonian path could
cross the cut once or twice, then the graph has no Hamiltonian path. -/
theorem not_traceable_of_cut {nb : Fin N → List (Fin N)} (blk : Fin N → Bool)
    (port : Bool → Bool → Fin N)
    (hport : ∀ s i, blk (port s i) = s)
    (hcut : ∀ x y, Adj nb x y = true → blk x ≠ blk y →
      ∃ i, x = port (blk x) i ∧ y = port (blk y) i)
    (H1 : ∀ s i, (∀ x, ¬ BlockHP nb (fun v => blk v == s) x (fun v => v == port s i)) ∨
                 ¬ BlockHP nb (fun v => blk v == !s) (port (!s) i) (fun _ => true))
    (H2 : ∀ s i, ¬ BlockHP nb (fun v => blk v == s) (port s i) (fun v => v == port s (!i))) :
    ¬ Traceable nb := by
  rintro ⟨p, hnd, hall, hch⟩
  cases p with
  | nil => exact absurd (hall (port true true)) (by simp)
  | cons h t =>
  obtain ⟨q1, r1, he1, hq1, hr1⟩ := split_cons (fun v => blk v == blk h) h t (by simp)
  rw [he1] at hnd hall hch
  cases r1 with
  | nil =>
    have hv := hall (port (!blk h) true)
    rw [List.append_nil] at hv
    have := hq1 _ hv
    simp [hport] at this
  | cons y r1 =>
  have hy : (blk y == blk h) = false := hr1 y r1 rfl
  have hyb : blk y = !blk h := by
    revert hy; cases blk y <;> cases blk h <;> simp
  have hlq1 : blk (lst h q1) = blk h := by
    have := hq1 _ (lst_mem h q1); simpa using this
  obtain ⟨i, hi1, hi2⟩ := hcut _ _ (chain_bridge nb h q1 y r1 hch) (by
    rw [hlq1, hyb]; cases blk h <;> simp)
  rw [hlq1] at hi1
  rw [hyb] at hi2
  have hD1 := (List.nodup_append.mp hnd).2.2
  obtain ⟨q2, r2, he2, hq2, hr2⟩ := split_cons (fun v => blk v == !blk h) y r1 (by simp [hyb])
  rw [he2] at hnd hall hch hD1
  have hN1 := List.nodup_append.mp hnd
  cases r2 with
  | nil =>
    rw [List.append_nil] at hnd hall hch hD1 hN1
    rcases H1 (blk h) i with HL | HR
    · apply HL h
      refine ⟨q1, hN1.1, chain_left nb _ _ hch, hq1, ?_, by simp [hi1]⟩
      intro v hv
      rcases List.mem_append.mp (hall v) with h' | h'
      · exact h'
      · have := hq2 v h'; simp at hv this; rw [hv] at this; cases blk h <;> simp at this
    · apply HR
      rw [← hi2]
      refine ⟨q2, hN1.2.1, chain_right nb _ _ hch, hq2, ?_, by simp⟩
      intro v hv
      rcases List.mem_append.mp (hall v) with h' | h'
      · have := hq1 v h'; simp at hv this; rw [hv] at this; cases blk h <;> simp at this
      · exact h'
  | cons z r2 =>
  have hz : (blk z == !blk h) = false := hr2 z r2 rfl
  have hzb : blk z = blk h := by
    revert hz; cases blk z <;> cases blk h <;> simp
  have hch2 := chain_right nb _ _ hch
  have hlq2 : blk (lst y q2) = !blk h := by
    have := hq2 _ (lst_mem y q2); simpa using this
  obtain ⟨j, hj1, hj2⟩ := hcut _ _ (chain_bridge nb y q2 z r2 hch2) (by
    rw [hlq2, hzb]; cases blk h <;> simp)
  rw [hlq2] at hj1
  rw [hzb] at hj2
  have hji : j ≠ i := by
    intro hji; subst hji
    exact hD1 _ (lst_mem h q1) z (List.mem_append.mpr (Or.inr (List.mem_cons_self ..)))
      (hi1.trans hj2.symm)
  have hD2 := (List.nodup_append.mp hN1.2.1).2.2
  obtain ⟨q3, r3, he3, hq3, hr3⟩ := split_cons (fun v => blk v == blk h) z r2 (by simp [hzb])
  rw [he3] at hnd hall hch hD1 hN1 hch2 hD2
  cases r3 with
  | nil =>
    rw [List.append_nil] at hnd hall hch hD1 hN1 hch2 hD2
    have hN2 := List.nodup_append.mp hN1.2.1
    apply H2 (!blk h) i
    rw [← hi2]
    have hjn : j = !i := by revert hji; cases i <;> cases j <;> simp
    refine ⟨q2, hN2.1, chain_left nb _ _ hch2, hq2, ?_, by simp [hj1, hjn]⟩
    intro v hv
    simp at hv
    rcases List.mem_append.mp (hall v) with h' | h'
    · have := hq1 v h'; simp at this; rw [hv] at this; cases blk h <;> simp at this
    · rcases List.mem_append.mp h' with h'' | h''
      · exact h''
      · have := hq3 v h''; simp at this; rw [hv] at this; cases blk h <;> simp at this
  | cons w r3 =>
  have hw : (blk w == blk h) = false := hr3 w r3 rfl
  have hwb : blk w = !blk h := by
    revert hw; cases blk w <;> cases blk h <;> simp
  have hch3 := chain_right nb _ _ hch2
  have hlq3 : blk (lst z q3) = blk h := by
    have := hq3 _ (lst_mem z q3); simpa using this
  obtain ⟨k, hk1, hk2⟩ := hcut _ _ (chain_bridge nb z q3 w r3 hch3) (by
    rw [hlq3, hwb]; cases blk h <;> simp)
  rw [hlq3] at hk1
  rw [hwb] at hk2
  have hki : k ≠ i := by
    intro hki; subst hki
    exact hD1 _ (lst_mem h q1) (lst z q3)
      (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (lst_mem z q3)))))
      (hi1.trans hk1.symm)
  have hkj : k ≠ j := by
    intro hkj; subst hkj
    exact hD2 _ (lst_mem y q2) w
      (List.mem_append.mpr (Or.inr (List.mem_cons_self ..)))
      (hj1.trans hk2.symm)
  revert hji hki hkj; cases i <;> cases j <;> cases k <;> simp

/-! ## Bool checkers used by the concrete instance -/

def chainB (nb : Fin N → List (Fin N)) : List (Fin N) → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => Adj nb a b && chainB nb (b :: l)

theorem chain_of_chainB (nb : Fin N → List (Fin N)) : ∀ l, chainB nb l = true → Chain nb l
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: l, h => by
    simp only [chainB, Bool.and_eq_true] at h
    exact ⟨h.1, chain_of_chainB nb (b :: l) h.2⟩

theorem all_finRange {p : Fin N → Bool} (h : (List.finRange N).all p = true) : ∀ x, p x = true :=
  fun x => List.all_eq_true.mp h x (List.mem_finRange x)

theorem noHP_all_of (nb : Fin N → List (Fin N)) (blk endOk : Fin N → Bool)
    (h : (List.finRange N).all (fun x => !(blk x) || !(dfs nb blk endOk N x [x])) = true) :
    ∀ x, ¬ BlockHP nb blk x endOk := by
  intro x hx
  have hx' := all_finRange h x
  cases hb : blk x
  · obtain ⟨_, _, _, hall, _, _⟩ := hx
    have := hall x (List.mem_cons_self ..)
    rw [hb] at this; exact absurd this (by simp)
  · simp only [hb, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hx'
    exact not_blockHP_of_dfs nb blk endOk x hx' hx

end HamTough
