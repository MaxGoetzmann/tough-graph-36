import HubTough
/-!
# Counting path edges across vertex sets (core Lean 4, no Mathlib)

For a list `p` (a path) and a vertex set `X`, let
* `cut X p` = number of consecutive pairs of `p` with exactly one vertex in `X`;
* `ends X p` = number of endpoints of `p` (first and last entry) lying in `X`.

`cut_ends`: `cut X p + ends X p = 2 r`, where `r` is the number of maximal runs of `p` inside `X`.
So the sum is even; it is `≥ 2` if `p` meets `X`; and `r ≤ |p ∩ X|`, which pins it to exactly 2
when `X` holds a single vertex of a Hamiltonian path.

Together with `pc_split` (a cut decomposes into the path edges between blocks) and `pc_ei_le`
(a path without repeated vertices uses a given edge at most once), this turns a
non-traceability proof into linear arithmetic over a handful of counters, closed by `omega`.
-/
namespace HamTough

variable {N : Nat}

/-! ## Sums over consecutive pairs and over endpoints -/

/-- sum of `f a b` over consecutive pairs `(a, b)` of a list -/
def pc (f : Fin N → Fin N → Nat) : List (Fin N) → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: l => f a b + pc f (b :: l)

/-- `f` at the first entry plus `f` at the last entry -/
def endc (f : Fin N → Nat) : List (Fin N) → Nat
  | [] => 0
  | x :: l => f x + f (lst x l)

theorem pc_congr (nb : Fin N → List (Fin N)) (f g : Fin N → Fin N → Nat)
    (h : ∀ a b, Adj nb a b = true → f a b = g a b) :
    ∀ l, Chain nb l → pc f l = pc g l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, hc => by
    simp only [pc]
    rw [h a b hc.1, pc_congr nb f g h (b :: l) hc.2]

theorem pc_mono (nb : Fin N → List (Fin N)) (f g : Fin N → Fin N → Nat)
    (h : ∀ a b, Adj nb a b = true → f a b ≤ g a b) :
    ∀ l, Chain nb l → pc f l ≤ pc g l
  | [], _ => Nat.le_refl _
  | [_], _ => Nat.le_refl _
  | a :: b :: l, hc => by
    simp only [pc]
    have := h a b hc.1
    have := pc_mono nb f g h (b :: l) hc.2
    omega

theorem pc_zero : ∀ l : List (Fin N), pc (fun _ _ => 0) l = 0
  | [] => rfl
  | [_] => rfl
  | _ :: b :: l => by simp only [pc, pc_zero (b :: l)]

theorem pc_add (f g : Fin N → Fin N → Nat) :
    ∀ l : List (Fin N), pc (fun a b => f a b + g a b) l = pc f l + pc g l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp only [pc, pc_add f g (b :: l)]; omega

theorem pc_sum_map {ι : Type} (F : ι → Fin N → Fin N → Nat) :
    ∀ (K : List ι) (l : List (Fin N)),
      pc (fun a b => (K.map fun k => F k a b).sum) l = (K.map fun k => pc (F k) l).sum
  | [], l => by simp only [List.map_nil, List.sum_nil]; exact pc_zero l
  | k :: K, l => by
    simp only [List.map_cons, List.sum_cons]
    rw [pc_add (F k) (fun a b => (K.map fun k => F k a b).sum) l, pc_sum_map F K l]

/-- a pairwise count that agrees on edges with a sum of counts splits into that sum -/
theorem pc_split {ι : Type} (nb : Fin N → List (Fin N)) (g : Fin N → Fin N → Nat)
    (F : ι → Fin N → Fin N → Nat) (K : List ι)
    (h : ∀ a b, Adj nb a b = true → g a b = (K.map fun k => F k a b).sum)
    (l : List (Fin N)) (hc : Chain nb l) :
    pc g l = (K.map fun k => pc (F k) l).sum := by
  rw [pc_congr nb g _ h l hc, pc_sum_map]

theorem endc_split {ι : Type} (g : Fin N → Nat) (F : ι → Fin N → Nat) (K : List ι)
    (h : ∀ v, g v = (K.map fun k => F k v).sum) (l : List (Fin N)) :
    endc g l = (K.map fun k => endc (F k) l).sum := by
  cases l with
  | nil => simp only [endc]; exact (sum_zero K).symm
  | cons x l =>
    simp only [endc, h]
    rw [← sum_map_add]

/-! ## Cuts and runs -/

def cutF (X : Fin N → Bool) : Fin N → Fin N → Nat := fun a b => if X a = X b then 0 else 1
def indF (X : Fin N → Bool) : Fin N → Nat := fun v => if X v then 1 else 0

theorem cut_ends (X : Fin N → Bool) :
    ∀ (x : Fin N) (l : List (Fin N)), ∃ r,
      pc (cutF X) (x :: l) + endc (indF X) (x :: l) = 2 * r ∧
      r ≤ (x :: l).countP X ∧ ((∃ v ∈ x :: l, X v = true) → 1 ≤ r)
  | x, [] => by
    refine ⟨if X x then 1 else 0, ?_, ?_, ?_⟩
    · cases hx : X x <;> simp [pc, endc, lst, indF, hx]
    · cases hx : X x <;> simp [hx]
    · intro ⟨v, hv, hXv⟩
      simp at hv; subst hv; simp [hXv]
  | x, y :: l => by
    obtain ⟨r, h1, h2, h3⟩ := cut_ends X y l
    simp only [pc, endc, lst] at h1 ⊢
    simp only [List.countP_cons] at h2 ⊢
    cases hx : X x <;> cases hy : X y
    · refine ⟨r, ?_, ?_, ?_⟩
      · simp only [cutF, indF, hx, hy] at h1 ⊢; simp at h1 ⊢; omega
      · simp [hy] at h2 ⊢; omega
      · intro ⟨v, hv, hXv⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · rw [hx] at hXv; exact absurd hXv (by simp)
        · exact h3 ⟨v, hv, hXv⟩
    · refine ⟨r, ?_, ?_, ?_⟩
      · simp only [cutF, indF, hx, hy] at h1 ⊢; simp at h1 ⊢; omega
      · simp [hy] at h2 ⊢; omega
      · intro _; exact h3 ⟨y, List.mem_cons_self .., hy⟩
    · refine ⟨r + 1, ?_, ?_, ?_⟩
      · simp only [cutF, indF, hx, hy] at h1 ⊢; simp at h1 ⊢; omega
      · simp [hy] at h2 ⊢; omega
      · intro _; omega
    · refine ⟨r, ?_, ?_, ?_⟩
      · simp only [cutF, indF, hx, hy] at h1 ⊢; simp at h1 ⊢; omega
      · simp [hy] at h2 ⊢; omega
      · intro _; exact h3 ⟨y, List.mem_cons_self .., hy⟩

/-- for a Hamiltonian path and a nonempty set `X`: `cut + ends = 2r`, `1 ≤ r ≤ |X|` -/
theorem ham_cut_ends {nb : Fin N → List (Fin N)} {p : List (Fin N)} (hp : IsHamPath nb p)
    (X : Fin N → Bool) (w : Fin N) (hw : X w = true) : ∃ r,
      pc (cutF X) p + endc (indF X) p = 2 * r ∧ 1 ≤ r ∧ r ≤ (List.finRange N).countP X := by
  obtain ⟨hnd, hall, _⟩ := hp
  cases p with
  | nil => exact absurd (hall w) (by simp)
  | cons x l =>
    obtain ⟨r, h1, h2, h3⟩ := cut_ends X x l
    exact ⟨r, h1, h3 ⟨w, hall w, hw⟩, Nat.le_trans h2 (countP_le_univ hnd)⟩

theorem ham_endc_one {nb : Fin N → List (Fin N)} {p : List (Fin N)} (hp : IsHamPath nb p)
    (w : Fin N) : endc (fun _ => 1) p = 2 := by
  cases p with
  | nil => exact absurd (hp.2.1 w) (by simp)
  | cons x l => rfl

/-! ## A path without repeated vertices uses an edge at most once -/

/-- indicator of the (unordered) pair `{u, w}` -/
def ei (u w : Fin N) : Fin N → Fin N → Nat :=
  fun a b => if (a = u ∧ b = w) ∨ (a = w ∧ b = u) then 1 else 0

theorem pc_ei_zero (u w : Fin N) :
    ∀ l : List (Fin N), (u ∉ l ∨ w ∉ l) → pc (ei u w) l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    simp only [pc]
    have hab : ei u w a b = 0 := by
      simp only [ei]
      split
      · rename_i hh
        exfalso
        rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with h | h <;> simp at h
      · rfl
    have hrest := pc_ei_zero u w (b :: l) (by
      rcases h with h | h
      · exact Or.inl (fun h' => h (List.mem_cons_of_mem _ h'))
      · exact Or.inr (fun h' => h (List.mem_cons_of_mem _ h')))
    omega

theorem pc_ei_le (u w : Fin N) : ∀ l : List (Fin N), l.Nodup → pc (ei u w) l ≤ 1
  | [], _ => Nat.zero_le _
  | [_], _ => Nat.zero_le _
  | a :: b :: l, hnd => by
    simp only [pc]
    have hnd' := List.nodup_cons.mp hnd
    by_cases hh : (a = u ∧ b = w) ∨ (a = w ∧ b = u)
    · have : pc (ei u w) (b :: l) = 0 := by
        apply pc_ei_zero
        rcases hh with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl hnd'.1
        · exact Or.inr hnd'.1
      have : ei u w a b ≤ 1 := by simp only [ei]; split <;> simp
      omega
    · have : ei u w a b = 0 := by simp only [ei, hh, ite_false]
      have := pc_ei_le u w (b :: l) hnd'.2
      omega

/-- a count that, on edges, is dominated by the single edge `{u, w}` is at most 1 -/
theorem pc_le_one_of_single {nb : Fin N → List (Fin N)} {p : List (Fin N)} (hp : IsHamPath nb p)
    (f : Fin N → Fin N → Nat) (u w : Fin N)
    (h : ∀ a b, Adj nb a b = true → f a b ≤ ei u w a b) : pc f p ≤ 1 :=
  Nat.le_trans (pc_mono nb f _ h p hp.2.2) (pc_ei_le u w p hp.1)

/-! ## Small arithmetic steps (keep `omega` calls on small contexts) -/

theorem ge2_of (a r : Nat) (h : a = 2 * r) (hr : 1 ≤ r) : 2 ≤ a := by omega
theorem le2_of (a r : Nat) (h : a = 2 * r) (hr : r ≤ 1) : a ≤ 2 := by omega
theorem eq2_of (a r : Nat) (h : a = 2 * r) (h1 : 1 ≤ r) (h2 : r ≤ 1) : a = 2 := by omega

end HamTough
