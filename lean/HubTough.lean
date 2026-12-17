import Framework
/-!
# Two general certificates (core Lean 4, no Mathlib)

1. `not_traceable_of_hubs`: a "hub counting" obstruction to Hamiltonian paths.
   The vertices are split into *interior* vertices, each carrying a label, and *hub* vertices,
   each carrying a hub id and a label (its "dedicated" interior). Every edge joins two vertices
   of the same hub, or two vertices with the same label at least one of which is interior.
   If every hub has at most 3 vertices, then a Hamiltonian path can change label at most once
   per hub, so it sees at most `#hubs + 1` labels.

2. `oneTough_of_clawfree`: Matthews–Sumner for connectivity 2: a claw-free, 2-connected
   graph is 1-tough.
-/
namespace HamTough

variable {N : Nat}

/-! ## Small list lemmas -/

theorem two_le_length_of_mem {α : Type} [DecidableEq α] {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : 2 ≤ l.length := by
  have h1 : y ∈ l.erase x := (List.mem_erase_of_ne (Ne.symm hne)).mpr hy
  have h2 := List.length_erase_of_mem hx
  have h3 := List.length_pos_of_mem h1
  omega

theorem two_le_countP {α : Type} [DecidableEq α] (P : α → Bool) {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) (hPx : P x = true) (hPy : P y = true) :
    2 ≤ l.countP P := by
  rw [List.countP_eq_length_filter]
  exact two_le_length_of_mem (List.mem_filter.mpr ⟨hx, hPx⟩) (List.mem_filter.mpr ⟨hy, hPy⟩) hne

theorem countP_le_of_imp {α : Type} (P Q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, Q x = true → P x = true) → l.countP Q ≤ l.countP P
  | [], _ => by simp
  | a :: l, h => by
    have ih := countP_le_of_imp P Q l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.countP_cons]
    have ha := h a (List.mem_cons_self ..)
    cases hq : Q a <;> cases hp : P a <;> simp_all <;> omega

theorem countP_lt_of_imp {α : Type} (P Q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, Q x = true → P x = true) →
      ∀ y ∈ l, P y = true → Q y = false → l.countP Q + 1 ≤ l.countP P
  | [], _, y, hy, _, _ => by simp at hy
  | a :: l, h, y, hy, hPy, hQy => by
    have hle := countP_le_of_imp P Q l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hy with rfl | hy'
    · simp [hPy, hQy]
      cases hq : Q y <;> simp_all <;> omega
    · have ih := countP_lt_of_imp P Q l (fun x hx => h x (List.mem_cons_of_mem _ hx)) y hy' hPy hQy
      have ha := h a (List.mem_cons_self ..)
      cases hq : Q a <;> cases hp : P a <;> simp_all <;> omega

theorem length_le_erase_succ {α : Type} [DecidableEq α] (l : List α) (x : α) :
    l.length ≤ (l.erase x).length + 1 := by
  by_cases hx : x ∈ l
  · have := List.length_erase_of_mem hx
    have := List.length_pos_of_mem hx
    omega
  · rw [List.erase_of_not_mem hx]; omega

theorem length_le_one_of_const {α : Type} (c : α) :
    ∀ L : List α, L.Nodup → (∀ i ∈ L, i = c) → L.length ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | x :: y :: _, hnd, h => by
    exfalso
    have hx := h x (by simp)
    have hy := h y (by simp)
    have := (List.nodup_cons.mp hnd).1
    exact this (by rw [hx, hy]; simp)

theorem countP_le_univ {P : Fin N → Bool} {p : List (Fin N)} (hp : p.Nodup) :
    p.countP P ≤ (List.finRange N).countP P := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  apply len_le_of_nodup_sub
  · exact hp.sublist List.filter_sublist
  · intro x hx
    exact List.mem_filter.mpr ⟨List.mem_finRange x, (List.mem_filter.mp hx).2⟩

/-! ## Part 1: the hub obstruction -/

/-- number of vertices of hub `h` in a list -/
def hcnt (isHub : Fin N → Bool) (hid : Fin N → Nat) (h : Nat) (p : List (Fin N)) : Nat :=
  p.countP (fun v => isHub v && hid v == h)

theorem hub_run_same {nb : Fin N → List (Fin N)} {isHub : Fin N → Bool} {hid lab : Fin N → Nat}
    (hE : ∀ u v, Adj nb u v = true →
      (isHub u = true ∧ isHub v = true ∧ hid u = hid v) ∨
      ((isHub u && isHub v) = false ∧ lab u = lab v)) :
    ∀ (u : Fin N) (R : List (Fin N)), Chain nb (u :: R) → (∀ v ∈ u :: R, isHub v = true) →
      ∀ v ∈ u :: R, hid v = hid u
  | u, [], _, _, v, hv => by simp at hv; rw [hv]
  | u, w :: R, hch, hall, v, hv => by
    have hw : hid w = hid u := by
      rcases hE u w hch.1 with h | h
      · exact h.2.2.symm
      · have h1 := hall u (by simp); have h2 := hall w (by simp)
        rw [h1, h2] at h; simp at h
    rcases List.mem_cons.mp hv with rfl | hv'
    · rfl
    · rw [hub_run_same hE w R hch.2 (fun x hx => hall x (List.mem_cons_of_mem _ hx)) v hv', hw]

theorem hub_main {nb : Fin N → List (Fin N)} {isHub : Fin N → Bool} {hid lab : Fin N → Nat}
    (hubs : List Nat)
    (hE : ∀ u v, Adj nb u v = true →
      (isHub u = true ∧ isHub v = true ∧ hid u = hid v) ∨
      ((isHub u && isHub v) = false ∧ lab u = lab v))
    (hsz : ∀ h ∈ hubs, ∀ p : List (Fin N), p.Nodup → hcnt isHub hid h p ≤ 3)
    (hin : ∀ v, isHub v = true → hid v ∈ hubs) :
    ∀ (n : Nat) (a : Fin N) (t : List (Fin N)), t.length < n → isHub a = false →
      (a :: t).Nodup → Chain nb (a :: t) →
      ∀ L : List Nat, L.Nodup → (∀ i ∈ L, ∃ v ∈ a :: t, isHub v = false ∧ lab v = i) →
      L.length ≤ (hubs.filter (fun h => decide (2 ≤ hcnt isHub hid h (a :: t)))).length + 1
  | 0, _, _, hn, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, a, t, hn, ha, hnd, hch, L, hL, hcov => by
    have hsplit : t = t.takeWhile isHub ++ t.dropWhile isHub :=
      (List.takeWhile_append_dropWhile).symm
    have hRhub : ∀ v ∈ t.takeWhile isHub, isHub v = true := tw_all isHub t
    generalize hR : t.takeWhile isHub = R at hsplit hRhub
    generalize hrest : t.dropWhile isHub = rest at hsplit
    cases rest with
    | nil =>
      -- no interior vertex after `a`
      rw [List.append_nil] at hsplit
      have := length_le_one_of_const (lab a) L hL (by
        intro i hi
        obtain ⟨v, hv, hvh, hvl⟩ := hcov i hi
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hvl.symm
        · rw [hsplit] at hv'; rw [hRhub v hv'] at hvh; simp at hvh)
      omega
    | cons b t' =>
      have hb : isHub b = false := by
        have := dw_head isHub t b t' hrest
        exact this
      subst hsplit
      -- the suffix `b :: t'`
      have hnd' : (b :: t').Nodup :=
        (List.nodup_cons.mp hnd).2.sublist (List.sublist_append_right _ _)
      have hch' : Chain nb (b :: t') := chain_right nb (a :: R) (b :: t') (by simpa using hch)
      have hlen' : t'.length < n := by simp at hn; omega
      have ih := hub_main hubs hE hsz hin n b t' hlen' hb hnd' hch'
      -- counts split along `a :: R ++ b :: t'`
      have hsplitcnt : ∀ h, hcnt isHub hid h (a :: (R ++ b :: t')) =
          hcnt isHub hid h (a :: R) + hcnt isHub hid h (b :: t') := by
        intro h
        have : a :: (R ++ b :: t') = (a :: R) ++ (b :: t') := rfl
        rw [this]; simp only [hcnt, List.countP_append]
      have hmono : (hubs.filter (fun h => decide (2 ≤ hcnt isHub hid h (b :: t')))).length ≤
          (hubs.filter (fun h => decide (2 ≤ hcnt isHub hid h (a :: (R ++ b :: t'))))).length := by
        rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
        apply countP_le_of_imp
        intro h _ hq
        simp only [decide_eq_true_eq] at hq ⊢
        have := hsplitcnt h; omega
      by_cases hab : lab a = lab b
      · -- same label: everything in L is already seen in `b :: t'`
        have := ih L hL (by
          intro i hi
          obtain ⟨v, hv, hvh, hvl⟩ := hcov i hi
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact ⟨b, by simp, hb, by rw [← hvl, hab]⟩
          · rcases List.mem_append.mp hv' with hvR | hvT
            · rw [hRhub v hvR] at hvh; simp at hvh
            · exact ⟨v, hvT, hvh, hvl⟩)
        omega
      · -- a label change: it is paid for by the hub of the run `R`
        cases R with
        | nil =>
          exfalso
          rcases hE a b hch.1 with h | h
          · rw [ha] at h; simp at h
          · exact hab h.2
        | cons u R' =>
          have hu : isHub u = true := hRhub u (by simp)
          have hlu : lab a = lab u := by
            rcases hE a u hch.1 with h | h
            · rw [ha] at h; simp at h
            · exact h.2
          have hlw : lab (lst u R') = lab b := by
            have hc2 : Chain nb ((u :: R') ++ (b :: t')) := hch.2
            rcases hE _ _ (chain_bridge nb u R' b t' hc2) with h | h
            · rw [hb] at h; simp at h
            · exact h.2
          have huw : u ≠ lst u R' := by
            intro h; apply hab; rw [hlu, h, hlw]
          have hchR : Chain nb (u :: R') := chain_left nb (u :: R') (b :: t') hch.2
          have hsame := hub_run_same hE u R' hchR hRhub
          let h0 := hid u
          have h0in : h0 ∈ hubs := hin u hu
          have hcR : 2 ≤ hcnt isHub hid h0 (u :: R') := by
            apply two_le_countP _ (List.mem_cons_self ..) (lst_mem u R') huw
            · simp [hu, h0]
            · have := hsame _ (lst_mem u R')
              simp [hRhub _ (lst_mem u R'), this, h0]
          have hcA : hcnt isHub hid h0 (a :: u :: R') ≥ hcnt isHub hid h0 (u :: R') := by
            simp only [hcnt, List.countP_cons, ha]; simp
          have htot := hsz h0 h0in _ hnd
          have hs := hsplitcnt h0
          have hlt : (hubs.filter (fun h => decide (2 ≤ hcnt isHub hid h (b :: t')))).length + 1 ≤
              (hubs.filter (fun h => decide (2 ≤ hcnt isHub hid h (a :: ((u :: R') ++ b :: t'))))).length := by
            rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
            apply countP_lt_of_imp _ _ hubs _ h0 h0in
            · simp only [decide_eq_true_eq]; omega
            · simp only [decide_eq_false_iff_not]; omega
            · intro h _ hq
              simp only [decide_eq_true_eq] at hq ⊢
              have := hsplitcnt h; omega
          have ih2 := ih (L.erase (lab a)) (hL.erase _) (by
            intro i hi
            have hi' := (List.Nodup.mem_erase_iff hL).mp hi
            obtain ⟨v, hv, hvh, hvl⟩ := hcov i hi'.2
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact absurd hvl.symm hi'.1
            · rcases List.mem_append.mp hv' with hvR | hvT
              · rw [hRhub v hvR] at hvh; simp at hvh
              · exact ⟨v, hvT, hvh, hvl⟩)
          have := length_le_erase_succ L (lab a)
          omega

/-- **Hub obstruction.** -/
theorem not_traceable_of_hubs {nb : Fin N → List (Fin N)} (isHub : Fin N → Bool)
    (hid lab : Fin N → Nat) (hubs : List Nat) (m : Nat)
    (hE : ∀ u v, Adj nb u v = true →
      (isHub u = true ∧ isHub v = true ∧ hid u = hid v) ∨
      ((isHub u && isHub v) = false ∧ lab u = lab v))
    (hsz : ∀ h ∈ hubs, (List.finRange N).countP (fun v => isHub v && hid v == h) ≤ 3)
    (hin : ∀ v, isHub v = true → hid v ∈ hubs)
    (hlab : ∀ i < m, ∃ v, isHub v = false ∧ lab v = i)
    (hm : hubs.length + 2 ≤ m) : ¬ Traceable nb := by
  rintro ⟨p, hnd, hall, hch⟩
  have hsz' : ∀ h ∈ hubs, ∀ q : List (Fin N), q.Nodup → hcnt isHub hid h q ≤ 3 :=
    fun h hh q hq => Nat.le_trans (countP_le_univ hq) (hsz h hh)
  have hsplit : p = p.takeWhile isHub ++ p.dropWhile isHub :=
    (List.takeWhile_append_dropWhile).symm
  have hPre : ∀ v ∈ p.takeWhile isHub, isHub v = true := tw_all isHub p
  generalize p.takeWhile isHub = pre at hsplit hPre
  generalize hrest : p.dropWhile isHub = rest at hsplit
  have notpre : ∀ v, isHub v = false → v ∈ rest := by
    intro v hv
    have := hall v
    rw [hsplit] at this
    rcases List.mem_append.mp this with h | h
    · rw [hPre v h] at hv; simp at hv
    · exact h
  cases rest with
  | nil =>
    obtain ⟨v, hv, _⟩ := hlab 0 (by omega)
    exact absurd (notpre v hv) (by simp)
  | cons a t =>
    have ha : isHub a = false := dw_head isHub p a t hrest
    rw [hsplit] at hnd hch
    have hnd' : (a :: t).Nodup := hnd.sublist (List.sublist_append_right _ _)
    have hch' : Chain nb (a :: t) := chain_right nb pre (a :: t) hch
    have key := hub_main hubs hE hsz' hin (t.length + 1) a t (by omega) ha hnd' hch'
      (List.range m) List.nodup_range (by
        intro i hi
        obtain ⟨v, hv, hvl⟩ := hlab i (List.mem_range.mp hi)
        exact ⟨v, notpre v hv, hv, hvl⟩)
    have := List.length_filter_le (fun h => decide (2 ≤ hcnt isHub hid h (a :: t))) hubs
    simp at key
    omega

/-! ## Part 2: claw-free and 2-connected implies 1-tough -/

theorem Reach.start_free {nb : Fin N → List (Fin N)} {S} {a b : Fin N}
    (h : Reach nb S a b) : S a = false := by
  cases h with
  | refl h => exact h
  | step h _ _ => exact h

theorem Reach.end_free {nb : Fin N → List (Fin N)} {S} {a b : Fin N}
    (h : Reach nb S a b) : S b = false := by
  induction h with
  | refl h => exact h
  | step _ _ _ ih => exact ih

/-- leaving the component of `t` in `G - S`: the first vertex of `S` on any walk -/
theorem exit_lemma {nb : Fin N → List (Fin N)} (S A : Fin N → Bool)
    (hA : ∀ y, A y = true → S y = true) {t t' : Fin N} (h : Reach nb A t t') :
    S t = false → ¬ Reach nb S t t' →
      ∃ s, S s = true ∧ A s = false ∧ ∃ u, Reach nb S t u ∧ Adj nb u s = true := by
  induction h with
  | refl _ => intro hS hn; exact absurd (.refl hS) hn
  | @step a b c _ hab hbc ih =>
    intro hSa hn
    cases hSb : S b
    · have hn' : ¬ Reach nb S b c := fun hr => hn (.step hSa hab hr)
      obtain ⟨s, hs1, hs2, u, hu, hus⟩ := ih hSb hn'
      exact ⟨s, hs1, hs2, u, .step hSa hab hu, hus⟩
    · exact ⟨b, hSb, Reach.start_free hbc, a, .refl hSa, hab⟩

theorem pairwise_forall {α : Type} (R : α → α → Prop) (hR : ∀ x y, R x y → R y x) :
    ∀ l : List α, l.Pairwise R → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y
  | [], _, x, hx, _, _, _ => by simp at hx
  | a :: l, hp, x, hx, y, hy, hne => by
    have hp' := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact hp'.1 y hy'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact hR _ _ (hp'.1 x hx')
      · exact pairwise_forall R hR l hp'.2 x hx' y hy' hne

theorem sum_map_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, sum_map_add f g l]; omega

theorem sum_ite_countP {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.map fun x => if p x = true then 1 else 0).sum = l.countP p
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, sum_ite_countP p l, List.countP_cons]
    omega

theorem sum_zero {α : Type} : ∀ l : List α, (l.map fun _ => (0 : Nat)).sum = 0
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, List.sum_cons, sum_zero l]

theorem sum_swap {α β : Type} (r : α → β → Bool) (S : List β) :
    ∀ T : List α, (S.map fun s => T.countP (fun t => r t s)).sum =
      (T.map fun t => S.countP (fun s => r t s)).sum
  | [] => by simp only [List.countP_nil, List.map_nil, List.sum_nil]; exact sum_zero S
  | t :: T => by
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    rw [sum_map_add, sum_swap r S T, sum_ite_countP]
    have e : S.countP (fun s => r t s) = S.countP (r t) := rfl
    omega

theorem sum_ge {α : Type} (f : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, c ≤ f x) → c * l.length ≤ (l.map f).sum
  | [], _ => by simp
  | a :: l, h => by
    have ih := sum_ge f c l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem sum_le {α : Type} (f : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ c) → (l.map f).sum ≤ c * l.length
  | [], _ => by simp
  | a :: l, h => by
    have ih := sum_le f c l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- double counting: every `t` is related to two elements of `S`, and every `s` to at most two
elements of `T`. -/
theorem double_count {α β : Type} [DecidableEq α] [DecidableEq β] (r : α → β → Bool)
    (T : List α) (S : List β) (hT : T.Nodup)
    (h2 : ∀ t ∈ T, ∃ s1 ∈ S, ∃ s2 ∈ S, s1 ≠ s2 ∧ r t s1 = true ∧ r t s2 = true)
    (h3 : ∀ s ∈ S, ∀ t1 ∈ T, ∀ t2 ∈ T, ∀ t3 ∈ T, t1 ≠ t2 → t2 ≠ t3 → t1 ≠ t3 →
      r t1 s = true → r t2 s = true → r t3 s = true → False) :
    T.length ≤ S.length := by
  have hlow := sum_ge (fun t => S.countP (fun s => r t s)) 2 T (by
    intro t ht
    obtain ⟨s1, hs1, s2, hs2, hne, hr1, hr2⟩ := h2 t ht
    exact two_le_countP _ hs1 hs2 hne hr1 hr2)
  have hup := sum_le (fun s => T.countP (fun t => r t s)) 2 S (by
    intro s hs
    rw [List.countP_eq_length_filter]
    have hnd : (T.filter (fun t => r t s)).Nodup := hT.sublist List.filter_sublist
    match hF : T.filter (fun t => r t s), hnd with
    | [], _ => simp
    | [_], _ => simp
    | [_, _], _ => simp
    | x :: y :: z :: rest, hnd =>
      exfalso
      have hx : x ∈ T.filter (fun t => r t s) := by rw [hF]; simp
      have hy : y ∈ T.filter (fun t => r t s) := by rw [hF]; simp
      have hz : z ∈ T.filter (fun t => r t s) := by rw [hF]; simp
      rw [List.mem_filter] at hx hy hz
      have n1 := List.nodup_cons.mp hnd
      have n2 := List.nodup_cons.mp n1.2
      exact h3 s hs x hx.1 y hy.1 z hz.1 (fun h => n1.1 (by simp [h]))
        (fun h => n2.1 (by simp [h])) (fun h => n1.1 (by simp [h])) hx.2 hy.2 hz.2)
  have := sum_swap r S T
  omega

/-- **Matthews–Sumner (κ = 2).** A claw-free 2-connected graph is 1-tough. -/
theorem oneTough_of_clawfree {nb : Fin N → List (Fin N)}
    (hsym : ∀ a b, Adj nb a b = true → Adj nb b a = true)
    (hcf : ∀ v a b c, Adj nb v a = true → Adj nb v b = true → Adj nb v c = true →
      a ≠ b → b ≠ c → a ≠ c → Adj nb a b = true ∨ Adj nb b c = true ∨ Adj nb a c = true)
    (hconn : ∀ u w, Reach nb (fun _ => false) u w)
    (h2c : ∀ x u w, u ≠ x → w ≠ x → Reach nb (fun y => decide (y = x)) u w) :
    OneTough nb := by
  intro S T _ hTn hTS hpw h2
  let Sb : Fin N → Bool := fun v => decide (v ∈ S)
  have hpw' := pairwise_forall _ (fun x y h hr => h (hr.symm hsym)) T hpw
  have hTfree : ∀ t ∈ T, Sb t = false := fun t ht => by simpa [Sb] using hTS t ht
  -- `rel t s`: `s` is adjacent to the component of `t` in `G - S`
  let rel : Fin N → Fin N → Prop := fun t s => ∃ u, Reach nb Sb t u ∧ Adj nb u s = true
  let r : Fin N → Fin N → Bool := fun t s => @decide (rel t s) (Classical.propDecidable _)
  have hr : ∀ t s, r t s = true ↔ rel t s := fun t s => by simp [r]
  apply double_count r T S hTn
  · intro t ht
    -- another element of `T`
    obtain ⟨t', ht', htt'⟩ : ∃ t' ∈ T, t ≠ t' := by
      match T, h2, ht with
      | x :: y :: l, _, ht =>
        by_cases hx : t = x
        · refine ⟨y, by simp, ?_⟩
          rw [hx]; exact (List.nodup_cons.mp hTn).1 ∘ (fun h => by simp [h])
        · exact ⟨x, by simp, hx⟩
    have hn := hpw' t ht t' ht' htt'
    obtain ⟨s1, hs1, _, u1, hu1, hus1⟩ :=
      exit_lemma Sb (fun _ => false) (by simp) (hconn t t') (hTfree t ht) hn
    have hts1 : t ≠ s1 := fun h => by rw [h] at ht; exact hTS s1 ht (by simpa [Sb] using hs1)
    have ht's1 : t' ≠ s1 := fun h => by rw [h] at ht'; exact hTS s1 ht' (by simpa [Sb] using hs1)
    obtain ⟨s2, hs2, hs2', u2, hu2, hus2⟩ :=
      exit_lemma Sb (fun y => decide (y = s1))
        (by intro y hy; simp at hy; rw [hy]; exact hs1)
        (h2c s1 t t' hts1 ht's1) (hTfree t ht) hn
    refine ⟨s1, by simpa [Sb] using hs1, s2, by simpa [Sb] using hs2, ?_,
      (hr t s1).mpr ⟨u1, hu1, hus1⟩, (hr t s2).mpr ⟨u2, hu2, hus2⟩⟩
    intro h; rw [h] at hs2'; simp at hs2'
  · intro s _ t1 ht1 t2 ht2 t3 ht3 n12 n23 n13 r1 r2 r3
    obtain ⟨u1, hu1, a1⟩ := (hr t1 s).mp r1
    obtain ⟨u2, hu2, a2⟩ := (hr t2 s).mp r2
    obtain ⟨u3, hu3, a3⟩ := (hr t3 s).mp r3
    -- vertices in different components are distinct and non-adjacent
    have sep : ∀ ti tj ui uj, ti ∈ T → tj ∈ T → ti ≠ tj → Reach nb Sb ti ui → Reach nb Sb tj uj →
        ui ≠ uj ∧ Adj nb ui uj = false := by
      intro ti tj ui uj hti htj hne hi hj
      constructor
      · intro he; rw [he] at hi; exact hpw' ti hti tj htj hne (hi.trans (hj.symm hsym))
      · cases hadj : Adj nb ui uj
        · rfl
        · exfalso
          exact hpw' ti hti tj htj hne
            ((Reach.tail hi hadj (Reach.end_free hj)).trans (hj.symm hsym))
    have s12 := sep t1 t2 u1 u2 ht1 ht2 n12 hu1 hu2
    have s23 := sep t2 t3 u2 u3 ht2 ht3 n23 hu2 hu3
    have s13 := sep t1 t3 u1 u3 ht1 ht3 n13 hu1 hu3
    rcases hcf s u1 u2 u3 (hsym _ _ a1) (hsym _ _ a2) (hsym _ _ a3) s12.1 s23.1 s13.1 with
      h | h | h
    · rw [s12.2] at h; exact absurd h (by simp)
    · rw [s23.2] at h; exact absurd h (by simp)
    · rw [s13.2] at h; exact absurd h (by simp)

/-! ## Efficient Bool checkers for the toughness hypotheses -/

/-- array lookup defaulting to `false` -/
def acc (a : Array Bool) (w : Fin N) : Bool := if h : w.val < a.size then a[w.val] else false

def closeStep (nb : Fin N → List (Fin N)) (S : Fin N → Bool) (a : Array Bool) : Array Bool :=
  Array.ofFn (n := N) fun w => acc a w || (!S w && (nb w).any fun y => acc a y)

def closeIter (nb : Fin N → List (Fin N)) (S : Fin N → Bool) : Nat → Array Bool → Array Bool
  | 0, a => a
  | k + 1, a => closeIter nb S k (closeStep nb S a)

theorem acc_ofFn (f : Fin N → Bool) (w : Fin N) : acc (Array.ofFn (n := N) f) w = f w := by
  simp [acc, Array.getElem_ofFn]

theorem closeIter_sound (nb : Fin N → List (Fin N)) (S : Fin N → Bool) (r : Fin N) :
    ∀ (k : Nat) (a : Array Bool), (∀ w, acc a w = true → Reach nb S w r) →
      ∀ w, acc (closeIter nb S k a) w = true → Reach nb S w r
  | 0, a, ha, w, h => ha w h
  | k + 1, a, ha, w, h => by
    apply closeIter_sound nb S r k (closeStep nb S a) _ w h
    intro x hx
    simp only [closeStep, acc_ofFn, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hx
    rcases hx with hx | ⟨hS, hany⟩
    · exact ha x hx
    · obtain ⟨y, hy, hay⟩ := List.any_eq_true.mp hany
      exact .step hS (List.contains_iff_mem.mpr hy) (ha y hay)

/-- every vertex outside `S` reaches the root `r` in `G - S` -/
def reachFrom (nb : Fin N → List (Fin N)) (S : Fin N → Bool) (r : Fin N) : Bool :=
  let a := closeIter nb S N (Array.ofFn (n := N) fun w => !S w && w == r)
  (List.finRange N).all fun w => S w || acc a w

theorem reach_of_reachFrom {nb : Fin N → List (Fin N)}
    (hsym : ∀ a b, Adj nb a b = true → Adj nb b a = true) (S : Fin N → Bool) (r : Fin N)
    (h : reachFrom nb S r = true) : ∀ u w, S u = false → S w = false → Reach nb S u w := by
  have key : ∀ w, S w = false → Reach nb S w r := by
    intro w hw
    have h1 := List.all_eq_true.mp h w (List.mem_finRange w)
    simp only [hw, Bool.false_or] at h1
    apply closeIter_sound nb S r N _ _ w h1
    intro x hx
    simp only [acc_ofFn, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hx
    rw [hx.2]; exact .refl (hx.2 ▸ hx.1)
  intro u w hu hw
  exact (key u hu).trans ((key w hw).symm hsym)

def clawFreeB (nb : Fin N → List (Fin N)) : Bool :=
  (List.finRange N).all fun v => (nb v).all fun a => (nb v).all fun b => (nb v).all fun c =>
    a == b || b == c || a == c || Adj nb a b || Adj nb b c || Adj nb a c

theorem clawFree_of_B {nb : Fin N → List (Fin N)} (h : clawFreeB nb = true) :
    ∀ v a b c, Adj nb v a = true → Adj nb v b = true → Adj nb v c = true →
      a ≠ b → b ≠ c → a ≠ c → Adj nb a b = true ∨ Adj nb b c = true ∨ Adj nb a c = true := by
  intro v a b c ha hb hc hab hbc hac
  have := List.all_eq_true.mp h v (List.mem_finRange v)
  have := List.all_eq_true.mp this a (List.contains_iff_mem.mp ha)
  have := List.all_eq_true.mp this b (List.contains_iff_mem.mp hb)
  have := List.all_eq_true.mp this c (List.contains_iff_mem.mp hc)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with ((((h1 | h1) | h1) | h1) | h1) | h1
  · exact absurd h1 hab
  · exact absurd h1 hbc
  · exact absurd h1 hac
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

/-- toughness from Bool checks: claw-free, connected, 2-connected -/
theorem oneTough_of_checks {nb : Fin N → List (Fin N)}
    (hsym : ∀ a b, Adj nb a b = true → Adj nb b a = true)
    (hcf : clawFreeB nb = true) (r0 : Fin N) (hc : reachFrom nb (fun _ => false) r0 = true)
    (root : Fin N → Fin N)
    (hc2 : ∀ x, reachFrom nb (fun y => decide (y = x)) (root x) = true) : OneTough nb :=
  oneTough_of_clawfree hsym (clawFree_of_B hcf)
    (fun u w => reach_of_reachFrom hsym _ r0 hc u w rfl rfl)
    (fun x u w hu hw => reach_of_reachFrom hsym _ (root x) (hc2 x) u w
      (by simpa using hu) (by simpa using hw))

/-! ## Kernel-friendly connectivity certificates: a search order -/

/-- every vertex of the list has a neighbour earlier in the list (or among `seen`) -/
def orderGo (nb : Fin N → List (Fin N)) (S : Fin N → Bool) : List (Fin N) → List (Fin N) → Bool
  | _, [] => true
  | seen, v :: l => !S v && (nb v).any (fun y => seen.contains y) && orderGo nb S (v :: seen) l

def orderCheck (nb : Fin N → List (Fin N)) (S : Fin N → Bool) : List (Fin N) → Bool
  | [] => false
  | r :: l => !S r && orderGo nb S [r] l && (List.finRange N).all (fun w => S w || (r :: l).contains w)

theorem orderGo_sound (nb : Fin N → List (Fin N)) (S : Fin N → Bool) (r : Fin N) :
    ∀ (l seen : List (Fin N)), (∀ y ∈ seen, Reach nb S y r) → orderGo nb S seen l = true →
      ∀ w ∈ l, Reach nb S w r
  | [], _, _, _, w, hw => by simp at hw
  | v :: l, seen, hs, h, w, hw => by
    simp only [orderGo, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hv, hany⟩, hrest⟩ := h
    obtain ⟨y, hy, hys⟩ := List.any_eq_true.mp hany
    have hvr : Reach nb S v r := .step hv (List.contains_iff_mem.mpr hy)
      (hs y (List.contains_iff_mem.mp hys))
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hvr
    · apply orderGo_sound nb S r l (v :: seen) _ hrest w hw'
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hvr
      · exact hs z hz'

theorem reach_of_orderCheck {nb : Fin N → List (Fin N)}
    (hsym : ∀ a b, Adj nb a b = true → Adj nb b a = true) (S : Fin N → Bool) (L : List (Fin N))
    (h : orderCheck nb S L = true) : ∀ u w, S u = false → S w = false → Reach nb S u w := by
  cases L with
  | nil => simp [orderCheck] at h
  | cons r l =>
    simp only [orderCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hr, hgo⟩, hall⟩ := h
    have key : ∀ w, S w = false → Reach nb S w r := by
      intro w hw
      have := List.all_eq_true.mp hall w (List.mem_finRange w)
      simp only [hw, Bool.false_or] at this
      rcases List.mem_cons.mp (List.contains_iff_mem.mp this) with rfl | hw'
      · exact .refl hr
      · exact orderGo_sound nb S r l [r] (by intro y hy; simp at hy; rw [hy]; exact .refl hr) hgo w hw'
    intro u w hu hw
    exact (key u hu).trans ((key w hw).symm hsym)

theorem oneTough_of_orders {nb : Fin N → List (Fin N)}
    (hsym : ∀ a b, Adj nb a b = true → Adj nb b a = true)
    (hcf : clawFreeB nb = true) (L0 : List (Fin N)) (hc : orderCheck nb (fun _ => false) L0 = true)
    (ord : Fin N → List (Fin N))
    (hc2 : ∀ x, orderCheck nb (fun y => decide (y = x)) (ord x) = true) : OneTough nb :=
  oneTough_of_clawfree hsym (clawFree_of_B hcf)
    (fun u w => reach_of_orderCheck hsym _ L0 hc u w rfl rfl)
    (fun x u w hu hw => reach_of_orderCheck hsym _ (ord x) (hc2 x) u w
      (by simpa using hu) (by simpa using hw))

end HamTough
