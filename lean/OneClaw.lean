import HubTough
/-!
# 1-toughness with a single claw centre (core Lean 4, no Mathlib)

`oneTough_of_one_claw`: a 2-connected graph that is claw-free at every vertex except one
vertex `h` is 1-tough.

Proof, by induction on `|S|`. Let `G - S` have `c ≥ 2` components. Then `|S| ≥ 2`
(2-connectivity), so `S` has a vertex `v ≠ h`. Since `v` is no claw centre, it is adjacent to at
most 2 components of `G - S`. Putting `v` back merges those components (with `v`) into one,
so `G - (S - v)` has at least `c - 1` components. By induction `c - 1 ≤ |S| - 1` when
`c - 1 ≥ 2`; otherwise `c ≤ 2 ≤ |S|`.
-/
namespace HamTough

variable {N : Nat}

/-- deleting at most one vertex from a 2-connected graph leaves it connected, so a set `S`
that leaves two pairwise-disconnected vertices has at least 2 elements -/
theorem two_le_of_disconnected {nb : Fin N → List (Fin N)}
    (hconn : ∀ u w, Reach nb (fun _ => false) u w)
    (h2c : ∀ x u w, u ≠ x → w ≠ x → Reach nb (fun y => decide (y = x)) u w)
    (S T : List (Fin N)) (hT : ∀ t ∈ T, t ∉ S)
    (hpw : T.Pairwise (fun x y => ¬ Reach nb (fun v => decide (v ∈ S)) x y))
    (h2 : 2 ≤ T.length) : 2 ≤ S.length := by
  match T, h2, hpw with
  | t1 :: t2 :: _, _, hpw =>
    have hn : ¬ Reach nb (fun v => decide (v ∈ S)) t1 t2 :=
      (List.pairwise_cons.mp hpw).1 t2 (List.mem_cons_self ..)
    match S, hT with
    | [], _ =>
      exfalso; apply hn
      have e : (fun v : Fin N => decide (v ∈ ([] : List (Fin N)))) = fun _ => false := by
        funext v; simp
      rw [e]; exact hconn t1 t2
    | [x], hT =>
      exfalso; apply hn
      have e : (fun v : Fin N => decide (v ∈ [x])) = fun y => decide (y = x) := by
        funext v; simp
      rw [e]
      exact h2c x t1 t2 (fun h => hT t1 (by simp) (by simp [h]))
        (fun h => hT t2 (by simp) (by simp [h]))
    | _ :: _ :: _, _ => simp

/-- a nodup list in which no three distinct elements satisfy `P` has at most two such elements -/
theorem filter_length_le_two {α : Type} [DecidableEq α] (P : α → Bool) (T : List α)
    (hT : T.Nodup)
    (h3 : ∀ t1 ∈ T, ∀ t2 ∈ T, ∀ t3 ∈ T, t1 ≠ t2 → t2 ≠ t3 → t1 ≠ t3 →
      P t1 = true → P t2 = true → P t3 = true → False) :
    (T.filter P).length ≤ 2 := by
  have hnd : (T.filter P).Nodup := hT.sublist List.filter_sublist
  match hF : T.filter P, hnd with
  | [], _ => simp
  | [_], _ => simp
  | [_, _], _ => simp
  | x :: y :: z :: rest, hnd =>
    exfalso
    have hx : x ∈ T.filter P := by rw [hF]; simp
    have hy : y ∈ T.filter P := by rw [hF]; simp
    have hz : z ∈ T.filter P := by rw [hF]; simp
    rw [List.mem_filter] at hx hy hz
    have n1 := List.nodup_cons.mp hnd
    have n2 := List.nodup_cons.mp n1.2
    exact h3 x hx.1 y hy.1 z hz.1 (fun h => n1.1 (by simp [h]))
      (fun h => n2.1 (by simp [h])) (fun h => n1.1 (by simp [h])) hx.2 hy.2 hz.2

theorem len_filter_split {α : Type} (f : α → Bool) :
    ∀ l : List α, l.length = (l.filter f).length + (l.filter (fun x => !f x)).length
  | [] => rfl
  | a :: l => by
    have ih := len_filter_split f l
    cases h : f a <;> simp [h] <;> omega

/-- **Claw-free except at one vertex, plus 2-connected, implies 1-tough.** -/
theorem oneTough_of_one_claw {nb : Fin N → List (Fin N)}
    (hsym : ∀ a b, Adj nb a b = true → Adj nb b a = true) (h : Fin N)
    (hcf : ∀ v, v ≠ h → ∀ a b c, Adj nb v a = true → Adj nb v b = true → Adj nb v c = true →
      a ≠ b → b ≠ c → a ≠ c → Adj nb a b = true ∨ Adj nb b c = true ∨ Adj nb a c = true)
    (hconn : ∀ u w, Reach nb (fun _ => false) u w)
    (h2c : ∀ x u w, u ≠ x → w ≠ x → Reach nb (fun y => decide (y = x)) u w) :
    OneTough nb := by
  suffices key : ∀ n (S T : List (Fin N)), S.length ≤ n → S.Nodup → T.Nodup →
      (∀ t ∈ T, t ∉ S) → T.Pairwise (fun x y => ¬ Reach nb (fun v => decide (v ∈ S)) x y) →
      2 ≤ T.length → T.length ≤ S.length by
    intro S T hS hTn hT hpw h2
    exact key S.length S T (Nat.le_refl _) hS hTn hT hpw h2
  intro n
  induction n with
  | zero =>
    intro S T hn _ _ hT hpw h2
    have := two_le_of_disconnected hconn h2c S T hT hpw h2
    omega
  | succ m ih =>
    intro S T hn hS hTn hT hpw h2
    have hS2 := two_le_of_disconnected hconn h2c S T hT hpw h2
    -- a vertex `v ∈ S` other than `h`
    obtain ⟨v, hvS, hvh⟩ : ∃ v ∈ S, v ≠ h := by
      match S, hS2, hS with
      | a :: b :: _, _, hS =>
        by_cases ha : a = h
        · refine ⟨b, by simp, ?_⟩
          intro hb; apply (List.nodup_cons.mp hS).1; rw [ha, ← hb]; simp
        · exact ⟨a, by simp, ha⟩
    let Sb : Fin N → Bool := fun u => decide (u ∈ S)
    let S' := S.erase v
    let Sb' : Fin N → Bool := fun u => decide (u ∈ S')
    have hmem' : ∀ u, u ∈ S' ↔ u ≠ v ∧ u ∈ S := fun u => List.Nodup.mem_erase_iff hS
    have hpw' := pairwise_forall _ (fun x y h hr => h (hr.symm hsym)) T hpw
    have hTfree : ∀ t ∈ T, Sb t = false := fun t ht => by simpa [Sb] using hT t ht
    -- `rel t`: the component of `t` in `G - S` is adjacent to `v`
    let rel : Fin N → Prop := fun t => ∃ u, Reach nb Sb t u ∧ Adj nb u v = true
    let r : Fin N → Bool := fun t => @decide (rel t) (Classical.propDecidable _)
    have hr : ∀ t, r t = true ↔ rel t := fun t => by simp [r]
    -- walks of `G - S'` that are not walks of `G - S` pass next to `v`
    have hexit : ∀ t t', Sb t = false → Reach nb Sb' t t' → ¬ Reach nb Sb t t' → rel t := by
      intro t t' ht hR hn
      obtain ⟨s, hs1, hs2, u, hu, hus⟩ := exit_lemma Sb Sb'
        (by intro y hy; simp only [Sb', Sb, decide_eq_true_eq] at hy ⊢; exact ((hmem' y).mp hy).2)
        hR ht hn
      have hsv : s = v := by
        simp only [Sb, Sb', decide_eq_true_eq, decide_eq_false_iff_not] at hs1 hs2
        by_cases hne : s = v
        · exact hne
        · exact absurd ((hmem' s).mpr ⟨hne, hs1⟩) hs2
      exact ⟨u, hu, hsv ▸ hus⟩
    let T0 := T.filter (fun t => !r t)
    have hT0 : ∀ t ∈ T0, t ∈ T ∧ ¬ rel t := by
      intro t ht
      have := List.mem_filter.mp ht
      refine ⟨this.1, fun hrel => ?_⟩
      have := this.2; rw [(hr t).mpr hrel] at this; simp at this
    -- the component counts
    have hJ : (T.filter r).length ≤ 2 := by
      apply filter_length_le_two r T hTn
      intro t1 ht1 t2 ht2 t3 ht3 n12 n23 n13 r1 r2 r3
      obtain ⟨u1, hu1, a1⟩ := (hr t1).mp r1
      obtain ⟨u2, hu2, a2⟩ := (hr t2).mp r2
      obtain ⟨u3, hu3, a3⟩ := (hr t3).mp r3
      have sep : ∀ ti tj ui uj, ti ∈ T → tj ∈ T → ti ≠ tj → Reach nb Sb ti ui →
          Reach nb Sb tj uj → ui ≠ uj ∧ Adj nb ui uj = false := by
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
      rcases hcf v hvh u1 u2 u3 (hsym _ _ a1) (hsym _ _ a2) (hsym _ _ a3) s12.1 s23.1 s13.1 with
        h | h | h
      · rw [s12.2] at h; exact absurd h (by simp)
      · rw [s23.2] at h; exact absurd h (by simp)
      · rw [s13.2] at h; exact absurd h (by simp)
    have hsplit : T.length = (T.filter r).length + T0.length :=
      len_filter_split r T
    have hS' : S'.length + 1 = S.length := by
      have := List.length_erase_of_mem hvS
      have := List.length_pos_of_mem hvS
      simp only [S']; omega
    -- the new family `v :: T0` for `S' = S - v`
    have hvT0 : v ∉ T0 := fun hv => hT v (hT0 v hv).1 hvS
    have hT'n : (v :: T0).Nodup :=
      List.nodup_cons.mpr ⟨hvT0, hTn.sublist List.filter_sublist⟩
    have hT'S : ∀ t ∈ v :: T0, t ∉ S' := by
      intro t ht hts
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ((hmem' t).mp hts).1 rfl
      · exact hT t (hT0 t ht).1 ((hmem' t).mp hts).2
    have hT'pw : (v :: T0).Pairwise (fun x y => ¬ Reach nb Sb' x y) := by
      apply List.pairwise_cons.mpr
      constructor
      · intro t ht hR
        obtain ⟨htT, hnrel⟩ := hT0 t ht
        apply hnrel
        apply hexit t v (hTfree t htT) (hR.symm hsym)
        intro hR'
        have := Reach.end_free hR'
        simp [Sb, hvS] at this
      · have hsub : T0.Pairwise (fun x y => ¬ Reach nb Sb x y) :=
          hpw.sublist List.filter_sublist
        apply List.Pairwise.imp_of_mem _ hsub
        intro a b ha _ hn hR
        exact (hT0 a ha).2 (hexit a b (hTfree a (hT0 a ha).1) hR hn)
    by_cases hc : 2 ≤ (v :: T0).length
    · have := ih S' (v :: T0) (by omega) (hS.sublist (List.erase_sublist ..)) hT'n hT'S hT'pw hc
      simp only [List.length_cons] at this
      omega
    · simp only [List.length_cons] at hc
      omega

/-! ## Bool checkers -/

/-- every vertex other than `h` is the centre of no claw -/
def clawFreeExceptB (nb : Fin N → List (Fin N)) (h : Fin N) : Bool :=
  (List.finRange N).all fun v => v == h || ((nb v).all fun a => (nb v).all fun b => (nb v).all fun c =>
    a == b || b == c || a == c || Adj nb a b || Adj nb b c || Adj nb a c)

theorem clawFreeExcept_of_B {nb : Fin N → List (Fin N)} {h : Fin N}
    (hB : clawFreeExceptB nb h = true) :
    ∀ v, v ≠ h → ∀ a b c, Adj nb v a = true → Adj nb v b = true → Adj nb v c = true →
      a ≠ b → b ≠ c → a ≠ c → Adj nb a b = true ∨ Adj nb b c = true ∨ Adj nb a c = true := by
  intro v hvh a b c ha hb hc hab hbc hac
  have := List.all_eq_true.mp hB v (List.mem_finRange v)
  simp only [Bool.or_eq_true, beq_iff_eq, hvh, false_or] at this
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

/-- toughness from Bool checks: claw-free except at `h`, connected, 2-connected
(connectivity certified by search orders, as in `oneTough_of_orders`) -/
theorem oneTough_of_one_claw_orders {nb : Fin N → List (Fin N)}
    (hsym : ∀ a b, Adj nb a b = true → Adj nb b a = true) (h : Fin N)
    (hcf : clawFreeExceptB nb h = true) (L0 : List (Fin N))
    (hc : orderCheck nb (fun _ => false) L0 = true) (ord : Fin N → List (Fin N))
    (hc2 : ∀ x, orderCheck nb (fun y => decide (y = x)) (ord x) = true) : OneTough nb :=
  oneTough_of_one_claw hsym h (clawFreeExcept_of_B hcf)
    (fun u w => reach_of_orderCheck hsym _ L0 hc u w rfl rfl)
    (fun x u w hu hw => reach_of_orderCheck hsym _ (ord x) (hc2 x) u w
      (by simpa using hu) (by simpa using hw))

end HamTough
