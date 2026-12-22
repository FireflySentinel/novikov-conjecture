module

public import Novikov.SmoothStructure.Handle.Quotient
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped unitInterval

namespace Novikov.EndCobordism

namespace Shift

variable {Z : Type*} [TopologicalSpace Z] (S : Shift Z)

theorem exists_equivariant_height :
    ∃ lam : Z → ℝ, Continuous lam ∧ ∀ z, lam (S.toHomeomorph z) = lam z + 1 := by
  set w : Z → ℝ := fun z => max 0 (8 - |S.height z|) with hw
  have wc : Continuous w :=
    continuous_const.max (continuous_const.sub S.continuous_height.abs)
  have w0 : ∀ z, 0 ≤ w z := fun z => le_max_left _ _
  have supp : ∀ (n : ℤ) (z : Z), w (S.pow (-n) z) ≠ 0 → |(n : ℝ)| < 8 + |S.height z| := by
    intro n z h
    have h1 : |S.height (S.pow (-n) z)| < 8 := by
      by_contra hn
      exact h (max_eq_left (by linarith [not_lt.1 hn]))
    have h2 := S.abs_le_height_pow (-n) z
    rw [Int.cast_neg, abs_neg] at h2
    exact h2.trans_lt ((abs_sub _ _).trans_lt (add_lt_add_left h1 _))
  have lf : ∀ z₀ : Z, ∃ s : Finset ℤ, ∀ᶠ z in 𝓝 z₀, ∀ n, w (S.pow (-n) z) ≠ 0 → n ∈ s := by
    intro z₀
    set N : ℤ := ⌈|S.height z₀|⌉ + 9 with hN
    refine ⟨Finset.Icc (-N) N, ?_⟩
    have ev : ∀ᶠ z in 𝓝 z₀, |S.height z| < |S.height z₀| + 1 :=
      (isOpen_lt S.continuous_height.abs continuous_const).mem_nhds (lt_add_one |S.height z₀|)
    filter_upwards [ev] with z hz n hn
    have h1 := supp n z hn
    have h2 := Int.le_ceil |S.height z₀|
    have h3 : (|n| : ℤ) ≤ N := by
      have : ((|n| : ℤ) : ℝ) ≤ (N : ℝ) := by
        rw [hN]
        push_cast
        linarith
      exact_mod_cast this
    exact Finset.mem_Icc.2 (abs_le.1 h3)
  have fin : ∀ z : Z, (Function.support fun n : ℤ => w (S.pow (-n) z)).Finite := by
    intro z
    obtain ⟨s, hs⟩ := lf z
    exact s.finite_toSet.subset fun n hn => hs.self_of_nhds n hn
  have locfin : LocallyFinite fun n : ℤ => Function.support fun z => w (S.pow (-n) z) := by
    intro z₀
    obtain ⟨s, hs⟩ := lf z₀
    refine ⟨_, hs, s.finite_toSet.subset ?_⟩
    rintro n ⟨z, hz, h⟩
    exact h n hz
  set μ : Z → ℝ := fun z => ∑ᶠ n : ℤ, w (S.pow (-n) z) with hμ
  set ν : Z → ℝ := fun z => ∑ᶠ n : ℤ, (n : ℝ) * w (S.pow (-n) z) with hν
  have μc : Continuous μ := continuous_finsum (fun n => wc.comp (S.continuous_pow _)) locfin
  have νc : Continuous ν :=
    continuous_finsum (fun n => continuous_const.mul (wc.comp (S.continuous_pow _)))
      (locfin.subset fun n z hz => right_ne_zero_of_mul hz)
  have μpos : ∀ z, 0 < μ z := by
    intro z
    obtain ⟨n, hn⟩ := S.exists_height_pow_mem z
    refine finsum_pos (fun m => w0 _) ⟨-n, ?_⟩ (fin z)
    rw [neg_neg]
    refine lt_max_of_lt_right ?_
    rw [abs_of_nonneg hn.1]
    linarith [hn.2]
  have shift : ∀ (z : Z) (m : ℤ), S.pow (-(m + 1)) (S.toHomeomorph z) = S.pow (-m) z := by
    intro z m
    rw [← pow_one_apply, ← pow_add_apply]
    congr 2
    ring
  have μT : ∀ z, μ (S.toHomeomorph z) = μ z := by
    intro z
    refine (finsum_comp_equiv (Equiv.addRight (1 : ℤ))
      (f := fun n : ℤ => w (S.pow (-n) (S.toHomeomorph z)))).symm.trans (finsum_congr fun m => ?_)
    change w (S.pow (-(m + 1)) (S.toHomeomorph z)) = w (S.pow (-m) z)
    rw [shift]
  have νT : ∀ z, ν (S.toHomeomorph z) = ν z + μ z := by
    intro z
    have h1 : ν (S.toHomeomorph z) = ∑ᶠ m : ℤ, ((m : ℝ) * w (S.pow (-m) z) + w (S.pow (-m) z)) := by
      refine (finsum_comp_equiv (Equiv.addRight (1 : ℤ))
        (f := fun n : ℤ => (n : ℝ) * w (S.pow (-n) (S.toHomeomorph z)))).symm.trans
        (finsum_congr fun m => ?_)
      change ((m + 1 : ℤ) : ℝ) * w (S.pow (-(m + 1)) (S.toHomeomorph z)) = _
      rw [shift, Int.cast_add, Int.cast_one, add_mul, one_mul]
    rw [h1, finsum_add_distrib ((fin z).subset fun n hn => right_ne_zero_of_mul hn) (fin z)]
  refine ⟨fun z => ν z / μ z, νc.div μc fun z => (μpos z).ne', fun z => ?_⟩
  change ν (S.toHomeomorph z) / μ (S.toHomeomorph z) = ν z / μ z + 1
  rw [μT, νT, add_div, div_self (μpos z).ne']

end Shift

theorem exists_box_retraction (ε : I) (hε : ε = 0 ∨ ε = 1) :
    ∃ G : I × I × I → I × I, Continuous G ∧
      (∀ u θ, G (u, θ, 0) = (u, θ)) ∧
      (∀ u θ s, θ = 0 ∨ θ = 1 → G (u, θ, s) = (u, θ)) ∧
      (∀ θ s, G (ε, θ, s) = (ε, θ)) ∧
      ∀ u θ, (G (u, θ, 1)).1 = ε ∨ (G (u, θ, 1)).2 = 0 ∨ (G (u, θ, 1)).2 = 1 := by
  set d : I → ℝ := fun u => |(u : ℝ) - ε| with hd
  have d01 : ∀ u, d u ∈ Icc (0 : ℝ) 1 := by
    intro u
    refine ⟨abs_nonneg _, abs_le.2 ?_⟩
    have h1 := u.2
    have h2 := ε.2
    exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  set m : I × I → ℝ := fun p => max ((2 - d p.1) / 2) |2 * (p.2 : ℝ) - 1| with hm
  have m0 : ∀ p, 1 / 2 ≤ m p := fun p =>
    le_trans (by linarith [(d01 p.1).2]) (le_max_left _ _)
  have m1 : ∀ p, m p ≤ 1 := fun p => by
    refine max_le (by linarith [(d01 p.1).1]) (abs_le.2 ?_)
    have := p.2.2
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have mp : ∀ p, 0 < m p := fun p => lt_of_lt_of_le one_half_pos (m0 p)
  set v : I × I → ℝ := fun p => 2 - (2 - d p.1) / m p with hv
  set t : I × I → ℝ := fun p => 1 / 2 + ((p.2 : ℝ) - 1 / 2) / m p with ht
  have v0 : ∀ p, 0 ≤ v p := fun p => by
    have : (2 - d p.1) / m p ≤ 2 := (div_le_iff₀ (mp p)).2 (by
      have : (2 - d p.1) / 2 ≤ m p := le_max_left _ _
      linarith)
    simp only [hv]
    linarith
  have vd : ∀ p, v p ≤ d p.1 := fun p => by
    have : 2 - d p.1 ≤ (2 - d p.1) / m p := by
      rw [le_div_iff₀ (mp p)]
      exact mul_le_of_le_one_right (by linarith [(d01 p.1).2]) (m1 p)
    simp only [hv]
    linarith
  have t01 : ∀ p, t p ∈ Icc (0 : ℝ) 1 := fun p => by
    have h : |((p.2 : ℝ) - 1 / 2) / m p| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (mp p), div_le_iff₀ (mp p)]
      have h1 : |2 * (p.2 : ℝ) - 1| ≤ m p := le_max_right _ _
      have h2 : |2 * (p.2 : ℝ) - 1| = 2 * |(p.2 : ℝ) - 1 / 2| := by
        rw [show 2 * (p.2 : ℝ) - 1 = 2 * ((p.2 : ℝ) - 1 / 2) by ring, abs_mul, abs_two]
      linarith
    have := abs_le.1 h
    exact ⟨by simp only [ht]; linarith [this.1], by simp only [ht]; linarith [this.2]⟩
  have dc : Continuous d := (continuous_subtype_val.sub continuous_const).abs
  have mc : Continuous m :=
    ((continuous_const.sub (dc.comp continuous_fst)).div_const 2).max
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
        continuous_const).abs
  have vc : Continuous v :=
    continuous_const.sub ((continuous_const.sub (dc.comp continuous_fst)).div mc
      fun p => (mp p).ne')
  have tc : Continuous t :=
    continuous_const.add (((continuous_subtype_val.comp continuous_snd).sub continuous_const).div mc
      fun p => (mp p).ne')
  set w : I × I × I → ℝ := fun p => (1 - (p.2.2 : ℝ)) * d p.1 + (p.2.2 : ℝ) * v (p.1, p.2.1)
    with hw
  set r : I × I × I → ℝ := fun p => (1 - (p.2.2 : ℝ)) * (p.2.1 : ℝ) + (p.2.2 : ℝ) * t (p.1, p.2.1)
    with hr
  have w01 : ∀ p, w p ∈ Icc (0 : ℝ) 1 := fun p => by
    have := convex_Icc (0 : ℝ) 1 (d01 p.1) ⟨v0 (p.1, p.2.1), (vd _).trans (d01 p.1).2⟩
      (sub_nonneg.2 p.2.2.2.2) p.2.2.2.1 (by ring)
    exact this
  have r01 : ∀ p, r p ∈ Icc (0 : ℝ) 1 := fun p => by
    have := convex_Icc (0 : ℝ) 1 p.2.1.2 (t01 (p.1, p.2.1))
      (sub_nonneg.2 p.2.2.2.2) p.2.2.2.1 (by ring)
    exact this
  set lv : ℝ → ℝ := fun a => (ε : ℝ) + (1 - 2 * (ε : ℝ)) * a with hlv
  have εv : (ε : ℝ) = 0 ∨ (ε : ℝ) = 1 := by
    rcases hε with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (by rw [h]; rfl)
  have lv01 : ∀ a ∈ Icc (0 : ℝ) 1, lv a ∈ Icc (0 : ℝ) 1 := fun a ha => by
    rcases εv with h | h
    · simp only [hlv, h]
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    · simp only [hlv, h]
      exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have lvd : ∀ u : I, lv (d u) = u := fun u => by
    have := u.2
    rcases εv with h | h
    · simp only [hlv, hd, h, sub_zero, abs_of_nonneg this.1]
      ring
    · simp only [hlv, hd, h, abs_of_nonpos (sub_nonpos.2 this.2)]
      ring
  have dε : d ε = 0 := by
    simp only [hd, sub_self, abs_zero]
  have dc' : Continuous fun p : I × I × I => (p.1, p.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have sc : Continuous fun p : I × I × I => (p.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have wc : Continuous w :=
    ((continuous_const.sub sc).mul (dc.comp continuous_fst)).add (sc.mul (vc.comp dc'))
  have rc : Continuous r :=
    ((continuous_const.sub sc).mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
      (sc.mul (tc.comp dc'))
  have lvc : Continuous lv := continuous_const.add (continuous_const.mul continuous_id)
  refine ⟨fun p => (⟨lv (w p), lv01 _ (w01 p)⟩, ⟨r p, r01 p⟩),
    ((lvc.comp wc).subtype_mk _).prodMk (rc.subtype_mk _), ?_, ?_, ?_, ?_⟩
  · intro u θ
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change lv (w (u, θ, 0)) = u
      have : w (u, θ, 0) = d u := by
        change (1 - (0 : ℝ)) * d u + 0 * v (u, θ) = d u
        ring
      rw [this, lvd]
    · change (1 - (0 : ℝ)) * θ + 0 * t (u, θ) = θ
      ring
  · intro u θ s hθ
    have m_eq : m (u, θ) = 1 := by
      refine le_antisymm (m1 _) (le_trans (le_of_eq ?_) (le_max_right _ _))
      rcases hθ with h | h
      · rw [h]
        norm_num
      · rw [h]
        norm_num
    have ve : v (u, θ) = d u := by
      simp only [hv, m_eq, div_one]
      ring
    have te : t (u, θ) = θ := by
      simp only [ht, m_eq, div_one]
      ring
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change lv (w (u, θ, s)) = u
      have : w (u, θ, s) = d u := by
        change (1 - (s : ℝ)) * d u + s * v (u, θ) = d u
        rw [ve]
        ring
      rw [this, lvd]
    · change (1 - (s : ℝ)) * θ + s * t (u, θ) = θ
      rw [te]
      ring
  · intro θ s
    have m_eq : m (ε, θ) = 1 := by
      refine le_antisymm (m1 _) (le_trans (le_of_eq ?_) (le_max_left _ _))
      simp only [dε]
      norm_num
    have ve : v (ε, θ) = 0 := by
      simp only [hv, m_eq, dε, div_one]
      ring
    have te : t (ε, θ) = θ := by
      simp only [ht, m_eq, div_one]
      ring
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change lv (w (ε, θ, s)) = ε
      have : w (ε, θ, s) = d ε := by
        change (1 - (s : ℝ)) * d ε + s * v (ε, θ) = d ε
        rw [ve, dε]
        ring
      rw [this, lvd]
    · change (1 - (s : ℝ)) * θ + s * t (ε, θ) = θ
      rw [te]
      ring
  · intro u θ
    have w1 : w (u, θ, 1) = v (u, θ) := by
      change (1 - (1 : ℝ)) * d u + 1 * v (u, θ) = v (u, θ)
      ring
    have r1 : r (u, θ, 1) = t (u, θ) := by
      change (1 - (1 : ℝ)) * θ + 1 * t (u, θ) = t (u, θ)
      ring
    rcases max_cases ((2 - d u) / 2) |2 * (θ : ℝ) - 1| with ⟨h, -⟩ | ⟨h, -⟩
    · left
      refine Subtype.ext ?_
      change lv (w (u, θ, 1)) = ε
      have : v (u, θ) = 0 := by
        have e : m (u, θ) = (2 - d u) / 2 := h
        have p : 2 - d u ≠ 0 := by
          have := (d01 u).2
          exact (by linarith : (0 : ℝ) < 2 - d u).ne'
        simp only [hv, e]
        rw [div_div_cancel₀ p]
        ring
      rw [w1, this]
      simp only [hlv, mul_zero, add_zero]
    · right
      have e : m (u, θ) = |2 * (θ : ℝ) - 1| := h
      have p : 0 < |2 * (θ : ℝ) - 1| := e ▸ mp (u, θ)
      rcases le_or_gt (θ : ℝ) (1 / 2) with c | c
      · left
        refine Subtype.ext ?_
        change r (u, θ, 1) = 0
        rw [r1]
        have a : |2 * (θ : ℝ) - 1| = 1 - 2 * θ := by
          rw [abs_of_nonpos (by linarith)]
          ring
        rw [a] at p
        simp only [ht, e, a]
        rw [show (θ : ℝ) - 1 / 2 = -((1 - 2 * θ) / 2) by ring, neg_div, div_right_comm,
          div_self p.ne']
        ring
      · right
        refine Subtype.ext ?_
        change r (u, θ, 1) = 1
        rw [r1]
        have a : |2 * (θ : ℝ) - 1| = 2 * θ - 1 := abs_of_pos (by linarith)
        rw [a] at p
        simp only [ht, e, a]
        rw [show (θ : ℝ) - 1 / 2 = (2 * θ - 1) / 2 by ring, div_right_comm, div_self p.ne']
        ring

theorem exists_homotopyEquiv_of_level {Z : Type*} [TopologicalSpace Z] (S : Shift (Z × I))
    (S₀ : Shift Z) (ε : I) (hε : ε = 0 ∨ ε = 1)
    (hlevel : ∀ z, S.toHomeomorph (z, ε) = (S₀.toHomeomorph z, ε)) :
    ∃ e : ContinuousMap.HomotopyEquiv S₀.Space S.Space,
      ∀ z, e.toFun (S₀.proj z) = S.proj (z, ε) := by
  obtain ⟨lam, lamc, lamT⟩ := S.exists_equivariant_height
  have levelpow : ∀ (n : ℤ) (z : Z), S.pow n (z, ε) = (S₀.pow n z, ε) := by
    have inv : ∀ z, S.toHomeomorph.symm (z, ε) = (S₀.toHomeomorph.symm z, ε) := fun z => by
      refine S.toHomeomorph.injective ?_
      rw [S.toHomeomorph.apply_symm_apply, hlevel, S₀.toHomeomorph.apply_symm_apply]
    intro n
    induction n with
    | zero => exact fun z => rfl
    | succ n ih =>
      intro z
      rw [add_comm, Shift.pow_add_apply, Shift.pow_add_apply, ih, Shift.pow_one_apply,
        Shift.pow_one_apply, hlevel]
    | pred n ih =>
      intro z
      rw [sub_eq_neg_add, Shift.pow_add_apply, Shift.pow_add_apply, ih, Shift.pow_neg_one_apply,
        Shift.pow_neg_one_apply, inv]
  have lampow : ∀ (n : ℤ) (x), lam (S.pow n x) = lam x + n := by
    have inv : ∀ x, lam (S.toHomeomorph.symm x) = lam x - 1 := fun x => by
      have := lamT (S.toHomeomorph.symm x)
      rw [S.toHomeomorph.apply_symm_apply] at this
      linarith
    intro n
    induction n with
    | zero => exact fun x => by simp [Shift.pow_zero_apply]
    | succ n ih =>
      intro x
      rw [add_comm, Shift.pow_add_apply, Shift.pow_one_apply, lamT, ih]
      push_cast
      ring
    | pred n ih =>
      intro x
      rw [sub_eq_neg_add, Shift.pow_add_apply, Shift.pow_neg_one_apply, inv, ih]
      push_cast
      ring
  obtain ⟨B, Bc, B0, Bside, Bε, B1⟩ := exists_box_retraction ε hε
  set D : (Z × I) × I → Z × I := fun p => (p.1.1,
    Set.projIcc (0 : ℝ) 1 zero_le_one
      ((1 - (p.2 : ℝ)) * (p.1.2 : ℝ) + (p.2 : ℝ) * (ε : ℝ))) with hD
  have Dc : Continuous D := by
    have s : Continuous fun p : (Z × I) × I => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    refine (continuous_fst.comp continuous_fst).prodMk (continuous_projIcc.comp ?_)
    exact ((continuous_const.sub s).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).add
      (s.mul continuous_const)
  have D0 : ∀ x : Z × I, D (x, 0) = x := fun x => by
    refine Prod.ext rfl ?_
    change projIcc (0 : ℝ) 1 zero_le_one ((1 - (0 : ℝ)) * x.2 + 0 * ε) = x.2
    rw [show (1 - (0 : ℝ)) * x.2 + 0 * ε = x.2 by ring, projIcc_val]
  have D1 : ∀ x : Z × I, D (x, 1) = (x.1, ε) := fun x => by
    refine Prod.ext rfl ?_
    change projIcc (0 : ℝ) 1 zero_le_one ((1 - (1 : ℝ)) * x.2 + 1 * ε) = ε
    rw [show (1 - (1 : ℝ)) * x.2 + 1 * ε = ε by ring, projIcc_val]
  have Dε : ∀ (z : Z) (s : I), D ((z, ε), s) = (z, ε) := fun z s => by
    refine Prod.ext rfl ?_
    change projIcc (0 : ℝ) 1 zero_le_one ((1 - (s : ℝ)) * ε + s * ε) = ε
    rw [show (1 - (s : ℝ)) * ε + s * ε = ε by ring, projIcc_val]
  set T := S.toHomeomorph with hT
  set F : (Z × I) × I × I → Z × I := fun p =>
    if (p.2.1 : ℝ) ≤ 1 / 2 then D (p.1, p.2.2) else T (D (T.symm p.1, p.2.2)) with hF
  set dbl : I → I := fun s => projIcc 0 1 zero_le_one (2 * (s : ℝ)) with hdbl
  set sec : I → I := fun s => projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1) with hsec
  set box : (Z × I) × I × I → Z × I × I := fun p => (p.1.1, B (p.1.2, p.2.1, dbl p.2.2))
    with hbox
  set G : (Z × I) × I × I → Z × I := fun p =>
    if (p.2.2 : ℝ) ≤ 1 / 2 then ((box p).1, (box p).2.1)
    else F (((box (p.1, p.2.1, 1)).1, (box (p.1, p.2.1, 1)).2.1), (box (p.1, p.2.1, 1)).2.2,
      sec p.2.2) with hG
  have dbl0 : dbl 0 = 0 := by
    change projIcc (0 : ℝ) 1 zero_le_one (2 * (0 : ℝ)) = 0
    rw [mul_zero, projIcc_left]
    rfl
  have dbl1 : ∀ s : I, 1 / 2 ≤ (s : ℝ) → dbl s = 1 := fun s hs => by
    change projIcc (0 : ℝ) 1 zero_le_one (2 * (s : ℝ)) = 1
    rw [projIcc_of_right_le zero_le_one (by linarith)]
    rfl
  have sec0 : ∀ s : I, (s : ℝ) ≤ 1 / 2 → sec s = 0 := fun s hs => by
    change projIcc (0 : ℝ) 1 zero_le_one (2 * (s : ℝ) - 1) = 0
    rw [projIcc_of_le_left zero_le_one (by linarith)]
    rfl
  have sec1 : sec 1 = 1 := by
    change projIcc (0 : ℝ) 1 zero_le_one (2 * (1 : ℝ) - 1) = 1
    rw [show 2 * (1 : ℝ) - 1 = 1 by norm_num, projIcc_right]
    rfl
  have Tsymmε : ∀ z, T.symm (z, ε) = (S₀.toHomeomorph.symm z, ε) := fun z => by
    refine T.injective ?_
    rw [T.apply_symm_apply, hlevel, S₀.toHomeomorph.apply_symm_apply]
  have Fε : ∀ (z : Z) (θ s : I), F ((z, ε), θ, s) = (z, ε) := fun z θ s => by
    simp only [hF]
    split_ifs
    · exact Dε z s
    · rw [Tsymmε, Dε, ← Tsymmε, T.apply_symm_apply]
  have F0 : ∀ (x : Z × I) (θ : I), F (x, θ, 0) = x := fun x θ => by
    simp only [hF]
    split_ifs
    · exact D0 x
    · rw [D0, T.apply_symm_apply]
  have boxc : Continuous box := by
    have dc : Continuous dbl :=
      continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
    exact (continuous_fst.comp continuous_fst).prodMk (Bc.comp
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          (dc.comp (continuous_snd.comp continuous_snd)))))
  set Q : Set ((Z × I) × I × I) := {p | (box (p.1, p.2.1, 1)).2.1 = ε ∨
    (box (p.1, p.2.1, 1)).2.2 = 0 ∨ (box (p.1, p.2.1, 1)).2.2 = 1} with hQ
  have inQ : ∀ p, p ∈ Q := fun p => by
    have e : dbl 1 = 1 := dbl1 1 (by norm_num)
    change (B (p.1.2, p.2.1, dbl 1)).1 = ε ∨ (B (p.1.2, p.2.1, dbl 1)).2 = 0
      ∨ (B (p.1.2, p.2.1, dbl 1)).2 = 1
    rw [e]
    exact B1 _ _
  have Gc : Continuous G := by
    have sc : Continuous sec := continuous_projIcc.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)
    have b1c : Continuous fun p : (Z × I) × I × I => box (p.1, p.2.1, 1) :=
      boxc.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk continuous_const))
    have second : Continuous fun p : (Z × I) × I × I =>
        F (((box (p.1, p.2.1, 1)).1, (box (p.1, p.2.1, 1)).2.1), (box (p.1, p.2.1, 1)).2.2,
          sec p.2.2) := by
      have xc : Continuous fun p : (Z × I) × I × I =>
          ((box (p.1, p.2.1, 1)).1, (box (p.1, p.2.1, 1)).2.1) :=
        (continuous_fst.comp b1c).prodMk (continuous_fst.comp (continuous_snd.comp b1c))
      have θc : Continuous fun p : (Z × I) × I × I => ((box (p.1, p.2.1, 1)).2.2 : ℝ) :=
        continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp b1c))
      have s2 : Continuous fun p : (Z × I) × I × I => sec p.2.2 :=
        sc.comp (continuous_snd.comp continuous_snd)
      refine continuous_if_le θc continuous_const
        (Dc.comp (xc.prodMk s2)).continuousOn
        (T.continuous.comp (Dc.comp ((T.symm.continuous.comp xc).prodMk s2))).continuousOn
        fun p hp => ?_
      have hε' : (box (p.1, p.2.1, 1)).2.1 = ε := by
        rcases inQ p with h | h | h
        · exact h
        · rw [h] at hp
          norm_num at hp
        · rw [h] at hp
          norm_num at hp
      rw [hε', Dε, Tsymmε, Dε, ← Tsymmε, T.apply_symm_apply]
    refine continuous_if_le (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
      continuous_const ((continuous_fst.comp boxc).prodMk
        (continuous_fst.comp (continuous_snd.comp boxc))).continuousOn second.continuousOn
      fun p hp => ?_
    have e1 : box (p.1, p.2.1, 1) = box p := by
      simp only [hbox]
      rw [dbl1 1 (by norm_num), dbl1 p.2.2 (le_of_eq hp.symm)]
    rw [sec0 _ (le_of_eq hp), F0, e1]
  have G0 : ∀ (x : Z × I) (θ : I), G (x, θ, 0) = x := fun x θ => by
    have h : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hG, ite_eq_left h, hbox, dbl0, B0]
  have Gside : ∀ (x : Z × I) (s : I), G (x, 1, s) = T (G (T.symm x, 0, s)) := by
    intro x s
    have b : ∀ (y : Z × I) (θ r : I), θ = 0 ∨ θ = 1 → box (y, θ, r) = (y.1, y.2, θ) :=
      fun y θ r h => by
        simp only [hbox, Bside _ _ _ h]
    simp only [hG]
    split_ifs with h
    · rw [b x 1 s (Or.inr rfl), b _ 0 s (Or.inl rfl)]
      exact (T.apply_symm_apply x).symm
    · rw [b x 1 1 (Or.inr rfl), b _ 0 1 (Or.inl rfl)]
      have a1 : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
      have a0 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
      simp only [hF, ite_eq_right a1, ite_eq_left a0, Prod.mk.eta]
  have Gε : ∀ (z : Z) (θ s : I), G ((z, ε), θ, s) = (z, ε) := fun z θ s => by
    have b : ∀ r : I, box ((z, ε), θ, r) = (z, ε, θ) := fun r => by
      simp only [hbox, Bε]
    simp only [hG]
    split_ifs
    · rw [b]
    · rw [b]
      exact Fε z θ _
  have G1 : ∀ (x : Z × I) (θ : I), ∃ z, G (x, θ, 1) = (z, ε) := by
    intro x θ
    have h : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hG, ite_eq_right h, sec1]
    set b := box (x, θ, 1) with hb
    have hq : b.2.1 = ε ∨ b.2.2 = 0 ∨ b.2.2 = 1 := inQ (x, θ, 1)
    rcases hq with h | h | h
    · rw [h]
      exact ⟨_, Fε _ _ _⟩
    · have c : (b.2.2 : ℝ) ≤ 1 / 2 := by rw [h]; norm_num
      refine ⟨b.1, ?_⟩
      simp only [hF, ite_eq_left c, D1]
    · have c : ¬ (b.2.2 : ℝ) ≤ 1 / 2 := by rw [h]; norm_num
      refine ⟨S₀.toHomeomorph (T.symm (b.1, b.2.1)).1, ?_⟩
      simp only [hF, ite_eq_right c, D1]
      exact hlevel _
  have frac : ∀ r : ℝ, r - ⌊r⌋ ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨sub_nonneg.2 (Int.floor_le r), by linarith [Int.lt_floor_add_one r]⟩
  set piece : ℤ → (Z × I) × ℝ × I → Z × I := fun n p =>
    S.pow n (G (S.pow (-n) p.1, projIcc 0 1 zero_le_one (p.2.1 - n), p.2.2)) with hpiece
  set H : (Z × I) × ℝ × I → Z × I := fun p => piece ⌊p.2.1⌋ p with hH
  have Gpow : ∀ (n : ℤ) (x : Z × I) (s : I),
      S.pow n (G (S.pow (-n) x, 1, s))
        = S.pow (n + 1) (G (S.pow (-(n + 1)) x, 0, s)) := by
    intro n x s
    have e : S.pow (-(n + 1)) x = T.symm (S.pow (-n) x) := by
      rw [show -(n + 1) = -1 + -n by ring, Shift.pow_add_apply, Shift.pow_neg_one_apply]
    rw [e, Gside, Shift.pow_add_apply, Shift.pow_one_apply]
  have pieces : ∀ (n : ℤ) (p : (Z × I) × ℝ × I), p.2.1 ∈ Icc (n : ℝ) (n + 1) →
      H p = piece n p := by
    intro n p hp
    rcases hp.2.lt_or_eq with h | h
    · have : ⌊p.2.1⌋ = n := Int.floor_eq_iff.2 ⟨hp.1, h⟩
      simp only [hH, this]
    · have f : ⌊p.2.1⌋ = n + 1 := by
        rw [h]
        exact_mod_cast Int.floor_intCast (R := ℝ) (n + 1)
      have a : projIcc (0 : ℝ) 1 zero_le_one (p.2.1 - (n + 1 : ℤ)) = 0 := by
        rw [h]
        push_cast
        rw [sub_self, projIcc_left]
        rfl
      have b : projIcc (0 : ℝ) 1 zero_le_one (p.2.1 - n) = 1 := by
        rw [h, add_sub_cancel_left, projIcc_right]
        rfl
      simp only [hH, f, hpiece, a, b]
      exact (Gpow n p.1 p.2.2).symm
  have Hc : Continuous H := by
    have lf : LocallyFinite fun n : ℤ => {p : (Z × I) × ℝ × I | p.2.1 ∈ Icc (n : ℝ) (n + 1)} := by
      intro p
      refine ⟨{q | q.2.1 ∈ Ioo (p.2.1 - 1) (p.2.1 + 1)},
        (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).mem_nhds
          ⟨sub_one_lt _, lt_add_one _⟩,
        (Set.finite_Icc (⌊p.2.1⌋ - 3) (⌊p.2.1⌋ + 3)).subset ?_⟩
      rintro n ⟨q, hq, hq'⟩
      have h1 := Int.floor_le p.2.1
      have h2 := Int.lt_floor_add_one p.2.1
      have h3 : (n : ℝ) < ⌊p.2.1⌋ + 3 := by linarith [hq.1, hq'.2]
      have h4 : (⌊p.2.1⌋ : ℝ) - 3 < n := by linarith [hq.2, hq'.1]
      have h3 : n < ⌊p.2.1⌋ + 3 := by exact_mod_cast h3
      have h4 : ⌊p.2.1⌋ - 3 < n := by exact_mod_cast h4
      exact ⟨h4.le, h3.le⟩
    refine lf.continuous ?_ (fun n => isClosed_Icc.preimage
      (continuous_fst.comp continuous_snd)) fun n => ?_
    · exact iUnion_eq_univ_iff.2 fun p => ⟨⌊p.2.1⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    have pc : Continuous (piece n) := by
      refine (S.continuous_pow n).comp (Gc.comp (((S.continuous_pow _).comp continuous_fst).prodMk
        ((continuous_projIcc.comp ((continuous_fst.comp continuous_snd).sub
          continuous_const)).prodMk (continuous_snd.comp continuous_snd))))
    exact pc.continuousOn.congr fun p hp => pieces n p hp
  have Hshift : ∀ (m : ℤ) (x : Z × I) (r : ℝ) (s : I),
      H (S.pow m x, r + m, s) = S.pow m (H (x, r, s)) := by
    intro m x r s
    have f : ⌊r + m⌋ = ⌊r⌋ + m := Int.floor_add_intCast r m
    have a : r + m - ((⌊r⌋ + m : ℤ) : ℝ) = r - ⌊r⌋ := by
      push_cast
      ring
    have b : S.pow (-(⌊r⌋ + m)) (S.pow m x) = S.pow (-⌊r⌋) x := by
      rw [← Shift.pow_add_apply]
      congr 2
      ring
    simp only [hH, f, hpiece, a, b]
    rw [add_comm, Shift.pow_add_apply]
  have H0 : ∀ (x : Z × I) (r : ℝ), H (x, r, 0) = x := fun x r => by
    simp only [hH, hpiece, G0, Shift.pow_pow_neg]
  have Hε : ∀ (z : Z) (r : ℝ) (s : I), H ((z, ε), r, s) = (z, ε) := fun z r s => by
    simp only [hH, hpiece, levelpow, Gε]
    rw [← levelpow, ← levelpow, Shift.pow_pow_neg]
  have H1 : ∀ (x : Z × I) (r : ℝ), (H (x, r, 1)).2 = ε := fun x r => by
    obtain ⟨z, hz⟩ := G1 (S.pow (-⌊r⌋) x) (projIcc 0 1 zero_le_one (r - ⌊r⌋))
    simp only [hH, hpiece, hz, levelpow]
  have ic : Continuous fun z : Z => S.proj (z, ε) :=
    S.continuous_proj.comp (continuous_id.prodMk continuous_const)
  have iwd : ∀ a b : Z, S₀.setoid a b → S.proj (a, ε) = S.proj (b, ε) := by
    intro a b h
    obtain ⟨n, hn⟩ := (show ∃ n : ℤ, S₀.pow n a = b from h)
    refine (S.proj_eq_iff).2 ⟨n, ?_⟩
    rw [levelpow, hn]
  set i : C(S₀.Space, S.Space) := ⟨Quotient.lift (s := S₀.setoid) (fun z => S.proj (z, ε)) iwd,
    continuous_quot_lift _ ic⟩ with hi
  have rwd : ∀ a b : Z × I, S.setoid a b →
      S₀.proj (H (a, lam a, 1)).1 = S₀.proj (H (b, lam b, 1)).1 := by
    intro a b h
    obtain ⟨n, hn⟩ := (show ∃ n : ℤ, S.pow n a = b from h)
    have e : H (b, lam b, 1) = S.pow n (H (a, lam a, 1)) := by
      rw [← hn, lampow, Hshift]
    have p : H (a, lam a, 1) = ((H (a, lam a, 1)).1, ε) := Prod.ext rfl (H1 _ _)
    rw [e, p, levelpow]
    exact (S₀.proj_pow n _).symm
  have lc : Continuous fun x : Z × I => (x, lam x, (1 : I)) :=
    continuous_id.prodMk (lamc.prodMk continuous_const)
  have rc : Continuous fun x => S₀.proj (H (x, lam x, 1)).1 :=
    S₀.continuous_proj.comp (continuous_fst.comp (Hc.comp lc))
  set r : C(S.Space, S₀.Space) := ⟨Quotient.lift (s := S.setoid)
    (fun x => S₀.proj (H (x, lam x, 1)).1) rwd, continuous_quot_lift _ rc⟩ with hr
  have ri : r.comp i = ContinuousMap.id _ := by
    refine ContinuousMap.ext fun q => ?_
    obtain ⟨z, rfl⟩ := S₀.surjective_proj q
    change S₀.proj (H ((z, ε), lam (z, ε), 1)).1 = S₀.proj z
    rw [Hε]
  have Kwd : ∀ (s : I) (a b : Z × I), S.setoid a b →
      S.proj (H (a, lam a, s)) = S.proj (H (b, lam b, s)) := by
    intro s a b h
    obtain ⟨n, hn⟩ := (show ∃ n : ℤ, S.pow n a = b from h)
    have e : H (b, lam b, s) = S.pow n (H (a, lam a, s)) := by
      rw [← hn, lampow, Hshift]
    rw [e]
    exact (S.proj_pow n _).symm
  set K : I × S.Space → S.Space := fun p =>
    Quotient.lift (s := S.setoid) (fun x => S.proj (H (x, lam x, p.1))) (Kwd p.1) p.2 with hK
  have Kc : Continuous K := by
    have q : IsQuotientMap (Prod.map (id : I → I) S.proj) :=
      (IsOpenQuotientMap.id.prodMap S.isOpenQuotientMap_proj).isQuotientMap
    refine q.continuous_iff.2 ?_
    change Continuous fun p : I × (Z × I) => S.proj (H (p.2, lam p.2, p.1))
    exact S.continuous_proj.comp (Hc.comp (continuous_snd.prodMk
      ((lamc.comp continuous_snd).prodMk continuous_fst)))
  have ir : (ContinuousMap.id S.Space).Homotopic (i.comp r) := by
    refine ⟨⟨⟨K, Kc⟩, fun q => ?_, fun q => ?_⟩⟩
    · obtain ⟨x, rfl⟩ := S.surjective_proj q
      change S.proj (H (x, lam x, 0)) = S.proj x
      rw [H0]
    · obtain ⟨x, rfl⟩ := S.surjective_proj q
      change S.proj (H (x, lam x, 1)) = S.proj ((H (x, lam x, 1)).1, ε)
      conv_lhs => rw [show H (x, lam x, 1) = ((H (x, lam x, 1)).1, ε) from Prod.ext rfl (H1 _ _)]
  have li : (r.comp i).Homotopic (ContinuousMap.id S₀.Space) := by
    rw [ri]
  exact ⟨⟨i, r, li, ir.symm⟩, fun _ => rfl⟩

end Novikov.EndCobordism
