module

public import Novikov.WallSurgery.Normal.Basic
public import Mathlib.Analysis.Convex.GaugeRescale

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

open Novikov.SmoothCobordism (HandleSphere)

universe u v

theorem exists_extension_lift_of_isConnectedMap {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {φ : C(X, Y)} {k m : ℕ} (hφ : IsConnectedMap k φ) (hm : m ≤ k)
    (δ : C(closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, Y)) (s : C(HandleSphere m, X))
    (G : C(HandleSphere m × I, Y)) (G0 : ∀ z, G (z, 0) = δ (sphereToBall z))
    (G1 : ∀ z, G (z, 1) = φ (s z)) :
    ∃ (h : C(closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, X))
      (H : C(closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 × I, Y)),
      (∀ z, h (sphereToBall z) = s z) ∧ (∀ x, H (x, 0) = δ x) ∧ (∀ x, H (x, 1) = φ (h x)) ∧
        ∀ z t, H (sphereToBall z, t) = G (z, t) := by
  classical
  let B := closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
  let A : Set (B × I) := {p | p.2 = 0 ∨ ‖p.1.1‖ = 1}
  have hsph : ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ = 1 → y ∈ sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    fun y hy => mem_sphere_zero_iff_norm.2 hy
  have hG : ∀ p : A, p.1.2 ≠ 0 → ‖p.1.1.1‖ = 1 := fun p hp => p.2.resolve_left hp
  let g : A → Y := fun p =>
    if hp : p.1.2 = 0 then δ p.1.1 else G (⟨p.1.1.1, hsph _ (hG p hp)⟩, p.1.2)
  have hg1 : ∀ (p : A) (hp : ‖p.1.1.1‖ = 1), g p = G (⟨p.1.1.1, hsph _ hp⟩, p.1.2) := by
    intro p hp
    by_cases h0 : p.1.2 = 0
    · have : g p = δ p.1.1 := dite_eq_left h0
      rw [this, h0, G0]
      rfl
    · exact dite_eq_right h0
  have hgc : Continuous g := by
    let S₀ : Set A := {p | p.1.2 = 0}
    let S₁ : Set A := {p | ‖p.1.1.1‖ = 1}
    have h0 : IsClosed S₀ :=
      isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
    have h1 : IsClosed S₁ := isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))) continuous_const
    have c0 : ContinuousOn g S₀ :=
      (δ.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr
        fun p hp => dite_eq_left hp
    have c1 : ContinuousOn g S₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : S₁.domRestrict g = fun p => G (⟨p.1.1.1.1, hsph _ p.2⟩, p.1.1.2) :=
        funext fun p => hg1 p.1 p.2
      rw [e]
      exact G.continuous.comp ((Continuous.subtype_mk (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))) _).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
    have hu : S₀ ∪ S₁ = univ := eq_univ_of_forall fun p => p.2
    rw [← continuousOn_univ, ← hu]
    exact c0.union_of_isClosed c1 h0 h1
  have hd : ∀ x : B, (0 : ℝ) < max (1 / 2) ‖x.1‖ := fun x =>
    lt_max_of_lt_left (by norm_num)
  have hsm : ∀ x : B, (max (1 / 2) ‖x.1‖)⁻¹ • x.1 ∈ closedBall
      (0 : EuclideanSpace ℝ (Fin m)) 1 := fun x => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hd x).le,
      inv_mul_le_one₀ (hd x)]
    exact le_max_right _ _
  let sg : B → B := fun x => ⟨(max (1 / 2) ‖x.1‖)⁻¹ • x.1, hsm x⟩
  let τ : B → I := fun x => projIcc 0 1 zero_le_one (2 * ‖x.1‖ - 1)
  have hsc : Continuous sg :=
    (((continuous_const.max (continuous_norm.comp continuous_subtype_val)).inv₀ fun x =>
      (hd x).ne').smul continuous_subtype_val).subtype_mk _
  have hτc : Continuous τ := continuous_projIcc.comp
    ((continuous_const.mul (continuous_norm.comp continuous_subtype_val)).sub continuous_const)
  have hτ0 : ∀ x : B, ‖x.1‖ ≤ 1 / 2 → τ x = 0 := fun x hx => by
    exact projIcc_of_le_left zero_le_one (by linarith)
  have hsn : ∀ x : B, 1 / 2 ≤ ‖x.1‖ → ‖(sg x).1‖ = 1 := fun x hx => by
    change ‖(max (1 / 2) ‖x.1‖)⁻¹ • x.1‖ = 1
    have h0 : ‖x.1‖ ≠ 0 := by positivity
    rw [max_eq_right hx, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  have hA : ∀ x : B, (sg x, τ x) ∈ A := fun x => by
    rcases le_total ‖x.1‖ (1 / 2) with h | h
    · exact Or.inl (hτ0 x h)
    · exact Or.inr (hsn x h)
  let δ' : C(B, Y) := ⟨fun x => g ⟨(sg x, τ x), hA x⟩,
    hgc.comp ((hsc.prodMk hτc).subtype_mk _)⟩
  have hδ' : ∀ z : HandleSphere m, δ' (sphereToBall z) = φ (s z) := by
    intro z
    have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    have hzb : ‖(sphereToBall z).1‖ = 1 := hz
    have h1 : (sg (sphereToBall z)).1 = z.1 := by
      change (max (1 / 2) ‖z.1‖)⁻¹ • z.1 = z.1
      rw [hz, max_eq_right (by norm_num : (1 : ℝ) / 2 ≤ 1), inv_one, one_smul]
    have h2 : τ (sphereToBall z) = 1 := by
      change projIcc (0 : ℝ) 1 zero_le_one (2 * ‖z.1‖ - 1) = 1
      rw [hz]
      exact projIcc_of_right_le zero_le_one (by norm_num)
    have h3 : δ' (sphereToBall z) = g ⟨(sphereToBall z, 1), Or.inr hzb⟩ :=
      congrArg g (Subtype.ext (Prod.ext (Subtype.ext h1) h2))
    rw [h3]
    exact (hg1 ⟨(sphereToBall z, 1), Or.inr hzb⟩ hzb).trans (G1 z)
  obtain ⟨h, hs, ⟨K⟩⟩ := hφ m hm ⟨s, δ', hδ'⟩
  have hhs : ∀ z, h (sphereToBall z) = s z := hs
  let a : I → ℝ := fun t => (1 + (t : ℝ)) / 2
  have ha : ∀ (t : I) (x : B), a t • x.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    intro t x
    have h0 := t.2.1
    have h1 := t.2.2
    have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simp only [a]; linarith)).trans hx
  let y : B × I → B := fun p => ⟨a p.2 • p.1.1, ha p.2 p.1⟩
  have hyc : Continuous y := (((continuous_const.add (continuous_subtype_val.comp
    continuous_snd)).div_const 2).smul (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  let b : B × I → ℝ := fun p =>
    if ‖p.1.1‖ < 1 then max 0 (((p.2 : ℝ) - ‖p.1.1‖) / (1 - ‖p.1.1‖)) else 0
  let c : B × I → I := fun p => unitInterval.symm (projIcc 0 1 zero_le_one (b p))
  let H : B × I → Y := fun p => K (c p, y p)
  have hball : ∀ x : B, ‖x.1‖ ≤ 1 := fun x => mem_closedBall_zero_iff.1 x.2
  have hbc : ∀ p : B × I, ¬(‖p.1.1‖ = 1 ∧ p.2 = 1) → ContinuousAt b p := by
    intro p hp
    have hn : Continuous fun q : B × I => ‖q.1.1‖ :=
      continuous_norm.comp (continuous_subtype_val.comp continuous_fst)
    have ht : Continuous fun q : B × I => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    rcases (hball p.1).lt_or_eq with h1 | h1
    · have e : b =ᶠ[𝓝 p] fun q => max 0 (((q.2 : ℝ) - ‖q.1.1‖) / (1 - ‖q.1.1‖)) := by
        filter_upwards [(isOpen_lt hn continuous_const).mem_nhds h1] with q hq
        exact ite_eq_left hq
      refine ContinuousAt.congr ?_ e.symm
      exact continuousAt_const.max (((ht.continuousAt).sub hn.continuousAt).div
        (continuousAt_const.sub hn.continuousAt) (by linarith))
    · have h2 : (p.2 : ℝ) < 1 := lt_of_le_of_ne p.2.2.2 fun h => hp ⟨h1, Subtype.ext h⟩
      have e : b =ᶠ[𝓝 p] fun _ => 0 := by
        have h3 : (p.2 : ℝ) < ‖p.1.1‖ := by rw [h1]; exact h2
        filter_upwards [(isOpen_lt ht hn).mem_nhds h3] with q hq
        by_cases hq1 : ‖q.1.1‖ < 1
        · have e1 : b q = max 0 (((q.2 : ℝ) - ‖q.1.1‖) / (1 - ‖q.1.1‖)) := ite_eq_left hq1
          rw [e1, max_eq_left]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        · exact ite_eq_right hq1
      exact ContinuousAt.congr continuousAt_const e.symm
  have hrel : ∀ (z : HandleSphere m) (t : I), K (t, sphereToBall z) = φ (s z) := fun z t => by
    have := K.eq_fst t (mem_range_self z)
    rw [this]
    change φ (h (sphereToBall z)) = _
    rw [hhs]
  have hHc : Continuous H := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : ‖p.1.1‖ = 1 ∧ p.2 = 1
    · let z : HandleSphere m := ⟨p.1.1, hsph _ hp.1⟩
      have hy : y p = sphereToBall z := by
        refine Subtype.ext ?_
        change ((1 + (p.2 : ℝ)) / 2) • p.1.1 = p.1.1
        rw [hp.2, Set.Icc.coe_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_smul]
      have hv : H p = φ (s z) := by
        change K (c p, y p) = _
        rw [hy, hrel]
      intro O hO
      rw [hv] at hO
      obtain ⟨O', hO'O, hO', hzO⟩ := mem_nhds_iff.1 hO
      let W : Set B := {x | ∀ t : I, K (t, x) ∈ O'}
      have hW : IsOpen W := by
        have hc : IsClosed (Prod.snd '' (K ⁻¹' O'ᶜ)) :=
          isClosedMap_snd_of_compactSpace _ (hO'.isClosed_compl.preimage K.continuous)
        have e : W = (Prod.snd '' (K ⁻¹' O'ᶜ))ᶜ := by
          ext x
          constructor
          · rintro hx ⟨⟨t, x'⟩, h1, rfl⟩
            exact h1 (hx t)
          · intro hx t
            by_contra h1
            exact hx ⟨(t, x), h1, rfl⟩
        rw [e]
        exact hc.isOpen_compl
      have hzW : sphereToBall z ∈ W := fun t => by
        rw [hrel]
        exact hzO
      have : y ⁻¹' W ∈ 𝓝 p := hyc.continuousAt.preimage_mem_nhds (by
        rw [hy]
        exact hW.mem_nhds hzW)
      exact Filter.mem_map.2 (Filter.mem_of_superset this fun q hq => hO'O (hq (c q)))
    · have hc : ContinuousAt c p :=
        unitInterval.continuous_symm.continuousAt.comp
          (continuous_projIcc.continuousAt.comp (hbc p hp))
      exact K.continuous.continuousAt.comp (hc.prodMk hyc.continuousAt)
  have hg2 : ∀ (x : B) (w : B) (t : I) (hw : (w, t) ∈ A), sg x = w → τ x = t →
      δ' x = g ⟨(w, t), hw⟩ := by
    intro x w t hw h1 h2
    change g ⟨(sg x, τ x), hA x⟩ = _
    exact congrArg g (Subtype.ext (Prod.ext h1 h2))
  refine ⟨h, ⟨H, hHc⟩, hhs, fun x => ?_, fun x => ?_, fun z t => ?_⟩
  · have hb0 : b (x, 0) = 0 := by
      by_cases hx : ‖x.1‖ < 1
      · have e1 : b (x, 0) = max 0 ((((0 : I) : ℝ) - ‖x.1‖) / (1 - ‖x.1‖)) := ite_eq_left hx
        rw [e1, max_eq_left]
        rw [Set.Icc.coe_zero, zero_sub]
        exact div_nonpos_of_nonpos_of_nonneg (by simp) (by linarith)
      · exact ite_eq_right hx
    have hc1 : c (x, 0) = 1 := by
      change unitInterval.symm (projIcc 0 1 zero_le_one (b (x, 0))) = 1
      rw [hb0, projIcc_left]
      exact unitInterval.symm_zero
    change K (c (x, 0), y (x, 0)) = δ x
    rw [hc1, K.apply_one]
    have hy0 : (y (x, 0)).1 = (1 / 2 : ℝ) • x.1 := by
      change ((1 + ((0 : I) : ℝ)) / 2) • x.1 = _
      rw [Set.Icc.coe_zero, add_zero]
    have hn : ‖(y (x, 0)).1‖ ≤ 1 / 2 := by
      rw [hy0, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have := hball x
      linarith
    have hsgx : sg (y (x, 0)) = x := by
      refine Subtype.ext ?_
      change (max (1 / 2) ‖(y (x, 0)).1‖)⁻¹ • (y (x, 0)).1 = x.1
      rw [max_eq_left hn, hy0, smul_smul]
      norm_num
    rw [hg2 (y (x, 0)) x 0 (Or.inl rfl) hsgx (hτ0 _ hn)]
    exact dite_eq_left rfl
  · have hy1 : y (x, 1) = x := by
      refine Subtype.ext ?_
      change ((1 + ((1 : I) : ℝ)) / 2) • x.1 = x.1
      rw [Set.Icc.coe_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_smul]
    change K (c (x, 1), y (x, 1)) = φ (h x)
    rcases (hball x).lt_or_eq with hx | hx
    · have hb1 : b (x, 1) = 1 := by
        have e1 : b (x, 1) = max 0 ((((1 : I) : ℝ) - ‖x.1‖) / (1 - ‖x.1‖)) := ite_eq_left hx
        rw [e1, Set.Icc.coe_one, div_self (by linarith), max_eq_right zero_le_one]
      have hc0 : c (x, 1) = 0 := by
        change unitInterval.symm (projIcc 0 1 zero_le_one (b (x, 1))) = 0
        rw [hb1, projIcc_right]
        exact unitInterval.symm_one
      rw [hy1, hc0, K.apply_zero]
      rfl
    · let z : HandleSphere m := ⟨x.1, hsph _ hx⟩
      have hz : x = sphereToBall z := rfl
      rw [hy1, hz, hrel, hhs]
  · have hz : ‖(sphereToBall z).1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    have hb0 : b (sphereToBall z, t) = 0 := ite_eq_right (by rw [hz]; exact lt_irrefl _)
    have hc1 : c (sphereToBall z, t) = 1 := by
      change unitInterval.symm (projIcc 0 1 zero_le_one (b (sphereToBall z, t))) = 1
      rw [hb0, projIcc_left]
      exact unitInterval.symm_zero
    change K (c (sphereToBall z, t), y (sphereToBall z, t)) = G (z, t)
    rw [hc1, K.apply_one]
    have h0 := t.2.1
    have hn : ‖(y (sphereToBall z, t)).1‖ = (1 + (t : ℝ)) / 2 := by
      change ‖a t • (sphereToBall z).1‖ = _
      rw [norm_smul, hz, mul_one, Real.norm_of_nonneg (by positivity)]
    have hsgx : sg (y (sphereToBall z, t)) = sphereToBall z := by
      refine Subtype.ext ?_
      change (max (1 / 2) ‖(y (sphereToBall z, t)).1‖)⁻¹ • (a t • (sphereToBall z).1) = _
      rw [hn, max_eq_right (by linarith), smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hτx : τ (y (sphereToBall z, t)) = t := by
      change projIcc (0 : ℝ) 1 zero_le_one (2 * ‖(y (sphereToBall z, t)).1‖ - 1) = t
      rw [hn, show 2 * ((1 + (t : ℝ)) / 2) - 1 = t by ring]
      exact projIcc_val zero_le_one t
    rw [hg2 (y (sphereToBall z, t)) (sphereToBall z) t (Or.inr hz) hsgx hτx]
    exact hg1 ⟨(sphereToBall z, t), Or.inr hz⟩ hz

theorem exists_cube_ball_homeomorph (m : ℕ) :
    ∃ e : (Fin m → I) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
      ∀ x, ‖(e x).1‖ = 1 ↔ ∃ i, x i = 0 ∨ x i = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ∀ y : EuclideanSpace ℝ (Fin 0), y = 0 := fun y => Subsingleton.elim _ _
    let e : (Fin 0 → I) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 :=
      { toFun := fun _ => ⟨0, mem_closedBall_self zero_le_one⟩
        invFun := fun _ i => i.elim0
        left_inv := fun _ => funext fun i => i.elim0
        right_inv := fun y => Subtype.ext (h0 _).symm
        continuous_toFun := continuous_const
        continuous_invFun := continuous_pi fun i => i.elim0 }
    refine ⟨e, fun x => ⟨fun h => ?_, fun ⟨i, _⟩ => i.elim0⟩⟩
    rw [h0 (e x).1, norm_zero] at h
    exact absurd h zero_ne_one
  · let E := EuclideanSpace ℝ (Fin m)
    let q : E ≃ₜ (Fin m → ℝ) := (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph
    let S : Set E := q ⁻¹' Set.pi univ fun _ => Icc (-1 : ℝ) 1
    have hmem : ∀ v : E, v ∈ S ↔ ∀ i, v i ∈ Icc (-1 : ℝ) 1 := fun v =>
      ⟨fun h i => h i (mem_univ _), fun h i _ => h i⟩
    have hconv : Convex ℝ S := (convex_pi fun _ _ => convex_Icc _ _).linear_preimage
      (EuclideanSpace.equiv (Fin m) ℝ).toLinearMap
    have hclosed : IsClosed S := (isClosed_set_pi fun _ _ => isClosed_Icc).preimage q.continuous
    have hint : interior S = q ⁻¹' Set.pi univ fun _ => Ioo (-1 : ℝ) 1 := by
      change interior (q ⁻¹' _) = _
      rw [← q.preimage_interior, interior_pi_set finite_univ]
      simp only [interior_Icc]
    have hne : (interior S).Nonempty := by
      refine ⟨0, ?_⟩
      rw [hint]
      intro i _
      change (0 : ℝ) ∈ Ioo (-1 : ℝ) 1
      exact ⟨by norm_num, by norm_num⟩
    have hb : Bornology.IsBounded S := by
      have hc : IsCompact S := q.isCompact_preimage.2 (isCompact_univ_pi fun _ => isCompact_Icc)
      exact hc.isBounded
    obtain ⟨h, _, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      hconv hne hb
    rw [hclosed.closure_eq] at hcl
    have htwo : ∀ t : I, 2 * (t : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 := fun t =>
      ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    let c : (Fin m → I) ≃ₜ S :=
      { toFun := fun x => ⟨q.symm fun i => 2 * (x i : ℝ) - 1, (hmem _).2 fun i => htwo (x i)⟩
        invFun := fun v i => projIcc 0 1 zero_le_one ((v.1 i + 1) / 2)
        left_inv := fun x => funext fun i => by
          change projIcc (0 : ℝ) 1 zero_le_one (((2 * (x i : ℝ) - 1) + 1) / 2) = x i
          rw [show ((2 * (x i : ℝ) - 1) + 1) / 2 = x i by ring]
          exact projIcc_val zero_le_one (x i)
        right_inv := fun v => by
          refine Subtype.ext (PiLp.ext fun i => ?_)
          have hv := (hmem _).1 v.2 i
          have h1 : (v.1 i + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
            ⟨by linarith [hv.1], by linarith [hv.2]⟩
          change 2 * (projIcc (0 : ℝ) 1 zero_le_one ((v.1 i + 1) / 2) : ℝ) - 1 = v.1 i
          rw [projIcc_of_mem zero_le_one h1]
          change 2 * ((v.1 i + 1) / 2) - 1 = v.1 i
          ring
        continuous_toFun := (q.symm.continuous.comp (continuous_pi fun i =>
          (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
            continuous_const)).subtype_mk _
        continuous_invFun := continuous_pi fun i => continuous_projIcc.comp
          ((((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).add
            continuous_const).div_const 2) }
    let e : (Fin m → I) ≃ₜ closedBall (0 : E) 1 :=
      c.trans ((h.image S).trans (Homeomorph.setCongr hcl))
    refine ⟨e, fun x => ?_⟩
    have hx : (e x).1 = h (c x).1 := rfl
    rw [hx, ← mem_sphere_zero_iff_norm, ← hfr, h.injective.mem_set_image,
      hclosed.frontier_eq, mem_sdiff, and_iff_right (c x).2, hint]
    have hcoord : ∀ i, q (c x).1 i = 2 * (x i : ℝ) - 1 := fun i => rfl
    constructor
    · intro hn
      by_contra hall
      push Not at hall
      refine hn fun i _ => ?_
      rw [hcoord]
      have h0 : (0 : ℝ) < x i := lt_of_le_of_ne (x i).2.1 fun h => (hall i).1 (Subtype.ext h.symm)
      have h1 : (x i : ℝ) < 1 := lt_of_le_of_ne (x i).2.2 fun h => (hall i).2 (Subtype.ext h)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨i, hi⟩ hn
      have h1 := hn i (mem_univ _)
      rw [hcoord] at h1
      rcases hi with hi | hi <;> rw [hi] at h1 <;> norm_num at h1

theorem exists_continuousMap_union {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {s t : Set α} (hs : IsClosed s) (ht : IsClosed t) (f : C(s, β)) (g : C(t, β))
    (h : ∀ x (hx : x ∈ s) (hx' : x ∈ t), f ⟨x, hx⟩ = g ⟨x, hx'⟩) :
    ∃ F : C(↥(s ∪ t), β), (∀ x (hx : x ∈ s), F ⟨x, Or.inl hx⟩ = f ⟨x, hx⟩) ∧
      ∀ x (hx : x ∈ t), F ⟨x, Or.inr hx⟩ = g ⟨x, hx⟩ := by
  classical
  let F : ↥(s ∪ t) → β := fun x =>
    if hx : x.1 ∈ s then f ⟨x.1, hx⟩ else g ⟨x.1, x.2.resolve_left hx⟩
  have h1 : ∀ x (hx : x ∈ s), F ⟨x, Or.inl hx⟩ = f ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  have h2 : ∀ x (hx : x ∈ t), F ⟨x, Or.inr hx⟩ = g ⟨x, hx⟩ := fun x hx => by
    by_cases hx' : x ∈ s
    · exact (h1 x hx').trans (h x hx' hx)
    · exact dite_eq_right hx'
  have hF : Continuous F := by
    let S : Set ↥(s ∪ t) := Subtype.val ⁻¹' s
    let T : Set ↥(s ∪ t) := Subtype.val ⁻¹' t
    have c1 : ContinuousOn F S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : S.domRestrict F = fun p => f ⟨p.1.1, p.2⟩ := funext fun p => h1 p.1.1 p.2
      rw [e]
      exact f.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have c2 : ContinuousOn F T := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : T.domRestrict F = fun p => g ⟨p.1.1, p.2⟩ := funext fun p => h2 p.1.1 p.2
      rw [e]
      exact g.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have hu : S ∪ T = univ := eq_univ_of_forall fun p => p.2
    rw [← continuousOn_univ, ← hu]
    exact c1.union_of_isClosed c2 (hs.preimage continuous_subtype_val)
      (ht.preimage continuous_subtype_val)
  exact ⟨⟨F, hF⟩, h1, h2⟩

section Cells

variable {q n : ℕ}

def cubeCell (c : Fin q → Fin (2 * n + 1)) : Set (Fin q → I) :=
  {x | ∀ i, (((c i : ℕ) / 2 : ℕ) : ℝ) / n ≤ x i ∧ (x i : ℝ) ≤ ((((c i : ℕ) + 1) / 2 : ℕ) : ℝ) / n}

def cellDim (c : Fin q → Fin (2 * n + 1)) : ℕ :=
  (Finset.univ.filter fun i => (c i : ℕ) % 2 = 1).card

def CellFace (d c : Fin q → Fin (2 * n + 1)) : Prop :=
  ∀ i, d i = c i ∨ ((c i : ℕ) % 2 = 1 ∧ ((d i : ℕ) + 1 = c i ∨ (d i : ℕ) = c i + 1))

theorem isClosed_cubeCell (c : Fin q → Fin (2 * n + 1)) : IsClosed (cubeCell c) := by
  have e : cubeCell c = ⋂ i, {x : Fin q → I | (((c i : ℕ) / 2 : ℕ) : ℝ) / n ≤ x i} ∩
      {x | (x i : ℝ) ≤ ((((c i : ℕ) + 1) / 2 : ℕ) : ℝ) / n} := by
    ext x
    simp [cubeCell]
  rw [e]
  refine isClosed_iInter fun i => IsClosed.inter ?_ ?_
  · exact isClosed_le continuous_const (continuous_subtype_val.comp (continuous_apply i))
  · exact isClosed_le (continuous_subtype_val.comp (continuous_apply i)) continuous_const

theorem cellFace_le (d c : Fin q → Fin (2 * n + 1)) (h : CellFace d c) (i : Fin q)
    (hd : (d i : ℕ) % 2 = 1) : (c i : ℕ) % 2 = 1 ∧ d i = c i := by
  rcases h i with h | ⟨h1, h2⟩
  · exact ⟨h ▸ hd, h⟩
  · omega

theorem cellDim_lt_of_cellFace {d c : Fin q → Fin (2 * n + 1)} (h : CellFace d c) (hne : d ≠ c) :
    cellDim d < cellDim c := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hci : (c i : ℕ) % 2 = 1 := ((h i).resolve_left hi).1
  have hdi : ¬(d i : ℕ) % 2 = 1 := fun hd => hi (cellFace_le d c h i hd).2
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, (cellFace_le d c h k hk.2).1⟩
  · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ i, hci⟩)
    exact hdi (Finset.mem_filter.1 this).2

theorem cubeCell_subset_of_cellFace {d c : Fin q → Fin (2 * n + 1)} (h : CellFace d c) :
    cubeCell d ⊆ cubeCell c := by
  intro x hx i
  have key : ((c i : ℕ) / 2 : ℕ) ≤ ((d i : ℕ) / 2 : ℕ) ∧
      (((d i : ℕ) + 1) / 2 : ℕ) ≤ (((c i : ℕ) + 1) / 2 : ℕ) := by
    rcases h i with h | ⟨h1, h2 | h2⟩
    · rw [h]
      exact ⟨le_rfl, le_rfl⟩
    · omega
    · omega
  refine ⟨le_trans ?_ (hx i).1, (hx i).2.trans ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast key.1) (Nat.cast_nonneg _)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast key.2) (Nat.cast_nonneg _)

theorem exists_common_face (hn : 0 < n) {c c' : Fin q → Fin (2 * n + 1)} {x : Fin q → I}
    (hx : x ∈ cubeCell c) (hx' : x ∈ cubeCell c') :
    ∃ d, CellFace d c ∧ CellFace d c' ∧ x ∈ cubeCell d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ i, ∃ e : Fin (2 * n + 1),
      (e = c i ∨ ((c i : ℕ) % 2 = 1 ∧ ((e : ℕ) + 1 = c i ∨ (e : ℕ) = c i + 1))) ∧
      (e = c' i ∨ ((c' i : ℕ) % 2 = 1 ∧ ((e : ℕ) + 1 = c' i ∨ (e : ℕ) = c' i + 1))) ∧
      (((e : ℕ) / 2 : ℕ) : ℝ) / n ≤ x i ∧ (x i : ℝ) ≤ ((((e : ℕ) + 1) / 2 : ℕ) : ℝ) / n := by
    intro i
    by_cases h : c i = c' i
    · exact ⟨c i, Or.inl rfl, Or.inl h, hx i⟩
    have h1 : ((c i : ℕ) / 2 : ℕ) ≤ (((c' i : ℕ) + 1) / 2 : ℕ) := by
      have := (hx i).1.trans (hx' i).2
      rw [div_le_div_iff_of_pos_right hn'] at this
      exact_mod_cast this
    have h2 : ((c' i : ℕ) / 2 : ℕ) ≤ (((c i : ℕ) + 1) / 2 : ℕ) := by
      have := (hx' i).1.trans (hx i).2
      rw [div_le_div_iff_of_pos_right hn'] at this
      exact_mod_cast this
    have hne : (c i : ℕ) ≠ c' i := fun e => h (Fin.ext e)
    by_cases h3 : (c' i : ℕ) % 2 = 0
    · refine ⟨c' i, Or.inr ⟨by omega, by omega⟩, Or.inl rfl, hx' i⟩
    by_cases h4 : (c i : ℕ) % 2 = 0
    · refine ⟨c i, Or.inl rfl, Or.inr ⟨by omega, by omega⟩, hx i⟩
    have hb : ((c i : ℕ) + c' i) / 2 < 2 * n + 1 := by
      have := (c i).2
      have := (c' i).2
      omega
    refine ⟨⟨((c i : ℕ) + c' i) / 2, hb⟩, Or.inr ⟨by omega, ?_⟩, Or.inr ⟨by omega, ?_⟩, ?_⟩
    · change ((c i : ℕ) + c' i) / 2 + 1 = c i ∨ ((c i : ℕ) + c' i) / 2 = c i + 1
      omega
    · change ((c i : ℕ) + c' i) / 2 + 1 = c' i ∨ ((c i : ℕ) + c' i) / 2 = c' i + 1
      omega
    change (((((c i : ℕ) + c' i) / 2) / 2 : ℕ) : ℝ) / n ≤ x i ∧
      (x i : ℝ) ≤ (((((c i : ℕ) + c' i) / 2 + 1) / 2 : ℕ) : ℝ) / n
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have e1 : (((c i : ℕ) + c' i) / 2) / 2 = (c' i : ℕ) / 2 := by omega
      have e2 : (((c i : ℕ) + c' i) / 2 + 1) / 2 = ((c i : ℕ) + 1) / 2 := by omega
      rw [e1, e2]
      exact ⟨(hx' i).1, (hx i).2⟩
    · have e1 : (((c i : ℕ) + c' i) / 2) / 2 = (c i : ℕ) / 2 := by omega
      have e2 : (((c i : ℕ) + c' i) / 2 + 1) / 2 = ((c' i : ℕ) + 1) / 2 := by omega
      rw [e1, e2]
      exact ⟨(hx i).1, (hx' i).2⟩
  choose d h1 h2 h3 using key
  exact ⟨d, h1, h2, h3⟩

theorem exists_mem_cubeCell (hn : 0 < n) (x : Fin q → I) :
    ∃ c : Fin q → Fin (2 * n + 1), x ∈ cubeCell c := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ i, ∃ e : Fin (2 * n + 1),
      (((e : ℕ) / 2 : ℕ) : ℝ) / n ≤ x i ∧ (x i : ℝ) ≤ ((((e : ℕ) + 1) / 2 : ℕ) : ℝ) / n := by
    intro i
    have h0 : (0 : ℝ) ≤ x i * n := mul_nonneg (x i).2.1 hn'.le
    have h1 : (x i : ℝ) * n ≤ n := mul_le_of_le_one_left hn'.le (x i).2.2
    set k := ⌊(x i : ℝ) * n⌋₊ with hk
    have hk1 : (k : ℝ) ≤ x i * n := Nat.floor_le h0
    have hk2 : (x i : ℝ) * n < k + 1 := Nat.lt_floor_add_one _
    have hkn : k ≤ n := by exact_mod_cast hk1.trans h1
    rcases hk1.lt_or_eq with h | h
    · have hlt : k < n := by
        have : (k : ℝ) < n := h.trans_le h1
        exact_mod_cast this
      refine ⟨⟨2 * k + 1, by omega⟩, ?_⟩
      have e1 : (2 * k + 1) / 2 = k := by omega
      have e2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      change ((((2 * k + 1) / 2 : ℕ) : ℝ) / n ≤ x i) ∧
        (x i : ℝ) ≤ (((2 * k + 1 + 1) / 2 : ℕ) : ℝ) / n
      rw [e1, e2, div_le_iff₀ hn', le_div_iff₀ hn', Nat.cast_add, Nat.cast_one]
      exact ⟨hk1, hk2.le⟩
    · refine ⟨⟨2 * k, by omega⟩, ?_⟩
      have e1 : (2 * k) / 2 = k := by omega
      have e2 : (2 * k + 1) / 2 = k := by omega
      change ((((2 * k) / 2 : ℕ) : ℝ) / n ≤ x i) ∧ (x i : ℝ) ≤ (((2 * k + 1) / 2 : ℕ) : ℝ) / n
      rw [e1, e2, div_le_iff₀ hn', le_div_iff₀ hn']
      exact ⟨h.le, h.ge⟩
  choose c hc using key
  exact ⟨c, hc⟩

theorem exists_cell_parametrization (hn : 0 < n) (c : Fin q → Fin (2 * n + 1)) :
    ∃ P : (Fin (cellDim c) → I) ≃ₜ cubeCell c,
      ∀ y, (∃ j, y j = 0 ∨ y j = 1) ↔ ∃ d, CellFace d c ∧ d ≠ c ∧ (P y).1 ∈ cubeCell d := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set S := Finset.univ.filter fun i => (c i : ℕ) % 2 = 1 with hS
  have hodd : ∀ i, i ∈ S ↔ (c i : ℕ) % 2 = 1 := fun i => by simp [hS]
  let e : Fin (cellDim c) ≃ S := S.equivFin.symm
  let lo : Fin q → ℝ := fun i => (((c i : ℕ) / 2 : ℕ) : ℝ) / n
  let hi : Fin q → ℝ := fun i => ((((c i : ℕ) + 1) / 2 : ℕ) : ℝ) / n
  have hlo0 : ∀ i, 0 ≤ lo i := fun i => div_nonneg (Nat.cast_nonneg _) hn'.le
  have hhi1 : ∀ i, hi i ≤ 1 := fun i => by
    have h1 : ((c i : ℕ) + 1) / 2 ≤ n := by
      have := (c i).2
      omega
    rw [div_le_one hn']
    exact_mod_cast h1
  have hwidth : ∀ i, i ∈ S → hi i = lo i + 1 / n := fun i h => by
    have h1 := (hodd i).1 h
    have e1 : ((c i : ℕ) + 1) / 2 = (c i : ℕ) / 2 + 1 := by omega
    change (((((c i : ℕ) + 1) / 2 : ℕ)) : ℝ) / n = _
    rw [e1, Nat.cast_add, Nat.cast_one, add_div]
  have hpoint : ∀ i, i ∉ S → hi i = lo i := fun i h => by
    have h1 : (c i : ℕ) % 2 ≠ 1 := fun h' => h ((hodd i).2 h')
    have e1 : ((c i : ℕ) + 1) / 2 = (c i : ℕ) / 2 := by omega
    change (((((c i : ℕ) + 1) / 2 : ℕ)) : ℝ) / n = _
    rw [e1]
  let F : (Fin (cellDim c) → I) → Fin q → ℝ := fun y i =>
    if h : i ∈ S then lo i + (y (e.symm ⟨i, h⟩) : ℝ) / n else lo i
  have hFmem : ∀ y i, lo i ≤ F y i ∧ F y i ≤ hi i := by
    intro y i
    by_cases h : i ∈ S
    · have hF : F y i = lo i + (y (e.symm ⟨i, h⟩) : ℝ) / n := dite_eq_left h
      have h0 := (y (e.symm ⟨i, h⟩)).2.1
      have h1 := (y (e.symm ⟨i, h⟩)).2.2
      rw [hF, hwidth i h]
      exact ⟨le_add_of_nonneg_right (div_nonneg h0 hn'.le),
        add_le_add le_rfl (div_le_div_of_nonneg_right h1 hn'.le)⟩
    · have hF : F y i = lo i := dite_eq_right h
      rw [hF, hpoint i h]
      exact ⟨le_rfl, le_rfl⟩
  have hFI : ∀ y i, F y i ∈ Icc (0 : ℝ) 1 := fun y i =>
    ⟨(hlo0 i).trans (hFmem y i).1, (hFmem y i).2.trans (hhi1 i)⟩
  let P : (Fin (cellDim c) → I) → cubeCell c := fun y =>
    ⟨fun i => ⟨F y i, hFI y i⟩, fun i => hFmem y i⟩
  have hPc : Continuous P := by
    refine (continuous_pi fun i => Continuous.subtype_mk ?_ _).subtype_mk _
    by_cases h : i ∈ S
    · have e1 : (fun y => F y i) = fun y => lo i + (y (e.symm ⟨i, h⟩) : ℝ) / n :=
        funext fun y => dite_eq_left h
      rw [e1]
      exact continuous_const.add ((continuous_subtype_val.comp (continuous_apply _)).div_const _)
    · have e1 : (fun y => F y i) = fun _ => lo i := funext fun y => dite_eq_right h
      rw [e1]
      exact continuous_const
  have hcoord : ∀ y j, F y (e j).1 = lo (e j).1 + (y j : ℝ) / n := by
    intro y j
    have h : (e j).1 ∈ S := (e j).2
    have hF : F y (e j).1 = lo (e j).1 + (y (e.symm ⟨(e j).1, h⟩) : ℝ) / n := dite_eq_left h
    rw [hF, show (⟨(e j).1, h⟩ : S) = e j from rfl, e.symm_apply_apply]
  have hinj : Injective P := by
    intro y y' h
    funext j
    have h1 := congrArg (fun z : cubeCell c => (z.1 (e j).1 : ℝ)) h
    change F y (e j).1 = F y' (e j).1 at h1
    rw [hcoord, hcoord, add_right_inj, div_left_inj' hn'.ne'] at h1
    exact Subtype.ext h1
  have hsurj : Surjective P := by
    intro x
    have h1 : ∀ j, ((x.1 (e j).1 : ℝ) - lo (e j).1) * n ∈ Icc (0 : ℝ) 1 := by
      intro j
      have h2 : lo (e j).1 ≤ (x.1 (e j).1 : ℝ) := (x.2 (e j).1).1
      have h3 : (x.1 (e j).1 : ℝ) ≤ hi (e j).1 := (x.2 (e j).1).2
      rw [hwidth _ (e j).2] at h3
      refine ⟨mul_nonneg (by linarith) hn'.le, ?_⟩
      rw [← le_div_iff₀ hn']
      linarith
    refine ⟨fun j => (⟨_, h1 j⟩ : I), Subtype.ext (funext fun i => Subtype.ext ?_)⟩
    change F (fun j => (⟨_, h1 j⟩ : I)) i = (x.1 i : ℝ)
    by_cases h : i ∈ S
    · have hF : F (fun j => (⟨_, h1 j⟩ : I)) i = lo i +
          (((x.1 (e (e.symm ⟨i, h⟩)).1 : ℝ) - lo (e (e.symm ⟨i, h⟩)).1) * n) / n := dite_eq_left h
      rw [hF, e.apply_symm_apply, mul_div_assoc, div_self hn'.ne', mul_one, add_sub_cancel]
    · have hF : F (fun j => (⟨_, h1 j⟩ : I)) i = lo i := dite_eq_right h
      have h2 : lo i ≤ (x.1 i : ℝ) := (x.2 i).1
      have h3 : (x.1 i : ℝ) ≤ hi i := (x.2 i).2
      rw [hpoint i h] at h3
      rw [hF]
      exact le_antisymm h2 h3
  let Ph : (Fin (cellDim c) → I) ≃ₜ cubeCell c :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P ⟨hinj, hsurj⟩) hPc
  have hPh : ∀ y, Ph y = P y := fun y => rfl
  refine ⟨Ph, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨j, hj⟩
    set i := (e j).1 with hi'
    have hiS : i ∈ S := (e j).2
    have hci := (hodd i).1 hiS
    have hci2 : (c i : ℕ) < 2 * n + 1 := (c i).2
    have hx : (((P y).1 i : I) : ℝ) = lo i + (y j : ℝ) / n := hcoord y j
    have hmk : ∀ v : Fin (2 * n + 1), v ≠ c i →
        ((v : ℕ) + 1 = c i ∨ (v : ℕ) = c i + 1) →
        (((v : ℕ) / 2 : ℕ) : ℝ) / n ≤ lo i + (y j : ℝ) / n →
        lo i + (y j : ℝ) / n ≤ ((((v : ℕ) + 1) / 2 : ℕ) : ℝ) / n →
        ∃ d, CellFace d c ∧ d ≠ c ∧ (Ph y).1 ∈ cubeCell d := by
      intro v hv hadj h1 h2
      refine ⟨Function.update c i v, fun k => ?_, fun h => hv ?_, fun k => ?_⟩
      · by_cases hk : k = i
        · subst hk
          rw [Function.update_self]
          exact Or.inr ⟨hci, hadj⟩
        · exact Or.inl (Function.update_of_ne hk _ _)
      · have := congrFun h i
        rwa [Function.update_self] at this
      · rw [hPh]
        by_cases hk : k = i
        · rw [hk, Function.update_self, hx]
          exact ⟨h1, h2⟩
        · rw [Function.update_of_ne hk]
          exact (P y).2 k
    rcases hj with hj | hj
    · have hv : (c i : ℕ) - 1 < 2 * n + 1 := by omega
      refine hmk ⟨(c i : ℕ) - 1, hv⟩ (fun h => ?_) (Or.inl (by change (c i : ℕ) - 1 + 1 = c i; omega))
        ?_ ?_
      · have := congrArg Fin.val h
        change (c i : ℕ) - 1 = c i at this
        omega
      · change ((((c i : ℕ) - 1) / 2 : ℕ) : ℝ) / n ≤ _
        have e1 : ((c i : ℕ) - 1) / 2 = (c i : ℕ) / 2 := by omega
        rw [e1, hj, Set.Icc.coe_zero, zero_div, add_zero]
      · change _ ≤ ((((c i : ℕ) - 1 + 1) / 2 : ℕ) : ℝ) / n
        have e1 : ((c i : ℕ) - 1 + 1) / 2 = (c i : ℕ) / 2 := by omega
        rw [e1, hj, Set.Icc.coe_zero, zero_div, add_zero]
    · have hv : (c i : ℕ) + 1 < 2 * n + 1 := by omega
      have hw := hwidth i hiS
      refine hmk ⟨(c i : ℕ) + 1, hv⟩ (fun h => ?_) (Or.inr rfl) ?_ ?_
      · have := congrArg Fin.val h
        change (c i : ℕ) + 1 = c i at this
        omega
      · change ((((c i : ℕ) + 1) / 2 : ℕ) : ℝ) / n ≤ _
        rw [hj, Set.Icc.coe_one]
        exact hw.le
      · change _ ≤ ((((c i : ℕ) + 1 + 1) / 2 : ℕ) : ℝ) / n
        have e1 : ((c i : ℕ) + 1 + 1) / 2 = ((c i : ℕ) + 1) / 2 := by omega
        rw [e1, hj, Set.Icc.coe_one]
        exact hw.ge
  · rintro ⟨d, hd, hne, hx⟩
    obtain ⟨i, hi'⟩ := Function.ne_iff.1 hne
    obtain ⟨hci, hadj⟩ := (hd i).resolve_left hi'
    have hiS : i ∈ S := (hodd i).2 hci
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hiS⟩
    have hj' : (e j).1 = i := congrArg Subtype.val hj
    have hxi : (((Ph y).1 i : I) : ℝ) = lo i + (y j : ℝ) / n := by
      rw [← hj']
      exact hcoord y j
    have h1 := (hx i).1
    have h2 := (hx i).2
    rw [hxi] at h1 h2
    have h0 := (y j).2.1
    have h01 := (y j).2.2
    refine ⟨j, ?_⟩
    rcases hadj with hadj | hadj
    · have e1 : ((d i : ℕ) + 1) / 2 = (c i : ℕ) / 2 := by omega
      rw [e1] at h2
      change _ ≤ lo i at h2
      have h3 : (y j : ℝ) / n ≤ 0 := by linarith
      rw [div_le_iff₀ hn', zero_mul] at h3
      exact Or.inl (Subtype.ext (le_antisymm h3 h0))
    · have e1 : (d i : ℕ) / 2 = ((c i : ℕ) + 1) / 2 := by omega
      rw [e1] at h1
      change hi i ≤ _ at h1
      rw [hwidth i hiS] at h1
      have h3 : 1 / (n : ℝ) ≤ (y j : ℝ) / n := by linarith
      rw [div_le_div_iff_of_pos_right hn'] at h3
      exact Or.inr (Subtype.ext (le_antisymm h01 h3))

end Cells

theorem isConnectedMap_of_openCover {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (φ : C(X, Y)) {V₁ V₂ : Set X} {W₁ W₂ : Set Y} (hV₁ : IsOpen V₁)
    (hV₂ : IsOpen V₂) (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (hV : V₁ ∪ V₂ = univ)
    (hW : W₁ ∪ W₂ = univ) (k : ℕ) (φ₁ : C(V₁, W₁)) (φ₂ : C(V₂, W₂))
    (φ₁₂ : C(↥(V₁ ∩ V₂), ↥(W₁ ∩ W₂))) (e₁ : ∀ x, (φ₁ x : Y) = φ x.1)
    (e₂ : ∀ x, (φ₂ x : Y) = φ x.1) (e₁₂ : ∀ x, (φ₁₂ x : Y) = φ x.1)
    (c₁ : IsConnectedMap k φ₁) (c₂ : IsConnectedMap k φ₂) (c₁₂ : IsConnectedMap k φ₁₂) :
    IsConnectedMap k φ := by
  classical
  intro q hq α
  obtain ⟨eq, heq⟩ := exists_cube_ball_homeomorph q
  set Bd : Set (Fin q → I) := {x | ∃ i, x i = 0 ∨ x i = 1} with hBd
  have hBdc : IsClosed Bd := by
    have e : Bd = ⋃ i, {x : Fin q → I | x i = 0} ∪ {x | x i = 1} := by
      ext x
      simp [hBd]
    rw [e]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  let δ : C(Fin q → I, Y) := α.disc.comp ⟨eq, eq.continuous⟩
  have hsm : ∀ x : Bd, (eq x.1).1 ∈ sphere (0 : EuclideanSpace ℝ (Fin q)) 1 := fun x =>
    mem_sphere_zero_iff_norm.2 ((heq x.1).2 x.2)
  let s : C(Bd, X) := α.sphere.comp ⟨fun x => ⟨(eq x.1).1, hsm x⟩,
    (continuous_subtype_val.comp (eq.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hsδ : ∀ x : Bd, δ x.1 = φ (s x) := fun x => by
    change α.disc (eq x.1) = φ (α.sphere ⟨(eq x.1).1, hsm x⟩)
    rw [← α.disc_sphere]
    rfl
  let T : Set X → Set Y → (Fin q → I) → Prop := fun V W x =>
    δ x ∈ W ∧ ∀ h : x ∈ Bd, s ⟨x, h⟩ ∈ V
  have hbad : ∀ (V : Set X) (W : Set Y), IsOpen V → IsOpen W → IsClosed {x | ¬T V W x} := by
    intro V W hV' hW'
    have e : {x | ¬T V W x} = δ ⁻¹' Wᶜ ∪ Subtype.val '' (s ⁻¹' Vᶜ) := by
      ext x
      constructor
      · intro h
        by_cases hx : δ x ∈ W
        · refine Or.inr ?_
          by_contra h'
          exact h ⟨hx, fun hb => by_contra fun hs => h' ⟨⟨x, hb⟩, hs, rfl⟩⟩
        · exact Or.inl hx
      · rintro (h | ⟨y, hy, rfl⟩) hT
        · exact h hT.1
        · exact hy (hT.2 y.2)
    rw [e]
    exact (hW'.isClosed_compl.preimage δ.continuous).union
      (hBdc.isClosedMap_subtype_val _ (hV'.isClosed_compl.preimage s.continuous))
  have hdisj : Disjoint {x | ¬T V₁ W₁ x} {x | ¬T V₂ W₂ x} := by
    refine disjoint_left.2 fun x h1 h2 => ?_
    have hm₁ : ∀ y ∈ V₁, φ y ∈ W₁ := fun y hy => e₁ ⟨y, hy⟩ ▸ (φ₁ ⟨y, hy⟩).2
    have hm₂ : ∀ y ∈ V₂, φ y ∈ W₂ := fun y hy => e₂ ⟨y, hy⟩ ▸ (φ₂ ⟨y, hy⟩).2
    have hcovX : ∀ y : X, y ∈ V₁ ∨ y ∈ V₂ := fun y => by
      rw [← mem_union, hV]
      exact mem_univ _
    have hY : δ x ∈ W₁ ∨ δ x ∈ W₂ := by
      rw [← mem_union, hW]
      exact mem_univ _
    rcases hY with hy | hy
    · obtain ⟨hb, hs⟩ : ∃ hb : x ∈ Bd, s ⟨x, hb⟩ ∉ V₁ := by
        by_contra hc
        push Not at hc
        exact h1 ⟨hy, hc⟩
      have hs2 : s ⟨x, hb⟩ ∈ V₂ := (hcovX _).resolve_left hs
      have hy2 : δ x ∈ W₂ := by
        rw [hsδ ⟨x, hb⟩]
        exact hm₂ _ hs2
      exact h2 ⟨hy2, fun _ => hs2⟩
    · obtain ⟨hb, hs⟩ : ∃ hb : x ∈ Bd, s ⟨x, hb⟩ ∉ V₂ := by
        by_contra hc
        push Not at hc
        exact h2 ⟨hy, hc⟩
      have hs1 : s ⟨x, hb⟩ ∈ V₁ := (hcovX _).resolve_right hs
      have hy1 : δ x ∈ W₁ := by
        rw [hsδ ⟨x, hb⟩]
        exact hm₁ _ hs1
      exact h1 ⟨hy1, fun _ => hs1⟩
  obtain ⟨ε, hε, hsep⟩ : ∃ ε > (0 : ℝ), ∀ x y : Fin q → I, ¬T V₁ W₁ x → ¬T V₂ W₂ y →
      ε < dist x y := by
    obtain ⟨d, hd, h⟩ := hdisj.exists_thickenings (hbad V₁ W₁ hV₁ hW₁).isCompact
      (hbad V₂ W₂ hV₂ hW₂)
    refine ⟨d / 2, half_pos hd, fun x y hx hy => ?_⟩
    by_contra hxy
    push Not at hxy
    exact disjoint_left.1 h
      (Metric.mem_thickening_iff.2 ⟨x, hx, by rw [dist_comm]; linarith⟩)
      (Metric.self_subset_thickening hd _ hy)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnε : 1 / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn']
    rw [div_lt_iff₀ hε] at hn
    linarith
  have htype : ∀ c : Fin q → Fin (2 * n + 1),
      (∀ x ∈ cubeCell c, T V₁ W₁ x) ∨ ∀ x ∈ cubeCell c, T V₂ W₂ x := by
    intro c
    by_contra h
    push Not at h
    obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := h
    have hd : dist x y ≤ 1 / n := by
      refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
      have hw : (((((c i : ℕ) + 1) / 2 : ℕ)) : ℝ) / n ≤ (((c i : ℕ) / 2 : ℕ) : ℝ) / n + 1 / n := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hn'.le
        have h0 : ((c i : ℕ) + 1) / 2 ≤ (c i : ℕ) / 2 + 1 := by omega
        exact_mod_cast h0
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
      exact ⟨by linarith [(hx i).2, (hy i).1], by linarith [(hy i).2, (hx i).1]⟩
    exact absurd (hsep x y h1 h2) (not_lt.2 (hd.trans hnε.le))
  set car : Finset (Fin q → Fin (2 * n + 1)) → Set (Fin q → I) := fun K => ⋃ c ∈ K, cubeCell c
    with hcar
  have hcarc : ∀ K, IsClosed (car K) := fun K =>
    isClosed_biUnion_finset fun c _ => isClosed_cubeCell c
  have hind : ∀ K : Finset (Fin q → Fin (2 * n + 1)), (∀ c ∈ K, ∀ d, CellFace d c → d ∈ K) →
      ∃ (h : C(car K, X)) (H : C(car K × I, Y)),
        (∀ x, H (x, 0) = δ x.1) ∧ (∀ x, H (x, 1) = φ (h x)) ∧
        (∀ (x : car K) (hb : x.1 ∈ Bd), h x = s ⟨x.1, hb⟩ ∧ ∀ t, H (x, t) = δ x.1) ∧
        ∀ c ∈ K, ∀ (V : Set X) (W : Set Y), ((V = V₁ ∧ W = W₁) ∨ (V = V₂ ∧ W = W₂)) →
          (∀ x ∈ cubeCell c, T V W x) → ∀ x : car K, x.1 ∈ cubeCell c →
            h x ∈ V ∧ ∀ t, H (x, t) ∈ W := by
    intro K
    induction K using Finset.induction_on_max_value cellDim with
    | empty =>
      intro _
      have : IsEmpty (car ∅) := ⟨fun x => by
        have h := x.2
        simp [hcar] at h⟩
      refine ⟨⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩,
        ⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩, fun x => isEmptyElim x,
        fun x => isEmptyElim x, fun x => isEmptyElim x, fun c hc => by simp at hc⟩
    | insert c K hcK hmax ih =>
      intro hclosed
      have hK : ∀ c' ∈ K, ∀ d, CellFace d c' → d ∈ K := by
        intro c' hc' d hd
        rcases Finset.mem_insert.1 (hclosed c' (Finset.mem_insert_of_mem hc') d hd) with rfl | h
        · have hne : d ≠ c' := fun e => hcK (e ▸ hc')
          exact absurd (cellDim_lt_of_cellFace hd hne) (not_lt.2 (hmax c' hc'))
        · exact h
      have hfaces : ∀ d, CellFace d c → d ≠ c → d ∈ K := fun d hd hne =>
        (Finset.mem_insert.1 (hclosed c (Finset.mem_insert_self _ _) d hd)).resolve_left hne
      have hmeet : ∀ x ∈ cubeCell c, x ∈ car K →
          ∃ d, CellFace d c ∧ d ≠ c ∧ x ∈ cubeCell d := by
        intro x hx hxK
        obtain ⟨c', hc', hx'⟩ := mem_iUnion₂.1 hxK
        obtain ⟨d, hd, hd', hxd⟩ := exists_common_face hn0 hx hx'
        refine ⟨d, hd, fun e => ?_, hxd⟩
        subst e
        have hne : d ≠ c' := fun e => hcK (e ▸ hc')
        exact absurd (cellDim_lt_of_cellFace hd' hne) (not_lt.2 (hmax c' hc'))
      have hsub : ∀ d, CellFace d c → d ≠ c → cubeCell d ⊆ car K := fun d hd hne x hx =>
        mem_iUnion₂.2 ⟨d, hfaces d hd hne, hx⟩
      obtain ⟨h, H, H0, H1, HB, HT⟩ := ih hK
      have hnew : ∃ (hc : C(cubeCell c, X)) (Hc : C(cubeCell c × I, Y)),
          (∀ x, Hc (x, 0) = δ x.1) ∧ (∀ x, Hc (x, 1) = φ (hc x)) ∧
          (∀ (x : cubeCell c) (hb : x.1 ∈ Bd), hc x = s ⟨x.1, hb⟩ ∧ ∀ t, Hc (x, t) = δ x.1) ∧
          (∀ (V : Set X) (W : Set Y), ((V = V₁ ∧ W = W₁) ∨ (V = V₂ ∧ W = W₂)) →
            (∀ x ∈ cubeCell c, T V W x) → ∀ x : cubeCell c, hc x ∈ V ∧ ∀ t, Hc (x, t) ∈ W) ∧
          ∀ (x : cubeCell c) (hx : x.1 ∈ car K), h ⟨x.1, hx⟩ = hc x ∧
            ∀ t, H (⟨x.1, hx⟩, t) = Hc (x, t) := by
        by_cases hbc : cubeCell c ⊆ Bd
        · refine ⟨s.comp ⟨fun x => ⟨x.1, hbc x.2⟩, continuous_subtype_val.subtype_mk _⟩,
            δ.comp ⟨fun p => p.1.1, continuous_subtype_val.comp continuous_fst⟩,
            fun x => rfl, fun x => hsδ ⟨x.1, hbc x.2⟩, fun x hb => ⟨rfl, fun t => rfl⟩,
            fun V W _ hT x => ⟨(hT x.1 x.2).2 (hbc x.2), fun _ => (hT x.1 x.2).1⟩, fun x hx => ?_⟩
          have h1 := HB ⟨x.1, hx⟩ (hbc x.2)
          exact ⟨h1.1, h1.2⟩
        obtain ⟨P, hP⟩ := exists_cell_parametrization hn0 c
        have hBdP : ∀ y, (P y).1 ∈ Bd → ∃ j, y j = 0 ∨ y j = 1 := by
          intro y hy
          refine (hP y).2 ?_
          obtain ⟨i, hi⟩ := hy
          have hodd : (c i : ℕ) % 2 = 1 := by
            by_contra heven
            refine hbc fun x hx => ⟨i, ?_⟩
            have e1 : ((c i : ℕ) + 1) / 2 = (c i : ℕ) / 2 := by omega
            have hv : ∀ z ∈ cubeCell c, (z i : ℝ) = (((c i : ℕ) / 2 : ℕ) : ℝ) / n := by
              intro z hz
              have h2 := (hz i).2
              rw [e1] at h2
              exact le_antisymm h2 (hz i).1
            have h3 : x i = (P y).1 i := Subtype.ext ((hv x hx).trans (hv _ (P y).2).symm)
            rwa [h3]
          have hci : (c i : ℕ) < 2 * n + 1 := (c i).2
          have key : ∀ v : Fin (2 * n + 1), ((v : ℕ) + 1 = c i ∨ (v : ℕ) = c i + 1) →
              (((v : ℕ) / 2 : ℕ) : ℝ) / n ≤ ((P y).1 i : ℝ) →
              ((P y).1 i : ℝ) ≤ ((((v : ℕ) + 1) / 2 : ℕ) : ℝ) / n →
              ∃ d, CellFace d c ∧ d ≠ c ∧ (P y).1 ∈ cubeCell d := by
            intro v hadj h1 h2
            refine ⟨Function.update c i v, fun m => ?_, fun e => ?_, fun m => ?_⟩
            · by_cases hm : m = i
              · subst hm
                rw [Function.update_self]
                exact Or.inr ⟨hodd, hadj⟩
              · exact Or.inl (Function.update_of_ne hm _ _)
            · have := congrArg (fun f => (f i : ℕ)) e
              simp only [Function.update_self] at this
              omega
            · by_cases hm : m = i
              · rw [hm, Function.update_self]
                exact ⟨h1, h2⟩
              · rw [Function.update_of_ne hm]
                exact (P y).2 m
          have h1 := ((P y).2 i).1
          have h2 := ((P y).2 i).2
          rcases hi with hi | hi
          · rw [hi, Set.Icc.coe_zero] at h1 h2 key
            have h3 : (c i : ℕ) / 2 = 0 := by
              rw [div_le_iff₀ hn', zero_mul] at h1
              exact Nat.le_zero.1 (by exact_mod_cast h1)
            have hv : 0 < 2 * n + 1 := by omega
            refine key ⟨0, hv⟩ (Or.inl (by change 0 + 1 = (c i : ℕ); omega)) (by simp) (by simp)
          · rw [hi, Set.Icc.coe_one] at h1 h2 key
            have h3 : n ≤ ((c i : ℕ) + 1) / 2 := by
              rw [le_div_iff₀ hn', one_mul] at h2
              exact_mod_cast h2
            have hv : 2 * n < 2 * n + 1 := by omega
            refine key ⟨2 * n, hv⟩ (Or.inr (by change 2 * n = (c i : ℕ) + 1; omega)) ?_ ?_
            · change (((2 * n / 2 : ℕ)) : ℝ) / n ≤ 1
              have e1 : 2 * n / 2 = n := by omega
              rw [e1, div_self hn'.ne']
            · change 1 ≤ ((((2 * n + 1) / 2 : ℕ)) : ℝ) / n
              have e1 : (2 * n + 1) / 2 = n := by omega
              rw [e1, div_self hn'.ne']
        have hmk : cellDim c ≤ k := by
          have h1 : cellDim c ≤ q := (Finset.card_filter_le _ _).trans (by simp)
          exact h1.trans hq
        obtain ⟨em, hem⟩ := exists_cube_ball_homeomorph (cellDim c)
        have hsphm : ∀ z : HandleSphere (cellDim c),
            ∃ j, em.symm (sphereToBall z) j = 0 ∨ em.symm (sphereToBall z) j = 1 := fun z => by
          refine (hem _).1 ?_
          rw [em.apply_symm_apply]
          exact mem_sphere_zero_iff_norm.1 z.2
        have hfaceZ : ∀ z : HandleSphere (cellDim c), ∃ d, CellFace d c ∧ d ≠ c ∧
            (P (em.symm (sphereToBall z))).1 ∈ cubeCell d := fun z => (hP _).1 (hsphm z)
        have hZK : ∀ z : HandleSphere (cellDim c), (P (em.symm (sphereToBall z))).1 ∈ car K :=
          fun z => by
            obtain ⟨d, hd, hne, hx⟩ := hfaceZ z
            exact hsub d hd hne hx
        have hstb : Continuous (sphereToBall (q := cellDim c)) :=
          continuous_subtype_val.subtype_mk _
        let ρ : C(closedBall (0 : EuclideanSpace ℝ (Fin (cellDim c))) 1, cubeCell c) :=
          ⟨fun w => P (em.symm w), P.continuous.comp em.symm.continuous⟩
        let zK : C(HandleSphere (cellDim c), car K) :=
          ⟨fun z => ⟨(ρ (sphereToBall z)).1, hZK z⟩,
            (continuous_subtype_val.comp (ρ.continuous.comp hstb)).subtype_mk _⟩
        have build : ∀ (V : Set X) (W : Set Y) (ψ : C(V, W)), (∀ x, (ψ x : Y) = φ x.1) →
            IsConnectedMap k ψ → (∀ x : cubeCell c, δ x.1 ∈ W) →
            (∀ z, h (zK z) ∈ V) → (∀ z t, H (zK z, t) ∈ W) →
            ∃ (hc : C(cubeCell c, X)) (Hc : C(cubeCell c × I, Y)),
              (∀ x, Hc (x, 0) = δ x.1) ∧ (∀ x, Hc (x, 1) = φ (hc x)) ∧
              (∀ x, hc x ∈ V) ∧ (∀ x t, Hc (x, t) ∈ W) ∧
              (∀ z, hc (ρ (sphereToBall z)) = h (zK z)) ∧
              ∀ z t, Hc (ρ (sphereToBall z), t) = H (zK z, t) := by
          intro V W ψ hψ hψc hδW hhV hHW
          let δm : C(closedBall (0 : EuclideanSpace ℝ (Fin (cellDim c))) 1, W) :=
            ⟨fun w => ⟨δ (ρ w).1, hδW _⟩,
              (δ.continuous.comp (continuous_subtype_val.comp ρ.continuous)).subtype_mk _⟩
          let sm : C(HandleSphere (cellDim c), V) :=
            ⟨fun z => ⟨h (zK z), hhV z⟩, (h.continuous.comp zK.continuous).subtype_mk _⟩
          let Gm : C(HandleSphere (cellDim c) × I, W) :=
            ⟨fun p => ⟨H (zK p.1, p.2), hHW _ _⟩,
              (H.continuous.comp ((zK.continuous.comp continuous_fst).prodMk
                continuous_snd)).subtype_mk _⟩
          obtain ⟨hm, Hm, h1, h2, h3, h4⟩ := exists_extension_lift_of_isConnectedMap hψc hmk δm sm
            Gm (fun z => Subtype.ext (H0 (zK z)))
            (fun z => Subtype.ext ((H1 (zK z)).trans (hψ (sm z)).symm))
          let τ : C(cubeCell c, closedBall (0 : EuclideanSpace ℝ (Fin (cellDim c))) 1) :=
            ⟨fun x => em (P.symm x), em.continuous.comp P.symm.continuous⟩
          have hρτ : ∀ x, ρ (τ x) = x := fun x => by
            change P (em.symm (em (P.symm x))) = x
            rw [em.symm_apply_apply, P.apply_symm_apply]
          have hτρ : ∀ w, τ (ρ w) = w := fun w => by
            change em (P.symm (P (em.symm w))) = w
            rw [P.symm_apply_apply, em.apply_symm_apply]
          refine ⟨⟨fun x => (hm (τ x)).1, continuous_subtype_val.comp
              (hm.continuous.comp τ.continuous)⟩,
            ⟨fun p => (Hm (τ p.1, p.2)).1, continuous_subtype_val.comp (Hm.continuous.comp
              ((τ.continuous.comp continuous_fst).prodMk continuous_snd))⟩,
            fun x => ?_, fun x => ?_, fun x => (hm (τ x)).2, fun x t => (Hm (τ x, t)).2,
            fun z => ?_, fun z t => ?_⟩
          · change ((Hm (τ x, 0)).1 : Y) = δ x.1
            rw [h2]
            change δ (ρ (τ x)).1 = δ x.1
            rw [hρτ]
          · change ((Hm (τ x, 1)).1 : Y) = φ (hm (τ x)).1
            rw [h3, hψ]
          · change (hm (τ (ρ (sphereToBall z)))).1 = h (zK z)
            rw [hτρ, h1]
            rfl
          · change (Hm (τ (ρ (sphereToBall z)), t)).1 = H (zK z, t)
            rw [hτρ, h4]
            rfl
        have hbdP : ∀ (x : cubeCell c), x.1 ∈ Bd → x.1 ∈ car K := by
          intro x hx
          obtain ⟨y, rfl⟩ := P.surjective x
          obtain ⟨d, hd, hne, hxd⟩ := (hP y).1 (hBdP y hx)
          exact hsub d hd hne hxd
        have finish : ∀ (hc : C(cubeCell c, X)) (Hc : C(cubeCell c × I, Y)),
            (∀ z, hc (ρ (sphereToBall z)) = h (zK z)) →
            (∀ z t, Hc (ρ (sphereToBall z), t) = H (zK z, t)) →
            ∀ (x : cubeCell c) (hx : x.1 ∈ car K), h ⟨x.1, hx⟩ = hc x ∧
              ∀ t, H (⟨x.1, hx⟩, t) = Hc (x, t) := by
          intro hc Hc a1 a2 x hx
          obtain ⟨y, rfl⟩ := P.surjective x
          obtain ⟨d, hd, hne, hxd⟩ := hmeet _ (P y).2 hx
          have hy := (hP y).2 ⟨d, hd, hne, hxd⟩
          have hn1 : ‖(em y).1‖ = 1 := (hem y).2 hy
          let z : HandleSphere (cellDim c) := ⟨(em y).1, mem_sphere_zero_iff_norm.2 hn1⟩
          have hz : sphereToBall z = em y := rfl
          have hρz : ρ (sphereToBall z) = P y := by
            change P (em.symm (sphereToBall z)) = P y
            rw [hz, em.symm_apply_apply]
          have hzK : zK z = ⟨(P y).1, hx⟩ :=
            Subtype.ext (show (ρ (sphereToBall z)).1 = (P y).1 from congrArg Subtype.val hρz)
          have b1 := a1 z
          rw [hρz, hzK] at b1
          refine ⟨b1.symm, fun t => ?_⟩
          have b2 := a2 z t
          rw [hρz, hzK] at b2
          exact b2.symm
        have hZV : ∀ (V : Set X) (W : Set Y), ((V = V₁ ∧ W = W₁) ∨ (V = V₂ ∧ W = W₂)) →
            (∀ x ∈ cubeCell c, T V W x) → ∀ z, h (zK z) ∈ V ∧ ∀ t, H (zK z, t) ∈ W := by
          intro V W hVW hT z
          obtain ⟨d, hd, hne, hx⟩ := hfaceZ z
          exact HT d (hfaces d hd hne) V W hVW
            (fun x hx => hT x (cubeCell_subset_of_cellFace hd hx)) (zK z) hx
        have hback : ∀ (hc : C(cubeCell c, X)) (Hc : C(cubeCell c × I, Y)),
            (∀ x, Hc (x, 0) = δ x.1) →
            (∀ (x : cubeCell c) (hx : x.1 ∈ car K), h ⟨x.1, hx⟩ = hc x ∧
              ∀ t, H (⟨x.1, hx⟩, t) = Hc (x, t)) →
            ∀ (x : cubeCell c) (hb : x.1 ∈ Bd), hc x = s ⟨x.1, hb⟩ ∧ ∀ t, Hc (x, t) = δ x.1 := by
          intro hc Hc _ a3 x hb
          have hx := hbdP x hb
          have b1 := a3 x hx
          have b2 := HB ⟨x.1, hx⟩ hb
          exact ⟨b1.1.symm.trans b2.1, fun t => (b1.2 t).symm.trans (b2.2 t)⟩
        by_cases hT1 : ∀ x ∈ cubeCell c, T V₁ W₁ x
        · by_cases hT2 : ∀ x ∈ cubeCell c, T V₂ W₂ x
          · have hz1 := hZV V₁ W₁ (Or.inl ⟨rfl, rfl⟩) hT1
            have hz2 := hZV V₂ W₂ (Or.inr ⟨rfl, rfl⟩) hT2
            obtain ⟨hc, Hc, a0, a1, a2, a3, a4, a5⟩ := build _ _ φ₁₂ e₁₂ c₁₂
              (fun x => ⟨(hT1 x.1 x.2).1, (hT2 x.1 x.2).1⟩) (fun z => ⟨(hz1 z).1, (hz2 z).1⟩)
              (fun z t => ⟨(hz1 z).2 t, (hz2 z).2 t⟩)
            have a6 := finish hc Hc a4 a5
            refine ⟨hc, Hc, a0, a1, hback hc Hc a0 a6, fun V W hVW _ x => ?_, a6⟩
            rcases hVW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨(a2 x).1, fun t => (a3 x t).1⟩
            · exact ⟨(a2 x).2, fun t => (a3 x t).2⟩
          · have hz1 := hZV V₁ W₁ (Or.inl ⟨rfl, rfl⟩) hT1
            obtain ⟨hc, Hc, a0, a1, a2, a3, a4, a5⟩ := build _ _ φ₁ e₁ c₁
              (fun x => (hT1 x.1 x.2).1) (fun z => (hz1 z).1) (fun z => (hz1 z).2)
            have a6 := finish hc Hc a4 a5
            refine ⟨hc, Hc, a0, a1, hback hc Hc a0 a6, fun V W hVW hT x => ?_, a6⟩
            rcases hVW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨a2 x, a3 x⟩
            · exact absurd hT hT2
        · have hT2 := (htype c).resolve_left hT1
          have hz2 := hZV V₂ W₂ (Or.inr ⟨rfl, rfl⟩) hT2
          obtain ⟨hc, Hc, a0, a1, a2, a3, a4, a5⟩ := build _ _ φ₂ e₂ c₂
            (fun x => (hT2 x.1 x.2).1) (fun z => (hz2 z).1) (fun z => (hz2 z).2)
          have a6 := finish hc Hc a4 a5
          refine ⟨hc, Hc, a0, a1, hback hc Hc a0 a6, fun V W hVW hT x => ?_, a6⟩
          rcases hVW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hT hT1
          · exact ⟨a2 x, a3 x⟩
      obtain ⟨hc, Hc, a0, a1, a2, a3, a4⟩ := hnew
      obtain ⟨hn1, n1, n2⟩ := exists_continuousMap_union (hcarc K) (isClosed_cubeCell c) h hc
        fun x hx hx' => (a4 ⟨x, hx'⟩ hx).1
      let HK : C(↥(car K ×ˢ (univ : Set I)), Y) := H.comp
        ⟨fun p => (⟨p.1.1, p.2.1⟩, p.1.2), ((continuous_fst.comp continuous_subtype_val).subtype_mk
          _).prodMk (continuous_snd.comp continuous_subtype_val)⟩
      let HC : C(↥(cubeCell c ×ˢ (univ : Set I)), Y) := Hc.comp
        ⟨fun p => (⟨p.1.1, p.2.1⟩, p.1.2), ((continuous_fst.comp continuous_subtype_val).subtype_mk
          _).prodMk (continuous_snd.comp continuous_subtype_val)⟩
      obtain ⟨Hn, m1, m2⟩ := exists_continuousMap_union ((hcarc K).prod isClosed_univ)
        ((isClosed_cubeCell c).prod isClosed_univ) HK HC
        fun p hp hp' => (a4 ⟨p.1, hp'.1⟩ hp.1).2 p.2
      have hcarI : car (insert c K) = car K ∪ cubeCell c := by
        change (⋃ c' ∈ insert c K, cubeCell c') = _
        rw [Finset.set_biUnion_insert, union_comm]
      let ι : C(car (insert c K), ↥(car K ∪ cubeCell c)) :=
        ⟨fun x => ⟨x.1, (Set.ext_iff.1 hcarI x.1).1 x.2⟩, continuous_subtype_val.subtype_mk _⟩
      have hιI : ∀ p : car (insert c K) × I,
          (p.1.1, p.2) ∈ car K ×ˢ (univ : Set I) ∪ cubeCell c ×ˢ univ := fun p =>
        ((Set.ext_iff.1 hcarI p.1.1).1 p.1.2).imp (fun h => ⟨h, mem_univ _⟩)
          fun h => ⟨h, mem_univ _⟩
      let ιI : C(car (insert c K) × I, ↥(car K ×ˢ (univ : Set I) ∪ cubeCell c ×ˢ univ)) :=
        ⟨fun p => ⟨(p.1.1, p.2), hιI p⟩,
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk hιI⟩
      have vK : ∀ (x : car (insert c K)) (hx : x.1 ∈ car K),
          hn1 (ι x) = h ⟨x.1, hx⟩ ∧ ∀ t, Hn (ιI (x, t)) = H (⟨x.1, hx⟩, t) := fun x hx =>
        ⟨n1 x.1 hx, fun t => m1 (x.1, t) ⟨hx, mem_univ _⟩⟩
      have vC : ∀ (x : car (insert c K)) (hx : x.1 ∈ cubeCell c),
          hn1 (ι x) = hc ⟨x.1, hx⟩ ∧ ∀ t, Hn (ιI (x, t)) = Hc (⟨x.1, hx⟩, t) := fun x hx =>
        ⟨n2 x.1 hx, fun t => m2 (x.1, t) ⟨hx, mem_univ _⟩⟩
      have split : ∀ x : car (insert c K), x.1 ∈ car K ∨ x.1 ∈ cubeCell c := fun x =>
        (Set.ext_iff.1 hcarI x.1).1 x.2
      refine ⟨hn1.comp ι, Hn.comp ιI, fun x => ?_, fun x => ?_, fun x hb => ?_,
        fun c' hc' V W hVW hT x hx => ?_⟩
      · change Hn (ιI (x, 0)) = δ x.1
        rcases split x with h' | h'
        · rw [(vK x h').2]
          exact H0 _
        · rw [(vC x h').2]
          exact a0 _
      · change Hn (ιI (x, 1)) = φ (hn1 (ι x))
        rcases split x with h' | h'
        · rw [(vK x h').2, (vK x h').1]
          exact H1 _
        · rw [(vC x h').2, (vC x h').1]
          exact a1 _
      · change hn1 (ι x) = s ⟨x.1, hb⟩ ∧ ∀ t, Hn (ιI (x, t)) = δ x.1
        rcases split x with h' | h'
        · rw [(vK x h').1]
          exact ⟨(HB ⟨x.1, h'⟩ hb).1, fun t => ((vK x h').2 t).trans ((HB ⟨x.1, h'⟩ hb).2 t)⟩
        · rw [(vC x h').1]
          exact ⟨(a2 ⟨x.1, h'⟩ hb).1, fun t => ((vC x h').2 t).trans ((a2 ⟨x.1, h'⟩ hb).2 t)⟩
      · change hn1 (ι x) ∈ V ∧ ∀ t, Hn (ιI (x, t)) ∈ W
        rcases Finset.mem_insert.1 hc' with rfl | hc'
        · have h1 := a3 V W hVW hT ⟨x.1, hx⟩
          rw [(vC x hx).1]
          refine ⟨h1.1, fun t => ?_⟩
          rw [(vC x hx).2 t]
          exact h1.2 t
        · have h' : x.1 ∈ car K := mem_iUnion₂.2 ⟨c', hc', hx⟩
          have h1 := HT c' hc' V W hVW hT ⟨x.1, h'⟩ hx
          rw [(vK x h').1]
          refine ⟨h1.1, fun t => ?_⟩
          rw [(vK x h').2 t]
          exact h1.2 t
  obtain ⟨h, H, H0, H1, HB, _⟩ := hind Finset.univ fun _ _ d _ => Finset.mem_univ d
  have huniv : ∀ x, x ∈ car Finset.univ := fun x => by
    obtain ⟨c, hc⟩ := exists_mem_cubeCell (n := n) hn0 x
    exact mem_iUnion₂.2 ⟨c, Finset.mem_univ _, hc⟩
  let u : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, car Finset.univ) :=
    ⟨fun w => ⟨eq.symm w, huniv _⟩, eq.symm.continuous.subtype_mk _⟩
  have huS : ∀ z : HandleSphere q, (u (sphereToBall z)).1 ∈ Bd := fun z => by
    refine (heq _).1 ?_
    change ‖(eq (eq.symm (sphereToBall z))).1‖ = 1
    rw [eq.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 z.2
  have hδu : ∀ w, δ (u w).1 = α.disc w := fun w => by
    change α.disc (eq (eq.symm w)) = α.disc w
    rw [eq.apply_symm_apply]
  refine ⟨h.comp u, fun z => ?_, ⟨ContinuousMap.HomotopyRel.symm
    { toFun := fun p => H (u p.2, p.1)
      continuous_toFun := H.continuous.comp ((u.continuous.comp continuous_snd).prodMk
        continuous_fst)
      map_zero_left := fun w => (H0 _).trans (hδu w)
      map_one_left := fun w => H1 _
      prop' := ?_ }⟩⟩
  · change h (u (sphereToBall z)) = α.sphere z
    rw [(HB _ (huS z)).1]
    change α.sphere ⟨(eq (eq.symm (sphereToBall z))).1, _⟩ = α.sphere z
    refine congrArg α.sphere (Subtype.ext ?_)
    change (eq (eq.symm (sphereToBall z))).1 = z.1
    rw [eq.apply_symm_apply]
    rfl
  · rintro t _ ⟨z, rfl⟩
    exact ((HB _ (huS z)).2 t).trans (hδu _)

end Novikov.WallSurgery.Normal
