module

public import Novikov.HomotopySphere.EvenSurgery.NormalData

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace unitInterval

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open Framed (HasFrame IsFrameOf normalProjection leftInverseMap)

universe u

theorem hasFrame_perp_of_nullhomotopic {m : ℕ} {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (u : C(X, HandleSphere (m + 1))) (hu : u.Nullhomotopic) :
    HasFrame (EuclideanSpace ℝ (Fin m)) fun x =>
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1))) -
        (innerSL ℝ (u x : EuclideanSpace ℝ (Fin (m + 1)))).smulRight
          (u x : EuclideanSpace ℝ (Fin (m + 1))) := by
  obtain ⟨v, H⟩ := hu
  obtain ⟨H⟩ := H.symm
  let Q : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    fun w => ContinuousLinearMap.id ℝ _ - (innerSL ℝ w).smulRight w
  have hQc : Continuous Q := by
    refine continuous_const.sub ?_
    exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (EuclideanSpace ℝ (Fin (m + 1)))).continuous₂.comp
        ((innerSL ℝ).continuous.prodMk continuous_id)
  have hQap : ∀ w z, Q w z = z - ⟪w, z⟫ • w := fun _ _ => rfl
  have hQid : ∀ w : HandleSphere (m + 1), Q w.1 * Q w.1 = Q w.1 := by
    intro w
    have hw : ‖(w : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
    refine ContinuousLinearMap.ext fun z => ?_
    change Q w.1 (Q w.1 z) = Q w.1 z
    have h0 : ⟪w.1, Q w.1 z⟫ = 0 := by
      rw [hQap, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw]
      ring
    rw [hQap w.1 (Q w.1 z), h0, zero_smul, sub_zero]
  have hv : ‖(v : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  have hv0 : (v : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := by
    rw [← norm_ne_zero_iff, hv]
    exact one_ne_zero
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  let K := (ℝ ∙ (v : EuclideanSpace ℝ (Fin (m + 1))))ᗮ
  have hK : finrank ℝ K = m := Submodule.finrank_orthogonal_span_singleton hv0
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] K :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hK, finrank_euclideanSpace_fin])
  have h0 : HasFrame (EuclideanSpace ℝ (Fin m)) fun _ : X => Q v.1 := by
    refine ⟨fun _ => K.subtypeL.comp (e : EuclideanSpace ℝ (Fin m) →L[ℝ] K), continuous_const,
      fun _ => Subtype.val_injective.comp e.injective, fun _ => ?_⟩
    change range (Subtype.val ∘ e) = range (Q v.1)
    rw [e.surjective.range_comp, Subtype.range_coe]
    refine Subset.antisymm (fun z hz => ⟨z, ?_⟩) ?_
    · rw [hQap, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hz, zero_smul, sub_zero]
    · rintro _ ⟨z, rfl⟩
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
      rw [hQap, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
      ring
  let P : C(I × X, EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨fun p => Q (H p).1, hQc.comp (continuous_subtype_val.comp H.continuous)⟩
  have h₁ := HasFrame.of_homotopy (F := EuclideanSpace ℝ (Fin m)) P (fun p => hQid (H p)) (by
    change HasFrame (EuclideanSpace ℝ (Fin m)) fun x : X => Q (H (0, x)).1
    simp only [H.apply_zero]
    exact h0)
  change HasFrame (EuclideanSpace ℝ (Fin m)) fun x : X => Q (H (1, x)).1 at h₁
  simp only [H.apply_one] at h₁
  exact h₁

namespace NormalData

variable {n j : ℕ} {V : Type u} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
  [ChartedSpace (Fin (n + 1) → ℝ) V] [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V]
  (D : NormalData n j V)

theorem exists_normalDirection (hfr : HasFrame (EuclideanSpace ℝ (Fin (j + 2)))
    fun s => (D.normal s).prodMap (ContinuousLinearMap.id ℝ ℝ)) :
    ∃ (u : C(HandleSphere (j + 2), HandleSphere (j + 2)))
      (a : HandleSphere (j + 2) →
        EuclideanSpace ℝ (Fin (j + 2)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N)),
      ContMDiff (𝓡 (j + 1)) (𝓡 (j + 1)) ∞ u ∧
      ContMDiff (𝓡 (j + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (j + 2)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N)) ∞ a ∧
      (∀ s w, a s w ∈ D.ambient.tangent (D.lift s)) ∧
      (∀ s w, ⟪(u s : EuclideanSpace ℝ (Fin (j + 2))), w⟫ = 0 →
        normalProjection (𝓡 (j + 1)) D.immersion s (a s w) = 0 → w = 0) ∧
      (u.Nullhomotopic → HasFrame (EuclideanSpace ℝ (Fin (j + 1))) D.normal) := by
  obtain ⟨B, hB⟩ := hfr
  let E := EuclideanSpace ℝ (Fin (j + 2))
  let R := EuclideanSpace ℝ (Fin D.ambient.N)
  have : Fact (finrank ℝ E = j + 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let τ : (R × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (D.ambient.N + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_prod, finrank_euclideanSpace_fin, finrank_self, finrank_euclideanSpace_fin])
  let B' : HandleSphere (j + 2) → E →L[ℝ] EuclideanSpace ℝ (Fin (D.ambient.N + 1)) :=
    fun s => (τ : R × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (D.ambient.N + 1))).comp (B s)
  have hB' : Continuous B' := continuous_const.clm_comp hB.continuous
  have hB'i : ∀ s, Injective (B' s) := fun s => τ.injective.comp (hB.injective s)
  set w₀ : HandleSphere (j + 2) → E := fun s => leftInverseMap (B' s) (τ (0, 1)) with hw₀
  have hw₀c : Continuous w₀ := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    exact (Framed.continuousAt_leftInverseMap hB'.continuousAt (hB'i s)).clm_apply
      continuousAt_const
  have hsol : ∀ s, B s (w₀ s) = (0, 1) := by
    intro s
    have h : ((0 : R), (1 : ℝ)) ∈ range (B s) := by
      rw [hB.range_eq s]
      exact ⟨(0, 1), Prod.ext (map_zero (D.normal s)) rfl⟩
    obtain ⟨v, hv⟩ := h
    have : w₀ s = v := by
      change leftInverseMap (B' s) (τ (0, 1)) = v
      rw [← hv]
      exact Framed.leftInverseMap_apply_self (hB'i s) v
    rw [this, hv]
  have hw0 : ∀ s, w₀ s ≠ 0 := fun s h => by
    have h' := hsol s
    rw [h, map_zero] at h'
    exact zero_ne_one (congrArg Prod.snd h')
  have hn0 : ∀ s, ‖w₀ s‖ ≠ 0 := fun s => norm_ne_zero_iff.2 (hw0 s)
  let u₀ : C(HandleSphere (j + 2), HandleSphere (j + 2)) :=
    ⟨fun s => ⟨‖w₀ s‖⁻¹ • w₀ s, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hw0 s))⟩,
      ((hw₀c.norm.inv₀ hn0).smul hw₀c).subtype_mk _⟩
  have hu₀w : ∀ s, (u₀ s : E) = ‖w₀ s‖⁻¹ • w₀ s := fun _ => rfl
  set n₀ : HandleSphere (j + 2) → E →L[ℝ] R := fun s =>
    (ContinuousLinearMap.fst ℝ R ℝ).comp (B s) with hn₀
  have hn₀c : Continuous n₀ := continuous_const.clm_comp hB.continuous
  have hmemr : ∀ s w, B s w ∈ range ((D.normal s).prodMap (ContinuousLinearMap.id ℝ ℝ)) :=
    fun s w => hB.range_eq s ▸ mem_range_self w
  have hn₀ν : ∀ s w, n₀ s w ∈ range (D.normal s) := fun s w => by
    obtain ⟨z, hz⟩ := hmemr s w
    exact ⟨z.1, congrArg Prod.fst hz⟩
  have hn₀t : ∀ s w, n₀ s w ∈ D.ambient.tangent (D.lift s) := fun s w => by
    obtain ⟨z, hz⟩ := hn₀ν s w
    rw [← hz]
    exact D.normal_mem s z
  have hn₀p : ∀ s w, normalProjection (𝓡 (j + 1)) D.immersion s (n₀ s w) = n₀ s w := by
    intro s w
    obtain ⟨z, hz⟩ := hn₀ν s w
    rw [← hz]
    exact D.normalProjection_normal s z
  have hker : ∀ s w, n₀ s w = 0 → ⟪(u₀ s : E), w⟫ = 0 → w = 0 := by
    intro s w h₁ h₂
    have h : B s w = (B s w).2 • B s (w₀ s) := by
      rw [hsol]
      exact Prod.ext (h₁.trans (smul_zero _).symm) (mul_one _).symm
    rw [← map_smul] at h
    have h' := hB.injective s h
    set c := (B s w).2 with hc
    rw [h', hu₀w, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h₂
    have h₃ := (mul_eq_zero.1 h₂).resolve_left (inv_ne_zero (hn0 s))
    have h₄ := (mul_eq_zero.1 h₃).resolve_right (pow_ne_zero 2 (hn0 s))
    rw [h', h₄, zero_smul]
  have hNP : Continuous fun s => normalProjection (𝓡 (j + 1)) D.immersion s :=
    Framed.continuous_normalProjection (𝓡 (j + 1)) D.contMDiff_immersion D.injective_immersion
  have hu₀c : Continuous fun s => (u₀ s : E) := continuous_subtype_val.comp u₀.continuous
  set L₀ : HandleSphere (j + 2) → E →L[ℝ] R × ℝ := fun s =>
    ((normalProjection (𝓡 (j + 1)) D.immersion s).comp (n₀ s)).prod (innerSL ℝ (u₀ s : E)) with hL₀
  have hL₀c : Continuous L₀ := by
    refine continuous_clm_apply.2 fun w => ?_
    exact (hNP.clm_apply (hn₀c.clm_apply continuous_const)).prodMk (hu₀c.inner continuous_const)
  obtain ⟨κ, hκ, hlow⟩ := Framed.exists_normal_lower_bound (V := E) (F := R × ℝ)
    (Q := fun _ : HandleSphere (j + 2) => ContinuousLinearMap.id ℝ E) (L := L₀) continuous_const
    hL₀c fun s w _ hw => by
      have h₁ : normalProjection (𝓡 (j + 1)) D.immersion s (n₀ s w) = 0 := congrArg Prod.fst hw
      rw [hn₀p] at h₁
      exact hker s w h₁ (congrArg Prod.snd hw)
  set δ := min (κ / 4) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨n₁, hn₁, -⟩ := hn₀c.exists_contMDiff_approx (𝓡 (j + 1)) (⊤ : ℕ∞)
    (ε := fun _ => δ) continuous_const fun _ => hδ0
  obtain ⟨u₁, hu₁, -⟩ := hu₀c.exists_contMDiff_approx (𝓡 (j + 1)) (⊤ : ℕ∞)
    (ε := fun _ => δ) continuous_const fun _ => hδ0
  have hu₀1 : ∀ s, ‖(u₀ s : E)‖ = 1 := fun s => mem_sphere_zero_iff_norm.1 (u₀ s).2
  have hseg : ∀ (t : unitInterval) s, (1 - (t : ℝ)) • (u₀ s : E) + (t : ℝ) • u₁ s ≠ 0 := by
    intro t s h
    have h₁ : (1 - (t : ℝ)) • (u₀ s : E) + (t : ℝ) • u₁ s = u₀ s + (t : ℝ) • (u₁ s - u₀ s) := by
      module
    rw [h₁] at h
    have h₂ : ‖(u₀ s : E)‖ = ‖(t : ℝ) • (u₁ s - u₀ s)‖ :=
      (congrArg norm (eq_neg_of_add_eq_zero_left h)).trans (norm_neg _)
    rw [hu₀1, norm_smul, Real.norm_of_nonneg t.2.1] at h₂
    have h₃ : ‖u₁ s - u₀ s‖ < 1 / 2 := by
      rw [← dist_eq_norm]
      exact lt_of_lt_of_le (hu₁ s) (min_le_right _ _)
    have := mul_le_of_le_one_left (norm_nonneg (u₁ s - u₀ s)) t.2.2
    linarith
  have hu₁0 : ∀ s, u₁ s ≠ 0 := fun s h => by
    refine hseg 1 s ?_
    change (1 - (1 : ℝ)) • (u₀ s : E) + (1 : ℝ) • u₁ s = 0
    rw [sub_self, zero_smul, zero_add, one_smul, h]
  have hmem : ∀ s, ‖u₁ s‖⁻¹ • u₁ s ∈ sphere (0 : E) 1 := fun s =>
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hu₁0 s))
  have hu₁s : ContMDiff (𝓡 (j + 1)) 𝓘(ℝ, E) ∞ fun s => ‖u₁ s‖⁻¹ • u₁ s := by
    intro s
    have h : ContDiffAt ℝ ∞ (fun x : E => ‖x‖⁻¹ • x) (u₁ s) :=
      ((contDiffAt_norm ℝ (hu₁0 s)).inv (norm_ne_zero_iff.2 (hu₁0 s))).smul contDiffAt_id
    exact h.contMDiffAt.comp s u₁.contMDiff.contMDiffAt
  have hus : ContMDiff (𝓡 (j + 1)) (𝓡 (j + 1)) ∞
      (Set.codRestrict (fun s => ‖u₁ s‖⁻¹ • u₁ s) _ hmem) := hu₁s.codRestrict_sphere hmem
  let u : C(HandleSphere (j + 2), HandleSphere (j + 2)) := ⟨_, hus.continuous⟩
  have huv : ∀ s, (u s : E) = ‖u₁ s‖⁻¹ • u₁ s := fun _ => rfl
  set a : HandleSphere (j + 2) → E →L[ℝ] R := fun s =>
    (D.ambient.proj (D.lift s)).comp (n₁ s) with ha
  have has : ContMDiff (𝓡 (j + 1)) 𝓘(ℝ, E →L[ℝ] R) ∞ a :=
    (D.ambient.contMDiff_proj.comp D.smooth_lift).clm_comp n₁.contMDiff
  have hclose : ∀ s, ‖(u s : E) - u₀ s‖ ≤ 2 * δ := by
    intro s
    have h₁ : ‖u₁ s - u₀ s‖ ≤ δ := by
      rw [← dist_eq_norm]
      exact (hu₁ s).le
    have h₂ : ‖(u s : E) - u₁ s‖ ≤ δ := by
      have h₃ : (u s : E) - u₁ s = (1 - ‖u₁ s‖) • (u s : E) := by
        rw [sub_smul, one_smul, huv, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 (hu₁0 s)), one_smul]
      rw [h₃, norm_smul, mem_sphere_zero_iff_norm.1 (u s).2, mul_one, Real.norm_eq_abs,
        ← hu₀1 s]
      exact (abs_norm_sub_norm_le _ _).trans (by rwa [norm_sub_rev])
    calc ‖(u s : E) - u₀ s‖ ≤ ‖(u s : E) - u₁ s‖ + ‖u₁ s - u₀ s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * δ := by linarith
  refine ⟨u, a, hus, has, fun s w => Submodule.starProjection_apply_mem _ _, fun s w h₁ h₂ => ?_,
    fun hnull => ?_⟩
  · by_contra hw
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h₃ := hlow s w rfl
    have h₄ : ‖L₀ s w‖ ≤ κ / 2 * ‖w‖ := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · change ‖normalProjection (𝓡 (j + 1)) D.immersion s (n₀ s w)‖ ≤ _
        have e : normalProjection (𝓡 (j + 1)) D.immersion s (n₀ s w) =
            normalProjection (𝓡 (j + 1)) D.immersion s
              (D.ambient.proj (D.lift s) (n₀ s w - n₁ s w)) := by
          rw [map_sub, D.proj_apply_of_mem s (hn₀t s w), map_sub]
          change _ = _ - normalProjection (𝓡 (j + 1)) D.immersion s (a s w)
          rw [h₂, sub_zero]
        have hle : ∀ z, ‖normalProjection (𝓡 (j + 1)) D.immersion s z‖ ≤ ‖z‖ := fun z => by
          have e : normalProjection (𝓡 (j + 1)) D.immersion s = (LinearMap.range
              (Framed.derivativeMap (𝓡 (j + 1)) D.immersion s).toLinearMap)ᗮ.starProjection := by
            rw [Submodule.starProjection_orthogonal, Framed.starProjection_range_eq
              (Framed.injective_derivativeMap (𝓡 (j + 1)) D.injective_immersion s)]
            rfl
          rw [e]
          exact Submodule.norm_starProjection_apply_le _ z
        rw [e]
        refine (hle _).trans ((Submodule.norm_starProjection_apply_le _ _).trans ?_)
        have h₅ : ‖n₀ s - n₁ s‖ ≤ δ := by
          rw [← dist_eq_norm, dist_comm]
          exact (hn₁ s).le
        refine ((n₀ s - n₁ s).le_of_opNorm_le h₅ w).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (min_le_left _ _).trans (by linarith)
      · change ‖⟪(u₀ s : E), w⟫‖ ≤ _
        have e : ⟪(u₀ s : E), w⟫ = ⟪(u₀ s : E) - u s, w⟫ := by
          rw [inner_sub_left, h₁, sub_zero]
        rw [e]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [norm_sub_rev]
        refine (hclose s).trans ?_
        have := min_le_left (κ / 4) (1 / 2)
        linarith
    nlinarith [mul_pos hκ hwpos]
  · have hhom : u₀.Homotopic u := by
      refine ⟨{ toFun := fun p => ⟨‖(1 - (p.1 : ℝ)) • (u₀ p.2 : E) + (p.1 : ℝ) • u₁ p.2‖⁻¹ •
                  ((1 - (p.1 : ℝ)) • (u₀ p.2 : E) + (p.1 : ℝ) • u₁ p.2),
                  mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hseg p.1 p.2))⟩
                continuous_toFun := ?_
                map_zero_left := fun s => Subtype.ext ?_
                map_one_left := fun s => Subtype.ext ?_ }⟩
      · have h : Continuous fun p : unitInterval × HandleSphere (j + 2) =>
            (1 - (p.1 : ℝ)) • (u₀ p.2 : E) + (p.1 : ℝ) • u₁ p.2 :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (hu₀c.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
              (u₁.contMDiff.continuous.comp continuous_snd))
        exact ((h.norm.inv₀ fun p => norm_ne_zero_iff.2 (hseg p.1 p.2)).smul h).subtype_mk _
      · change ‖(1 - (0 : ℝ)) • (u₀ s : E) + (0 : ℝ) • u₁ s‖⁻¹ •
          ((1 - (0 : ℝ)) • (u₀ s : E) + (0 : ℝ) • u₁ s) = u₀ s
        rw [sub_zero, one_smul, zero_smul, add_zero, hu₀1, inv_one, one_smul]
      · change ‖(1 - (1 : ℝ)) • (u₀ s : E) + (1 : ℝ) • u₁ s‖⁻¹ •
          ((1 - (1 : ℝ)) • (u₀ s : E) + (1 : ℝ) • u₁ s) = (u s : E)
        rw [sub_self, zero_smul, zero_add, one_smul, huv]
    have hnull₀ : u₀.Nullhomotopic := by
      obtain ⟨v, hv⟩ := hnull
      exact ⟨v, hhom.trans hv⟩
    obtain ⟨C, hC⟩ := hasFrame_perp_of_nullhomotopic (m := j + 1) u₀ hnull₀
    have hCperp : ∀ s v, ⟪(u₀ s : E), C s v⟫ = 0 := by
      intro s v
      have h : C s v ∈ range (ContinuousLinearMap.id ℝ E -
          (innerSL ℝ (u₀ s : E)).smulRight (u₀ s : E)) := hC.range_eq s ▸ mem_range_self v
      obtain ⟨z, hz⟩ := h
      rw [← hz]
      change ⟪(u₀ s : E), z - ⟪(u₀ s : E), z⟫ • (u₀ s : E)⟫ = 0
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀1]
      ring
    refine ⟨fun s => (n₀ s).comp (C s), hn₀c.clm_comp hC.continuous, fun s => ?_, fun s => ?_⟩
    · refine (injective_iff_map_eq_zero ((n₀ s).comp (C s))).2 fun v hv => ?_
      refine hC.injective s ((hker s (C s v) hv (hCperp s v)).trans (map_zero _).symm)
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        exact hn₀ν s (C s v)
      · rintro _ ⟨y, rfl⟩
        have h : (D.normal s y, (0 : ℝ)) ∈ range (B s) := by
          rw [hB.range_eq s]
          exact ⟨(y, 0), rfl⟩
        obtain ⟨z, hz⟩ := h
        set z' := z - ⟪(u₀ s : E), z⟫ • (u₀ s : E) with hz'
        have hz'r : z' ∈ range (C s) := by
          rw [hC.range_eq s]
          exact ⟨z, rfl⟩
        obtain ⟨v, hv⟩ := hz'r
        refine ⟨v, ?_⟩
        change n₀ s (C s v) = D.normal s y
        have h0 : n₀ s (u₀ s : E) = 0 := by
          rw [hu₀w, map_smul]
          have h1 : n₀ s (w₀ s) = 0 := congrArg Prod.fst (hsol s)
          rw [h1, smul_zero]
        rw [hv, hz', map_sub, map_smul, h0, smul_zero, sub_zero]
        exact congrArg Prod.fst hz

end NormalData

end Novikov.HomotopySphere.EvenSurgery
