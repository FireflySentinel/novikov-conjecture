module

public import Novikov.WallSurgery.Immersion.Transversal
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

noncomputable section

open Set Function Metric Module Topology Novikov.WallSurgery.Smale
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery

def SphereExtends (k : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ α : C(Sphere k, X), ∃ β : C(Disk k, X), ∀ x, β (sphereToDisk x) = α x

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {i d k N : ℕ}

theorem exists_extension_of_nullhomotopic {α : C(Sphere (i + 1), X)} (h : α.Nullhomotopic) :
    ∃ β : C(Disk (i + 1), X), ∀ x, β (sphereToDisk x) = α x := by
  obtain ⟨c, ⟨H⟩⟩ := h
  let p : C(I × Sphere (i + 1), Disk (i + 1)) :=
    ⟨fun w => ⟨(1 - (w.1 : ℝ)) • (w.2 : 𝔼 (i + 1)), by
      rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 w.2.2, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 w.1.2.2)]
      linarith [w.1.2.1]⟩, by
      refine Continuous.subtype_mk ((continuous_const.sub (continuous_subtype_val.comp
        continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)) _⟩
  have hps : Surjective p := by
    intro y
    have hy : ‖(y : 𝔼 (i + 1))‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    by_cases h0 : (y : 𝔼 (i + 1)) = 0
    · refine ⟨(1, ⟨EuclideanSpace.single 0 1, by simp⟩), Subtype.ext ?_⟩
      change (1 - ((1 : I) : ℝ)) • (EuclideanSpace.single (0 : Fin (i + 1)) (1 : ℝ)) = y
      rw [Set.Icc.coe_one, sub_self, zero_smul, h0]
    have hn : ‖(y : 𝔼 (i + 1))‖ ≠ 0 := norm_ne_zero_iff.2 h0
    refine ⟨(⟨1 - ‖(y : 𝔼 (i + 1))‖, sub_nonneg.2 hy, sub_le_self _ (norm_nonneg _)⟩,
      ⟨‖(y : 𝔼 (i + 1))‖⁻¹ • (y : 𝔼 (i + 1)), mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])⟩), Subtype.ext ?_⟩
    change (1 - (1 - ‖(y : 𝔼 (i + 1))‖)) • (‖(y : 𝔼 (i + 1))‖⁻¹ • (y : 𝔼 (i + 1))) = y
    rw [sub_sub_cancel, smul_inv_smul₀ hn]
  have hq : IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap p.continuous hps
  have hfac : FactorsThrough H.toContinuousMap p := by
    intro a b hab
    have hv : (1 - (a.1 : ℝ)) • (a.2 : 𝔼 (i + 1)) = (1 - (b.1 : ℝ)) • (b.2 : 𝔼 (i + 1)) :=
      congrArg Subtype.val hab
    have hn := congrArg norm hv
    rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 a.2.2,
      mem_sphere_zero_iff_norm.1 b.2.2, mul_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 a.1.2.2),
      Real.norm_of_nonneg (sub_nonneg.2 b.1.2.2)] at hn
    have h1 : a.1 = b.1 := Subtype.ext (by linarith)
    by_cases ha : a.1 = 1
    · have hb : b.1 = 1 := h1 ▸ ha
      change H (a.1, a.2) = H (b.1, b.2)
      rw [ha, hb, H.apply_one, H.apply_one]
      rfl
    · have hne : (1 - (a.1 : ℝ)) ≠ 0 := fun h => ha (Subtype.ext (by
        rw [Set.Icc.coe_one]
        linarith))
      rw [h1] at hv hne
      have h2 : a.2 = b.2 := Subtype.ext (smul_right_injective _ hne hv)
      rw [Prod.ext h1 h2]
  refine ⟨hq.lift H.toContinuousMap hfac, fun x => ?_⟩
  have he : p (0, x) = sphereToDisk x := by
    refine Subtype.ext ?_
    change (1 - ((0 : I) : ℝ)) • (x : 𝔼 (i + 1)) = x
    rw [Set.Icc.coe_zero, sub_zero, one_smul]
  rw [← he]
  exact (DFunLike.congr_fun (hq.lift_comp H.toContinuousMap hfac) (0, x)).trans (H.apply_zero x)

abbrev UnitVectors (d : ℕ) := sphere (0 : 𝔼 (d + 1)) 1

theorem homotopic_of_forall_segment_ne_zero {Z : Type*} [TopologicalSpace Z]
    (f g : C(Z, UnitVectors d))
    (h : ∀ z, ∀ s : I, (1 - (s : ℝ)) • (f z : 𝔼 (d + 1)) + (s : ℝ) • (g z : 𝔼 (d + 1)) ≠ 0) :
    f.Homotopic g := by
  have hc : Continuous fun w : I × Z =>
      (1 - (w.1 : ℝ)) • (f w.2 : 𝔼 (d + 1)) + (w.1 : ℝ) • (g w.2 : 𝔼 (d + 1)) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (f.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (g.continuous.comp continuous_snd)))
  have hn : ∀ w : I × Z, ‖(1 - (w.1 : ℝ)) • (f w.2 : 𝔼 (d + 1)) +
      (w.1 : ℝ) • (g w.2 : 𝔼 (d + 1))‖ ≠ 0 := fun w => norm_ne_zero_iff.2 (h w.2 w.1)
  refine ⟨{ toFun := fun w => ⟨_, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ)
              (h w.2 w.1))⟩
            continuous_toFun := ((hc.norm.inv₀ hn).smul hc).subtype_mk _
            map_zero_left := fun z => Subtype.ext ?_
            map_one_left := fun z => Subtype.ext ?_ }⟩
  · simp [mem_sphere_zero_iff_norm.1 (f z).2]
  · simp [mem_sphere_zero_iff_norm.1 (g z).2]

theorem nullhomotopic_of_lt (hid : i < d) (α : C(Sphere (i + 1), UnitVectors d)) :
    α.Nullhomotopic := by
  set F : 𝔼 (i + 1) → 𝔼 (d + 1) := fun x =>
    if hx : x = 0 then 0 else ‖x‖ • (α ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm (𝕜 := ℝ) hx)⟩ : 𝔼 (d + 1)) with hF
  have hFn : ∀ x, ‖F x‖ = ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hF, hx]
    · simp only [hF, dite_eq_right hx]
      rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 (α _).2, mul_one]
  have hFs : ∀ x : Sphere (i + 1), F x = α x := by
    intro x
    have hx : (x : 𝔼 (i + 1)) ≠ 0 := Sphere.ne_zero x
    have h1 : ‖(x : 𝔼 (i + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    simp only [hF, dite_eq_right hx, h1, inv_one, one_smul, Subtype.coe_eta]
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x = 0
    · subst hx
      have h0 : F 0 = 0 := by simp [hF]
      rw [ContinuousAt, h0]
      exact squeeze_zero_norm (fun y => (hFn y).le) tendsto_norm_zero
    · have hco : ContinuousOn F {0}ᶜ := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hr : Continuous fun y : ({0}ᶜ : Set (𝔼 (i + 1))) => ‖(y : 𝔼 (i + 1))‖⁻¹ •
            (y : 𝔼 (i + 1)) :=
          (continuous_subtype_val.norm.inv₀ fun y => norm_ne_zero_iff.2 y.2).smul
            continuous_subtype_val
        have hc : Continuous fun y : ({0}ᶜ : Set (𝔼 (i + 1))) => ‖(y : 𝔼 (i + 1))‖ •
            (α ⟨‖(y : 𝔼 (i + 1))‖⁻¹ • (y : 𝔼 (i + 1)), mem_sphere_zero_iff_norm.2
              (norm_smul_inv_norm (𝕜 := ℝ) y.2)⟩ : 𝔼 (d + 1)) :=
          continuous_subtype_val.norm.smul (continuous_subtype_val.comp
            (α.continuous.comp (hr.subtype_mk _)))
        refine hc.congr fun y => ?_
        change _ = F y.1
        simp only [hF, dite_eq_right (show (y : 𝔼 (i + 1)) ≠ 0 from y.2)]
      exact hco.continuousAt (isOpen_compl_singleton.mem_nhds hx)
  obtain ⟨G, hGs, hGF, -⟩ := hFc.exists_contDiff_approx (⊤ : ℕ∞) (continuous_const (y := (1 / 2 : ℝ)))
    fun _ => by norm_num
  have hclose : ∀ x : Sphere (i + 1), ‖G x - α x‖ < 1 / 2 := fun x => by
    have := hGF x
    rwa [dist_eq_norm, hFs] at this
  have hseg : ∀ x : Sphere (i + 1), ∀ s : I,
      (1 - (s : ℝ)) • (α x : 𝔼 (d + 1)) + (s : ℝ) • G x ≠ 0 := by
    intro x s h0
    have h1 : (α x : 𝔼 (d + 1)) = (s : ℝ) • ((α x : 𝔼 (d + 1)) - G x) := by
      rw [sub_smul, one_smul] at h0
      rw [smul_sub]
      exact (sub_eq_zero.1 (by rw [← h0]; abel))
    have h2 := congrArg norm h1
    rw [mem_sphere_zero_iff_norm.1 (α x).2, norm_smul, Real.norm_of_nonneg s.2.1,
      norm_sub_rev] at h2
    have h3 : (s : ℝ) * ‖G x - α x‖ ≤ 1 * (1 / 2) :=
      mul_le_mul s.2.2 (hclose x).le (norm_nonneg _) zero_le_one
    linarith
  have hG0 : ∀ x : Sphere (i + 1), G x ≠ 0 := fun x h0 => by
    have := hseg x 1
    rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add] at this
    exact this h0
  have hGc : Continuous fun x : Sphere (i + 1) => G x :=
    hGs.continuous.comp continuous_subtype_val
  let β : C(Sphere (i + 1), UnitVectors d) :=
    ⟨fun x => ⟨‖G x‖⁻¹ • G x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (hG0 x))⟩,
      ((hGc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hG0 x)).smul hGc).subtype_mk _⟩
  have hαβ : α.Homotopic β := by
    refine homotopic_of_forall_segment_ne_zero α β fun x s h0 => ?_
    change (1 - (s : ℝ)) • (α x : 𝔼 (d + 1)) + (s : ℝ) • (‖G x‖⁻¹ • G x) = 0 at h0
    have hGn : 0 < ‖G x‖ := norm_pos_iff.2 (hG0 x)
    have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_neg, norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 (α x).2,
      show ‖‖G x‖⁻¹ • G x‖ = 1 from mem_sphere_zero_iff_norm.1 (β x).2,
      Real.norm_of_nonneg (sub_nonneg.2 s.2.2),
      Real.norm_of_nonneg s.2.1, mul_one, mul_one] at h1
    have hs : (s : ℝ) = 1 / 2 := by linarith
    rw [hs, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← smul_add] at h0
    have h2 := (smul_eq_zero.1 h0).resolve_left (by norm_num)
    have h3 : G x = -(‖G x‖ • (α x : 𝔼 (d + 1))) := by
      have h4 := congrArg (fun z => ‖G x‖ • z) (eq_neg_of_add_eq_zero_right h2)
      simpa [smul_neg, smul_inv_smul₀ hGn.ne'] using h4
    have h5 : ‖G x - α x‖ = ‖G x‖ + 1 := by
      have h6 : G x - α x = -((‖G x‖ + 1) • (α x : 𝔼 (d + 1))) := by
        rw [add_smul, one_smul, neg_add, ← h3, sub_eq_add_neg]
      rw [h6, norm_neg, norm_smul, mem_sphere_zero_iff_norm.1 (α x).2, mul_one,
        Real.norm_of_nonneg (by positivity)]
    have := hclose x
    rw [h5] at this
    linarith
  set v : 𝔼 (i + 1) := EuclideanSpace.single 0 1 with hv
  have hv1 : ‖v‖ = 1 := by simp [hv]
  set A : ℝ × (ℝ ∙ v)ᗮ → 𝔼 (d + 1) := fun w => w.1 • G (stereoInvFunAux v (w.2 : 𝔼 (i + 1)))
    with hA
  set B : ℝ → 𝔼 (d + 1) := fun t => t • G v with hB
  have hAs : ContDiff ℝ 1 A :=
    contDiff_fst.smul ((hGs.of_le (mod_cast le_top)).comp
      ((contDiff_stereoInvFunAux (v := v)).comp
        ((ℝ ∙ v)ᗮ.subtypeL.contDiff.comp contDiff_snd)))
  have hBs : ContDiff ℝ 1 B := contDiff_id.smul contDiff_const
  have hperp : finrank ℝ (ℝ ∙ v)ᗮ = i := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_span_singleton (by
      intro h
      rw [h, norm_zero] at hv1
      exact zero_ne_one hv1), finrank_euclideanSpace_fin] at h1
    omega
  have hdim : dimH (range A ∪ range B) < finrank ℝ (𝔼 (d + 1)) := by
    rw [dimH_union, finrank_euclideanSpace_fin, max_lt_iff]
    constructor
    · refine (Differentiable.dimH_range_le (hAs.differentiable one_ne_zero)).trans_lt ?_
      rw [finrank_prod, finrank_self, hperp]
      exact_mod_cast (show 1 + i < d + 1 by omega)
    · refine (Differentiable.dimH_range_le (hBs.differentiable one_ne_zero)).trans_lt ?_
      rw [finrank_self]
      exact_mod_cast (show 1 < d + 1 by omega)
  obtain ⟨q, hq0, hq⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open
    isOpen_compl_singleton (show ({0}ᶜ : Set (𝔼 (d + 1))).Nonempty from
      ⟨EuclideanSpace.single 0 1, by
        rw [mem_compl_iff, mem_singleton_iff, ← norm_eq_zero]
        simp⟩)
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq
  set p : UnitVectors d :=
    ⟨‖q‖⁻¹ • q, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hq)⟩ with hp
  have hβp : ∀ x, β x ≠ p := by
    intro x h
    have h1 : ‖G x‖⁻¹ • G x = ‖q‖⁻¹ • q := congrArg Subtype.val h
    have h2 : q = (‖q‖ * ‖G x‖⁻¹) • G x := by
      rw [mul_smul, h1, smul_inv_smul₀ hqn.ne']
    apply hq0
    by_cases hx : (x : 𝔼 (i + 1)) = v
    · refine Or.inr ⟨‖q‖ * ‖G x‖⁻¹, ?_⟩
      change (‖q‖ * ‖G x‖⁻¹) • G v = q
      rw [← hx]
      exact h2.symm
    · refine Or.inl ⟨(‖q‖ * ‖G x‖⁻¹, (stereographic (E := 𝔼 (i + 1)) hv1
        ⟨x, x.2⟩)), ?_⟩
      have hsrc : (⟨x, x.2⟩ : sphere (0 : 𝔼 (i + 1)) 1) ∈ (stereographic hv1).source := by
        rw [stereographic_source]
        exact fun h => hx (congrArg Subtype.val h)
      have hinv := congrArg Subtype.val ((stereographic hv1).left_inv hsrc)
      change stereoInvFunAux v (stereographic hv1 ⟨x, x.2⟩ : 𝔼 (i + 1)) = x at hinv
      change (‖q‖ * ‖G x‖⁻¹) • G (stereoInvFunAux v (stereographic hv1 ⟨x, x.2⟩ :
        𝔼 (i + 1))) = q
      rw [hinv]
      exact h2.symm
  have hnp : ‖(p : 𝔼 (d + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  let c : UnitVectors d := ⟨-(p : 𝔼 (d + 1)), mem_sphere_zero_iff_norm.2 (by rw [norm_neg, hnp])⟩
  have hβc : β.Homotopic (ContinuousMap.const _ c) := by
    refine homotopic_of_forall_segment_ne_zero β _ fun x s h0 => ?_
    change (1 - (s : ℝ)) • (β x : 𝔼 (d + 1)) + (s : ℝ) • (-(p : 𝔼 (d + 1))) = 0 at h0
    rw [smul_neg, add_neg_eq_zero] at h0
    have h1 := congrArg norm h0
    rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 (β x).2, hnp,
      Real.norm_of_nonneg (sub_nonneg.2 s.2.2), Real.norm_of_nonneg s.2.1, mul_one, mul_one] at h1
    have hs : (s : ℝ) = 1 / 2 := by linarith
    rw [hs, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h0
    exact hβp x (Subtype.ext (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h0))
  exact ⟨c, hαβ.trans hβc⟩

abbrev Mono (k N : ℕ) := {A : 𝔼 k →L[ℝ] 𝔼 N // Injective A}

theorem nullhomotopic_complement (R : Submodule ℝ (𝔼 N)) (hR : finrank ℝ R = k)
    (hik : i + k + 1 < N) (w : C(Sphere (i + 1), {w : 𝔼 N // w ∉ R})) : w.Nullhomotopic := by
  have hperp : finrank ℝ Rᗮ = N - k - 1 + 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal R
    rw [finrank_euclideanSpace_fin, hR] at h1
    omega
  let e : 𝔼 (N - k - 1 + 1) ≃ₗᵢ[ℝ] Rᗮ :=
    ((stdOrthonormalBasis ℝ Rᗮ).reindex (finCongr hperp)).repr.symm
  have hπ : ∀ z : 𝔼 N, z ∉ R → Rᗮ.orthogonalProjectionOnto z ≠ 0 := fun z hz h =>
    hz (by
      have := Submodule.orthogonalProjectionOnto_eq_zero_iff.1 h
      rwa [Submodule.orthogonal_orthogonal] at this)
  have hwc : Continuous fun x => (w x : 𝔼 N) := continuous_subtype_val.comp w.continuous
  have hπc : Continuous fun x => Rᗮ.orthogonalProjectionOnto (w x : 𝔼 N) :=
    Rᗮ.orthogonalProjectionOnto.continuous.comp hwc
  have hn : ∀ x, ‖Rᗮ.orthogonalProjectionOnto (w x : 𝔼 N)‖ ≠ 0 := fun x =>
    norm_ne_zero_iff.2 (hπ _ (w x).2)
  set u : Sphere (i + 1) → Rᗮ := fun x =>
    ‖Rᗮ.orthogonalProjectionOnto (w x : 𝔼 N)‖⁻¹ • Rᗮ.orthogonalProjectionOnto (w x : 𝔼 N) with hu
  have huc : Continuous u := (hπc.norm.inv₀ hn).smul hπc
  have hun : ∀ x, ‖u x‖ = 1 := fun x => norm_smul_inv_norm (𝕜 := ℝ) (hπ _ (w x).2)
  have hnot : ∀ z : Rᗮ, z ≠ 0 → (z : 𝔼 N) ∉ R := fun z hz h => hz (by
    have : (z : 𝔼 N) ∈ R ⊓ Rᗮ := ⟨h, z.2⟩
    rw [Submodule.inf_orthogonal_eq_bot] at this
    exact Subtype.ext this)
  have hu0 : ∀ x, u x ≠ 0 := fun x h => by
    have := hun x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  let w₁ : C(Sphere (i + 1), {w : 𝔼 N // w ∉ R}) :=
    ⟨fun x => ⟨u x, hnot _ (hu0 x)⟩, (continuous_subtype_val.comp huc).subtype_mk _⟩
  have h1 : w.Homotopic w₁ := by
    have hmem : ∀ (s : I) (x : Sphere (i + 1)),
        (1 - (s : ℝ)) • (w x : 𝔼 N) + (s : ℝ) • (u x : 𝔼 N) ∉ R := by
      intro s x h
      have h2 : Rᗮ.orthogonalProjectionOnto ((1 - (s : ℝ)) • (w x : 𝔼 N) + (s : ℝ) • (u x : 𝔼 N))
          = 0 := by
        refine Submodule.orthogonalProjectionOnto_eq_zero_iff.2 ?_
        rwa [Submodule.orthogonal_orthogonal]
      rw [map_add, map_smul, map_smul,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h2
      have h3 : ((1 - (s : ℝ)) + (s : ℝ) * ‖Rᗮ.orthogonalProjectionOnto (w x : 𝔼 N)‖⁻¹) •
          Rᗮ.orthogonalProjectionOnto (w x : 𝔼 N) = 0 := by
        rw [add_smul, mul_smul]
        exact h2
      have h4 := (smul_eq_zero.1 h3).resolve_right (hπ _ (w x).2)
      have h5 : 0 < ‖Rᗮ.orthogonalProjectionOnto (w x : 𝔼 N)‖⁻¹ :=
        inv_pos.2 (norm_pos_iff.2 (hπ _ (w x).2))
      have h6 : (s : ℝ) = 0 := by
        have := mul_nonneg s.2.1 h5.le
        have := s.2.2
        have : (s : ℝ) * ‖Rᗮ.orthogonalProjectionOnto (w x : 𝔼 N)‖⁻¹ = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right h5.ne'
      rw [h6] at h4
      norm_num at h4
    refine ⟨{ toFun := fun z => ⟨_, hmem z.1 z.2⟩
              continuous_toFun := Continuous.subtype_mk
                (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
                  (hwc.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
                  (continuous_subtype_val.comp (huc.comp continuous_snd)))) _
              map_zero_left := fun x => Subtype.ext ?_
              map_one_left := fun x => Subtype.ext ?_ }⟩
    · change (1 - ((0 : I) : ℝ)) • (w x : 𝔼 N) + ((0 : I) : ℝ) • (u x : 𝔼 N) = w x
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    · change (1 - ((1 : I) : ℝ)) • (w x : 𝔼 N) + ((1 : I) : ℝ) • (u x : 𝔼 N) = u x
      rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
  let β : C(Sphere (i + 1), UnitVectors (N - k - 1)) :=
    ⟨fun x => ⟨e.symm (u x), mem_sphere_zero_iff_norm.2 (by rw [e.symm.norm_map, hun])⟩,
      (e.symm.continuous.comp huc).subtype_mk _⟩
  obtain ⟨c, hc⟩ := nullhomotopic_of_lt (show i < N - k - 1 by omega) β
  let ι : C(UnitVectors (N - k - 1), {w : 𝔼 N // w ∉ R}) :=
    ⟨fun z => ⟨e z, hnot _ fun h => by
      have := e.norm_map (z : 𝔼 (N - k - 1 + 1))
      rw [h, norm_zero, mem_sphere_zero_iff_norm.1 z.2] at this
      exact zero_ne_one this⟩,
      (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have h2 : ι.comp β = w₁ := by
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    change (e (e.symm (u x)) : 𝔼 N) = u x
    rw [e.apply_symm_apply]
  have h3 := (ContinuousMap.Homotopic.refl ι).comp hc
  rw [h2] at h3
  exact ⟨ι c, h1.trans h3⟩

def initCoords (k : ℕ) : 𝔼 (k + 1) →L[ℝ] 𝔼 k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => x i.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def lastCoord (k : ℕ) : 𝔼 (k + 1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last k)

theorem initCoords_coordinateInclusion (x : 𝔼 k) :
    initCoords k (coordinateInclusion k (k + 1) x) = x := by
  ext i
  change (if h : (i.castSucc : ℕ) < k then x ⟨(i.castSucc : ℕ), h⟩ else 0) = x i
  rw [dite_eq_left (show (i.castSucc : ℕ) < k from i.isLt)]
  rfl

theorem lastCoord_coordinateInclusion (x : 𝔼 k) :
    lastCoord k (coordinateInclusion k (k + 1) x) = 0 := by
  change (if h : (Fin.last k : ℕ) < k then x ⟨(Fin.last k : ℕ), h⟩ else 0) = 0
  rw [dite_eq_right (by simp)]

theorem lastCoord_single : lastCoord k (EuclideanSpace.single (Fin.last k) 1) = 1 := by
  simp [lastCoord]

theorem initCoords_single : initCoords k (EuclideanSpace.single (Fin.last k) 1) = 0 := by
  ext i
  change (EuclideanSpace.single (Fin.last k) (1 : ℝ) : 𝔼 (k + 1)) i.castSucc = 0
  simp [Fin.castSucc_ne_last]

theorem coordinateInclusion_initCoords (x : 𝔼 (k + 1)) :
    coordinateInclusion k (k + 1) (initCoords k x) +
      lastCoord k x • EuclideanSpace.single (Fin.last k) 1 = x := by
  ext j
  change (if h : (j : ℕ) < k then x (Fin.castSucc ⟨(j : ℕ), h⟩) else 0) +
    x (Fin.last k) * (EuclideanSpace.single (Fin.last k) (1 : ℝ) : 𝔼 (k + 1)) j = x j
  by_cases hj : (j : ℕ) < k
  · have hne : j ≠ Fin.last k := fun h => by
      rw [h, Fin.val_last] at hj
      exact lt_irrefl k hj
    rw [dite_eq_left hj]
    simp [hne]
  · have he : j = Fin.last k := Fin.ext (by
      have := j.isLt
      rw [Fin.val_last]
      omega)
    subst he
    rw [dite_eq_right hj]
    simp

def adjoinColumn (B : 𝔼 k →L[ℝ] 𝔼 N) (v : 𝔼 N) : 𝔼 (k + 1) →L[ℝ] 𝔼 N :=
  B ∘L initCoords k + (lastCoord k).smulRight v

theorem adjoinColumn_comp (B : 𝔼 k →L[ℝ] 𝔼 N) (v : 𝔼 N) :
    adjoinColumn B v ∘L coordinateInclusion k (k + 1) = B := by
  ext1 x
  change B (initCoords k (coordinateInclusion k (k + 1) x)) +
    lastCoord k (coordinateInclusion k (k + 1) x) • v = B x
  rw [initCoords_coordinateInclusion, lastCoord_coordinateInclusion, zero_smul, add_zero]

theorem adjoinColumn_single (B : 𝔼 k →L[ℝ] 𝔼 N) (v : 𝔼 N) :
    adjoinColumn B v (EuclideanSpace.single (Fin.last k) 1) = v := by
  change B (initCoords k (EuclideanSpace.single (Fin.last k) 1)) +
    lastCoord k (EuclideanSpace.single (Fin.last k) 1) • v = v
  rw [initCoords_single, lastCoord_single, map_zero, zero_add, one_smul]

theorem adjoinColumn_eq (A : 𝔼 (k + 1) →L[ℝ] 𝔼 N) :
    adjoinColumn (A ∘L coordinateInclusion k (k + 1))
      (A (EuclideanSpace.single (Fin.last k) 1)) = A := by
  ext1 x
  change A (coordinateInclusion k (k + 1) (initCoords k x)) +
    lastCoord k x • A (EuclideanSpace.single (Fin.last k) 1) = A x
  rw [← map_smul, ← map_add, coordinateInclusion_initCoords]

theorem injective_adjoinColumn {B : 𝔼 k →L[ℝ] 𝔼 N} (hB : Injective B) {v : 𝔼 N}
    (hv : v ∉ LinearMap.range (B : 𝔼 k →ₗ[ℝ] 𝔼 N)) : Injective (adjoinColumn B v) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  change B (initCoords k x) + lastCoord k x • v = 0 at hx
  have hl : lastCoord k x = 0 := by
    by_contra hl
    refine hv ⟨-(lastCoord k x)⁻¹ • initCoords k x, ?_⟩
    change B (-(lastCoord k x)⁻¹ • initCoords k x) = v
    rw [map_smul, eq_neg_of_add_eq_zero_left hx, smul_neg, neg_smul, neg_neg, inv_smul_smul₀ hl]
  rw [hl, zero_smul, add_zero] at hx
  have hi : initCoords k x = 0 := hB (hx.trans (map_zero B).symm)
  have := coordinateInclusion_initCoords x
  rwa [hi, hl, map_zero, zero_smul, add_zero, eq_comm] at this

theorem sphereExtends_mono (h : i + k < N) : SphereExtends (i + 1) (Mono k N) := by
  induction k with
  | zero =>
    intro α
    have h0 : ∀ A : 𝔼 0 →L[ℝ] 𝔼 N, A = 0 := fun A => by
      ext1 x
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    have hi : Injective (0 : 𝔼 0 →L[ℝ] 𝔼 N) := fun x y _ => Subsingleton.elim x y
    exact ⟨ContinuousMap.const _ ⟨0, hi⟩, fun x => Subtype.ext (h0 _).symm⟩
  | succ k ih =>
    intro α
    have hαc : Continuous fun x => (α x).1 := continuous_subtype_val.comp α.continuous
    let α₁ : C(Sphere (i + 1), Mono k N) :=
      ⟨fun x => ⟨(α x).1 ∘L coordinateInclusion k (k + 1),
        (α x).2.comp (coordinateInclusion_injective (Nat.lt_succ_self k))⟩,
        (hαc.clm_comp continuous_const).subtype_mk _⟩
    obtain ⟨β, hβ⟩ := ih (by omega) α₁
    have hβc : Continuous fun y => (β y).1 := continuous_subtype_val.comp β.continuous
    have hmem : ∀ (s : I) (x : Disk (i + 1)),
        (s : ℝ) • (x : 𝔼 (i + 1)) ∈ closedBall (0 : 𝔼 (i + 1)) 1 := by
      intro s x
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg s.2.1]
      exact (mul_le_mul s.2.2 (mem_closedBall_zero_iff.1 x.2) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    have : CompactSpace (Disk (i + 1)) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    set A : Disk (i + 1) × I → 𝔼 k →L[ℝ] 𝔼 N :=
      fun w => (β ⟨(w.2 : ℝ) • (w.1 : 𝔼 (i + 1)), hmem w.2 w.1⟩).1 with hA
    have hAc : Continuous A := hβc.comp (((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
    obtain ⟨U, hUc, hUi, hUA, -, -⟩ := exists_frameTransport A hAc fun w => (β _).2
    have hu : ∀ x : Disk (i + 1), IsUnit (U (x, 1)) := fun x =>
      ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hUi _,
        (LinearMap.injective_iff_surjective
          (f := (U (x, 1) : 𝔼 N →ₗ[ℝ] 𝔼 N))).1 (hUi _)⟩
    set W : Disk (i + 1) → 𝔼 N →L[ℝ] 𝔼 N := fun x => Ring.inverse (U (x, 1)) with hW
    have hWc : Continuous W := by
      refine continuous_iff_continuousAt.2 fun x => ?_
      obtain ⟨v, hv⟩ := hu x
      have h1 := NormedRing.inverse_continuousAt v
      rw [hv] at h1
      exact h1.comp_of_eq (hUc.comp (continuous_id.prodMk continuous_const)).continuousAt rfl
    have hUW : ∀ x v, U (x, 1) (W x v) = v := fun x v =>
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu x)) v
    have hWU : ∀ x v, W x (U (x, 1) v) = v := fun x v =>
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu x)) v
    set z : Disk (i + 1) := ⟨0, mem_closedBall_self zero_le_one⟩ with hz
    have hA0 : ∀ x, A (x, 0) = (β z).1 := fun x => by
      refine congrArg (fun y => (β y).1) (Subtype.ext ?_)
      change ((0 : I) : ℝ) • (x : 𝔼 (i + 1)) = 0
      rw [Set.Icc.coe_zero, zero_smul]
    have hA1 : ∀ x, A (x, 1) = (β x).1 := fun x => by
      refine congrArg (fun y => (β y).1) (Subtype.ext ?_)
      change ((1 : I) : ℝ) • (x : 𝔼 (i + 1)) = x
      rw [Set.Icc.coe_one, one_smul]
    have hT : ∀ x, U (x, 1) ∘L (β z).1 = (β x).1 := fun x => by
      rw [← hA0 x, ← hA1 x]
      exact hUA x 1
    set R : Submodule ℝ (𝔼 N) := LinearMap.range ((β z).1 : 𝔼 k →ₗ[ℝ] 𝔼 N) with hR
    have hRk : finrank ℝ R = k := by
      rw [hR, LinearMap.finrank_range_of_inj (f := ((β z).1 : 𝔼 k →ₗ[ℝ] 𝔼 N)) (β z).2,
        finrank_euclideanSpace_fin]
    have hrange : ∀ x v, v ∈ LinearMap.range ((β x).1 : 𝔼 k →ₗ[ℝ] 𝔼 N) ↔ W x v ∈ R := by
      intro x v
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨a, ?_⟩
        change (β z).1 a = W x ((β x).1 a)
        rw [← hT x]
        exact (hWU x _).symm
      · rintro ⟨a, ha⟩
        refine ⟨a, ?_⟩
        change (β x).1 a = v
        rw [← hT x]
        change U (x, 1) ((β z).1 a) = v
        rw [show (β z).1 a = W x v from ha, hUW]
    set e : 𝔼 (k + 1) := EuclideanSpace.single (Fin.last k) 1 with he
    have hβS : ∀ y, (β (sphereToDisk y)).1 = (α y).1 ∘L coordinateInclusion k (k + 1) :=
      fun y => congrArg Subtype.val (hβ y)
    have hcol : ∀ y : Sphere (i + 1), W (sphereToDisk y) ((α y).1 e) ∉ R := by
      intro y hmemR
      obtain ⟨a, ha⟩ := (hrange (sphereToDisk y) ((α y).1 e)).2 hmemR
      change (β (sphereToDisk y)).1 a = (α y).1 e at ha
      rw [hβS] at ha
      have h1 : coordinateInclusion k (k + 1) a = e := (α y).2 ha
      have h2 := congrArg (lastCoord k) h1
      rw [lastCoord_coordinateInclusion, lastCoord_single] at h2
      exact zero_ne_one h2
    let w : C(Sphere (i + 1), {w : 𝔼 N // w ∉ R}) :=
      ⟨fun y => ⟨_, hcol y⟩, Continuous.subtype_mk
        ((hWc.comp sphereToDisk.continuous).clm_apply (hαc.clm_apply continuous_const)) _⟩
    obtain ⟨w', hw'⟩ := exists_extension_of_nullhomotopic
      (nullhomotopic_complement R hRk (by omega : i + k + 1 < N) w)
    set v : Disk (i + 1) → 𝔼 N := fun x => U (x, 1) (w' x).1 with hv
    have hvc : Continuous v := (hUc.comp (continuous_id.prodMk continuous_const)).clm_apply
      (continuous_subtype_val.comp w'.continuous)
    have hvR : ∀ x, v x ∉ LinearMap.range ((β x).1 : 𝔼 k →ₗ[ℝ] 𝔼 N) := fun x h => by
      rw [hrange] at h
      change W x (U (x, 1) (w' x).1) ∈ R at h
      rw [hWU] at h
      exact (w' x).2 h
    have hc : Continuous fun x => adjoinColumn (β x).1 (v x) := by
      refine (hβc.clm_comp continuous_const).add ?_
      exact ((ContinuousLinearMap.smulRightL ℝ (𝔼 (k + 1)) (𝔼 N)) (lastCoord k)).continuous.comp hvc
    refine ⟨⟨fun x => ⟨_, injective_adjoinColumn (β x).2 (hvR x)⟩, hc.subtype_mk _⟩,
      fun y => Subtype.ext ?_⟩
    change adjoinColumn (β (sphereToDisk y)).1 (v (sphereToDisk y)) = (α y).1
    have h1 : v (sphereToDisk y) = (α y).1 e := by
      change U (sphereToDisk y, 1) (w' (sphereToDisk y)).1 = _
      rw [hw' y]
      exact hUW _ _
    rw [hβS, h1, adjoinColumn_eq]

end Novikov.WallSurgery
