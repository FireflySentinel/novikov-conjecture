module

public import Novikov.WallSurgery.Immersion.Smale.Families
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n : ℕ}

def normalProjection (L : 𝔼 k →L[ℝ] 𝔼 n) : 𝔼 n →L[ℝ] 𝔼 n :=
  ContinuousLinearMap.id ℝ (𝔼 n) -
    L ∘L Ring.inverse (ContinuousLinearMap.adjoint L ∘L L) ∘L ContinuousLinearMap.adjoint L

theorem isUnit_adjoint_comp {L : 𝔼 k →L[ℝ] 𝔼 n} (hL : Injective L) :
    IsUnit (ContinuousLinearMap.adjoint L ∘L L) := by
  have h : Injective (ContinuousLinearMap.adjoint L ∘L L) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => hL ?_
    have h0 : inner ℝ (L x) (L x) = (0 : ℝ) := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      change inner ℝ ((ContinuousLinearMap.adjoint L ∘L L) x) x = (0 : ℝ)
      rw [hx, inner_zero_left]
    rw [inner_self_eq_zero.1 h0, map_zero]
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨h, ?_⟩
  exact (LinearMap.injective_iff_surjective
    (f := ((ContinuousLinearMap.adjoint L ∘L L : 𝔼 k →L[ℝ] 𝔼 k) : 𝔼 k →ₗ[ℝ] 𝔼 k))).1 h

theorem adjoint_normalProjection {L : 𝔼 k →L[ℝ] 𝔼 n} (hL : Injective L) (v : 𝔼 n) :
    ContinuousLinearMap.adjoint L (normalProjection L v) = 0 := by
  have h := Ring.mul_inverse_cancel _ (isUnit_adjoint_comp hL)
  have h' := DFunLike.congr_fun h (ContinuousLinearMap.adjoint L v)
  change ContinuousLinearMap.adjoint L (L (Ring.inverse (ContinuousLinearMap.adjoint L ∘L L)
    (ContinuousLinearMap.adjoint L v))) = ContinuousLinearMap.adjoint L v at h'
  change ContinuousLinearMap.adjoint L (v - L (Ring.inverse (ContinuousLinearMap.adjoint L ∘L L)
    (ContinuousLinearMap.adjoint L v))) = 0
  rw [map_sub, h', sub_self]

theorem normalProjection_eq_self {L : 𝔼 k →L[ℝ] 𝔼 n} {v : 𝔼 n}
    (h : ContinuousLinearMap.adjoint L v = 0) : normalProjection L v = v := by
  change v - L (Ring.inverse (ContinuousLinearMap.adjoint L ∘L L)
    (ContinuousLinearMap.adjoint L v)) = v
  rw [h, map_zero, map_zero, sub_zero]

theorem exists_unit_normal (h : k < n) {L : 𝔼 k →L[ℝ] 𝔼 n} (hL : Injective L) :
    ∃ v : 𝔼 n, ‖v‖ = 1 ∧ ContinuousLinearMap.adjoint L v = 0 := by
  have hne : ∃ w : 𝔼 n, normalProjection L w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hs : Surjective L := fun w =>
      ⟨Ring.inverse (ContinuousLinearMap.adjoint L ∘L L) (ContinuousLinearMap.adjoint L w),
        (sub_eq_zero.1 (hcon w)).symm⟩
    have := LinearMap.finrank_le_finrank_of_injective
      (f := (LinearEquiv.ofBijective (L : 𝔼 k →ₗ[ℝ] 𝔼 n) ⟨hL, hs⟩).symm.toLinearMap)
      (LinearEquiv.injective _)
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨w, hw⟩ := hne
  refine ⟨‖normalProjection L w‖⁻¹ • normalProjection L w, norm_smul_inv_norm hw, ?_⟩
  rw [map_smul, adjoint_normalProjection hL, smul_zero]

theorem contDiffAt_normalProjection {L : 𝔼 k →L[ℝ] 𝔼 n} (hL : Injective L) :
    ContDiffAt ℝ ∞ normalProjection L := by
  have hadj : ContDiff ℝ ∞ fun L : 𝔼 k →L[ℝ] 𝔼 n => ContinuousLinearMap.adjoint L :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := 𝔼 k) (F := 𝔼 n)).toLinearIsometry
      |>.toContinuousLinearMap.contDiff
  have hcomp : ContDiffAt ℝ ∞ (fun L : 𝔼 k →L[ℝ] 𝔼 n => ContinuousLinearMap.adjoint L ∘L L) L :=
    (hadj.clm_comp contDiff_id).contDiffAt
  obtain ⟨u, hu⟩ := isUnit_adjoint_comp hL
  have hinv : ContDiffAt ℝ ∞
      (fun L : 𝔼 k →L[ℝ] 𝔼 n => Ring.inverse (ContinuousLinearMap.adjoint L ∘L L)) L := by
    have h := contDiffAt_ringInverse ℝ (n := ∞) u
    rw [hu] at h
    exact ContDiffAt.comp (f := fun L : 𝔼 k →L[ℝ] 𝔼 n => ContinuousLinearMap.adjoint L ∘L L) L h
      hcomp
  exact contDiffAt_const.sub (contDiffAt_id.clm_comp (hinv.clm_comp hadj.contDiffAt))

theorem exists_normalField {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] (hkn : k < n)
    {s : Set (𝔼 k)} (hs : IsCompact s) {L : ℝ × Q → 𝔼 k → 𝔼 k →L[ℝ] 𝔼 n}
    (hL : SmoothFamily L s) (hinj : ∀ q, ∀ x ∈ s, Injective (L q x)) {L₀ : 𝔼 k →L[ℝ] 𝔼 n}
    (hL₀ : Injective L₀) (h₀ : ∀ q, ∀ x ∈ s, L (0, q) x = L₀) :
    ∃ u : Q → 𝔼 k → 𝔼 n, SmoothFamily u s ∧ (∀ q, ∀ x ∈ s, ‖u q x‖ = 1) ∧
      ∀ q, ∀ x ∈ s, ∀ w, inner ℝ (u q x) (L (1, q) x w) = (0 : ℝ) := by
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs
  have hNc : Continuous fun z : I × Q × s => normalProjection (L ((z.1 : ℝ), z.2.1) z.2.2) := by
    have hm : Continuous fun z : I × Q × s => L ((z.1 : ℝ), z.2.1) z.2.2 :=
      hL.continuousOn_eval.comp_continuous
        (f := fun z : I × Q × s => (((z.1 : ℝ), z.2.1), (z.2.2 : 𝔼 k))) (by fun_prop)
        fun z => ⟨mem_univ _, z.2.2.2⟩
    exact continuous_iff_continuousAt.2 fun z =>
      (contDiffAt_normalProjection (hinj _ _ z.2.2.2)).continuousAt.comp_of_eq hm.continuousAt rfl
  let N : I → C(Q × s, 𝔼 n →L[ℝ] 𝔼 n) := fun a =>
    ⟨fun z => normalProjection (L ((a : ℝ), z.1) z.2), hNc.comp (Continuous.prodMk_right a)⟩
  have hN : Continuous N := ContinuousMap.continuous_of_continuous_uncurry N hNc
  have huc : UniformContinuous N := CompactSpace.uniformContinuous_of_continuous hN
  obtain ⟨δ, hδ, hclose⟩ := (Metric.uniformContinuous_iff (α := I)
    (β := C(Q × s, 𝔼 n →L[ℝ] 𝔼 n)) (f := N)).1 huc 1 one_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hM0 : (0 : ℝ) < M := lt_trans (one_div_pos.2 hδ) hM
  have hstep : (M : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ hM0 hδ, ← one_div]
    exact hM
  have key : ∀ i ≤ M, ∃ u : Q → 𝔼 k → 𝔼 n, SmoothFamily u s ∧ (∀ q, ∀ x ∈ s, ‖u q x‖ = 1) ∧
      ∀ q, ∀ x ∈ s, ContinuousLinearMap.adjoint (L ((i : ℝ) / M, q) x) (u q x) = 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨v, hv1, hv0⟩ := exists_unit_normal hkn hL₀
      refine ⟨fun _ _ => v, SmoothFamily.param continuous_const, fun _ _ _ => hv1,
        fun q x hx => ?_⟩
      rw [Nat.cast_zero, zero_div, h₀ q x hx]
      exact hv0
    | succ i ih =>
      intro hi
      obtain ⟨u, hu, hu1, hu0⟩ := ih (Nat.le_of_succ_le hi)
      set a : ℝ := (i : ℝ) / M with ha
      set b : ℝ := ((i + 1 : ℕ) : ℝ) / M with hb
      have hmem : ∀ j : ℕ, j ≤ M → (j : ℝ) / M ∈ Icc (0 : ℝ) 1 := fun j hj =>
        ⟨by positivity, (div_le_one hM0).2 (by exact_mod_cast hj)⟩
      have ham : a ∈ Icc (0 : ℝ) 1 := hmem i (Nat.le_of_succ_le hi)
      have hbm : b ∈ Icc (0 : ℝ) 1 := hmem (i + 1) hi
      have hab : dist (⟨a, ham⟩ : I) ⟨b, hbm⟩ < δ := by
        have he : b - a = (M : ℝ)⁻¹ := by
          rw [ha, hb]
          push_cast
          ring
        change dist a b < δ
        rw [dist_comm, Real.dist_eq, he, abs_of_pos (inv_pos.2 hM0)]
        exact hstep
      have hne : ∀ q, ∀ x ∈ s, normalProjection (L (b, q) x) (u q x) ≠ 0 := by
        intro q x hx h0
        have h1 : dist (N ⟨a, ham⟩ (q, ⟨x, hx⟩)) (N ⟨b, hbm⟩ (q, ⟨x, hx⟩)) < 1 :=
          (ContinuousMap.dist_apply_le_dist _).trans_lt (hclose hab)
        rw [dist_eq_norm] at h1
        change ‖normalProjection (L (a, q) x) - normalProjection (L (b, q) x)‖ < 1 at h1
        have h2 := (normalProjection (L (a, q) x) - normalProjection (L (b, q) x)).le_opNorm (u q x)
        have h3 : normalProjection (L (a, q) x) (u q x) = u q x :=
          normalProjection_eq_self (hu0 q x hx)
        rw [sub_apply, hu1 q x hx, mul_one, h3, h0, sub_zero, hu1 q x hx] at h2
        exact absurd (h2.trans_lt h1) (lt_irrefl _)
      have hP : SmoothFamily (fun q x => normalProjection (L (b, q) x)) s :=
        (hL.reindex (φ := fun q : Q => (b, q)) (by fun_prop)).map
          (t := {A | Injective A}) (fun _ hA => contDiffAt_normalProjection hA)
          fun q x hx => hinj _ x hx
      have hw := hP.clm_apply hu
      have hnw := (hw.norm hne).inv fun q x hx => norm_ne_zero_iff.2 (hne q x hx)
      refine ⟨fun q x => ‖normalProjection (L (b, q) x) (u q x)‖⁻¹ •
        normalProjection (L (b, q) x) (u q x), hnw.smul hw,
        fun q x hx => norm_smul_inv_norm (hne q x hx), fun q x hx => ?_⟩
      rw [map_smul, adjoint_normalProjection (hinj _ x hx), smul_zero]
  obtain ⟨u, hu, hu1, hu0⟩ := key M le_rfl
  refine ⟨u, hu, hu1, fun q x hx w => ?_⟩
  have h := hu0 q x hx
  rw [div_self hM0.ne'] at h
  rw [← ContinuousLinearMap.adjoint_inner_left, h, inner_zero_left]

end Novikov.WallSurgery.Smale
