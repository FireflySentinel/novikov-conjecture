module

public import Novikov.SmoothCobordism.Whitney.MetricForms
public import Novikov.SmoothCobordism.Whitney.ArcTube

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]

namespace Ambient

variable (A : Ambient EV V)

local notation "RN" => EuclideanSpace ℝ (Fin A.N)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def tangentMap (κ : P → V) (z : P) : P →L[ℝ] RN := fderiv ℝ (A.e ∘ κ) z

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] [FiniteDimensional ℝ P] in
theorem contDiffOn_comp_e {κ : P → V} {U : Set P}
    (hκ : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, EV) ∞ κ U) : ContDiffOn ℝ ∞ (A.e ∘ κ) U :=
  contMDiffOn_iff_contDiffOn.mp (A.contMDiff.comp_contMDiffOn hκ)

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] [FiniteDimensional ℝ P] in
theorem tangentMap_mem {κ : P → V} {U : Set P} (hU : IsOpen U)
    (hκ : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, EV) ∞ κ U) {z : P} (hz : z ∈ U) (u : P) :
    A.tangentMap κ z u ∈ A.tangent (κ z) := by
  have h := mfderiv_comp (I := 𝓘(ℝ, P)) (I' := 𝓘(ℝ, EV)) (I'' := 𝓘(ℝ, RN)) z (g := A.e) (f := κ)
    (A.contMDiff.mdifferentiableAt (by simp))
    ((hκ.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  have h1 := DFunLike.congr_fun h u
  exact ⟨_, h1.symm⟩

theorem exists_normalFrame {B : V → RN →L[ℝ] RN →L[ℝ] ℝ} (hB : A.IsForm B) {κ : P → V}
    {U : Set P} (hU : IsOpen U) (hκ : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, EV) ∞ κ U)
    (himm : ∀ z ∈ U, Injective (A.tangentMap κ z)) {c : P → P} (hc : ContDiff ℝ ∞ c)
    (hcU : ∀ z, c z ∈ U) {O : Set P} (hO : IsOpen O) (hstar : StarConvex ℝ 0 O)
    (hcO : ∀ z ∈ O, c z = z) {s : ℕ} (hs : finrank ℝ EV = finrank ℝ P + s) :
    ∃ n : P → EuclideanSpace ℝ (Fin s) →L[ℝ] RN, ContDiff ℝ ∞ n ∧ ∀ z ∈ O, Injective (n z) ∧
      (∀ w, n z w ∈ A.tangent (κ z)) ∧ (∀ w u, B (κ z) (A.tangentMap κ z u) (n z w) = 0) ∧
      ∀ ξ ∈ A.tangent (κ z), (∀ u, B (κ z) (A.tangentMap κ z u) ξ = 0) → ∃ w, n z w = ξ := by
  set m := finrank ℝ P with hm
  let L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  set bs := EuclideanSpace.basisFun (Fin A.N) ℝ with hbs
  set G : V → RN →L[ℝ] RN := fun x =>
    ∑ i, ((ContinuousLinearMap.apply ℝ ℝ (bs i)).comp (B x)).smulRight (bs i) with hG
  have hGB : ∀ x a b, ⟪G x a, b⟫ = B x a b := by
    intro x a b
    have h : G x a = ∑ i, B x a (bs i) • bs i := by
      simp only [hG, sum_apply]
      rfl
    rw [h, sum_inner]
    conv_rhs => rw [← bs.sum_repr' b]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, map_smul, smul_eq_mul, mul_comm]
  set D : P → EuclideanSpace ℝ (Fin m) →L[ℝ] RN := fun z =>
    (A.tangentMap κ (c z)).comp (L : EuclideanSpace ℝ (Fin m) →L[ℝ] P) with hD
  have hDc : ContDiff ℝ ∞ D := by
    have h1 : ContDiffOn ℝ ∞ (A.tangentMap κ) U :=
      (A.contDiffOn_comp_e hκ).fderiv_of_isOpen hU (by simp)
    exact ((h1.comp_contDiff hc hcU).clm_comp contDiff_const)
  set Gz : P → RN →L[ℝ] RN := fun z => G (κ (c z)) with hGz
  have hκc : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, EV) ∞ (κ ∘ c) :=
    hκ.comp_contMDiff hc.contMDiff hcU
  have hGc : ContDiff ℝ ∞ Gz := by
    have h1 : ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, RN →L[ℝ] RN →L[ℝ] ℝ) ∞ (B ∘ (κ ∘ c)) :=
      hB.contMDiff.comp hκc
    exact ContDiff.sum fun i _ => (contDiff_const.clm_comp h1.contDiff).smulRight contDiff_const
  set gram : P → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) := fun z =>
    (ContinuousLinearMap.adjoint (D z)).comp ((Gz z).comp (D z)) with hgram
  set proj : P → RN →L[ℝ] RN := fun z => A.proj (κ (c z)) with hproj
  have hprojc : ContDiff ℝ ∞ proj := (A.contMDiff_proj.comp hκc).contDiff
  have hDT : ∀ z w, D z w ∈ A.tangent (κ (c z)) := fun z w =>
    A.tangentMap_mem hU hκ (hcU z) _
  have hDinj : ∀ z, Injective (D z) := fun z => (himm _ (hcU z)).comp L.injective
  have hadj : ∀ z w ξ, ⟪ContinuousLinearMap.adjoint (D z) (Gz z ξ), w⟫ = B (κ (c z)) ξ (D z w) := by
    intro z w ξ
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact hGB _ _ _
  have hinv : ∀ z, (gram z).IsInvertible := by
    intro z
    have hinj : Injective (gram z) := by
      refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
      by_contra h
      have h1 : D z w ≠ 0 := fun h2 => h (hDinj z (h2.trans (map_zero _).symm))
      have h2 := hB.pos _ _ (hDT z w) h1
      have h3 := hadj z w (D z w)
      change ⟪gram z w, w⟫ = _ at h3
      rw [hw, inner_zero_left] at h3
      exact h2.ne h3
    exact ⟨(LinearEquiv.ofInjectiveEndo (gram z : _ →ₗ[ℝ] _) hinj).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  have hgramc : ContDiff ℝ ∞ gram := by
    have hadjc : ContDiff ℝ ∞ fun z => ContinuousLinearMap.adjoint (D z) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))
        (F := RN)).toContinuousLinearEquiv.contDiff.comp hDc
    exact hadjc.clm_comp (hGc.clm_comp hDc)
  have hinvc : ContDiff ℝ ∞ fun z => (gram z).inverse := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    obtain ⟨e, he⟩ := hinv z
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (gram z) := he ▸ contDiffAt_map_inverse e
    exact h1.comp z hgramc.contDiffAt
  set P1 : P → RN →L[ℝ] RN := fun z =>
    (D z).comp ((gram z).inverse.comp ((ContinuousLinearMap.adjoint (D z)).comp
      ((Gz z).comp (proj z)))) with hP1
  have hP1c : ContDiff ℝ ∞ P1 := by
    have hadjc : ContDiff ℝ ∞ fun z => ContinuousLinearMap.adjoint (D z) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m))
        (F := RN)).toContinuousLinearEquiv.contDiff.comp hDc
    exact hDc.clm_comp (hinvc.clm_comp (hadjc.clm_comp (hGc.clm_comp hprojc)))
  set Q : P → RN →L[ℝ] RN := fun z => proj z - P1 z with hQ
  have hQc : ContDiff ℝ ∞ Q := hprojc.sub hP1c
  have hpT : ∀ z, ∀ ξ ∈ A.tangent (κ (c z)), proj z ξ = ξ := fun z ξ hξ =>
    Submodule.starProjection_eq_self_iff.mpr hξ
  have hpm : ∀ z ξ, proj z ξ ∈ A.tangent (κ (c z)) := fun z ξ =>
    Submodule.starProjection_apply_mem _ _
  have hP1m : ∀ z ξ, P1 z ξ ∈ A.tangent (κ (c z)) := fun z ξ => hDT z _
  have hP1D : ∀ z w, P1 z (D z w) = D z w := by
    intro z w
    change D z ((gram z).inverse (ContinuousLinearMap.adjoint (D z) (Gz z (proj z (D z w))))) = D z w
    rw [hpT z _ (hDT z w)]
    exact congrArg (D z) ((hinv z).inverse_apply_self w)
  have hP1P1 : ∀ z ξ, P1 z (P1 z ξ) = P1 z ξ := fun z ξ => hP1D z _
  have hP1p : ∀ z ξ, P1 z (proj z ξ) = P1 z ξ := by
    intro z ξ
    change D z ((gram z).inverse (ContinuousLinearMap.adjoint (D z) (Gz z (proj z (proj z ξ))))) = _
    rw [hpT z _ (hpm z ξ)]
    rfl
  have hQQ : ∀ z, Q z ∘L Q z = Q z := by
    intro z
    refine ContinuousLinearMap.ext fun ξ => ?_
    change (proj z - P1 z) ((proj z - P1 z) ξ) = (proj z - P1 z) ξ
    simp only [sub_apply, map_sub, hpT z _ (hpm z ξ), hpT z _ (hP1m z ξ), hP1p, hP1P1]
    abel
  have hrange : ∀ z ξ, ξ ∈ LinearMap.range (Q z).toLinearMap ↔
      ξ ∈ A.tangent (κ (c z)) ∧ ∀ w, B (κ (c z)) ξ (D z w) = 0 := by
    intro z ξ
    constructor
    · rintro ⟨η, rfl⟩
      change (proj z - P1 z) η ∈ _ ∧ ∀ w, B (κ (c z)) ((proj z - P1 z) η) (D z w) = 0
      rw [sub_apply]
      refine ⟨Submodule.sub_mem _ (hpm z η) (hP1m z η), fun w => ?_⟩
      rw [← hadj]
      have h : ContinuousLinearMap.adjoint (D z) (Gz z (proj z η - P1 z η)) = 0 := by
        rw [map_sub, map_sub, sub_eq_zero]
        exact ((hinv z).self_apply_inverse _).symm
      rw [h, inner_zero_left]
    · rintro ⟨hξ, h⟩
      refine ⟨ξ, ?_⟩
      change (proj z - P1 z) ξ = ξ
      have h1 : ContinuousLinearMap.adjoint (D z) (Gz z ξ) = 0 := by
        refine ext_inner_right ℝ fun w => ?_
        rw [hadj, h w, inner_zero_left]
      have h2 : P1 z ξ = 0 := by
        change D z ((gram z).inverse (ContinuousLinearMap.adjoint (D z) (Gz z (proj z ξ)))) = 0
        rw [hpT z ξ hξ, h1, map_zero, map_zero]
      rw [sub_apply, hpT z ξ hξ, h2, sub_zero]
  have hdimT : ∀ y, finrank ℝ (A.tangent y) = m + s := by
    intro y
    rw [← hs]
    exact LinearMap.finrank_range_of_inj (A.injective_mfderiv y)
  have hfin : finrank ℝ (LinearMap.range (Q 0).toLinearMap) = s := by
    have hDr : finrank ℝ (LinearMap.range (D 0).toLinearMap) = m := by
      rw [LinearMap.finrank_range_of_inj (f := (D 0).toLinearMap) (hDinj 0),
        finrank_euclideanSpace_fin]
    have hinf : LinearMap.range (D 0).toLinearMap ⊓ LinearMap.range (Q 0).toLinearMap = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun ξ hξ => ?_
      obtain ⟨⟨w, rfl⟩, h2⟩ := hξ
      have h3 := ((hrange 0 _).mp h2).2 w
      change D 0 w = 0
      by_contra h
      exact (hB.pos _ _ (hDT 0 w) h).ne' h3
    have hsup : LinearMap.range (D 0).toLinearMap ⊔ LinearMap.range (Q 0).toLinearMap =
        A.tangent (κ (c 0)) := by
      refine le_antisymm (sup_le ?_ ?_) fun ξ hξ => ?_
      · rintro _ ⟨w, rfl⟩
        exact hDT 0 w
      · intro ξ hξ
        exact ((hrange 0 ξ).mp hξ).1
      · have h : ξ = P1 0 ξ + Q 0 ξ := by
          change ξ = P1 0 ξ + (proj 0 - P1 0) ξ
          rw [sub_apply, hpT 0 ξ hξ, add_sub_cancel]
        rw [h]
        exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨ξ, rfl⟩
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (D 0).toLinearMap)
      (LinearMap.range (Q 0).toLinearMap)
    rw [hsup, hinf, finrank_bot, add_zero, hdimT, hDr] at h
    omega
  obtain ⟨n, hn, hnr⟩ := exists_frame_of_projections hQc hO hstar (fun z _ => hQQ z) hfin
  refine ⟨n, hn, fun z hz => ⟨(hnr z hz).1, ?_, ?_, ?_⟩⟩
  · intro w
    have h : n z w ∈ LinearMap.range (Q z).toLinearMap := (hnr z hz).2 ▸ ⟨w, rfl⟩
    have h1 := ((hrange z _).mp h).1
    rwa [hcO z hz] at h1
  · intro w u
    have h : n z w ∈ LinearMap.range (Q z).toLinearMap := (hnr z hz).2 ▸ ⟨w, rfl⟩
    have h1 := (hrange z _).mp h
    have h2 := h1.2 (L.symm u)
    have h3 : D z (L.symm u) = A.tangentMap κ z u := by
      change A.tangentMap κ (c z) (L (L.symm u)) = _
      rw [L.apply_symm_apply, hcO z hz]
    rw [h3, hcO z hz] at h2
    have h4 : n z w ∈ A.tangent (κ z) := by
      have := h1.1
      rwa [hcO z hz] at this
    have h5 : A.tangentMap κ z u ∈ A.tangent (κ z) := by
      have := A.tangentMap_mem hU hκ (hcU z) u
      rwa [hcO z hz] at this
    exact (hB.symm _ _ h5 _ h4).trans h2
  · intro ξ hξ horth
    have h : ξ ∈ LinearMap.range (Q z).toLinearMap := by
      refine (hrange z ξ).mpr ⟨by rwa [hcO z hz], fun w => ?_⟩
      have h5 : A.tangentMap κ z (L w) ∈ A.tangent (κ z) := by
        have := A.tangentMap_mem hU hκ (hcU z) (L w)
        rwa [hcO z hz] at this
      change B (κ (c z)) ξ (A.tangentMap κ (c z) (L w)) = 0
      rw [hcO z hz, hB.symm _ _ hξ _ h5]
      exact horth (L w)
    rw [← (hnr z hz).2] at h
    exact h

theorem exists_tube [T2Space V] {B : V → RN →L[ℝ] RN →L[ℝ] ℝ} (hB : A.IsForm B) {κ : P → V}
    {U : Set P} (hU : IsOpen U) (hκ : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, EV) ∞ κ U)
    (himm : ∀ z ∈ U, Injective (A.tangentMap κ z)) {s : ℕ}
    (hs : finrank ℝ EV = finrank ℝ P + s) {n : P → EuclideanSpace ℝ (Fin s) →L[ℝ] RN}
    (hn : ContDiff ℝ ∞ n) {O : Set P} (hO : IsOpen O) (hOU : O ⊆ U)
    (hnO : ∀ z ∈ O, Injective (n z) ∧ (∀ w, n z w ∈ A.tangent (κ z)) ∧
      ∀ w u, B (κ z) (A.tangentMap κ z u) (n z w) = 0)
    {K : Set P} (hK : IsCompact K) (hKO : K ⊆ O) (hinj : InjOn κ K) :
    ∃ (W : Set (P × EuclideanSpace ℝ (Fin s))) (g : V → P × EuclideanSpace ℝ (Fin s))
      (ν : P × EuclideanSpace ℝ (Fin s) → V), IsChartEmbedding (EV := EV) ν g W ∧ K ×ˢ {0} ⊆ W ∧
      (∀ z w, (z, w) ∈ W → (z, -w) ∈ W ∧ z ∈ O) ∧ (∀ z w, (z, w) ∈ W → (z, (0 : _)) ∈ W) ∧
      (∀ z w, (z, w) ∈ W → ν (z, w) = A.expA (A.formMetric hB) (κ z) (n z w)) ∧
      ∀ z w, (z, w) ∈ W → ν (z, 0) = κ z := by
  set g := A.formMetric hB with hg
  set ν : P × EuclideanSpace ℝ (Fin s) → V := fun p => A.expA g (κ p.1) (n p.1 p.2) with hν
  have hν0 : ∀ z, ν (z, 0) = κ z := by
    intro z
    change A.expA g (κ z) (n z 0) = κ z
    rw [map_zero, A.expA_zero]
  set m : P × EuclideanSpace ℝ (Fin s) → V × RN := fun p => (κ p.1, n p.1 p.2) with hm
  have hmc : ContMDiffOn 𝓘(ℝ, P × EuclideanSpace ℝ (Fin s)) (𝓘(ℝ, EV).prod 𝓘(ℝ, RN)) ∞ m
      (O ×ˢ univ) := by
    have h1 : ContMDiffOn 𝓘(ℝ, P × EuclideanSpace ℝ (Fin s)) 𝓘(ℝ, EV) ∞
        (fun p : P × EuclideanSpace ℝ (Fin s) => κ p.1) (O ×ˢ univ) :=
      (hκ.mono hOU).comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp.1
    have h2 : ContDiff ℝ ∞ fun p : P × EuclideanSpace ℝ (Fin s) => n p.1 p.2 :=
      (hn.comp contDiff_fst).clm_apply contDiff_snd
    exact h1.prodMk h2.contMDiff.contMDiffOn
  set S : Set (P × EuclideanSpace ℝ (Fin s)) := interior {p | ContMDiffAt
    𝓘(ℝ, P × EuclideanSpace ℝ (Fin s)) 𝓘(ℝ, EV) ∞ ν p} ∩ (O ×ˢ univ) with hS
  have hSo : IsOpen S := isOpen_interior.inter (hO.prod isOpen_univ)
  have hνS : ContMDiffOn 𝓘(ℝ, P × EuclideanSpace ℝ (Fin s)) 𝓘(ℝ, EV) ∞ ν S := fun p hp =>
    (interior_subset (s := {p | ContMDiffAt 𝓘(ℝ, P × EuclideanSpace ℝ (Fin s)) 𝓘(ℝ, EV) ∞ ν p})
      hp.1).contMDiffWithinAt
  have hKS : K ×ˢ {0} ⊆ S := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    obtain rfl : w = 0 := hw
    refine ⟨?_, hKO hz, mem_univ _⟩
    obtain ⟨W0, hW0, h0, hc, -⟩ := A.exists_expA_chart g (κ z)
    refine mem_interior.mpr ⟨(O ×ˢ univ) ∩ m ⁻¹' W0, fun p hp => ?_,
      hmc.continuousOn.isOpen_inter_preimage (hO.prod isOpen_univ) hW0,
      ⟨hKO hz, mem_univ _⟩, ?_⟩
    · have h1 := hc.contMDiffAt (hW0.mem_nhds hp.2)
      exact h1.comp p (hmc.contMDiffAt ((hO.prod isOpen_univ).mem_nhds hp.1))
    · change (κ z, n z 0) ∈ W0
      rw [map_zero]
      exact h0
  have hder : ∀ z ∈ K, Injective
      (mfderiv 𝓘(ℝ, P × EuclideanSpace ℝ (Fin s)) 𝓘(ℝ, EV) ν (z, 0)) := by
    intro z hz
    have hzS : (z, (0 : EuclideanSpace ℝ (Fin s))) ∈ S := hKS ⟨hz, rfl⟩
    have hνd : MDifferentiableAt 𝓘(ℝ, P × EuclideanSpace ℝ (Fin s)) 𝓘(ℝ, EV) ν (z, 0) :=
      (hνS.contMDiffAt (hSo.mem_nhds hzS)).mdifferentiableAt (by simp)
    set F : P × EuclideanSpace ℝ (Fin s) → RN := A.e ∘ ν with hF
    have hFm := HasMFDerivAt.comp (z, (0 : EuclideanSpace ℝ (Fin s))) (g := A.e) (f := ν)
      (A.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt hνd.hasMFDerivAt
    have hFd : HasFDerivAt F (fderiv ℝ F (z, 0)) (z, 0) :=
      (hasMFDerivAt_iff_hasFDerivAt.mp hFm).differentiableAt.hasFDerivAt
    have h1 : ∀ a : P, fderiv ℝ F (z, 0) (a, 0) = A.tangentMap κ z a := by
      intro a
      have hl : HasDerivAt (fun t : ℝ => ((z + t • a, 0) : P × EuclideanSpace ℝ (Fin s)))
          (a, 0) 0 := by
        refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z
      have h2 : HasFDerivAt F (fderiv ℝ F (z, 0))
          ((fun t : ℝ => ((z + t • a, 0) : P × EuclideanSpace ℝ (Fin s))) 0) := by
        change HasFDerivAt F _ (z + (0 : ℝ) • a, 0)
        rw [zero_smul, add_zero]
        exact hFd
      have h3 := h2.comp_hasDerivAt (0 : ℝ) hl
      have h4 : HasDerivAt (fun t : ℝ => (A.e ∘ κ) (z + t • a)) (A.tangentMap κ z a) 0 := by
        have h5 : HasFDerivAt (A.e ∘ κ) (A.tangentMap κ z) (z + (0 : ℝ) • a) := by
          rw [zero_smul, add_zero]
          exact (((A.contDiffOn_comp_e hκ).contDiffAt
            (hU.mem_nhds (hOU (hKO hz)))).differentiableAt (by simp)).hasFDerivAt
        have h6 : HasDerivAt (fun t : ℝ => z + t • a) a 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z
        exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => z + t • a) (0 : ℝ) h5 h6
      refine h3.unique (h4.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
      change A.e (ν (z + t • a, 0)) = A.e (κ (z + t • a))
      rw [hν0]
    have h2 : ∀ w : EuclideanSpace ℝ (Fin s), fderiv ℝ F (z, 0) (0, w) = n z w := by
      intro w
      have hl : HasDerivAt (fun t : ℝ => ((z, t • w) : P × EuclideanSpace ℝ (Fin s))) (0, w) 0 := by
        refine (hasDerivAt_const _ _).prodMk ?_
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have h3 : HasFDerivAt F (fderiv ℝ F (z, 0))
          ((fun t : ℝ => ((z, t • w) : P × EuclideanSpace ℝ (Fin s))) 0) := by
        change HasFDerivAt F _ (z, (0 : ℝ) • w)
        rw [zero_smul]
        exact hFd
      have h4 := h3.comp_hasDerivAt (0 : ℝ) hl
      have h5 := A.hasDerivAt_e_expA g (κ z) (n z w)
      have h6 : A.proj (κ z) (n z w) = n z w :=
        Submodule.starProjection_eq_self_iff.mpr ((hnO z (hKO hz)).2.1 w)
      rw [h6] at h5
      refine h4.unique (h5.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
      change A.e (A.expA g (κ z) (n z (t • w))) = A.e (A.expA g (κ z) (t • n z w))
      rw [map_smul]
    suffices ∀ p : P × EuclideanSpace ℝ (Fin s),
        (show P × EuclideanSpace ℝ (Fin s) →L[ℝ] EV from
          mfderiv 𝓘(ℝ, P × EuclideanSpace ℝ (Fin s)) 𝓘(ℝ, EV) ν (z, 0)) p = 0 → p = 0 from
      (injective_iff_map_eq_zero _).mpr this
    intro p hp
    have h4 : (show P × EuclideanSpace ℝ (Fin s) →L[ℝ] RN from
        mfderiv 𝓘(ℝ, P × EuclideanSpace ℝ (Fin s)) 𝓘(ℝ, RN) F (z, 0)) p = 0 := by
      rw [show mfderiv 𝓘(ℝ, P × EuclideanSpace ℝ (Fin s)) 𝓘(ℝ, RN) F (z, 0) = _ from hFm.mfderiv]
      change (show EV →L[ℝ] RN from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, RN) A.e (ν (z, 0)))
        ((show P × EuclideanSpace ℝ (Fin s) →L[ℝ] EV from
          mfderiv 𝓘(ℝ, P × EuclideanSpace ℝ (Fin s)) 𝓘(ℝ, EV) ν (z, 0)) p) = 0
      rw [hp, map_zero]
    have hF0 : fderiv ℝ F (z, 0) p = 0 := by
      rw [mfderiv_eq_fderiv] at h4
      exact h4
    have hsplit : p = (p.1, 0) + (0, p.2) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit, map_add, h1, h2] at hF0
    have hzO := hKO hz
    have hT1 : A.tangentMap κ z p.1 ∈ A.tangent (κ z) := A.tangentMap_mem hU hκ (hOU hzO) _
    have hp1 : p.1 = 0 := by
      by_contra h
      have h3 : A.tangentMap κ z p.1 ≠ 0 := fun h4 =>
        h (himm z (hOU hzO) (h4.trans (map_zero _).symm))
      have h5 := hB.pos _ _ hT1 h3
      have h6 := (hnO z hzO).2.2 p.2 p.1
      have h7 : n z p.2 = -(A.tangentMap κ z p.1) := eq_neg_of_add_eq_zero_right hF0
      rw [h7, map_neg] at h6
      exact h5.ne' (neg_eq_zero.mp h6)
    have hp2 : p.2 = 0 := by
      rw [hp1, map_zero, zero_add] at hF0
      exact (hnO z hzO).1 (hF0.trans (map_zero _).symm)
    exact Prod.ext hp1 hp2
  have hdim : finrank ℝ (P × EuclideanSpace ℝ (Fin s)) = finrank ℝ EV := by
    rw [finrank_prod, finrank_euclideanSpace_fin, hs]
  obtain ⟨W, gi, hKW, hWS, hW⟩ := exists_chartEmbedding hSo hνS hdim
    (hK.prod isCompact_singleton) hKS
    (fun p hp q hq h => by
      obtain ⟨x, w⟩ := p
      obtain ⟨y, w'⟩ := q
      obtain rfl : w = 0 := hp.2
      obtain rfl : w' = 0 := hq.2
      rw [hν0, hν0] at h
      exact Prod.ext (hinj hp.1 hq.1 h) rfl)
    (fun p hp => by
      obtain ⟨x, w⟩ := p
      obtain rfl : w = 0 := hp.2
      exact hder x hp.1)
  have hev : ∀ᶠ z in 𝓝ˢ K, (z, (0 : EuclideanSpace ℝ (Fin s))) ∈ W := by
    refine mem_nhdsSet_iff_exists.mpr ⟨(fun z => (z, (0 : EuclideanSpace ℝ (Fin s)))) ⁻¹' W,
      hW.isOpen.preimage (continuous_id.prodMk continuous_const),
      fun z hz => hKW ⟨hz, rfl⟩, Subset.rfl⟩
  set W' : Set (P × EuclideanSpace ℝ (Fin s)) := (W ∩ (fun p => (p.1, -p.2)) ⁻¹' W) ∩
    ((fun p => (p.1, (0 : EuclideanSpace ℝ (Fin s)))) ⁻¹' W) with hW'
  have hW'o : IsOpen W' :=
    (hW.isOpen.inter (hW.isOpen.preimage (by fun_prop))).inter (hW.isOpen.preimage (by fun_prop))
  have hKW' : K ×ˢ {0} ⊆ W' := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    obtain rfl : w = 0 := hw
    have h := hKW (show (z, (0 : EuclideanSpace ℝ (Fin s))) ∈ K ×ˢ {0} from ⟨hz, rfl⟩)
    refine ⟨⟨h, ?_⟩, h⟩
    change (z, -(0 : EuclideanSpace ℝ (Fin s))) ∈ W
    rwa [neg_zero]
  refine ⟨W', gi, ν, hW.mono hW'o fun p hp => hp.1.1, hKW', fun z w h => ⟨⟨⟨h.1.2, ?_⟩, ?_⟩, ?_⟩,
    fun z w h => ⟨⟨h.2, ?_⟩, h.2⟩, fun z w _ => rfl, fun z w _ => hν0 z⟩
  · change (z, - -w) ∈ W
    rw [neg_neg]
    exact h.1.1
  · exact h.2
  · exact (hWS h.1.1).2.1
  · change (z, -(0 : EuclideanSpace ℝ (Fin s))) ∈ W
    rw [neg_zero]
    exact h.2

def reflectForm (B : V → RN →L[ℝ] RN →L[ℝ] ℝ) (T : V → V) (x : V) : RN →L[ℝ] RN →L[ℝ] ℝ :=
  (B (T x)).bilinearComp (fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x))
    (fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x))

def averageForm (B : V → RN →L[ℝ] RN →L[ℝ] ℝ) (T : V → V) (χ : V → ℝ) (x : V) :
    RN →L[ℝ] RN →L[ℝ] ℝ :=
  B x + (χ x / 2) • (A.reflectForm B T x - B x)

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem contDiffAt_conj {T : V → V} {S : Set V} (hS : IsOpen S)
    (hT : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EV) ∞ T S) {x : V} (hx : x ∈ S) :
    ContDiffAt ℝ ∞ (A.e ∘ T ∘ A.retract) (A.e x) := by
  have h := A.contDiffAt_comp_retract (F := RN) hS (A.contMDiff.comp_contMDiffOn hT) hx
  exact h

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem fderiv_conj_apply {T : V → V} {S : Set V} (hS : IsOpen S)
    (hT : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EV) ∞ T S) {x : V} (hx : x ∈ S) (v : EV) :
    fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x)
      ((show EV →L[ℝ] RN from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, RN) A.e x) v) =
      (show EV →L[ℝ] RN from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, RN) A.e (T x))
        ((show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) T x) v) := by
  have hd := (A.contDiffAt_conj hS hT hx).differentiableAt (by simp)
  have hr : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) T x :=
    (hT.contMDiffAt (hS.mem_nhds hx)).mdifferentiableAt (by simp)
  have h1 := HasMFDerivAt.comp x (g := A.e ∘ T ∘ A.retract) (f := A.e)
    (hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt)
    (A.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := HasMFDerivAt.comp x (g := A.e) (f := T)
    (A.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt hr.hasMFDerivAt
  have he : (A.e ∘ T ∘ A.retract) ∘ A.e = A.e ∘ T := by
    funext y
    change A.e (T (A.retract (A.e y))) = A.e (T y)
    rw [A.retract_e]
  rw [he] at h1
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem isForm_averageForm {B : V → RN →L[ℝ] RN →L[ℝ] ℝ} (hB : A.IsForm B) {T : V → V}
    {S : Set V} (hS : IsOpen S) (hT : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EV) ∞ T S) (hTS : MapsTo T S S)
    (hTT : ∀ x ∈ S, T (T x) = x) {χ : V → ℝ} (hχ : ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ) ∞ χ)
    (hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχS : tsupport χ ⊆ S) :
    A.IsForm (A.averageForm B T χ) := by
  have hDm : ∀ x ∈ S, ∀ a ∈ A.tangent x,
      fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x) a ∈ A.tangent (T x) := by
    rintro x hx _ ⟨v, rfl⟩
    exact ⟨_, (A.fderiv_conj_apply hS hT hx v).symm⟩
  have hDinj : ∀ x ∈ S, ∀ a ∈ A.tangent x,
      fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x) a = 0 → a = 0 := by
    rintro x hx _ ⟨v, rfl⟩ h
    change fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x)
      ((show EV →L[ℝ] RN from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, RN) A.e x) v) = 0 at h
    rw [A.fderiv_conj_apply hS hT hx] at h
    have h1 := A.injective_mfderiv (T x) (h.trans (map_zero
      (show EV →L[ℝ] RN from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, RN) A.e (T x))).symm)
    have h2 := HasMFDerivAt.comp x (g := T) (f := T)
      ((hT.contMDiffAt (hS.mem_nhds (hTS hx))).mdifferentiableAt (by simp)).hasMFDerivAt
      ((hT.contMDiffAt (hS.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (T ∘ T) x (ContinuousLinearMap.id ℝ EV) :=
      (hasMFDerivAt_id x).congr_of_eventuallyEq (by
        filter_upwards [hS.mem_nhds hx] with y hy
        exact hTT y hy)
    have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h3) v
    change (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) T (T x))
      ((show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) T x) v) = v at h4
    have h5 : (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) T x) v = 0 := h1
    rw [h5, map_zero] at h4
    change (show EV →L[ℝ] RN from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, RN) A.e x) v = 0
    rw [← h4, map_zero]
  have happ : ∀ x a b, A.averageForm B T χ x a b =
      (1 - χ x / 2) * B x a b + χ x / 2 * A.reflectForm B T x a b := by
    intro x a b
    change B x a b + χ x / 2 * (A.reflectForm B T x a b - B x a b) = _
    ring
  refine ⟨?_, fun x a ha b hb => ?_, fun x a ha ha0 => ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ, RN →L[ℝ] RN →L[ℝ] ℝ) ∞
        fun x => (χ x / 2) • (A.reflectForm B T x - B x) := by
      refine contMDiff_smul_of_tsupport (EV := EV) (U := S)
        (hχ.div_const 2 : ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ) ∞ fun x => χ x / 2) ?_ fun x hx => ?_
      · refine (closure_mono fun x hx => ?_).trans hχS
        rw [mem_support] at hx ⊢
        intro h
        exact hx (by rw [h, zero_div])
      refine ContMDiffAt.sub ?_ hB.contMDiff.contMDiffAt
      have hD : ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, RN →L[ℝ] RN) ∞
          (fun y => fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e y)) x :=
        ((A.contDiffAt_conj hS hT hx).fderiv_right (m := ∞) (by simp)).contMDiffAt.comp x
          A.contMDiff.contMDiffAt
      have hBT : ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, RN →L[ℝ] RN →L[ℝ] ℝ) ∞ (fun y => B (T y)) x :=
        hB.contMDiff.contMDiffAt.comp x (hT.contMDiffAt (hS.mem_nhds hx))
      have h2 := hBT.clm_comp hD
      have h3 := (ContinuousLinearMap.flipₗᵢ ℝ RN RN ℝ).toContinuousLinearEquiv.contDiff
        (n := ∞).contMDiff.contMDiffAt.comp x h2
      have h4 := h3.clm_comp hD
      exact (ContinuousLinearMap.flipₗᵢ ℝ RN RN ℝ).toContinuousLinearEquiv.contDiff
        (n := ∞).contMDiff.contMDiffAt.comp x h4
    exact hB.contMDiff.add h1
  · rw [happ, happ, hB.symm x a ha b hb]
    congr 1
    by_cases hx : χ x = 0
    · rw [hx, zero_div, zero_mul, zero_mul]
    · have hxS : x ∈ S := hχS (subset_tsupport _ hx)
      exact congrArg _ (hB.symm _ _ (hDm x hxS a ha) _ (hDm x hxS b hb))
  · rw [happ]
    have h1 := hB.pos x a ha ha0
    have h2 : 0 ≤ χ x / 2 * A.reflectForm B T x a a ∧ 0 < 1 - χ x / 2 := by
      refine ⟨?_, by linarith [(hχ01 x).2]⟩
      by_cases hx : χ x = 0
      · rw [hx, zero_div, zero_mul]
      · have hxS : x ∈ S := hχS (subset_tsupport _ hx)
        refine mul_nonneg (div_nonneg (hχ01 x).1 zero_le_two) ?_
        exact (hB.pos _ _ (hDm x hxS a ha) fun h => ha0 (hDinj x hxS a ha h)).le
    exact add_pos_of_pos_of_nonneg (mul_pos h2.2 h1) h2.1

theorem isIsometryOn_averageForm {B : V → RN →L[ℝ] RN →L[ℝ] ℝ} {T : V → V} {χ : V → ℝ}
    (hB' : A.IsForm (A.averageForm B T χ)) {S : Set V} (hS : IsOpen S)
    (hT : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EV) ∞ T S) (hTT : ∀ x ∈ S, T (T x) = x) {O : Set V}
    (hO : IsOpen O) (hOS : O ⊆ S) (hTO : MapsTo T O O) (hχ : ∀ x ∈ O, χ x = 1) :
    IsIsometryOn (A.formMetric hB') T O := by
  have hTO' : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EV) ∞ T O := hT.mono hOS
  have hcd : ∀ c c' : V, ContDiffOn ℝ ∞ (chartAt EV c' ∘ T ∘ (chartAt EV c).symm)
      ((chartAt EV c).target ∩ (chartAt EV c).symm ⁻¹' (O ∩ T ⁻¹' (chartAt EV c').source)) := by
    intro c c'
    have h1 : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EV) ∞ (T ∘ (chartAt EV c).symm)
        ((chartAt EV c).target ∩ (chartAt EV c).symm ⁻¹' (O ∩ T ⁻¹' (chartAt EV c').source)) :=
      hTO'.comp ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EV)) (x := c)).mono inter_subset_left)
        fun y hy => hy.2.1
    have h2 := (contMDiffOn_chart (I := 𝓘(ℝ, EV)) (n := ∞) (x := c')).comp h1 fun y hy => hy.2.2
    exact contMDiffOn_iff_contDiffOn.mp h2
  refine ⟨hO, hTO'.continuousOn, hcd, fun c c' y hy a b => ?_⟩
  set x := (chartAt EV c).symm y with hx
  have hxO : x ∈ O := hy.2.1
  have hTx : T x ∈ (chartAt EV c').source := hy.2.2
  set y' := chartAt EV c' (T x) with hy'
  have hy't : y' ∈ (chartAt EV c').target := (chartAt EV c').map_source hTx
  have hy'x : (chartAt EV c').symm y' = T x := (chartAt EV c').left_inv hTx
  have hΩo : IsOpen ((chartAt EV c).target ∩
      (chartAt EV c).symm ⁻¹' (O ∩ T ⁻¹' (chartAt EV c').source)) :=
    (chartAt EV c).isOpen_inter_preimage_symm
      (hTO'.continuousOn.isOpen_inter_preimage hO (chartAt EV c').open_source)
  set τ := chartAt EV c' ∘ T ∘ (chartAt EV c).symm with hτ
  have hdiff : ∀ v, A.diff c' y' (fderiv ℝ τ y v) =
      fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x) (A.diff c y v) := by
    intro v
    have h1 : HasFDerivAt (A.e ∘ (chartAt EV c').symm ∘ τ)
        ((A.diff c' y').comp (fderiv ℝ τ y)) y := by
      have h2 : HasFDerivAt (A.e ∘ (chartAt EV c').symm) (A.diff c' y') (τ y) :=
        A.hasFDerivAt_comp_symm hy't
      exact h2.comp y (((hcd c c').contDiffAt (hΩo.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (A.e ∘ (chartAt EV c').symm ∘ τ)
        ((fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x)).comp (A.diff c y)) y := by
      have h4 : HasFDerivAt (A.e ∘ T ∘ A.retract) (fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x))
          ((A.e ∘ (chartAt EV c).symm) y) :=
        ((A.contDiffAt_conj hS hT (hOS hxO)).differentiableAt (by simp)).hasFDerivAt
      refine (h4.comp y (A.hasFDerivAt_comp_symm hy.1)).congr_of_eventuallyEq ?_
      filter_upwards [hΩo.mem_nhds hy] with z hz
      change A.e ((chartAt EV c').symm (chartAt EV c' (T ((chartAt EV c).symm z)))) =
        A.e (T (A.retract (A.e ((chartAt EV c).symm z))))
      rw [(chartAt EV c').left_inv hz.2.2, A.retract_e]
    exact DFunLike.congr_fun (h1.unique h3) v
  have hval : ∀ z ∈ O, ∀ p q, A.averageForm B T χ z p q =
      2⁻¹ * (B z p q + A.reflectForm B T z p q) := by
    intro z hz p q
    change B z p q + χ z / 2 * (A.reflectForm B T z p q - B z p q) = _
    rw [hχ z hz]
    ring
  have hmem : ∀ v, A.diff c y v ∈ A.tangent x := fun v => by
    rw [hx, ← A.range_diff hy.1]
    exact ⟨v, rfl⟩
  have hDD : ∀ u ∈ A.tangent x, fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e (T x))
      (fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x) u) = u := by
    intro u hu
    have h1 := (A.contDiffAt_conj hS hT (hOS (hTO hxO))).differentiableAt (by simp)
    have h2 := (A.contDiffAt_conj hS hT (hOS hxO)).differentiableAt (by simp)
    have h3 : HasFDerivAt ((A.e ∘ T ∘ A.retract) ∘ (A.e ∘ T ∘ A.retract))
        ((fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e (T x))).comp
          (fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x))) (A.e x) := by
      have h4 : HasFDerivAt (A.e ∘ T ∘ A.retract) (fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e (T x)))
          ((A.e ∘ T ∘ A.retract) (A.e x)) := by
        change HasFDerivAt _ _ (A.e (T (A.retract (A.e x))))
        rw [A.retract_e]
        exact h1.hasFDerivAt
      exact h4.comp (A.e x) h2.hasFDerivAt
    obtain ⟨v, rfl⟩ := hu
    have h5 : HasMFDerivAt 𝓘(ℝ, EV) 𝓘(ℝ, RN)
        (((A.e ∘ T ∘ A.retract) ∘ (A.e ∘ T ∘ A.retract)) ∘ A.e) x
        (show EV →L[ℝ] RN from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, RN) A.e x) := by
      refine (A.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [hS.mem_nhds (hOS hxO)] with z hz
      change A.e (T (A.retract (A.e (T (A.retract (A.e z)))))) = A.e z
      rw [A.retract_e, A.retract_e, hTT z hz]
    have h6 := HasMFDerivAt.comp x (hasMFDerivAt_iff_hasFDerivAt.mpr h3)
      (A.contMDiff.mdifferentiableAt (I := 𝓘(ℝ, EV)) (I' := 𝓘(ℝ, RN)) (x := x)
        (by simp)).hasMFDerivAt
    exact DFunLike.congr_fun (hasMFDerivAt_unique h6 h5) v
  change A.averageForm B T χ x (A.diff c y a) (A.diff c y b) =
    A.averageForm B T χ ((chartAt EV c').symm y') (A.diff c' y' (fderiv ℝ τ y a))
      (A.diff c' y' (fderiv ℝ τ y b))
  rw [hy'x, hdiff, hdiff, hval x hxO, hval (T x) (hTO hxO)]
  have h1 : A.reflectForm B T x (A.diff c y a) (A.diff c y b) =
      B (T x) (fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x) (A.diff c y a))
        (fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x) (A.diff c y b)) := rfl
  have h2 : A.reflectForm B T (T x) (fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x) (A.diff c y a))
        (fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e x) (A.diff c y b)) =
      B x (A.diff c y a) (A.diff c y b) := by
    change B (T (T x)) (fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e (T x)) _)
      (fderiv ℝ (A.e ∘ T ∘ A.retract) (A.e (T x)) _) = _
    rw [hTT x (hOS hxO), hDD _ (hmem a), hDD _ (hmem b)]
  rw [h1, h2, add_comm]

end Ambient

end Novikov.SmoothCobordism.Whitney
