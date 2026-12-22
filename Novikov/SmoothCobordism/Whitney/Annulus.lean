module

public import Novikov.SmoothCobordism.Whitney.FrameSigns
public import Novikov.SmoothCobordism.Whitney.PathExtension
public import Novikov.SmoothCobordism.Whitney.PlanarModel

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

theorem exists_smooth_germ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E}
    (hf : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ f x) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x₀] f := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.mp hf
  let β : ContDiffBump (0 : E) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun x => f (x₀ + β (x - x₀) • (x - x₀)), ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    have hmem : x₀ + β (x - x₀) • (x - x₀) ∈ ball x₀ ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg β.nonneg]
      by_cases h0 : β (x - x₀) = 0
      · rw [h0, zero_mul]
        exact hε
      · have hm : x - x₀ ∈ support β := h0
        rw [β.support_eq, mem_ball_zero_iff] at hm
        refine (mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans_lt (hm.trans ?_)
        change ε / 2 < ε
        linarith
    have hc : ContDiff ℝ ∞ fun x => x₀ + β (x - x₀) • (x - x₀) :=
      contDiff_const.add ((β.contDiff.comp (contDiff_id.sub contDiff_const)).smul
        (contDiff_id.sub contDiff_const))
    exact (h _ hmem).comp x hc.contDiffAt
  · filter_upwards [ball_mem_nhds x₀ (show 0 < ε / 4 by positivity)] with x hx
    have h1 : β (x - x₀) = 1 := by
      refine β.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact (mem_ball.mp hx).le
    rw [h1, one_smul, add_sub_cancel]

theorem contDiffAt_inverse_apply {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {L : X → E →L[ℝ] F} {x : X} (hL : ContDiffAt ℝ ∞ L x)
    (hi : (L x).IsInvertible) : ContDiffAt ℝ ∞ (fun y => (L y).inverse) x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨e, he⟩ := hi
  have h : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] F) → _) (L x) :=
    he ▸ contDiffAt_map_inverse e
  exact h.comp x hL

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]

namespace Ambient

variable (A : Ambient EV V)

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem pullForm_swap {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {β₁ : F₁ →L[ℝ] F₁ →L[ℝ] ℝ}
    {β₂ : F₂ →L[ℝ] F₂ →L[ℝ] ℝ} {k : V → F₁ × F₂} {x : V}
    (hk : DifferentiableAt ℝ (k ∘ A.retract) (A.e x)) (a b : EuclideanSpace ℝ (Fin A.N)) :
    A.pullForm (prodForm β₂ β₁) ((ContinuousLinearEquiv.prodComm ℝ F₂ F₁).symm ∘ k) x a b =
      A.pullForm (prodForm β₁ β₂) k x a b := by
  set σ := ContinuousLinearEquiv.prodComm ℝ F₂ F₁ with hσ
  have hd : ∀ c, A.pullDeriv (σ.symm ∘ k) x c = σ.symm (A.pullDeriv k x c) := by
    intro c
    have h1 : HasFDerivAt ((σ.symm ∘ k) ∘ A.retract)
        ((σ.symm : (F₁ × F₂) →L[ℝ] F₂ × F₁).comp (A.pullDeriv k x)) (A.e x) :=
      (σ.symm : (F₁ × F₂) →L[ℝ] F₂ × F₁).hasFDerivAt.comp (A.e x) hk.hasFDerivAt
    change fderiv ℝ ((σ.symm ∘ k) ∘ A.retract) (A.e x) c = _
    rw [h1.fderiv]
    rfl
  change prodForm β₂ β₁ (A.pullDeriv (σ.symm ∘ k) x a) (A.pullDeriv (σ.symm ∘ k) x b) =
    prodForm β₁ β₂ (A.pullDeriv k x a) (A.pullDeriv k x b)
  rw [hd, hd]
  exact add_comm _ _

namespace SheetTube

variable {A} [T2Space V] {M : Type*} [TopologicalSpace M] {EM : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [ChartedSpace EM M] {r s : ℕ} {i : M → V}
  {κ : SheetModel r → M} {W₀ : Set (SheetModel r)}
  {B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ}
  (Θ : A.SheetTube (EM := EM) (s := s) i κ W₀ B)

theorem eventually_mem_range_iff (hie : IsEmbedding i) {g : M → SheetModel r}
    (hκ : IsChartEmbedding (EV := EM) κ g W₀) {z₀ : SheetModel r}
    (h0 : (z₀, (0 : _)) ∈ Θ.domain) :
    ∀ᶠ p in 𝓝 (z₀, (0 : EuclideanSpace ℝ (Fin (s + 1)))), p ∈ Θ.domain ∧
      (Θ.tube p ∈ range i ↔ p.2 = 0) := by
  have hz₀ : z₀ ∈ W₀ := (Θ.symm_mem _ _ h0).2
  set P : Set (SheetModel r) := W₀ ∩ {z | (z, (0 : EuclideanSpace ℝ (Fin (s + 1)))) ∈ Θ.domain}
    with hP
  have hPo : IsOpen P :=
    hκ.isOpen.inter (Θ.isChartEmbedding.isOpen.preimage (continuous_id.prodMk continuous_const))
  have hκP : IsOpen (κ '' P) := hκ.isOpen_image_of_subset hPo inter_subset_left
  have hnear : ∀ᶠ x in 𝓝 (i (κ z₀)), ∀ m, i m = x → m ∈ κ '' P := by
    obtain ⟨Q, hQ, hQi⟩ := hie.isOpen_iff.mp hκP
    have hx₀Q : i (κ z₀) ∈ Q := by
      have : κ z₀ ∈ i ⁻¹' Q := hQi.symm ▸ mem_image_of_mem _ ⟨hz₀, h0⟩
      exact this
    filter_upwards [hQ.mem_nhds hx₀Q] with x hx
    rintro m rfl
    exact hQi ▸ hx
  have hc : ContinuousAt Θ.tube (z₀, 0) :=
    Θ.isChartEmbedding.contMDiffOn.continuousOn.continuousAt
      (Θ.isChartEmbedding.isOpen.mem_nhds h0)
  have h1 : ∀ᶠ p in 𝓝 (z₀, (0 : EuclideanSpace ℝ (Fin (s + 1)))), ∀ m, i m = Θ.tube p →
      m ∈ κ '' P := by
    have h2 : Θ.tube (z₀, 0) = i (κ z₀) := Θ.tube_zero _ _ h0
    exact hc.tendsto.eventually (h2.symm ▸ hnear)
  filter_upwards [h1, Θ.isChartEmbedding.isOpen.mem_nhds h0] with p hp hd
  refine ⟨hd, ?_, fun h => ?_⟩
  · rintro ⟨m, hm⟩
    obtain ⟨z, hz, rfl⟩ := hp m hm
    have h3 : Θ.tube (z, 0) = Θ.tube p := (Θ.tube_zero _ _ hz.2).trans hm
    exact (congrArg Prod.snd (Θ.isChartEmbedding.injOn hz.2 hd h3)).symm
  · have h3 : p = (p.1, 0) := Prod.ext rfl h
    rw [h3, Θ.tube_zero p.1 p.2 hd]
    exact mem_range_self _

end SheetTube

theorem eventually_contMDiffAt_expA_normal [T2Space V] (g : ChartMetric EV V) {α : ℝ → V}
    {ν : ℝ → EuclideanSpace ℝ (Fin A.N)} {x : ℝ}
    (hα : ∀ᶠ u in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EV) ∞ α u) (hν : ContDiff ℝ ∞ ν) :
    ∀ᶠ p in 𝓝 (x, (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞
      (fun p => A.expA g (α p.1) (p.2 • ν p.1)) p := by
  obtain ⟨W, hW, h0, hc, -⟩ := A.exists_expA_chart g (α x)
  set Γ : ℝ × ℝ → V × EuclideanSpace ℝ (Fin A.N) := fun p => (α p.1, p.2 • ν p.1) with hΓ
  have hsm : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ)
      (𝓘(ℝ, EV).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) ∞ Γ p := by
    have h := (continuous_fst.tendsto ((x, 0) : ℝ × ℝ)).eventually hα
    filter_upwards [h] with p hp
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ (α ∘ Prod.fst) p :=
      ContMDiffAt.comp p hp contDiff_fst.contMDiff.contMDiffAt
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 • ν p.1 :=
      contDiff_snd.smul (hν.comp contDiff_fst)
    exact h1.prodMk h2.contMDiff.contMDiffAt
  have hmem : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), Γ p ∈ W := by
    refine hsm.self_of_nhds.continuousAt.preimage_mem_nhds (hW.mem_nhds ?_)
    change (α x, (0 : ℝ) • ν x) ∈ W
    rw [zero_smul]
    exact h0
  filter_upwards [hsm, hmem] with p h1 h2
  exact ContMDiffAt.comp p (g := fun q => A.expA g q.1 q.2) (hc.contMDiffAt (hW.mem_nhds h2)) h1

theorem fderiv_e_expA_normal [T2Space V] (g : ChartMetric EV V) {α : ℝ → V}
    {ν : ℝ → EuclideanSpace ℝ (Fin A.N)} {x : ℝ} {α' : EuclideanSpace ℝ (Fin A.N)}
    (hα : HasDerivAt (A.e ∘ α) α' x) (hν : ν x ∈ A.tangent (α x))
    (hψ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞
      (fun p : ℝ × ℝ => A.expA g (α p.1) (p.2 • ν p.1)) (x, 0)) (a b : ℝ) :
    fderiv ℝ (A.e ∘ fun p : ℝ × ℝ => A.expA g (α p.1) (p.2 • ν p.1)) (x, 0) (a, b) =
      a • α' + b • ν x := by
  set F : ℝ × ℝ → EuclideanSpace ℝ (Fin A.N) :=
    A.e ∘ fun p : ℝ × ℝ => A.expA g (α p.1) (p.2 • ν p.1) with hF
  have hd : HasFDerivAt F (fderiv ℝ F (x, 0)) (x, 0) :=
    ((contMDiffAt_iff_contDiffAt.mp (A.contMDiff.contMDiffAt.comp (x, (0 : ℝ)) hψ)).differentiableAt
      (by simp)).hasFDerivAt
  have h1 : fderiv ℝ F (x, 0) (1, 0) = α' := by
    have h2 : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x 0)
    have h3 := hd.comp_hasDerivAt x h2
    have h4 : (F ∘ fun u : ℝ => (u, (0 : ℝ))) = A.e ∘ α := by
      funext u
      change A.e (A.expA g (α u) ((0 : ℝ) • ν u)) = A.e (α u)
      rw [zero_smul, A.expA_zero]
    rw [h4] at h3
    exact h3.unique hα
  have h5 : fderiv ℝ F (x, 0) (0, 1) = ν x := by
    have h2 : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id 0)
    have h3 := hd.comp_hasDerivAt (0 : ℝ) h2
    have h4 := A.hasDerivAt_e_expA g (α x) (ν x)
    have h6 : A.proj (α x) (ν x) = ν x := Submodule.starProjection_eq_self_iff.mpr hν
    rw [h6] at h4
    exact h3.unique h4
  have h7 : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by
    simp
  rw [h7, map_add, map_smul, map_smul, h1, h5]

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem tangentMap_chartEmbedding {M EM : Type*} [TopologicalSpace M] [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    {n : ℕ} (i : M → V) (κ : SheetModel n → M) (g : M → SheetModel n) (W : Set (SheetModel n))
    (hi : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ i)
    (himm : ∀ m, Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) i m))
    (hκ : IsChartEmbedding (EV := EM) κ g W) (z : SheetModel n) (hz : z ∈ W) :
    Injective (A.tangentMap (i ∘ κ) z) ∧ ∀ v, A.tangentMap (i ∘ κ) z v ∈ A.tangent (i (κ z)) := by
  have hκd : MDifferentiableAt 𝓘(ℝ, SheetModel n) 𝓘(ℝ, EM) κ z :=
    (hκ.contMDiffOn.contMDiffAt (hκ.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, SheetModel n) g (κ z) :=
    (hκ.contMDiffOn_inv.contMDiffAt (hκ.isOpen_image.mem_nhds
      (mem_image_of_mem _ hz))).mdifferentiableAt (by simp)
  have hcomp := HasMFDerivAt.comp z hgd.hasMFDerivAt hκd.hasMFDerivAt
  have hid : HasMFDerivAt 𝓘(ℝ, SheetModel n) 𝓘(ℝ, SheetModel n) (g ∘ κ) z
      (ContinuousLinearMap.id ℝ (SheetModel n)) :=
    (hasMFDerivAt_id z).congr_of_eventuallyEq (by
      filter_upwards [hκ.isOpen.mem_nhds hz] with y hy
      exact hκ.left_inv y hy)
  have hκi : Injective (show SheetModel n →L[ℝ] EM from
      mfderiv 𝓘(ℝ, SheetModel n) 𝓘(ℝ, EM) κ z) :=
    Function.LeftInverse.injective
      (g := show EM →L[ℝ] SheetModel n from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, SheetModel n) g (κ z))
      fun v => (DFunLike.congr_fun (hasMFDerivAt_unique hcomp hid) v :)
  have h1 := mfderiv_comp (I := 𝓘(ℝ, SheetModel n)) (I' := 𝓘(ℝ, EM))
    (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) z (g := A.e ∘ i) (f := κ)
    ((A.contMDiff.comp hi).mdifferentiableAt (by simp)) hκd
  rw [mfderiv_eq_fderiv] at h1
  have h2 := mfderiv_comp (I := 𝓘(ℝ, EM)) (I' := 𝓘(ℝ, EV))
    (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) (κ z) (g := A.e) (f := i)
    (A.contMDiff.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  set di : EM →L[ℝ] EV := mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) i (κ z) with hdi
  set dκ : SheetModel n →L[ℝ] EM := mfderiv 𝓘(ℝ, SheetModel n) 𝓘(ℝ, EM) κ z with hdκ
  have h3 : ∀ v, A.tangentMap (i ∘ κ) z v = (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
      mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (i (κ z))) (di (dκ v)) :=
    fun v => (DFunLike.congr_fun h1 v).trans (DFunLike.congr_fun h2 (dκ v))
  refine ⟨fun a b hab => ?_, fun v => ⟨di (dκ v), (h3 v).symm⟩⟩
  rw [h3, h3] at hab
  exact hκi (himm (κ z) (A.injective_mfderiv _ hab))

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem collar_germ {ℓ q : ℝ × ℝ → ℝ × ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsChartEmbedding (EV := ℝ × ℝ) ℓ q W) (hℓ : ContDiff ℝ ∞ ℓ) {ψ : ℝ × ℝ → V}
    {p : ℝ × ℝ} (hp : p ∈ W)
    (hψ : ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ ψ y) :
    (∀ᶠ z in 𝓝 (ℓ p), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ (ψ ∘ q) z) ∧
      (∀ v, fderiv ℝ (A.e ∘ (ψ ∘ q)) (ℓ p) (fderiv ℝ ℓ p v) = fderiv ℝ (A.e ∘ ψ) p v) ∧
      Tendsto q (𝓝 (ℓ p)) (𝓝 p) ∧ (∀ᶠ z in 𝓝 (ℓ p), ℓ (q z) = z) ∧ q (ℓ p) = p := by
  have hzp : ℓ p ∈ ℓ '' W := mem_image_of_mem _ hp
  have hqp : q (ℓ p) = p := hW.left_inv p hp
  have hqc : ContinuousAt q (ℓ p) :=
    hW.contMDiffOn_inv.continuousOn.continuousAt (hW.isOpen_image.mem_nhds hzp)
  have ht : Tendsto q (𝓝 (ℓ p)) (𝓝 p) := by
    have h := hqc.tendsto
    rwa [hqp] at h
  have hr : ∀ᶠ z in 𝓝 (ℓ p), ℓ (q z) = z := by
    filter_upwards [hW.isOpen_image.mem_nhds hzp] with z hz
    exact (hW.right_inv hz).1
  have hsm : ∀ᶠ z in 𝓝 (ℓ p), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ (ψ ∘ q) z := by
    filter_upwards [ht.eventually hψ, hW.isOpen_image.mem_nhds hzp] with z h1 h2
    exact ContMDiffAt.comp z h1 (hW.contMDiffOn_inv.contMDiffAt (hW.isOpen_image.mem_nhds h2))
  refine ⟨hsm, fun v => ?_, ht, hr, hqp⟩
  have h1 : DifferentiableAt ℝ (A.e ∘ (ψ ∘ q)) (ℓ p) :=
    (contMDiffAt_iff_contDiffAt.mp (A.contMDiff.contMDiffAt.comp (ℓ p)
      hsm.self_of_nhds)).differentiableAt (by simp)
  have h2 : (A.e ∘ (ψ ∘ q)) ∘ ℓ =ᶠ[𝓝 p] A.e ∘ ψ := by
    filter_upwards [hW.isOpen.mem_nhds hp] with y hy
    change A.e (ψ (q (ℓ y))) = A.e (ψ y)
    rw [hW.left_inv y hy]
  rw [← h2.fderiv_eq, fderiv_comp p h1 (hℓ.differentiable (by simp) p)]
  rfl

end Ambient

theorem pos_of_unit_sign_eq (a b : ℤˣ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (a : ℤ) * (SignType.sign x : ℤ) = (b : ℤ) * (SignType.sign y : ℤ)) :
    0 < ((a : ℤ) : ℝ) * x * (((b : ℤ) : ℝ) * y) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases lt_or_gt_of_ne hx with h1 | h1 <;> rcases lt_or_gt_of_ne hy with h2 | h2 <;>
    simp [sign_pos, sign_neg, h1, h2] at h ⊢ <;> nlinarith [h1, h2]

theorem pos_of_signs {Mm Mp Lm Lp Xm Xp Tm Tp om op nm np : ℝ}
    (hm : Lm * Mm = Xm * Tm) (hp : Lp * Mp = -(Xp * Tp)) (hT : 0 < om * Tm * (op * Tp))
    (hL : 0 < nm * Lm * (np * Lp)) (hX : 0 < om * nm * Xm * (-(op * np) * Xp))
    (ho : (om * op) ^ 2 = 1) : 0 < Mm * Mp := by
  have h : nm * Lm * (np * Lp) * (Mm * Mp) * (om * op) =
      om * nm * Xm * (-(op * np) * Xp) * (Tm * Tp) := by
    linear_combination (nm * np * om * op * (Lp * Mp)) * hm +
      (nm * np * om * op * (Xm * Tm)) * hp
  have h2 : nm * Lm * (np * Lp) * (Mm * Mp) =
      om * nm * Xm * (-(op * np) * Xp) * (om * Tm * (op * Tp)) := by
    linear_combination (om * op) * h - nm * Lm * (np * Lp) * (Mm * Mp) * ho
  have h3 := mul_pos hX hT
  rw [← h2] at h3
  exact pos_of_mul_pos_right h3 hL.le

variable {EM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  {EN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]

structure Annulus [T2Space V] (A : Ambient EV V) {r s : ℕ} {i : M → V} {j : N → V}
    (D : SheetData (EV := EV) (EM := EM) (EN := EN) r s i j)
    {B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ}
    (hB : A.IsForm B) where
  map : ℝ × ℝ → V
  domain : Set (ℝ × ℝ)
  isOpen_domain : IsOpen domain
  lower_subset : ∀ x ∈ Icc (-1 : ℝ) 1, (x, (0 : ℝ)) ∈ domain
  upper_subset : ∀ x ∈ Icc (-1 : ℝ) 1, (x, Planar.height x) ∈ domain
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ map domain
  injective_lower : ∀ x ∈ Icc (-1 : ℝ) 1,
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) map (x, 0))
  injective_upper : ∀ x ∈ Icc (-1 : ℝ) 1,
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) map (x, Planar.height x))
  apply_lower : ∀ x ∈ Icc (-1 : ℝ) 1, map (x, 0) = i (D.tubeLeft (x, 0))
  apply_upper : ∀ x ∈ Icc (-1 : ℝ) 1, map (x, Planar.height x) = j (D.tubeRight (x, 0))
  mem_lower : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 (x, (0 : ℝ)),
    (map z ∈ range i ↔ z.2 = 0) ∧ (map z ∈ range j ↔ z.2 = Planar.height z.1)
  mem_upper : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 (x, Planar.height x),
    (map z ∈ range i ↔ z.2 = 0) ∧ (map z ∈ range j ↔ z.2 = Planar.height z.1)
  eventually_neg : ∀ᶠ z in 𝓝 ((-1, 0) : ℝ × ℝ),
    map z = D.cornerNeg ((z.1 - z.2 + 1, 0), (z.2, 0))
  eventually_pos : ∀ᶠ z in 𝓝 ((1, 0) : ℝ × ℝ),
    map z = D.cornerPos ((1 - z.1 - z.2, 0), (z.2, 0))
  normalLower : ℝ → EuclideanSpace ℝ (Fin A.N)
  normalUpper : ℝ → EuclideanSpace ℝ (Fin A.N)
  frameUpper : ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin A.N)
  contDiff_normalUpper : ContDiff ℝ ∞ normalUpper
  contDiff_frameUpper : ContDiff ℝ ∞ frameUpper
  fderiv_lower : ∀ x ∈ Icc (-1 : ℝ) 1,
    fderiv ℝ (A.e ∘ map) (x, 0) (0, 1) =
      normalLower x - Planar.slope x • fderiv ℝ (A.e ∘ map) (x, 0) (1, 0)
  fderiv_upper : ∀ x ∈ Icc (-1 : ℝ) 1,
    fderiv ℝ (A.e ∘ map) (x, Planar.height x) (Planar.slope x, -Planar.lift' x) = normalUpper x
  normalLower_mem : ∀ x ∈ Icc (-1 : ℝ) 1, normalLower x ∈ A.tangent (map (x, 0))
  normalLower_orthogonal : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ a,
    B (map (x, 0)) (A.tangentMap (i ∘ D.tubeLeft) (x, 0) a) (normalLower x) = 0
  normalUpper_mem : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ (t : ℝ) (w : EuclideanSpace ℝ (Fin r)),
    t • normalUpper x + frameUpper x w ∈ A.tangent (map (x, Planar.height x))
  normalUpper_injective : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ (t : ℝ) (w : EuclideanSpace ℝ (Fin r)),
    t • normalUpper x + frameUpper x w = 0 → t = 0 ∧ w = 0
  normalUpper_orthogonal : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ a (t : ℝ) (w : EuclideanSpace ℝ (Fin r)),
    B (map (x, Planar.height x)) (A.tangentMap (j ∘ D.tubeRight) (x, 0) a)
      (t • normalUpper x + frameUpper x w) = 0
  eventually_frame_neg : ∀ᶠ x in 𝓝 (-1 : ℝ),
    normalUpper x = fderiv ℝ (A.e ∘ D.cornerNeg) (0, (x + 1, 0)) ((1, 0), 0) ∧
    ∀ w, frameUpper x w = fderiv ℝ (A.e ∘ D.cornerNeg) (0, (x + 1, 0)) ((0, w), 0)
  eventually_frame_pos : ∀ᶠ x in 𝓝 (1 : ℝ),
    normalUpper x = fderiv ℝ (A.e ∘ D.cornerPos) (0, (1 - x, 0)) ((1, 0), 0) ∧
    ∀ w, frameUpper x w = fderiv ℝ (A.e ∘ D.cornerPos) (0, (1 - x, 0)) ((0, w), 0)

theorem exists_annulus [T2Space V] [SecondCountableTopology V] (A : Ambient EV V) {r s : ℕ}
    (hs : 2 ≤ s) {i : M → V} {j : N → V} (D : SheetData (EV := EV) (EM := EM) (EN := EN) r s i j)
    {B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ}
    (hB : A.IsForm B) {δ : ℝ} (hδ : 0 < δ) (hδm : ball 0 δ ⊆ D.cornerNegDomain)
    (hδp : ball 0 δ ⊆ D.cornerPosDomain)
    (hfm : ∀ x ∈ D.cornerNeg '' ball 0 δ, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
      B x a b = A.pullForm (cornerForm r s) D.cornerNegInv x a b)
    (hfp : ∀ x ∈ D.cornerPos '' ball 0 δ, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
      B x a b = A.pullForm (cornerForm r s) D.cornerPosInv x a b)
    (e : (EM × EN) ≃L[ℝ] EV) (oM : ManifoldOrientation EM M)
    (oN : NormalOrientation EN 𝓘(ℝ, EV) j)
    (hsign : intersectionSign e oM oN i (D.tubeLeft (-1, 0)) (D.tubeRight (-1, 0)) =
      -intersectionSign e oM oN i (D.tubeLeft (1, 0)) (D.tubeRight (1, 0)))
    (hic : IsClosed (range i)) (hjc : IsClosed (range j)) :
    Nonempty (Annulus A D hB) := by
  have hm := D.isCornerChart_neg
  have hp := D.isCornerChart_pos
  have h1I : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h2I : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hcoreL : ∀ t ∈ Icc (-1 : ℝ) 1, (t, (0 : EuclideanSpace ℝ (Fin r))) ∈ D.domainLeft :=
    fun t ht => D.core_left ⟨ht, rfl⟩
  have hcoreR : ∀ t ∈ Icc (-1 : ℝ) 1, (t, (0 : EuclideanSpace ℝ (Fin s))) ∈ D.domainRight :=
    fun t ht => D.core_right ⟨ht, rfl⟩
  have hdimF : finrank ℝ (SheetModel r × SheetModel s) = finrank ℝ EV := by
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin, D.dim_eq]
    ring
  have hdimL : finrank ℝ EV = finrank ℝ (SheetModel r) + (s + 1) := by
    rw [D.dim_eq]
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
    ring
  have hdimR : finrank ℝ EV = finrank ℝ (SheetModel s) + (r + 1) := by
    rw [D.dim_eq]
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
    ring
  have hsdim : finrank ℝ (SheetModel s) = s + 1 := by
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
    ring
  have hrdim : finrank ℝ (SheetModel r) = r + 1 := by
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
    ring
  set Um : Set V := D.cornerNeg '' ball 0 δ with hUm
  set Up : Set V := D.cornerPos '' ball 0 δ with hUp
  have hUmo : IsOpen Um := hm.isChartEmbedding.isOpen_image_of_subset isOpen_ball hδm
  have hUpo : IsOpen Up := hp.isChartEmbedding.isOpen_image_of_subset isOpen_ball hδp
  have h0m : D.cornerNeg 0 ∈ Um := mem_image_of_mem _ (mem_ball_self hδ)
  have h0p : D.cornerPos 0 ∈ Up := mem_image_of_mem _ (mem_ball_self hδ)
  obtain ⟨Θ⟩ := A.exists_sheetTube (EM := EM) (s := s) D.contMDiff_left D.immersion_left
    D.embedding_left.injective D.isChartEmbedding_left D.core_left hdimL hB
  obtain ⟨Θ'⟩ := A.exists_sheetTube (EM := EN) (s := r) D.contMDiff_right D.immersion_right
    D.embedding_right.injective D.isChartEmbedding_right D.core_right hdimR hB
  have hdomm : (((-1, 0) : SheetModel r), (0 : EuclideanSpace ℝ (Fin (s + 1)))) ∈ Θ.domain :=
    Θ.core_subset ⟨⟨h1I, rfl⟩, rfl⟩
  have hdomp : (((1, 0) : SheetModel r), (0 : EuclideanSpace ℝ (Fin (s + 1)))) ∈ Θ.domain :=
    Θ.core_subset ⟨⟨h2I, rfl⟩, rfl⟩
  have hdomm' : (((-1, 0) : SheetModel s), (0 : EuclideanSpace ℝ (Fin (r + 1)))) ∈ Θ'.domain :=
    Θ'.core_subset ⟨⟨h1I, rfl⟩, rfl⟩
  have hdomp' : (((1, 0) : SheetModel s), (0 : EuclideanSpace ℝ (Fin (r + 1)))) ∈ Θ'.domain :=
    Θ'.core_subset ⟨⟨h2I, rfl⟩, rfl⟩
  have hsheetm : ∀ᶠ z in 𝓝 ((-1, 0) : SheetModel r), i (D.tubeLeft z) =
      D.cornerNeg (ContinuousLinearEquiv.refl ℝ (SheetModel r) (z - (-1, 0)), 0) := by
    have h1 : ∀ᶠ z in 𝓝 ((-1, 0) : SheetModel r), (z - (-1, 0), (0 : SheetModel s)) ∈
        D.cornerNegDomain := by
      have h2 : Continuous fun z : SheetModel r => (z - (-1, 0), (0 : SheetModel s)) := by fun_prop
      refine h2.continuousAt.preimage_mem_nhds (hm.isChartEmbedding.isOpen.mem_nhds ?_)
      rw [sub_self]
      exact hm.zero_mem
    filter_upwards [h1] with z hz
    refine Eq.trans ?_ (hm.apply_left _ hz).symm
    change i (D.tubeLeft z) = i (D.tubeLeft (-1 + (z.1 - -1), z.2 - 0))
    rw [sub_neg_eq_add, sub_zero, add_comm z.1, neg_add_cancel_left]
  have hsheetp : ∀ᶠ z in 𝓝 ((1, 0) : SheetModel r), i (D.tubeLeft z) =
      D.cornerPos (negFirst r (z - (1, 0)), 0) := by
    have h1 : ∀ᶠ z in 𝓝 ((1, 0) : SheetModel r), (negFirst r (z - (1, 0)), (0 : SheetModel s)) ∈
        D.cornerPosDomain := by
      have h2 : Continuous fun z : SheetModel r =>
          (negFirst r (z - (1, 0)), (0 : SheetModel s)) :=
        ((negFirst r).continuous.comp (continuous_id.sub continuous_const)).prodMk continuous_const
      refine h2.continuousAt.preimage_mem_nhds (hp.isChartEmbedding.isOpen.mem_nhds ?_)
      rw [sub_self, map_zero]
      exact hp.zero_mem
    filter_upwards [h1] with z hz
    refine Eq.trans ?_ (hp.apply_left _ hz).symm
    change i (D.tubeLeft z) = i (D.tubeLeft (1 - -(z.1 - 1), z.2 - 0))
    rw [sub_neg_eq_add, sub_zero, add_sub_cancel]
  have hsheetm' : ∀ᶠ z in 𝓝 ((-1, 0) : SheetModel s), j (D.tubeRight z) =
      D.cornerNeg (0, ContinuousLinearEquiv.refl ℝ (SheetModel s) (z - (-1, 0))) := by
    have h1 : ∀ᶠ z in 𝓝 ((-1, 0) : SheetModel s), ((0 : SheetModel r), z - (-1, 0)) ∈
        D.cornerNegDomain := by
      have h2 : Continuous fun z : SheetModel s => ((0 : SheetModel r), z - (-1, 0)) := by fun_prop
      refine h2.continuousAt.preimage_mem_nhds (hm.isChartEmbedding.isOpen.mem_nhds ?_)
      rw [sub_self]
      exact hm.zero_mem
    filter_upwards [h1] with z hz
    refine Eq.trans ?_ (hm.apply_right _ hz).symm
    change j (D.tubeRight z) = j (D.tubeRight (-1 + (z.1 - -1), z.2 - 0))
    rw [sub_neg_eq_add, sub_zero, add_comm z.1, neg_add_cancel_left]
  have hsheetp' : ∀ᶠ z in 𝓝 ((1, 0) : SheetModel s), j (D.tubeRight z) =
      D.cornerPos (0, negFirst s (z - (1, 0))) := by
    have h1 : ∀ᶠ z in 𝓝 ((1, 0) : SheetModel s), ((0 : SheetModel r), negFirst s (z - (1, 0))) ∈
        D.cornerPosDomain := by
      have h2 : Continuous fun z : SheetModel s =>
          ((0 : SheetModel r), negFirst s (z - (1, 0))) :=
        continuous_const.prodMk ((negFirst s).continuous.comp (continuous_id.sub continuous_const))
      refine h2.continuousAt.preimage_mem_nhds (hp.isChartEmbedding.isOpen.mem_nhds ?_)
      rw [sub_self, map_zero]
      exact hp.zero_mem
    filter_upwards [h1] with z hz
    refine Eq.trans ?_ (hp.apply_right _ hz).symm
    change j (D.tubeRight z) = j (D.tubeRight (1 - -(z.1 - 1), z.2 - 0))
    rw [sub_neg_eq_add, sub_zero, add_sub_cancel]
  obtain ⟨Lm, hLm, -⟩ := Θ.exists_tube_flat (isInnerForm_sheetForm r) (isInnerForm_sheetForm s)
    hm.isChartEmbedding hdimF hsdim hm.zero_mem hUmo (image_mono hδm) h0m hfm
    (ContinuousLinearEquiv.refl ℝ _) hdomm hsheetm
  obtain ⟨Lp, hLp, -⟩ := Θ.exists_tube_flat (isInnerForm_sheetForm r) (isInnerForm_sheetForm s)
    hp.isChartEmbedding hdimF hsdim hp.zero_mem hUpo (image_mono hδp) h0p hfp
    (negFirst r) hdomp hsheetp
  set σ : (SheetModel s × SheetModel r) ≃L[ℝ] SheetModel r × SheetModel s :=
    ContinuousLinearEquiv.prodComm ℝ (SheetModel s) (SheetModel r) with hσ
  have hswap : ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
      (W : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k W →
      IsChartEmbedding (EV := EV) (h ∘ σ) (σ.symm ∘ k) (σ ⁻¹' W) := fun h k W hc =>
    hc.comp_diffeo σ.contDiff σ.symm.contDiff σ.apply_symm_apply σ.symm_apply_apply
  have hdimF' : finrank ℝ (SheetModel s × SheetModel r) = finrank ℝ EV :=
    σ.toLinearEquiv.finrank_eq.trans hdimF
  have himageswap : ∀ (h : SheetModel r × SheetModel s → V)
      (W : Set (SheetModel r × SheetModel s)), (h ∘ σ) '' (σ ⁻¹' W) = h '' W := by
    intro h W
    rw [image_comp, image_preimage_eq W σ.surjective]
  have hflat' : ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
      (W : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k W →
      ∀ U : Set V, U ⊆ h '' W →
      (∀ x ∈ U, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
        B x a b = A.pullForm (cornerForm r s) k x a b) →
      ∀ x ∈ U, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
        B x a b = A.pullForm (prodForm (sheetForm s) (sheetForm r)) (σ.symm ∘ k) x a b := by
    intro h k W hc U hUW hfl x hx a ha b hb
    have hk := (A.contDiffAt_comp_retract hc.isOpen_image hc.contMDiffOn_inv
      (hUW hx)).differentiableAt (by simp)
    rw [hfl x hx a ha b hb]
    exact (A.pullForm_swap (β₁ := sheetForm r) (β₂ := sheetForm s) hk a b).symm
  obtain ⟨Lm', hLm', -⟩ := Θ'.exists_tube_flat (F₁ := SheetModel s) (F₂ := SheetModel r)
    (isInnerForm_sheetForm s) (isInnerForm_sheetForm r) (hswap _ _ _ hm.isChartEmbedding) hdimF'
    hrdim (show (0 : SheetModel s × SheetModel r) ∈ σ ⁻¹' D.cornerNegDomain by
      rw [mem_preimage, map_zero]
      exact hm.zero_mem) hUmo (by rw [himageswap]; exact image_mono hδm)
    (show (D.cornerNeg ∘ σ) 0 ∈ Um by rw [comp_apply, map_zero]; exact h0m)
    (hflat' _ _ _ hm.isChartEmbedding Um (image_mono hδm) hfm)
    (ContinuousLinearEquiv.refl ℝ _) hdomm' hsheetm'
  obtain ⟨Lp', hLp', -⟩ := Θ'.exists_tube_flat (F₁ := SheetModel s) (F₂ := SheetModel r)
    (isInnerForm_sheetForm s) (isInnerForm_sheetForm r) (hswap _ _ _ hp.isChartEmbedding) hdimF'
    hrdim (show (0 : SheetModel s × SheetModel r) ∈ σ ⁻¹' D.cornerPosDomain by
      rw [mem_preimage, map_zero]
      exact hp.zero_mem) hUpo (by rw [himageswap]; exact image_mono hδp)
    (show (D.cornerPos ∘ σ) 0 ∈ Up by rw [comp_apply, map_zero]; exact h0p)
    (hflat' _ _ _ hp.isChartEmbedding Up (image_mono hδp) hfp)
    (negFirst s) hdomp' hsheetp'
  have hXm : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F],
      Tendsto (fun x : ℝ => ((x + 1, 0) : ℝ × F)) (𝓝 (-1)) (𝓝 0) := by
    intro F _ _
    have h : Continuous fun x : ℝ => ((x + 1, 0) : ℝ × F) := by fun_prop
    exact h.tendsto' (-1) 0 (by simp)
  have hXp : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F],
      Tendsto (fun x : ℝ => ((1 - x, 0) : ℝ × F)) (𝓝 1) (𝓝 0) := by
    intro F _ _
    have h : Continuous fun x : ℝ => ((1 - x, 0) : ℝ × F) := by fun_prop
    exact h.tendsto' 1 0 (by simp)
  have hXmc : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ContDiff ℝ ∞ (fun x : ℝ => ((x + 1, 0) : ℝ × F)) := by
    intro F _ _
    exact (contDiff_id.add contDiff_const).prodMk contDiff_const
  have hXpc : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ContDiff ℝ ∞ (fun x : ℝ => ((1 - x, 0) : ℝ × F)) := by
    intro F _ _
    exact (contDiff_const.sub contDiff_id).prodMk contDiff_const
  set f1 : SheetModel s := (1, 0) with hf1
  have hf10 : f1 ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have germ0 : ∀ (L : SheetModel r → EuclideanSpace ℝ (Fin (s + 1)) →L[ℝ] SheetModel s)
      (X : ℝ → SheetModel r) (x₀ : ℝ), ContDiff ℝ ∞ X → Tendsto X (𝓝 x₀) (𝓝 0) →
      (∀ᶠ Y in 𝓝 0, ContDiffAt ℝ ∞ L Y ∧ (L Y).IsInvertible) →
      (∀ᶠ x in 𝓝 x₀, (L (X x)).IsInvertible) ∧
      ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun x => (L (X x)).inverse f1) x := by
    intro L X x₀ hX hXt hL
    have h := hXt.eventually hL
    refine ⟨h.mono fun x hx => hx.2, h.mono fun x hx => ?_⟩
    have h1 : ContDiffAt ℝ ∞ (fun x => L (X x)) x := hx.1.comp x hX.contDiffAt
    exact (contDiffAt_inverse_apply h1 hx.2).clm_apply contDiffAt_const
  have hLm1 := germ0 Lm _ (-1) hXmc hXm (hLm.mono fun Y hY => ⟨hY.1, hY.2.1⟩)
  have hLp1 := germ0 Lp _ 1 hXpc hXp (hLp.mono fun Y hY => ⟨hY.1, hY.2.1⟩)
  obtain ⟨am, ham, hame⟩ := exists_smooth_germ hLm1.2
  obtain ⟨ap, hap, hape⟩ := exists_smooth_germ hLp1.2
  have hinv0 : ∀ (L : EuclideanSpace ℝ (Fin (s + 1)) →L[ℝ] SheetModel s), L.IsInvertible →
      L.inverse f1 ≠ 0 := by
    intro L hL h
    have h1 := hL.self_apply_inverse f1
    rw [h, map_zero] at h1
    exact hf10 h1.symm
  have ham0 : am (-1) ≠ 0 := by
    rw [hame.self_of_nhds]
    exact hinv0 _ hLm1.1.self_of_nhds
  have hap0 : ap 1 ≠ 0 := by
    rw [hape.self_of_nhds]
    exact hinv0 _ hLp1.1.self_of_nhds
  have : Nontrivial (EuclideanSpace ℝ (Fin (s + 1))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨c0, hc0, hc0m, hc0p, hc00⟩ := exists_nonvanishing_path
    (by rw [finrank_euclideanSpace_fin]; omega : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (s + 1))))
    ham hap ham0 hap0
  set σF : EuclideanSpace ℝ (Fin (r + 1)) ≃L[ℝ] SheetModel r :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hrdim]) with hσF
  have germ1 : ∀ (L : SheetModel s → EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] SheetModel r)
      (X : ℝ → SheetModel s) (x₀ : ℝ), ContDiff ℝ ∞ X → Tendsto X (𝓝 x₀) (𝓝 0) →
      (∀ᶠ Y in 𝓝 0, ContDiffAt ℝ ∞ L Y ∧ (L Y).IsInvertible) →
      (∀ᶠ x in 𝓝 x₀, (L (X x)).IsInvertible) ∧
      ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fun x => (L (X x)).inverse.comp
        (σF : EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] SheetModel r)) x := by
    intro L X x₀ hX hXt hL
    have h := hXt.eventually hL
    refine ⟨h.mono fun x hx => hx.2, h.mono fun x hx => ?_⟩
    have h1 : ContDiffAt ℝ ∞ (fun x => L (X x)) x := hx.1.comp x hX.contDiffAt
    exact (contDiffAt_inverse_apply h1 hx.2).clm_comp contDiffAt_const
  have hLm2 := germ1 Lm' _ (-1) hXmc hXm (hLm'.mono fun Y hY => ⟨hY.1, hY.2.1⟩)
  have hLp2 := germ1 Lp' _ 1 hXpc hXp (hLp'.mono fun Y hY => ⟨hY.1, hY.2.1⟩)
  obtain ⟨bm, hbm, hbme⟩ := exists_smooth_germ hLm2.2
  obtain ⟨bp, hbp, hbpe⟩ := exists_smooth_germ hLp2.2
  set G : ℝ → EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun x =>
    (A.tangentMap (i ∘ D.tubeLeft) (x, 0)).comp
      (σF : EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] SheetModel r) with hG
  set F : ℝ → EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun x =>
    Θ'.normal (x, 0) with hF
  have hFc : ContDiff ℝ ∞ F :=
    Θ'.contDiff_normal.comp (contDiff_id.prodMk contDiff_const)
  have hbasem : i (D.tubeLeft (-1, 0)) = j (D.tubeRight (-1, 0)) :=
    D.cornerNeg_zero.1.symm.trans D.cornerNeg_zero.2
  have hbasep : i (D.tubeLeft (1, 0)) = j (D.tubeRight (1, 0)) :=
    D.cornerPos_zero.1.symm.trans D.cornerPos_zero.2
  have hsheetfd : ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
      (W : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k W → (0 : _) ∈ W →
      ∀ (S : SheetModel r ≃L[ℝ] SheetModel r) (z₀ : SheetModel r), (z₀, (0 : _)) ∈ Θ.domain →
      (∀ᶠ z in 𝓝 z₀, i (D.tubeLeft z) = h (S (z - z₀), 0)) → ∀ v,
      fderiv ℝ (A.e ∘ h) 0 (v, 0) = A.tangentMap (i ∘ D.tubeLeft) z₀ (S.symm v) := by
    intro h k W hc h0W S z₀ hz₀ hsheet v
    have h1 : HasFDerivAt (A.e ∘ h) (fderiv ℝ (A.e ∘ h) 0) 0 := by
      have h2 : ContMDiffOn 𝓘(ℝ, SheetModel r × SheetModel s)
          𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ h) W :=
        A.contMDiff.comp_contMDiffOn hc.contMDiffOn
      exact (((contMDiffOn_iff_contDiffOn.mp h2).contDiffAt
        (hc.isOpen.mem_nhds h0W)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun z => (S (z - z₀), (0 : SheetModel s)))
        ((ContinuousLinearMap.inl ℝ (SheetModel r) (SheetModel s)).comp
          (S : SheetModel r →L[ℝ] SheetModel r)) z₀ := by
      have h4 : HasFDerivAt (fun z => S (z - z₀)) (S : SheetModel r →L[ℝ] SheetModel r) z₀ :=
        (S : SheetModel r →L[ℝ] SheetModel r).hasFDerivAt.comp z₀
          ((hasFDerivAt_id (𝕜 := ℝ) z₀).sub_const z₀)
      exact h4.prodMk (hasFDerivAt_const _ _)
    have h5 : HasFDerivAt (A.e ∘ (i ∘ D.tubeLeft)) ((fderiv ℝ (A.e ∘ h) 0).comp
        ((ContinuousLinearMap.inl ℝ (SheetModel r) (SheetModel s)).comp
          (S : SheetModel r →L[ℝ] SheetModel r))) z₀ := by
      have h1' : HasFDerivAt (A.e ∘ h) (fderiv ℝ (A.e ∘ h) 0)
          ((fun z => (S (z - z₀), (0 : SheetModel s))) z₀) := by
        change HasFDerivAt _ _ (S (z₀ - z₀), (0 : SheetModel s))
        rw [sub_self, map_zero]
        exact h1
      refine (h1'.comp z₀ h3).congr_of_eventuallyEq ?_
      filter_upwards [hsheet] with z hz
      change A.e (i (D.tubeLeft z)) = A.e (h (S (z - z₀), 0))
      rw [hz]
    rw [Ambient.tangentMap, h5.fderiv]
    change _ = fderiv ℝ (A.e ∘ h) 0 (S (S.symm v), 0)
    rw [S.apply_symm_apply]
  have hFM : ∀ (h : SheetModel r × SheetModel s → V)
      (L : SheetModel s → EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] SheetModel r)
      (z₀ : SheetModel s) (S : SheetModel s ≃L[ℝ] SheetModel s),
      (∀ᶠ X in 𝓝 0, ContDiffAt ℝ ∞ L X ∧ (L X).IsInvertible ∧
        ∀ w, Θ'.normal (z₀ + S.symm X) w = fderiv ℝ (A.e ∘ (h ∘ σ)) (X, 0) (0, L X w)) →
      DifferentiableAt ℝ (A.e ∘ h) 0 →
      ∀ v, Θ'.normal z₀ ((L 0).inverse (σF v)) = fderiv ℝ (A.e ∘ h) 0 (σF v, 0) := by
    intro h L z₀ S hL hd v
    obtain ⟨-, hi, hn⟩ := hL.self_of_nhds
    have h1 := hn ((L 0).inverse (σF v))
    rw [map_zero, add_zero, hi.self_apply_inverse] at h1
    rw [h1]
    have h2 : HasFDerivAt (A.e ∘ (h ∘ σ)) ((fderiv ℝ (A.e ∘ h) 0).comp
        (σ : (SheetModel s × SheetModel r) →L[ℝ] SheetModel r × SheetModel s)) 0 := by
      have h3 : HasFDerivAt (A.e ∘ h) (fderiv ℝ (A.e ∘ h) 0)
          ((σ : (SheetModel s × SheetModel r) →L[ℝ] SheetModel r × SheetModel s) 0) := by
        rw [map_zero]
        exact hd.hasFDerivAt
      exact h3.comp 0
        (σ : (SheetModel s × SheetModel r) →L[ℝ] SheetModel r × SheetModel s).hasFDerivAt
    have h4 : ((0 : SheetModel s), (0 : SheetModel r)) = 0 := rfl
    rw [h4, h2.fderiv]
    rfl
  have hed : ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
      (W : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k W → (0 : _) ∈ W →
      DifferentiableAt ℝ (A.e ∘ h) 0 := by
    intro h k W hc h0W
    have h2 : ContMDiffOn 𝓘(ℝ, SheetModel r × SheetModel s)
        𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ h) W := A.contMDiff.comp_contMDiffOn hc.contMDiffOn
    exact ((contMDiffOn_iff_contDiffOn.mp h2).contDiffAt
      (hc.isOpen.mem_nhds h0W)).differentiableAt (by simp)
  have hGm : ∀ v, F (-1) (bm (-1) v) = G (-1) v := by
    intro v
    rw [hbme.self_of_nhds]
    have h1 := hFM D.cornerNeg Lm' (-1, 0) (ContinuousLinearEquiv.refl ℝ _) hLm'
      (hed _ _ _ hm.isChartEmbedding hm.zero_mem) v
    have h2 := hsheetfd _ _ _ hm.isChartEmbedding hm.zero_mem (ContinuousLinearEquiv.refl ℝ _)
      (-1, 0) hdomm hsheetm (σF v)
    have h3 : ((-1 + 1, 0) : SheetModel s) = 0 := by
      rw [neg_add_cancel]
      rfl
    change Θ'.normal (-1, 0) ((Lm' (-1 + 1, 0)).inverse (σF v)) = _
    rw [h3, h1, h2]
    rfl
  have hGp : ∀ v, F 1 (bp 1 v) = G 1 (σF.symm (negFirst r (σF v))) := by
    intro v
    rw [hbpe.self_of_nhds]
    have h1 := hFM D.cornerPos Lp' (1, 0) (negFirst s) hLp'
      (hed _ _ _ hp.isChartEmbedding hp.zero_mem) v
    have h2 := hsheetfd _ _ _ hp.isChartEmbedding hp.zero_mem (negFirst r) (1, 0) hdomp hsheetp
      (σF v)
    have h3 : ((1 - 1, 0) : SheetModel s) = 0 := by
      rw [sub_self]
      rfl
    have h4 : (negFirst r).symm (σF v) = negFirst r (σF v) := by
      rw [ContinuousLinearEquiv.symm_apply_eq]
      refine Prod.ext ?_ rfl
      change (σF v).1 = - -(σF v).1
      rw [neg_neg]
    change Θ'.normal (1, 0) ((Lp' (1 - 1, 0)).inverse (σF v)) =
      A.tangentMap (i ∘ D.tubeLeft) (1, 0) (σF (σF.symm (negFirst r (σF v))))
    rw [h3, h1, h2, h4, σF.apply_symm_apply]
  have hdet : 0 < (bm (-1)).det * (bp 1).det := by
    set τ : EM ≃L[ℝ] EuclideanSpace ℝ (Fin (r + 1)) := ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin]
      have h := D.immersion_left (D.tubeLeft (-1, 0))
      have hc := D.isChartEmbedding_left
      have h1 : finrank ℝ EM = finrank ℝ (SheetModel r) := by
        have hz : (((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin r)))) ∈ D.domainLeft := hcoreL _ h1I
        have hκd : MDifferentiableAt 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) D.tubeLeft (-1, 0) :=
          (hc.contMDiffOn.contMDiffAt (hc.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
        have hgd : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, SheetModel r) D.tubeLeftInv
            (D.tubeLeft (-1, 0)) :=
          (hc.contMDiffOn_inv.contMDiffAt (hc.isOpen_image.mem_nhds
            (mem_image_of_mem _ hz))).mdifferentiableAt (by simp)
        have hcomp := HasMFDerivAt.comp ((-1, 0) : SheetModel r) hgd.hasMFDerivAt hκd.hasMFDerivAt
        have hid : HasMFDerivAt 𝓘(ℝ, SheetModel r) 𝓘(ℝ, SheetModel r)
            (D.tubeLeftInv ∘ D.tubeLeft) (-1, 0) (ContinuousLinearMap.id ℝ (SheetModel r)) :=
          (hasMFDerivAt_id ((-1, 0) : SheetModel r)).congr_of_eventuallyEq (by
            filter_upwards [hc.isOpen.mem_nhds hz] with y hy
            exact hc.left_inv y hy)
        have hcomp' := HasMFDerivAt.comp (D.tubeLeft (-1, 0))
          (show HasMFDerivAt 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) D.tubeLeft
              (D.tubeLeftInv (D.tubeLeft (-1, 0)))
              (mfderiv 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) D.tubeLeft (-1, 0)) by
            rw [hc.left_inv _ hz]
            exact hκd.hasMFDerivAt) hgd.hasMFDerivAt
        have hid' : HasMFDerivAt 𝓘(ℝ, EM) 𝓘(ℝ, EM) (D.tubeLeft ∘ D.tubeLeftInv)
            (D.tubeLeft (-1, 0)) (ContinuousLinearMap.id ℝ EM) :=
          (hasMFDerivAt_id (D.tubeLeft (-1, 0))).congr_of_eventuallyEq (by
            filter_upwards [hc.isOpen_image.mem_nhds (mem_image_of_mem _ hz)] with y hy
            exact (hc.right_inv hy).1)
        have i1 : Injective (show SheetModel r →L[ℝ] EM from
            mfderiv 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) D.tubeLeft (-1, 0)) :=
          Function.LeftInverse.injective
            (g := show EM →L[ℝ] SheetModel r from
              mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, SheetModel r) D.tubeLeftInv (D.tubeLeft (-1, 0)))
            fun v => (DFunLike.congr_fun (hasMFDerivAt_unique hcomp hid) v :)
        have i2 : Surjective (show SheetModel r →L[ℝ] EM from
            mfderiv 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) D.tubeLeft (-1, 0)) := fun y =>
          ⟨(show EM →L[ℝ] SheetModel r from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, SheetModel r) D.tubeLeftInv
            (D.tubeLeft (-1, 0))) y, (DFunLike.congr_fun (hasMFDerivAt_unique hcomp' hid') y :)⟩
        exact ((LinearEquiv.ofBijective (show SheetModel r →L[ℝ] EM from
          mfderiv 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) D.tubeLeft (-1, 0)).toLinearMap
          ⟨i1, i2⟩).finrank_eq).symm
      rw [h1, hrdim]) with hτ
    set e' : (EuclideanSpace ℝ (Fin (r + 1)) × EN) ≃L[ℝ] EV :=
      (τ.symm.prodCongr (ContinuousLinearEquiv.refl ℝ EN)).trans e with he'
    have hκinj : ∀ x, (x, (0 : EuclideanSpace ℝ (Fin r))) ∈ D.domainLeft →
        Injective (show ℝ × EuclideanSpace ℝ (Fin r) →L[ℝ] EM from
          mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EM)
            (uncurry fun a b => D.tubeLeft (a, b)) (x, 0)) := by
      intro x hx
      have hc := D.isChartEmbedding_left
      have hκd : MDifferentiableAt 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) D.tubeLeft (x, 0) :=
        (hc.contMDiffOn.contMDiffAt (hc.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
      have hgd : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, SheetModel r) D.tubeLeftInv
          (D.tubeLeft (x, 0)) :=
        (hc.contMDiffOn_inv.contMDiffAt (hc.isOpen_image.mem_nhds
          (mem_image_of_mem _ hx))).mdifferentiableAt (by simp)
      have hcomp := HasMFDerivAt.comp ((x, 0) : SheetModel r) hgd.hasMFDerivAt hκd.hasMFDerivAt
      have hid : HasMFDerivAt 𝓘(ℝ, SheetModel r) 𝓘(ℝ, SheetModel r)
          (D.tubeLeftInv ∘ D.tubeLeft) (x, 0) (ContinuousLinearMap.id ℝ (SheetModel r)) :=
        (hasMFDerivAt_id ((x, 0) : SheetModel r)).congr_of_eventuallyEq (by
          filter_upwards [hc.isOpen.mem_nhds hx] with y hy
          exact hc.left_inv y hy)
      exact Function.LeftInverse.injective
        (g := show EM →L[ℝ] SheetModel r from
          mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, SheetModel r) D.tubeLeftInv (D.tubeLeft (x, 0)))
        fun v => (DFunLike.congr_fun (hasMFDerivAt_unique hcomp hid) v :)
    set τA : ℝ → EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (r + 1)) := fun x =>
      (τ : EM →L[ℝ] EuclideanSpace ℝ (Fin (r + 1))).comp
        ((show ℝ × EuclideanSpace ℝ (Fin r) →L[ℝ] EM from
          mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, EM)
            (uncurry fun a b => D.tubeLeft (a, b)) (x, 0)).comp
          (σF : EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] SheetModel r)) with hτA
    set sM : ℝ → ℤ := fun x =>
      (oM.sign (D.tubeLeft (x, 0)) : ℤ) * (SignType.sign (τA x).det : ℤ) with hsM
    set Λ : ℝ → EV →L[ℝ] EV := fun x => (ContinuousLinearMap.coprod
      ((show EuclideanSpace ℝ (Fin A.N) →L[ℝ] EV from
        A.coleft (j (D.tubeRight (x, 0))) (chartAt EV (j (D.tubeRight (x, 0)))
          (j (D.tubeRight (x, 0))))).comp (F x))
      (show EN →L[ℝ] EV from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (D.tubeRight (x, 0)))).comp
        (e'.symm : EV →L[ℝ] EuclideanSpace ℝ (Fin (r + 1)) × EN) with hΛ
    set sN : ℝ → ℤ := fun x =>
      (oN.sign (D.tubeRight (x, 0)) : ℤ) * (SignType.sign (Λ x).det : ℤ) with hsN
    have hsMc : sM (-1) = sM 1 := by
      refine eq_of_eventually_eq_on_Icc fun x hx => nhdsWithin_le_nhds ?_
      exact eventually_sign_left (P := EuclideanSpace ℝ (Fin (r + 1))) oM
        (κ := fun a b => D.tubeLeft (a, b)) D.isChartEmbedding_left.isOpen
        D.isChartEmbedding_left.contMDiffOn τ (hcoreL x hx) hκinj σF
    have hθ : ∀ x ∈ Icc (-1 : ℝ) 1, (((x, (0 : EuclideanSpace ℝ (Fin s))) : SheetModel s),
        (0 : EuclideanSpace ℝ (Fin (r + 1)))) ∈ Θ'.domain := fun x hx =>
      Θ'.core_subset ⟨⟨hx, rfl⟩, rfl⟩
    have hΛinj : ∀ x, (((x, (0 : EuclideanSpace ℝ (Fin s))) : SheetModel s)) ∈ D.domainRight →
        (((x, (0 : EuclideanSpace ℝ (Fin s))) : SheetModel s),
          (0 : EuclideanSpace ℝ (Fin (r + 1)))) ∈ Θ'.domain → Injective (ContinuousLinearMap.coprod
        ((show EuclideanSpace ℝ (Fin A.N) →L[ℝ] EV from
          A.coleft (j (D.tubeRight (x, 0))) (chartAt EV (j (D.tubeRight (x, 0)))
            (j (D.tubeRight (x, 0))))).comp (F x))
        (show EN →L[ℝ] EV from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j (D.tubeRight (x, 0)))) := by
      intro x hsR hd
      refine (injective_iff_map_eq_zero _).mpr fun p hp' => ?_
      set y := D.tubeRight (x, 0) with hy
      obtain ⟨u, hu⟩ := Θ'.normal_mem _ _ hd p.1
      have hu' : (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
          mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (j y)) u = F x p.1 := hu
      set dj : EN →L[ℝ] EV := mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j y with hdj
      have h1 : u + dj p.2 = 0 := by
        have h2 : A.lift (j y) (F x p.1) + dj p.2 = 0 := hp'
        rwa [← hu', A.lift_mfderiv] at h2
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, EN)) (I' := 𝓘(ℝ, EV))
        (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) y (g := A.e) (f := j)
        (A.contMDiff.mdifferentiableAt (by simp)) (D.contMDiff_right.mdifferentiableAt (by simp))
      have htm : ∀ q : EN, ∃ a : SheetModel s, A.tangentMap (j ∘ D.tubeRight) (x, 0) a =
          (show EN →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
            mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ j) y) q := by
        intro q
        have hc := D.isChartEmbedding_right
        have hκd : MDifferentiableAt 𝓘(ℝ, SheetModel s) 𝓘(ℝ, EN) D.tubeRight (x, 0) :=
          (hc.contMDiffOn.contMDiffAt (hc.isOpen.mem_nhds hsR)).mdifferentiableAt (by simp)
        have hgd : MDifferentiableAt 𝓘(ℝ, EN) 𝓘(ℝ, SheetModel s) D.tubeRightInv y :=
          (hc.contMDiffOn_inv.contMDiffAt (hc.isOpen_image.mem_nhds
            (mem_image_of_mem _ hsR))).mdifferentiableAt (by simp)
        have hcomp' := HasMFDerivAt.comp y
          (show HasMFDerivAt 𝓘(ℝ, SheetModel s) 𝓘(ℝ, EN) D.tubeRight (D.tubeRightInv y)
              (mfderiv 𝓘(ℝ, SheetModel s) 𝓘(ℝ, EN) D.tubeRight (x, 0)) by
            rw [hy, hc.left_inv _ hsR]
            exact hκd.hasMFDerivAt) hgd.hasMFDerivAt
        have hid' : HasMFDerivAt 𝓘(ℝ, EN) 𝓘(ℝ, EN) (D.tubeRight ∘ D.tubeRightInv) y
            (ContinuousLinearMap.id ℝ EN) :=
          (hasMFDerivAt_id y).congr_of_eventuallyEq (by
            filter_upwards [hc.isOpen_image.mem_nhds (mem_image_of_mem _ hsR)] with z hz
            exact (hc.right_inv hz).1)
        set a : SheetModel s := (show EN →L[ℝ] SheetModel s from
          mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, SheetModel s) D.tubeRightInv y) q with ha
        have ha' : (show SheetModel s →L[ℝ] EN from
            mfderiv 𝓘(ℝ, SheetModel s) 𝓘(ℝ, EN) D.tubeRight (x, 0)) a = q :=
          (DFunLike.congr_fun (hasMFDerivAt_unique hcomp' hid') q :)
        refine ⟨a, ?_⟩
        have h3 := mfderiv_comp (I := 𝓘(ℝ, SheetModel s)) (I' := 𝓘(ℝ, EN))
          (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) ((x, 0) : SheetModel s) (g := A.e ∘ j)
          (f := D.tubeRight) ((A.contMDiff.comp D.contMDiff_right).mdifferentiableAt (by simp)) hκd
        rw [mfderiv_eq_fderiv] at h3
        have h4 := DFunLike.congr_fun h3 a
        refine h4.trans ?_
        exact congrArg (show EN →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
          mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ j) y) ha'
      have horth : ∀ q : EN, B (j y) ((show EN →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
          mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ j) y) q) (F x p.1) = 0 := by
        intro q
        obtain ⟨a, ha⟩ := htm q
        rw [← ha]
        exact Θ'.normal_orthogonal _ _ hd _ _
      have hFp : F x p.1 = (show EN →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
          mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ j) y) (-p.2) := by
        rw [← hu']
        have h2 : u = dj (-p.2) := by
          rw [map_neg]
          exact eq_neg_of_add_eq_zero_left h1
        rw [h2]
        exact (DFunLike.congr_fun hcomp (-p.2)).symm
      have h0 : F x p.1 = 0 := by
        by_contra h
        have h2 := hB.pos _ _ (Θ'.normal_mem _ _ hd p.1) h
        have h3 := horth (-p.2)
        rw [← hFp] at h3
        exact h2.ne' h3
      have hp1 : p.1 = 0 := (Θ'.injective_normal _ _ hd) (h0.trans (map_zero (F x)).symm)
      have hu0 : u = 0 := A.injective_mfderiv (j y) (hu'.trans (h0.trans (map_zero
        (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
          mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (j y))).symm))
      have hp2 : p.2 = 0 := by
        rw [hu0, zero_add] at h1
        exact D.immersion_right y (h1.trans (map_zero dj).symm)
      exact Prod.ext hp1 hp2
    have hsNc : sN (-1) = sN 1 := by
      refine eq_of_eventually_eq_on_Icc fun x hx => nhdsWithin_le_nhds ?_
      have hβc : ContinuousAt (fun x => D.tubeRight (x, 0)) x :=
        ContinuousAt.comp (x := x) (f := fun x : ℝ => ((x, 0) : SheetModel s))
          (D.isChartEmbedding_right.contMDiffOn.continuousOn.continuousAt
            (D.isChartEmbedding_right.isOpen.mem_nhds (hcoreR x hx)))
          (continuous_id.prodMk continuous_const).continuousAt
      have hopen : ∀ᶠ y in 𝓝 x, (((y, (0 : EuclideanSpace ℝ (Fin s))) : SheetModel s),
          (0 : EuclideanSpace ℝ (Fin (r + 1)))) ∈ Θ'.domain := by
        have h : Continuous fun y : ℝ => (((y, (0 : EuclideanSpace ℝ (Fin s))) : SheetModel s),
            (0 : EuclideanSpace ℝ (Fin (r + 1)))) := by fun_prop
        exact h.continuousAt.preimage_mem_nhds (Θ'.isChartEmbedding.isOpen.mem_nhds (hθ x hx))
      have hopenR : ∀ᶠ y in 𝓝 x,
          (((y, (0 : EuclideanSpace ℝ (Fin s))) : SheetModel s)) ∈ D.domainRight := by
        have h : Continuous fun y : ℝ => (((y, (0 : EuclideanSpace ℝ (Fin s))) : SheetModel s)) := by
          fun_prop
        exact h.continuousAt.preimage_mem_nhds
          (D.isChartEmbedding_right.isOpen.mem_nhds (hcoreR x hx))
      exact A.eventually_sign_right (P := EuclideanSpace ℝ (Fin (r + 1))) D.contMDiff_right oN
        (β := fun y => D.tubeRight (y, 0)) hβc hFc.continuous.continuousAt
        (hopen.mono fun y hy v => Θ'.normal_mem _ _ hy v) e'
        (by
          filter_upwards [hopenR, hopen] with y h1 h2
          exact hΛinj y h1 h2)
    set dX : ℝ → ℝ := fun x => LinearMap.det
      ((crossingDerivative EM EN 𝓘(ℝ, EV) i j (D.tubeLeft (x, 0))
          (D.tubeRight (x, 0)) : EM × EN →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] EM × EN)) with hdX
    have hchain : ∀ x₀ : ℝ, ∀ (R M' : EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (r + 1))), i (D.tubeLeft (x₀, 0)) = j (D.tubeRight (x₀, 0)) →
        (x₀, (0 : EuclideanSpace ℝ (Fin r))) ∈ D.domainLeft →
        (∀ v, F x₀ (M' v) = G x₀ (R v)) →
        (Λ x₀).det * M'.det = dX x₀ * ((τA x₀).det * R.det) := by
      intro x₀ R M' hq hz hFG
      set m := D.tubeLeft (x₀, 0) with hm'
      set y := D.tubeRight (x₀, 0) with hy
      set Di : EM →L[ℝ] EV := mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) i m with hDi
      set Dj : EN →L[ℝ] EV := mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j y with hDj
      set K : EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] EM := (show SheetModel r →L[ℝ] EM from
        mfderiv 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) D.tubeLeft (x₀, 0)).comp
          (σF : EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] SheetModel r) with hK
      have hκd : MDifferentiableAt 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) D.tubeLeft (x₀, 0) :=
        (D.isChartEmbedding_left.contMDiffOn.contMDiffAt
          (D.isChartEmbedding_left.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
      have hCF : ∀ v, A.lift (j y) (F x₀ (M' v)) = Di (K (R v)) := by
        intro v
        have h1 := mfderiv_comp (I := 𝓘(ℝ, SheetModel r)) (I' := 𝓘(ℝ, EM))
          (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) ((x₀, 0) : SheetModel r) (g := A.e ∘ i)
          (f := D.tubeLeft) ((A.contMDiff.comp D.contMDiff_left).mdifferentiableAt (by simp)) hκd
        rw [mfderiv_eq_fderiv] at h1
        have h2 := mfderiv_comp (I := 𝓘(ℝ, EM)) (I' := 𝓘(ℝ, EV))
          (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) m (g := A.e) (f := i)
          (A.contMDiff.mdifferentiableAt (by simp)) (D.contMDiff_left.mdifferentiableAt (by simp))
        have h3 : A.tangentMap (i ∘ D.tubeLeft) (x₀, 0) (σF (R v)) =
            (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
              mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (i m)) (Di (K (R v))) :=
          (DFunLike.congr_fun h1 (σF (R v))).trans (DFunLike.congr_fun h2 (K (R v)))
        have h4 : F x₀ (M' v) = (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
            mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (j y)) (Di (K (R v))) := by
          rw [hFG v, ← hq]
          exact h3
        rw [h4, A.lift_mfderiv]
      set X : EM × EN →L[ℝ] EV := crossingDerivative EM EN 𝓘(ℝ, EV) i j m y with hX
      have hL : (Λ x₀ : EV →ₗ[ℝ] EV) ∘ₗ ((e'.toLinearEquiv : (EuclideanSpace ℝ (Fin (r + 1)) × EN) →ₗ[ℝ] EV) ∘ₗ
          (LinearMap.prodMap (M' : EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (r + 1))) (LinearMap.id : EN →ₗ[ℝ] EN)) ∘ₗ
            (e'.toLinearEquiv.symm : EV →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (r + 1)) × EN)) =
          ((X : EM × EN →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] EM × EN)) ∘ₗ
            ((e.toLinearEquiv : (EM × EN) →ₗ[ℝ] EV) ∘ₗ
              (LinearMap.prodMap ((K.comp (R.comp (τ : EM →L[ℝ]
                  EuclideanSpace ℝ (Fin (r + 1))))) : EM →ₗ[ℝ] EM) (LinearMap.id : EN →ₗ[ℝ] EN)) ∘ₗ
                (e.toLinearEquiv.symm : EV →ₗ[ℝ] EM × EN)) := by
        refine LinearMap.ext fun v => ?_
        set a := e.symm v with ha
        have h1 : e'.symm v = (τ a.1, a.2) := rfl
        have h2 : (X ∘L (e.symm : EV →L[ℝ] EM × EN)) (e (K (R (τ a.1)), a.2)) =
            Di (K (R (τ a.1))) + Dj a.2 := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]
          rfl
        have h3 : (Λ x₀) (e' (M' (e'.symm v).1, (e'.symm v).2)) =
            A.lift (j y) (F x₀ (M' (τ a.1))) + Dj a.2 := by
          change (ContinuousLinearMap.coprod _ _)
            (e'.symm (e' (M' (e'.symm v).1, (e'.symm v).2))) = _
          rw [e'.symm_apply_apply, h1]
          rfl
        change (Λ x₀) (e' (M' (e'.symm v).1, (e'.symm v).2)) =
          (X ∘L (e.symm : EV →L[ℝ] EM × EN)) (e (K (R (τ a.1)), a.2))
        rw [h2, h3, hCF]
      have hd := congrArg LinearMap.det hL
      have hdK : LinearMap.det ((K.comp (R.comp (τ : EM →L[ℝ]
          EuclideanSpace ℝ (Fin (r + 1))))) : EM →ₗ[ℝ] EM) = (τA x₀).det * R.det := by
        rw [← LinearMap.det_conj _ τ.toLinearEquiv]
        have h : (τ.toLinearEquiv : EM →ₗ[ℝ] EuclideanSpace ℝ (Fin (r + 1))) ∘ₗ
            ((K.comp (R.comp (τ : EM →L[ℝ]
              EuclideanSpace ℝ (Fin (r + 1))))) : EM →ₗ[ℝ] EM) ∘ₗ
              (τ.toLinearEquiv.symm : EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ] EM) =
            (τA x₀ : EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (r + 1))) ∘ₗ (R : EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (r + 1))) := by
          refine LinearMap.ext fun v => ?_
          change τ (K (R (τ (τ.symm v)))) = τ (K (R v))
          rw [τ.apply_symm_apply]
        rw [h, LinearMap.det_comp]
      rw [LinearMap.det_comp, LinearMap.det_comp (_ ∘ₗ _), LinearMap.det_conj,
        LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_id,
        mul_one, mul_one, hdK] at hd
      exact hd
    have hneg : LinearMap.det (negFirst r : SheetModel r →ₗ[ℝ] SheetModel r) = -1 := by
      have h : (negFirst r : SheetModel r →ₗ[ℝ] SheetModel r) =
          LinearMap.prodMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
            (LinearMap.id : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] _) := rfl
      rw [h, LinearMap.det_prodMap, LinearMap.det_id, mul_one, LinearMap.det_ring]
      rfl
    set Rn : EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (r + 1)) :=
      (σF.symm : SheetModel r →L[ℝ] EuclideanSpace ℝ (Fin (r + 1))).comp
        ((negFirst r : SheetModel r →L[ℝ] SheetModel r).comp
          (σF : EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] SheetModel r)) with hRn
    have hRnd : Rn.det = -1 := by
      have h := LinearMap.det_conj (negFirst r : SheetModel r →ₗ[ℝ] SheetModel r)
        σF.toLinearEquiv.symm
      exact h.trans hneg
    have hCm := hchain (-1) (ContinuousLinearMap.id ℝ _) (bm (-1)) hbasem (hcoreL _ h1I)
      (fun v => hGm v)
    have hCp := hchain 1 Rn (bp 1) hbasep (hcoreL _ h2I) (fun v => hGp v)
    have hidd : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (r + 1)))).det = 1 :=
      LinearMap.det_id
    rw [hidd, mul_one] at hCm
    rw [hRnd, mul_neg_one, mul_neg] at hCp
    have hτne : ∀ x ∈ Icc (-1 : ℝ) 1, (τA x).det ≠ 0 := by
      intro x hx
      have hinj : Injective (τA x) :=
        τ.injective.comp ((hκinj x (hcoreL x hx)).comp σF.injective)
      exact (LinearEquiv.ofInjectiveEndo (τA x : EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (r + 1))) hinj).isUnit_det'.ne_zero
    have hΛne : ∀ x ∈ Icc (-1 : ℝ) 1, (Λ x).det ≠ 0 := by
      intro x hx
      have hinj : Injective (Λ x) := (hΛinj x (hcoreR x hx) (hθ x hx)).comp e'.symm.injective
      exact (LinearEquiv.ofInjectiveEndo (Λ x : EV →ₗ[ℝ] EV) hinj).isUnit_det'.ne_zero
    have hbmne : (bm (-1)).det ≠ 0 := by
      have hinj : Injective (bm (-1)) := by
        rw [hbme.self_of_nhds]
        have h := hLm2.1.self_of_nhds
        intro a b hab
        refine σF.injective ?_
        have h2 := congrArg (Lm' (-1 + 1, 0)) hab
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h2
        exact (h.self_apply_inverse _).symm.trans (h2.trans (h.self_apply_inverse _))
      exact (LinearEquiv.ofInjectiveEndo (bm (-1) : EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (r + 1))) hinj).isUnit_det'.ne_zero
    have hXm : dX (-1) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hCm
      exact mul_ne_zero (hΛne _ h1I) hbmne hCm
    have hXp : dX 1 ≠ 0 := by
      have hinj : (bp 1).det ≠ 0 := by
        have hinj : Injective (bp 1) := by
          rw [hbpe.self_of_nhds]
          have h := hLp2.1.self_of_nhds
          intro a b hab
          refine σF.injective ?_
          have h2 := congrArg (Lp' (1 - 1, 0)) hab
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h2
          exact (h.self_apply_inverse _).symm.trans (h2.trans (h.self_apply_inverse _))
        exact (LinearEquiv.ofInjectiveEndo (bp 1 : EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (r + 1))) hinj).isUnit_det'.ne_zero
      intro h
      rw [h, zero_mul, neg_zero] at hCp
      exact mul_ne_zero (hΛne _ h2I) hinj hCp
    have hT := pos_of_unit_sign_eq (oM.sign (D.tubeLeft (-1, 0))) (oM.sign (D.tubeLeft (1, 0)))
      (hτne _ h1I) (hτne _ h2I) hsMc
    have hL := pos_of_unit_sign_eq (oN.sign (D.tubeRight (-1, 0))) (oN.sign (D.tubeRight (1, 0)))
      (hΛne _ h1I) (hΛne _ h2I) hsNc
    have hX := pos_of_unit_sign_eq
      (oM.sign (D.tubeLeft (-1, 0)) * oN.sign (D.tubeRight (-1, 0)))
      (-(oM.sign (D.tubeLeft (1, 0)) * oN.sign (D.tubeRight (1, 0)))) hXm hXp
      (by
        have h := hsign
        unfold intersectionSign at h
        rw [Units.val_neg, Units.val_mul, Units.val_mul, neg_mul]
        exact h)
    rw [Units.val_neg, Units.val_mul, Units.val_mul] at hX
    push_cast at hX
    refine pos_of_signs hCm hCp hT hL hX ?_
    rcases Int.units_eq_one_or (oM.sign (D.tubeLeft (-1, 0))) with h1 | h1 <;>
      rcases Int.units_eq_one_or (oM.sign (D.tubeLeft (1, 0))) with h2 | h2 <;>
      simp [h1, h2]
  obtain ⟨Mp, hMp, hMpm, hMpp, hMpd⟩ := exists_invertible_path hbm hbp hdet
  set g := A.formMetric hB with hg
  set α : ℝ → V := fun u => i (D.tubeLeft (u, 0)) with hα
  set β : ℝ → V := fun u => j (D.tubeRight (u, 0)) with hβ
  set ν0 : ℝ → EuclideanSpace ℝ (Fin A.N) := fun u => Θ.normal (u, 0) (c0 u) with hν0
  set Φ : ℝ → SheetModel r →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun u =>
    (Θ'.normal (u, 0)).comp ((Mp u).comp
      (σF.symm : SheetModel r →L[ℝ] EuclideanSpace ℝ (Fin (r + 1)))) with hΦ
  set ν1 : ℝ → EuclideanSpace ℝ (Fin A.N) := fun u => Φ u (1, 0) with hν1
  set Ξ : ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun u =>
    (Φ u).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin r))) with hΞ
  have hν0c : ContDiff ℝ ∞ ν0 :=
    (Θ.contDiff_normal.comp (contDiff_id.prodMk contDiff_const)).clm_apply hc0
  have hΦc : ContDiff ℝ ∞ Φ := hFc.clm_comp (hMp.clm_comp contDiff_const)
  have hν1c : ContDiff ℝ ∞ ν1 := hΦc.clm_apply contDiff_const
  have hΞc : ContDiff ℝ ∞ Ξ := hΦc.clm_comp contDiff_const
  set ψ0 : ℝ × ℝ → V := fun p => A.expA g (α p.1) (p.2 • ν0 p.1) with hψ0
  set ψ1 : ℝ × ℝ → V := fun p => A.expA g (β p.1) (p.2 • ν1 p.1) with hψ1
  set P : ℝ × ℝ → V := fun z =>
    D.cornerNeg (((z.1 - z.2 + 1, 0) : SheetModel r), ((z.2, 0) : SheetModel s)) with hP
  set Q : ℝ × ℝ → V := fun z =>
    D.cornerPos (((1 - z.1 - z.2, 0) : SheetModel r), ((z.2, 0) : SheetModel s)) with hQ
  have germs : ∀ᶠ u in 𝓝 (-1 : ℝ),
      ν0 u = fderiv ℝ (A.e ∘ D.cornerNeg) (((u + 1, 0) : SheetModel r), 0) (0, (1, 0)) ∧
      ∀ v, Φ u v = fderiv ℝ (A.e ∘ D.cornerNeg) (0, ((u + 1, 0) : SheetModel s)) (v, 0) := by
    filter_upwards [(hXm (F := EuclideanSpace ℝ (Fin r))).eventually hLm,
      (hXm (F := EuclideanSpace ℝ (Fin s))).eventually hLm', hc0m, hame, hMpm, hbme]
      with u h1 h2 h3 h4 h5 h6
    constructor
    · have h7 := h1.2.2 (c0 u)
      have h8 : ((-1, 0) : SheetModel r) +
          (ContinuousLinearEquiv.refl ℝ (SheetModel r)).symm (u + 1, 0) = (u, 0) := by
        change ((-1 + (u + 1), 0 + 0) : SheetModel r) = (u, 0)
        rw [neg_add_cancel_comm_assoc, add_zero]
      rw [h8, h3, h4, h1.2.1.self_apply_inverse] at h7
      change Θ.normal (u, 0) (c0 u) = _
      rw [h3, h4]
      exact h7
    · intro v
      set X : SheetModel s := (u + 1, 0) with hX
      have h9 : Mp u (σF.symm v) = (Lm' X).inverse v := by
        rw [h5, h6]
        change (Lm' X).inverse (σF (σF.symm v)) = _
        rw [σF.apply_symm_apply]
      have h7 := h2.2.2 ((Lm' X).inverse v)
      have h8 : ((-1, 0) : SheetModel s) +
          (ContinuousLinearEquiv.refl ℝ (SheetModel s)).symm X = (u, 0) := by
        change ((-1 + (u + 1), 0 + 0) : SheetModel s) = (u, 0)
        rw [neg_add_cancel_comm_assoc, add_zero]
      rw [h8, h2.2.1.self_apply_inverse, ← Function.comp_assoc, σ.comp_right_fderiv] at h7
      change Θ'.normal (u, 0) (Mp u (σF.symm v)) = _
      rw [h9]
      exact h7
  have germs' : ∀ᶠ u in 𝓝 (1 : ℝ),
      ν0 u = fderiv ℝ (A.e ∘ D.cornerPos) (((1 - u, 0) : SheetModel r), 0) (0, (1, 0)) ∧
      ∀ v, Φ u v = fderiv ℝ (A.e ∘ D.cornerPos) (0, ((1 - u, 0) : SheetModel s)) (v, 0) := by
    filter_upwards [(hXp (F := EuclideanSpace ℝ (Fin r))).eventually hLp,
      (hXp (F := EuclideanSpace ℝ (Fin s))).eventually hLp', hc0p, hape, hMpp, hbpe]
      with u h1 h2 h3 h4 h5 h6
    constructor
    · have h7 := h1.2.2 (c0 u)
      have h8 : ((1, 0) : SheetModel r) + (negFirst r).symm (1 - u, 0) = (u, 0) := by
        change ((1 + -(1 - u), 0 + 0) : SheetModel r) = (u, 0)
        rw [neg_sub, add_sub_cancel, add_zero]
      rw [h8, h3, h4, h1.2.1.self_apply_inverse] at h7
      change Θ.normal (u, 0) (c0 u) = _
      rw [h3, h4]
      exact h7
    · intro v
      set X : SheetModel s := (1 - u, 0) with hX
      have h9 : Mp u (σF.symm v) = (Lp' X).inverse v := by
        rw [h5, h6]
        change (Lp' X).inverse (σF (σF.symm v)) = _
        rw [σF.apply_symm_apply]
      have h7 := h2.2.2 ((Lp' X).inverse v)
      have h8 : ((1, 0) : SheetModel s) + (negFirst s).symm X = (u, 0) := by
        change ((1 + -(1 - u), 0 + 0) : SheetModel s) = (u, 0)
        rw [neg_sub, add_sub_cancel, add_zero]
      rw [h8, h2.2.1.self_apply_inverse, ← Function.comp_assoc, σ.comp_right_fderiv] at h7
      change Θ'.normal (u, 0) (Mp u (σF.symm v)) = _
      rw [h9]
      exact h7
  obtain ⟨η, hη, hgm⟩ := Metric.eventually_nhds_iff.mp germs
  obtain ⟨η', hη', hgp⟩ := Metric.eventually_nhds_iff.mp germs'
  set ρ : ℝ := min (min η η') (min (δ / 4) (1 / 8)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hη hη') (lt_min (by positivity) (by norm_num))
  have hρ1 : ρ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ η' := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hball : ∀ (a b c d : ℝ), |a| < δ → |c| < δ →
      ((((a, 0) : SheetModel r), ((c, 0) : SheetModel s))) ∈ ball 0 δ ∧ b = b ∧ d = d := by
    intro a b c d ha hc
    refine ⟨?_, rfl, rfl⟩
    rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def, Prod.norm_def, norm_zero, norm_zero,
      max_eq_left (norm_nonneg _), max_eq_left (norm_nonneg _), Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact max_lt ha hc
  have hflatm : ∀ a v : SheetModel r × SheetModel s,
      (∀ τ ∈ Ioo (-2 : ℝ) 2, a + τ • v ∈ D.cornerNegDomain ∧ D.cornerNeg (a + τ • v) ∈ Um) →
      A.expA g (D.cornerNeg a) (fderiv ℝ (A.e ∘ D.cornerNeg) a v) = D.cornerNeg (a + v) :=
    fun a v h => A.expA_flat (isInnerForm_prodForm (isInnerForm_sheetForm r)
      (isInnerForm_sheetForm s)) hm.isChartEmbedding hB hUmo (image_mono hδm) hfm hdimF.symm h
  have hflatp : ∀ a v : SheetModel r × SheetModel s,
      (∀ τ ∈ Ioo (-2 : ℝ) 2, a + τ • v ∈ D.cornerPosDomain ∧ D.cornerPos (a + τ • v) ∈ Up) →
      A.expA g (D.cornerPos a) (fderiv ℝ (A.e ∘ D.cornerPos) a v) = D.cornerPos (a + v) :=
    fun a v h => A.expA_flat (isInnerForm_prodForm (isInnerForm_sheetForm r)
      (isInnerForm_sheetForm s)) hp.isChartEmbedding hB hUpo (image_mono hδp) hfp hdimF.symm h
  have habs : ∀ τ t : ℝ, τ ∈ Ioo (-2 : ℝ) 2 → |t| < ρ → |τ * t| < δ := by
    intro τ t hτ ht
    have h1 : |τ| ≤ 2 := abs_le.mpr ⟨hτ.1.le, hτ.2.le⟩
    rw [abs_mul]
    calc |τ| * |t| ≤ 2 * |t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ < δ := by linarith
  have hed' : ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
      (W : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k W →
      ∀ a ∈ W, ∀ v w : SheetModel r × SheetModel s, ∀ t : ℝ, v = t • w →
      fderiv ℝ (A.e ∘ h) a v = t • fderiv ℝ (A.e ∘ h) a w := by
    intro h k W _ a _ v w t hv
    rw [hv, map_smul]
  have near : ∀ (x₀ u t : ℝ), |x₀| = 1 → |u - x₀| < ρ → |t| < ρ →
      |u - x₀| < δ ∧ |t| < δ ∧ 7 / 8 ≤ |u| := by
    intro x₀ u t hx hu ht
    refine ⟨by linarith, by linarith, ?_⟩
    have h := abs_sub_abs_le_abs_sub x₀ u
    rw [abs_sub_comm] at h
    linarith
  have flat0m : ∀ u t : ℝ, |u - -1| < ρ → |t| < ρ → ψ0 (u, t) = P (Planar.lower (u, t)) := by
    intro u t hu ht
    obtain ⟨hu', ht', hu7⟩ := near (-1) u t (by norm_num) hu ht
    rw [sub_neg_eq_add] at hu hu'
    have hu2 : u ≤ -(1 / 2) := by
      have := (abs_lt.mp hu).2
      linarith
    set a : SheetModel r × SheetModel s := ((u + 1, 0), ((0, 0) : SheetModel s)) with ha
    set v : SheetModel r × SheetModel s := (((0, 0) : SheetModel r), (t, 0)) with hv
    have hseg : ∀ τ ∈ Ioo (-2 : ℝ) 2, a + τ • v ∈ D.cornerNegDomain ∧
        D.cornerNeg (a + τ • v) ∈ Um := by
      intro τ hτ
      have h1 : a + τ • v = ((u + 1, 0), (τ * t, 0)) := by
        simp [ha, hv]
      have h2 := (hball (u + 1) 0 (τ * t) 0 hu' (habs τ t hτ ht)).1
      rw [h1]
      exact ⟨hδm h2, mem_image_of_mem _ h2⟩
    have h := hflatm a v hseg
    have haW : a ∈ D.cornerNegDomain := by
      have := (hseg 0 ⟨by norm_num, by norm_num⟩).1
      rwa [zero_smul, add_zero] at this
    have h1 : D.cornerNeg a = α u := by
      have h2 := hm.apply_left (u + 1, 0) haW
      change D.cornerNeg ((u + 1, 0), 0) = i (D.tubeLeft (u, 0))
      rw [h2]
      change i (D.tubeLeft (-1 + (u + 1), 0)) = _
      rw [neg_add_cancel_comm_assoc]
    have h3 : fderiv ℝ (A.e ∘ D.cornerNeg) a v = t • ν0 u := by
      have h4 := (hgm (show dist u (-1) < η by
        rw [Real.dist_eq, sub_neg_eq_add]
        exact hu.trans_le hρ1)).1
      have h5 : v = t • (((0 : SheetModel r), ((1, 0) : SheetModel s))) := by
        simp [hv]
      rw [h5, map_smul, h4]
      rfl
    rw [h1, h3] at h
    refine h.trans ?_
    change D.cornerNeg (a + v) = D.cornerNeg
      ((u + t * Planar.slope u - t + 1, 0), (t, 0))
    rw [Planar.slope_of_le hu2, mul_one, add_sub_cancel_right]
    congr 1
    simp [ha, hv]
  have flat1m : ∀ u t : ℝ, |u - -1| < ρ → |t| < ρ → ψ1 (u, t) = P (Planar.upper (u, t)) := by
    intro u t hu ht
    obtain ⟨hu', ht', hu7⟩ := near (-1) u t (by norm_num) hu ht
    rw [sub_neg_eq_add] at hu hu'
    have hu2 : u ≤ -(1 / 2) := by
      have := (abs_lt.mp hu).2
      linarith
    set a : SheetModel r × SheetModel s := (((0, 0) : SheetModel r), (u + 1, 0)) with ha
    set v : SheetModel r × SheetModel s := ((t, 0), ((0, 0) : SheetModel s)) with hv
    have hseg : ∀ τ ∈ Ioo (-2 : ℝ) 2, a + τ • v ∈ D.cornerNegDomain ∧
        D.cornerNeg (a + τ • v) ∈ Um := by
      intro τ hτ
      have h1 : a + τ • v = ((τ * t, 0), (u + 1, 0)) := by
        simp [ha, hv]
      have h2 := (hball (τ * t) 0 (u + 1) 0 (habs τ t hτ ht) hu').1
      rw [h1]
      exact ⟨hδm h2, mem_image_of_mem _ h2⟩
    have h := hflatm a v hseg
    have haW : a ∈ D.cornerNegDomain := by
      have := (hseg 0 ⟨by norm_num, by norm_num⟩).1
      rwa [zero_smul, add_zero] at this
    have h1 : D.cornerNeg a = β u := by
      have h2 := hm.apply_right (u + 1, 0) haW
      change D.cornerNeg (0, (u + 1, 0)) = j (D.tubeRight (u, 0))
      rw [h2]
      change j (D.tubeRight (-1 + (u + 1), 0)) = _
      rw [neg_add_cancel_comm_assoc]
    have h3 : fderiv ℝ (A.e ∘ D.cornerNeg) a v = t • ν1 u := by
      have h4 := (hgm (show dist u (-1) < η by
        rw [Real.dist_eq, sub_neg_eq_add]
        exact hu.trans_le hρ1)).2 (1, 0)
      have h5 : v = t • ((((1, 0) : SheetModel r), (0 : SheetModel s))) := by
        simp [hv]
      change _ = t • Φ u (1, 0)
      rw [h5, map_smul, h4]
      rfl
    rw [h1, h3] at h
    refine h.trans ?_
    change D.cornerNeg (a + v) = D.cornerNeg
      ((u + t * Planar.slope u - (Planar.height u - t * Planar.lift' u) + 1, 0),
        (Planar.height u - t * Planar.lift' u, 0))
    have h6 : Planar.lift' u = 0 := Planar.lift'_of_le_abs hu7
    rw [Planar.slope_of_le hu2, Planar.height_of_le hu2, h6, mul_one, mul_zero, sub_zero]
    have h7 : u + t - (1 + u) + 1 = t := by ring
    rw [h7, add_comm 1 u]
    congr 1
    simp [ha, hv]
  have flat0p : ∀ u t : ℝ, |u - 1| < ρ → |t| < ρ → ψ0 (u, t) = Q (Planar.lower (u, t)) := by
    intro u t hu ht
    obtain ⟨hu', ht', hu7⟩ := near 1 u t (by norm_num) hu ht
    rw [abs_sub_comm] at hu'
    have hu2 : 1 / 2 ≤ u := by
      have := (abs_lt.mp hu).1
      linarith
    set a : SheetModel r × SheetModel s := ((1 - u, 0), ((0, 0) : SheetModel s)) with ha
    set v : SheetModel r × SheetModel s := (((0, 0) : SheetModel r), (t, 0)) with hv
    have hseg : ∀ τ ∈ Ioo (-2 : ℝ) 2, a + τ • v ∈ D.cornerPosDomain ∧
        D.cornerPos (a + τ • v) ∈ Up := by
      intro τ hτ
      have h1 : a + τ • v = ((1 - u, 0), (τ * t, 0)) := by
        simp [ha, hv]
      have h2 := (hball (1 - u) 0 (τ * t) 0 hu' (habs τ t hτ ht)).1
      rw [h1]
      exact ⟨hδp h2, mem_image_of_mem _ h2⟩
    have h := hflatp a v hseg
    have haW : a ∈ D.cornerPosDomain := by
      have := (hseg 0 ⟨by norm_num, by norm_num⟩).1
      rwa [zero_smul, add_zero] at this
    have h1 : D.cornerPos a = α u := by
      have h2 := hp.apply_left (1 - u, 0) haW
      change D.cornerPos ((1 - u, 0), 0) = i (D.tubeLeft (u, 0))
      rw [h2]
      change i (D.tubeLeft (1 - (1 - u), 0)) = _
      rw [sub_sub_cancel]
    have h3 : fderiv ℝ (A.e ∘ D.cornerPos) a v = t • ν0 u := by
      have h4 := (hgp (show dist u 1 < η' by
        rw [Real.dist_eq]
        exact hu.trans_le hρ2)).1
      have h5 : v = t • (((0 : SheetModel r), ((1, 0) : SheetModel s))) := by
        simp [hv]
      rw [h5, map_smul, h4]
      rfl
    rw [h1, h3] at h
    refine h.trans ?_
    change D.cornerPos (a + v) = D.cornerPos
      ((1 - (u + t * Planar.slope u) - t, 0), (t, 0))
    have h6 : 1 - (u + t * -1) - t = 1 - u := by ring
    rw [Planar.slope_of_ge hu2, h6]
    congr 1
    simp [ha, hv]
  have flat1p : ∀ u t : ℝ, |u - 1| < ρ → |t| < ρ → ψ1 (u, t) = Q (Planar.upper (u, t)) := by
    intro u t hu ht
    obtain ⟨hu', ht', hu7⟩ := near 1 u t (by norm_num) hu ht
    rw [abs_sub_comm] at hu'
    have hu2 : 1 / 2 ≤ u := by
      have := (abs_lt.mp hu).1
      linarith
    set a : SheetModel r × SheetModel s := (((0, 0) : SheetModel r), (1 - u, 0)) with ha
    set v : SheetModel r × SheetModel s := ((t, 0), ((0, 0) : SheetModel s)) with hv
    have hseg : ∀ τ ∈ Ioo (-2 : ℝ) 2, a + τ • v ∈ D.cornerPosDomain ∧
        D.cornerPos (a + τ • v) ∈ Up := by
      intro τ hτ
      have h1 : a + τ • v = ((τ * t, 0), (1 - u, 0)) := by
        simp [ha, hv]
      have h2 := (hball (τ * t) 0 (1 - u) 0 (habs τ t hτ ht) hu').1
      rw [h1]
      exact ⟨hδp h2, mem_image_of_mem _ h2⟩
    have h := hflatp a v hseg
    have haW : a ∈ D.cornerPosDomain := by
      have := (hseg 0 ⟨by norm_num, by norm_num⟩).1
      rwa [zero_smul, add_zero] at this
    have h1 : D.cornerPos a = β u := by
      have h2 := hp.apply_right (1 - u, 0) haW
      change D.cornerPos (0, (1 - u, 0)) = j (D.tubeRight (u, 0))
      rw [h2]
      change j (D.tubeRight (1 - (1 - u), 0)) = _
      rw [sub_sub_cancel]
    have h3 : fderiv ℝ (A.e ∘ D.cornerPos) a v = t • ν1 u := by
      have h4 := (hgp (show dist u 1 < η' by
        rw [Real.dist_eq]
        exact hu.trans_le hρ2)).2 (1, 0)
      have h5 : v = t • ((((1, 0) : SheetModel r), (0 : SheetModel s))) := by
        simp [hv]
      change _ = t • Φ u (1, 0)
      rw [h5, map_smul, h4]
      rfl
    rw [h1, h3] at h
    refine h.trans ?_
    change D.cornerPos (a + v) = D.cornerPos
      ((1 - (u + t * Planar.slope u) - (Planar.height u - t * Planar.lift' u), 0),
        (Planar.height u - t * Planar.lift' u, 0))
    have h6 : Planar.lift' u = 0 := Planar.lift'_of_le_abs hu7
    rw [Planar.slope_of_ge hu2, Planar.height_of_ge hu2, h6, mul_zero, sub_zero]
    have h7 : 1 - (u + t * -1) - (1 - u) = t := by ring
    rw [h7]
    congr 1
    simp [ha, hv]
  have hinj0 : InjOn (fun x => Planar.lower (x, 0)) (Icc (-1) 1) := by
    intro x _ y _ h
    simp only [Planar.lower_zero] at h
    exact congrArg Prod.fst h
  have hinj1 : InjOn (fun x => Planar.upper (x, 0)) (Icc (-1) 1) := by
    intro x _ y _ h
    simp only [Planar.upper_zero] at h
    exact congrArg Prod.fst h
  obtain ⟨W0, q0, hW0s, hW0⟩ := Planar.exists_chart_of_thickening Planar.contDiff_lower hinj0
    (fun x _ => Planar.injective_fderiv_lower x)
  obtain ⟨W1, q1, hW1s, hW1⟩ := Planar.exists_chart_of_thickening Planar.contDiff_upper hinj1
    (fun x _ => Planar.injective_fderiv_upper x)
  have hW0m : ∀ x ∈ Icc (-1 : ℝ) 1, (x, (0 : ℝ)) ∈ W0 := fun x hx => hW0s ⟨hx, rfl⟩
  have hW1m : ∀ x ∈ Icc (-1 : ℝ) 1, (x, (0 : ℝ)) ∈ W1 := fun x hx => hW1s ⟨hx, rfl⟩
  have hαsm : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ᶠ u in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EV) ∞ α u := by
    intro x hx
    have hc : Continuous fun u : ℝ => ((u, 0) : SheetModel r) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (D.isChartEmbedding_left.isOpen.mem_nhds (hcoreL x hx))] with u hu
    have h1 : ContMDiffAt 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EV) ∞ (i ∘ D.tubeLeft) (u, 0) :=
      D.contMDiff_left.contMDiffAt.comp _ (D.isChartEmbedding_left.contMDiffOn.contMDiffAt
        (D.isChartEmbedding_left.isOpen.mem_nhds hu))
    have h2 : ContDiff ℝ ∞ fun u : ℝ => ((u, 0) : SheetModel r) :=
      contDiff_id.prodMk contDiff_const
    exact (ContMDiffAt.comp u (g := i ∘ D.tubeLeft) (f := fun u : ℝ => ((u, 0) : SheetModel r))
      h1 h2.contMDiff.contMDiffAt :)
  have hβsm : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ᶠ u in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EV) ∞ β u := by
    intro x hx
    have hc : Continuous fun u : ℝ => ((u, 0) : SheetModel s) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (D.isChartEmbedding_right.isOpen.mem_nhds (hcoreR x hx))] with u hu
    have h1 : ContMDiffAt 𝓘(ℝ, SheetModel s) 𝓘(ℝ, EV) ∞ (j ∘ D.tubeRight) (u, 0) :=
      D.contMDiff_right.contMDiffAt.comp _ (D.isChartEmbedding_right.contMDiffOn.contMDiffAt
        (D.isChartEmbedding_right.isOpen.mem_nhds hu))
    have h2 : ContDiff ℝ ∞ fun u : ℝ => ((u, 0) : SheetModel s) :=
      contDiff_id.prodMk contDiff_const
    exact (ContMDiffAt.comp u (g := j ∘ D.tubeRight) (f := fun u : ℝ => ((u, 0) : SheetModel s))
      h1 h2.contMDiff.contMDiffAt :)
  have hψ0s : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ᶠ p in 𝓝 (x, (0 : ℝ)),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ ψ0 p := fun x hx =>
    A.eventually_contMDiffAt_expA_normal g (hαsm x hx) hν0c
  have hψ1s : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ᶠ p in 𝓝 (x, (0 : ℝ)),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ ψ1 p := fun x hx =>
    A.eventually_contMDiffAt_expA_normal g (hβsm x hx) hν1c
  have G0 : ∀ x ∈ Icc (-1 : ℝ) 1, _ := fun x hx =>
    A.collar_germ hW0 Planar.contDiff_lower (hW0m x hx) (hψ0s x hx)
  have G1 : ∀ x ∈ Icc (-1 : ℝ) 1, _ := fun x hx =>
    A.collar_germ hW1 Planar.contDiff_upper (hW1m x hx) (hψ1s x hx)
  simp only [Planar.lower_zero] at G0
  simp only [Planar.upper_zero] at G1
  set χ0 : ℝ × ℝ → V := ψ0 ∘ q0 with hχ0
  set χ1 : ℝ × ℝ → V := ψ1 ∘ q1 with hχ1
  have glue : ∀ (x x₀ : ℝ) (ψ : ℝ × ℝ → V) (ℓ q : ℝ × ℝ → ℝ × ℝ) (R : ℝ × ℝ → V)
      (z : ℝ × ℝ), |x - x₀| < ρ →
      (∀ u t : ℝ, |u - x₀| < ρ → |t| < ρ → ψ (u, t) = R (ℓ (u, t))) →
      Tendsto q (𝓝 z) (𝓝 (x, 0)) → (∀ᶠ y in 𝓝 z, ℓ (q y) = y) → ψ ∘ q =ᶠ[𝓝 z] R := by
    intro x x₀ ψ ℓ q R z hx hR ht hr
    have h1 : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), |p.1 - x₀| < ρ ∧ |p.2| < ρ := by
      have ho : IsOpen {p : ℝ × ℝ | |p.1 - x₀| < ρ ∧ |p.2| < ρ} :=
        (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
          continuous_const).inter
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
      exact ho.mem_nhds ⟨hx, by simpa using hρ0⟩
    filter_upwards [ht.eventually h1, hr] with y h2 h3
    change ψ (q y) = R y
    rw [show q y = ((q y).1, (q y).2) from rfl, hR _ _ h2.1 h2.2]
    exact congrArg R h3
  set c : ℝ := ρ / 4 with hc
  have hc0' : 0 < c := by positivity
  have hc1 : c ≤ 1 / 32 := by
    rw [hc]
    linarith
  set φ : ℝ × ℝ → V := fun z =>
    if z.1 < -1 + c then P z else if 1 - c < z.1 then Q z
    else if z.2 < Planar.height z.1 / 2 then χ0 z else χ1 z with hφ
  have hnearm : ∀ x ∈ Icc (-1 : ℝ) 1, x ≤ -1 + 2 * c → |x - -1| < ρ := by
    intro x hx h
    rw [abs_lt]
    constructor <;> linarith [hx.1]
  have hnearp : ∀ x ∈ Icc (-1 : ℝ) 1, 1 - 2 * c ≤ x → |x - 1| < ρ := by
    intro x hx h
    rw [abs_lt]
    constructor <;> linarith [hx.2]
  have hheight : ∀ x ∈ Icc (-1 : ℝ) 1, -1 + c ≤ x → x ≤ 1 - c → 0 < Planar.height x :=
    fun x _ h1 h2 => Planar.height_pos ⟨by linarith, by linarith⟩
  have hfst : ∀ (z : ℝ × ℝ) (a : ℝ), z.1 < a → ∀ᶠ y in 𝓝 z, y.1 < a := fun z a h =>
    continuous_fst.continuousAt.eventually_lt continuousAt_const h
  have hfst' : ∀ (z : ℝ × ℝ) (a : ℝ), a < z.1 → ∀ᶠ y in 𝓝 z, a < y.1 := fun z a h =>
    continuousAt_const.eventually_lt continuous_fst.continuousAt h
  have hhc : Continuous fun y : ℝ × ℝ => Planar.height y.1 / 2 :=
    (Planar.contDiff_height.continuous.comp continuous_fst).div_const 2
  have germA : ∀ x ∈ Icc (-1 : ℝ) 1, φ =ᶠ[𝓝 (x, 0)] χ0 := by
    intro x hx
    obtain ⟨-, -, ht, hr, -⟩ := G0 x hx
    have e1 : ∀ᶠ y in 𝓝 (x, (0 : ℝ)), y.1 < -1 + c → P y = χ0 y := by
      by_cases h : x ≤ -1 + 2 * c
      · exact (glue x (-1) ψ0 _ q0 P _ (hnearm x hx h) flat0m ht hr).mono fun y hy _ => hy.symm
      · exact (hfst' (x, 0) (-1 + c) (by change -1 + c < x; linarith)).mono
          fun y hy h' => absurd h' (not_lt.mpr hy.le)
    have e2 : ∀ᶠ y in 𝓝 (x, (0 : ℝ)), 1 - c < y.1 → Q y = χ0 y := by
      by_cases h : 1 - 2 * c ≤ x
      · exact (glue x 1 ψ0 _ q0 Q _ (hnearp x hx h) flat0p ht hr).mono fun y hy _ => hy.symm
      · exact (hfst (x, 0) (1 - c) (by change x < 1 - c; linarith)).mono
          fun y hy h' => absurd h' (not_lt.mpr hy.le)
    have e3 : ∀ᶠ y in 𝓝 (x, (0 : ℝ)), ¬ y.1 < -1 + c → ¬ 1 - c < y.1 →
        y.2 < Planar.height y.1 / 2 := by
      by_cases h : -1 + c ≤ x ∧ x ≤ 1 - c
      · have h1 : ∀ᶠ y in 𝓝 (x, (0 : ℝ)), y.2 < Planar.height y.1 / 2 :=
          continuous_snd.continuousAt.eventually_lt hhc.continuousAt
            (by
              have := hheight x hx h.1 h.2
              change 0 < Planar.height x / 2
              positivity)
        exact h1.mono fun y hy _ _ => hy
      · rcases not_and_or.mp h with h | h
        · exact (hfst (x, 0) (-1 + c) (not_le.mp h)).mono fun y hy h' => absurd hy h'
        · exact (hfst' (x, 0) (1 - c) (not_le.mp h)).mono fun y hy _ h' => absurd hy h'
    filter_upwards [e1, e2, e3] with y h1 h2 h3
    change (if y.1 < -1 + c then P y else if 1 - c < y.1 then Q y
      else if y.2 < Planar.height y.1 / 2 then χ0 y else χ1 y) = χ0 y
    split_ifs with a b d
    · exact h1 a
    · exact h2 b
    · rfl
    · exact absurd (h3 a b) d
  have germB : ∀ x ∈ Icc (-1 : ℝ) 1, φ =ᶠ[𝓝 (x, Planar.height x)] χ1 := by
    intro x hx
    obtain ⟨-, -, ht, hr, -⟩ := G1 x hx
    have e1 : ∀ᶠ y in 𝓝 (x, Planar.height x), y.1 < -1 + c → P y = χ1 y := by
      by_cases h : x ≤ -1 + 2 * c
      · exact (glue x (-1) ψ1 _ q1 P _ (hnearm x hx h) flat1m ht hr).mono fun y hy _ => hy.symm
      · exact (hfst' (x, Planar.height x) (-1 + c) (by change -1 + c < x; linarith)).mono
          fun y hy h' => absurd h' (not_lt.mpr hy.le)
    have e2 : ∀ᶠ y in 𝓝 (x, Planar.height x), 1 - c < y.1 → Q y = χ1 y := by
      by_cases h : 1 - 2 * c ≤ x
      · exact (glue x 1 ψ1 _ q1 Q _ (hnearp x hx h) flat1p ht hr).mono fun y hy _ => hy.symm
      · exact (hfst (x, Planar.height x) (1 - c) (by change x < 1 - c; linarith)).mono
          fun y hy h' => absurd h' (not_lt.mpr hy.le)
    have e3 : ∀ᶠ y in 𝓝 (x, Planar.height x), ¬ y.1 < -1 + c → ¬ 1 - c < y.1 →
        ¬ y.2 < Planar.height y.1 / 2 := by
      by_cases h : -1 + c ≤ x ∧ x ≤ 1 - c
      · have h1 : ∀ᶠ y in 𝓝 (x, Planar.height x), Planar.height y.1 / 2 < y.2 :=
          hhc.continuousAt.eventually_lt continuous_snd.continuousAt
            (by
              have := hheight x hx h.1 h.2
              change Planar.height x / 2 < Planar.height x
              linarith)
        exact h1.mono fun y hy _ _ => not_lt.mpr hy.le
      · rcases not_and_or.mp h with h | h
        · exact (hfst (x, Planar.height x) (-1 + c) (not_le.mp h)).mono
            fun y hy h' => absurd hy h'
        · exact (hfst' (x, Planar.height x) (1 - c) (not_le.mp h)).mono
            fun y hy _ h' => absurd hy h'
    filter_upwards [e1, e2, e3] with y h1 h2 h3
    change (if y.1 < -1 + c then P y else if 1 - c < y.1 then Q y
      else if y.2 < Planar.height y.1 / 2 then χ0 y else χ1 y) = χ1 y
    split_ifs with a b d
    · exact h1 a
    · exact h2 b
    · exact absurd d (h3 a b)
    · rfl
  have hφ0 : ∀ x ∈ Icc (-1 : ℝ) 1, φ (x, 0) = α x := by
    intro x hx
    obtain ⟨-, -, -, -, hq⟩ := G0 x hx
    rw [(germA x hx).self_of_nhds]
    change A.expA g (α (q0 (x, 0)).1) ((q0 (x, 0)).2 • ν0 (q0 (x, 0)).1) = α x
    rw [hq, zero_smul, A.expA_zero]
  have hφ1 : ∀ x ∈ Icc (-1 : ℝ) 1, φ (x, Planar.height x) = β x := by
    intro x hx
    obtain ⟨-, -, -, -, hq⟩ := G1 x hx
    rw [(germB x hx).self_of_nhds]
    change A.expA g (β (q1 (x, Planar.height x)).1)
      ((q1 (x, Planar.height x)).2 • ν1 (q1 (x, Planar.height x)).1) = β x
    rw [hq, zero_smul, A.expA_zero]
  have hdomA : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 (x, (0 : ℝ)),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ φ z := by
    intro x hx
    filter_upwards [(G0 x hx).1, (germA x hx).eventuallyEq_nhds] with z h1 h2
    exact h1.congr_of_eventuallyEq h2
  have hdomB : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 (x, Planar.height x),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ φ z := by
    intro x hx
    filter_upwards [(G1 x hx).1, (germB x hx).eventuallyEq_nhds] with z h1 h2
    exact h1.congr_of_eventuallyEq h2
  have htmL : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt (A.e ∘ α)
      (A.tangentMap (i ∘ D.tubeLeft) (x, 0) (1, 0)) x := by
    intro x hx
    have h1 : DifferentiableAt ℝ (A.e ∘ (i ∘ D.tubeLeft)) ((x, 0) : SheetModel r) :=
      (contMDiffAt_iff_contDiffAt.mp (A.contMDiff.contMDiffAt.comp _
        (D.contMDiff_left.contMDiffAt.comp _ (D.isChartEmbedding_left.contMDiffOn.contMDiffAt
          (D.isChartEmbedding_left.isOpen.mem_nhds (hcoreL x hx)))))).differentiableAt (by simp)
    have h2 : HasDerivAt (fun u : ℝ => ((u, 0) : SheetModel r)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x 0)
    exact h1.hasFDerivAt.comp_hasDerivAt x h2
  have htmR : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt (A.e ∘ β)
      (A.tangentMap (j ∘ D.tubeRight) (x, 0) (1, 0)) x := by
    intro x hx
    have h1 : DifferentiableAt ℝ (A.e ∘ (j ∘ D.tubeRight)) ((x, 0) : SheetModel s) :=
      (contMDiffAt_iff_contDiffAt.mp (A.contMDiff.contMDiffAt.comp _
        (D.contMDiff_right.contMDiffAt.comp _ (D.isChartEmbedding_right.contMDiffOn.contMDiffAt
          (D.isChartEmbedding_right.isOpen.mem_nhds (hcoreR x hx)))))).differentiableAt (by simp)
    have h2 : HasDerivAt (fun u : ℝ => ((u, 0) : SheetModel s)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x 0)
    exact h1.hasFDerivAt.comp_hasDerivAt x h2
  have hdomL : ∀ x ∈ Icc (-1 : ℝ) 1,
      (((x, 0) : SheetModel r), (0 : EuclideanSpace ℝ (Fin (s + 1)))) ∈ Θ.domain := fun x hx =>
    Θ.core_subset ⟨⟨hx, rfl⟩, rfl⟩
  have hθ : ∀ x ∈ Icc (-1 : ℝ) 1, (((x, (0 : EuclideanSpace ℝ (Fin s))) : SheetModel s),
      (0 : EuclideanSpace ℝ (Fin (r + 1)))) ∈ Θ'.domain := fun x hx =>
    Θ'.core_subset ⟨⟨hx, rfl⟩, rfl⟩
  have hν0m : ∀ x ∈ Icc (-1 : ℝ) 1, ν0 x ∈ A.tangent (α x) := fun x hx =>
    Θ.normal_mem _ _ (hdomL x hx) _
  have hν1m : ∀ x ∈ Icc (-1 : ℝ) 1, ν1 x ∈ A.tangent (β x) := fun x hx =>
    Θ'.normal_mem _ _ (hθ x hx) _
  have hderA : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ a b : ℝ,
      fderiv ℝ (A.e ∘ φ) (x, 0) (a + b * Planar.slope x, b) =
        a • A.tangentMap (i ∘ D.tubeLeft) (x, 0) (1, 0) + b • ν0 x := by
    intro x hx a b
    have h1 : A.e ∘ φ =ᶠ[𝓝 (x, 0)] A.e ∘ χ0 := (germA x hx).mono fun y hy => congrArg A.e hy
    have h2 := (G0 x hx).2.1 (a, b)
    rw [Planar.hasFDerivAt_lower_apply] at h2
    rw [h1.fderiv_eq]
    exact h2.trans (A.fderiv_e_expA_normal g (htmL x hx) (hν0m x hx) (hψ0s x hx).self_of_nhds a b)
  have hderB : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ a b : ℝ,
      fderiv ℝ (A.e ∘ φ) (x, Planar.height x)
          (a + b * Planar.slope x, a * Planar.slope x - b * Planar.lift' x) =
        a • A.tangentMap (j ∘ D.tubeRight) (x, 0) (1, 0) + b • ν1 x := by
    intro x hx a b
    have h1 : A.e ∘ φ =ᶠ[𝓝 (x, Planar.height x)] A.e ∘ χ1 :=
      (germB x hx).mono fun y hy => congrArg A.e hy
    have h2 := (G1 x hx).2.1 (a, b)
    rw [Planar.hasFDerivAt_upper_apply] at h2
    rw [h1.fderiv_eq]
    exact h2.trans (A.fderiv_e_expA_normal g (htmR x hx) (hν1m x hx) (hψ1s x hx).self_of_nhds a b)
  have hindep : ∀ (y : V) (a ν : EuclideanSpace ℝ (Fin A.N)), a ∈ A.tangent y → a ≠ 0 →
      ν ≠ 0 → B y a ν = 0 → ∀ s t : ℝ, s • a + t • ν = 0 → s = 0 ∧ t = 0 := by
    intro y a ν ha ha0 hν ho s t h
    have h1 := congrArg (B y a) h
    rw [map_add, map_smul, map_smul, ho, smul_zero, add_zero, map_zero, smul_eq_mul] at h1
    have hs : s = 0 := (mul_eq_zero.mp h1).resolve_right (hB.pos _ _ ha ha0).ne'
    refine ⟨hs, ?_⟩
    rw [hs, zero_smul, zero_add] at h
    exact (smul_eq_zero.mp h).resolve_right hν
  have h10r : ((1, 0) : SheetModel r) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have h10s : ((1, 0) : SheetModel s) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have htL : ∀ x ∈ Icc (-1 : ℝ) 1, A.tangentMap (i ∘ D.tubeLeft) (x, 0) (1, 0) ≠ 0 ∧
      A.tangentMap (i ∘ D.tubeLeft) (x, 0) (1, 0) ∈ A.tangent (α x) := by
    intro x hx
    have h := A.tangentMap_chartEmbedding i D.tubeLeft D.tubeLeftInv D.domainLeft D.contMDiff_left D.immersion_left
      D.isChartEmbedding_left (x, 0) (hcoreL x hx)
    exact ⟨fun h0 => h10r (h.1 (h0.trans (map_zero _).symm)), h.2 _⟩
  have htR : ∀ x ∈ Icc (-1 : ℝ) 1, A.tangentMap (j ∘ D.tubeRight) (x, 0) (1, 0) ≠ 0 ∧
      A.tangentMap (j ∘ D.tubeRight) (x, 0) (1, 0) ∈ A.tangent (β x) := by
    intro x hx
    have h := A.tangentMap_chartEmbedding j D.tubeRight D.tubeRightInv D.domainRight D.contMDiff_right D.immersion_right
      D.isChartEmbedding_right (x, 0) (hcoreR x hx)
    exact ⟨fun h0 => h10s (h.1 (h0.trans (map_zero _).symm)), h.2 _⟩
  have hν0ne : ∀ x ∈ Icc (-1 : ℝ) 1, ν0 x ≠ 0 := by
    intro x hx h
    exact hc00 x hx (Θ.injective_normal _ _ (hdomL x hx) (h.trans (map_zero _).symm))
  have hΦinj : ∀ x ∈ Icc (-1 : ℝ) 1, Injective (Φ x) := by
    intro x hx a b h
    have h1 : Injective (Mp x) :=
      (LinearMap.equivOfDetNeZero (Mp x : EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (r + 1))) (hMpd x hx)).injective
    exact σF.symm.injective (h1 (Θ'.injective_normal _ _ (hθ x hx) h))
  have hν1ne : ∀ x ∈ Icc (-1 : ℝ) 1, ν1 x ≠ 0 := by
    intro x hx h
    exact h10r (hΦinj x hx (h.trans (map_zero _).symm))
  have horthL : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ a,
      B (α x) (A.tangentMap (i ∘ D.tubeLeft) (x, 0) a) (ν0 x) = 0 := fun x hx a =>
    Θ.normal_orthogonal _ _ (hdomL x hx) _ _
  have horthR : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ a v,
      B (β x) (A.tangentMap (j ∘ D.tubeRight) (x, 0) a) (Φ x v) = 0 := fun x hx a v =>
    Θ'.normal_orthogonal _ _ (hθ x hx) _ _
  have hmf : ∀ z, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ φ z →
      Injective (fderiv ℝ (A.e ∘ φ) z) →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) φ z) := by
    intro z hz h
    have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, EV))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) z (g := A.e) (f := φ)
      (A.contMDiff.mdifferentiableAt (by simp)) (hz.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h1
    intro a b hab
    refine h ?_
    exact (DFunLike.congr_fun h1 a).trans ((congrArg _ hab).trans (DFunLike.congr_fun h1 b).symm)
  have hinjd : ∀ z, ∀ (ℓ : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ), Injective (fderiv ℝ ℓ p) →
      (∀ v, fderiv ℝ (A.e ∘ φ) z (fderiv ℝ ℓ p v) = 0 → v = 0) →
      Injective (fderiv ℝ (A.e ∘ φ) z) := by
    intro z ℓ p hℓ h
    refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    have hs : Surjective (fderiv ℝ ℓ p) := by
      have h1 : Surjective (fderiv ℝ ℓ p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :=
        LinearMap.injective_iff_surjective.mp hℓ
      exact h1
    obtain ⟨v, rfl⟩ := hs w
    rw [h v hw, map_zero]
  have himA : ∀ x ∈ Icc (-1 : ℝ) 1, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) φ (x, 0)) := by
    intro x hx
    refine hmf _ (hdomA x hx).self_of_nhds
      (hinjd _ Planar.lower (x, 0) (Planar.injective_fderiv_lower x) fun v hv => ?_)
    rw [Planar.hasFDerivAt_lower_apply] at hv
    have h1 := (hderA x hx v.1 v.2).symm.trans hv
    have h2 := hindep (α x) _ _ (htL x hx).2 (htL x hx).1 (hν0ne x hx) (horthL x hx _) _ _ h1
    exact Prod.ext h2.1 h2.2
  have himB : ∀ x ∈ Icc (-1 : ℝ) 1,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) φ (x, Planar.height x)) := by
    intro x hx
    refine hmf _ (hdomB x hx).self_of_nhds
      (hinjd _ Planar.upper (x, 0) (Planar.injective_fderiv_upper x) fun v hv => ?_)
    rw [Planar.hasFDerivAt_upper_apply] at hv
    have h1 := (hderB x hx v.1 v.2).symm.trans hv
    have h2 := hindep (β x) _ _ (htR x hx).2 (htR x hx).1 (hν1ne x hx) (horthR x hx _ _) _ _ h1
    exact Prod.ext h2.1 h2.2
  have hcorner : ∀ (h : SheetModel r × SheetModel s → V) (W : Set (SheetModel r × SheetModel s)),
      (∀ z ∈ W, h z ∈ range i ↔ z.2 = 0) → (∀ z ∈ W, h z ∈ range j ↔ z.1 = 0) →
      ∀ a b : ℝ, (((a, 0), (b, 0)) : SheetModel r × SheetModel s) ∈ W →
      (h ((a, 0), (b, 0)) ∈ range i ↔ b = 0) ∧ (h ((a, 0), (b, 0)) ∈ range j ↔ a = 0) := by
    intro h W h1 h2 a b hab
    constructor
    · rw [h1 _ hab]
      exact ⟨fun h => congrArg Prod.fst h, fun h => by rw [h]; rfl⟩
    · rw [h2 _ hab]
      exact ⟨fun h => congrArg Prod.fst h, fun h => by rw [h]; rfl⟩
  have hPev : φ =ᶠ[𝓝 (-1, 0)] P := by
    filter_upwards [hfst (-1, 0) (-1 + c) (by change (-1 : ℝ) < -1 + c; linarith)] with y hy
    exact ite_eq_left hy
  have hQev : φ =ᶠ[𝓝 (1, 0)] Q := by
    filter_upwards [hfst' (1, 0) (1 - c) (by change 1 - c < (1 : ℝ); linarith),
      hfst' (1, 0) (-1 + c) (by change -1 + c < (1 : ℝ); linarith)] with y h1 h2
    change (if y.1 < -1 + c then P y else if 1 - c < y.1 then Q y
      else if y.2 < Planar.height y.1 / 2 then χ0 y else χ1 y) = Q y
    rw [ite_eq_right (not_lt.mpr h2.le), ite_eq_left h1]
  have hmemm : ∀ᶠ y in 𝓝 ((-1, 0) : ℝ × ℝ),
      (φ y ∈ range i ↔ y.2 = 0) ∧ (φ y ∈ range j ↔ y.2 = Planar.height y.1) := by
    have h1 : ∀ᶠ y in 𝓝 ((-1, 0) : ℝ × ℝ),
        (((y.1 - y.2 + 1, 0), (y.2, 0)) : SheetModel r × SheetModel s) ∈ D.cornerNegDomain := by
      have h : Continuous fun y : ℝ × ℝ =>
          (((y.1 - y.2 + 1, 0), (y.2, 0)) : SheetModel r × SheetModel s) := by fun_prop
      refine h.continuousAt.preimage_mem_nhds (hm.isChartEmbedding.isOpen.mem_nhds ?_)
      have h0 : ((((-1 : ℝ) - 0 + 1, 0), (0, 0)) : SheetModel r × SheetModel s) = 0 := by
        rw [sub_zero, neg_add_cancel]
        rfl
      change ((((-1 : ℝ) - 0 + 1, 0), (0, 0)) : SheetModel r × SheetModel s) ∈ D.cornerNegDomain
      rw [h0]
      exact hm.zero_mem
    filter_upwards [hPev, h1, hfst (-1, 0) (-(1 / 2)) (by norm_num)] with y h2 h3 h4
    rw [h2]
    have h5 := hcorner _ _ hm.mem_range_left hm.mem_range_right _ _ h3
    refine ⟨h5.1, h5.2.trans ?_⟩
    rw [Planar.height_of_le h4.le]
    constructor <;> intro h <;> linarith
  have hmemp : ∀ᶠ y in 𝓝 ((1, 0) : ℝ × ℝ),
      (φ y ∈ range i ↔ y.2 = 0) ∧ (φ y ∈ range j ↔ y.2 = Planar.height y.1) := by
    have h1 : ∀ᶠ y in 𝓝 ((1, 0) : ℝ × ℝ),
        (((1 - y.1 - y.2, 0), (y.2, 0)) : SheetModel r × SheetModel s) ∈ D.cornerPosDomain := by
      have h : Continuous fun y : ℝ × ℝ =>
          (((1 - y.1 - y.2, 0), (y.2, 0)) : SheetModel r × SheetModel s) := by fun_prop
      refine h.continuousAt.preimage_mem_nhds (hp.isChartEmbedding.isOpen.mem_nhds ?_)
      have h0 : ((((1 : ℝ) - 1 - 0, 0), (0, 0)) : SheetModel r × SheetModel s) = 0 := by
        rw [sub_self, sub_zero]
        rfl
      change ((((1 : ℝ) - 1 - 0, 0), (0, 0)) : SheetModel r × SheetModel s) ∈ D.cornerPosDomain
      rw [h0]
      exact hp.zero_mem
    filter_upwards [hQev, h1, hfst' (1, 0) (1 / 2) (by norm_num)] with y h2 h3 h4
    rw [h2]
    have h5 := hcorner _ _ hp.mem_range_left hp.mem_range_right _ _ h3
    refine ⟨h5.1, h5.2.trans ?_⟩
    rw [Planar.height_of_ge h4.le]
    constructor <;> intro h <;> linarith
  have hends : ∀ x ∈ Icc (-1 : ℝ) 1, x = -1 ∨ x = 1 ∨ x ∈ Ioo (-1 : ℝ) 1 := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases hx.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h')
    exact Or.inr (Or.inr ⟨h, h'⟩)
  have hmemA : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 (x, (0 : ℝ)),
      (φ z ∈ range i ↔ z.2 = 0) ∧ (φ z ∈ range j ↔ z.2 = Planar.height z.1) := by
    intro x hx
    rcases hends x hx with rfl | rfl | hx'
    · exact hmemm
    · exact hmemp
    have hhx := Planar.height_pos hx'
    obtain ⟨-, -, ht, hr, hq⟩ := G0 x hx
    have hj : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), φ z ∉ range j := by
      have h1 : φ (x, 0) ∉ range j := by
        rw [hφ0 x hx]
        exact D.miss_left x hx'
      exact (hdomA x hx).self_of_nhds.continuousAt.preimage_mem_nhds (hjc.isOpen_compl.mem_nhds h1)
    have hne : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), z.2 ≠ Planar.height z.1 := by
      have h1 : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), z.2 < Planar.height z.1 / 2 :=
        continuous_snd.continuousAt.eventually_lt hhc.continuousAt
          (by change 0 < Planar.height x / 2; positivity)
      have h2 : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), 0 < Planar.height z.1 :=
        continuousAt_const.eventually_lt
          (Planar.contDiff_height.continuous.comp continuous_fst).continuousAt hhx
      filter_upwards [h1, h2] with z h3 h4 h5
      rw [h5] at h3
      linarith
    have htube := Θ.eventually_mem_range_iff D.embedding_left D.isChartEmbedding_left (hdomL x hx)
    have hc1' : ContinuousAt (fun p : ℝ × ℝ =>
        (((p.1, 0) : SheetModel r), p.2 • c0 p.1)) (x, 0) := by
      have h : Continuous fun p : ℝ × ℝ => (((p.1, 0) : SheetModel r), p.2 • c0 p.1) :=
        (continuous_fst.prodMk continuous_const).prodMk
          (continuous_snd.smul (hc0.continuous.comp continuous_fst))
      exact h.continuousAt
    have hc2 : Tendsto (fun p : ℝ × ℝ => (((p.1, 0) : SheetModel r), p.2 • c0 p.1))
        (𝓝 (x, 0)) (𝓝 (((x, 0) : SheetModel r), 0)) := by
      have h := hc1'.tendsto
      rwa [zero_smul] at h
    have hc3 : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), c0 p.1 ≠ 0 :=
      (hc0.continuous.comp continuous_fst).continuousAt.eventually_ne (hc00 x hx)
    filter_upwards [hj, hne, (germA x hx), ht.eventually (hc2.eventually htube), ht.eventually hc3,
      hr] with z h1 h2 h3 h4 h5 h6
    refine ⟨?_, iff_of_false h1 h2⟩
    have h7 : φ z = Θ.tube (((q0 z).1, 0), (q0 z).2 • c0 (q0 z).1) := by
      rw [h3, Θ.tube_eq _ _ h4.1, map_smul]
      rfl
    have h8 : (q0 z).2 = z.2 := by
      have h := congrArg Prod.snd h6
      exact h
    rw [h7, h4.2]
    change (q0 z).2 • c0 (q0 z).1 = 0 ↔ z.2 = 0
    rw [smul_eq_zero, h8]
    exact or_iff_left h5
  have hmemB : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 (x, Planar.height x),
      (φ z ∈ range i ↔ z.2 = 0) ∧ (φ z ∈ range j ↔ z.2 = Planar.height z.1) := by
    intro x hx
    rcases hends x hx with rfl | rfl | hx'
    · rw [Planar.height_neg_one]
      exact hmemm
    · rw [Planar.height_one]
      exact hmemp
    have hhx := Planar.height_pos hx'
    obtain ⟨-, -, ht, hr, hq⟩ := G1 x hx
    have hi' : ∀ᶠ z in 𝓝 (x, Planar.height x), φ z ∉ range i := by
      have h1 : φ (x, Planar.height x) ∉ range i := by
        rw [hφ1 x hx]
        exact D.miss_right x hx'
      exact (hdomB x hx).self_of_nhds.continuousAt.preimage_mem_nhds (hic.isOpen_compl.mem_nhds h1)
    have hne : ∀ᶠ z in 𝓝 (x, Planar.height x), z.2 ≠ 0 :=
      continuous_snd.continuousAt.eventually_ne hhx.ne'
    have htube := Θ'.eventually_mem_range_iff D.embedding_right D.isChartEmbedding_right
      (hθ x hx)
    set w : ℝ → EuclideanSpace ℝ (Fin (r + 1)) := fun u => Mp u (σF.symm (1, 0)) with hw
    have hwc : Continuous w := (hMp.clm_apply contDiff_const).continuous
    have hwx : w x ≠ 0 := by
      intro h
      refine hν1ne x hx ?_
      change Θ'.normal (x, 0) (w x) = 0
      rw [h, map_zero]
    have hc1' : ContinuousAt (fun p : ℝ × ℝ =>
        (((p.1, 0) : SheetModel s), p.2 • w p.1)) (x, 0) := by
      have h : Continuous fun p : ℝ × ℝ => (((p.1, 0) : SheetModel s), p.2 • w p.1) :=
        (continuous_fst.prodMk continuous_const).prodMk
          (continuous_snd.smul (hwc.comp continuous_fst))
      exact h.continuousAt
    have hc2 : Tendsto (fun p : ℝ × ℝ => (((p.1, 0) : SheetModel s), p.2 • w p.1))
        (𝓝 (x, 0)) (𝓝 (((x, 0) : SheetModel s), 0)) := by
      have h := hc1'.tendsto
      rwa [zero_smul] at h
    have hc3 : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), w p.1 ≠ 0 :=
      (hwc.comp continuous_fst).continuousAt.eventually_ne hwx
    have hW1n : ∀ᶠ z in 𝓝 (x, Planar.height x), (z.1, (0 : ℝ)) ∈ W1 := by
      have h : Continuous fun z : ℝ × ℝ => (z.1, (0 : ℝ)) := by fun_prop
      exact h.continuousAt.preimage_mem_nhds (hW1.isOpen.mem_nhds (hW1m x hx))
    filter_upwards [hi', hne, (germB x hx), ht.eventually (hc2.eventually htube), ht.eventually hc3,
      hr, hW1n] with z h1 h2 h3 h4 h5 h6 h9
    refine ⟨iff_of_false h1 h2, ?_⟩
    have h7 : φ z = Θ'.tube (((q1 z).1, 0), (q1 z).2 • w (q1 z).1) := by
      rw [h3, Θ'.tube_eq _ _ h4.1, map_smul]
      rfl
    rw [h7, h4.2]
    change (q1 z).2 • w (q1 z).1 = 0 ↔ z.2 = Planar.height z.1
    rw [smul_eq_zero, or_iff_left h5]
    constructor
    · intro h
      have h10 : q1 z = ((q1 z).1, 0) := Prod.ext rfl h
      rw [h10, Planar.upper_zero] at h6
      have h11 : (q1 z).1 = z.1 := by
        have h := congrArg Prod.fst h6
        exact h
      have h12 : Planar.height (q1 z).1 = z.2 := by
        have h := congrArg Prod.snd h6
        exact h
      rw [← h12, h11]
    · intro h
      have h10 : Planar.upper (z.1, 0) = z := by
        rw [Planar.upper_zero, ← h]
      have h11 : q1 z = (z.1, 0) := by
        conv_lhs => rw [← h10]
        exact hW1.left_inv _ h9
      exact congrArg Prod.snd h11
  refine ⟨{
    map := φ
    domain := interior {z | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ φ z}
    isOpen_domain := isOpen_interior
    lower_subset := fun x hx => mem_interior_iff_mem_nhds.mpr (hdomA x hx)
    upper_subset := fun x hx => mem_interior_iff_mem_nhds.mpr (hdomB x hx)
    contMDiffOn := fun z hz =>
      (interior_subset (s := {z | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ φ z}) hz).contMDiffWithinAt
    injective_lower := himA
    injective_upper := himB
    apply_lower := hφ0
    apply_upper := hφ1
    mem_lower := hmemA
    mem_upper := hmemB
    eventually_neg := hPev
    eventually_pos := hQev
    normalLower := ν0
    normalUpper := ν1
    frameUpper := Ξ
    contDiff_normalUpper := hν1c
    contDiff_frameUpper := hΞc
    fderiv_lower := ?_
    fderiv_upper := ?_
    normalLower_mem := fun x hx => by
      rw [hφ0 x hx]
      exact hν0m x hx
    normalLower_orthogonal := fun x hx a => by
      rw [hφ0 x hx]
      exact horthL x hx a
    normalUpper_mem := ?_
    normalUpper_injective := ?_
    normalUpper_orthogonal := ?_
    eventually_frame_neg := ?_
    eventually_frame_pos := ?_ }⟩
  · intro x hx
    have h1 := hderA x hx (-Planar.slope x) 1
    have h2 := hderA x hx 1 0
    rw [one_mul, neg_add_cancel] at h1
    rw [zero_mul, add_zero, one_smul, zero_smul, add_zero] at h2
    rw [h1, h2, one_smul, neg_smul]
    exact neg_add_eq_sub _ _
  · intro x hx
    have h1 := hderB x hx 0 1
    rw [zero_add, one_mul, zero_mul, zero_sub, one_mul, zero_smul, zero_add, one_smul] at h1
    exact h1
  · intro x hx t w
    rw [hφ1 x hx]
    exact add_mem (Submodule.smul_mem _ _ (hν1m x hx)) (Θ'.normal_mem _ _ (hθ x hx) _)
  · intro x hx t w h
    have h1 : t • ν1 x + Ξ x w = Φ x (t, w) := by
      change t • Φ x (1, 0) + Φ x (0, w) = Φ x (t, w)
      rw [← map_smul, ← map_add]
      congr 1
      simp
    have h2 := hΦinj x hx (h1.symm.trans (h.trans (map_zero (Φ x)).symm))
    exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  · intro x hx a t w
    rw [hφ1 x hx]
    have h1 : t • ν1 x + Ξ x w = Φ x (t, w) := by
      change t • Φ x (1, 0) + Φ x (0, w) = Φ x (t, w)
      rw [← map_smul, ← map_add]
      congr 1
      simp
    rw [h1]
    exact horthR x hx a _
  · exact germs.mono fun x hx => ⟨hx.2 (1, 0), fun w => hx.2 (0, w)⟩
  · exact germs'.mono fun x hx => ⟨hx.2 (1, 0), fun w => hx.2 (0, w)⟩

end Novikov.SmoothCobordism.Whitney
