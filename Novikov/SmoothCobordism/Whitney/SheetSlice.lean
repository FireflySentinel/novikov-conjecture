module

public import Novikov.SmoothCobordism.Whitney.DiskFrame

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

theorem mem_iff_of_slice {X V P : Type*} [TopologicalSpace X] [TopologicalSpace V]
    [TopologicalSpace P] {Φ : X → V} {Φi : V → X} {W : Set X} (hW : IsOpen W)
    (hleft : ∀ q ∈ W, Φi (Φ q) = q) {slice : P → X} {pr : X → P} (hslice : Continuous slice)
    (hpr : Continuous pr) (hps : ∀ p, pr (slice p) = p) {p0 : P} (hq0 : slice p0 ∈ W)
    (hΦ : ContinuousAt Φ (slice p0)) {R : Set V} (hmem : ∀ᶠ p in 𝓝 p0, Φ (slice p) ∈ R)
    (hsurj : ∀ S ∈ 𝓝 p0, ∀ᶠ v in 𝓝 (Φ (slice p0)), v ∈ R → v ∈ (Φ ∘ slice) '' S) :
    ∀ᶠ q in 𝓝 (slice p0), (Φ q ∈ R ↔ q = slice (pr q)) := by
  have hS : slice ⁻¹' W ∈ 𝓝 p0 := hslice.continuousAt.preimage_mem_nhds (hW.mem_nhds hq0)
  have hpr0 : Tendsto pr (𝓝 (slice p0)) (𝓝 p0) := by
    have h := hpr.continuousAt.tendsto (x := slice p0)
    rwa [hps] at h
  filter_upwards [hW.mem_nhds hq0, hΦ.tendsto.eventually (hsurj _ hS), hpr0.eventually hmem]
    with q hqW hs hm
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := hs h
    have h1 : slice p = q := by
      rw [← hleft _ hp, ← hleft _ hqW]
      exact congrArg Φi he
    rw [← h1, hps]
  · intro h
    rw [h]
    exact hm

namespace Ambient

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V] (A : Ambient EV V)

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem fderiv_mem_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → V}
    {X : E} (hh : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EV) h X) (v : E) :
    fderiv ℝ (A.e ∘ h) X v ∈ A.tangent (h X) := by
  have h1 := mfderiv_comp X (g := A.e) (f := h)
    (A.contMDiff.mdifferentiableAt (x := h X) (by simp)) hh
  rw [mfderiv_eq_fderiv] at h1
  exact ⟨_, (DFunLike.congr_fun h1 v).symm⟩

theorem eventually_contMDiffAt_expA_frame [T2Space V] (g : ChartMetric EV V) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {α : ℝ → V}
    {Z : ℝ → F →L[ℝ] EuclideanSpace ℝ (Fin A.N)} {x : ℝ}
    (hα : ∀ᶠ u in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EV) ∞ α u) (hZ : ContDiff ℝ ∞ Z) :
    ∀ᶠ p in 𝓝 (x, (0 : F)), ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, EV) ∞
      (fun p => A.expA g (α p.1) (Z p.1 p.2)) p := by
  obtain ⟨W, hW, h0, hc, -⟩ := A.exists_expA_chart g (α x)
  set Γ : ℝ × F → V × EuclideanSpace ℝ (Fin A.N) := fun p => (α p.1, Z p.1 p.2) with hΓ
  have hsm : ∀ᶠ p in 𝓝 (x, (0 : F)), ContMDiffAt 𝓘(ℝ, ℝ × F)
      (𝓘(ℝ, EV).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) ∞ Γ p := by
    have h := (continuous_fst.tendsto ((x, 0) : ℝ × F)).eventually hα
    filter_upwards [h] with p hp
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, EV) ∞ (α ∘ Prod.fst) p :=
      ContMDiffAt.comp p hp contDiff_fst.contMDiff.contMDiffAt
    have h2 : ContDiff ℝ ∞ fun p : ℝ × F => Z p.1 p.2 :=
      (hZ.comp contDiff_fst).clm_apply contDiff_snd
    exact h1.prodMk h2.contMDiff.contMDiffAt
  have hmem : ∀ᶠ p in 𝓝 (x, (0 : F)), Γ p ∈ W := by
    refine hsm.self_of_nhds.continuousAt.preimage_mem_nhds (hW.mem_nhds ?_)
    change (α x, Z x 0) ∈ W
    rw [map_zero]
    exact h0
  filter_upwards [hsm, hmem] with p h1 h2
  exact ContMDiffAt.comp p (g := fun q => A.expA g q.1 q.2) (hc.contMDiffAt (hW.mem_nhds h2)) h1

theorem fderiv_e_expA_frame [T2Space V] (g : ChartMetric EV V) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {α : ℝ → V}
    {Z : ℝ → F →L[ℝ] EuclideanSpace ℝ (Fin A.N)} {x : ℝ} {α' : EuclideanSpace ℝ (Fin A.N)}
    (hα : HasDerivAt (A.e ∘ α) α' x) (hZ : ∀ a, Z x a ∈ A.tangent (α x))
    (hψ : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, EV) ∞
      (fun p : ℝ × F => A.expA g (α p.1) (Z p.1 p.2)) (x, 0)) (v : ℝ) (a : F) :
    fderiv ℝ (A.e ∘ fun p : ℝ × F => A.expA g (α p.1) (Z p.1 p.2)) (x, 0) (v, a) =
      v • α' + Z x a := by
  set G : ℝ × F → EuclideanSpace ℝ (Fin A.N) :=
    A.e ∘ fun p : ℝ × F => A.expA g (α p.1) (Z p.1 p.2) with hG
  have hd : HasFDerivAt G (fderiv ℝ G (x, 0)) (x, 0) :=
    ((contMDiffAt_iff_contDiffAt.mp (A.contMDiff.contMDiffAt.comp (x, (0 : F)) hψ)).differentiableAt
      (by simp)).hasFDerivAt
  have h1 : fderiv ℝ G (x, 0) (1, 0) = α' := by
    have h2 : HasDerivAt (fun u : ℝ => (u, (0 : F))) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x 0)
    have h3 := hd.comp_hasDerivAt x h2
    have h4 : (G ∘ fun u : ℝ => (u, (0 : F))) = A.e ∘ α := by
      funext u
      change A.e (A.expA g (α u) (Z u 0)) = A.e (α u)
      rw [map_zero, A.expA_zero]
    rw [h4] at h3
    exact h3.unique hα
  have h5 : fderiv ℝ G (x, 0) (0, a) = Z x a := by
    have h2 : HasDerivAt (fun t : ℝ => (x, t • a)) (0, a) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).smul_const a
      rw [one_smul] at h
      exact (hasDerivAt_const (0 : ℝ) x).prodMk h
    have h3 : HasDerivAt (G ∘ fun t : ℝ => (x, t • a)) (fderiv ℝ G (x, 0) (0, a)) 0 := by
      have hd' : HasFDerivAt G (fderiv ℝ G (x, 0)) ((fun t : ℝ => (x, t • a)) 0) := by
        change HasFDerivAt _ _ (x, (0 : ℝ) • a)
        rw [zero_smul]
        exact hd
      exact hd'.comp_hasDerivAt (0 : ℝ) h2
    have h4 := A.hasDerivAt_e_expA g (α x) (Z x a)
    have h6 : A.proj (α x) (Z x a) = Z x a := Submodule.starProjection_eq_self_iff.mpr (hZ a)
    rw [h6] at h4
    have h7 : (G ∘ fun t : ℝ => (x, t • a)) = fun t : ℝ => A.e (A.expA g (α x) (t • Z x a)) := by
      funext t
      change A.e (A.expA g (α x) (Z x (t • a))) = _
      rw [map_smul]
    rw [h7] at h3
    exact h3.unique h4
  have h7 : ((v, a) : ℝ × F) = v • (1, 0) + (0, a) := by
    simp
  rw [h7, map_add, map_smul, h1, h5]

namespace SheetTube

variable {A} [T2Space V] {M : Type*} [TopologicalSpace M] {EM : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [ChartedSpace EM M] {r s : ℕ} {i : M → V}
  {κ : SheetModel r → M} {W₀ : Set (SheetModel r)}
  {B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ}
  (Θ : A.SheetTube (EM := EM) (s := s) i κ W₀ B)

theorem eventually_mem_image (hie : IsEmbedding i) {g : M → SheetModel r}
    (hκ : IsChartEmbedding (EV := EM) κ g W₀) {x0 : ℝ}
    (h0 : (((x0, 0) : SheetModel r), (0 : EuclideanSpace ℝ (Fin (s + 1)))) ∈ Θ.domain)
    {σ : SheetModel r → V}
    (hσ : ∀ᶠ q in 𝓝 ((x0, 0) : SheetModel r), ContMDiffAt 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EV) ∞ σ q)
    (hσ0 : σ (x0, 0) = i (κ (x0, 0)))
    (hσi : ∀ᶠ q in 𝓝 ((x0, 0) : SheetModel r), σ q ∈ range i)
    (hσd : Injective (fderiv ℝ (A.e ∘ σ) ((x0, 0) : SheetModel r))) :
    ∀ S ∈ 𝓝 ((x0, 0) : SheetModel r), ∀ᶠ v in 𝓝 (σ (x0, 0)), v ∈ range i → v ∈ σ '' S := by
  intro S hS
  set q0 : SheetModel r := (x0, 0) with hq0
  have hνd : Θ.tube (q0, 0) = i (κ q0) := Θ.tube_zero _ _ h0
  have hνim : Θ.tube (q0, 0) ∈ Θ.tube '' Θ.domain := mem_image_of_mem _ h0
  have hinvc : ContinuousAt Θ.inv (σ q0) := by
    rw [hσ0, ← hνd]
    exact Θ.isChartEmbedding.contMDiffOn_inv.continuousOn.continuousAt
      (Θ.isChartEmbedding.isOpen_image.mem_nhds hνim)
  have hinv0 : Θ.inv (σ q0) = (q0, 0) := by
    rw [hσ0, ← hνd]
    exact Θ.isChartEmbedding.left_inv _ h0
  have himn : Θ.tube '' Θ.domain ∈ 𝓝 (σ q0) := by
    rw [hσ0, ← hνd]
    exact Θ.isChartEmbedding.isOpen_image.mem_nhds hνim
  set τ : SheetModel r → SheetModel r := fun q => (Θ.inv (σ q)).1 with hτ
  have hsheet := Θ.eventually_mem_range_iff hie hκ h0
  have hinvt : Tendsto Θ.inv (𝓝 (σ q0)) (𝓝 (q0, 0)) := by
    have h := hinvc.tendsto
    rwa [hinv0] at h
  have hback : ∀ᶠ v in 𝓝 (σ q0), v ∈ range i → Θ.tube ((Θ.inv v).1, 0) = v ∧
      (Θ.inv v).2 = 0 := by
    filter_upwards [hinvt.eventually hsheet, himn] with v h1 h2 h3
    have h4 := (Θ.isChartEmbedding.right_inv h2).1
    have h5 : (Θ.inv v).2 = 0 := h1.2.mp (h4.symm ▸ h3)
    refine ⟨?_, h5⟩
    rw [← h5]
    exact h4
  have hσc : ContinuousAt σ q0 := hσ.self_of_nhds.continuousAt
  have hgood : ∀ᶠ q in 𝓝 q0, Θ.tube (τ q, 0) = σ q := by
    filter_upwards [hσc.tendsto.eventually hback, hσi] with q h1 h2
    exact (h1 h2).1
  have hτs : ContMDiffAt 𝓘(ℝ, SheetModel r) 𝓘(ℝ, SheetModel r) ∞ τ q0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, SheetModel r × EuclideanSpace ℝ (Fin (s + 1))) ∞ Θ.inv
        (σ q0) := Θ.isChartEmbedding.contMDiffOn_inv.contMDiffAt himn
    have h2 := h1.comp q0 hσ.self_of_nhds
    have h3 : ContDiff ℝ ∞ (Prod.fst : SheetModel r × EuclideanSpace ℝ (Fin (s + 1)) →
        SheetModel r) := contDiff_fst
    exact h3.contMDiff.contMDiffAt.comp q0 h2
  have hτs' : ContDiffAt ℝ ∞ τ q0 := contMDiffAt_iff_contDiffAt.mp hτs
  have hτ0 : τ q0 = q0 := congrArg Prod.fst hinv0
  have hνs : DifferentiableAt ℝ (fun z => A.e (Θ.tube (z, 0))) q0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, SheetModel r × EuclideanSpace ℝ (Fin (s + 1))) 𝓘(ℝ, EV) ∞
        Θ.tube (q0, 0) := Θ.isChartEmbedding.contMDiffOn.contMDiffAt
      (Θ.isChartEmbedding.isOpen.mem_nhds h0)
    have h2 : ContDiff ℝ ∞ fun z : SheetModel r => (z, (0 : EuclideanSpace ℝ (Fin (s + 1)))) :=
      contDiff_id.prodMk contDiff_const
    have h3 := (A.contMDiff.contMDiffAt.comp _ h1).comp q0 h2.contMDiff.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp h3).differentiableAt (by simp)
  have hτinj : Injective (fderiv ℝ τ q0) := by
    have h1 : (A.e ∘ σ) =ᶠ[𝓝 q0] (fun z => A.e (Θ.tube (z, 0))) ∘ τ :=
      hgood.mono fun q hq => congrArg A.e hq.symm
    have hνs' : DifferentiableAt ℝ (fun z => A.e (Θ.tube (z, 0))) (τ q0) := by
      rw [hτ0]
      exact hνs
    have h2 := fderiv_comp q0 hνs' (hτs'.differentiableAt (by simp))
    intro a b hab
    refine hσd ?_
    rw [h1.fderiv_eq, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]
  have hmap : map τ (𝓝 q0) = 𝓝 q0 := by
    have h1 := hτs'.hasStrictFDerivAt (by simp)
    have h2 : (fderiv ℝ τ q0).range = ⊤ := by
      have h3 : Surjective (fderiv ℝ τ q0 : SheetModel r →ₗ[ℝ] SheetModel r) :=
        LinearMap.injective_iff_surjective.mp hτinj
      exact LinearMap.range_eq_top.mpr h3
    have h4 := h1.map_nhds_eq_of_surj h2
    rwa [hτ0] at h4
  have himage : τ '' (S ∩ {q | Θ.tube (τ q, 0) = σ q}) ∈ 𝓝 q0 := by
    rw [← hmap]
    exact image_mem_map (Filter.inter_mem hS hgood)
  have h1t : Tendsto (fun v => (Θ.inv v).1) (𝓝 (σ q0)) (𝓝 q0) :=
    (continuous_fst.tendsto (q0, (0 : EuclideanSpace ℝ (Fin (s + 1))))).comp hinvt
  filter_upwards [hback, h1t.eventually himage] with v h1 h2 h3
  obtain ⟨q, hq, hqv⟩ := h2
  refine ⟨q, hq.1, ?_⟩
  have h4 : Θ.tube (τ q, 0) = σ q := hq.2
  rw [← h4, hqv]
  exact (h1 h3).1

end SheetTube

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem mem_of_orthogonal_complement
    {B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ}
    (hB : A.IsForm B) {y : V} (T : Submodule ℝ (EuclideanSpace ℝ (Fin A.N)))
    (hT : T ≤ A.tangent y) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (Ψ : F →L[ℝ] EuclideanSpace ℝ (Fin A.N))
    (hΨ : ∀ u, Ψ u ∈ A.tangent y) (hΨi : Injective Ψ) (horth : ∀ t ∈ T, ∀ u, B y t (Ψ u) = 0)
    (hdim : finrank ℝ (A.tangent y) = finrank ℝ T + finrank ℝ F)
    {h : EuclideanSpace ℝ (Fin A.N)} (hh : h ∈ A.tangent y) (ho : ∀ u, B y h (Ψ u) = 0) :
    h ∈ T := by
  set R : Submodule ℝ (EuclideanSpace ℝ (Fin A.N)) := LinearMap.range Ψ.toLinearMap with hR
  have hRt : R ≤ A.tangent y := by
    rintro _ ⟨u, rfl⟩
    exact hΨ u
  have hzero : ∀ u, Ψ u ∈ T → Ψ u = 0 := by
    intro u hu
    by_contra h0
    exact (hB.pos y _ (hΨ u) h0).ne' (horth _ hu u)
  have hinf : T ⊓ R = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv, u, rfl⟩
    exact hzero u hv
  have hsup : T ⊔ R = A.tangent y := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le hT hRt) ?_
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq T R
    rw [hinf, finrank_bot, add_zero] at h1
    rw [h1, hdim, hR, LinearMap.finrank_range_of_inj hΨi]
  rw [← hsup] at hh
  obtain ⟨t, ht, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hh
  have h1 := ho u
  change B y (t + Ψ u) (Ψ u) = 0 at h1
  rw [map_add, add_apply, horth t ht u, zero_add] at h1
  have h2 : Ψ u = 0 := by
    by_contra h0
    exact (hB.pos y _ (hΨ u) h0).ne' h1
  change t + Ψ u ∈ T
  rw [h2, add_zero]
  exact ht

theorem corner_normal_form [T2Space V]
    {B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ}
    (hB : A.IsForm B) {r s : ℕ} {h : SheetModel r × SheetModel s → V}
    {k : V → SheetModel r × SheetModel s} {W : Set (SheetModel r × SheetModel s)}
    (hhk : IsChartEmbedding (EV := EV) h k W) (hdim : finrank ℝ EV =
      finrank ℝ (SheetModel r × SheetModel s)) {δ : ℝ} (hδ : 0 < δ) (hδW : ball 0 δ ⊆ W)
    (hfl : ∀ x ∈ h '' ball 0 δ, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
      B x a b = A.pullForm (cornerForm r s) k x a b)
    {ℓ : ℝ × ℝ → ℝ} (hℓc : ContDiff ℝ ∞ ℓ) {σ : ℝ} (hσ : σ ≠ 0)
    (hℓ : ∀ y, fderiv ℝ ℓ y = σ • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
    {y0 : ℝ × ℝ} (hℓ0 : ℓ y0 = 0) (hy0 : y0.2 = 0) {φ : ℝ × ℝ → V}
    (hφ : φ =ᶠ[𝓝 y0] fun y => h (((ℓ y, 0) : SheetModel r), ((y.2, 0) : SheetModel s)))
    {n : ℝ × ℝ → EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) →L[ℝ]
      EuclideanSpace ℝ (Fin A.N)} (hn : Continuous n)
    (hfr : ∀ᶠ y in 𝓝 y0, Injective (n y) ∧ (∀ w, n y w ∈ A.tangent (φ y)) ∧
      (∀ w v, B (φ y) (fderiv ℝ (A.e ∘ φ) y v) (n y w) = 0) ∧
      (∀ a b, B (φ y) (n y (a, 0)) (n y (0, b)) = 0) ∧
      ∀ a, n y (a, 0) = fderiv ℝ (A.e ∘ h) (((ℓ y, 0) : SheetModel r), ((y.2, 0) : SheetModel s))
        (((0, a) : SheetModel r), (0 : SheetModel s))) :
    ∀ᶠ q in 𝓝 (y0, ((0 : EuclideanSpace ℝ (Fin r)), (0 : EuclideanSpace ℝ (Fin s)))),
      ∃ c : EuclideanSpace ℝ (Fin s), (c = 0 ↔ q.2.2 = 0) ∧
        (((ℓ q.1, q.2.1), (q.1.2, c)) : SheetModel r × SheetModel s) ∈ W ∧
        A.expA (A.formMetric hB) (φ q.1) (n q.1 q.2) = h ((ℓ q.1, q.2.1), (q.1.2, c)) := by
  set Λ : ℝ × ℝ → SheetModel r × SheetModel s := fun y => ((ℓ y, 0), (y.2, 0)) with hΛ
  have hΛc : ContDiff ℝ ∞ Λ :=
    (hℓc.prodMk contDiff_const).prodMk (contDiff_snd.prodMk contDiff_const)
  have hΛ0 : Λ y0 = 0 := by
    change (((ℓ y0, 0) : SheetModel r), ((y0.2, 0) : SheetModel s)) = 0
    rw [hℓ0, hy0]
    rfl
  have h0W : (0 : SheetModel r × SheetModel s) ∈ W := hδW (mem_ball_self hδ)
  set w : (ℝ × ℝ) × EuclideanSpace ℝ (Fin s) → SheetModel r × SheetModel s := fun p =>
    A.pullDeriv k (h (Λ p.1)) (n p.1 (0, p.2)) with hw
  have hwc : ContinuousAt w (y0, 0) := by
    have h1 : ContinuousAt (fun x => A.pullDeriv k x) (h 0) := by
      have h2 := A.contDiffAt_comp_retract hhk.isOpen_image hhk.contMDiffOn_inv
        (mem_image_of_mem h h0W)
      have h3 : ContinuousAt (fun x => fderiv ℝ (k ∘ A.retract) (A.e x)) (h 0) := by
        have h4 : ContinuousAt (fderiv ℝ (k ∘ A.retract)) (A.e (h 0)) :=
          (h2.fderiv_right (m := 0) (by simp)).continuousAt
        exact h4.comp A.contMDiff.continuous.continuousAt
      exact h3
    have h5 : ContinuousAt (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin s) => h (Λ p.1)) (y0, 0) := by
      have h6 : ContinuousAt h (Λ y0) := by
        rw [hΛ0]
        exact hhk.contMDiffOn.continuousOn.continuousAt (hhk.isOpen.mem_nhds h0W)
      exact ContinuousAt.comp (x := (y0, (0 : EuclideanSpace ℝ (Fin s))))
        (f := fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin s) => Λ p.1) h6
        (hΛc.continuous.comp continuous_fst).continuousAt
    have h7 : ContinuousAt (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin s) =>
        A.pullDeriv k (h (Λ p.1))) (y0, 0) := by
      have h8 : ContinuousAt (fun x => A.pullDeriv k x) (h (Λ y0)) := by
        rw [hΛ0]
        exact h1
      exact ContinuousAt.comp (x := (y0, (0 : EuclideanSpace ℝ (Fin s))))
        (f := fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin s) => h (Λ p.1)) h8 h5
    refine h7.clm_apply (Continuous.continuousAt ?_)
    exact (hn.comp continuous_fst).clm_apply (continuous_const.prodMk continuous_snd)
  have hw0 : w (y0, 0) = 0 := by
    change A.pullDeriv k (h (Λ y0)) (n y0 (0, 0)) = 0
    rw [show ((0 : EuclideanSpace ℝ (Fin r)), (0 : EuclideanSpace ℝ (Fin s))) = 0 from rfl,
      map_zero, map_zero]
  set v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) →
      SheetModel r × SheetModel s := fun q => ((0, q.2.1), (0, (w (q.1, q.2.2)).2.2)) with hv
  set q0 : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) := (y0, 0, 0) with hq0
  have hvc : ContinuousAt v q0 := by
    have h1 : ContinuousAt (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
        EuclideanSpace ℝ (Fin s) => w (q.1, q.2.2)) q0 := by
      have h2 : Continuous fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
          EuclideanSpace ℝ (Fin s) => (q.1, q.2.2) := by fun_prop
      exact ContinuousAt.comp (x := q0) (f := fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
        EuclideanSpace ℝ (Fin s) => (q.1, q.2.2)) hwc h2.continuousAt
    have h3 : ContinuousAt (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
        EuclideanSpace ℝ (Fin s) => ((0, q.2.1) : SheetModel r)) q0 := by fun_prop
    exact h3.prodMk (continuousAt_const.prodMk (h1.snd.snd))
  have hv0 : v q0 = 0 := by
    change (((0, (0 : EuclideanSpace ℝ (Fin r))) : SheetModel r),
      ((0, (w (y0, 0)).2.2) : SheetModel s)) = 0
    rw [hw0]
    rfl
  have hsmall : ∀ᶠ q in 𝓝 q0, ‖Λ q.1‖ < δ / 4 ∧ ‖v q‖ < δ / 4 := by
    have h1 : ContinuousAt (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
        EuclideanSpace ℝ (Fin s) => ‖Λ q.1‖) q0 :=
      (hΛc.continuous.comp continuous_fst).norm.continuousAt
    have h2 : ‖Λ q0.1‖ < δ / 4 := by
      change ‖Λ y0‖ < δ / 4
      rw [hΛ0, norm_zero]
      positivity
    have h3 : ‖v q0‖ < δ / 4 := by
      rw [hv0, norm_zero]
      positivity
    exact (h1.eventually_lt continuousAt_const h2).and
      (hvc.norm.eventually_lt continuousAt_const h3)
  have hfr' := (continuous_fst.tendsto q0).eventually hfr
  have hφ' := (continuous_fst.tendsto q0).eventually (hφ.eventuallyEq_nhds)
  filter_upwards [hsmall, hfr', hφ'] with q hs hf he
  obtain ⟨hinj, htan, horth, hXH, hcor⟩ := hf
  set y := q.1 with hy
  set a := q.2.1 with ha
  set b := q.2.2 with hb
  have hφy : φ y = h (Λ y) := he.self_of_nhds
  have hΛb : Λ y ∈ ball 0 δ := by
    rw [mem_ball_zero_iff]
    linarith [hs.1]
  have hΛW : Λ y ∈ W := hδW hΛb
  have hhd : MDifferentiableAt 𝓘(ℝ, SheetModel r × SheetModel s) 𝓘(ℝ, EV) h (Λ y) :=
    (hhk.contMDiffOn.contMDiffAt (hhk.isOpen.mem_nhds hΛW)).mdifferentiableAt (by simp)
  have hBf : ∀ u u', B (h (Λ y)) (fderiv ℝ (A.e ∘ h) (Λ y) u) (fderiv ℝ (A.e ∘ h) (Λ y) u') =
      cornerForm r s u u' := by
    intro u u'
    rw [hfl _ (mem_image_of_mem _ hΛb) _ (A.fderiv_mem_tangent hhd u) _
      (A.fderiv_mem_tangent hhd u')]
    change cornerForm r s (A.pullDeriv k (h (Λ y)) _) (A.pullDeriv k (h (Λ y)) _) = _
    rw [A.pullDeriv_param hhk hΛW, A.pullDeriv_param hhk hΛW]
  set wy : SheetModel r × SheetModel s := w (y, b) with hwy
  have hH : fderiv ℝ (A.e ∘ h) (Λ y) wy = n y (0, b) := by
    refine A.exists_param_of_mem_tangent hhk hdim.symm hΛW ?_
    rw [← hφy]
    exact htan _
  have hdφ : ∀ u : ℝ × ℝ, fderiv ℝ (A.e ∘ φ) y u =
      fderiv ℝ (A.e ∘ h) (Λ y) (((σ * u.1 - u.2, 0), (u.2, 0))) := by
    intro u
    have h1 : (A.e ∘ φ) =ᶠ[𝓝 y] (A.e ∘ h) ∘ Λ := he.mono fun z hz => congrArg A.e hz
    have h2 : DifferentiableAt ℝ (A.e ∘ h) (Λ y) :=
      (contMDiffAt_iff_contDiffAt.mp (A.contMDiff.contMDiffAt.comp (Λ y)
        (hhk.contMDiffOn.contMDiffAt (hhk.isOpen.mem_nhds hΛW)))).differentiableAt (by simp)
    have h3 : HasFDerivAt Λ (((fderiv ℝ ℓ y).prod 0).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) y :=
      (((hℓc.differentiable (by simp) y).hasFDerivAt).prodMk (hasFDerivAt_const _ _)).prodMk
        (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
    rw [h1.fderiv_eq, (h2.hasFDerivAt.comp y h3).fderiv]
    change fderiv ℝ (A.e ∘ h) (Λ y) (((fderiv ℝ ℓ y u, 0), (u.2, 0))) = _
    rw [hℓ]
    rfl
  have horthw : ∀ u : ℝ × ℝ, cornerForm r s (((σ * u.1 - u.2, 0), (u.2, 0))) wy = 0 := by
    intro u
    rw [← hBf, ← hdφ, hH, ← hφy]
    exact horth _ _
  have horthX : ∀ a' : EuclideanSpace ℝ (Fin r),
      cornerForm r s (((0, a'), 0) : SheetModel r × SheetModel s) wy = 0 := by
    intro a'
    have h1 : n y (a', 0) = fderiv ℝ (A.e ∘ h) (Λ y)
        (((0, a') : SheetModel r), (0 : SheetModel s)) := hcor a'
    rw [← hBf, hH, ← h1, ← hφy]
    exact hXH _ _
  have hform : ∀ (p : ℝ) (q' : ℝ), cornerForm r s (((p, 0), (q', 0))) wy =
      wy.1.1 * p + wy.2.1 * q' := by
    intro p q'
    rw [cornerForm_apply, sheetForm_apply, sheetForm_apply, inner_zero_left, inner_zero_left,
      add_zero, add_zero]
  have h11 : wy.1.1 = 0 := by
    have h1 := horthw (1, 0)
    rw [hform] at h1
    simp only [mul_one, sub_zero, mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hσ
  have h21 : wy.2.1 = 0 := by
    have h1 := horthw (0, 1)
    rw [hform, h11] at h1
    simpa using h1
  have h12 : wy.1.2 = 0 := by
    have h1 := horthX wy.1.2
    rw [cornerForm_apply, sheetForm_apply, sheetForm_apply] at h1
    simp only [Prod.snd_zero, Prod.fst_zero, mul_zero, inner_zero_left, add_zero,
      zero_add] at h1
    exact inner_self_eq_zero.mp h1
  have hwform : wy = ((0, 0), (0, wy.2.2)) :=
    Prod.ext (Prod.ext h11 h12) (Prod.ext h21 rfl)
  have hvq : v q = ((0, a), (0, wy.2.2)) := rfl
  have hsum : n y (a, b) = fderiv ℝ (A.e ∘ h) (Λ y) (v q) := by
    have h1 : n y (a, b) = n y (a, 0) + n y (0, b) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h2 : v q = (((0, a) : SheetModel r), (0 : SheetModel s)) + wy := by
      rw [hvq]
      conv_rhs => rw [hwform]
      refine Prod.ext ?_ ?_
      · change ((0, a) : SheetModel r) = (0, a) + (0, 0)
        rw [Prod.mk_add_mk, add_zero, add_zero]
      · change ((0, wy.2.2) : SheetModel s) = 0 + (0, wy.2.2)
        rw [zero_add]
    rw [h1, h2, map_add, hH, hcor a]
  have hseg : ∀ t ∈ Ioo (-2 : ℝ) 2, Λ y + t • v q ∈ W ∧ h (Λ y + t • v q) ∈ h '' ball 0 δ := by
    intro t ht
    have h1 : Λ y + t • v q ∈ ball 0 δ := by
      rw [mem_ball_zero_iff]
      have h2 : ‖t‖ ≤ 2 := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      have h3 : ‖t • v q‖ ≤ 2 * ‖v q‖ := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      refine (norm_add_le _ _).trans_lt ?_
      linarith [hs.1, hs.2]
    exact ⟨hδW h1, mem_image_of_mem _ h1⟩
  have hflat := A.expA_flat (isInnerForm_prodForm (isInnerForm_sheetForm r)
    (isInnerForm_sheetForm s)) hhk hB (hhk.isOpen_image_of_subset isOpen_ball hδW)
    (image_mono hδW) hfl hdim hseg
  have hend : Λ y + v q = ((ℓ y, a), (y.2, wy.2.2)) := by
    rw [hvq]
    refine Prod.ext ?_ ?_
    · change ((ℓ y, 0) : SheetModel r) + (0, a) = (ℓ y, a)
      rw [Prod.mk_add_mk, add_zero, zero_add]
    · change ((y.2, 0) : SheetModel s) + (0, wy.2.2) = (y.2, wy.2.2)
      rw [Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨wy.2.2, ?_, ?_, ?_⟩
  · constructor
    · intro hc
      have h1 : wy = 0 := by
        rw [hwform, hc]
        rfl
      have h2 : n y (0, b) = 0 := by
        rw [← hH, h1, map_zero]
      have h3 := hinj (h2.trans (map_zero (n y)).symm)
      exact congrArg Prod.snd h3
    · intro hb0
      have h1 : wy = 0 := by
        change A.pullDeriv k (h (Λ y)) (n y (0, b)) = 0
        rw [hb0, show ((0 : EuclideanSpace ℝ (Fin r)), (0 : EuclideanSpace ℝ (Fin s))) = 0 from
          rfl, map_zero, map_zero]
      rw [h1]
      rfl
  · have h1 := (hseg 1 ⟨by norm_num, by norm_num⟩).1
    rwa [one_smul, hend] at h1
  · change A.expA (A.formMetric hB) (φ y) (n y (a, b)) = _
    rw [hφy, hsum, hflat, hend]

end Ambient

end Novikov.SmoothCobordism.Whitney
