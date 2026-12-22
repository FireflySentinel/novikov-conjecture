module

public import Novikov.SmoothCobordism.Whitney.StandardModel
public import Novikov.SmoothCobordism.Whitney.Defs
public import Novikov.SmoothCobordism.Basic

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

structure IsSmoothSheet (EM EV : Type*) [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [NormedAddCommGroup EV] [NormedSpace ℝ EV] {M V : Type*} [TopologicalSpace M]
    [ChartedSpace EM M] [TopologicalSpace V] [ChartedSpace EV V] (i : M → V) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ i
  isEmbedding : IsEmbedding i
  injective_mfderiv : ∀ x, Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) i x)

theorem isSmoothOpenEmbedding_of_chart {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℝ, F) ∞ V] {f : E → V} {g : V → E} {W : Set E}
    (h : IsChartEmbedding (EV := F) f g W) (Wo : Opens E) (hW : (Wo : Set E) = W) :
    IsSmoothOpenEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) fun z : Wo => f z := by
  subst hW
  refine ⟨?_, fun x => ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (fun a b hab => ?_) fun S hS => ?_
    · exact h.contMDiffOn.continuousOn.domRestrict
    · exact Subtype.ext (h.injOn a.2 b.2 hab)
    · have h1 : (fun z : Wo => f z) '' S = f '' (Subtype.val '' S) := by
        rw [image_image]
      rw [h1]
      exact h.isOpen_image_of_subset (Wo.isOpen.isOpenMap_subtype_val S hS)
        (Subtype.coe_image_subset _ _)
  have : Nonempty Wo := ⟨x⟩
  classical
  set inv : V → Wo := fun v => if hv : g v ∈ Wo then ⟨g v, hv⟩ else x with hinv
  have hinvv : ∀ v ∈ f '' Wo, (inv v : E) = g v := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : g (f z) ∈ Wo := by
      rw [h.left_inv z hz]
      exact hz
    change ((if hv : g (f z) ∈ Wo then (⟨g (f z), hv⟩ : Wo) else x : Wo) : E) = g (f z)
    rw [dite_eq_left h1]
  exact PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (M := Wo) (N := V) {
    toFun := fun z : Wo => f z
    invFun := inv
    source := univ
    target := f '' Wo
    map_source' := fun z _ => mem_image_of_mem _ z.2
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun z _ => by
      refine Subtype.ext ?_
      rw [hinvv _ (mem_image_of_mem _ z.2), h.left_inv _ z.2]
    right_inv' := fun v hv => by
      obtain ⟨z, hz, rfl⟩ := hv
      rw [hinvv _ (mem_image_of_mem _ hz), h.left_inv z hz]
    open_source := isOpen_univ
    open_target := h.isOpen_image
    contMDiffOn_toFun := by
      intro z _
      refine ContMDiffAt.contMDiffWithinAt ?_
      exact (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds z.2)).comp z
        contMDiff_subtype_val.contMDiffAt
    contMDiffOn_invFun := by
      intro v hv
      refine ContMDiffAt.contMDiffWithinAt ?_
      have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ g v :=
        h.contMDiffOn_inv.contMDiffAt (h.isOpen_image.mem_nhds hv)
      refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 (h1.congr_of_eventuallyEq ?_)
      filter_upwards [h.isOpen_image.mem_nhds hv] with w hw
      exact hinvv w hw } (mem_univ x)

theorem IsEmbeddedArc.comp_affine {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {δ : ℝ → X} (hδ : IsEmbeddedArc E δ) (a b : ℝ) (ha : a ≠ 0)
    (hmaps : MapsTo (fun x => a * x + b) (Icc (-1 : ℝ) 1) (Icc 0 1)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun x => δ (a * x + b)) ∧
      InjOn (fun x => δ (a * x + b)) (Icc (-1) 1) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun x => δ (a * x + b)) x ≠ 0 := by
  have haff : ContDiff ℝ ∞ fun x : ℝ => a * x + b :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  refine ⟨hδ.contMDiff.comp haff.contMDiff, fun x hx y hy h => ?_, fun x hx h => ?_⟩
  · have h1 := hδ.injOn (hmaps hx) (hmaps hy) h
    exact mul_left_cancel₀ ha (add_right_cancel h1)
  refine hδ.mfderiv_ne (a * x + b) (hmaps hx) ?_
  have h1 := mfderiv_comp x (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, E)) (g := δ)
    (f := fun x : ℝ => a * x + b) (hδ.contMDiff.mdifferentiableAt (by simp))
    (haff.contMDiff.mdifferentiableAt (by simp))
  have h2 : (show ℝ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => a * x + b) x)
      a⁻¹ = (1 : ℝ) := by
    have h3 : HasFDerivAt (fun x : ℝ => a * x + b) (a • ContinuousLinearMap.id ℝ ℝ) x :=
      ((hasFDerivAt_id x).const_mul a).add_const b
    rw [mfderiv_eq_fderiv, h3.fderiv]
    exact mul_inv_cancel₀ ha
  set L : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) δ (a * x + b) with hL
  have h4 : L 1 = 0 := by
    have h5 := DFunLike.congr_fun (h1.symm.trans h) a⁻¹
    change L ((show ℝ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => a * x + b) x)
      a⁻¹) = 0 at h5
    rwa [h2] at h5
  change L = 0
  exact ContinuousLinearMap.ext_ring (h4.trans (zero_apply _).symm)

theorem IsChartEmbedding.recentre {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {h : SheetModel n → X} {k : X → SheetModel n}
    {U : Set (SheetModel n)} (hc : IsChartEmbedding (EV := E) h k U)
    (hK : Icc (-1 : ℝ) 1 ×ˢ {0} ⊆ U) (x0 σ : ℝ) (hx : x0 = -1 ∧ σ = 1 ∨ x0 = 1 ∧ σ = -1) :
    ∃ (k' : X → SheetModel n) (U' : Set (SheetModel n)), (0 : SheetModel n) ∈ U' ∧
      IsChartEmbedding (EV := E) (fun Y => h (x0 + σ * Y.1, Y.2)) k' U' := by
  have hσ : σ * σ = 1 := by
    rcases hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  set φ : SheetModel n → SheetModel n := fun Y => (x0 + σ * Y.1, Y.2) with hφ
  set ψ : SheetModel n → SheetModel n := fun Z => (σ * (Z.1 - x0), Z.2) with hψ
  have hφs : ContDiff ℝ ∞ φ :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  have hψs : ContDiff ℝ ∞ ψ :=
    (contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk contDiff_snd
  have h1 : ∀ Z, φ (ψ Z) = Z := by
    intro Z
    refine Prod.ext ?_ rfl
    change x0 + σ * (σ * (Z.1 - x0)) = Z.1
    rw [← mul_assoc, hσ, one_mul, add_sub_cancel]
  have h2 : ∀ Y, ψ (φ Y) = Y := by
    intro Y
    refine Prod.ext ?_ rfl
    change σ * (x0 + σ * Y.1 - x0) = Y.1
    rw [add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
  refine ⟨ψ ∘ k, φ ⁻¹' U, ?_, hc.comp_diffeo hφs hψs h1 h2⟩
  refine hK ⟨?_, ?_⟩
  · change x0 + σ * 0 ∈ Icc (-1 : ℝ) 1
    rw [mul_zero, add_zero]
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
  · rfl

theorem exists_sheetData {EV V EM M EN N : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV]
    [FiniteDimensional ℝ EV] [TopologicalSpace V] [T2Space V] [ChartedSpace EV V]
    [IsManifold 𝓘(ℝ, EV) ∞ V]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace N]
    [T2Space N] [SecondCountableTopology N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]
    {i : M → V} {j : N → V} {γ : ℝ → M} {γ' : ℝ → N} {r s : ℕ}
    (hi : IsSmoothSheet EM EV i) (hj : IsSmoothSheet EN EV j)
    (htr : IsTransverse EM EN 𝓘(ℝ, EV) i j) (hdim : finrank ℝ EV = finrank ℝ EM + finrank ℝ EN)
    (hEM : finrank ℝ EM = r + 1) (hEN : finrank ℝ EN = s + 1)
    (hγ : IsEmbeddedArc EM γ) (hγ' : IsEmbeddedArc EN γ') (h01 : i (γ 0) = j (γ' 1))
    (h10 : i (γ 1) = j (γ' 0)) (hmiss : ∀ t ∈ Ioo (0 : ℝ) 1, i (γ t) ∉ range j)
    (hmiss' : ∀ t ∈ Ioo (0 : ℝ) 1, j (γ' t) ∉ range i) :
    ∃ D : SheetData (EV := EV) (EM := EM) (EN := EN) r s i j,
      (∀ x, D.tubeLeft (x, 0) = γ ((x + 1) / 2)) ∧ ∀ x, D.tubeRight (x, 0) = γ' ((1 - x) / 2) := by
  have mapsα : MapsTo (fun x : ℝ => 2⁻¹ * x + 2⁻¹) (Icc (-1 : ℝ) 1) (Icc 0 1) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have mapsβ : MapsTo (fun x : ℝ => -2⁻¹ * x + 2⁻¹) (Icc (-1 : ℝ) 1) (Icc 0 1) := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hα := hγ.comp_affine 2⁻¹ 2⁻¹ (by norm_num) mapsα
  have hβ := hγ'.comp_affine (-2⁻¹) 2⁻¹ (by norm_num) mapsβ
  obtain ⟨κ, g, W, hW, hKW, hκ⟩ := exists_arcTube hα.1 hα.2.1 hα.2.2 hEM
  obtain ⟨κ', g', W', hW', hKW', hκ'⟩ := exists_arcTube hβ.1 hβ.2.1 hβ.2.2 hEN
  have hκv : ∀ x, κ (x, 0) = γ ((x + 1) / 2) := by
    intro x
    rw [hκ]
    congr 1
    ring
  have hκ'v : ∀ x, κ' (x, 0) = γ' ((1 - x) / 2) := by
    intro x
    rw [hκ']
    congr 1
    ring
  have hdimF : finrank ℝ (SheetModel r × SheetModel s) = finrank ℝ EV := by
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin, hdim, hEM, hEN]
    ring
  have trans : ∀ (m : M) (n : N), i m = j n → ∀ (u : EM) (v : EN),
      (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) i m) u +
        (show EN →L[ℝ] EV from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j n) v = 0 → u = 0 ∧ v = 0 := by
    intro m n hmn u v h
    have hs := htr m n hmn
    have hinj : Injective (crossingDerivative EM EN 𝓘(ℝ, EV) i j m n) := by
      have h1 : finrank ℝ (EM × EN) = finrank ℝ EV := by
        rw [finrank_prod, hdim]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h1
        (f := (crossingDerivative EM EN 𝓘(ℝ, EV) i j m n : EM × EN →ₗ[ℝ] EV))).mpr hs
    have h2 : crossingDerivative EM EN 𝓘(ℝ, EV) i j m n (u, v) =
        crossingDerivative EM EN 𝓘(ℝ, EV) i j m n 0 := by
      rw [map_zero]
      exact h
    have h3 := hinj h2
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  have corner : ∀ (x0 σ : ℝ), (x0 = -1 ∧ σ = 1 ∨ x0 = 1 ∧ σ = -1) →
      i (κ (x0, 0)) = j (κ' (x0, 0)) →
      ∃ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
        (Wc : Set (SheetModel r × SheetModel s)), IsCornerChart (EV := EV) i j
          (fun X => κ (x0 + σ * X.1, X.2)) (fun Y => κ' (x0 + σ * Y.1, Y.2)) h k Wc := by
    intro x0 σ hx hm
    obtain ⟨a', A', h0A, hA⟩ := hW.recentre hKW x0 σ hx
    obtain ⟨b', B', h0B, hB⟩ := hW'.recentre hKW' x0 σ hx
    have ha0 : κ (x0 + σ * (0 : SheetModel r).1, (0 : SheetModel r).2) = κ (x0, 0) := by
      change κ (x0 + σ * 0, 0) = κ (x0, 0)
      rw [mul_zero, add_zero]
    have hb0 : κ' (x0 + σ * (0 : SheetModel s).1, (0 : SheetModel s).2) = κ' (x0, 0) := by
      change κ' (x0 + σ * 0, 0) = κ' (x0, 0)
      rw [mul_zero, add_zero]
    obtain ⟨h, k, Wc, hc, -⟩ := exists_cornerChart hi.contMDiff hi.isEmbedding hj.contMDiff
      hj.isEmbedding hA h0A hB h0B (by rw [ha0, hb0]; exact hm) hdimF
      (trans _ _ (by rw [ha0, hb0]; exact hm))
    exact ⟨h, k, Wc, hc⟩
  have h1I : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  obtain ⟨hm, km, Wm, cm⟩ := corner (-1) 1 (Or.inl ⟨rfl, rfl⟩) (by
    rw [hκv, hκ'v]
    norm_num
    exact h01)
  obtain ⟨hp, kp, Wp, cp⟩ := corner 1 (-1) (Or.inr ⟨rfl, rfl⟩) (by
    rw [hκv, hκ'v]
    norm_num
    exact h10)
  simp only [one_mul] at cm
  simp only [neg_one_mul, ← sub_eq_add_neg] at cp
  refine ⟨{
    contMDiff_left := hi.contMDiff
    contMDiff_right := hj.contMDiff
    embedding_left := hi.isEmbedding
    embedding_right := hj.isEmbedding
    immersion_left := hi.injective_mfderiv
    immersion_right := hj.injective_mfderiv
    dim_eq := by rw [hdim, hEM, hEN]
    tubeLeft := κ
    tubeLeftInv := g
    domainLeft := W
    isChartEmbedding_left := hW
    core_left := hKW
    tubeRight := κ'
    tubeRightInv := g'
    domainRight := W'
    isChartEmbedding_right := hW'
    core_right := hKW'
    miss_left := fun x hx => by
      rw [hκv]
      exact hmiss _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    miss_right := fun x hx => by
      rw [hκ'v]
      exact hmiss' _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    cornerNeg := hm
    cornerNegInv := km
    cornerNegDomain := Wm
    isCornerChart_neg := cm
    cornerPos := hp
    cornerPosInv := kp
    cornerPosDomain := Wp
    isCornerChart_pos := cp }, hκv, hκ'v⟩

end Novikov.SmoothCobordism.Whitney
