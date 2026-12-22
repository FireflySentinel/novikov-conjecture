module

public import Novikov.SmoothCobordism.Whitney.NormalTube
public import Novikov.SmoothCobordism.Whitney.CornerChart
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

abbrev SheetModel (r : ℕ) := ℝ × EuclideanSpace ℝ (Fin r)

def innerForm (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : F →L[ℝ] F →L[ℝ] ℝ :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := F)).toContinuousLinearMap

def sheetForm (r : ℕ) : SheetModel r →L[ℝ] SheetModel r →L[ℝ] ℝ :=
  (innerForm ℝ).bilinearComp (ContinuousLinearMap.fst ℝ _ _) (ContinuousLinearMap.fst ℝ _ _) +
    (innerForm (EuclideanSpace ℝ (Fin r))).bilinearComp (ContinuousLinearMap.snd ℝ _ _)
      (ContinuousLinearMap.snd ℝ _ _)

theorem sheetForm_apply (r : ℕ) (a b : SheetModel r) :
    sheetForm r a b = b.1 * a.1 + ⟪a.2, b.2⟫ :=
  rfl

theorem isInnerForm_sheetForm (r : ℕ) : IsInnerForm (sheetForm r) := by
  refine ⟨fun a b => ?_, fun a ha => ?_⟩
  · rw [sheetForm_apply, sheetForm_apply, real_inner_comm, mul_comm]
  · rw [sheetForm_apply, real_inner_self_eq_norm_sq]
    by_cases h1 : a.1 = 0
    · have h2 : a.2 ≠ 0 := fun h => ha (Prod.ext h1 h)
      rw [h1, mul_zero, zero_add]
      exact pow_pos (norm_pos_iff.mpr h2) 2
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h1) (sq_nonneg _)

def cornerForm (r s : ℕ) :
    (SheetModel r × SheetModel s) →L[ℝ] (SheetModel r × SheetModel s) →L[ℝ] ℝ :=
  (sheetForm r).bilinearComp (ContinuousLinearMap.fst ℝ _ _) (ContinuousLinearMap.fst ℝ _ _) +
    (sheetForm s).bilinearComp (ContinuousLinearMap.snd ℝ _ _) (ContinuousLinearMap.snd ℝ _ _)

theorem cornerForm_apply (r s : ℕ) (a b : SheetModel r × SheetModel s) :
    cornerForm r s a b = sheetForm r a.1 b.1 + sheetForm s a.2 b.2 :=
  rfl

theorem isInnerForm_cornerForm (r s : ℕ) : IsInnerForm (cornerForm r s) := by
  refine ⟨fun a b => ?_, fun a ha => ?_⟩
  · rw [cornerForm_apply, cornerForm_apply, (isInnerForm_sheetForm r).symm,
      (isInnerForm_sheetForm s).symm a.2]
  · rw [cornerForm_apply]
    have hr : ∀ x : SheetModel r, 0 ≤ sheetForm r x x := by
      intro x
      by_cases h : x = 0
      · rw [h, map_zero]
      · exact ((isInnerForm_sheetForm r).pos x h).le
    have hs : ∀ x : SheetModel s, 0 ≤ sheetForm s x x := by
      intro x
      by_cases h : x = 0
      · rw [h, map_zero]
      · exact ((isInnerForm_sheetForm s).pos x h).le
    by_cases h1 : a.1 = 0
    · have h2 : a.2 ≠ 0 := fun h => ha (Prod.ext h1 h)
      exact add_pos_of_nonneg_of_pos (hr _) ((isInnerForm_sheetForm s).pos _ h2)
    · exact add_pos_of_pos_of_nonneg ((isInnerForm_sheetForm r).pos _ h1) (hs _)

theorem exists_segmentClamp {r : ℕ} {U : Set (SheetModel r)} (hU : IsOpen U)
    (hK : Icc (-1 : ℝ) 1 ×ˢ {0} ⊆ U) :
    ∃ (c : SheetModel r → SheetModel r) (O : Set (SheetModel r)), ContDiff ℝ ∞ c ∧
      (∀ z, c z ∈ U) ∧ IsOpen O ∧ StarConvex ℝ 0 O ∧ Icc (-1 : ℝ) 1 ×ˢ {0} ⊆ O ∧
      (∀ z ∈ O, c z = z) ∧ O ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open
    hU hK
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := half_pos hε
  obtain ⟨c1, hc1, hc1id, hc1r⟩ := exists_smooth_clamp hδ0
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin r)) := ⟨δ, 2 * δ, hδ0, by linarith⟩
  set c : SheetModel r → SheetModel r := fun z => (c1 z.1, β z.2 • z.2) with hc
  have hcU : ∀ z, c z ∈ U := by
    intro z
    refine hsub (mem_cthickening_of_dist_le (c z) (max (-1) (min (c1 z.1) 1), 0) ε _
      ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩, rfl⟩ ?_)
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · have h := hc1r z.1
      change dist (c1 z.1) (max (-1) (min (c1 z.1) 1)) ≤ ε
      rw [Real.dist_eq, abs_le]
      rcases le_total (c1 z.1) (-1) with h1 | h1
      · rw [min_eq_left (h1.trans (by norm_num)), max_eq_left h1]
        exact ⟨by linarith [h.1], by linarith⟩
      rcases le_total (c1 z.1) 1 with h2 | h2
      · rw [min_eq_left h2, max_eq_right h1, sub_self]
        exact ⟨neg_nonpos.mpr hε.le, hε.le⟩
      · rw [min_eq_right h2, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
        exact ⟨by linarith, by linarith [h.2]⟩
    · change dist (β z.2 • z.2) 0 ≤ ε
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg β.nonneg]
      by_cases h : β z.2 = 0
      · rw [h, zero_mul]
        exact hε.le
      · have hm : z.2 ∈ support β := h
        rw [β.support_eq, mem_ball_zero_iff] at hm
        refine (mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans (hm.le.trans ?_)
        change 2 * δ ≤ ε
        linarith
  set O : Set (SheetModel r) := Ioo (-1 - δ) (1 + δ) ×ˢ ball 0 δ with hO
  have hcid : ∀ z ∈ O, c z = z := by
    rintro ⟨x, w⟩ ⟨hx, hw⟩
    have h1 : c1 x = x := hc1id x (Ioo_subset_Icc_self hx)
    have h2 : β w = 1 := β.one_of_mem_closedBall (ball_subset_closedBall hw)
    change (c1 x, β w • w) = (x, w)
    rw [h1, h2, one_smul]
  refine ⟨c, O, ?_, hcU, isOpen_Ioo.prod isOpen_ball, ?_, ?_, hcid, fun z hz => ?_⟩
  · exact (hc1.comp contDiff_fst).prodMk ((β.contDiff.comp contDiff_snd).smul contDiff_snd)
  · exact ((convex_Ioo _ _).prod (convex_ball _ _)).starConvex
      ⟨show (0 : ℝ) ∈ Ioo (-1 - δ) (1 + δ) from ⟨by linarith, by linarith⟩, mem_ball_self hδ0⟩
  · rintro ⟨x, w⟩ ⟨hx, hw⟩
    obtain rfl : w = 0 := hw
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, mem_ball_self hδ0⟩
  · rw [← hcid z hz]
    exact hcU z

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem IsChartEmbedding.comp_diffeo {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : E → V} {g : V → E} {W : Set E}
    (h : IsChartEmbedding (EV := EV) f g W) {φ : E' → E} {ψ : E → E'}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hφψ : ∀ x, φ (ψ x) = x)
    (hψφ : ∀ x, ψ (φ x) = x) :
    IsChartEmbedding (EV := EV) (f ∘ φ) (ψ ∘ g) (φ ⁻¹' W) := by
  have himage : (f ∘ φ) '' (φ ⁻¹' W) = f '' W := by
    rw [image_comp, image_preimage_eq W (LeftInverse.surjective hφψ)]
  refine ⟨h.isOpen.preimage hφ.continuous, himage ▸ h.isOpen_image,
    h.contMDiffOn.comp hφ.contMDiff.contMDiffOn fun _ hz => hz, ?_, fun z hz => ?_⟩
  · rw [himage]
    exact hψ.contMDiff.comp_contMDiffOn h.contMDiffOn_inv
  · change ψ (g (f (φ z))) = z
    rw [h.left_inv _ hz, hψφ]

omit [FiniteDimensional ℝ EV] in
theorem exists_symmetric_cutoff [T2Space V] [SecondCountableTopology V] [FiniteDimensional ℝ EV]
    {S : Set V} (hS : IsOpen S) {T : V → V} (hT : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EV) ∞ T S)
    (hTS : MapsTo T S S) (hTT : ∀ x ∈ S, T (T x) = x) {K : Set V} (hK : IsCompact K)
    (hKS : K ⊆ S) (hTK : ∀ x ∈ K, T x = x) {G : Set V} (hG : IsOpen G) (hKG : K ⊆ G) :
    ∃ χ : V → ℝ, ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      tsupport χ ⊆ S ∩ G ∧ ∃ O : Set V, IsOpen O ∧ K ⊆ O ∧ O ⊆ S ∩ G ∧ MapsTo T O O ∧
        ∀ x ∈ O, χ x = 1 := by
  classical
  have : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace EV V
  have : SigmaCompactSpace V := inferInstance
  obtain ⟨L, hL, hKL, hLS⟩ := exists_compact_between hK (hS.inter hG) (subset_inter hKS hKG)
  obtain ⟨f, hf1, hf0, hf01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, EV)
    (n := ⊤) hK.isClosed hKL
  have hfsupp : tsupport f ⊆ L :=
    closure_minimal (fun x hx => by_contra fun h => hx (hf0 x h)) hL.isClosed
  set χ : V → ℝ := fun x => if x ∈ S then f x * f (T x) else 0 with hχ
  have hsupp : support χ ⊆ L := by
    intro x hx
    by_contra h
    apply hx
    simp only [hχ]
    split_ifs
    · rw [hf0 x h, zero_mul]
    · rfl
  have ht : tsupport χ ⊆ L := closure_minimal hsupp hL.isClosed
  have h1 : IsOpen {x | ∀ᶠ y in 𝓝 x, f y = 1} := isOpen_setOfPred_eventually_nhds
  have hKO : K ⊆ {x | ∀ᶠ y in 𝓝 x, f y = 1} := fun x hx => hf1.filter_mono (nhds_le_nhdsSet hx)
  set O₀ : Set V := {x | ∀ᶠ y in 𝓝 x, f y = 1} ∩ (S ∩ G) with hO₀
  have hO₀o : IsOpen O₀ := h1.inter (hS.inter hG)
  set O : Set V := O₀ ∩ (S ∩ T ⁻¹' O₀) with hO
  have hOo : IsOpen O := hO₀o.inter (hT.continuousOn.isOpen_inter_preimage hS hO₀o)
  refine ⟨χ, fun x => ?_, fun x => ?_, ht.trans hLS, O, hOo, fun x hx => ?_, fun x hx => hx.1.2,
    fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ S
    · have h2 : ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ) ∞ (fun y => f y * f (T y)) x :=
        f.contMDiff.contMDiffAt.mul
          (f.contMDiff.contMDiffAt.comp x (hT.contMDiffAt (hS.mem_nhds hx)))
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hS.mem_nhds hx] with y hy
      simp only [hχ, ite_eq_left hy]
    · have hx' : x ∉ tsupport χ := fun h => hx (hLS (ht h)).1
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx'] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
  · simp only [hχ]
    split_ifs
    · exact ⟨mul_nonneg (hf01 _).1 (hf01 _).1,
        (mul_le_of_le_one_left (hf01 _).1 (hf01 _).2).trans (hf01 _).2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · have hxO₀ : x ∈ O₀ := ⟨hKO hx, hKS hx, hKG hx⟩
    refine ⟨hxO₀, hKS hx, ?_⟩
    rw [mem_preimage, hTK x hx]
    exact hxO₀
  · refine ⟨hx.2.2, hTS hx.2.1, ?_⟩
    rw [mem_preimage, hTT x hx.2.1]
    exact hx.1
  · simp only [hχ, ite_eq_left hx.2.1]
    rw [hx.1.1.self_of_nhds, hx.2.2.1.self_of_nhds, one_mul]

namespace Ambient

variable (A : Ambient EV V)

local notation "RN" => EuclideanSpace ℝ (Fin A.N)

theorem lift_mfderiv (x : V) (v : EV) :
    A.lift x ((show EV →L[ℝ] RN from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, RN) A.e x) v) = v := by
  have hy : chartAt EV x x ∈ (chartAt EV x).target := mem_chart_target EV x
  have h : (show EV →L[ℝ] RN from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, RN) A.e x) =
      A.diff x (chartAt EV x x) := by
    have hm : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, RN) A.e x :=
      A.contMDiff.mdifferentiableAt (by simp)
    change (show EV →L[ℝ] RN from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, RN) A.e x) =
      fderiv ℝ (A.e ∘ (chartAt EV x).symm) (chartAt EV x x)
    rw [hm.mfderiv, show writtenInExtChartAt 𝓘(ℝ, EV) 𝓘(ℝ, RN) x A.e =
      A.e ∘ (chartAt EV x).symm from rfl]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  rw [lift, h, A.coleft_diff hy]

theorem lift_of_eventually_fixed {EM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace M] [ChartedSpace EM M] {i : M → V}
    (hi : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ i) {T : V → V} {m : M}
    (hT : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) T (i m)) (hfix : ∀ᶠ n in 𝓝 m, T (i n) = i n)
    (u : EM) :
    fderiv ℝ (chartAt EV (i m) ∘ T ∘ (chartAt EV (i m)).symm) (chartAt EV (i m) (i m))
      (A.lift (i m) ((show EM →L[ℝ] RN from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, RN) (A.e ∘ i) m) u)) =
      A.lift (i m) ((show EM →L[ℝ] RN from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, RN) (A.e ∘ i) m) u) := by
  have him : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, EV) i m := hi.mdifferentiableAt (by simp)
  have hc := mfderiv_comp (I := 𝓘(ℝ, EM)) (I' := 𝓘(ℝ, EV)) (I'' := 𝓘(ℝ, RN)) m (g := A.e) (f := i)
    (A.contMDiff.mdifferentiableAt (by simp)) him
  set v : EV := (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) i m) u with hv
  have h1 : (show EM →L[ℝ] RN from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, RN) (A.e ∘ i) m) u =
      (show EV →L[ℝ] RN from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, RN) A.e (i m)) v :=
    DFunLike.congr_fun hc u
  rw [h1, A.lift_mfderiv]
  have hTm : T (i m) = i m := hfix.self_of_nhds
  have h2 := HasMFDerivAt.comp m (g := T) (f := i) hT.hasMFDerivAt him.hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, EM) 𝓘(ℝ, EV) (T ∘ i) m (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) i m) :=
    him.hasMFDerivAt.congr_of_eventuallyEq hfix
  have h4 : (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) T (i m)) v = v :=
    DFunLike.congr_fun (hasMFDerivAt_unique h2 h3) u
  have h5 : (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) T (i m)) =
      fderiv ℝ (chartAt EV (i m) ∘ T ∘ (chartAt EV (i m)).symm) (chartAt EV (i m) (i m)) := by
    rw [hT.mfderiv, show writtenInExtChartAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (i m) T =
      chartAt EV (T (i m)) ∘ T ∘ (chartAt EV (i m)).symm from rfl, hTm]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  rw [← h5]
  exact h4

theorem isIsometryOn_of_agree {B₁ B₂ : V → RN →L[ℝ] RN →L[ℝ] ℝ} (hB₁ : A.IsForm B₁)
    (hB₂ : A.IsForm B₂) {T : V → V} {O O' : Set V} (hT : IsIsometryOn (A.formMetric hB₁) T O)
    (hO' : IsOpen O') (hsub : O' ⊆ O) (hinv : MapsTo T O' O')
    (hag : ∀ x ∈ O', ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x, B₂ x a b = B₁ x a b) :
    IsIsometryOn (A.formMetric hB₂) T O' := by
  have hmono : ∀ c c' : V, (chartAt EV c).target ∩
      (chartAt EV c).symm ⁻¹' (O' ∩ T ⁻¹' (chartAt EV c').source) ⊆ (chartAt EV c).target ∩
      (chartAt EV c).symm ⁻¹' (O ∩ T ⁻¹' (chartAt EV c').source) := fun _ _ y hy =>
    ⟨hy.1, hsub hy.2.1, hy.2.2⟩
  refine ⟨hO', hT.continuousOn.mono hsub, fun c c' => (hT.contDiffOn c c').mono (hmono c c'),
    fun c c' y hy a b => ?_⟩
  have h := hT.pull c c' y (hmono c c' hy) a b
  set x := (chartAt EV c).symm y with hx
  have hTx : T x ∈ (chartAt EV c').source := hy.2.2
  set y' := chartAt EV c' (T x) with hy'
  have hy't : y' ∈ (chartAt EV c').target := (chartAt EV c').map_source hTx
  have hy'x : (chartAt EV c').symm y' = T x := (chartAt EV c').left_inv hTx
  have hmem : ∀ v, A.diff c y v ∈ A.tangent x := fun v => by
    rw [hx, ← A.range_diff hy.1]
    exact ⟨v, rfl⟩
  have hmem' : ∀ v, A.diff c' y' v ∈ A.tangent (T x) := fun v => by
    rw [← hy'x, ← A.range_diff hy't]
    exact ⟨v, rfl⟩
  change B₂ x (A.diff c y a) (A.diff c y b) =
    B₂ ((chartAt EV c').symm y') (A.diff c' y' _) (A.diff c' y' _)
  change B₁ x (A.diff c y a) (A.diff c y b) =
    B₁ ((chartAt EV c').symm y') (A.diff c' y' _) (A.diff c' y' _) at h
  rw [hy'x] at h ⊢
  rw [hag x hy.2.1 _ (hmem a) _ (hmem b), hag (T x) (hinv hy.2.1) _ (hmem' _) _ (hmem' _)]
  exact h

end Ambient

end Novikov.SmoothCobordism.Whitney
