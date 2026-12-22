module

public import Novikov.SmoothCobordism.Whitney.TotallyGeodesic

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  {EM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  {EN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]

structure SheetData (r s : ℕ) (i : M → V) (j : N → V) where
  contMDiff_left : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ i
  contMDiff_right : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, EV) ∞ j
  embedding_left : IsEmbedding i
  embedding_right : IsEmbedding j
  immersion_left : ∀ m, Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) i m)
  immersion_right : ∀ n, Injective (mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j n)
  dim_eq : finrank ℝ EV = (r + 1) + (s + 1)
  tubeLeft : SheetModel r → M
  tubeLeftInv : M → SheetModel r
  domainLeft : Set (SheetModel r)
  isChartEmbedding_left : IsChartEmbedding (EV := EM) tubeLeft tubeLeftInv domainLeft
  core_left : Icc (-1 : ℝ) 1 ×ˢ {0} ⊆ domainLeft
  tubeRight : SheetModel s → N
  tubeRightInv : N → SheetModel s
  domainRight : Set (SheetModel s)
  isChartEmbedding_right : IsChartEmbedding (EV := EN) tubeRight tubeRightInv domainRight
  core_right : Icc (-1 : ℝ) 1 ×ˢ {0} ⊆ domainRight
  miss_left : ∀ x ∈ Ioo (-1 : ℝ) 1, i (tubeLeft (x, 0)) ∉ range j
  miss_right : ∀ x ∈ Ioo (-1 : ℝ) 1, j (tubeRight (x, 0)) ∉ range i
  cornerNeg : SheetModel r × SheetModel s → V
  cornerNegInv : V → SheetModel r × SheetModel s
  cornerNegDomain : Set (SheetModel r × SheetModel s)
  isCornerChart_neg : IsCornerChart (EV := EV) i j (fun X => tubeLeft (-1 + X.1, X.2))
    (fun Y => tubeRight (-1 + Y.1, Y.2)) cornerNeg cornerNegInv cornerNegDomain
  cornerPos : SheetModel r × SheetModel s → V
  cornerPosInv : V → SheetModel r × SheetModel s
  cornerPosDomain : Set (SheetModel r × SheetModel s)
  isCornerChart_pos : IsCornerChart (EV := EV) i j (fun X => tubeLeft (1 - X.1, X.2))
    (fun Y => tubeRight (1 - Y.1, Y.2)) cornerPos cornerPosInv cornerPosDomain

def negFirst (r : ℕ) : SheetModel r ≃L[ℝ] SheetModel r :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ _)

theorem sheetForm_neg_snd {r s : ℕ} (v w : SheetModel r × SheetModel s) :
    cornerForm r s (v.1, -v.2) (w.1, -w.2) = cornerForm r s v w := by
  rw [cornerForm_apply, cornerForm_apply]
  dsimp only
  rw [map_neg, map_neg, neg_apply, neg_neg]

theorem sheetForm_neg_fst {r s : ℕ} (v w : SheetModel r × SheetModel s) :
    cornerForm r s (-v.1, v.2) (-w.1, w.2) = cornerForm r s v w := by
  rw [cornerForm_apply, cornerForm_apply]
  dsimp only
  rw [map_neg, map_neg, neg_apply, neg_neg]

namespace SheetData

variable {r s : ℕ} {i : M → V} {j : N → V} (D : SheetData (EV := EV) (EM := EM) (EN := EN) r s i j)

def pointLeft (x : ℝ) : V := i (D.tubeLeft (x, 0))

def pointRight (x : ℝ) : V := j (D.tubeRight (x, 0))

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] [FiniteDimensional ℝ EN] [IsManifold 𝓘(ℝ, EN) ∞ N] in
theorem cornerNeg_zero : D.cornerNeg 0 = D.pointLeft (-1) ∧ D.cornerNeg 0 = D.pointRight (-1) := by
  have h := D.isCornerChart_neg
  constructor
  · have h1 := h.apply_left 0 h.zero_mem
    refine h1.trans ?_
    change i (D.tubeLeft (-1 + 0, 0)) = _
    rw [add_zero]
    rfl
  · have h1 := h.apply_right 0 h.zero_mem
    refine h1.trans ?_
    change j (D.tubeRight (-1 + 0, 0)) = _
    rw [add_zero]
    rfl

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] [FiniteDimensional ℝ EN] [IsManifold 𝓘(ℝ, EN) ∞ N] in
theorem cornerPos_zero : D.cornerPos 0 = D.pointLeft 1 ∧ D.cornerPos 0 = D.pointRight 1 := by
  have h := D.isCornerChart_pos
  constructor
  · have h1 := h.apply_left 0 h.zero_mem
    refine h1.trans ?_
    change i (D.tubeLeft (1 - 0, 0)) = _
    rw [sub_zero]
    rfl
  · have h1 := h.apply_right 0 h.zero_mem
    refine h1.trans ?_
    change j (D.tubeRight (1 - 0, 0)) = _
    rw [sub_zero]
    rfl

theorem exists_metric [T2Space V] [SecondCountableTopology V] (A : Ambient EV V) :
    ∃ (B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ)
      (hB : A.IsForm B) (δ : ℝ), 0 < δ ∧ ball 0 δ ⊆ D.cornerNegDomain ∧
      ball 0 δ ⊆ D.cornerPosDomain ∧
      (∀ x ∈ D.cornerNeg '' ball 0 δ, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
        B x a b = A.pullForm (cornerForm r s) D.cornerNegInv x a b) ∧
      (∀ x ∈ D.cornerPos '' ball 0 δ, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
        B x a b = A.pullForm (cornerForm r s) D.cornerPosInv x a b) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ p in 𝓝 ((D.pointLeft t, 0) : V × EuclideanSpace ℝ (Fin A.N)),
        ∀ m u, i m = p.1 →
          (show EM →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
            mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ i) m) u = p.2 →
          A.expA (A.formMetric hB) p.1 p.2 ∈ range i) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ p in 𝓝 ((D.pointRight t, 0) : V × EuclideanSpace ℝ (Fin A.N)),
        ∀ n u, j n = p.1 →
          (show EN →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
            mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ j) n) u = p.2 →
          A.expA (A.formMetric hB) p.1 p.2 ∈ range j := by
  have hm := D.isCornerChart_neg
  have hp := D.isCornerChart_pos
  have h1I : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h2I : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hcoreL : ∀ t ∈ Icc (-1 : ℝ) 1, (t, (0 : EuclideanSpace ℝ (Fin r))) ∈ D.domainLeft :=
    fun t ht => D.core_left ⟨ht, rfl⟩
  have hcoreR : ∀ t ∈ Icc (-1 : ℝ) 1, (t, (0 : EuclideanSpace ℝ (Fin s))) ∈ D.domainRight :=
    fun t ht => D.core_right ⟨ht, rfl⟩
  have hne : D.cornerNeg 0 ≠ D.cornerPos 0 := by
    rw [D.cornerNeg_zero.1, D.cornerPos_zero.1]
    intro h
    have h1 := D.isChartEmbedding_left.injOn (hcoreL _ h1I) (hcoreL _ h2I)
      (D.embedding_left.injective h)
    have h2 : (-1 : ℝ) = 1 := congrArg Prod.fst h1
    norm_num at h2
  have hdimF : finrank ℝ (SheetModel r × SheetModel s) = finrank ℝ EV := by
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin, D.dim_eq]
    ring
  have hβ := isInnerForm_cornerForm r s
  obtain ⟨B₀, δ₀, hB₀, hδ₀, hWm, hWp, -, hfm, hfp⟩ := A.exists_form_of_charts hβ
    hm.isChartEmbedding hp.isChartEmbedding hm.zero_mem hp.zero_mem hne
  set Um : Set V := D.cornerNeg '' ball 0 δ₀ with hUm
  set Up : Set V := D.cornerPos '' ball 0 δ₀ with hUp
  have hUmo : IsOpen Um := hm.isChartEmbedding.isOpen_image_of_subset isOpen_ball hWm
  have hUpo : IsOpen Up := hp.isChartEmbedding.isOpen_image_of_subset isOpen_ball hWp
  have h0m : D.cornerNeg 0 ∈ Um := mem_image_of_mem _ (mem_ball_self hδ₀)
  have h0p : D.cornerPos 0 ∈ Up := mem_image_of_mem _ (mem_ball_self hδ₀)
  have hflm : ∀ x ∈ Um, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
      B₀ x a b = A.pullForm (cornerForm r s) D.cornerNegInv x a b := fun x hx a _ b _ => by
    rw [hfm x hx]
  have hflp : ∀ x ∈ Up, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
      B₀ x a b = A.pullForm (cornerForm r s) D.cornerPosInv x a b := fun x hx a _ b _ => by
    rw [hfp x hx]
  have hdimL : finrank ℝ EV = finrank ℝ (SheetModel r) + (s + 1) := by
    rw [D.dim_eq]
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
    ring
  have hdimR : finrank ℝ EV = finrank ℝ (SheetModel s) + (r + 1) := by
    rw [D.dim_eq]
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
    ring
  obtain ⟨Θ⟩ := A.exists_sheetTube (EM := EM) (s := s) D.contMDiff_left D.immersion_left
    D.embedding_left.injective D.isChartEmbedding_left D.core_left hdimL hB₀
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
  have hdomm : (((-1, 0) : SheetModel r), (0 : EuclideanSpace ℝ (Fin (s + 1)))) ∈ Θ.domain :=
    Θ.core_subset ⟨⟨h1I, rfl⟩, rfl⟩
  have hdomp : (((1, 0) : SheetModel r), (0 : EuclideanSpace ℝ (Fin (s + 1)))) ∈ Θ.domain :=
    Θ.core_subset ⟨⟨h2I, rfl⟩, rfl⟩
  have hsdim : finrank ℝ (SheetModel s) = s + 1 := by
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
    ring
  have hrdim : finrank ℝ (SheetModel r) = r + 1 := by
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
    ring
  have hflipm := Θ.eventually_flip_flat (isInnerForm_sheetForm r) (isInnerForm_sheetForm s)
    hm.isChartEmbedding hdimF hsdim hm.zero_mem hUmo (image_mono hWm) h0m hflm
    (ContinuousLinearEquiv.refl ℝ _) hdomm hsheetm
  have hflipp := Θ.eventually_flip_flat (isInnerForm_sheetForm r) (isInnerForm_sheetForm s)
    hp.isChartEmbedding hdimF hsdim hp.zero_mem hUpo (image_mono hWp) h0p hflp
    (negFirst r) hdomp hsheetp
  set C₁ : Set V := D.pointLeft '' Icc (-1) 1 with hC₁
  have hC₁c : IsCompact C₁ := by
    refine isCompact_Icc.image_of_continuousOn ?_
    refine D.contMDiff_left.continuous.comp_continuousOn
      (D.isChartEmbedding_left.contMDiffOn.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun t ht => hcoreL t ht)
  set C₂ : Set V := D.pointRight '' Icc (-1) 1 with hC₂
  have hC₂c : IsCompact C₂ := by
    refine isCompact_Icc.image_of_continuousOn ?_
    refine D.contMDiff_right.continuous.comp_continuousOn
      (D.isChartEmbedding_right.contMDiffOn.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun t ht => hcoreR t ht)
  have hC₁S : C₁ ⊆ Θ.source := by
    rintro _ ⟨t, ht, rfl⟩
    have h := Θ.core_subset (show ((t, 0), (0 : EuclideanSpace ℝ (Fin (s + 1)))) ∈
      (Icc (-1 : ℝ) 1 ×ˢ {0}) ×ˢ {0} from ⟨⟨ht, rfl⟩, rfl⟩)
    exact ⟨_, h, Θ.tube_zero _ _ h⟩
  have hC₁T : ∀ x ∈ C₁, Θ.flip x = x := by
    rintro _ ⟨t, ht, rfl⟩
    exact Θ.flip_core (Θ.core_subset (show ((t, 0), (0 : EuclideanSpace ℝ (Fin (s + 1)))) ∈
      (Icc (-1 : ℝ) 1 ×ˢ {0}) ×ˢ {0} from ⟨⟨ht, rfl⟩, rfl⟩))
  obtain ⟨χ, hχ, hχ01, hχS, O₁, hO₁, hCO₁, hO₁S, hTO₁, hχ1⟩ := exists_symmetric_cutoff (EV := EV)
    Θ.isOpen_source Θ.contMDiffOn_flip Θ.mapsTo_flip (fun x hx => Θ.flip_flip hx) hC₁c hC₁S hC₁T
    isOpen_univ (subset_univ _)
  set B₁ := A.averageForm B₀ Θ.flip χ with hB₁def
  have hB₁ : A.IsForm B₁ := A.isForm_averageForm hB₀ Θ.isOpen_source Θ.contMDiffOn_flip
    Θ.mapsTo_flip (fun x hx => Θ.flip_flip hx) hχ hχ01 (hχS.trans inter_subset_left)
  have hiso₁ : IsIsometryOn (A.formMetric hB₁) Θ.flip O₁ :=
    A.isIsometryOn_averageForm hB₁ Θ.isOpen_source Θ.contMDiffOn_flip (fun x hx => Θ.flip_flip hx)
      hO₁ (fun x hx => (hO₁S hx).1) hTO₁ hχ1
  have hflatavg : ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
      (W : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k W → (0 : _) ∈ W →
      ∀ U : Set V, IsOpen U → h 0 ∈ U →
      (∀ x ∈ U, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
        B₀ x a b = A.pullForm (cornerForm r s) k x a b) →
      (∀ᶠ p in 𝓝 0, h p ∈ Θ.source ∧ Θ.flip (h p) = h (p.1, -p.2)) →
      ∀ᶠ p in 𝓝 0, ∀ a ∈ A.tangent (h p), ∀ b ∈ A.tangent (h p),
        B₁ (h p) a b = B₀ (h p) a b := by
    intro h k W hc h0W U hU h0U hfl hflip
    set R : (SheetModel r × SheetModel s) →L[ℝ] SheetModel r × SheetModel s :=
      (ContinuousLinearMap.fst ℝ _ _).prod (-(ContinuousLinearMap.snd ℝ _ _)) with hR
    have hRa : ∀ p, R p = (p.1, -p.2) := fun _ => rfl
    have hR0 : Tendsto R (𝓝 0) (𝓝 0) := by
      have := R.continuous.tendsto 0
      rwa [map_zero] at this
    have hhc : ContinuousAt h 0 := hc.contMDiffOn.continuousOn.continuousAt (hc.isOpen.mem_nhds h0W)
    have hev : ∀ᶠ p in 𝓝 0, p ∈ W ∧ h p ∈ U := by
      refine Filter.inter_mem (hc.isOpen.mem_nhds h0W) ?_
      exact hhc.preimage_mem_nhds (hU.mem_nhds h0U)
    filter_upwards [hev, hR0.eventually hev, hflip.eventually_nhds] with p hp' hRp hf a ha b hb
    have h1 := hf.self_of_nhds
    have h2 : A.reflectForm B₀ Θ.flip (h p) a b = B₀ (h p) a b := by
      refine A.reflectForm_flat hc hdimF hfl (R := R) (fun v w => ?_) hp'.1 hRp.1 hp'.2 hRp.2
        (hf.mono fun z hz => hz.2) ?_ ha hb
      · rw [hRa, hRa]
        exact sheetForm_neg_snd v w
      · filter_upwards [Θ.isOpen_source.mem_nhds h1.1] with x hx
        exact Θ.contMDiffOn_flip.contMDiffAt (Θ.isOpen_source.mem_nhds hx)
    change B₀ (h p) a b + χ (h p) / 2 * (A.reflectForm B₀ Θ.flip (h p) a b - B₀ (h p) a b) = _
    rw [h2, sub_self, mul_zero, add_zero]
  have hB₁m := hflatavg _ _ _ hm.isChartEmbedding hm.zero_mem Um hUmo h0m hflm hflipm
  have hB₁p := hflatavg _ _ _ hp.isChartEmbedding hp.zero_mem Up hUpo h0p hflp hflipp
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hB₁m.and hB₁p).and (ball_mem_nhds (0 : SheetModel r × SheetModel s) hδ₀))
  set Vm : Set V := D.cornerNeg '' ball 0 δ₁ with hVm
  set Vp : Set V := D.cornerPos '' ball 0 δ₁ with hVp
  have hb10 : ball (0 : SheetModel r × SheetModel s) δ₁ ⊆ ball 0 δ₀ := fun p hp' =>
    (hball₁ p hp').2
  have hVmo : IsOpen Vm :=
    hm.isChartEmbedding.isOpen_image_of_subset isOpen_ball (hb10.trans hWm)
  have hVpo : IsOpen Vp :=
    hp.isChartEmbedding.isOpen_image_of_subset isOpen_ball (hb10.trans hWp)
  have h1m : D.cornerNeg 0 ∈ Vm := mem_image_of_mem _ (mem_ball_self hδ₁)
  have h1p : D.cornerPos 0 ∈ Vp := mem_image_of_mem _ (mem_ball_self hδ₁)
  have hfl1m : ∀ x ∈ Vm, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
      B₁ x a b = A.pullForm (cornerForm r s) D.cornerNegInv x a b := by
    rintro _ ⟨p, hp', rfl⟩ a ha b hb
    rw [(hball₁ p hp').1.1 a ha b hb]
    exact hflm _ (mem_image_of_mem _ (hb10 hp')) a ha b hb
  have hfl1p : ∀ x ∈ Vp, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
      B₁ x a b = A.pullForm (cornerForm r s) D.cornerPosInv x a b := by
    rintro _ ⟨p, hp', rfl⟩ a ha b hb
    rw [(hball₁ p hp').1.2 a ha b hb]
    exact hflp _ (mem_image_of_mem _ (hb10 hp')) a ha b hb
  obtain ⟨Θ'⟩ := A.exists_sheetTube (EM := EN) (s := r) D.contMDiff_right D.immersion_right
    D.embedding_right.injective D.isChartEmbedding_right D.core_right hdimR hB₁
  set σ : (SheetModel s × SheetModel r) ≃L[ℝ] SheetModel r × SheetModel s :=
    ContinuousLinearEquiv.prodComm ℝ (SheetModel s) (SheetModel r) with hσ
  have hσa : ∀ p, σ p = (p.2, p.1) := fun _ => rfl
  have hswap : ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
      (W : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k W →
      IsChartEmbedding (EV := EV) (h ∘ σ) (σ.symm ∘ k) (σ ⁻¹' W) := fun h k W hc =>
    hc.comp_diffeo σ.contDiff σ.symm.contDiff σ.apply_symm_apply σ.symm_apply_apply
  have hdimF' : finrank ℝ (SheetModel s × SheetModel r) = finrank ℝ EV :=
    σ.toLinearEquiv.finrank_eq.trans hdimF
  have hpullswap : ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
      (W : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k W →
      ∀ x ∈ h '' W, ∀ a b : EuclideanSpace ℝ (Fin A.N),
        A.pullForm (cornerForm s r) (σ.symm ∘ k) x a b = A.pullForm (cornerForm r s) k x a b := by
    intro h k W hc x hx a b
    have hk := (A.contDiffAt_comp_retract hc.isOpen_image hc.contMDiffOn_inv hx).differentiableAt
      (by simp)
    have hd : ∀ c, A.pullDeriv (σ.symm ∘ k) x c = σ.symm (A.pullDeriv k x c) := by
      intro c
      have h1 : HasFDerivAt ((σ.symm ∘ k) ∘ A.retract)
          ((σ.symm : (SheetModel r × SheetModel s) →L[ℝ] SheetModel s × SheetModel r).comp
            (A.pullDeriv k x)) (A.e x) :=
        (σ.symm : (SheetModel r × SheetModel s) →L[ℝ] SheetModel s × SheetModel r).hasFDerivAt.comp
          (A.e x) hk.hasFDerivAt
      change fderiv ℝ ((σ.symm ∘ k) ∘ A.retract) (A.e x) c = _
      rw [h1.fderiv]
      rfl
    change cornerForm s r (A.pullDeriv (σ.symm ∘ k) x a) (A.pullDeriv (σ.symm ∘ k) x b) =
      cornerForm r s (A.pullDeriv k x a) (A.pullDeriv k x b)
    rw [hd, hd]
    exact add_comm _ _
  have himageswap : ∀ (h : SheetModel r × SheetModel s → V)
      (W : Set (SheetModel r × SheetModel s)), (h ∘ σ) '' (σ ⁻¹' W) = h '' W := by
    intro h W
    rw [image_comp, image_preimage_eq W σ.surjective]
  have hflipR : ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
      (W : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k W → (0 : _) ∈ W →
      ∀ U : Set V, IsOpen U → U ⊆ h '' W → h 0 ∈ U →
      (∀ x ∈ U, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
        B₁ x a b = A.pullForm (cornerForm r s) k x a b) →
      ∀ (S : SheetModel s ≃L[ℝ] SheetModel s) (z₀ : SheetModel s), (z₀, (0 : _)) ∈ Θ'.domain →
      (∀ᶠ z in 𝓝 z₀, j (D.tubeRight z) = h (0, S (z - z₀))) →
      ∀ᶠ p in 𝓝 0, h p ∈ Θ'.source ∧ Θ'.flip (h p) = h (-p.1, p.2) := by
    intro h k W hc h0W U hU hUW h0U hfl S z₀ hz₀ hsheet
    have h1 := Θ'.eventually_flip_flat (F₁ := SheetModel s) (F₂ := SheetModel r)
      (isInnerForm_sheetForm s) (isInnerForm_sheetForm r) (hswap h k W hc) hdimF' hrdim
      (show (0 : SheetModel s × SheetModel r) ∈ σ ⁻¹' W by
        rw [mem_preimage, map_zero]
        exact h0W) hU
      (by rw [himageswap]; exact hUW)
      (show (h ∘ σ) 0 ∈ U by rw [comp_apply, map_zero]; exact h0U)
      (fun x hx a ha b hb => by
        rw [hfl x hx a ha b hb]
        exact (hpullswap h k W hc x (hUW hx) a b).symm)
      S hz₀ (hsheet.mono fun z hz => hz)
    have h2 : Tendsto σ.symm (𝓝 0) (𝓝 0) := by
      have := σ.symm.continuous.tendsto 0
      rwa [map_zero] at this
    filter_upwards [h2.eventually h1] with p hp'
    exact hp'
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
  have hdomm' : (((-1, 0) : SheetModel s), (0 : EuclideanSpace ℝ (Fin (r + 1)))) ∈ Θ'.domain :=
    Θ'.core_subset ⟨⟨h1I, rfl⟩, rfl⟩
  have hdomp' : (((1, 0) : SheetModel s), (0 : EuclideanSpace ℝ (Fin (r + 1)))) ∈ Θ'.domain :=
    Θ'.core_subset ⟨⟨h2I, rfl⟩, rfl⟩
  have hflipm' := hflipR _ _ _ hm.isChartEmbedding hm.zero_mem Vm hVmo
    (image_mono (hb10.trans hWm)) h1m hfl1m _ _ hdomm' hsheetm'
  have hflipp' := hflipR _ _ _ hp.isChartEmbedding hp.zero_mem Vp hVpo
    (image_mono (hb10.trans hWp)) h1p hfl1p _ _ hdomp' hsheetp'
  have hflatR : ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
      (W : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k W → (0 : _) ∈ W →
      ∀ U : Set V, IsOpen U → h 0 ∈ U →
      (∀ x ∈ U, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
        B₁ x a b = A.pullForm (cornerForm r s) k x a b) →
      (∀ᶠ p in 𝓝 0, h p ∈ Θ'.source ∧ Θ'.flip (h p) = h (-p.1, p.2)) →
      ∀ᶠ p in 𝓝 0, h p ∈ U ∧ h p ∈ Θ'.source ∧ Θ'.flip (h p) ∈ U ∧
        ∀ a ∈ A.tangent (h p), ∀ b ∈ A.tangent (h p),
          A.reflectForm B₁ Θ'.flip (h p) a b = B₁ (h p) a b := by
    intro h k W hc h0W U hU h0U hfl hflip
    set R : (SheetModel r × SheetModel s) →L[ℝ] SheetModel r × SheetModel s :=
      (-(ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _) with hR
    have hRa : ∀ p, R p = (-p.1, p.2) := fun _ => rfl
    have hR0 : Tendsto R (𝓝 0) (𝓝 0) := by
      have := R.continuous.tendsto 0
      rwa [map_zero] at this
    have hhc : ContinuousAt h 0 := hc.contMDiffOn.continuousOn.continuousAt (hc.isOpen.mem_nhds h0W)
    have hev : ∀ᶠ p in 𝓝 0, p ∈ W ∧ h p ∈ U := by
      refine Filter.inter_mem (hc.isOpen.mem_nhds h0W) ?_
      exact hhc.preimage_mem_nhds (hU.mem_nhds h0U)
    filter_upwards [hev, hR0.eventually hev, hflip.eventually_nhds] with p hp' hRp hf
    have h1 := hf.self_of_nhds
    refine ⟨hp'.2, h1.1, h1.2 ▸ hRp.2, fun a ha b hb => ?_⟩
    refine A.reflectForm_flat hc hdimF hfl (R := R) (fun v w => ?_) hp'.1 hRp.1 hp'.2 hRp.2
      (hf.mono fun z hz => hz.2) ?_ ha hb
    · rw [hRa, hRa]
      exact sheetForm_neg_fst v w
    · filter_upwards [Θ'.isOpen_source.mem_nhds h1.1] with x hx
      exact Θ'.contMDiffOn_flip.contMDiffAt (Θ'.isOpen_source.mem_nhds hx)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp
    (((hflatR _ _ _ hm.isChartEmbedding hm.zero_mem Vm hVmo h1m hfl1m hflipm').and
      (hflatR _ _ _ hp.isChartEmbedding hp.zero_mem Vp hVpo h1p hfl1p hflipp')).and
      (ball_mem_nhds (0 : SheetModel r × SheetModel s) hδ₁))
  set Em : Set V := D.cornerNeg '' ball 0 δ₂ with hEm
  set Ep : Set V := D.cornerPos '' ball 0 δ₂ with hEp
  have hb21 : ball (0 : SheetModel r × SheetModel s) δ₂ ⊆ ball 0 δ₁ := fun p hp' =>
    (hball₂ p hp').2
  have hEmo : IsOpen Em :=
    hm.isChartEmbedding.isOpen_image_of_subset isOpen_ball (hb21.trans (hb10.trans hWm))
  have hEpo : IsOpen Ep :=
    hp.isChartEmbedding.isOpen_image_of_subset isOpen_ball (hb21.trans (hb10.trans hWp))
  set E : Set V := Em ∪ Ep with hE
  have hEo : IsOpen E := hEmo.union hEpo
  have hEflat : ∀ x ∈ E, x ∈ Θ'.source ∧ ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
      A.reflectForm B₁ Θ'.flip x a b = B₁ x a b := by
    rintro x (⟨p, hp', rfl⟩ | ⟨p, hp', rfl⟩)
    · exact ⟨(hball₂ p hp').1.1.2.1, (hball₂ p hp').1.1.2.2.2⟩
    · exact ⟨(hball₂ p hp').1.2.2.1, (hball₂ p hp').1.2.2.2.2⟩
  have hdisj : Disjoint (C₁ \ E) C₂ := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨⟨t, ht, rfl⟩, hE'⟩ ⟨u, -, hu⟩
    have hmem : D.pointLeft t ∈ range j := ⟨_, hu⟩
    have h1 : t = -1 ∨ t = 1 := by
      by_contra h
      rw [not_or] at h
      exact D.miss_left t ⟨lt_of_le_of_ne ht.1 (Ne.symm h.1), lt_of_le_of_ne ht.2 h.2⟩ hmem
    rcases h1 with rfl | rfl
    · exact hE' (Or.inl (D.cornerNeg_zero.1 ▸ mem_image_of_mem _ (mem_ball_self hδ₂)))
    · exact hE' (Or.inr (D.cornerPos_zero.1 ▸ mem_image_of_mem _ (mem_ball_self hδ₂)))
  obtain ⟨U₁, U₂, hU₁, hU₂, hCU₁, hCU₂, hU⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hC₁c.diff hEo) hC₂c hdisj
  have hC₂S : C₂ ⊆ Θ'.source := by
    rintro _ ⟨t, ht, rfl⟩
    have h := Θ'.core_subset (show ((t, 0), (0 : EuclideanSpace ℝ (Fin (r + 1)))) ∈
      (Icc (-1 : ℝ) 1 ×ˢ {0}) ×ˢ {0} from ⟨⟨ht, rfl⟩, rfl⟩)
    exact ⟨_, h, Θ'.tube_zero _ _ h⟩
  have hC₂T : ∀ x ∈ C₂, Θ'.flip x = x := by
    rintro _ ⟨t, ht, rfl⟩
    exact Θ'.flip_core (Θ'.core_subset (show ((t, 0), (0 : EuclideanSpace ℝ (Fin (r + 1)))) ∈
      (Icc (-1 : ℝ) 1 ×ˢ {0}) ×ˢ {0} from ⟨⟨ht, rfl⟩, rfl⟩))
  obtain ⟨χ', hχ', hχ'01, hχ'S, O₂, hO₂, hCO₂, hO₂S, hTO₂, hχ'1⟩ := exists_symmetric_cutoff
    (EV := EV) Θ'.isOpen_source Θ'.contMDiffOn_flip Θ'.mapsTo_flip (fun x hx => Θ'.flip_flip hx)
    hC₂c hC₂S hC₂T hU₂ hCU₂
  set B₂ := A.averageForm B₁ Θ'.flip χ' with hB₂def
  have hB₂ : A.IsForm B₂ := A.isForm_averageForm hB₁ Θ'.isOpen_source Θ'.contMDiffOn_flip
    Θ'.mapsTo_flip (fun x hx => Θ'.flip_flip hx) hχ' hχ'01 (hχ'S.trans inter_subset_left)
  have hiso₂ : IsIsometryOn (A.formMetric hB₂) Θ'.flip O₂ :=
    A.isIsometryOn_averageForm hB₂ Θ'.isOpen_source Θ'.contMDiffOn_flip
      (fun x hx => Θ'.flip_flip hx) hO₂ (fun x hx => (hO₂S hx).1) hTO₂ hχ'1
  have hval : ∀ x a b, B₂ x a b =
      B₁ x a b + χ' x / 2 * (A.reflectForm B₁ Θ'.flip x a b - B₁ x a b) := fun _ _ _ => rfl
  have hagree : ∀ x ∈ U₁ ∪ E, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x, B₂ x a b = B₁ x a b := by
    rintro x (hx | hx) a ha b hb
    · have h0 : χ' x = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => ?_
        exact disjoint_left.mp hU hx (hχ'S h).2
      rw [hval, h0, zero_div, zero_mul, add_zero]
    · rw [hval, (hEflat x hx).2 a ha b hb, sub_self, mul_zero, add_zero]
  set Y : Set V := O₁ ∩ (U₁ ∪ E) with hY
  have hYo : IsOpen Y := hO₁.inter (hU₁.union hEo)
  set O : Set V := Y ∩ (Θ.source ∩ Θ.flip ⁻¹' Y) with hO
  have hOo : IsOpen O :=
    hYo.inter (Θ.contMDiffOn_flip.continuousOn.isOpen_inter_preimage Θ.isOpen_source hYo)
  have hTO : MapsTo Θ.flip O O := by
    intro x hx
    refine ⟨hx.2.2, Θ.mapsTo_flip hx.2.1, ?_⟩
    rw [mem_preimage, Θ.flip_flip hx.2.1]
    exact hx.1
  have hisoL : IsIsometryOn (A.formMetric hB₂) Θ.flip O :=
    A.isIsometryOn_of_agree hB₁ hB₂ hiso₁ hOo (fun x hx => hx.1.1) hTO
      (fun x hx => hagree x hx.1.2)
  have hOS : O ⊆ Θ.source := fun x hx => hx.2.1
  have hC₁O : C₁ ⊆ O := by
    intro x hx
    have h1 : x ∈ Y := by
      refine ⟨hCO₁ hx, ?_⟩
      by_cases h : x ∈ E
      · exact Or.inr h
      · exact Or.inl (hCU₁ ⟨hx, h⟩)
    refine ⟨h1, hC₁S hx, ?_⟩
    rw [mem_preimage, hC₁T x hx]
    exact h1
  obtain ⟨δ₃, hδ₃, hδ₃2⟩ : ∃ δ₃ : ℝ, 0 < δ₃ ∧ δ₃ ≤ δ₂ := ⟨δ₂, hδ₂, le_rfl⟩
  have hb30 : ball (0 : SheetModel r × SheetModel s) δ₃ ⊆ ball 0 δ₀ :=
    (ball_subset_ball hδ₃2).trans (hb21.trans hb10)
  refine ⟨B₂, hB₂, δ₃, hδ₃, hb30.trans hWm, hb30.trans hWp, ?_, ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · rintro x hx a ha b hb
    have hxE : x ∈ Em := image_mono (ball_subset_ball hδ₃2) hx
    rw [hagree x (Or.inr (Or.inl hxE)) a ha b hb]
    exact hfl1m x (image_mono hb21 hxE) a ha b hb
  · rintro x hx a ha b hb
    have hxE : x ∈ Ep := image_mono (ball_subset_ball hδ₃2) hx
    rw [hagree x (Or.inr (Or.inr hxE)) a ha b hb]
    exact hfl1p x (image_mono hb21 hxE) a ha b hb
  · exact Θ.eventually_expA_mem_range D.contMDiff_left D.embedding_left D.isChartEmbedding_left hB₂
      hisoL hOS ht (hC₁O ⟨t, ht, rfl⟩)
  · exact Θ'.eventually_expA_mem_range D.contMDiff_right D.embedding_right
      D.isChartEmbedding_right hB₂ hiso₂ (fun x hx => (hO₂S hx).1) ht (hCO₂ ⟨t, ht, rfl⟩)

end SheetData

end Novikov.SmoothCobordism.Whitney
