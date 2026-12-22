module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

variable {E EV V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]

structure IsChartEmbedding (f : E → V) (g : V → E) (W : Set E) : Prop where
  isOpen : IsOpen W
  isOpen_image : IsOpen (f '' W)
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EV) ∞ f W
  contMDiffOn_inv : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, E) ∞ g (f '' W)
  left_inv : ∀ z ∈ W, g (f z) = z

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem IsChartEmbedding.injOn {f : E → V} {g : V → E} {W : Set E}
    (h : IsChartEmbedding (EV := EV) f g W) : InjOn f W := fun a ha b hb e => by
  rw [← h.left_inv a ha, ← h.left_inv b hb, e]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem IsChartEmbedding.right_inv {f : E → V} {g : V → E} {W : Set E}
    (h : IsChartEmbedding (EV := EV) f g W) {x : V} (hx : x ∈ f '' W) : f (g x) = x ∧ g x ∈ W := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [h.left_inv z hz]
  exact ⟨rfl, hz⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem IsChartEmbedding.isOpen_image_of_subset {f : E → V} {g : V → E} {W W' : Set E}
    (h : IsChartEmbedding (EV := EV) f g W) (hW' : IsOpen W') (hsub : W' ⊆ W) :
    IsOpen (f '' W') := by
  have he : f '' W' = f '' W ∩ g ⁻¹' W' := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hsub hz, rfl⟩, by rw [mem_preimage, h.left_inv z (hsub hz)]; exact hz⟩
    · rintro ⟨hx, hg⟩
      exact ⟨g x, hg, (h.right_inv hx).1⟩
  rw [he]
  exact h.contMDiffOn_inv.continuousOn.isOpen_inter_preimage h.isOpen_image hW'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem IsChartEmbedding.mono {f : E → V} {g : V → E} {W W' : Set E}
    (h : IsChartEmbedding (EV := EV) f g W) (hW' : IsOpen W') (hsub : W' ⊆ W) :
    IsChartEmbedding (EV := EV) f g W' :=
  ⟨hW', h.isOpen_image_of_subset hW' hsub, h.contMDiffOn.mono hsub,
    h.contMDiffOn_inv.mono (image_mono hsub), fun z hz => h.left_inv z (hsub hz)⟩

theorem exists_local_inverse {f : E → V} {U : Set E} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EV) ∞ f U) (hdim : finrank ℝ E = finrank ℝ EV) {z : E}
    (hz : z ∈ U) (hinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EV) f z)) :
    ∃ (W : Set E) (g : V → E), z ∈ W ∧ W ⊆ U ∧ IsChartEmbedding (EV := EV) f g W := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set c := chartAt EV (f z) with hc
  set F : E → EV := c ∘ f with hF
  have hfc : ContinuousAt f z := hf.continuousOn.continuousAt (hU.mem_nhds hz)
  set U' : Set E := U ∩ f ⁻¹' c.source with hU'
  have hU'o : IsOpen U' := hf.continuousOn.isOpen_inter_preimage hU c.open_source
  have hzU' : z ∈ U' := ⟨hz, mem_chart_source EV (f z)⟩
  have hFs : ContDiffOn ℝ ∞ F U' := by
    have h : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EV) ∞ F U' :=
      (contMDiffOn_chart (I := 𝓘(ℝ, EV)) (x := f z)).comp (hf.mono inter_subset_left)
        fun w hw => hw.2
    exact contMDiffOn_iff_contDiffOn.mp h
  have hFz : ContDiffAt ℝ ∞ F z := hFs.contDiffAt (hU'o.mem_nhds hzU')
  have hderiv : HasFDerivAt F (fderiv ℝ F z) z :=
    (hFz.differentiableAt (by simp)).hasFDerivAt
  have hFinj : Injective (fderiv ℝ F z) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, EV) F z
        ((mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) c (f z)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EV) f z)) :=
      HasMFDerivAt.comp z (((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (n := ∞) (x := f z)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source EV (f z)))).mdifferentiableAt (by simp)).hasMFDerivAt
        ((hf.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : Injective (mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) c (f z)) := by
      have h := mfderiv_comp (I := 𝓘(ℝ, EV)) (I' := 𝓘(ℝ, EV)) (I'' := 𝓘(ℝ, EV)) (f z)
        (g := c.symm) (f := c)
        (((contMDiffOn_chart_symm (I := 𝓘(ℝ, EV)) (n := ∞) (x := f z)).contMDiffAt
          (c.open_target.mem_nhds (mem_chart_target EV (f z)))).mdifferentiableAt (by simp))
        (((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (n := ∞) (x := f z)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source EV (f z)))).mdifferentiableAt (by simp))
      have he : c.symm ∘ c =ᶠ[𝓝 (f z)] _root_.id := by
        filter_upwards [c.open_source.mem_nhds (mem_chart_source EV (f z))] with w hw
        exact c.left_inv hw
      rw [he.mfderiv_eq, mfderiv_id] at h
      exact Function.LeftInverse.injective
        (g := mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) c.symm (c (f z))) fun v => (DFunLike.congr_fun h v).symm
    have h3 := hderiv.unique (hasMFDerivAt_iff_hasFDerivAt.mp h1)
    rw [h3]
    exact h2.comp hinj
  set L : E ≃L[ℝ] EV :=
    (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ F z : E →ₗ[ℝ] EV) hFinj
      hdim).toContinuousLinearEquiv with hL
  have hderiv' : HasFDerivAt F (L : E →L[ℝ] EV) z := by
    have : (L : E →L[ℝ] EV) = fderiv ℝ F z := ContinuousLinearMap.ext fun _ => rfl
    rw [this]
    exact hderiv
  have hstrict : HasStrictFDerivAt F (L : E →L[ℝ] EV) z := hFz.hasStrictFDerivAt' hderiv' (by simp)
  set e := hstrict.toOpenPartialHomeomorph F with he
  have hecoe : ⇑e = F := hstrict.toOpenPartialHomeomorph_coe
  have hinv : ∀ᶠ w in 𝓝 z, (fderiv ℝ F w).IsInvertible := by
    have h1 : ContinuousAt (fderiv ℝ F) z := (hFz.fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : ∀ᶠ T in 𝓝 (L : E →L[ℝ] EV), T.IsInvertible := ContinuousLinearEquiv.nhds L
    have h3 : fderiv ℝ F z = (L : E →L[ℝ] EV) := hderiv'.fderiv
    exact h1.preimage_mem_nhds (h3 ▸ h2)
  obtain ⟨W, hWsub, hWo, hzW⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (hU'o.mem_nhds hzU')
      (e.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source)) hinv)
  have hWU' : W ⊆ U' := fun w hw => (hWsub hw).1.1
  have hWe : W ⊆ e.source := fun w hw => (hWsub hw).1.2
  have himage : f '' W = c.source ∩ c ⁻¹' (e '' W) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(hWU' hw).2, w, hw, by rw [hecoe]; rfl⟩
    · rintro ⟨hx, w, hw, hxw⟩
      refine ⟨w, hw, c.injOn (hWU' hw).2 hx ?_⟩
      rw [hecoe] at hxw
      exact hxw
  have heW : IsOpen (e '' W) := e.isOpen_image_of_subset_source hWo hWe
  refine ⟨W, e.symm ∘ c, hzW, hWU'.trans inter_subset_left, hWo, ?_, hf.mono (hWU'.trans
    inter_subset_left), ?_, fun w hw => ?_⟩
  · rw [himage]
    exact c.isOpen_inter_preimage heW
  · intro x hx
    rw [himage] at hx
    obtain ⟨hxs, w, hw, hxw⟩ := hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) ∞ c x :=
      (contMDiffOn_chart (I := 𝓘(ℝ, EV)) (x := f z)).contMDiffAt (c.open_source.mem_nhds hxs)
    have h2 : ContDiffAt ℝ ∞ e.symm (c x) := by
      have hcx : c x ∈ e.target := hxw ▸ e.map_source (hWe hw)
      have hsym : e.symm (c x) = w := by rw [← hxw, e.left_inv (hWe hw)]
      obtain ⟨T, hT⟩ := (hWsub hw).2
      have hFw : ContDiffAt ℝ ∞ F w := hFs.contDiffAt (hU'o.mem_nhds (hWU' hw))
      refine e.contDiffAt_symm (f₀' := T) hcx ?_ ?_
      · rw [hsym, hecoe, hT]
        exact (hFw.differentiableAt (by simp)).hasFDerivAt
      · rw [hsym, hecoe]
        exact hFw
    exact h2.contMDiffAt.comp x h1
  · have hwe : e w = c (f w) := by rw [hecoe]; rfl
    change e.symm (c (f w)) = w
    rw [← hwe, e.left_inv (hWe hw)]

theorem exists_chartEmbedding [T2Space V] {f : E → V} {U K : Set E} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EV) ∞ f U) (hdim : finrank ℝ E = finrank ℝ EV)
    (hK : IsCompact K) (hKU : K ⊆ U) (hinj : InjOn f K)
    (hd : ∀ z ∈ K, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EV) f z)) :
    ∃ (W : Set E) (g : V → E), K ⊆ W ∧ W ⊆ U ∧ IsChartEmbedding (EV := EV) f g W := by
  have hloc : ∀ z ∈ K, ∃ (W : Set E) (g : V → E), z ∈ W ∧ W ⊆ U ∧
      IsChartEmbedding (EV := EV) f g W := fun z hz =>
    exists_local_inverse hU hf hdim (hKU hz) (hd z hz)
  choose W g hzW hWU hW using hloc
  obtain ⟨O, hO, hOinj⟩ := hinj.exists_mem_nhdsSet hK
    (fun z hz => hf.continuousOn.continuousAt (hU.mem_nhds (hKU hz)))
    fun z hz => ⟨W z hz, (hW z hz).isOpen.mem_nhds (hzW z hz), (hW z hz).injOn⟩
  obtain ⟨O', hO'o, hKO', hO'O⟩ := mem_nhdsSet_iff_exists.mp hO
  set T : Set E := O' ∩ ⋃ (z : E) (hz : z ∈ K), W z hz with hT
  have hTo : IsOpen T := hO'o.inter (isOpen_iUnion fun z => isOpen_iUnion fun hz => (hW z hz).isOpen)
  have hKT : K ⊆ T := fun z hz => ⟨hKO' hz, mem_iUnion₂.mpr ⟨z, hz, hzW z hz⟩⟩
  have hTU : T ⊆ U := by
    rintro w ⟨-, hw⟩
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp hw
    exact hWU z hz hwz
  have hTinj : InjOn f T := hOinj.mono (inter_subset_left.trans hO'O)
  have himage : f '' T = ⋃ (z : E) (hz : z ∈ K), f '' (T ∩ W z hz) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp hw.2
      exact mem_iUnion₂.mpr ⟨z, hz, w, ⟨hw, hwz⟩, rfl⟩
    · intro hx
      obtain ⟨z, hz, w, hw, rfl⟩ := mem_iUnion₂.mp hx
      exact ⟨w, hw.1, rfl⟩
  have hopen : ∀ (z : E) (hz : z ∈ K), IsOpen (f '' (T ∩ W z hz)) := fun z hz =>
    (hW z hz).isOpen_image_of_subset (hTo.inter (hW z hz).isOpen) inter_subset_right
  set G : V → E := Function.invFunOn f T with hG
  have hGf : ∀ w ∈ T, G (f w) = w := fun w hw => hTinj.leftInvOn_invFunOn hw
  refine ⟨T, G, hKT, hTU, hTo, ?_, hf.mono hTU, ?_, hGf⟩
  · rw [himage]
    exact isOpen_iUnion fun z => isOpen_iUnion fun hz => hopen z hz
  · intro x hx
    rw [himage] at hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hsm : ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, E) ∞ (g z hz) x :=
      (hW z hz).contMDiffOn_inv.contMDiffAt ((hW z hz).isOpen_image.mem_nhds
        (image_mono inter_subset_right hxz))
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [(hopen z hz).mem_nhds hxz] with y hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hGf w hw.1, (hW z hz).left_inv w hw.2]

end Novikov.SmoothCobordism.Whitney
