module

public import Novikov.HomotopySphere.Framed.RegularLevel
public import Novikov.HomotopySphere.Framed.Parallelizable.TubeEmbedding
public import Novikov.SmoothCobordism.Extension
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

@[expose] public section

noncomputable section

open Set Function Topology Filter Module Metric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.Framed

theorem exists_contDiff_eqOn_halfSpace {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (f : (Fin d → ℝ) → G) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {x₀ : Fin d → ℝ} (hx : x₀ ∈ U)
    (hf : ContDiffOn ℝ ∞ f (U ∩ range (manifoldModel d))) :
    ∃ g : (Fin d → ℝ) → G, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝[range (manifoldModel d)] x₀] f := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x₀ hx
  let φ : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hsupp : tsupport φ ⊆ U := by
    rw [φ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεU
  set h : (Fin d → ℝ) → G := fun x => φ x • f x with hh
  have hhs : ContDiffOn ℝ ∞ h (range (manifoldModel d)) := by
    intro x hxr
    by_cases hxU : x ∈ U
    · have h₁ : ContDiffWithinAt ℝ ∞ f (range (manifoldModel d)) x :=
        (contDiffWithinAt_inter (hU.mem_nhds hxU)).1
          (by rw [inter_comm]; exact hf x ⟨hxU, hxr⟩)
      exact φ.contDiff.contDiffWithinAt.smul h₁
    · have h₀ : h =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
          fun hm => hxU (hsupp hm)] with z hz
        rw [hh]
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq h₀).contDiffWithinAt
  have hnear : ∀ᶠ x in 𝓝 x₀, h x = f x := by
    filter_upwards [φ.eventuallyEq_one] with x hx
    rw [hh]
    dsimp only
    rw [hx, Pi.one_apply, one_smul]
  suffices ∃ g : (Fin d → ℝ) → G, ContDiff ℝ ∞ g ∧ EqOn g h (range (manifoldModel d)) by
    obtain ⟨g, hg, he⟩ := this
    refine ⟨g, hg, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnear] with x h₁ h₂
    rw [he h₁, h₂]
  have hr : range (manifoldModel d) = {v | ∀ i : Fin d, i.val = 0 → 0 ≤ v i} := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact w.2
    · intro hv
      exact ⟨⟨v, hv⟩, rfl⟩
  cases d with
  | zero =>
    have e : range (manifoldModel 0) = univ := by
      rw [hr]
      exact eq_univ_of_forall fun v i => i.elim0
    rw [e] at hhs ⊢
    exact ⟨h, contDiffOn_univ.1 hhs, eqOn_refl _ _⟩
  | succ d =>
    have e : range (manifoldModel (d + 1)) = {v | 0 ≤ v 0} := by
      rw [hr]
      ext v
      refine ⟨fun hv => hv 0 rfl, fun hv i hi => ?_⟩
      obtain rfl : i = 0 := Fin.ext hi
      exact hv
    rw [e] at hhs ⊢
    have hK : ∀ x ∉ tsupport φ, h x = 0 := fun x hx => by
      rw [hh]
      dsimp only
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    obtain ⟨g, hg, he, -⟩ := SmoothCobordism.exists_contDiffOn_reflection_extension
      (C := (univ : Set (Fin (d + 1) → ℝ))) convex_univ isClosed_univ (by simp)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0) (Pi.single 0 1)
      (by simp) (fun _ _ _ => mem_univ _) h (by rwa [univ_inter]) φ.hasCompactSupport
      hK
    exact ⟨g, contDiffOn_univ.1 hg, fun x hx => he ⟨mem_univ _, hx⟩⟩

namespace RegularLevel

variable {m n k : ℕ} (R : RegularLevel m n k)

theorem contMDiffOn_val_halfChart_symm (c : R.Chart) (p : R.Carrier) :
    ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, Fin m → ℝ) ∞
      (fun w => ((R.halfChart c p).symm w).1) (R.halfChart c p).target := by
  have h : ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, Fin m → ℝ) ∞
      (fun w => c.invFun ((manifoldModel (n + 1)) w, 0)) (R.halfChart c p).target := by
    have h₁ : ContDiffOn ℝ ∞ (fun v => c.invFun (v, 0)) {v | (v, (0 : Fin k → ℝ)) ∈ c.target} :=
      c.contDiffOn_invFun.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun v hv => hv
    exact (contMDiffOn_iff_contDiffOn.2 h₁).comp
      (manifoldModel (n + 1)).contMDiff.contMDiffOn fun w hw => hw
  exact h.congr fun w hw => R.halfChart_symm_apply hw

theorem contMDiffOn_halfChart (c : R.Chart) (p : R.Carrier) {N E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] {g : N → R.Carrier} {s : Set N}
    (hs : ∀ y ∈ s, (g y).1 ∈ c.source)
    (hg : ContMDiffOn I 𝓘(ℝ, Fin m → ℝ) ∞ (fun y => (g y).1) s) :
    ContMDiffOn I (manifoldModel (n + 1)) ∞ (fun y => R.halfChart c p (g y)) s := by
  have h₁ : ContMDiffOn I 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (fun y => (c.toFun (g y).1).1) s := by
    have h₂ : ContDiffOn ℝ ∞ (fun z => (c.toFun z).1) c.source :=
      contDiff_fst.comp_contDiffOn c.contDiffOn_toFun
    exact (contMDiffOn_iff_contDiffOn.2 h₂).comp hg hs
  have hr : ∀ y ∈ s, (c.toFun (g y).1).1 ∈ range (manifoldModel (n + 1)) := fun y hy =>
    ⟨R.halfChart c p (g y), R.halfChart_apply (c := c) (p := p) (z := g y) (hs y hy)⟩
  refine ((manifoldModel (n + 1)).contMDiffOn_symm.comp h₁ hr).congr fun y hy => ?_
  change _ = (manifoldModel (n + 1)).symm (c.toFun (g y).1).1
  rw [← R.halfChart_apply (c := c) (p := p) (z := g y) (hs y hy)]
  exact ((manifoldModel (n + 1)).left_inv _).symm

theorem halfChart_mem_maximalAtlas (c : R.Chart) (p : R.Carrier) :
    R.halfChart c p ∈ IsManifold.maximalAtlas (manifoldModel (n + 1)) ∞ R.Carrier := by
  have val : ∀ q : R.Carrier, ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, Fin m → ℝ) ∞
      (fun z : R.Carrier => z.1) (chartAt (ManifoldHalfSpace (n + 1)) q).source := by
    intro q
    set d := chartAt (ManifoldHalfSpace (n + 1)) q with hd
    have h : ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, Fin m → ℝ) ∞
        (fun w => (d.symm w).1) d.target := R.contMDiffOn_val_halfChart_symm (R.chartData q) q
    have hc : ContMDiffOn (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ d d.source :=
      contMDiffOn_chart
    exact (h.comp hc fun z hz => d.map_source hz).congr fun z hz =>
      (congrArg Subtype.val (d.left_inv hz)).symm
  have hval : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, Fin m → ℝ) ∞ (fun z : R.Carrier => z.1) :=
    fun q => (val q).contMDiffAt
      ((chartAt (ManifoldHalfSpace (n + 1)) q).open_source.mem_nhds (mem_chart_source _ q))
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact R.contMDiffOn_halfChart c p (g := fun z => z) (fun z hz => hz) hval.contMDiffOn
  · intro w hw
    have hs := (R.halfChart c p).map_target hw
    have h₁ := (R.contMDiffOn_val_halfChart_symm c p).contMDiffAt
      ((R.halfChart c p).open_target.mem_nhds hw)
    refine ContMDiffAt.contMDiffWithinAt ?_
    set q := (R.halfChart c p).symm w with hq
    have hcont : ContinuousAt (R.halfChart c p).symm w :=
      (R.halfChart c p).continuousAt_symm hw
    rw [contMDiffAt_iff_target]
    refine ⟨hcont, ?_⟩
    set d := R.chartData q with hdd
    have h₂ : ContDiffAt ℝ ∞ (fun z => (d.toFun z).1) q.1 :=
      (contDiff_fst.comp_contDiffOn d.contDiffOn_toFun).contDiffAt
        (d.isOpen_source.mem_nhds (R.mem_chartData q))
    refine ((contMDiffAt_iff_contDiffAt.2 h₂).comp w h₁).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ v in 𝓝 w, ((R.halfChart c p).symm v).1 ∈ d.source :=
      (continuous_subtype_val.continuousAt.comp hcont).preimage_mem_nhds
        (d.isOpen_source.mem_nhds (R.mem_chartData q))
    filter_upwards [hev] with v hv
    exact R.halfChart_apply (c := d) (p := q) (z := (R.halfChart c p).symm v) hv

theorem contMDiff_val :
    ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, Fin m → ℝ) ∞ (Subtype.val : R.Carrier → _) := by
  intro q
  set d := chartAt (ManifoldHalfSpace (n + 1)) q with hd
  have h : ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, Fin m → ℝ) ∞
      (fun w => (d.symm w).1) d.target := R.contMDiffOn_val_halfChart_symm (R.chartData q) q
  have hc : ContMDiffOn (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ d d.source :=
    contMDiffOn_chart
  have h' : ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, Fin m → ℝ) ∞
      (Subtype.val : R.Carrier → _) d.source :=
    (h.comp hc fun z hz => d.map_source hz).congr fun z hz =>
      (congrArg Subtype.val (d.left_inv hz)).symm
  exact h'.contMDiffAt (d.open_source.mem_nhds (mem_chart_source _ q))

theorem contMDiffOn_codRestrict {N E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {g : N → R.Carrier} {s : Set N} (hs : IsOpen s)
    (hg : ContMDiffOn I 𝓘(ℝ, Fin m → ℝ) ∞ (fun y => (g y).1) s) :
    ContMDiffOn I (manifoldModel (n + 1)) ∞ g s := by
  intro y hy
  have hgc : ContinuousOn g s :=
    IsInducing.subtypeVal.continuousOn_iff.2 hg.continuousOn
  set c := R.chartData (g y) with hc
  set t := s ∩ (fun z => (g z).1) ⁻¹' c.source with ht
  have hto : IsOpen t := hg.continuousOn.isOpen_inter_preimage hs c.isOpen_source
  have hyt : y ∈ t := ⟨hy, R.mem_chartData (g y)⟩
  have h₁ : ContMDiffOn I (manifoldModel (n + 1)) ∞ (fun z => R.halfChart c (g y) (g z)) t :=
    R.contMDiffOn_halfChart c (g y) (fun z hz => hz.2) (hg.mono inter_subset_left)
  have h₂ : ContMDiffOn (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
      (R.halfChart c (g y)).symm (R.halfChart c (g y)).target :=
    contMDiffOn_symm_of_mem_maximalAtlas (R.halfChart_mem_maximalAtlas c (g y))
  have h₃ : ContMDiffOn I (manifoldModel (n + 1)) ∞ g t :=
    (h₂.comp h₁ fun z hz => (R.halfChart c (g y)).map_source hz.2).congr fun z hz =>
      ((R.halfChart c (g y)).left_inv hz.2).symm
  exact (h₃.contMDiffAt (hto.mem_nhds hyt)).contMDiffWithinAt

theorem injective_mfderiv_val (q : R.Carrier) :
    Injective (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin m → ℝ) (Subtype.val : R.Carrier → _) q) := by
  set c := R.chartData q with hc
  set e := R.halfChart c q with he
  have hq : q ∈ e.source := R.mem_chartData q
  have hem := R.halfChart_mem_maximalAtlas c q
  have h₁ : ContDiffAt ℝ ∞ (fun z => (c.toFun z).1) q.1 :=
    (contDiff_fst.comp_contDiffOn c.contDiffOn_toFun).contDiffAt
      (c.isOpen_source.mem_nhds (R.mem_chartData q))
  have h₂ : MDifferentiableAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin m → ℝ)
      (Subtype.val : R.Carrier → _) q :=
    (R.contMDiff_val q).mdifferentiableAt (by simp)
  have h₃ : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ)
      (fun z => (c.toFun z).1) q.1 :=
    (contMDiffAt_iff_contDiffAt.2 h₁).mdifferentiableAt (by simp)
  have h₅ := mfderiv_comp (I' := 𝓘(ℝ, Fin m → ℝ)) q h₃ h₂
  have h₆ : Injective (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ)
      ((fun z => (c.toFun z).1) ∘ (Subtype.val : R.Carrier → _)) q) := by
    have h₇ : (e.extend (manifoldModel (n + 1))) =ᶠ[𝓝 q]
        ((fun z => (c.toFun z).1) ∘ (Subtype.val : R.Carrier → _)) := by
      filter_upwards [e.open_source.mem_nhds hq] with z hz
      exact R.halfChart_apply (c := c) (p := q) (z := z) hz
    intro a b hab
    rw [h₇.symm.mfderiv_eq] at hab
    exact (isInvertible_mfderiv_extend
      (IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast le_top) hem) hq).injective
      ((tangentSpaceCast 𝓘(ℝ, Fin (n + 1) → ℝ) _ _).injective hab)
  intro a b hab
  refine h₆ ?_
  rw [h₅]
  exact congrArg
    (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) (fun z => (c.toFun z).1) q.1) hab

theorem isSmoothEmbedding_of_height {d k' : ℕ} (R : RegularLevel m d k') {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (ManifoldHalfSpace d) Y] [IsManifold (manifoldModel d) ∞ Y]
    [CompactSpace Y] (i : Y → R.Carrier) (hc : Continuous i) (hi : Injective i)
    (hs : ContMDiff (manifoldModel d) 𝓘(ℝ, Fin m → ℝ) ∞ fun y => (i y).1)
    (hd : ∀ y, Injective (mfderiv (manifoldModel d) 𝓘(ℝ, Fin m → ℝ) (fun y => (i y).1) y))
    (h0 : ∀ y, R.height (i y).1 = 0) :
    Manifold.IsSmoothEmbedding (manifoldModel d) (manifoldModel (d + 1)) ∞ i := by
  refine ⟨?_, (hc.isClosedEmbedding hi).isEmbedding⟩
  refine Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun q => ?_
  set I := manifoldModel d with hI
  set χ := chartAt (ManifoldHalfSpace d) q with hχ
  set x₀ := I (χ q) with hx₀
  set U := I.symm ⁻¹' χ.target with hU
  have hUo : IsOpen U := χ.open_target.preimage I.continuous_symm
  have hqs : q ∈ χ.source := mem_chart_source _ q
  have hx₀U : x₀ ∈ U := by
    change I.symm (I (χ q)) ∈ χ.target
    rw [I.left_inv]
    exact χ.map_source hqs
  have hx₀r : x₀ ∈ range I := mem_range_self _
  set F : (Fin d → ℝ) → (Fin m → ℝ) := fun x => (i (χ.symm (I.symm x))).1 with hF
  have hFs : ContDiffOn ℝ ∞ F (U ∩ range I) := by
    have h₁ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I ∞ (fun x => χ.symm (I.symm x)) (U ∩ range I) :=
      (contMDiffOn_chart_symm (I := I) (n := ∞) (x := q)).comp
        (I.contMDiffOn_symm.mono inter_subset_right) fun x hx => hx.1
    exact contMDiffOn_iff_contDiffOn.1 (hs.comp_contMDiffOn h₁)
  obtain ⟨S, hS, hSF⟩ := exists_contDiff_eqOn_halfSpace F hUo hx₀U hFs
  have hFx : F x₀ = (i q).1 := by
    change (i (χ.symm (I.symm (I (χ q))))).1 = _
    rw [I.left_inv, χ.left_inv hqs]
  have hSx : S x₀ = F x₀ := hSF.self_of_nhdsWithin hx₀r
  set p₀ := (i q).1 with hp₀
  have hu : UniqueDiffWithinAt ℝ (range I) x₀ := I.uniqueDiffOn x₀ hx₀r
  have hSd : DifferentiableAt ℝ S x₀ := hS.differentiable (by simp) x₀
  have hDS : Injective (fderiv ℝ S x₀) := by
    have h₁ : MDifferentiableAt I 𝓘(ℝ, Fin m → ℝ) (fun y => (i y).1) q :=
      (hs q).mdifferentiableAt (by simp)
    have h₂ : mfderiv I 𝓘(ℝ, Fin m → ℝ) (fun y => (i y).1) q = fderivWithin ℝ F (range I) x₀ :=
      h₁.mfderiv
    have h₃ : fderiv ℝ S x₀ = fderivWithin ℝ F (range I) x₀ := by
      rw [← hSd.fderivWithin hu]
      exact hSF.fderivWithin_eq hSx
    rw [h₃, ← h₂]
    exact hd q
  have hpd : p₀ ∈ R.dom := (i q).2.1
  have hA := R.surjective_boundary p₀ hpd (i q).2.2.1 (h0 q)
  have hzero : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : (Fin m → ℝ) → G) (c : G),
      DifferentiableAt ℝ g p₀ → (∀ y, g (i y).1 = c) → ∀ v, fderiv ℝ g p₀ (fderiv ℝ S x₀ v) = 0 := by
    intro G _ _ g c hg hc v
    have hg' : HasFDerivAt g (fderiv ℝ g p₀) (S x₀) := by
      rw [hSx, hFx]
      exact hg.hasFDerivAt
    have h₁ : HasFDerivWithinAt (g ∘ S) ((fderiv ℝ g p₀).comp (fderiv ℝ S x₀)) (range I) x₀ :=
      (hg'.comp x₀ hSd.hasFDerivAt).hasFDerivWithinAt
    have h₂ : g ∘ S =ᶠ[𝓝[range I] x₀] fun _ => c := by
      filter_upwards [hSF] with x hx
      change g (S x) = c
      rw [hx]
      exact hc _
    have h₃ : HasFDerivWithinAt (g ∘ S) (0 : (Fin d → ℝ) →L[ℝ] G) (range I) x₀ :=
      (hasFDerivWithinAt_const c x₀ (range I)).congr_of_eventuallyEq h₂
        (h₂.self_of_nhdsWithin hx₀r)
    exact DFunLike.congr_fun (hu.eq h₁ h₃) v
  obtain ⟨L, hL⟩ := exists_complement (j := d) _ hA
    (by rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
        have := R.dim_eq
        omega)
  set σ : (Fin d → ℝ) → (Fin d → ℝ) := fun x => L (S x - p₀) with hσ
  have hσs : ContDiff ℝ ∞ σ := L.contDiff.comp (hS.sub contDiff_const)
  have hσd : HasFDerivAt σ (L.comp (fderiv ℝ S x₀)) x₀ :=
    L.hasFDerivAt.comp x₀ (hSd.hasFDerivAt.sub_const p₀)
  have hσ0 : σ x₀ = 0 := by
    change L (S x₀ - p₀) = 0
    rw [hSx, hFx, sub_self, map_zero]
  have hσinj : Injective (L.comp (fderiv ℝ S x₀)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h₁ := hzero R.map 0 ((R.contDiffAt_map hpd).differentiableAt (by simp))
      (fun y => (i y).2.2.1) v
    have h₂ := hzero R.height 0 ((R.contDiffAt_height hpd).differentiableAt (by simp)) h0 v
    refine (injective_iff_map_eq_zero _).1 hDS v ((injective_iff_map_eq_zero _).1 hL.1 _ ?_)
    exact Prod.ext hv (Prod.ext h₁ h₂)
  have hσbij : Bijective (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) σ x₀) := by
    rw [mfderiv_eq_fderiv, hσd.fderiv]
    exact ⟨hσinj, (LinearMap.injective_iff_surjective
      (f := (L.comp (fderiv ℝ S x₀)).toLinearMap)).1 hσinj⟩
  obtain ⟨Φ, hΦx, -, hΦσ⟩ := exists_partialDiffeomorph_of_bijective_mfderiv
    (J := 𝓘(ℝ, Fin d → ℝ)) isOpen_univ hσs.contMDiff.contMDiffOn x₀ (mem_univ _) hσbij
  set τ : (Fin d → ℝ) → (Fin d → ℝ) := fun w => Φ.symm w with hτ
  have hτs : ContDiffOn ℝ ∞ τ Φ.target := Φ.contMDiffOn_invFun.contDiffOn
  have h0t : (0 : Fin d → ℝ) ∈ Φ.target := by
    rw [← hσ0, hΦσ hΦx]
    exact Φ.map_source hΦx
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 Φ.open_target 0 h0t
  let β : ContDiffBump (0 : Fin d → ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hβt : tsupport β ⊆ Φ.target := by
    rw [β.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεt
  set τ' : (Fin d → ℝ) → (Fin d → ℝ) := fun w => x₀ + β w • (τ w - x₀) with hτ'
  have hτ's : ContDiff ℝ ∞ τ' := by
    refine contDiff_const.add (contDiff_iff_contDiffAt.2 fun w => ?_)
    by_cases hw : w ∈ Φ.target
    · exact β.contDiff.contDiffAt.smul
        ((hτs.contDiffAt (Φ.open_target.mem_nhds hw)).sub contDiffAt_const)
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : Fin d → ℝ)) ?_
      filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds fun hm => hw (hβt hm)] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have hτ'τ : τ' =ᶠ[𝓝 0] τ := by
    filter_upwards [β.eventuallyEq_one] with w hw
    change x₀ + β w • (τ w - x₀) = τ w
    rw [hw, Pi.one_apply, one_smul, add_sub_cancel]
  have hσc : ContinuousAt σ x₀ := hσs.continuous.continuousAt
  have hσt : Tendsto σ (𝓝 x₀) (𝓝 0) := hσ0 ▸ hσc.tendsto
  have hτσ : ∀ᶠ x in 𝓝 x₀, τ' (σ x) = x := by
    filter_upwards [hσt.eventually hτ'τ, Φ.open_source.mem_nhds hΦx] with x h₁ h₂
    rw [h₁, hΦσ h₂]
    exact Φ.left_inv h₂
  have hτd : DifferentiableAt ℝ τ' 0 := hτ's.differentiable (by simp) 0
  have hτinj : Injective (fderiv ℝ τ' 0) := by
    have h₁ : HasFDerivAt (τ' ∘ σ) ((fderiv ℝ τ' 0).comp (L.comp (fderiv ℝ S x₀))) x₀ :=
      (hσ0.symm ▸ hτd.hasFDerivAt : HasFDerivAt τ' _ (σ x₀)).comp x₀ hσd
    have h₂ : HasFDerivAt (τ' ∘ σ) (ContinuousLinearMap.id ℝ (Fin d → ℝ)) x₀ :=
      (hasFDerivAt_id x₀).congr_of_eventuallyEq hτσ
    have h₃ := h₁.unique h₂
    have hsurj : Surjective (fderiv ℝ τ' 0) := fun v =>
      ⟨L (fderiv ℝ S x₀ v), DFunLike.congr_fun h₃ v⟩
    exact (LinearMap.injective_iff_surjective (f := (fderiv ℝ τ' 0).toLinearMap)).2 hsurj
  set ψ : (Fin m → ℝ) → (Fin (d + 1) → ℝ) :=
    fun z => Fin.cons (α := fun _ => ℝ) (R.height z) (τ' (L (z - p₀))) with hψ
  have htail : ContDiff ℝ ∞ fun z => τ' (L (z - p₀)) :=
    hτ's.comp (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hψs : ContDiffOn ℝ ∞ ψ R.dom := by
    refine contDiffOn_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · exact R.contDiffOn_height
    · exact (contDiff_pi.1 htail j).contDiffOn
  set D : (Fin m → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) := ContinuousLinearMap.pi
    (Fin.cons (fderiv ℝ R.height p₀) fun j =>
      (ContinuousLinearMap.proj j).comp ((fderiv ℝ τ' 0).comp L)) with hD
  have hψd : HasFDerivAt ψ D p₀ := by
    have h₁ : HasFDerivAt (fun z => τ' (L (z - p₀))) ((fderiv ℝ τ' 0).comp L) p₀ := by
      have h₂ : HasFDerivAt (fun z => L (z - p₀)) L p₀ := by
        have h := L.hasFDerivAt.comp p₀ ((hasFDerivAt_id p₀).sub_const p₀)
        rwa [ContinuousLinearMap.comp_id] at h
      have h₃ : HasFDerivAt τ' (fderiv ℝ τ' 0) (L (p₀ - p₀)) := by
        rw [sub_self, map_zero]
        exact hτd.hasFDerivAt
      exact HasFDerivAt.comp (g := τ') (f := fun z => L (z - p₀)) p₀ h₃ h₂
    refine hasFDerivAt_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · exact ((R.contDiffAt_height hpd).differentiableAt (by simp)).hasFDerivAt
    · exact hasFDerivAt_pi'.1 h₁ j
  have hbij : Bijective ((fderiv ℝ ψ p₀).prod (fderiv ℝ R.map p₀)) := by
    have hinj : Injective (D.prod (fderiv ℝ R.map p₀)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h₁ : D v = 0 := congrArg Prod.fst hv
      have h₂ : fderiv ℝ R.map p₀ v = 0 := congrArg Prod.snd hv
      have h₃ : fderiv ℝ R.height p₀ v = 0 := congrFun h₁ 0
      have h₄ : fderiv ℝ τ' 0 (L v) = 0 := funext fun j => congrFun h₁ j.succ
      have h₅ : L v = 0 := (injective_iff_map_eq_zero _).1 hτinj _ h₄
      refine (injective_iff_map_eq_zero _).1 hL.1 _ ?_
      exact Prod.ext h₅ (Prod.ext h₂ h₃)
    rw [hψd.fderiv]
    have h : Module.finrank ℝ (Fin m → ℝ) =
        Module.finrank ℝ ((Fin (d + 1) → ℝ) × (Fin k' → ℝ)) := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
        Module.finrank_fin_fun]
      exact R.dim_eq
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
      (f := (D.prod (fderiv ℝ R.map p₀)).toLinearMap)).1 hinj⟩
  obtain ⟨c, hcs, hcψ⟩ := R.exists_chart_of hpd ψ hψs hbij univ isOpen_univ (mem_univ _)
    fun _ _ _ _ => Iff.rfl
  set e := R.halfChart c (i q) with he
  have hqe : i q ∈ e.source := hcs
  have hev : ∀ᶠ y in 𝓝 q, y ∈ χ.source ∧ i y ∈ e.source ∧ τ' (σ (I (χ y))) = I (χ y) ∧
      S (I (χ y)) = F (I (χ y)) := by
    have hχc : ContinuousAt (fun y => I (χ y)) q :=
      I.continuous.continuousAt.comp (χ.continuousAt hqs)
    have h₁ : ∀ᶠ y in 𝓝 q, τ' (σ (I (χ y))) = I (χ y) := hχc.eventually hτσ
    have h₂ : ∀ᶠ y in 𝓝 q, S (I (χ y)) = F (I (χ y)) := by
      have h₃ := eventually_nhdsWithin_iff.1 hSF
      filter_upwards [hχc.eventually h₃] with y hy
      exact hy (mem_range_self _)
    filter_upwards [χ.open_source.mem_nhds hqs,
      hc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hqe), h₁, h₂]
      with y a b d' f
    exact ⟨a, b, d', f⟩
  obtain ⟨O, hO, hOo, hqO⟩ := _root_.mem_nhds_iff.1 hev
  set χ' := χ.restr O with hχ'
  have hχ'm : χ' ∈ IsManifold.maximalAtlas I ∞ Y :=
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas q) hOo
  have hχ's : χ'.source = χ.source ∩ O := χ.restr_source' O hOo
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hc.continuousAt
    ((ContinuousLinearEquiv.prodComm ℝ (Fin d → ℝ) ℝ).trans
      (LinearEquiv.toContinuousLinearEquiv (Fin.consLinearEquiv ℝ fun _ : Fin (d + 1) => ℝ)))
    χ' e (by rw [hχ's]; exact ⟨hqs, hqO⟩) hqe hχ'm (R.halfChart_mem_maximalAtlas c (i q))
    fun u hu => ?_
  rw [OpenPartialHomeomorph.extend_target] at hu
  obtain ⟨hu₁, z, hz⟩ := hu
  have hzu : I.symm u = z := by
    rw [← hz, I.left_inv]
  have hzt : z ∈ χ'.target := by
    rw [mem_preimage, hzu] at hu₁
    exact hu₁
  set y := χ'.symm z with hy
  have hys : y ∈ χ.source ∩ O := hχ's ▸ χ'.map_target hzt
  have hχy : χ y = z := χ'.right_inv hzt
  have hIy : I (χ y) = u := by rw [hχy, hz]
  obtain ⟨-, hye, hyτ, hyS⟩ := hO hys.2
  have hFy : F (I (χ y)) = (i y).1 := by
    change (i (χ.symm (I.symm (I (χ y))))).1 = _
    rw [I.left_inv, χ.left_inv hys.1]
  have h₁ : (e (i y)).1 = ψ (i y).1 := by
    rw [R.halfChart_apply (c := c) (p := i q) (z := i y) hye, hcψ]
  change (manifoldModel (d + 1)) (e (i (χ'.symm (I.symm u)))) = _
  rw [hzu]
  change (e (i y)).1 = Fin.cons (α := fun _ => ℝ) 0 u
  rw [h₁, hψ]
  dsimp only
  rw [h0]
  have h₂ : τ' (L ((i y).1 - p₀)) = u := by
    rw [← hFy, ← hyS, ← hIy]
    exact hyτ
  rw [h₂]

end Novikov.HomotopySphere.Framed.RegularLevel
