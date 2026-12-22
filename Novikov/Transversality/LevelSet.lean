module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

open Set Function Topology Module Filter
open scoped Manifold ContDiff

namespace Novikov.Transversality

variable {m n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M]

structure SliceChart (k : ℕ) (g : M → Fin n → ℝ) (Ω : Set M) where
  θ : OpenPartialHomeomorph M ((Fin k → ℝ) × (Fin n → ℝ))
  source_subset : θ.source ⊆ Ω
  snd_eq : ∀ y ∈ θ.source, (θ y).2 = g y
  smooth : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) ∞ θ θ.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, Fin m → ℝ) ∞ θ.symm θ.target

theorem exists_sliceChart {g : M → Fin n → ℝ} {Ω : Set M} (hΩ : IsOpen Ω)
    (hg : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ g Ω) {z : M} (hz : z ∈ Ω)
    (hsurj : Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) g z)) :
    n ≤ m ∧ ∀ k, k + n = m → ∃ S : SliceChart (m := m) k g Ω, z ∈ S.θ.source := by
  let c := chartAt (Fin m → ℝ) z
  have hzc : z ∈ c.source := mem_chart_source _ z
  have hcz : c z ∈ c.target := c.map_source hzc
  let U : Set (Fin m → ℝ) := c.target ∩ c.symm ⁻¹' Ω
  have hU : IsOpen U := c.isOpen_inter_preimage_symm hΩ
  have hzU : c z ∈ U := ⟨hcz, by rw [mem_preimage, c.left_inv hzc]; exact hz⟩
  let G : (Fin m → ℝ) → Fin n → ℝ := g ∘ c.symm
  have hG : ContDiffOn ℝ ∞ G U := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hg.comp (contMDiffOn_chart_symm.mono inter_subset_left) inter_subset_right
  have hGa {u} (hu : u ∈ U) : ContDiffAt ℝ ∞ G u := hG.contDiffAt (hU.mem_nhds hu)
  let D : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := fderiv ℝ G (c z)
  have hD : Surjective D := by
    have hc : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) c z :=
      mdifferentiableAt_atlas (chart_mem_atlas _ _) hzc
    have hGd : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) G (c z) :=
      ((hGa hzU).differentiableAt (by simp)).mdifferentiableAt
    have he : g =ᶠ[𝓝 z] G ∘ c := by
      filter_upwards [c.open_source.mem_nhds hzc] with y hy
      exact congrArg g (c.left_inv hy).symm
    have h := he.mfderiv_eq.trans (mfderiv_comp z hGd hc)
    intro y
    obtain ⟨u, hu⟩ := hsurj y
    refine ⟨mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) c z u, ?_⟩
    change fderiv ℝ G (c z) _ = y
    rw [← hu, h, mfderiv_eq_fderiv]
    rfl
  have hsum := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hD, finrank_top, finrank_fin_fun, finrank_fin_fun] at hsum
  refine ⟨by omega, fun k hk => ?_⟩
  have hK : finrank ℝ (LinearMap.ker D) = finrank ℝ (Fin k → ℝ) := by
    rw [finrank_fin_fun]
    omega
  obtain ⟨q, hq⟩ := (LinearMap.ker D).subtype.exists_leftInverse_of_injective
    (LinearMap.ker D).ker_subtype
  let eK : LinearMap.ker D ≃ₗ[ℝ] (Fin k → ℝ) := LinearEquiv.ofFinrankEq _ _ hK
  let T : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ) := (eK.toLinearMap.comp q).toContinuousLinearMap
  let Φ (u : Fin m → ℝ) : (Fin k → ℝ) × (Fin n → ℝ) := (T (u - c z), G u)
  have hΦ {u} (hu : u ∈ U) : ContDiffAt ℝ ∞ Φ u :=
    (T.contDiff.contDiffAt.comp u (contDiffAt_id.sub contDiffAt_const)).prodMk (hGa hu)
  have hΦd {u} (hu : u ∈ U) : HasFDerivAt Φ (T.prod (fderiv ℝ G u)) u := by
    have h₁ : HasFDerivAt (fun v => T (v - c z)) T u := by
      have := T.hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const (c z))
      simpa using this
    exact h₁.prodMk ((hGa hu).differentiableAt (by simp)).hasFDerivAt
  have hbij : Bijective (T.prod (fderiv ℝ G (c z))) := by
    have hinj : Injective (T.prod (fderiv ℝ G (c z))) := by
      refine (injective_iff_map_eq_zero _).mpr fun h hh => ?_
      have h₁ : D h = 0 := congrArg Prod.snd hh
      have h₂ : eK (q h) = 0 := congrArg Prod.fst hh
      have h₃ : q h = 0 := eK.injective (h₂.trans eK.map_zero.symm)
      have h₄ : q h = ⟨h, h₁⟩ := DFunLike.congr_fun hq ⟨h, h₁⟩
      exact congrArg Subtype.val (h₄.symm.trans h₃)
    have hdim : finrank ℝ (Fin m → ℝ) = finrank ℝ ((Fin k → ℝ) × (Fin n → ℝ)) := by
      rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun, hk]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (T.prod (fderiv ℝ G (c z))).toLinearMap) hdim).mp hinj⟩
  let E : (Fin m → ℝ) ≃L[ℝ] (Fin k → ℝ) × (Fin n → ℝ) :=
    (LinearEquiv.ofBijective (T.prod (fderiv ℝ G (c z))).toLinearMap hbij).toContinuousLinearEquiv
  have hE : HasFDerivAt Φ (E : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ) × (Fin n → ℝ)) (c z) := hΦd hzU
  let e₀ := (hΦ hzU).toOpenPartialHomeomorph Φ hE (by simp)
  have he₀ : ⇑e₀ = Φ := (hΦ hzU).toOpenPartialHomeomorph_coe hE (by simp)
  have hmem₀ : c z ∈ e₀.source := (hΦ hzU).mem_toOpenPartialHomeomorph_source hE (by simp)
  let good : Set (Fin m → ℝ) := U ∩ (fderiv ℝ Φ) ⁻¹'
    range (fun E : (Fin m → ℝ) ≃L[ℝ] (Fin k → ℝ) × (Fin n → ℝ) =>
      (E : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ) × (Fin n → ℝ)))
  have hgood : IsOpen good := by
    have hc : ContinuousOn (fderiv ℝ Φ) U := fun u hu =>
      ((hΦ hu).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  have hzgood : c z ∈ good := ⟨hzU, E, hE.fderiv.symm⟩
  let e := e₀.restrOpen good hgood
  have he : ⇑e = Φ := he₀
  have hsrc : e.source = e₀.source ∩ good := e₀.restrOpen_source good hgood
  have hesm : ContDiffOn ℝ ∞ e e.source := fun u hu => by
    rw [hsrc] at hu
    rw [he]
    exact (hΦ hu.2.1).contDiffWithinAt
  have hesymm : ContDiffOn ℝ ∞ e.symm e.target := by
    intro p hp
    have hu : e.symm p ∈ e.source := e.map_target hp
    rw [hsrc] at hu
    obtain ⟨E', hE'⟩ := hu.2.2
    refine (e.contDiffAt_symm hp (f₀' := E') ?_ ?_).contDiffWithinAt
    · have h : (E' : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ) × (Fin n → ℝ)) = fderiv ℝ Φ (e.symm p) := hE'
      rw [he, h]
      exact ((hΦ hu.2.1).differentiableAt (by simp)).hasFDerivAt
    · rw [he]
      exact hΦ hu.2.1
  let θ := c.trans e
  have hθsrc : θ.source = c.source ∩ c ⁻¹' e.source := c.trans_source e
  have hθtgt : θ.target = e.target ∩ e.symm ⁻¹' c.target := c.trans_target e
  refine ⟨⟨θ, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    rw [hθsrc] at hy
    have h₁ := hy.2
    rw [mem_preimage, hsrc] at h₁
    have h₂ := h₁.2.1.2
    rwa [mem_preimage, c.left_inv hy.1] at h₂
  · intro y hy
    rw [hθsrc] at hy
    change (e (c y)).2 = g y
    rw [he]
    exact congrArg g (c.left_inv hy.1)
  · rw [hθsrc]
    refine (hesm.contMDiffOn.comp (contMDiffOn_chart.mono inter_subset_left) ?_)
    exact fun y hy => hy.2
  · rw [hθtgt]
    refine (contMDiffOn_chart_symm.comp (hesymm.contMDiffOn.mono inter_subset_left) ?_)
    exact fun y hy => hy.2
  · rw [hθsrc]
    refine ⟨hzc, ?_⟩
    rw [mem_preimage, hsrc]
    exact ⟨hmem₀, hzgood⟩

variable {g : M → Fin n → ℝ} {Ω : Set M}

def levelSet (g : M → Fin n → ℝ) (Ω : Set M) : Set M :=
  Ω ∩ g ⁻¹' {0}

variable (S : levelSet g Ω → SliceChart (m := m) k g Ω) (hS : ∀ z, z.1 ∈ (S z).θ.source)

omit [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M] in
theorem SliceChart.symm_zero_mem (T : SliceChart (m := m) k g Ω) {u : Fin k → ℝ}
    (hu : (u, 0) ∈ T.θ.target) : T.θ.symm (u, 0) ∈ levelSet g Ω := by
  have h := T.θ.map_target hu
  refine ⟨T.source_subset h, ?_⟩
  change g _ = 0
  rw [← T.snd_eq _ h, T.θ.right_inv hu]

open Classical in
def SliceChart.levelChart (T : SliceChart (m := m) k g Ω) (z : levelSet g Ω) :
    OpenPartialHomeomorph (levelSet g Ω) (Fin k → ℝ) where
  toFun y := (T.θ y.1).1
  invFun u := if h : (u, 0) ∈ T.θ.target then ⟨T.θ.symm (u, 0), T.symm_zero_mem h⟩ else z
  source := Subtype.val ⁻¹' T.θ.source
  target := (fun u => (u, (0 : Fin n → ℝ))) ⁻¹' T.θ.target
  map_source' y hy := by
    have h : ((T.θ y.1).1, (0 : Fin n → ℝ)) = T.θ y.1 :=
      Prod.ext rfl (by rw [T.snd_eq _ hy]; exact y.2.2.symm)
    change ((T.θ y.1).1, (0 : Fin n → ℝ)) ∈ T.θ.target
    rw [h]
    exact T.θ.map_source hy
  map_target' u hu := by
    change (dite _ _ _ : levelSet g Ω).1 ∈ T.θ.source
    rw [dite_eq_left (show (u, (0 : Fin n → ℝ)) ∈ T.θ.target from hu)]
    exact T.θ.map_target hu
  left_inv' y hy := by
    have h : ((T.θ y.1).1, (0 : Fin n → ℝ)) = T.θ y.1 :=
      Prod.ext rfl (by rw [T.snd_eq _ hy]; exact y.2.2.symm)
    have hm : ((T.θ y.1).1, (0 : Fin n → ℝ)) ∈ T.θ.target := h ▸ T.θ.map_source hy
    change dite _ _ _ = y
    rw [dite_eq_left hm]
    refine Subtype.ext ?_
    change T.θ.symm ((T.θ y.1).1, 0) = y.1
    rw [h, T.θ.left_inv hy]
  right_inv' u hu := by
    rw [dite_eq_left (show (u, (0 : Fin n → ℝ)) ∈ T.θ.target from hu)]
    exact congrArg Prod.fst (T.θ.right_inv hu)
  open_source := T.θ.open_source.preimage continuous_subtype_val
  open_target := T.θ.open_target.preimage (continuous_id.prodMk continuous_const)
  continuousOn_toFun :=
    continuous_fst.comp_continuousOn
      (T.θ.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine IsInducing.subtypeVal.continuous_iff.mpr ?_
    have e : Subtype.val ∘ ((fun u => (u, (0 : Fin n → ℝ))) ⁻¹' T.θ.target).domRestrict
        (fun u => if h : (u, 0) ∈ T.θ.target then
          (⟨T.θ.symm (u, 0), T.symm_zero_mem h⟩ : levelSet g Ω) else z) =
        fun u => T.θ.symm (u.1, 0) := by
      funext u
      have h : (u.1, (0 : Fin n → ℝ)) ∈ T.θ.target := u.2
      change (dite _ _ _ : levelSet g Ω).1 = _
      rw [dite_eq_left h]
    rw [e]
    exact T.θ.continuousOn_symm.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun u => u.2

omit [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M] in
open Classical in
theorem SliceChart.val_levelChart_symm (T : SliceChart (m := m) k g Ω) (z : levelSet g Ω)
    {u : Fin k → ℝ} (hu : (u, 0) ∈ T.θ.target) :
    ((T.levelChart z).symm u).1 = T.θ.symm (u, 0) := by
  change (dite _ _ _ : levelSet g Ω).1 = _
  rw [dite_eq_left hu]

@[implicit_reducible]
def levelCharts : ChartedSpace (Fin k → ℝ) (levelSet g Ω) where
  atlas := range fun z => (S z).levelChart z
  chartAt z := (S z).levelChart z
  mem_chart_source z := hS z
  chart_mem_atlas z := mem_range_self z

omit [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M] in
theorem isManifold_levelCharts :
    letI := levelCharts S hS
    IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ (levelSet g Ω) := by
  let := levelCharts S hS
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨z, rfl⟩ := he
  obtain ⟨z', rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  have hsub : (((S z).levelChart z).symm.trans ((S z').levelChart z')).source ⊆
      {u | (u, 0) ∈ (S z).θ.target ∧ (S z).θ.symm (u, 0) ∈ (S z').θ.source} := by
    intro u hu
    refine ⟨hu.1, ?_⟩
    have h : (((S z).levelChart z).symm u).1 ∈ (S z').θ.source := hu.2
    rwa [(S z).val_levelChart_symm z hu.1] at h
  have h₁ : ContDiffOn ℝ ∞ (fun u => ((S z').θ ((S z).θ.symm (u, 0))).1)
      {u | (u, 0) ∈ (S z).θ.target ∧ (S z).θ.symm (u, 0) ∈ (S z').θ.source} := by
    have hi : ContDiff ℝ ∞ fun u : Fin k → ℝ => (u, (0 : Fin n → ℝ)) :=
      contDiff_id.prodMk contDiff_const
    have h₂ := (S z).smooth_symm.comp (hi.contMDiff.contMDiffOn
      (s := {u | (u, 0) ∈ (S z).θ.target ∧ (S z).θ.symm (u, 0) ∈ (S z').θ.source}))
      fun u hu => hu.1
    have h₃ := (S z').smooth.comp h₂ fun u hu => hu.2
    exact (contMDiffOn_iff_contDiffOn.mp h₃).fst
  refine (h₁.mono hsub).congr fun u hu => ?_
  change ((S z').θ (((S z).levelChart z).symm u).1).1 = _
  rw [(S z).val_levelChart_symm z (hsub hu).1]

omit [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M] in
theorem contMDiff_val_levelSet :
    letI := levelCharts S hS
    ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ (Subtype.val : levelSet g Ω → M) := by
  let := levelCharts S hS
  have := isManifold_levelCharts S hS
  intro z
  let c := (S z).levelChart z
  have hz : z ∈ c.source := hS z
  have hc : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ c z :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem_atlas (Fin k → ℝ) z)) hz
  have hi : ContDiff ℝ ∞ fun u : Fin k → ℝ => (u, (0 : Fin n → ℝ)) :=
    contDiff_id.prodMk contDiff_const
  have htgt : (c z, (0 : Fin n → ℝ)) ∈ (S z).θ.target := c.map_source hz
  have h₁ : ContMDiffAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞
      (fun u => (S z).θ.symm (u, 0)) (c z) :=
    ((S z).smooth_symm.contMDiffAt ((S z).θ.open_target.mem_nhds htgt)).comp (c z)
      (f := fun u : Fin k → ℝ => (u, (0 : Fin n → ℝ))) hi.contMDiff.contMDiffAt
  refine (h₁.comp z hc).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hz] with y hy
  have h : (c y, (0 : Fin n → ℝ)) ∈ (S z).θ.target := c.map_source hy
  change y.1 = (S z).θ.symm (c y, 0)
  rw [← (S z).val_levelChart_symm z h]
  exact congrArg Subtype.val (c.left_inv hy).symm

omit [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M] in
theorem injective_mfderiv_val_levelSet :
    letI := levelCharts S hS
    ∀ z : levelSet g Ω, Injective
      (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin m → ℝ) (Subtype.val : levelSet g Ω → M) z) := by
  let := levelCharts S hS
  have := isManifold_levelCharts S hS
  intro z
  let c := (S z).levelChart z
  have hz : z ∈ c.source := hS z
  let p : M → Fin k → ℝ := fun y => ((S z).θ y).1
  have hp : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin k → ℝ) p z.1 :=
    ((contDiff_fst (n := ∞)).contMDiff.contMDiffAt.comp z.1
      ((S z).smooth.contMDiffAt ((S z).θ.open_source.mem_nhds (hS z)))).mdifferentiableAt
      (by simp)
  have hv := (contMDiff_val_levelSet S hS).mdifferentiableAt (x := z) (by simp)
  have h := mfderiv_comp z hp hv
  have hc : (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) c z).ker = ⊥ :=
    (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, Fin k → ℝ)) (chart_mem_atlas (Fin k → ℝ) z)).ker_mfderiv_eq_bot
      hz
  have e : p ∘ Subtype.val = c := rfl
  rw [e] at h
  refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
  refine LinearMap.ker_eq_bot'.mp hc u ?_
  change mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) c z u = 0
  rw [h]
  change mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin k → ℝ) p z.1
    (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin m → ℝ) Subtype.val z u) = 0
  rw [hu]
  exact map_zero _

end Novikov.Transversality
