module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

theorem continuousOn_fderiv_comp_family {S X E₁ E₂ Z H₁ H₂ N M : Type*} [TopologicalSpace S]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {J : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M] [ChartedSpace H₂ M] [IsManifold J 1 M]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (G : S → N → M) (hG : ∀ s, ContMDiff I₁ J 1 (G s))
    (hc : Continuous fun q : S × TangentBundle I₁ N => tangentMap I₁ J (G q.1) q.2)
    (g : M → Z) {O : Set M} (hO : IsOpen O) (hg : ContMDiffOn J 𝓘(ℝ, Z) 1 g O)
    (hGO : ∀ s y, G s y ∈ O) (R : X → N) {Ω : Set X} (hΩ : IsOpen Ω)
    (hR : ContMDiffOn 𝓘(ℝ, X) I₁ 1 R Ω) :
    ContinuousOn (fun w : S × X => fderiv ℝ (g ∘ G w.1 ∘ R) w.2) (univ ×ˢ Ω) := by
  refine continuousOn_clm_apply.2 fun v => ?_
  have hRt : ContinuousOn (fun q : X => tangentMap 𝓘(ℝ, X) I₁ R ⟨q, v⟩) Ω := by
    have h₁ := hR.continuousOn_tangentMapWithin le_rfl hΩ.uniqueMDiffOn
    have h₂ : Continuous fun q : X => (⟨q, v⟩ : TangentBundle 𝓘(ℝ, X) X) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, X)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    refine (h₁.comp h₂.continuousOn fun q hq => hq).congr fun q hq => ?_
    have hd : MDifferentiableAt 𝓘(ℝ, X) I₁ R q :=
      (hR.contMDiffAt (hΩ.mem_nhds hq)).mdifferentiableAt one_ne_zero
    exact (tangentMapWithin_eq_tangentMap (p := (⟨q, v⟩ : TangentBundle 𝓘(ℝ, X) X))
      (hΩ.uniqueMDiffOn q hq) hd).symm
  have hT : ContinuousOn (fun w : S × X =>
      tangentMap I₁ J (G w.1) (tangentMap 𝓘(ℝ, X) I₁ R ⟨w.2, v⟩)) (univ ×ˢ Ω) :=
    hc.comp_continuousOn (continuousOn_fst.prodMk (hRt.comp continuousOn_snd fun w hw => hw.2))
  have h₃ := (hg.continuousOn_tangentMapWithin le_rfl hO.uniqueMDiffOn).comp hT
    (fun w _ => hGO w.1 _)
  have h₄ : ContinuousOn (fun w : S × X => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Z)
      (tangentMapWithin J 𝓘(ℝ, Z) g O
        (tangentMap I₁ J (G w.1) (tangentMap 𝓘(ℝ, X) I₁ R ⟨w.2, v⟩)))).2) (univ ×ˢ Ω) :=
    continuous_snd.comp_continuousOn
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Z)).continuous.comp_continuousOn h₃)
  refine h₄.congr fun w hw => ?_
  have hq : w.2 ∈ Ω := hw.2
  have hRd : MDifferentiableAt 𝓘(ℝ, X) I₁ R w.2 :=
    (hR.contMDiffAt (hΩ.mem_nhds hq)).mdifferentiableAt one_ne_zero
  have hGd : MDifferentiableAt I₁ J (G w.1) (R w.2) := (hG w.1).mdifferentiableAt one_ne_zero
  have hgd : MDifferentiableAt J 𝓘(ℝ, Z) g (G w.1 (R w.2)) :=
    (hg.contMDiffAt (hO.mem_nhds (hGO _ _))).mdifferentiableAt one_ne_zero
  have h₅ := tangentMap_comp_at (⟨w.2, v⟩ : TangentBundle 𝓘(ℝ, X) X)
    (g := g ∘ G w.1) (f := R) (hgd.comp (R w.2) hGd) hRd
  have h₆ := tangentMap_comp_at (tangentMap 𝓘(ℝ, X) I₁ R ⟨w.2, v⟩)
    (g := g) (f := G w.1) hgd hGd
  have h₇ : (tangentMap 𝓘(ℝ, X) 𝓘(ℝ, Z) ((g ∘ G w.1) ∘ R) ⟨w.2, v⟩).2 =
      fderiv ℝ ((g ∘ G w.1) ∘ R) w.2 v := by
    change (show Z from mfderiv 𝓘(ℝ, X) 𝓘(ℝ, Z) ((g ∘ G w.1) ∘ R) w.2 v) = _
    rw [mfderiv_eq_fderiv]
    rfl
  refine h₇.symm.trans ?_
  dsimp only
  rw [h₅.trans h₆, tangentMapWithin_eq_tangentMap (p := tangentMap I₁ J (G w.1)
    (tangentMap 𝓘(ℝ, X) I₁ R ⟨w.2, v⟩)) (hO.uniqueMDiffOn _ (hGO _ _)) hgd]
  rfl

end Novikov.WallSurgery.Odd
