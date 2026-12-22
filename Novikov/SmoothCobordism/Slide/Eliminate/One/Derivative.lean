module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.Orbits
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Path
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Cover
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Interior
public import Novikov.SmoothCobordism.Slide.Orbit

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem injective_mfderiv_of_hitPoint {g₁ : c.MorseFunction} (η₁ : g₁.GradientLikeField) {b : ℝ}
    (L₁ : g₁.Level b) {γ₁ : HandleSphere 2 → L₁.manifold}
    (hγs : ContMDiff (𝓡 1) (manifoldModel (k + 1)) ∞ γ₁)
    (hγd : ∀ θ, Injective (mfderiv (𝓡 1) (manifoldModel (k + 1)) γ₁ θ))
    {γ : HandleSphere 2 → c.total} (hγ : ContMDiff (𝓡 1) (cobordismModel (k + 1)) ∞ γ)
    (hhit : ∀ θ, γ θ ∈ hitSet η₁ b) (hback : ∀ θ, hitPoint η₁ b (γ θ) = L₁.incl (γ₁ θ))
    (θ : HandleSphere 2) : Injective (mfderiv (𝓡 1) (cobordismModel (k + 1)) γ θ) := by
  have h1 := mfderiv_comp (I' := manifoldModel (k + 1)) (I'' := cobordismModel (k + 1)) θ
    (g := L₁.incl) (f := γ₁) (L₁.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
    (hγs.mdifferentiableAt (by simp))
  have h3 : Injective (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) L₁.incl
      (γ₁ θ)) :=
    (L₁.isSmoothEmbedding.isImmersion.isImmersionOfComplement_complement _).mfderiv_injective
      (by simp)
  have h2 := mfderiv_comp (I' := cobordismModel (k + 1)) (I'' := cobordismModel (k + 1)) θ
    (g := hitPoint η₁ b) (f := γ)
    (((contMDiffOn_hitPoint η₁ b).contMDiffAt
      ((isOpen_hitSet η₁ b).mem_nhds (hhit θ))).mdifferentiableAt (by simp))
    ((hγ θ).mdifferentiableAt (by simp))
  have h4 : hitPoint η₁ b ∘ γ = L₁.incl ∘ γ₁ := funext hback
  rw [h4] at h2
  intro v v' e
  refine hγd θ (h3 ?_)
  refine (DFunLike.congr_fun h1 v).symm.trans (Eq.trans ?_ (DFunLike.congr_fun h1 v'))
  exact (DFunLike.congr_fun h2 v).trans ((congrArg (mfderiv (cobordismModel (k + 1))
    (cobordismModel (k + 1)) (hitPoint η₁ b) (γ θ)) e).trans (DFunLike.congr_fun h2 v').symm)

end Novikov.SmoothCobordism.Slide
