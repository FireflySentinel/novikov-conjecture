module

public import Novikov.BottReducedNaturality

@[expose] public section

noncomputable section

namespace Novikov.Cut

open BottPeriodicity

variable {R S : Type*} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R]
  [ContinuousStar R] [NormedStarGroup R] [NormedRing S] [NormedAlgebra ℂ S]
  [StarRing S] [StarModule ℂ S] [ContinuousStar S] [NormedStarGroup S]

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [NormedStarGroup R] [NormedAlgebra ℂ S] [StarModule ℂ S] [NormedStarGroup S] in
theorem functionStarMap_continuous' (Y : Type*) [TopologicalSpace Y]
    (f : R →⋆ₙ+* S) (hf : Continuous f) : Continuous (functionStarMap Y f hf) :=
  ContinuousMap.continuous_postcomp ⟨f,hf⟩

omit [StarModule ℂ R] [NormedStarGroup R] [StarModule ℂ S] [NormedStarGroup S] in
theorem functionStarMap_smul (Y : Type*) [TopologicalSpace Y]
    (f : R →⋆ₙ+* S) (hf : Continuous f) (hlin : ∀ c : ℂ, ∀ a : R, f (c • a)=c • f a)
    (c : ℂ) (a : C(Y,R)) :
    functionStarMap Y f hf (c • a)=c • functionStarMap Y f hf a := by
  ext y
  exact hlin c (a y)

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [NormedAlgebra ℂ S] [StarModule ℂ S] in
theorem functionStarMap_joinStar (n : ℕ) (f : R →⋆ₙ+* S) (hf : Continuous f) :
    (functionStarMap (Sigma (n+1)) f hf).comp (joinStar n) =
      (joinStar n).comp (functionStarMap Sphere (functionStarMap (Sigma n) f hf)
        (functionStarMap_continuous' (Sigma n) f hf)) := by
  ext a y
  rfl

theorem betaStep_natural (n : ℕ) (f : R →⋆ₙ+* S) (hf : Continuous f)
    (hlin : ∀ c : ℂ, ∀ a : R, f (c • a)=c • f a)
    {δ : ℝ} (hδ : 0<δ) (a : Witt C(Sigma n,R)) :
    Witt.map (functionStarMap (Sigma (n+1)) f hf) (betaStep n hδ a) =
      betaStep n hδ (Witt.map (functionStarMap (Sigma n) f hf) a) := by
  have hnat := DFunLike.congr_fun (betaExterior_natural (functionStarMap (Sigma n) f hf)
    (functionStarMap_continuous' (Sigma n) f hf) (functionStarMap_smul (Sigma n) f hf hlin) hδ) a
  change Witt.map (functionStarMap Sphere (functionStarMap (Sigma n) f hf)
      (functionStarMap_continuous' (Sigma n) f hf)) (betaExterior _ hδ a) =
      betaExterior _ hδ (Witt.map (functionStarMap (Sigma n) f hf) a) at hnat
  unfold betaStep
  simp only [AddMonoidHom.comp_apply]
  rw [← AddMonoidHom.comp_apply,← Witt.map_comp,functionStarMap_joinStar,Witt.map_comp,
    AddMonoidHom.comp_apply,hnat]

theorem betaIteration_natural (n : ℕ) (f : R →⋆ₙ+* S) (hf : Continuous f)
    (hlin : ∀ c : ℂ, ∀ a : R, f (c • a)=c • f a)
    {δ : ℝ} (hδ : 0<δ) (a : Witt R) :
    Witt.map (functionStarMap (Sigma n) f hf) (betaIteration hδ n a) =
      betaIteration hδ n (Witt.map f a) := by
  induction n with
  | zero =>
    simp only [betaIteration]
    rw [← AddMonoidHom.comp_apply,← Witt.map_comp,functionStarMap_constant,Witt.map_comp,AddMonoidHom.comp_apply]
  | succ n ih =>
    simp only [betaIteration,AddMonoidHom.comp_apply]
    rw [betaStep_natural n f hf hlin hδ,ih]

end Novikov.Cut
