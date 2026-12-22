module

public import Novikov.HomotopySphere.Framed.Obstruction.Gauss
public import Novikov.HomotopySphere.SphereLemmas
public import Novikov.HomotopySphere.Framed.Parallelizable.NormalFrame

@[expose] public section

noncomputable section

open Matrix Function Set Topology Filter Bundle Module Metric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel)

variable {n : ℕ} {M : OrientedHomotopySphere.{u} n}

def framedTubeDatum {k : ℕ} (F : FramedEmbedding M k) :
    GaussDatum (closedModel n) M.space k (n+k) :=
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hld := F.isSmoothOpenEmbedding.isLocalDiffeomorph
  ⟨fun x => mfderiv ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n+k) → ℝ) F.tube (x, 0),
    fun x => ((hld (x, 0)).mfderivToContinuousLinearEquiv h1).injective, by
    have h2 := (hld.contMDiff).continuous_tangentMap (mod_cast le_top)
    have h3 : Continuous fun p : TangentBundle (closedModel n) M.space × (Fin k → ℝ) =>
        (equivTangentBundleProd (closedModel n) M.space 𝓘(ℝ, Fin k → ℝ) (Fin k → ℝ)).symm
          (p.1, (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin k → ℝ)).symm (0, p.2)) :=
      (contMDiff_equivTangentBundleProd_symm (I := closedModel n)
        (I' := 𝓘(ℝ, Fin k → ℝ)) (M := M.space) (M' := Fin k → ℝ) (n := 0)).continuous.comp
        (continuous_fst.prodMk
          ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin k → ℝ)).symm.continuous.comp
            (continuous_const.prodMk continuous_snd)))
    exact continuous_snd.comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin (n+k) → ℝ)).continuous.comp (h2.comp h3))⟩

end Novikov.HomotopySphere
