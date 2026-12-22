module

public import Novikov.HomotopySphere.Framed.Obstruction.FramedParallel.RangeEq
public import Novikov.HomotopySphere.Framed.Obstruction.FramedParallel.Sphere
public import Novikov.HomotopySphere.Framed.Obstruction.FramedParallel.TubeDatum
public import Novikov.HomotopySphere.Framed.Obstruction.FramedParallel.Frame

@[expose] public section

noncomputable section

open Matrix Function Set Topology Filter Bundle Module Metric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel)

variable {n : ℕ} {M : OrientedHomotopySphere.{u} n}

theorem isSParallelizable_of_framedEmbedding {k : ℕ} (hn : 1 ≤ n) (F : FramedEmbedding M k)
    (hk : 1 ≤ k) : IsSParallelizable M.toCompactManifold := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
  set DA := framedTubeDatum F with hDA
  set D : GaussDatum (closedModel n) M.space 1 (n+(m+1)) :=
    ⟨fun x => (DA.toFun x).comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prodMap (frameOne m)),
      fun x a b hab => by
        obtain ⟨h2, h3⟩ := Prod.mk.inj (DA.injective x hab)
        exact Prod.ext h2 (injective_frameOne m h3), by
      have hw : Continuous fun p : TangentBundle (closedModel n) M.space × (Fin 1 → ℝ) =>
          (p.1, frameOne m p.2) :=
        continuous_fst.prodMk ((frameOne m).continuous.comp continuous_snd)
      exact DA.continuous_toFun.comp hw⟩ with hD
  set e := EuclideanSpace.equiv (Fin (n+(m+1))) ℝ with he
  obtain ⟨E, hE⟩ := hasFrame_tubeFrameProj DA hn
  refine isSParallelizable_of_range_eq hn D
    (fun x => (e : EuclideanSpace ℝ (Fin (n+(m+1))) →L[ℝ] (Fin (n+(m+1)) → ℝ)).comp (E x))
    (continuous_const.clm_comp hE.continuous) (fun x => e.injective.comp (hE.injective x))
    fun x => ?_
  change range (e ∘ E x) = range fun z : (Fin n → ℝ) × (Fin 1 → ℝ) =>
    DA.toFun x (z.1, frameOne m z.2)
  rw [range_comp, hE.range_eq x]
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨(((tubeFrameEquiv DA x).symm u).1, fun _ => ((tubeFrameEquiv DA x).symm u).2 0), ?_⟩
    change DA.toFun x (frameKeep n m ((tubeFrameEquiv DA x).symm u)) = e (tubeFrameProj DA x u)
    rw [tubeFrameProj_apply, tubeFrameEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
  · rintro _ ⟨⟨v, a⟩, rfl⟩
    refine ⟨tubeFrameEquiv DA x (v, frameOne m a), ⟨tubeFrameEquiv DA x (v, frameOne m a), ?_⟩, ?_⟩
    · have h2 : frameKeep n m (v, frameOne m a) = (v, frameOne m a) := by
        refine Prod.ext rfl ?_
        change frameOne m (fun _ => frameOne m a 0) = frameOne m a
        refine congrArg (frameOne m) (funext fun j => ?_)
        rw [Subsingleton.elim j 0]
        exact frameOne_zero m a
      rw [tubeFrameProj_apply, ContinuousLinearEquiv.symm_apply_apply, h2]
    · rw [tubeFrameEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

end Novikov.HomotopySphere
