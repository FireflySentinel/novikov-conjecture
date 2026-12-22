module

public import Novikov.HomotopySphere.Framed.Obstruction.FramedParallel.Continuity

@[expose] public section

noncomputable section

open Matrix Function Set Topology Filter Bundle Module Metric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel)

variable {n m : ℕ} {M : OrientedHomotopySphere.{u} n}
  (DA : GaussDatum (closedModel n) M.space (m+1) (n+(m+1)))

theorem hasFrame_tubeFrameProj_prodMap (hn : 1 ≤ n) :
    Framed.HasFrame (EuclideanSpace ℝ (Fin (n+1+m))) fun x => (tubeFrameProj DA x).prodMap
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) := by
  have hloc := continuous_tubeFrameProj_tubeFrameRest DA hn
  set V := EuclideanSpace ℝ (Fin (n+(m+1))) with hV
  set split : EuclideanSpace ℝ (Fin (n+1+m)) ≃L[ℝ] V :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin]
      change n+1+m = finrank ℝ (EuclideanSpace ℝ (Fin (n+(m+1))))
      rw [finrank_euclideanSpace_fin]
      omega) with hsplit
  refine ⟨fun x => ((tubeFrameProj DA x).prod (tubeFrameRest DA x)).comp (split : _ →L[ℝ] V), ?_,
    fun x => ?_, fun x => ?_⟩
  · exact ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      (hloc.1.prodMk hloc.2)).clm_comp continuous_const
  · change Function.Injective (((tubeFrameProj DA x).prod (tubeFrameRest DA x) :
        V → V × EuclideanSpace ℝ (Fin m)) ∘ (split : EuclideanSpace ℝ (Fin (n+1+m)) → V))
    refine Function.Injective.comp ?_ split.injective
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    obtain ⟨h2, h3⟩ := Prod.mk.inj hu
    change tubeFrameProj DA x u = 0 at h2
    change frameTail m ((tubeFrameEquiv DA x).symm u).2 = 0 at h3
    rw [tubeFrameProj_apply] at h2
    have h4 : frameKeep n m ((tubeFrameEquiv DA x).symm u) = 0 :=
      (tubeFrameEquiv DA x).injective (h2.trans (map_zero _).symm)
    obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    have h7 : (tubeFrameEquiv DA x).symm u = 0 := by
      refine Prod.ext h5 ?_
      change frameOne m (fun _ => ((tubeFrameEquiv DA x).symm u).2 0) = 0 at h6
      rw [← frameOne_add_frameLift_frameTail m ((tubeFrameEquiv DA x).symm u).2, h6, h3, map_zero,
        add_zero]
      rfl
    have h8 := congrArg (tubeFrameEquiv DA x) h7
    rwa [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h8
  · apply Subset.antisymm
    · rintro _ ⟨y, rfl⟩
      refine ⟨((tubeFrameProj DA x (split y)), tubeFrameRest DA x (split y)), Prod.ext ?_ rfl⟩
      exact DFunLike.congr_fun (tubeFrameProj_mul_self DA x) (split y)
    · rintro _ ⟨⟨u, c⟩, rfl⟩
      refine ⟨split.symm (tubeFrameProj DA x u + tubeFrameEquiv DA x (0, frameLift m c)), ?_⟩
      change (((tubeFrameProj DA x).prod (tubeFrameRest DA x))
        (split (split.symm (tubeFrameProj DA x u + tubeFrameEquiv DA x (0, frameLift m c))))) =
        (tubeFrameProj DA x u, c)
      rw [ContinuousLinearEquiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · change tubeFrameProj DA x (tubeFrameProj DA x u + tubeFrameEquiv DA x (0, frameLift m c)) =
          tubeFrameProj DA x u
        have h2 : tubeFrameProj DA x (tubeFrameEquiv DA x (0, frameLift m c)) = 0 := by
          rw [tubeFrameProj_apply, ContinuousLinearEquiv.symm_apply_apply, frameKeep_frameLift,
            map_zero]
        rw [map_add, h2, add_zero]
        exact DFunLike.congr_fun (tubeFrameProj_mul_self DA x) u
      · change frameTail m ((tubeFrameEquiv DA x).symm
          (tubeFrameProj DA x u + tubeFrameEquiv DA x (0, frameLift m c))).2 = c
        rw [map_add, tubeFrameProj_apply, ContinuousLinearEquiv.symm_apply_apply,
          ContinuousLinearEquiv.symm_apply_apply]
        change frameTail m (frameOne m (fun _ => ((tubeFrameEquiv DA x).symm u).2 0) +
          frameLift m c) = c
        rw [map_add, frameTail_frameOne, frameTail_frameLift, zero_add]

theorem hasFrame_tubeFrameProj (hn : 1 ≤ n) :
    Framed.HasFrame (EuclideanSpace ℝ (Fin (n+1))) (tubeFrameProj DA) :=
  Framed.hasFrame_of_hasFrame_prod_euclidean (closedModel n) (k := n+1)
    (by rw [finrank_fin_fun]; omega) m (tubeFrameProj DA) (tubeFrameProj_mul_self DA)
    (hasFrame_tubeFrameProj_prodMap DA hn)

end Novikov.HomotopySphere
