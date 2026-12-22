module

public import Novikov.TransverseAd
public import Novikov.ThomStabilization

@[expose] public section

noncomputable section

open Set Function CategoryTheory Matrix OAI.Topology.SingularHomology OAI.Analysis
open scoped Simplicial Classical

namespace Novikov

variable {q k m : ℕ} {Y : Type} [TopologicalSpace Y]

theorem ThomSpace.vector_stabilize (t : ThomSpace q k Y) :
    ThomSpace.vector (ThomSpace.stabilize q k Y t) = stableVector q (ThomSpace.vector t) := by
  induction t using Quotient.inductionOn with
  | h a =>
    rcases a with p | u
    · change (if ‖p.1.1.2‖ = 1 then 0
          else frameMap ((stabilizationFrame q).1 * p.1.1.1) p.1.1.2) =
        stableVector q (if ‖p.1.1.2‖ = 1 then 0 else frameMap p.1.1.1 p.1.1.2)
      split
      · exact (map_zero _).symm
      · rw [frameMap_mul]
        rfl
    · have e₁ : ThomSpace.vector (ThomSpace.stabilize q k Y
          (ThomSpace.mk (Sum.inr u))) = 0 := ite_eq_left trivial
      have e₂ : ThomSpace.vector (ThomSpace.mk (Sum.inr u) : ThomSpace q k Y) = 0 := ite_eq_left trivial
      exact e₁.trans ((map_zero (stableVector q)).symm.trans (congrArg (stableVector q) e₂.symm))

theorem ThomSpace.projection_stabilize (t : ThomSpace q k Y) :
    ThomSpace.projection (ThomSpace.stabilize q k Y t) =
      (stableVector q).comp ((ThomSpace.projection t).comp
        (frameMap (stabilizationFrame q).1.transpose)) := by
  have zero : (0 : EuclideanSpace ℝ (Fin (q+1)) →L[ℝ] EuclideanSpace ℝ (Fin (q+1))) =
      (stableVector q).comp ((0 : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q)).comp
        (frameMap (stabilizationFrame q).1.transpose)) := by
    rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  induction t using Quotient.inductionOn with
  | h a =>
    rcases a with p | u
    · change (if ‖p.1.1.2‖ = 1 then 0
          else frameProjection ((stabilizationFrame q).1 * p.1.1.1)) =
        (stableVector q).comp ((if ‖p.1.1.2‖ = 1 then 0
          else frameProjection p.1.1.1).comp (frameMap (stabilizationFrame q).1.transpose))
      split
      · exact zero
      · unfold frameProjection
        rw [transpose_mul, frameMap_mul, frameMap_mul]
        rfl
    · have e₁ : ThomSpace.projection (ThomSpace.stabilize q k Y
          (ThomSpace.mk (Sum.inr u))) = 0 := ite_eq_left trivial
      have e₂ : ThomSpace.projection (ThomSpace.mk (Sum.inr u) : ThomSpace q k Y) = 0 :=
        ite_eq_left trivial
      exact e₁.trans (zero.trans (congrArg (fun P : EuclideanSpace ℝ (Fin q) →L[ℝ]
          EuclideanSpace ℝ (Fin q) => (stableVector q).comp
            (P.comp (frameMap (stabilizationFrame q).1.transpose))) e₂.symm))

theorem ThomSpace.label_stabilize [Nonempty Y] (t : ThomSpace q k Y) :
    ThomSpace.label (ThomSpace.stabilize q k Y t) = ThomSpace.label t := by
  induction t using Quotient.inductionOn with
  | h a =>
    rcases a with p | u <;> rfl

theorem isTransverseSimplex_stabilize (τ : C(Simplex m, ThomSpace q k Y))
    (h : IsTransverseSimplex τ) :
    IsTransverseSimplex ((ThomSpace.stabilize q k Y).comp τ) := by
  refine ⟨?_, fun {r} F c hc h0 => ?_⟩
  · obtain ⟨ε, hε, hp⟩ := h.product
    exact ⟨ε, hε, fun i x y hx hy hxy =>
      congrArg (ThomSpace.stabilize q k Y) (hp i x y hx hy hxy)⟩
  · let S := stableVector q
    let T := frameMap (stabilizationFrame q).1.transpose
    have hTS (v : EuclideanSpace ℝ (Fin q)) : T (S v) = v := stableVector_adjoint v
    obtain ⟨U, hU, hcU, hP, hV, hsurj⟩ := h.transverse F c hc
      ((ThomSpace.height_stabilize _).symm.trans h0)
    have eP : coordinateProjection ((ThomSpace.stabilize q k Y).comp τ) F =
        fun z => S.comp ((coordinateProjection τ F z).comp T) :=
      funext fun z => ThomSpace.projection_stabilize _
    have eV : coordinateVector ((ThomSpace.stabilize q k Y).comp τ) F =
        fun z => S (coordinateVector τ F z) :=
      funext fun z => ThomSpace.vector_stabilize _
    have eF : (fun z => coordinateProjection ((ThomSpace.stabilize q k Y).comp τ) F z
          (coordinateVector ((ThomSpace.stabilize q k Y).comp τ) F z)) =
        S ∘ fun z => coordinateProjection τ F z (coordinateVector τ F z) := by
      funext z
      rw [eP, eV]
      change S (coordinateProjection τ F z (T (S (coordinateVector τ F z)))) = _
      rw [hTS]
      rfl
    refine ⟨U, hU, hcU, ?_, ?_, fun y hy => ?_⟩
    · rw [eP]
      exact contDiffOn_const.clm_comp (hP.clm_comp contDiffOn_const)
    · rw [eV]
      exact S.contDiff.comp_contDiffOn hV
    · rw [eP] at hy
      change S (coordinateProjection τ F c (T y)) = y at hy
      have hTy : coordinateProjection τ F c (T y) = T y := by
        conv_rhs => rw [← hy]
        rw [hTS]
      obtain ⟨u, hu⟩ := hsurj (T y) hTy
      have hd : DifferentiableAt ℝ
          (fun z => coordinateProjection τ F z (coordinateVector τ F z)) c :=
        ((hP.clm_apply hV).contDiffAt (hU.mem_nhds hcU)).differentiableAt (by simp)
      refine ⟨u, ?_⟩
      rw [eF, (S.hasFDerivAt.comp c hd.hasFDerivAt).fderiv]
      change S (fderiv ℝ (fun z => coordinateProjection τ F z (coordinateVector τ F z)) c u) = y
      rw [hu, ← hTy]
      exact hy

end Novikov
