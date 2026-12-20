module

public import Novikov.ProjectionSampling
public import Novikov.ProjectionSampleAdjoint
public import Novikov.FlatEndpointSample
public import Novikov.SampleTransfer

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut Sampling Filter IntegratedWords Matrix HermitianFormData
open scoped Matrix.Norms.Operator Topology Novikov.Cut Classical

variable {G A : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [α.PreservesStar]
    (b : HermitianForm (CutAlgebra α)) (P : InitialProjection b norm)
    (S : ProjectionSampling α (OriginalIndex b))

local notation "Jb" => (freeHyperbolicPairing (ι:=Fin b.size) (R:=ℂ))

omit [Countable G] [DecidableEq G] in
theorem initial_scalarPairing :
    P.pᴴ * Moment.scalarPairing Jb = Moment.scalarPairing Jb * P.p := by
  rw [scalar_freePairing]
  exact P.orthogonal

theorem projection_samplePath (hS : S.IsSampling P.p P.κ₀)
    (hball : ∀ n : ℕ, (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite) :
    letI := S.sizes
    letI := S.dec
    ∀ᶠ n : ℕ in atTop, SamplePath b P S.hδ (P.κ₀/12) S.ζ S.sample flatTime n := by
  let := S.sizes
  let := S.dec
  have ho := initial_scalarPairing b P
  filter_upwards [hS.good] with n hn
  obtain ⟨h,hV,_,hcont,_,hd⟩ := hn
  refine samplePath_of_blocks b P S.hδ S.V flatTime n hcont (fun t => (hd t).2.1) ?_ ?_
  · intro t
    rw [hV]
    have hh := S.W.sampledBlocks_orthogonal h (S.hδ n) hS.rep Jb freeHyperbolicPairing_star
      freeHyperbolicPairing_sq ho P.idem t (hS.bounds.grade t)
    rw [transferPairing,scalarLift_freePairing] at hh
    exact hh
  · rw [hV]
    have hf := ProjectionWeightedProduct.sampledBlocks_flat h (S.hδ n) S.W hS.rep Jb
      freeHyperbolicPairing_star freeHyperbolicPairing_sq ho P.idem P.moment (hball n)
      (fun ⟨i,j,a⟩ => hS.bounds.entry i j a)
    rw [scalar_freePairing] at hf
    exact hf

instance projectionPathTime_preconnected : PreconnectedSpace ProjectionPathTime :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc

theorem projection_curvedExpansion (hS : S.IsSampling P.p P.κ₀) :
    letI := S.sizes
    letI := S.dec
    ∀ᶠ n : ℕ in atTop, SampleExpansion b P S.hδ (P.κ₀/12) S.ζ S.γ (S.c/2) S.N n (S.sample n curvedTime) := by
  let := S.sizes
  let := S.dec
  filter_upwards [hS.good] with n hn
  obtain ⟨h,hV,hosc,_,_,hd⟩ := hn
  have he := (hd curvedTime).2.2
  unfold ProjectionSampling.sample at he ⊢
  rw [hV] at he ⊢
  refine sampleExpansion_of_blocks b P S.hδ h (S.W.sampledBlocks h (S.hδ n) curvedTime)
    (fun i j g => weightedGrade curvedTime g (S.W.terms i j)) he hosc
    (fun _ _ _ => weightedGrade_admissible _ _ _) (hS.bounds.grade curvedTime)
    (fun i j g => weightedGrade_normal _ g (S.W.normalTerms i j)) ?_
  intro i j
  let τ : Set.Icc (0:ℝ) 1 := ⟨1,by norm_num⟩
  have ht : projectionConnectionTime curvedTime = τ := by
    apply Subtype.ext
    norm_num [projectionConnectionTime,curvedTime,τ]
  simp only [ProjectionWeightedProduct.sampledBlocks,add_sub_cancel_left,
    ProjectionWeightedProduct.sampledDifference,Matrix.of_apply,ProjectionWeightedProduct.sampleTermAt,ht]
  exact (h.sample_grade_sum (S.hδ n) τ curvedTime (S.W.terms i j) (S.W.normalTerms i j)
    (hS.bounds.grade curvedTime i j) (sampleParityMatrix (sampleDegree S.hδ n))).symm

end Novikov.PathCalculus
