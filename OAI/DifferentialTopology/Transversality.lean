module

public import OAI.DifferentialTopology.DoublePoints

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {W X Y Z P : Type}
 [TopologicalSpace W] [SmoothRetract W] [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z] [TopologicalSpace P] [SmoothRetract P]

structure TransverseAt (f : X → Z) (g : Y → Z) (x : X) (y : Y) : Prop where
 sameImage : f x = g y
 smoothLeft : SmoothAt f x
 smoothRight : SmoothAt g y
 spansTangent : ∀ w ∈ tangentSpace (f x),∃ u v, differential f x u - differential g y v = w

variable {f f': X → Z} {g g': Y → Z} {x : X} {y : Y}

lemma TransverseAt.transverseCoincidence_prod (a : TransverseAt f g x y) :
    TransverseCoincidence (fun u : X×Y => f u.1) (fun u : X×Y => g u.2) (x, y) := by
 refine ⟨a.sameImage, (SmoothAt.fst _).thenComp a.smoothLeft, (SmoothAt.snd _).thenComp a.smoothRight, fun w m =>?_⟩
 obtain ⟨u, v, t⟩ := a.spansTangent w m
 use (u, v)
 have h := a.smoothLeft; have i := a.smoothRight
 simp only [differentialProc]
 rw [a.smoothLeft.differential_project, a.smoothRight.differential_project]
 exact t

lemma TransverseCoincidence.transverse
    (a : TransverseCoincidence (fun u : X×Y => f u.1) (fun u => g u.2) (x, y)) :
    TransverseAt f g x y := by
 have h : SmoothAt f x := a.smoothLeft.left
 have i : SmoothAt g y := a.smoothRight.right
 refine ⟨a.sameImage, h, i, fun w m =>?_⟩
 obtain ⟨⟨u, v⟩, e⟩ := a.surjectiveDifference w m
 simp only [differentialProc] at e
 exact ⟨_, _, e⟩

lemma TransverseAt.size_le (a : TransverseAt f g x y) : localDim
    (f x) ≤ localDim x+localDim y := by rw [←localDim_split (x, y)]; exact a.transverseCoincidence_prod.size_le

end DifferentialTopology

end

end

end OAI

namespace IsCompact


end IsCompact
