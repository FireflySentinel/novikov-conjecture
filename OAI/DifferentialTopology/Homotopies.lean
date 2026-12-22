module

public import OAI.DifferentialTopology.SmoothApproximation

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

abbrev timeInterval := Icc (0 : ℝ) 1
lemma zero_mem_timeInterval : (0 : ℝ) ∈ timeInterval := left_mem_Icc.2 zero_le_one
lemma one_mem_timeInterval : (1 : ℝ) ∈ timeInterval := right_mem_Icc.2 zero_le_one

variable {W X Y Z : Type*}
   [TopologicalSpace W][TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]

structure RelativeHomotopy (a : ℝ×X → Y) (f g : X → Y) (K : Set X) (U : Set Y) (P : Set X) :
    Prop where
 continuousOn : ContinuousOn a (timeInterval ×ˢ K)
 mapsTo : MapsTo a (timeInterval ×ˢ K) U
 initial : EqOn (fun x => a (0, x)) f K
 final : EqOn (fun x => a (1, x)) g K
 fixedOn :∀ t ∈ timeInterval,∀ x ∈ K, x ∈ P → a (t, x) = f x

def HomotopicOn (f g : X → Y) (K : Set X) (U : Set Y) (P : Set X :=∅) : Prop :=
 ∃ a : ℝ×X → Y, RelativeHomotopy a f g K U P

variable {a b : ℝ×X → Y} {f g h : X → Y} {K L : Set X} {U V : Set Y} {P Q : Set X} {t : ℝ}

lemma HomotopicOn.congrNear (v : HomotopicOn f g K U P)
    {f' g'} (c : EqOn f' f K) (d : EqOn g' g K) : HomotopicOn f' g' K U P :=
 let ⟨h, w⟩ := v
 ⟨h, w.continuousOn, w.mapsTo, w.initial.trans c.symm, w.final.trans d.symm, fun _ r _ m n => (w.fixedOn _ r _ m n).trans (c m).symm⟩

end DifferentialTopology

end

end

end OAI

namespace ContinuousOn


end ContinuousOn
