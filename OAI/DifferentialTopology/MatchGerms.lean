module

public import OAI.DifferentialTopology.MatchingFrames
public import OAI.DifferentialTopology.MovingPoints
public import OAI.DifferentialTopology.Thickenings
public import OAI.DifferentialTopology.LinearGroupComponents
public import OAI.DifferentialTopology.DiscreteSources

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {U : Set Y}

omit [SmoothRetract X] in
lemma HomotopicOn.single {x:X}{A:E→L[ℝ] E}(m:A.IsInvertible)(s:detSign A=1) :
    HomotopicOn (1:X→E→L[ℝ] E) (fun _=>A) {x} (isomorphismLocus E E):=
 detSign_homotopicOn (iso_one _) m (s.trans (detSign_one E).symm)

lemma pointed {f g : E → Y}
    (a : LocalDiffeoAt f 0) (b : LocalDiffeoAt g 0) (e : f 0 = g 0)
    (s:detSign (inverseDifferential f 0 ∘L differential g 0)=1)(u:U∈𝓝 (f 0)):
    AmbientIsotopicOn f g {0} U ∅ := by
 let := discreteRetract Unit
 let c (_ : Unit) := f 0
 have d := (inverseGerms_prod_discrete () (0 : E)).flip
 have h (r : E → Y) (m : LocalDiffeoAt r 0) (e : r 0 = f 0) :
     ThickeningAt (r ∘ Prod.snd) c () := ⟨d.localDiffeoAt.join m, Filter.Eventually.of_forall fun _ => e⟩
 have i := h f a rfl
 have j := h g b e.symm

 have p:frameTransition (g∘Prod.snd) (f∘Prod.snd) ()=inverseDifferential f 0 ∘L differential g 0:=by
   apply ContinuousLinearMap.ext; intro v
   rw[frameTransition_eq, normalCoordinate_eq, d.localDiffeoAt.inv_comp a, d.inverseDifferential_eq]
   simp[verticalDifferential, differentialProc, tangentProjection_eq_id]
 obtain ⟨r, m, y, z⟩ := isotopy_of_frames (K := {()}) isCompact_singleton (fun _ _ => i) (fun _ _ => j)
     (injOn_singleton ..) (U := U)
     (by rw[image_singleton, nhdsSet_singleton]; exact u)
     ((HomotopicOn.single (j.invert i) (p.symm ▸ s)).congrNear (fun _ _ => rfl) (fun _ _ => rfl))
 refine ⟨r, m, y,?_⟩
 rw[nhdsSet_singleton]
 rw[singleton_prod_singleton, nhdsSet_singleton] at z
 exact z.comp_tendsto ((continuousAt_const (x := (0 : E)) (y := ())).prodMk continuousAt_id)

section
variable {x : X} {f g : X → Y}

end

end DifferentialTopology

end

end

end OAI
