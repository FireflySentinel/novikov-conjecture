module

public import OAI.DifferentialTopology.Thickenings
public import OAI.DifferentialTopology.Homotopies

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section
variable {x : X} {f : X → Y} {j : X×E → Y}

def changeNormalFrame (j:X×E→Y)(M:X→F→L[ℝ] E) (p:X×F) : Y:=j (p.1, M p.1 p.2)
omit [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] in
@[simp] lemma changeNormalFrame_zero (M:X→F→L[ℝ] E)(x:X): changeNormalFrame j M (x,0)=j (x,0):=by simp[changeNormalFrame]

namespace ThickeningAt
variable (a:ThickeningAt j f x){M:X→F→L[ℝ] E}(m:SmoothAt M x)
include a

lemma frameTransition_changeNormalFrame (M:X→F→L[ℝ] E): frameTransition
    (DifferentialTopology.changeNormalFrame j M) j x=M x:=by
 apply ContinuousLinearMap.ext; intro v
 rw[frameTransition_eq, verticalDifferential]
 have s := a.smoothAt.right
 show normalCoordinate j x (differential ((fun u => j (x, u)) ∘ M x) 0 v) = M x v
 rw[differential_apply_comp (SmoothAt.lin (M x) 0) (by rw[map_zero]; exact s), map_zero]
 simp only [differentialProc]
 exact a.normalCoordinate_verticalDifferential _

include m
lemma tilt (u : (M x).IsInvertible) : ThickeningAt
    (DifferentialTopology.changeNormalFrame j M) f x := by
 apply a.relative
 · have p := a.smoothAt
   unfold DifferentialTopology.changeNormalFrame
   exact SmoothAt.comp (by simpa using p) (by fun_prop)
 · simp; exact a.agreesOnZero
 rw [a.frameTransition_changeNormalFrame]; exact u
end ThickeningAt

lemma mix_at {g : X → Y} {b : X → ℝ}
    (a : SmoothAt f x) (d : SmoothAt g x) (e : f x = g x) (q : SmoothAt b x) :
    SmoothAt (fun x => interpolatePoints (b x) (f x) (g x)) x :=
 ((q.mk a).mk d).thenComp (g := interpolateTriple) (by simpa only [e] using mix_smoothAt (g x) (b x))

lemma differential_apply_mix_at {g : X → Y} {b : X → ℝ}
    (a : SmoothAt f x) (d : SmoothAt g x) (e : f x = g x) (q : SmoothAt b x) (v : Ambient X) :
    differential (fun x => interpolatePoints (b x) (f x) (g x)) x v =
    differential f x v+b x • (differential g x v-differential f x v) := by
 have : Nonempty Y := ⟨f x⟩
 let p (x : X) : Ambient Y := embed (f x)+b x • (embed (g x)-embed (f x))
 have s : SmoothAt p x := by unfold p; fun_prop
 have i : p x = embed (f x) := by simp[p, e]
 change differential (retract (X := Y) ∘ p) x v = _
 rw[differential_apply_comp s (by rw[i]; exact SmoothAt.smooth_retract (f x)), i, d_retract]
 simp only[p, differentialProc, a.project_differential, map_add, map_smul, map_sub]
 rw[e, d.project_differential v, sub_self, smul_zero, add_zero]
 rw[d.project_differential]

lemma ThickeningAt.combine {h l : X×F → Y} {b : X×F → ℝ}
    (a : ThickeningAt j f x) (c : ThickeningAt h f x) (d : ThickeningAt l f x)
    (e : frameTransition h j x = frameTransition l j x) (q : SmoothAt b (x, 0)) :
    let g := fun z => interpolatePoints (b z) (h z) (l z)
    ThickeningAt g f x ∧ frameTransition g j x = frameTransition h j x := by
 intro g
 have i : h (x, 0) = l (x, 0) := c.apply_zero.trans d.apply_zero.symm
 have s : SmoothAt g (x, 0) := mix_at c.smoothAt d.smoothAt i q
 have r : frameTransition g j x = frameTransition h j x := by
   apply ContinuousLinearMap.ext; intro v
   rw[frameTransition_eq, verticalDifferential_eq s]
   unfold g
   rw[differential_apply_mix_at c.smoothAt d.smoothAt i q,←verticalDifferential_eq c.smoothAt,←verticalDifferential_eq d.smoothAt, map_add, map_smul, map_sub,
      ←frameTransition_eq,←frameTransition_eq, e, sub_self, smul_zero, add_zero]
 exact ⟨a.relative s
       (by filter_upwards[c.agreesOnZero, d.agreesOnZero] with y m n using
            show interpolatePoints _ _ _ = _ from by rw[m, n, interpolatePoints_same])
       (r.symm ▸ c.invert a), r⟩
end

section
variable {x : X} {f : X → Y} {K L : Set X} {j : X×E → Y} {h g : X×F → Y}

end

end DifferentialTopology

end

end

end OAI
