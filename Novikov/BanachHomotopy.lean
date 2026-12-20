module

public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Topology.ContinuousMap.Star
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

open Convexity
open scoped unitInterval

namespace Novikov.Banach

variable {ι κ : Type*}

def simplexPush (a : ι → κ) : C(StdSimplex ℝ ι,StdSimplex ℝ κ) :=
  ⟨StdSimplex.map a,StdSimplex.continuous_map ℝ a⟩

def simplexParameter (a : ι → Fin 2) : C(StdSimplex ℝ ι,I) :=
  ⟨fun x => StdSimplex.homeomorphI (x.map a),
    StdSimplex.homeomorphI.continuous.comp (StdSimplex.continuous_map ℝ a)⟩

theorem simplexParameter_comp (a : ι → κ) (b : κ → Fin 2) (x : StdSimplex ℝ ι) :
    simplexParameter b (simplexPush a x)=simplexParameter (b ∘ a) x := by
  change StdSimplex.homeomorphI ((x.map a).map b)=StdSimplex.homeomorphI (x.map (b ∘ a))
  rw [StdSimplex.map_comp]

theorem simplexParameter_constant_zero (x : StdSimplex ℝ ι) : simplexParameter (fun _ => 0) x=0 := by
  change StdSimplex.homeomorphI (x.map (fun _ => 0))=0
  rw [StdSimplex.map_const,StdSimplex.homeomorphI_single_zero]

theorem simplexParameter_constant_one (x : StdSimplex ℝ ι) : simplexParameter (fun _ => 1) x=1 := by
  change StdSimplex.homeomorphI (x.map (fun _ => 1))=1
  rw [StdSimplex.map_const,StdSimplex.homeomorphI_single_one]

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A]
  [Ring B] [StarRing B] [Algebra ℂ B]
  [TopologicalSpace B] [IsTopologicalRing B] [ContinuousConstSMul ℂ B] [ContinuousStar B]

def simplexHomotopy (H : A →⋆ₐ[ℂ] C(I,B)) (hH : Continuous H) (b : ι → Fin 2) :
    C(StdSimplex ℝ ι,A) →⋆ₐ[ℂ] C(StdSimplex ℝ ι,B) where
  toFun f :=
    ⟨fun x => H (f x) (simplexParameter b x),
      continuous_eval.comp ((hH.comp f.continuous).prodMk (simplexParameter b).continuous)⟩
  map_zero' := ContinuousMap.ext fun _ => by simp
  map_one' := ContinuousMap.ext fun _ => by simp
  map_add' _ _ := ContinuousMap.ext fun _ => by simp
  map_mul' _ _ := ContinuousMap.ext fun _ => by simp
  commutes' r := ContinuousMap.ext fun x =>
    congrArg (fun u : C(I,B) => u (simplexParameter b x)) (H.commutes r)
  map_star' f := ContinuousMap.ext fun x =>
    congrArg (fun u : C(I,B) => u (simplexParameter b x)) (map_star H (f x))

theorem simplexHomotopy_natural (H : A →⋆ₐ[ℂ] C(I,B)) (hH : Continuous H)
    (a : ι → κ) (b : κ → Fin 2) :
    (ContinuousMap.compStarAlgHom' ℂ B (simplexPush a)).comp (simplexHomotopy H hH b)=
      (simplexHomotopy H hH (b ∘ a)).comp (ContinuousMap.compStarAlgHom' ℂ A (simplexPush a)) := by
  apply StarAlgHom.ext
  intro f
  apply ContinuousMap.ext
  intro x
  change H (f (simplexPush a x)) (simplexParameter b (simplexPush a x))=
    H (f (simplexPush a x)) (simplexParameter (b ∘ a) x)
  rw [simplexParameter_comp]

theorem simplexHomotopy_zero (H : A →⋆ₐ[ℂ] C(I,B)) (hH : Continuous H)
    (f : C(StdSimplex ℝ ι,A)) (x : StdSimplex ℝ ι) :
    simplexHomotopy H hH (fun _ => 0) f x=H (f x) 0 := by
  change H (f x) (simplexParameter (fun _ => 0) x)=_
  rw [simplexParameter_constant_zero]

theorem simplexHomotopy_one (H : A →⋆ₐ[ℂ] C(I,B)) (hH : Continuous H)
    (f : C(StdSimplex ℝ ι,A)) (x : StdSimplex ℝ ι) :
    simplexHomotopy H hH (fun _ => 1) f x=H (f x) 1 := by
  change H (f x) (simplexParameter (fun _ => 1) x)=_
  rw [simplexParameter_constant_one]

end Novikov.Banach
