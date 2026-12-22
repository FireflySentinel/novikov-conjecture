module

public import NovikovDefinitions.TopologicalHirzebruchClass
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section

open CategoryTheory Opposite Filter Topology Set Convexity
open scoped Simplicial Matrix Manifold ContDiff

namespace Novikov

namespace PontryaginDef

def IsSmoothAtlas {d : ℕ} (M : ClosedOrientedManifold.{0} d) : Prop :=
  letI := M.charts
  IsManifold (modelWithCornersSelf ℝ (Fiber d)) ∞ M.space

def IsSmoothChart {d : ℕ} (M : ClosedOrientedManifold.{0} d)
    (e : OpenPartialHomeomorph M.space (Fiber d)) : Prop :=
  letI := M.charts
  e ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℝ (Fiber d)) ∞ M.space

abbrev LinearBarSimplex (d : ℕ) (n : SimplexCategory) :=
  Fin (n.len+1) → Fin (n.len+1) → C(Weight n,Matrix (Fin d) (Fin d) ℝ)

def IsLinearBarSimplex {d : ℕ} {n : SimplexCategory} (g : LinearBarSimplex d n) : Prop :=
  (∀ i x, g i i x=1) ∧ ∀ i j k x, g i k x=g j k x*g i j x

def LinearRestricts {d : ℕ} {m n : SimplexCategory} (f : m ⟶ n)
    (g : LinearBarSimplex d n) (h : LinearBarSimplex d m) : Prop :=
  ∀ i j x, h i j x=g (f i) (f j) (weightMap f x)

def LinearStabilizes {d : ℕ} {n : SimplexCategory} (g : LinearBarSimplex d n)
    (h : LinearBarSimplex (d+1) n) : Prop :=
  ∀ i j x (v : Fiber (d+1)), h i j x *ᵥ v=Fin.snoc (g i j x *ᵥ Fin.init v) (v (Fin.last d))

abbrev LinearStableCochain (q : ℕ) := ∀ d : ℕ, LinearBarSimplex d ⦋q⦌ → ℚ

def IsLinearStableCocycle {q : ℕ} (c : LinearStableCochain q) : Prop :=
  (∀ d (g : LinearBarSimplex d ⦋q⦌) (h : LinearBarSimplex (d+1) ⦋q⦌),
    IsLinearBarSimplex g → IsLinearBarSimplex h → LinearStabilizes g h → c d g=c (d+1) h) ∧
  ∀ d (g : LinearBarSimplex d ⦋q+1⦌) (faces : Fin (q+2) → LinearBarSimplex d ⦋q⦌),
    IsLinearBarSimplex g → (∀ i, IsLinearBarSimplex (faces i)) →
    (∀ i, LinearRestricts (SimplexCategory.δ i) g (faces i)) →
    ∑ i : Fin (q+2), (-1 : ℚ)^i.val * c d (faces i)=0

def IsLinearTorusRotation {r : ℕ} {n : SimplexCategory} (p : TorusBarSimplex r n)
    (g : LinearBarSimplex (2*r) n) : Prop :=
  ∀ i j x v, g i j x *ᵥ v=torusRotation (p.vertices j x-p.vertices i x) v

def LinearNormalizedPontryagin (i : ℕ) (c : LinearStableCochain (4*(i+1))) : Prop :=
  ∀ r, ∃ correction : TorusBarSimplex r ⦋4*(i+1)-1⦌ → ℚ,
    ∀ (p : TorusBarSimplex r ⦋4*(i+1)⦌) (g : LinearBarSimplex (2*r) ⦋4*(i+1)⦌),
      IsLinearBarSimplex g → IsLinearTorusRotation p g →
      c (2*r) g-elementaryPontryagin (i+1) p=
        ∑ j : Fin (4*(i+1)+1), (-1 : ℚ)^j.val *
          correction (p.restrict (SimplexCategory.δ j))

def IsTangentDerivative {d : ℕ} {M : ClosedOrientedManifold.{0} d} {n : SimplexCategory}
    (p : TangentChartSimplex M n) (g : LinearBarSimplex d n) : Prop :=
  ∀ i j x v,
    let y := (M.space.toSSetObjEquiv (op n) p.simplex) x
    g i j x *ᵥ v=fderiv ℝ (fun w => p.charts j ((p.charts i).symm w)) (p.charts i y) v

def IsSmoothTangentPullback {d : ℕ} (M : ClosedOrientedManifold.{0} d) (q : ℕ)
    (c : LinearStableCochain (q+1)) (a : rationalCohomology M.space (q+1)) : Prop :=
  ∃ b : rationalCocycle M.space (q+1),
    rationalCohomologyClass M.space (q+1) b=a ∧
    ∃ C : TangentChartCover M, (∀ x, IsSmoothChart M (C.charts x)) ∧
      ∃ correction : (C.small : SSet.{0}) _⦋q⦌ → ℚ,
        ∀ (s : (C.small : SSet.{0}) _⦋q+1⦌) (g : LinearBarSimplex d ⦋q+1⦌),
          IsLinearBarSimplex g → IsTangentDerivative (C.chartSimplex s) g →
          simplicialCochainValues (TopCat.toSSet.obj M.space) (q+1) b.1 s.val-c d g=
            ∑ j : Fin (q+2),(-1 : ℚ)^j.val *
              correction ((C.small : SSet.{0}).δ j s)

def IsSmoothRationalPontryagin {d : ℕ} (M : ClosedOrientedManifold.{0} d) (i : ℕ)
    (a : rationalCohomology M.space (4*(i+1))) : Prop :=
  ∃ c : LinearStableCochain (4*(i+1)),
    IsLinearStableCocycle c ∧ LinearNormalizedPontryagin i c ∧
      IsSmoothTangentPullback M (4*(i+1)-1) c a

def IsSmoothHirzebruchLClass {d : ℕ} (M : ClosedOrientedManifold.{0} d) (i : ℕ)
    (a : rationalCohomology M.space (4*i)) : Prop :=
  ∃ p : ∀ j : Fin i, rationalCohomology M.space (4*(j.val+1)),
    (∀ j : Fin i, IsSmoothRationalPontryagin M j.val (p j)) ∧
      a=hirzebruchClassFromPontryagin M.space i i p

end PontryaginDef

end Novikov
