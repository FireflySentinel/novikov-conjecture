module

public import NovikovDefinitions.SmoothHirzebruchClass

@[expose] public section

noncomputable section

open CategoryTheory Opposite Filter Topology Set Convexity
open scoped Simplicial

namespace Novikov

namespace PontryaginDef

structure GermRepresentative (d : ℕ) (n : SimplexCategory) where
  coordinates : OpenPartialHomeomorph (Weight n × Fiber d) (Weight n × Fiber d)
  zero_mem : ∀ x : Weight n, (x,0) ∈ coordinates.source
  zero_apply : ∀ x : Weight n, coordinates (x,0)=(x,0)
  projection_eq : ∀ z∈coordinates.source, (coordinates z).1=z.1

def germNeighborhood (d : ℕ) (n : SimplexCategory) : Filter (Weight n × Fiber d) :=
  𝓝ˢ (Set.univ ×ˢ ({0} : Set (Fiber d)))

abbrev GermBarSimplex (d : ℕ) (n : SimplexCategory) :=
  Fin (n.len+1) → Fin (n.len+1) → GermRepresentative d n

def IsGermBarSimplex {d : ℕ} {n : SimplexCategory} (p : GermBarSimplex d n) : Prop :=
  (∀ i, ∀ᶠ z in germNeighborhood d n, (p i i).coordinates z=z) ∧
  ∀ i j k, ∀ᶠ z in germNeighborhood d n,
    (p i k).coordinates z=(p j k).coordinates ((p i j).coordinates z)

def GermEquivalent {d : ℕ} {n : SimplexCategory} (p q : GermBarSimplex d n) : Prop :=
  ∀ i j, (p i j).coordinates =ᶠ[germNeighborhood d n] (q i j).coordinates

def Restricts {d : ℕ} {m n : SimplexCategory} (f : m ⟶ n)
    (p : GermBarSimplex d n) (q : GermBarSimplex d m) : Prop :=
  ∀ i j, ∀ᶠ z in germNeighborhood d m,
    (q i j).coordinates z=(z.1,((p (f i) (f j)).coordinates (weightMap f z.1,z.2)).2)

def Stabilizes {d : ℕ} {n : SimplexCategory} (p : GermBarSimplex d n)
    (q : GermBarSimplex (d+1) n) : Prop :=
  ∀ i j, ∀ᶠ z in germNeighborhood (d+1) n,
    (q i j).coordinates z=
      (((p i j).coordinates (z.1,Fin.init z.2)).1,
        Fin.snoc ((p i j).coordinates (z.1,Fin.init z.2)).2 (z.2 (Fin.last d)))

abbrev StableCochain (q : ℕ) := ∀ d : ℕ, GermBarSimplex d ⦋q⦌ → ℚ

def IsStableCocycle {q : ℕ} (c : StableCochain q) : Prop :=
  (∀ d (p p' : GermBarSimplex d ⦋q⦌),
    IsGermBarSimplex p → IsGermBarSimplex p' → GermEquivalent p p' → c d p=c d p') ∧
  (∀ d (p : GermBarSimplex d ⦋q⦌) (p' : GermBarSimplex (d+1) ⦋q⦌),
    IsGermBarSimplex p → IsGermBarSimplex p' → Stabilizes p p' → c d p=c (d+1) p') ∧
  ∀ d (p : GermBarSimplex d ⦋q+1⦌)
    (faces : Fin (q+2) → GermBarSimplex d ⦋q⦌),
    IsGermBarSimplex p → (∀ i, IsGermBarSimplex (faces i)) →
    (∀ i, Restricts (SimplexCategory.δ i) p (faces i)) →
    ∑ i : Fin (q+2), (-1 : ℚ)^i.val * c d (faces i)=0

def IsTorusRotation {r : ℕ} {n : SimplexCategory} (p : TorusBarSimplex r n)
    (g : GermBarSimplex (2*r) n) : Prop :=
  ∀ i j, ∀ᶠ z in germNeighborhood (2*r) n,
    (g i j).coordinates z=(z.1,torusRotation (p.vertices j z.1-p.vertices i z.1) z.2)

def NormalizedPontryagin (i : ℕ) (c : StableCochain (4*(i+1))) : Prop :=
  ∀ r, ∃ correction : TorusBarSimplex r ⦋4*(i+1)-1⦌ → ℚ,
    ∀ (p : TorusBarSimplex r ⦋4*(i+1)⦌) (g : GermBarSimplex (2*r) ⦋4*(i+1)⦌),
      IsGermBarSimplex g → IsTorusRotation p g →
      c (2*r) g-elementaryPontryagin (i+1) p=
        ∑ j : Fin (4*(i+1)+1), (-1 : ℚ)^j.val *
          correction (p.restrict (SimplexCategory.δ j))

def IsTangentGerms {d : ℕ} {M : ClosedOrientedManifold.{0} d} {n : SimplexCategory}
    (p : TangentChartSimplex M n) (g : GermBarSimplex d n) : Prop :=
  ∀ i j, ∀ᶠ z in germNeighborhood d n,
    let x := (M.space.toSSetObjEquiv (op n) p.simplex) z.1
    (g i j).coordinates z=
      (z.1,-p.charts j x+p.charts j ((p.charts i).symm (p.charts i x+z.2)))

def IsTangentPullback {d : ℕ} (M : ClosedOrientedManifold.{0} d) (q : ℕ)
    (c : StableCochain (q+1)) (a : rationalCohomology M.space (q+1)) : Prop :=
  ∃ b : rationalCocycle M.space (q+1),
    rationalCohomologyClass M.space (q+1) b=a ∧
    ∃ C : TangentChartCover M,
      ∃ correction : (C.small : SSet.{0}) _⦋q⦌ → ℚ,
        ∀ (s : (C.small : SSet.{0}) _⦋q+1⦌) (g : GermBarSimplex d ⦋q+1⦌),
          IsGermBarSimplex g → IsTangentGerms (C.chartSimplex s) g →
          simplicialCochainValues (TopCat.toSSet.obj M.space) (q+1) b.1 s.val-c d g=
            ∑ j : Fin (q+2),(-1 : ℚ)^j.val *
              correction ((C.small : SSet.{0}).δ j s)

def IsRationalPontryagin {d : ℕ} (M : ClosedOrientedManifold.{0} d) (i : ℕ)
    (a : rationalCohomology M.space (4*(i+1))) : Prop :=
  ∃ c : StableCochain (4*(i+1)),
    IsStableCocycle c ∧ NormalizedPontryagin i c ∧
      IsTangentPullback M (4*(i+1)-1) c a

def IsHirzebruchLClass {d : ℕ} (M : ClosedOrientedManifold.{0} d) (i : ℕ)
    (a : rationalCohomology M.space (4*i)) : Prop :=
  ∃ p : ∀ j : Fin i, rationalCohomology M.space (4*(j.val+1)),
    (∀ j : Fin i, IsRationalPontryagin M j.val (p j)) ∧
      a=hirzebruchClassFromPontryagin M.space i i p

end PontryaginDef

end Novikov
