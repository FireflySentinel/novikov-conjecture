module

public import NovikovDefinitions.HirzebruchClass
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section

noncomputable section

open CategoryTheory Opposite Filter Topology Set Convexity
open scoped Simplicial

namespace Novikov

namespace PontryaginDef

abbrev Weight (n : SimplexCategory) := StdSimplex ℝ (Fin (n.len+1))

def weightMap {m n : SimplexCategory} (f : m ⟶ n) : C(Weight m,Weight n) :=
  ⟨StdSimplex.map f,StdSimplex.continuous_map ℝ f⟩

abbrev Fiber (d : ℕ) := Fin d → ℝ

abbrev CircleAdd := AddCircle (1 : ℝ)

structure TorusBarSimplex (r : ℕ) (n : SimplexCategory) where
  vertices : Fin (n.len+1) → C(Weight n,Fin r → CircleAdd)
  zero_vertex : vertices 0=0

def TorusBarSimplex.restrict {r : ℕ} {m n : SimplexCategory}
    (f : m ⟶ n) (p : TorusBarSimplex r n) : TorusBarSimplex r m where
  vertices i := (p.vertices (f i)).comp (weightMap f)-(p.vertices (f 0)).comp (weightMap f)
  zero_vertex := sub_self _

def circleLiftData {n : SimplexCategory} (f : C(Weight n,CircleAdd)) :
    {h : C(Weight n,ℝ) // ∀ x, (h x : CircleAdd)=f x} := by
  let e : Weight n ≃ₜ Set.range (fun t : Weight n => (t.weights : Fin (n.len+1)→ℝ)) :=
    (Homeomorph.Set.univ _).symm.trans
      (((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.len+1))).homeomorphImage Set.univ).trans
        (Homeomorph.setCongr Set.image_univ))
  have hc : Convex ℝ (Set.range (fun t : Weight n => (t.weights : Fin (n.len+1)→ℝ))) := by
    rw [StdSimplex.range_toFun_comp_weights]
    intro x hx y hy a b ha hb hab
    simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq] at hx hy ⊢
    constructor
    · intro i
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · change (∑ i : Fin (n.len+1), (a*x i+b*y i))=1
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hx.2,hy.2,mul_one,mul_one,hab]
  let : ContractibleSpace (Set.range (fun t : Weight n => (t.weights : Fin (n.len+1)→ℝ))) :=
    hc.contractibleSpace ⟨_,mem_range_self (StdSimplex.single 0)⟩
  let : ContractibleSpace (Weight n) := e.contractibleSpace
  let : SimplyConnectedSpace (Weight n) := (ContractibleSpace.hequiv_unit (Weight n)).some.simplyConnectedSpace
  let : LocallyPathConnectedSpace (Set.range (fun t : Weight n => (t.weights : Fin (n.len+1)→ℝ))) :=
    hc.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (Weight n) := e.symm.locallyPathConnectedSpace
  have hex : ∃ h : C(Weight n,ℝ), ∀ x, (h x : CircleAdd)=f x := by
    obtain ⟨z,hz⟩ := QuotientAddGroup.mk_surjective (f (StdSimplex.single 0))
    obtain ⟨F,hF,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
      f (StdSimplex.single 0) z hz
    exact ⟨F,fun x => congrFun hF.2 x⟩
  exact ⟨hex.choose,hex.choose_spec⟩

def circleRealLift {n : SimplexCategory} (f : C(Weight n,CircleAdd)) : C(Weight n,ℝ) := by
  classical
  exact if f=0 then 0 else (circleLiftData f).1

def circleVertex {r : ℕ} {n : SimplexCategory} (p : TorusBarSimplex r n)
    (i : Fin r) (j : Fin (n.len+1)) : C(Weight n,CircleAdd) :=
  ⟨fun x => p.vertices j x i,(continuous_apply i).comp (p.vertices j).continuous⟩

def firstChernRoot {r : ℕ} (i : Fin r) (p : TorusBarSimplex r ⦋2⦌) : ℚ :=
  ∑ a : Fin 3, (-1 : ℚ)^a.val * (Int.floor (
      circleRealLift (circleVertex p i ((SimplexCategory.δ a) 1))
        (weightMap (SimplexCategory.δ a) (StdSimplex.single 0)) -
      circleRealLift (circleVertex p i ((SimplexCategory.δ a) 0))
        (weightMap (SimplexCategory.δ a) (StdSimplex.single 0)) -
      circleRealLift (circleVertex (p.restrict (SimplexCategory.δ a)) i 1) (StdSimplex.single 0)) : ℚ)

def torusRootProduct {r : ℕ} (l : List (Fin r)) : TorusBarSimplex r ⦋4*l.length⦌ → ℚ :=
  match l with
  | [] => fun _ => 1
  | i::l => fun p =>
    firstChernRoot i (p.restrict (simplexInterval 0 2 (4*(i::l).length) (by simp only [List.length_cons]; omega))) *
    firstChernRoot i (p.restrict (simplexInterval 2 2 (4*(i::l).length) (by simp only [List.length_cons]; omega))) *
    torusRootProduct l (p.restrict (simplexInterval 4 (4*l.length) (4*(i::l).length) (by simp only [List.length_cons]; omega)))

def elementaryPontryagin {r : ℕ} (i : ℕ) (p : TorusBarSimplex r ⦋4*i⦌) : ℚ :=
  ∑ s : ((Finset.univ : Finset (Fin r)).powersetCard i),
    torusRootProduct s.val.sort
      ((show (4*i)=(4*s.val.sort.length) from congrArg (4*·)
        ((Finset.length_sort _).trans (Finset.mem_powersetCard.mp s.property).2).symm) ▸ p)

def realCoordinate {r : ℕ} (j : Fin r) (a : Fin 2) : Fin (2*r) :=
  Fin.cast (Nat.mul_comm r 2) (finProdFinEquiv (j,a))

def planeComplexVector {r : ℕ} (v : Fiber (2*r)) (j : Fin r) : ℂ :=
  (v (realCoordinate j 0) : ℂ)+(v (realCoordinate j 1) : ℂ)*Complex.I

def torusRotation {r : ℕ} (t : Fin r → CircleAdd) (v : Fiber (2*r)) : Fiber (2*r) :=
  fun j =>
    let ja := (finProdFinEquiv (m:=r) (n:=2)).symm (Fin.cast (Nat.mul_comm 2 r) j)
    let z := ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 by norm_num) (t ja.1) : Circle) : ℂ) *
      planeComplexVector v ja.1
    if ja.2=0 then z.re else z.im

structure TangentChartSimplex {d : ℕ} (M : ClosedOrientedManifold.{0} d)
    (n : SimplexCategory) where
  simplex : (TopCat.toSSet.obj M.space).obj (op n)
  charts : Fin (n.len+1) → OpenPartialHomeomorph M.space (Fiber d)
  image_mem : ∀ i x, (M.space.toSSetObjEquiv (op n) simplex) x ∈ (charts i).source

def TangentChartSimplex.restrict {d : ℕ} {M : ClosedOrientedManifold.{0} d}
    {m n : SimplexCategory} (f : m ⟶ n) (p : TangentChartSimplex M n) :
    TangentChartSimplex M m where
  simplex := (TopCat.toSSet.obj M.space).map f.op p.simplex
  charts i := p.charts (f i)
  image_mem i x := by
    rw [TopCat.toSSetObjEquiv_naturality_apply]
    exact p.image_mem (f i) (weightMap f x)

structure TangentChartCover {d : ℕ} (M : ClosedOrientedManifold.{0} d) where
  U : M.space → Set M.space
  open_U : ∀ x, IsOpen (U x)
  covers : (Set.univ : Set M.space) ⊆ ⋃ x,U x
  charts : M.space → OpenPartialHomeomorph M.space (Fiber d)
  chart_contains : ∀ x y, x∈U y → U y ⊆ (charts x).source

def TangentChartCover.small {d : ℕ} {M : ClosedOrientedManifold.{0} d}
    (C : TangentChartCover M) : (TopCat.toSSet.obj M.space).Subcomplex where
  obj n := {s | ∃ i, Set.range (M.space.toSSetObjEquiv n s) ⊆ C.U i}
  map f := by
    intro s hs
    obtain ⟨i,hi⟩ := hs
    refine ⟨i,?_⟩
    rintro x ⟨z,rfl⟩
    exact hi ⟨StdSimplex.map f.unop z,(TopCat.toSSetObjEquiv_naturality_apply f.unop s z).symm⟩

def TangentChartCover.chartSimplex {d : ℕ} {M : ClosedOrientedManifold.{0} d}
    (C : TangentChartCover M) {n : SimplexCategory} (s : C.small.obj (op n)) :
    TangentChartSimplex M n where
  simplex := s.val
  charts i := C.charts ((M.space.toSSetObjEquiv (op n) s.val) (StdSimplex.single i))
  image_mem i x := by
    obtain ⟨j,hj⟩ := s.property
    exact C.chart_contains _ _ (hj (Set.mem_range_self (StdSimplex.single i))) (hj (Set.mem_range_self x))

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
