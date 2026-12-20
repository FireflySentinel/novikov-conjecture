module

public import Novikov.AffineSingularSimplices

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Topology
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

abbrev subdivisionVertex (n : ℕ) := ULift.{u} (Fin (n+1))

abbrev subdivisionDomain (n : ℕ) := StdSimplex ℝ (subdivisionVertex.{u} n)

def subdivisionVertices (n : ℕ) : (tupleSimplicial (subdivisionDomain.{u} n)) _⦋n⦌ :=
  fun i => StdSimplex.single (ULift.up i)

def subdivisionDomainMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    TopCat.of (subdivisionDomain.{u} n) ⟶ TopCat.of (subdivisionDomain.{u} m) :=
  TopCat.ofHom ⟨StdSimplex.map (fun i : subdivisionVertex.{u} n => ULift.up (f i.down)),StdSimplex.continuous_map ℝ _⟩

def subdivisionDomainTupleMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    tupleSimplicial (subdivisionDomain.{u} n) ⟶ tupleSimplicial (subdivisionDomain.{u} m) :=
  tupleSimplicialMap (StdSimplex.map (fun i : subdivisionVertex.{u} n => ULift.up (f i.down)))

lemma subdivisionDomainTupleMap_vertices {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    (subdivisionDomainTupleMap.{u} f).app (op ⦋n⦌) (subdivisionVertices.{u} n) =
      (tupleSimplicial (subdivisionDomain.{u} m)).map f.op (subdivisionVertices.{u} m) := by
  funext i
  change StdSimplex.map (fun i : subdivisionVertex.{u} n => ULift.up (f i.down)) (StdSimplex.single (ULift.up i)) =
    StdSimplex.single (ULift.up (f i))
  rw [StdSimplex.map_single]

lemma subdivisionDomainTupleMap_affine {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    subdivisionDomainTupleMap.{u} f ≫ tupleAffineToSingular (subdivisionVertex.{u} m) =
      tupleAffineToSingular (subdivisionVertex.{u} n) ≫ TopCat.toSSet.map (subdivisionDomainMap.{u} f) :=
  tupleAffineToSingular_natural _

def universalSubdivisionChain (n : ℕ) :
    freeSimplicialChain (TopCat.toSSet.obj (TopCat.of (subdivisionDomain.{u} n))) n :=
  freeSimplicialMap (tupleAffineToSingular (subdivisionVertex.{u} n)) n
    (tupleSubdivision (convexTupleBarycenter _) n (Finsupp.single (subdivisionVertices.{u} n) 1))

def universalSubdivisionHomotopyChain (n : ℕ) :
    freeSimplicialChain (TopCat.toSSet.obj (TopCat.of (subdivisionDomain.{u} n))) (n+1) :=
  freeSimplicialMap (tupleAffineToSingular (subdivisionVertex.{u} n)) (n+1)
    (tupleSubdivisionHomotopy (convexTupleBarycenter _) n (Finsupp.single (subdivisionVertices.{u} n) 1))

def universalSubdivisionOriginal (n : ℕ) : (TopCat.toSSet.obj (TopCat.of (subdivisionDomain.{u} n))) _⦋n⦌ :=
  (tupleAffineToSingular (subdivisionVertex.{u} n)).app _ (subdivisionVertices.{u} n)

lemma universalSubdivisionChain_zero :
    universalSubdivisionChain.{u} 0 = Finsupp.single (universalSubdivisionOriginal.{u} 0) 1 := by
  simp [universalSubdivisionChain,universalSubdivisionOriginal]

lemma universalSubdivisionHomotopyChain_zero :
    universalSubdivisionHomotopyChain.{u} 0 = 0 := by
  simp [universalSubdivisionHomotopyChain]

set_option backward.isDefEq.respectTransparency false in
lemma universalSubdivisionChain_face (n : ℕ) (i : Fin (n+2)) :
    freeSimplicialMap (TopCat.toSSet.map (subdivisionDomainMap.{u} (SimplexCategory.δ i))) n (universalSubdivisionChain.{u} n) =
      freeSimplicialMap (tupleAffineToSingular (subdivisionVertex.{u} (n+1))) n
        (tupleSubdivision (convexTupleBarycenter _) n
          (Finsupp.single ((tupleSimplicial (subdivisionDomain.{u} (n+1))).δ i (subdivisionVertices.{u} (n+1))) 1)) := by
  unfold universalSubdivisionChain
  rw [←freeSimplicialMap_comp,←subdivisionDomainTupleMap_affine,freeSimplicialMap_comp]
  let f : subdivisionDomain.{u} n → subdivisionDomain.{u} (n+1) :=
    StdSimplex.map (fun j : subdivisionVertex.{u} n => ULift.up ((SimplexCategory.δ i) j.down))
  have h := tupleSubdivision_natural (convexTupleBarycenter _) (convexTupleBarycenter _) f
    (fun m x => convexTupleBarycenter_natural f (StdSimplex.isAffineMap_map ℝ _) m x)
    n (Finsupp.single (subdivisionVertices.{u} n) 1)
  change freeSimplicialMap (subdivisionDomainTupleMap.{u} (SimplexCategory.δ i)) n _ =
    tupleSubdivision (convexTupleBarycenter _) n (freeSimplicialMap (subdivisionDomainTupleMap.{u} (SimplexCategory.δ i)) n _) at h
  rw [h]
  rw [freeSimplicialMap_single,subdivisionDomainTupleMap_vertices]
  rfl

lemma universalSubdivisionChain_boundary (n : ℕ) :
    freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of (subdivisionDomain.{u} (n+1)))) n
      (universalSubdivisionChain.{u} (n+1)) =
      ∑ i : Fin (n+2), (-1 : ℚ)^i.val • freeSimplicialMap
        (TopCat.toSSet.map (subdivisionDomainMap.{u} (SimplexCategory.δ i))) n (universalSubdivisionChain.{u} n) := by
  unfold universalSubdivisionChain
  rw [freeSimplicialMap_boundary,tupleSubdivision_boundary,freeSimplicialBoundary_single,map_sum,map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact (universalSubdivisionChain_face n i).symm

set_option backward.isDefEq.respectTransparency false in
lemma universalSubdivisionHomotopyChain_face (n : ℕ) (i : Fin (n+2)) :
    freeSimplicialMap (TopCat.toSSet.map (subdivisionDomainMap.{u} (SimplexCategory.δ i))) (n+1) (universalSubdivisionHomotopyChain.{u} n) =
      freeSimplicialMap (tupleAffineToSingular (subdivisionVertex.{u} (n+1))) (n+1)
        (tupleSubdivisionHomotopy (convexTupleBarycenter _) n
          (Finsupp.single ((tupleSimplicial (subdivisionDomain.{u} (n+1))).δ i (subdivisionVertices.{u} (n+1))) 1)) := by
  unfold universalSubdivisionHomotopyChain
  rw [←freeSimplicialMap_comp,←subdivisionDomainTupleMap_affine,freeSimplicialMap_comp]
  let f : subdivisionDomain.{u} n → subdivisionDomain.{u} (n+1) :=
    StdSimplex.map (fun j : subdivisionVertex.{u} n => ULift.up ((SimplexCategory.δ i) j.down))
  have h := tupleSubdivisionHomotopy_natural (convexTupleBarycenter _) (convexTupleBarycenter _) f
    (fun m x => convexTupleBarycenter_natural f (StdSimplex.isAffineMap_map ℝ _) m x)
    n (Finsupp.single (subdivisionVertices.{u} n) 1)
  change freeSimplicialMap (subdivisionDomainTupleMap.{u} (SimplexCategory.δ i)) (n+1) _ =
    tupleSubdivisionHomotopy (convexTupleBarycenter _) n (freeSimplicialMap (subdivisionDomainTupleMap.{u} (SimplexCategory.δ i)) n _) at h
  rw [h]
  rw [freeSimplicialMap_single,subdivisionDomainTupleMap_vertices]
  rfl

lemma universalSubdivisionHomotopyChain_identity (n : ℕ) :
    freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of (subdivisionDomain.{u} (n+1)))) (n+1)
      (universalSubdivisionHomotopyChain.{u} (n+1)) +
      ∑ i : Fin (n+2), (-1 : ℚ)^i.val • freeSimplicialMap
        (TopCat.toSSet.map (subdivisionDomainMap.{u} (SimplexCategory.δ i))) (n+1) (universalSubdivisionHomotopyChain.{u} n) =
      universalSubdivisionChain.{u} (n+1) - Finsupp.single (universalSubdivisionOriginal.{u} (n+1)) 1 := by
  have h := congrArg (freeSimplicialMap (tupleAffineToSingular (subdivisionVertex.{u} (n+1))) (n+1))
    (tupleSubdivisionHomotopy_identity (convexTupleBarycenter _) n (Finsupp.single (subdivisionVertices.{u} (n+1)) 1))
  rw [map_add,map_sub,←freeSimplicialMap_boundary,freeSimplicialBoundary_single,map_sum,map_sum] at h
  simp only [map_smul,freeSimplicialMap_single] at h
  convert h using 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    exact universalSubdivisionHomotopyChain_face n i
  · rfl

def subdivisionGeneratorMap (X : TopCat.{u}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    TopCat.of (subdivisionDomain.{u} n) ⟶ X :=
  TopCat.ofHom ((X.toSSetObjEquiv (op ⦋n⦌) s).comp
    ⟨StdSimplex.map ULift.down,StdSimplex.continuous_map ℝ ULift.down⟩)

lemma subdivisionGeneratorMap_face (X : TopCat.{u}) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n+1⦌) (i : Fin (n+2)) :
    subdivisionDomainMap.{u} (SimplexCategory.δ i) ≫ subdivisionGeneratorMap X (n+1) s =
      subdivisionGeneratorMap X n ((TopCat.toSSet.obj X).δ i s) := by
  ext t
  change X.toSSetObjEquiv (op ⦋n+1⦌) s
    (StdSimplex.map ULift.down (StdSimplex.map (fun j : subdivisionVertex.{u} n => ULift.up ((SimplexCategory.δ i) j.down)) t)) =
    X.toSSetObjEquiv (op ⦋n⦌) ((TopCat.toSSet.obj X).map (SimplexCategory.δ i).op s)
      (StdSimplex.map ULift.down t)
  rw [TopCat.toSSetObjEquiv_naturality_apply,←StdSimplex.map_comp,←StdSimplex.map_comp]
  rfl

lemma subdivisionGeneratorMap_original (X : TopCat.{u}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.map (subdivisionGeneratorMap X n s)).app _ (universalSubdivisionOriginal.{u} n) = s := by
  apply (X.toSSetObjEquiv (op ⦋n⦌)).injective
  ext t
  change X.toSSetObjEquiv (op ⦋n⦌) s
    (StdSimplex.map ULift.down
      ((TopCat.of (subdivisionDomain.{u} n)).toSSetObjEquiv (op ⦋n⦌) (universalSubdivisionOriginal.{u} n) t)) =
      X.toSSetObjEquiv (op ⦋n⦌) s t
  rw [universalSubdivisionOriginal,tupleAffineToSingular_apply_equiv]
  change X.toSSetObjEquiv (op ⦋n⦌) s
    (StdSimplex.map ULift.down (t.iConvexComb (fun j => StdSimplex.single (ULift.up j)))) =
      X.toSSetObjEquiv (op ⦋n⦌) s t
  rw [Convexity.map_iConvexComb]
  congr 1
  simp

def singularSubdivisionChain (X : TopCat.{u}) (n : ℕ) :
    freeSimplicialChain (TopCat.toSSet.obj X) n →ₗ[ℚ] freeSimplicialChain (TopCat.toSSet.obj X) n :=
  Finsupp.lsum (R := ℚ) ℚ (fun s =>
    LinearMap.toSpanSingleton ℚ _ (freeSimplicialMap (TopCat.toSSet.map (subdivisionGeneratorMap X n s)) n (universalSubdivisionChain.{u} n)))

@[simp] lemma singularSubdivisionChain_single (X : TopCat.{u}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) (a : ℚ) :
    singularSubdivisionChain X n (Finsupp.single s a) =
      a • freeSimplicialMap (TopCat.toSSet.map (subdivisionGeneratorMap X n s)) n (universalSubdivisionChain.{u} n) := by
  rw [singularSubdivisionChain,Finsupp.lsum_single]
  rfl

def singularSubdivisionHomotopyChain (X : TopCat.{u}) (n : ℕ) :
    freeSimplicialChain (TopCat.toSSet.obj X) n →ₗ[ℚ] freeSimplicialChain (TopCat.toSSet.obj X) (n+1) :=
  Finsupp.lsum (R := ℚ) ℚ (fun s =>
    LinearMap.toSpanSingleton ℚ _ (freeSimplicialMap (TopCat.toSSet.map (subdivisionGeneratorMap X n s)) (n+1) (universalSubdivisionHomotopyChain.{u} n)))

@[simp] lemma singularSubdivisionHomotopyChain_single (X : TopCat.{u}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) (a : ℚ) :
    singularSubdivisionHomotopyChain X n (Finsupp.single s a) =
      a • freeSimplicialMap (TopCat.toSSet.map (subdivisionGeneratorMap X n s)) (n+1) (universalSubdivisionHomotopyChain.{u} n) := by
  rw [singularSubdivisionHomotopyChain,Finsupp.lsum_single]
  rfl

theorem singularSubdivisionChain_boundary (X : TopCat.{u}) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) (n+1)) :
    freeSimplicialBoundary (TopCat.toSSet.obj X) n (singularSubdivisionChain X (n+1) c) =
      singularSubdivisionChain X n (freeSimplicialBoundary (TopCat.toSSet.obj X) n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single s a =>
    rw [singularSubdivisionChain_single,map_smul,freeSimplicialMap_boundary,universalSubdivisionChain_boundary,map_sum,Finset.smul_sum,
      freeSimplicialBoundary_single,map_sum]
    simp only [map_smul,singularSubdivisionChain_single]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←freeSimplicialMap_comp,←Functor.map_comp,subdivisionGeneratorMap_face,smul_comm]

theorem singularSubdivisionHomotopyChain_identity (X : TopCat.{u}) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) (n+1)) :
    freeSimplicialBoundary (TopCat.toSSet.obj X) (n+1) (singularSubdivisionHomotopyChain X (n+1) c) +
      singularSubdivisionHomotopyChain X n (freeSimplicialBoundary (TopCat.toSSet.obj X) n c) =
    singularSubdivisionChain X (n+1) c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    calc
      _ = (freeSimplicialBoundary (TopCat.toSSet.obj X) (n+1) (singularSubdivisionHomotopyChain X (n+1) x) +
        singularSubdivisionHomotopyChain X n (freeSimplicialBoundary (TopCat.toSSet.obj X) n x)) +
        (freeSimplicialBoundary (TopCat.toSSet.obj X) (n+1) (singularSubdivisionHomotopyChain X (n+1) y) +
        singularSubdivisionHomotopyChain X n (freeSimplicialBoundary (TopCat.toSSet.obj X) n y)) := by abel
      _ = _ := by rw [hx,hy]; abel
  | single s a =>
    rw [singularSubdivisionHomotopyChain_single,map_smul,freeSimplicialMap_boundary,freeSimplicialBoundary_single,map_sum]
    simp only [map_smul,singularSubdivisionHomotopyChain_single,singularSubdivisionChain_single]
    have he := congrArg (fun c => a • freeSimplicialMap (TopCat.toSSet.map (subdivisionGeneratorMap X (n+1) s)) (n+1) c)
      (universalSubdivisionHomotopyChain_identity.{u} n)
    simp only [map_add,map_sub,map_sum,smul_add,smul_sub,Finset.smul_sum,map_smul,freeSimplicialMap_single,subdivisionGeneratorMap_original] at he
    rw [Finsupp.smul_single,smul_eq_mul,mul_one] at he
    convert he using 1
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [←freeSimplicialMap_comp,←Functor.map_comp,subdivisionGeneratorMap_face,smul_comm]

lemma subdivisionGeneratorMap_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    subdivisionGeneratorMap Y n ((TopCat.toSSet.map f).app _ s) =
      subdivisionGeneratorMap X n s ≫ f := rfl

theorem singularSubdivisionChain_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    freeSimplicialMap (TopCat.toSSet.map f) n (singularSubdivisionChain X n c) =
      singularSubdivisionChain Y n (freeSimplicialMap (TopCat.toSSet.map f) n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single s a =>
    rw [singularSubdivisionChain_single,freeSimplicialMap_single,singularSubdivisionChain_single,
      map_smul,←freeSimplicialMap_comp,←Functor.map_comp,←subdivisionGeneratorMap_natural]

theorem singularSubdivisionHomotopyChain_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    freeSimplicialMap (TopCat.toSSet.map f) (n+1) (singularSubdivisionHomotopyChain X n c) =
      singularSubdivisionHomotopyChain Y n (freeSimplicialMap (TopCat.toSSet.map f) n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single s a =>
    rw [singularSubdivisionHomotopyChain_single,freeSimplicialMap_single,singularSubdivisionHomotopyChain_single,
      map_smul,←freeSimplicialMap_comp,←Functor.map_comp,←subdivisionGeneratorMap_natural]

set_option backward.isDefEq.respectTransparency false in
theorem singularSubdivisionChain_affineComm {I : Type u} [Finite I] (n : ℕ)
    (c : freeSimplicialChain (tupleSimplicial (StdSimplex ℝ I)) n) :
    singularSubdivisionChain (TopCat.of (StdSimplex ℝ I)) n
      (freeSimplicialMap (tupleAffineToSingular I) n c) =
    freeSimplicialMap (tupleAffineToSingular I) n (tupleSubdivision (convexTupleBarycenter _) n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x a =>
    rw [freeSimplicialMap_single,singularSubdivisionChain_single]
    let X := TopCat.of (StdSimplex ℝ I)
    let F : C(subdivisionDomain.{u} n,StdSimplex ℝ I) :=
      (tupleAffineSimplex ⦋n⦌ x).comp ⟨StdSimplex.map ULift.down,StdSimplex.continuous_map ℝ ULift.down⟩
    have hF : IsAffineMap ℝ F :=
      (affineSimplex_interpolation_isAffine x).comp (StdSimplex.isAffineMap_map ℝ ULift.down)
    have hS : subdivisionGeneratorMap X n ((tupleAffineToSingular I).app _ x) = TopCat.ofHom F := by
      unfold subdivisionGeneratorMap
      rw [tupleAffineToSingular_apply_equiv]
    have hV : (tupleSimplicialMap F).app _ (subdivisionVertices.{u} n) = x := by
      funext i
      change (StdSimplex.map ULift.down (StdSimplex.single (R := ℝ) (ULift.up i : subdivisionVertex.{u} n))).iConvexComb x = x i
      rw [StdSimplex.map_single]
      exact iConvexComb_single i x
    rw [hS,universalSubdivisionChain,←freeSimplicialMap_comp,←tupleAffineToSingular_affine_natural F hF,freeSimplicialMap_comp]
    rw [tupleSubdivision_natural _ _ F (fun m y => convexTupleBarycenter_natural F hF m y),freeSimplicialMap_single,hV]
    have he : (a : ℚ) • Finsupp.single x (1:ℚ) = Finsupp.single x a := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [←he,map_smul,map_smul]

@[simp] lemma singularSubdivisionChain_zero (X : TopCat.{u}) (c : freeSimplicialChain (TopCat.toSSet.obj X) 0) :
    singularSubdivisionChain X 0 c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single s a =>
    rw [singularSubdivisionChain_single,universalSubdivisionChain_zero,freeSimplicialMap_single,
      subdivisionGeneratorMap_original,Finsupp.smul_single,smul_eq_mul,mul_one]

@[simp] lemma singularSubdivisionHomotopyChain_zero (X : TopCat.{u}) (c : freeSimplicialChain (TopCat.toSSet.obj X) 0) :
    singularSubdivisionHomotopyChain X 0 c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single s a => simp [universalSubdivisionHomotopyChain_zero]

end Novikov
