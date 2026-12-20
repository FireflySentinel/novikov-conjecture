module

public import NovikovDefinitions.NonUnitalKernel
public import NovikovDefinitions.ReducedProjectiveL

@[expose] public section

noncomputable section

open Matrix
open scoped Classical unitInterval

namespace Novikov

section Corner

variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  {d : Type*} [Fintype d] [DecidableEq d]

def nonUnitalCorner (k : d) : A →⋆ₙₐ[ℂ] Matrix d d A where
  __ := ({
    toFun := single k k
    map_zero' := by simp
    map_add' a b := Matrix.single_add k k a b
    map_mul' a b := (Matrix.single_mul_single_same a k k k b).symm
    map_star' a := (Matrix.conjTranspose_single k k a).symm
    : A →⋆ₙ+* Matrix d d A })
  map_smul' c a := by ext i j; by_cases hi : i=k <;> by_cases hj : j=k <;> simp [Matrix.single,hi,hj]

end Corner

section Stages

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
  {J : Type*} (S : J → NonUnitalStarSubalgebra ℂ A)

def nonUnitalStageInclusion (i : J) : S i →⋆ₙₐ[ℂ] A :=
  NonUnitalStarSubalgebraClass.subtype (S i)

def nonUnitalStageTransition {i j : J} (h : S i ≤ S j) : S i →⋆ₙₐ[ℂ] S j where
  toFun a := ⟨a.val, h a.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

end Stages

section ReducedMap

variable {A B : Type} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalRing B] [StarRing B] [Module ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]

def RepresentsReducedLMap (f : A →⋆ₙₐ[ℂ] B) (n : ℤ)
    (m : ReducedProjectiveRationalL A n →+ ReducedProjectiveRationalL B n) : Prop :=
  ∀ x, (m x).val = rationalProjectiveRingLMap (Unitization.starMap f).toRingHom
    (map_star (Unitization.starMap f)) n x.val

end ReducedMap

namespace Banach

open LTheory

structure Properties : Prop where
  homotopy :
    ∀ {A B : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
      [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
      [ContinuousStar A] [CompleteSpace A]
      [NonUnitalNormedRing B] [NormedSpace ℂ B]
      [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B]
      [ContinuousStar B] [CompleteSpace B]
      (f : I → A →⋆ₙₐ[ℂ] B), (∀ a, Continuous fun t => f t a) →
      ∀ (n : ℤ) (x : ReducedProjectiveRationalL A n),
        rationalProjectiveRingLMap (Unitization.starMap (f 0)).toRingHom
          (map_star (Unitization.starMap (f 0))) n x.val =
        rationalProjectiveRingLMap (Unitization.starMap (f 1)).toRingHom
          (map_star (Unitization.starMap (f 1))) n x.val
  excision :
    ∀ {A B : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
      [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
      [ContinuousStar A] [CompleteSpace A]
      [NonUnitalNormedRing B] [NormedSpace ℂ B]
      [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B]
      [ContinuousStar B] [CompleteSpace B]
      (f : A →⋆ₙₐ[ℂ] B), Continuous f → Function.Surjective f →
      ∃ (i : ∀ n : ℤ, ReducedProjectiveRationalL (nonUnitalKernel f) n →+ ReducedProjectiveRationalL A n)
        (q : ∀ n : ℤ, ReducedProjectiveRationalL A n →+ ReducedProjectiveRationalL B n)
        (δ : ∀ n : ℤ, ReducedProjectiveRationalL B n →+
          ReducedProjectiveRationalL (nonUnitalKernel f) (n-1)),
        (∀ n, RepresentsReducedLMap (nonUnitalKernelInclusion f) n (i n)) ∧
        (∀ n, RepresentsReducedLMap f n (q n)) ∧
        (∀ n, Function.Exact (i n) (q n)) ∧
        (∀ n, Function.Exact (q n) (δ n)) ∧
        (∀ n, Function.Exact (δ n) (i (n-1)))
  matrix :
    ∀ {A : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
      [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
      [ContinuousStar A] [CompleteSpace A]
      {d : Type} [Fintype d] [DecidableEq d] (k : d) (n : ℤ),
      ∃ e : ReducedProjectiveRationalL A n ≃+ ReducedProjectiveRationalL (Matrix d d A) n,
        RepresentsReducedLMap (nonUnitalCorner k) n e.toAddMonoidHom
  continuity :
    ∀ {A : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
      [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
      [ContinuousStar A] [CompleteSpace A]
      {J : Type*} (S : J → NonUnitalStarSubalgebra ℂ A),
      Directed (· ≤ ·) S → Dense (⋃ j, (S j : Set A)) → (∀ j, IsClosed (S j : Set A)) →
      ∀ n : ℤ,
      letI : Preorder J := Preorder.lift S
      letI : DecidableEq J := Classical.decEq J
      ∃ (t : ∀ i j : J, i ≤ j → ReducedProjectiveRationalL (S i) n →+ ReducedProjectiveRationalL (S j) n)
        (a : ∀ i : J, ReducedProjectiveRationalL (S i) n →+ ReducedProjectiveRationalL A n)
        (e : AddCommGroup.DirectLimit (fun i => ReducedProjectiveRationalL (S i) n) t ≃+
          ReducedProjectiveRationalL A n),
        (∀ i j hij, RepresentsReducedLMap (nonUnitalStageTransition S hij) n (t i j hij)) ∧
        (∀ i, RepresentsReducedLMap (nonUnitalStageInclusion S i) n (a i)) ∧
        ∀ i x, e (AddCommGroup.DirectLimit.of _ t i x) = a i x

end Banach

end Novikov
