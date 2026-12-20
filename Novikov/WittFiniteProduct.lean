module

public import Novikov.LTheoryAlgebra
public import Novikov.WittMorita
public import Novikov.CoefficientSignature
public import Mathlib.LinearAlgebra.TensorProduct.Pi

@[expose] public section

noncomputable section

open scoped Classical BigOperators Matrix TensorProduct

namespace Novikov

namespace Witt

section Product

variable {I : Type*} (R : I → Type*) [∀ i, Ring (R i)] [∀ i, StarRing (R i)]

def evalPiStar (i : I) : (∀ i, R i) →⋆ₙ+* R i where
  toFun a := a i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

def singlePiStar (i : I) : R i →⋆ₙ+* (∀ i, R i) where
  toFun a := Pi.single i a
  map_zero' := by
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [h]
  map_add' a b := by
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [h]
  map_mul' a b := by
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [h]
  map_star' a := by
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [h]

theorem evalPiStar_single (i : I) : (evalPiStar R i).comp (singlePiStar R i) =
    NonUnitalStarRingHom.id (R i) := by
  apply NonUnitalStarRingHom.ext
  intro a
  exact Pi.single_eq_same _ _

theorem evalPiStar_single_other {i j : I} (h : j ≠ i) :
    (evalPiStar R j).comp (singlePiStar R i) = 0 := by
  apply NonUnitalStarRingHom.ext
  intro a
  exact Pi.single_eq_of_ne h _

def piEvalMap : Witt (∀ i, R i) →+ (∀ i, Witt (R i)) where
  toFun x i := Witt.map (evalPiStar R i) x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

variable [Fintype I]

theorem piEvalMap_surjective : Function.Surjective (piEvalMap R) := by
  intro x
  refine ⟨∑ i, Witt.map (singlePiStar R i) (x i),?_⟩
  funext j
  change Witt.map (evalPiStar R j) (∑ i, Witt.map (singlePiStar R i) (x i)) = x j
  rw [map_sum,Finset.sum_eq_single j]
  · rw [← AddMonoidHom.comp_apply,← Witt.map_comp,evalPiStar_single,Witt.map_id,AddMonoidHom.id_apply]
  · intro i _ hi
    rw [← AddMonoidHom.comp_apply,← Witt.map_comp,evalPiStar_single_other R hi.symm,
      LTheory.witt_map_zero,AddMonoidHom.zero_apply]
  · simp

end Product

section FinProduct

def finPiSuccStarEquiv {n : ℕ} (R : Fin (n+1) → Type*)
    [∀ i, Ring (R i)] [∀ i, StarRing (R i)] :
    (∀ i, R i) ≃⋆+* R 0 × (∀ i : Fin n, R i.succ) where
  toFun a := (a 0,fun i => a i.succ)
  invFun a := Fin.cons a.1 a.2
  left_inv a := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv a := by apply Prod.ext <;> simp
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem map_starEquiv_injective {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (e : A ≃⋆+* B) : Function.Injective (Witt.map e.toNonUnitalStarRingHom) := by
  have he : e.symm.toNonUnitalStarRingHom.comp e.toNonUnitalStarRingHom =
      NonUnitalStarRingHom.id A := by
    apply NonUnitalStarRingHom.ext
    exact e.symm_apply_apply
  apply Function.LeftInverse.injective (g := Witt.map e.symm.toNonUnitalStarRingHom)
  intro a
  rw [← AddMonoidHom.comp_apply,← Witt.map_comp,he,Witt.map_id,AddMonoidHom.id_apply]

theorem finPi_eval_zero (n : ℕ) (R : Fin n → Type*) [∀ i, Ring (R i)]
    [∀ i, StarRing (R i)] (x : Witt (∀ i, R i))
    (h : ∀ i, Witt.map (evalPiStar R i) x=0) : x=0 := by
  induction n with
  | zero =>
    have : Subsingleton (∀ i : Fin 0, R i) := inferInstance
    have hzero : AddMonoidHom.id (Witt (∀ i : Fin 0, R i)) = 0 := by
      apply Witt.hom_ext
      intro a
      change Witt.of a=0
      have he : a.data = HermitianFormData.zeroForm (R := ∀ i : Fin 0, R i) (Fin a.size) :=
        HermitianFormData.ext' (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      rw [← Witt.ofData_fin a,he,Witt.ofData_zeroForm]
    exact DFunLike.congr_fun hzero x
  | succ n ih =>
    let S := fun i : Fin n => R i.succ
    let e := finPiSuccStarEquiv R
    let y := Witt.map e.toNonUnitalStarRingHom x
    let f := LTheory.firstStar (R 0) (∀ i, S i)
    let g := LTheory.secondStar (R 0) (∀ i, S i)
    have hf : f.comp e.toNonUnitalStarRingHom = evalPiStar R 0 := by
      apply NonUnitalStarRingHom.ext
      intro a
      rfl
    have hg (i : Fin n) : (evalPiStar S i).comp (g.comp e.toNonUnitalStarRingHom) =
        evalPiStar R i.succ := by
      apply NonUnitalStarRingHom.ext
      intro a
      rfl
    have hyf : Witt.map f y=0 := by
      change Witt.map f (Witt.map e.toNonUnitalStarRingHom x)=0
      rw [← AddMonoidHom.comp_apply,← Witt.map_comp,hf]
      exact h 0
    have hyg : Witt.map g y=0 := by
      apply ih S
      intro i
      change Witt.map (evalPiStar S i) (Witt.map g (Witt.map e.toNonUnitalStarRingHom x))=0
      rw [← AddMonoidHom.comp_apply,← Witt.map_comp,← AddMonoidHom.comp_apply,← Witt.map_comp,
        NonUnitalStarRingHom.comp_assoc,hg]
      exact h i.succ
    have hy : y=0 := by
      have he := LTheory.witt_map_first_add_second y
      rw [hyf,hyg,map_zero,map_zero,add_zero] at he
      exact he.symm
    exact map_starEquiv_injective e (hy.trans (map_zero _).symm)

def finPiEquiv (n : ℕ) (R : Fin n → Type*) [∀ i, Ring (R i)] [∀ i, StarRing (R i)] :
    Witt (∀ i, R i) ≃+ (∀ i, Witt (R i)) :=
  AddEquiv.ofBijective (piEvalMap R) ⟨(injective_iff_map_eq_zero _).mpr
    (fun x hx => finPi_eval_zero n R x (fun i => congrFun hx i)),piEvalMap_surjective R⟩

@[simp] theorem finPiEquiv_apply (n : ℕ) (R : Fin n → Type*) [∀ i, Ring (R i)]
    [∀ i, StarRing (R i)] (x : Witt (∀ i, R i)) (i : Fin n) :
    finPiEquiv n R x i = Witt.map (evalPiStar R i) x := rfl

end FinProduct

section MatrixSignature

variable {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)]

def matrixWittSignatureEquiv (i : Fin n) : Witt (Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃+ ℤ :=
  (Witt.matrixCornerEquiv (R := ℂ) (0 : Fin (d i))).symm.trans complexWittEquivInt

def matrixProductWittSignatureEquiv :
    Witt (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃+ (Fin n → ℤ) :=
  (finPiEquiv n _).trans (AddEquiv.piCongrRight fun i => matrixWittSignatureEquiv d i)

@[simp] theorem matrixProductWittSignatureEquiv_apply
    (x : Witt (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ)) (i : Fin n) :
    matrixProductWittSignatureEquiv d x i =
      complexWittSignature (Witt.flatten ℂ (Fin (d i)) (Witt.map (evalPiStar _ i) x)) := rfl

end MatrixSignature

end Witt

end Novikov
