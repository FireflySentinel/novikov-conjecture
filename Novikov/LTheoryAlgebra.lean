module

public import Novikov.WittStable
public import Novikov.WittEquiv

@[expose] public section

noncomputable section

open scoped Matrix TensorProduct Classical
open Matrix

namespace Novikov.LTheory

section Product

variable (R S : Type*) [Ring R] [StarRing R] [Ring S] [StarRing S]

def firstStar : R × S →⋆ₙ+* R where
  toFun := Prod.fst
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

def secondStar : R × S →⋆ₙ+* S where
  toFun := Prod.snd
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

def intoFirstStar : R →⋆ₙ+* R × S where
  toFun a := (a,0)
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (zero_add 0).symm
  map_mul' _ _ := Prod.ext rfl (zero_mul 0).symm
  map_star' _ := Prod.ext rfl (by simp : (0:S)=star 0)

def intoSecondStar : S →⋆ₙ+* R × S where
  toFun a := (0,a)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (zero_add 0).symm rfl
  map_mul' _ _ := Prod.ext (zero_mul 0).symm rfl
  map_star' _ := Prod.ext (by simp : (0:R)=star 0) rfl

@[simp] theorem first_intoFirst : (firstStar R S).comp (intoFirstStar R S)=NonUnitalStarRingHom.id R := by
  ext ; rfl

@[simp] theorem second_intoSecond : (secondStar R S).comp (intoSecondStar R S)=NonUnitalStarRingHom.id S := by
  ext ; rfl

@[simp] theorem first_intoSecond : (firstStar R S).comp (intoSecondStar R S)=0 := by
  ext ; rfl

@[simp] theorem second_intoFirst : (secondStar R S).comp (intoFirstStar R S)=0 := by
  ext ; rfl

variable {R S}

theorem witt_map_zero : Witt.map (0 : R →⋆ₙ+* S)=0 := by
  apply Witt.hom_ext
  intro a
  rw [Witt.map_of,← Witt.ofData_fin (a.map 0)]
  have h : a.data.map (0 : R →⋆ₙ+* S)=HermitianFormData.zeroForm (R := S) (Fin a.size) := by
    apply HermitianFormData.ext' <;> ext i j <;> rfl
  change Witt.ofData (a.data.map 0)=0
  rw [h,Witt.ofData_zeroForm]

variable {ι : Type*} [Fintype ι]

def firstData (a : HermitianFormData (R×S) ι) : HermitianFormData (R×S) ι :=
  (a.map (firstStar R S)).map (intoFirstStar R S)

def secondData (a : HermitianFormData (R×S) ι) : HermitianFormData (R×S) ι :=
  (a.map (secondStar R S)).map (intoSecondStar R S)

theorem matrix_first_second (a b : Matrix ι ι (R×S)) :
    (a.map (firstStar R S)).map (intoFirstStar R S) *
      (b.map (secondStar R S)).map (intoSecondStar R S)=0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ => by
    change ((a i k).1,0)* (0,(b k j).2)=0
    simp

theorem matrix_second_first (a b : Matrix ι ι (R×S)) :
    (a.map (secondStar R S)).map (intoSecondStar R S) *
      (b.map (firstStar R S)).map (intoFirstStar R S)=0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ => by
    change (0,(a i k).2)*((b k j).1,0)=0
    simp

omit [Fintype ι] in
theorem matrix_first_add_second (a : Matrix ι ι (R×S)) :
    (a.map (firstStar R S)).map (intoFirstStar R S)+
      (a.map (secondStar R S)).map (intoSecondStar R S)=a := by
  apply Matrix.ext
  intro i j
  change ((a i j).1,0)+(0,(a i j).2)=a i j
  exact Prod.ext (by simp) (by simp)

def productDataIso (a : HermitianFormData (R×S) ι) :
    ((firstData a).orthogonalSum (secondData a)).Isometry a := by
  let b := firstData a
  let c := secondData a
  have hp : b.projection+c.projection=a.projection := matrix_first_add_second _
  have hg : b.gram+c.gram=a.gram := matrix_first_add_second _
  have hbc : b.projection*c.projection=0 := matrix_first_second _ _
  have hcb : c.projection*b.projection=0 := matrix_second_first _ _
  have hbg : b.projectionᴴ*c.gram=0 := by
    change (((a.projection.map (firstStar R S)).map (intoFirstStar R S))ᴴ) *
      (a.gram.map (secondStar R S)).map (intoSecondStar R S)=0
    rw [← HermitianFormData.map_conjTranspose,← HermitianFormData.map_conjTranspose]
    exact matrix_first_second _ _
  have hcg : c.projectionᴴ*b.gram=0 := by
    change (((a.projection.map (secondStar R S)).map (intoSecondStar R S))ᴴ) *
      (a.gram.map (firstStar R S)).map (intoFirstStar R S)=0
    rw [← HermitianFormData.map_conjTranspose,← HermitianFormData.map_conjTranspose]
    exact matrix_second_first _ _
  refine
    { forward := fromCols b.projection c.projection
      backward := fromRows b.projection c.projection
      forward_corner := ?_
      backward_corner := ?_
      backward_forward := ?_
      forward_backward := ?_
      preserves_gram := ?_ }
  · change a.projection*fromCols b.projection c.projection*
      fromBlocks b.projection 0 0 c.projection=fromCols b.projection c.projection
    rw [← hp]
    simp [Matrix.add_mul,mul_fromCols,fromCols_mul_fromBlocks,b.projection_sq,c.projection_sq,hbc,hcb]
    apply Matrix.ext
    intro i j
    cases j <;> simp [Matrix.fromCols]
  · change fromBlocks b.projection 0 0 c.projection*fromRows b.projection c.projection*
      a.projection=fromRows b.projection c.projection
    rw [← hp]
    simp [fromBlocks_mul_fromRows,fromRows_mul,mul_add,b.projection_sq,c.projection_sq,hbc,hcb]
  · change fromRows b.projection c.projection*fromCols b.projection c.projection=fromBlocks b.projection 0 0 c.projection
    simp [b.projection_sq,c.projection_sq,hbc,hcb]
  · rw [fromCols_mul_fromRows,b.projection_sq,c.projection_sq,hp]
  · change (fromCols b.projection c.projection)ᴴ*a.gram*fromCols b.projection c.projection=
      fromBlocks b.gram 0 0 c.gram
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,← hg,fromRows_mul,
      Matrix.mul_add,Matrix.mul_add,b.projection_star_gram,hbg,hcg,c.projection_star_gram,
      add_zero,zero_add]
    have hgb : b.gram*c.projection=0 := matrix_first_second _ _
    have hgc : c.gram*b.projection=0 := matrix_second_first _ _
    simp [b.gram_projection,c.gram_projection,hgb,hgc]

theorem productWitt_class (a : HermitianFormData (R×S) ι) :
    Witt.ofData a=Witt.ofData (firstData a)+Witt.ofData (secondData a) := by
  rw [← Witt.ofData_sum]
  exact (Witt.ofData_isometry _ _ (productDataIso a)).symm

theorem witt_map_first_add_second (x : Witt (R×S)) :
    Witt.map (intoFirstStar R S) (Witt.map (firstStar R S) x)+
      Witt.map (intoSecondStar R S) (Witt.map (secondStar R S) x)=x := by
  have h : (Witt.map (intoFirstStar R S)).comp (Witt.map (firstStar R S))+
      (Witt.map (intoSecondStar R S)).comp (Witt.map (secondStar R S))=AddMonoidHom.id _ := by
    apply Witt.hom_ext
    intro a
    simp only [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,Witt.map_of,AddMonoidHom.id_apply]
    rw [← Witt.ofData_fin (a.map (firstStar R S) |>.map (intoFirstStar R S)),
      ← Witt.ofData_fin (a.map (secondStar R S) |>.map (intoSecondStar R S)),
      ← Witt.ofData_fin a]
    exact (productWitt_class a.data).symm
  exact DFunLike.congr_fun h x

def wittProductEquiv : Witt (R×S) ≃+ Witt R × Witt S where
  toFun x := (Witt.map (firstStar R S) x,Witt.map (secondStar R S) x)
  invFun x := Witt.map (intoFirstStar R S) x.1+Witt.map (intoSecondStar R S) x.2
  left_inv x := witt_map_first_add_second x
  right_inv x := by
    apply Prod.ext
    · change Witt.map (firstStar R S) (_+_)=_
      rw [map_add,← AddMonoidHom.comp_apply,← Witt.map_comp,first_intoFirst,Witt.map_id,
        AddMonoidHom.id_apply,← AddMonoidHom.comp_apply,← Witt.map_comp,first_intoSecond,witt_map_zero,
        AddMonoidHom.zero_apply,add_zero]
    · change Witt.map (secondStar R S) (_+_)=_
      rw [map_add,← AddMonoidHom.comp_apply,← Witt.map_comp,second_intoFirst,witt_map_zero,
        AddMonoidHom.zero_apply,← AddMonoidHom.comp_apply,← Witt.map_comp,second_intoSecond,Witt.map_id,
        AddMonoidHom.id_apply,zero_add]
  map_add' x y := by simp

theorem rational_witt_map_zero : RationalWitt.map (0 : R →⋆ₙ+* S)=0 := by
  apply TensorProduct.ext'
  intro q b
  change RationalWitt.map (0 : R →⋆ₙ+* S) (q ⊗ₜ[ℤ] b)=0
  rw [RationalWitt.map_tmul,witt_map_zero,AddMonoidHom.zero_apply,TensorProduct.tmul_zero]

theorem rational_witt_map_first_add_second (x : RationalWitt (R×S)) :
    RationalWitt.map (intoFirstStar R S) (RationalWitt.map (firstStar R S) x)+
      RationalWitt.map (intoSecondStar R S) (RationalWitt.map (secondStar R S) x)=x := by
  induction x using TensorProduct.inductionOn with
  | tmul q b =>
    simp only [RationalWitt.map_tmul,← TensorProduct.tmul_add,witt_map_first_add_second]
  | add x y hx hy =>
    simp only [map_add]
    calc
      _ = ((RationalWitt.map (intoFirstStar R S)) ((RationalWitt.map (firstStar R S)) x)+
          (RationalWitt.map (intoSecondStar R S)) ((RationalWitt.map (secondStar R S)) x))+
          ((RationalWitt.map (intoFirstStar R S)) ((RationalWitt.map (firstStar R S)) y)+
          (RationalWitt.map (intoSecondStar R S)) ((RationalWitt.map (secondStar R S)) y)) := by abel
      _ = _ := by rw [hx,hy]

def rationalWittProductEquiv : RationalWitt (R×S) ≃ₗ[ℤ] RationalWitt R × RationalWitt S where
  toFun x := (RationalWitt.map (firstStar R S) x,RationalWitt.map (secondStar R S) x)
  invFun x := RationalWitt.map (intoFirstStar R S) x.1+RationalWitt.map (intoSecondStar R S) x.2
  left_inv x := rational_witt_map_first_add_second x
  right_inv x := by
    apply Prod.ext
    · change RationalWitt.map (firstStar R S) (_+_)=_
      rw [map_add,← LinearMap.comp_apply,← RationalWitt.map_comp,first_intoFirst,RationalWitt.map_id,
        LinearMap.id_apply,← LinearMap.comp_apply,← RationalWitt.map_comp,first_intoSecond,
        rational_witt_map_zero,LinearMap.zero_apply,add_zero]
    · change RationalWitt.map (secondStar R S) (_+_)=_
      rw [map_add,← LinearMap.comp_apply,← RationalWitt.map_comp,second_intoFirst,
        rational_witt_map_zero,LinearMap.zero_apply,← LinearMap.comp_apply,← RationalWitt.map_comp,
        second_intoSecond,RationalWitt.map_id,LinearMap.id_apply,zero_add]
  map_add' x y := by simp
  map_smul' r x := by simp

end Product

section Unitization

variable (R : Type*) [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

def unitizationProductEquiv : Unitization ℂ R ≃⋆+* R × ℂ where
  toFun x := (algebraMap ℂ R x.fst+x.snd,x.fst)
  invFun x := ⟨x.2,x.1-algebraMap ℂ R x.2⟩
  left_inv x := by
    apply Unitization.ext
    · rfl
    · change algebraMap ℂ R x.fst+x.snd-algebraMap ℂ R x.fst=x.snd
      abel
  right_inv x := by
    apply Prod.ext
    · change algebraMap ℂ R x.2+(x.1-algebraMap ℂ R x.2)=x.1
      abel
    · rfl
  map_add' x y := by
    apply Prod.ext
    · change algebraMap ℂ R (x.fst+y.fst)+(x.snd+y.snd)=
        algebraMap ℂ R x.fst+x.snd+(algebraMap ℂ R y.fst+y.snd)
      rw [map_add]
      abel
    · rfl
  map_mul' x y := by
    apply Prod.ext
    · change algebraMap ℂ R (x.fst*y.fst)+(x.fst • y.snd+y.fst • x.snd+x.snd*y.snd)=
        (algebraMap ℂ R x.fst+x.snd)*(algebraMap ℂ R y.fst+y.snd)
      rw [map_mul,Algebra.smul_def,Algebra.smul_def,Algebra.commutes y.fst x.snd]
      noncomm_ring
    · rfl
  map_star' x := by
    apply Prod.ext
    · change algebraMap ℂ R (star x.fst)+star x.snd=star (algebraMap ℂ R x.fst+x.snd)
      rw [star_add,algebraMap_star_comm]
    · rfl

theorem unitizationProduct_augmentation :
    (secondStar R ℂ).comp (unitizationProductEquiv R).toNonUnitalStarRingHom=augmentation R := by
  ext x
  rfl

def unitizationReducedEquiv : ReducedRationalWitt R ≃+ RationalWitt R where
  toFun x := (rationalWittProductEquiv (R := R) (S := ℂ)
    (RationalWitt.map (unitizationProductEquiv R).toNonUnitalStarRingHom x.val)).1
  invFun x := ⟨RationalWitt.map (unitizationProductEquiv R).symm.toNonUnitalStarRingHom
    ((rationalWittProductEquiv (R := R) (S := ℂ)).symm (x,0)),by
      have h := unitizationProduct_augmentation R
      change RationalWitt.map (augmentation R) (RationalWitt.map (unitizationProductEquiv R).symm.toNonUnitalStarRingHom
        ((rationalWittProductEquiv (R := R) (S := ℂ)).symm (x,0)))=0
      rw [← h,RationalWitt.map_comp,LinearMap.comp_apply]
      have hInv := RationalWitt.map_inverse (unitizationProductEquiv R).symm
        ((rationalWittProductEquiv (R := R) (S := ℂ)).symm (x,0))
      rw [StarRingEquiv.symm_symm] at hInv
      rw [hInv]
      have h' := (rationalWittProductEquiv (R := R) (S := ℂ)).apply_symm_apply (x,0)
      exact congrArg Prod.snd h'⟩
  left_inv x := by
    apply Subtype.ext
    have hz : (rationalWittProductEquiv (R := R) (S := ℂ)
        (RationalWitt.map (unitizationProductEquiv R).toNonUnitalStarRingHom x.val)).2=0 := by
      change RationalWitt.map (secondStar R ℂ)
        (RationalWitt.map (unitizationProductEquiv R).toNonUnitalStarRingHom x.val)=0
      rw [← LinearMap.comp_apply,← RationalWitt.map_comp,unitizationProduct_augmentation]
      exact x.property
    change RationalWitt.map (unitizationProductEquiv R).symm.toNonUnitalStarRingHom
      ((rationalWittProductEquiv (R := R) (S := ℂ)).symm
        ((rationalWittProductEquiv (R := R) (S := ℂ)
          (RationalWitt.map (unitizationProductEquiv R).toNonUnitalStarRingHom x.val)).1,0))=x.val
    rw [← hz,Prod.mk.eta,LinearEquiv.symm_apply_apply,RationalWitt.map_inverse]
  right_inv x := by
    change (rationalWittProductEquiv (R := R) (S := ℂ)
      (RationalWitt.map (unitizationProductEquiv R).toNonUnitalStarRingHom
        (RationalWitt.map (unitizationProductEquiv R).symm.toNonUnitalStarRingHom
          ((rationalWittProductEquiv (R := R) (S := ℂ)).symm (x,0))))).1=x
    have hInv := RationalWitt.map_inverse (unitizationProductEquiv R).symm
      ((rationalWittProductEquiv (R := R) (S := ℂ)).symm (x,0))
    rw [StarRingEquiv.symm_symm] at hInv
    rw [hInv,LinearEquiv.apply_symm_apply]
  map_add' x y := by simp

end Unitization

end Novikov.LTheory
