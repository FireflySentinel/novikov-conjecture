module

public import Novikov.ProjectiveAdjointMap
public import Novikov.WittMorita

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical Matrix TensorProduct

namespace Novikov.ProjectiveMatrixMorita

universe u

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} {d : Type} [Ring R] [StarRing R] [Fintype d] [DecidableEq d]

abbrev Free (R : Type u) [Ring R] := Mat_ (SingleObj R)

def flattenObj (X : Free (Matrix d d R)) : Free R where
  ι := X.ι × d
  X := fun _ => SingleObj.star R

def flattenHom {X Y : Free (Matrix d d R)} (f : X ⟶ Y) : flattenObj X ⟶ flattenObj Y :=
  fun i j => f i.1 j.1 j.2 i.2

omit [StarRing R] in
theorem flattenHom_comp {X Y Z : Free (Matrix d d R)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    flattenHom (f ≫ g)=flattenHom f ≫ flattenHom g := by
  apply Mat_.hom_ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  let F (t : Y.ι) : Matrix d d R := f i t
  let G (t : Y.ι) : Matrix d d R := g t j
  change (∑ t : Y.ι,G t*F t) l k=∑ x : Y.ι×d,G x.1 l x.2*F x.1 x.2 k
  simp only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]

theorem flattenHom_adjoint {X Y : Free (Matrix d d R)} (f : X ⟶ Y) :
    flattenHom ((singleObjAdjointData (Matrix d d R)).matrixAdjoint f)=
      (singleObjAdjointData R).matrixAdjoint (flattenHom f) := rfl

def cornerObj (X : Free R) : Free (Matrix d d R) where
  ι := X.ι
  X := X.X

def cornerEntryHom (k : d) {X Y : Free R} (f : X ⟶ Y) : cornerObj (d:=d) X ⟶ cornerObj (d:=d) Y :=
  fun i j => cornerHom k (f i j)

theorem cornerEntryHom_comp (k : d) {X Y Z : Free R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cornerEntryHom k (f ≫ g)=cornerEntryHom k f ≫ cornerEntryHom k g := by
  apply Mat_.hom_ext
  intro i j
  change cornerHom k (∑ t : Y.ι, (g t j : R)*(f i t : R)) =
    ∑ t : Y.ι, cornerHom k (g t j : R)*cornerHom k (f i t : R)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun _ _ => map_mul _ _ _)

theorem cornerEntryHom_adjoint (k : d) {X Y : Free R} (f : X ⟶ Y) :
    cornerEntryHom k ((singleObjAdjointData R).matrixAdjoint f)=
      (singleObjAdjointData (Matrix d d R)).matrixAdjoint (cornerEntryHom k f) := by
  apply Mat_.hom_ext
  intro j i
  exact map_star (cornerHom (R:=R) k) (f i j)

open ProjectiveLFunctor

abbrev flattenAdjointMap :
    AdjointMap (singleObjAdjointData (Matrix d d R)).matrixAdjointData
      (singleObjAdjointData R).matrixAdjointData where
  obj := flattenObj
  map := { toFun := flattenHom, map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_comp := flattenHom_comp
  map_adj := flattenHom_adjoint

abbrev cornerAdjointMap (k : d) :
    AdjointMap (singleObjAdjointData R).matrixAdjointData
      (singleObjAdjointData (Matrix d d R)).matrixAdjointData where
  obj := cornerObj
  map :=
    { toFun := cornerEntryHom k
      map_zero' := by
        apply Mat_.hom_ext
        intro i j
        exact map_zero (cornerHom (R:=R) k)
      map_add' := by
        intro f g
        apply Mat_.hom_ext
        intro i j
        exact map_add (cornerHom (R:=R) k) (f i j) (g i j) }
  map_comp := cornerEntryHom_comp k
  map_adj := cornerEntryHom_adjoint k

omit [Fintype d] in
private theorem scalarPad_conjugate_rect {ι κ : Type} [Fintype ι] [Fintype κ]
    (k : d) (f : Matrix ι κ R) (i : ι) (j : κ) (t u : d) :
    ((scalarPad k * f : Matrix (ι×d) κ R) * (scalarPad (ι:=κ) (R:=R) k)ᴴ) (i,t) (j,u) =
      Matrix.single k k (f i j) t u := by
  by_cases ht : t = k <;> by_cases hu : u = k <;>
    simp [Matrix.mul_apply, scalarPad, ht, hu, eq_comm, Matrix.single,
      Matrix.conjTranspose_apply, apply_ite]
  all_goals intro h; first | exact False.elim (ht h.symm) | exact False.elim (hu h.symm)

def scalarInclusion (k : d) (X : Free R) :
    X ⟶ ((cornerAdjointMap k).comp flattenAdjointMap).obj X := by
  change X ⟶ flattenObj (cornerObj (d:=d) X)
  exact fun i j => scalarPad k j i

def scalarUnitaryInclusion (k : d) :
    ((cornerAdjointMap (R:=R) k).comp flattenAdjointMap).UnitaryInclusion where
  inclusion := scalarInclusion k
  isometric X := by
    apply Mat_.hom_ext
    intro i j
    change ((scalarPad (ι:=X.ι) (R:=R) k)ᴴ * scalarPad k : Matrix X.ι X.ι R) j i = (𝟙 X) i j
    rw [scalarPad_adjoint_mul]
    by_cases h : i=j
    · subst j
      exact (Matrix.one_apply_eq i).trans (Mat_.id_apply_self X i).symm
    · exact (Matrix.one_apply_ne (Ne.symm h)).trans (Mat_.id_apply_of_ne X i j h).symm
  compresses {X Y} f := by
    apply Mat_.hom_ext
    intro i j
    change X.ι × d at i
    change Y.ι × d at j
    let a : Matrix Y.ι X.ι R := fun j i => f i j
    change ((scalarPad k * a : Matrix (Y.ι×d) X.ι R) * (scalarPad (ι:=X.ι) (R:=R) k)ᴴ) j i =
      Matrix.single k k (a j.1 i.1) j.2 i.2
    exact scalarPad_conjugate_rect k a j.1 i.1 j.2 i.2

private theorem matrixUnitPad_conjugate_rect {ι κ : Type} [Fintype ι] [Fintype κ]
    (k : d) (f : Matrix ι κ (Matrix d d R)) (i : ι) (j : κ) (t u : d) :
    ((matrixUnitPad k * f : Matrix (ι×d) κ (Matrix d d R)) *
      (matrixUnitPad (ι:=κ) (R:=R) k)ᴴ) (i,t) (j,u) =
      Matrix.single k k (f i j t u) := by
  have h (j : κ) : (matrixUnitPad k * f : Matrix (ι×d) κ (Matrix d d R)) (i,t) j =
      Matrix.single k t 1 * f i j := by
    simp [Matrix.mul_apply, matrixUnitPad]
  rw [Matrix.mul_apply]
  simp only [h, Matrix.conjTranspose_apply, matrixUnitPad, apply_ite, star_zero,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
  rw [Finset.sum_eq_single j]
  · simp [Matrix.single_mul_mul_single]
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

def matrixInclusion (k : d) (X : Free (Matrix d d R)) :
    X ⟶ (flattenAdjointMap.comp (cornerAdjointMap k)).obj X := by
  change X ⟶ cornerObj (d:=d) (flattenObj X)
  exact fun i j => matrixUnitPad k j i

def matrixUnitaryInclusion (k : d) :
    ((flattenAdjointMap (R:=R)).comp (cornerAdjointMap k)).UnitaryInclusion where
  inclusion := matrixInclusion k
  isometric X := by
    apply Mat_.hom_ext
    intro i j
    change ((matrixUnitPad (ι:=X.ι) (R:=R) k)ᴴ * matrixUnitPad k :
      Matrix X.ι X.ι (Matrix d d R)) j i = (𝟙 X) i j
    rw [matrixUnitPad_adjoint_mul]
    by_cases h : i=j
    · subst j
      exact (Matrix.one_apply_eq i).trans (Mat_.id_apply_self X i).symm
    · exact (Matrix.one_apply_ne (Ne.symm h)).trans (Mat_.id_apply_of_ne X i j h).symm
  compresses {X Y} f := by
    apply Mat_.hom_ext
    intro i j
    change X.ι × d at i
    change Y.ι × d at j
    let a : Matrix Y.ι X.ι (Matrix d d R) := fun j i => f i j
    change ((matrixUnitPad k * a : Matrix (Y.ι×d) X.ι (Matrix d d R)) *
      (matrixUnitPad (ι:=X.ι) (R:=R) k)ᴴ) j i =
      Matrix.single k k (a j.1 i.1 j.2 i.2)
    exact matrixUnitPad_conjugate_rect k a j.1 i.1 j.2 i.2

def projectiveMatrixCornerEquiv (k : d) (n : ℤ) :
    (singleObjAdjointData R).matrixAdjointData.ProjectiveSymmetricL n ≃+
      (singleObjAdjointData (Matrix d d R)).matrixAdjointData.ProjectiveSymmetricL n where
  toFun := ProjectiveLFunctor.projectiveSymmetricLMap (cornerAdjointMap k).duality n
  invFun := ProjectiveLFunctor.projectiveSymmetricLMap (flattenAdjointMap (R:=R) (d:=d)).duality n
  left_inv x := DFunLike.congr_fun
    ((cornerAdjointMap k).projectiveSymmetricLMap_comp_eq_id flattenAdjointMap
      (scalarUnitaryInclusion k) n) x
  right_inv x := DFunLike.congr_fun
    (flattenAdjointMap.projectiveSymmetricLMap_comp_eq_id (cornerAdjointMap k)
      (matrixUnitaryInclusion k) n) x
  map_add' := map_add (ProjectiveLFunctor.projectiveSymmetricLMap (cornerAdjointMap k).duality n)

def rationalProjectiveMatrixCornerEquiv (k : d) (n : ℤ) :
    (ℚ ⊗[ℤ] (singleObjAdjointData R).matrixAdjointData.ProjectiveSymmetricL n) ≃ₗ[ℤ]
      (ℚ ⊗[ℤ] (singleObjAdjointData (Matrix d d R)).matrixAdjointData.ProjectiveSymmetricL n) :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (projectiveMatrixCornerEquiv (R:=R) k n).toIntLinearEquiv

end Novikov.ProjectiveMatrixMorita
