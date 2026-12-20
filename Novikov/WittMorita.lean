module

public import Novikov.WittProjection

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

namespace Novikov


variable {R : Type*} [Ring R] [StarRing R]
  {ι κ μ d : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype d] [DecidableEq d]

omit [StarRing R] [Fintype ι] [Fintype μ] [DecidableEq d] in
theorem comp_mul_rect (a : Matrix ι κ (Matrix d d R)) (b : Matrix κ μ (Matrix d d R)) :
    Matrix.comp ι μ d d R (a * b) = Matrix.comp ι κ d d R a * Matrix.comp κ μ d d R b := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [Matrix.comp_apply, Matrix.mul_apply, Matrix.sum_apply]
  exact (Fintype.sum_prod_type (fun x : κ × d => a i x.1 k x.2 * b x.1 j x.2 l)).symm

omit [Fintype ι] [Fintype κ] [Fintype d] [DecidableEq d] in
@[simp] theorem comp_conjTranspose_rect (a : Matrix ι κ (Matrix d d R)) :
    Matrix.comp κ ι d d R aᴴ = (Matrix.comp ι κ d d R a)ᴴ := rfl

namespace HermitianFormData

def flatten (a : HermitianFormData (Matrix d d R) ι) : HermitianFormData R (ι × d) where
  projection := Matrix.comp ι ι d d R a.projection
  gram := Matrix.comp ι ι d d R a.gram
  inverse := Matrix.comp ι ι d d R a.inverse
  projection_sq := by simpa only [comp_mul_rect] using congrArg (Matrix.comp ι ι d d R) a.projection_sq
  gram_corner := by simpa only [comp_mul_rect, comp_conjTranspose_rect] using congrArg (Matrix.comp ι ι d d R) a.gram_corner
  gram_selfAdjoint := by simpa only [comp_conjTranspose_rect] using congrArg (Matrix.comp ι ι d d R) a.gram_selfAdjoint
  inverse_corner := by simpa only [comp_mul_rect, comp_conjTranspose_rect] using congrArg (Matrix.comp ι ι d d R) a.inverse_corner
  inverse_gram := by simpa only [comp_mul_rect] using congrArg (Matrix.comp ι ι d d R) a.inverse_gram
  gram_inverse := by simpa only [comp_mul_rect, comp_conjTranspose_rect] using congrArg (Matrix.comp ι ι d d R) a.gram_inverse

def Isometry.flatten {a : HermitianFormData (Matrix d d R) ι} {b : HermitianFormData (Matrix d d R) κ}
    (h : a.Isometry b) : a.flatten.Isometry b.flatten where
  forward := Matrix.comp κ ι d d R h.forward
  backward := Matrix.comp ι κ d d R h.backward
  forward_corner := by simpa only [HermitianFormData.flatten, comp_mul_rect] using congrArg (Matrix.comp κ ι d d R) h.forward_corner
  backward_corner := by simpa only [HermitianFormData.flatten, comp_mul_rect] using congrArg (Matrix.comp ι κ d d R) h.backward_corner
  backward_forward := by simpa only [HermitianFormData.flatten, comp_mul_rect] using congrArg (Matrix.comp ι ι d d R) h.backward_forward
  forward_backward := by simpa only [HermitianFormData.flatten, comp_mul_rect] using congrArg (Matrix.comp κ κ d d R) h.forward_backward
  preserves_gram := by simpa only [HermitianFormData.flatten, comp_mul_rect, comp_conjTranspose_rect] using congrArg (Matrix.comp ι ι d d R) h.preserves_gram

theorem flatten_sum_reindex (a : HermitianFormData (Matrix d d R) ι) (b : HermitianFormData (Matrix d d R) κ) :
    ((a.orthogonalSum b).flatten).reindex (Equiv.sumProdDistrib ι κ d) = a.flatten.orthogonalSum b.flatten := by
  apply HermitianFormData.ext' <;> ext (i | i) (j | j) <;>
    rcases i with ⟨i,t⟩ <;> rcases j with ⟨j,u⟩ <;> rfl

theorem flatten_hyperbolic_reindex (p : Matrix ι ι (Matrix d d R)) (hp : p * p = p) :
    ((hyperbolic p hp).flatten).reindex (Equiv.sumProdDistrib ι ι d) =
      hyperbolic (Matrix.comp ι ι d d R p) (by simpa only [comp_mul_rect] using congrArg (Matrix.comp ι ι d d R) hp) := by
  apply HermitianFormData.ext' <;> ext (i | i) (j | j) <;>
    rcases i with ⟨i,t⟩ <;> rcases j with ⟨j,u⟩ <;> rfl

end HermitianFormData

namespace Witt

variable (R d)

def flattenAux : FreeAbelianGroup (HermitianForm (Matrix d d R)) →+ Witt R :=
  FreeAbelianGroup.lift fun b => Witt.ofData b.data.flatten

theorem flattenAux_relations : HermitianForm.relations (Matrix d d R) ≤ (flattenAux R d).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change HermitianForm.WittRelation (Matrix d d R) x at hx
  change flattenAux R d x = 0
  cases hx with
  | isometry a b h =>
    simp only [map_sub, flattenAux, HermitianForm.generator, FreeAbelianGroup.lift_apply_of]
    exact sub_eq_zero.mpr (ofData_isometry _ _ h.flatten)
  | sum a b c h =>
    simp only [map_sub, flattenAux, HermitianForm.generator, FreeAbelianGroup.lift_apply_of]
    have h₁ := ofData_isometry _ _ h.flatten
    have h₂ := ofData_isometry _ _ ((a.data.orthogonalSum b.data).flatten.reindexIsometry
      (Equiv.sumProdDistrib (Fin a.size) (Fin b.size) d))
    rw [HermitianFormData.flatten_sum_reindex, ofData_sum] at h₂
    rw [← h₁, h₂]
    abel
  | hyperbolic b n p hp h =>
    simp only [flattenAux, HermitianForm.generator, FreeAbelianGroup.lift_apply_of]
    have h₁ := ofData_isometry _ _ h.flatten
    have h₂ := ofData_isometry _ _ ((HermitianFormData.hyperbolic p hp).flatten.reindexIsometry
      (Equiv.sumProdDistrib (Fin n) (Fin n) d))
    rw [HermitianFormData.flatten_hyperbolic_reindex, ofData_hyperbolic] at h₂
    exact h₁ ▸ h₂

def flatten : Witt (Matrix d d R) →+ Witt R := QuotientAddGroup.lift _ (flattenAux R d) (flattenAux_relations R d)

@[simp] theorem flatten_of (b : HermitianForm (Matrix d d R)) :
    flatten R d (of b) = ofData b.data.flatten := by
  change flattenAux R d b.generator = _
  exact FreeAbelianGroup.lift_apply_of _ _

end Witt

section Corner

variable [DecidableEq ι] [DecidableEq κ]

def cornerHom (k : d) : R →⋆ₙ+* Matrix d d R where
  toFun := single k k
  map_zero' := by simp
  map_add' a b := Matrix.single_add k k a b
  map_mul' a b := (Matrix.single_mul_single_same a k k k b).symm
  map_star' a := (Matrix.conjTranspose_single k k a).symm

namespace HermitianFormData

def isometryOfPartialEmbedding (a : HermitianFormData R ι) (b : HermitianFormData R κ)
    (U : Matrix κ ι R) (hU : Uᴴ * U = 1)
    (hp : b.projection = U * a.projection * Uᴴ) (hb : b.gram = U * a.gram * Uᴴ) : a.Isometry b where
  forward := U * a.projection
  backward := a.projection * Uᴴ
  forward_corner := by
    rw [hp]
    calc
      U * a.projection * Uᴴ * (U * a.projection) * a.projection =
          U * a.projection * (Uᴴ * U) * (a.projection * a.projection) := by simp only [Matrix.mul_assoc]
      _ = U * a.projection := by rw [hU, Matrix.mul_one, a.projection_sq, Matrix.mul_assoc, a.projection_sq]
  backward_corner := by
    rw [hp]
    calc
      a.projection * (a.projection * Uᴴ) * (U * a.projection * Uᴴ) =
        (a.projection * a.projection) * (Uᴴ * U) * a.projection * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [a.projection_sq, hU, Matrix.mul_one, a.projection_sq]
  backward_forward := by
    calc
      a.projection * Uᴴ * (U * a.projection) = a.projection * (Uᴴ * U) * a.projection := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, a.projection_sq]
  forward_backward := by
    rw [hp, Matrix.mul_assoc, ← Matrix.mul_assoc a.projection a.projection Uᴴ, a.projection_sq, ← Matrix.mul_assoc]
  preserves_gram := by
    rw [hb, Matrix.conjTranspose_mul]
    calc
      a.projectionᴴ * Uᴴ * (U * a.gram * Uᴴ) * (U * a.projection) =
        a.projectionᴴ * (Uᴴ * U) * a.gram * (Uᴴ * U) * a.projection := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_one, a.gram_corner]

end HermitianFormData

def scalarPad (k : d) : Matrix (ι × d) ι R := fun i j => if i.1 = j ∧ i.2 = k then 1 else 0

theorem scalarPad_adjoint_mul (k : d) : (scalarPad (ι := ι) (R := R) k)ᴴ * scalarPad (ι := ι) (R := R) k = (1 : Matrix ι ι R) := by
  ext i j
  simp only [Matrix.mul_apply, scalarPad, Matrix.conjTranspose_apply, apply_ite, star_zero, star_one,
    Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst j
    simp [ite_and]
  · simp [hij, ite_and, Ne.symm hij]

theorem scalarPad_conjugate (k : d) (a : Matrix ι ι R) :
    scalarPad (ι := ι) (R := R) k * a * (scalarPad (ι := ι) (R := R) k)ᴴ = Matrix.comp ι ι d d R (a.map (cornerHom k)) := by
  ext ⟨i,t⟩ ⟨j,u⟩
  change (scalarPad (ι := ι) (R := R) k * a * (scalarPad (ι := ι) (R := R) k)ᴴ) (i,t) (j,u) = single k k (a i j) t u
  by_cases ht : t = k <;> by_cases hu : u = k <;>
    simp [Matrix.mul_apply, scalarPad, ht, hu, eq_comm, Matrix.single, Matrix.conjTranspose_apply, apply_ite]
  all_goals intro h; first | exact False.elim (ht h.symm) | exact False.elim (hu h.symm)

namespace HermitianFormData

def flattenCornerIsometry (k : d) (a : HermitianFormData R ι) : a.Isometry ((a.map (cornerHom k)).flatten) :=
  isometryOfPartialEmbedding a _ (scalarPad k) (scalarPad_adjoint_mul _) (scalarPad_conjugate _ _).symm
    (scalarPad_conjugate _ _).symm

end HermitianFormData

def matrixUnitPad (k : d) : Matrix (ι × d) ι (Matrix d d R) :=
  fun i j => if i.1 = j then single k i.2 1 else 0

theorem matrixUnitPad_adjoint_mul (k : d) : (matrixUnitPad (ι := ι) (R := R) k)ᴴ * matrixUnitPad (ι := ι) (R := R) k = (1 : Matrix ι ι (Matrix d d R)) := by
  ext i j : 1
  simp only [Matrix.mul_apply, matrixUnitPad, Matrix.conjTranspose_apply, apply_ite, star_zero,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst j
    simp [Matrix.single_mul_single_same, Matrix.sum_single_one]
  · simp [hij, Ne.symm hij]

omit [StarRing R] in
theorem matrixUnitPad_mul (k : d) (a : Matrix ι ι (Matrix d d R)) (i : ι) (t : d) (j : ι) :
    (matrixUnitPad (ι := ι) (R := R) k * a) (i,t) j = single k t 1 * a i j := by
  simp [Matrix.mul_apply, matrixUnitPad]

theorem matrixUnitPad_conjugate (k : d) (a : Matrix ι ι (Matrix d d R)) :
    matrixUnitPad (ι := ι) (R := R) k * a * (matrixUnitPad (ι := ι) (R := R) k)ᴴ = (Matrix.comp ι ι d d R a).map (cornerHom k) := by
  ext ⟨i,t⟩ ⟨j,u⟩ : 1
  change (matrixUnitPad (ι := ι) (R := R) k * a * (matrixUnitPad (ι := ι) (R := R) k)ᴴ) (i,t) (j,u) = single k k (a i j t u)
  rw [Matrix.mul_apply]
  simp only [matrixUnitPad_mul, Matrix.conjTranspose_apply, matrixUnitPad, apply_ite, star_zero,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
  rw [Finset.sum_eq_single j]
  · simp [Matrix.single_mul_mul_single]
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

namespace HermitianFormData

def cornerFlattenIsometry (k : d) (a : HermitianFormData (Matrix d d R) ι) : a.Isometry (a.flatten.map (cornerHom k)) :=
  isometryOfPartialEmbedding a _ (matrixUnitPad k) (matrixUnitPad_adjoint_mul _)
    (matrixUnitPad_conjugate _ _).symm (matrixUnitPad_conjugate _ _).symm

end HermitianFormData

namespace Witt

theorem flatten_comp_corner (k : d) : (flatten R d).comp (map (cornerHom (R := R) k)) = AddMonoidHom.id (Witt R) := by
  apply Witt.hom_ext
  intro b
  simp only [AddMonoidHom.comp_apply, map_of, flatten_of, AddMonoidHom.id_apply]
  have h := ofData_isometry _ _ (b.data.flattenCornerIsometry k)
  exact h.symm.trans (ofData_fin b)

theorem corner_comp_flatten (k : d) : (map (cornerHom (R := R) k)).comp (flatten R d) = AddMonoidHom.id (Witt (Matrix d d R)) := by
  apply Witt.hom_ext
  intro b
  simp only [AddMonoidHom.comp_apply, flatten_of, AddMonoidHom.id_apply]
  rw [map_ofData]
  have h := ofData_isometry _ _ (b.data.cornerFlattenIsometry k)
  exact h.symm.trans (ofData_fin b)

def matrixCornerEquiv (k : d) : Witt R ≃+ Witt (Matrix d d R) where
  toFun := Witt.map (cornerHom (R := R) k)
  invFun := Witt.flatten R d
  left_inv x := by
    change ((flatten R d).comp (map (cornerHom (R := R) k))) x = x
    rw [flatten_comp_corner, AddMonoidHom.id_apply]
  right_inv x := by
    change ((map (cornerHom (R := R) k)).comp (flatten R d)) x = x
    rw [corner_comp_flatten, AddMonoidHom.id_apply]
  map_add' x y := by
    change Witt.map (cornerHom (R := R) k) (x+y) = Witt.map (cornerHom (R := R) k) x + Witt.map (cornerHom (R := R) k) y
    exact map_add (Witt.map (cornerHom (R := R) k)) x y

end Witt

namespace RationalWitt

def matrixCornerEquiv (k : d) : RationalWitt R ≃ₗ[ℤ] RationalWitt (Matrix d d R) :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) ((Witt.matrixCornerEquiv (R := R) k).toIntLinearEquiv)

@[simp] theorem matrixCornerEquiv_toLinearMap (k : d) :
    (matrixCornerEquiv (R := R) k).toLinearMap = RationalWitt.map (cornerHom k) := by
  apply TensorProduct.ext'
  intro q x
  rfl

end RationalWitt

end Corner

end Novikov

namespace Novikov.Witt

open HermitianFormData

variable {R d ι : Type*} [Ring R] [StarRing R] [Fintype d] [DecidableEq d] [Fintype ι]

theorem flatten_ofData (a : HermitianFormData (Matrix d d R) ι) :
    flatten R d (ofData a) = ofData a.flatten := by
  rw [ofData,flatten_of]
  let e : (Fin (Fintype.card ι) × d) ≃ (ι × d) :=
    (Fintype.equivFin ι).symm.prodCongr (Equiv.refl d)
  have h : a.toFin.data.flatten.reindex e = a.flatten := by
    apply HermitianFormData.ext'
    · ext i j
      change a.projection ((Fintype.equivFin ι).symm (Fintype.equivFin ι i.1))
        ((Fintype.equivFin ι).symm (Fintype.equivFin ι j.1)) i.2 j.2 = a.projection i.1 j.1 i.2 j.2
      simp
    · ext i j
      change a.gram ((Fintype.equivFin ι).symm (Fintype.equivFin ι i.1))
        ((Fintype.equivFin ι).symm (Fintype.equivFin ι j.1)) i.2 j.2 = a.gram i.1 j.1 i.2 j.2
      simp
    · ext i j
      change a.inverse ((Fintype.equivFin ι).symm (Fintype.equivFin ι i.1))
        ((Fintype.equivFin ι).symm (Fintype.equivFin ι j.1)) i.2 j.2 = a.inverse i.1 j.1 i.2 j.2
      simp
  exact (ofData_reindex _ e).symm.trans (congrArg ofData h)

end Novikov.Witt

