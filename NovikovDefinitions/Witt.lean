module

public import Mathlib

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix TensorProduct

namespace Novikov

universe u v w

structure HermitianFormData (R : Type u) [Ring R] [StarRing R]
    (ι : Type v) [Fintype ι] where
  projection : Matrix ι ι R
  gram : Matrix ι ι R
  inverse : Matrix ι ι R
  projection_sq : projection * projection = projection
  gram_corner : projectionᴴ * gram * projection = gram
  gram_selfAdjoint : gramᴴ = gram
  inverse_corner : projection * inverse * projectionᴴ = inverse
  inverse_gram : inverse * gram = projection
  gram_inverse : gram * inverse = projectionᴴ

namespace HermitianFormData

variable {R : Type u} [Ring R] [StarRing R]
  {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]

structure Isometry (a : HermitianFormData R ι) (b : HermitianFormData R κ) where
  forward : Matrix κ ι R
  backward : Matrix ι κ R
  forward_corner : b.projection * forward * a.projection = forward
  backward_corner : a.projection * backward * b.projection = backward
  backward_forward : backward * forward = a.projection
  forward_backward : forward * backward = b.projection
  preserves_gram : forwardᴴ * b.gram * forward = a.gram

def projectionForm (p J : Matrix ι ι R) [DecidableEq ι]
    (hp : p * p = p) (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (horth : pᴴ * J = J * p) : HermitianFormData R ι where
  projection := p
  gram := J * p
  inverse := p * J
  projection_sq := hp
  gram_corner := by
    rw [← mul_assoc, horth, mul_assoc, hp, mul_assoc, hp]
  gram_selfAdjoint := by rw [conjTranspose_mul, hJ, horth]
  inverse_corner := by
    have h : J * pᴴ = p * J := by
      calc
        J * pᴴ = J * pᴴ * (J * J) := by rw [hJJ, mul_one]
        _ = J * (pᴴ * J) * J := by simp only [mul_assoc]
        _ = J * (J * p) * J := by rw [horth]
        _ = p * J := by rw [← mul_assoc J J p, hJJ, one_mul]
    rw [← mul_assoc, hp, mul_assoc, h, ← mul_assoc, hp]
  inverse_gram := by rw [mul_assoc, ← mul_assoc J J p, hJJ, one_mul, hp]
  gram_inverse := by
    calc
      J * p * (p * J) = J * (p * p) * J := by simp only [mul_assoc]
      _ = pᴴ * (J * J) := by rw [hp, ← horth, mul_assoc]
      _ = pᴴ := by rw [hJJ, mul_one]

def orthogonalSum (a : HermitianFormData R ι) (b : HermitianFormData R κ) :
    HermitianFormData R (ι ⊕ κ) where
  projection := fromBlocks a.projection 0 0 b.projection
  gram := fromBlocks a.gram 0 0 b.gram
  inverse := fromBlocks a.inverse 0 0 b.inverse
  projection_sq := by simp [fromBlocks_multiply, a.projection_sq, b.projection_sq]
  gram_corner := by simp [fromBlocks_conjTranspose, fromBlocks_multiply, a.gram_corner, b.gram_corner]
  gram_selfAdjoint := by simp [fromBlocks_conjTranspose, a.gram_selfAdjoint, b.gram_selfAdjoint]
  inverse_corner := by simp [fromBlocks_conjTranspose, fromBlocks_multiply, a.inverse_corner, b.inverse_corner]
  inverse_gram := by simp [fromBlocks_multiply, a.inverse_gram, b.inverse_gram]
  gram_inverse := by simp [fromBlocks_conjTranspose, fromBlocks_multiply, a.gram_inverse, b.gram_inverse]

def hyperbolic (p : Matrix ι ι R) (hp : p * p = p) : HermitianFormData R (ι ⊕ ι) where
  projection := fromBlocks p 0 0 pᴴ
  gram := fromBlocks 0 pᴴ p 0
  inverse := fromBlocks 0 p pᴴ 0
  projection_sq := by simp [fromBlocks_multiply, hp, ← conjTranspose_mul]
  gram_corner := by simp [fromBlocks_multiply, fromBlocks_conjTranspose, hp, ← conjTranspose_mul]
  gram_selfAdjoint := by simp [fromBlocks_conjTranspose]
  inverse_corner := by simp [fromBlocks_multiply, fromBlocks_conjTranspose, hp, ← conjTranspose_mul]
  inverse_gram := by simp [fromBlocks_multiply, hp, ← conjTranspose_mul]
  gram_inverse := by simp [fromBlocks_multiply, fromBlocks_conjTranspose, hp, ← conjTranspose_mul]

end HermitianFormData

structure HermitianForm (R : Type u) [Ring R] [StarRing R] where
  size : ℕ
  data : HermitianFormData R (Fin size)

namespace HermitianForm

variable {R : Type u} [Ring R] [StarRing R]

def generator (b : HermitianForm R) : FreeAbelianGroup (HermitianForm R) := FreeAbelianGroup.of b

inductive WittRelation (R : Type u) [Ring R] [StarRing R] :
    FreeAbelianGroup (HermitianForm R) → Prop
  | isometry (a b : HermitianForm R) (h : a.data.Isometry b.data) :
      WittRelation R (generator a - generator b)
  | sum (a b c : HermitianForm R) (h : (a.data.orthogonalSum b.data).Isometry c.data) :
      WittRelation R (generator c - generator a - generator b)
  | hyperbolic (b : HermitianForm R) (n : ℕ) (p : Matrix (Fin n) (Fin n) R)
      (hp : p * p = p) (h : (HermitianFormData.hyperbolic p hp).Isometry b.data) :
      WittRelation R (generator b)

def relations (R : Type u) [Ring R] [StarRing R] : AddSubgroup (FreeAbelianGroup (HermitianForm R)) :=
  AddSubgroup.closure {x | WittRelation R x}

end HermitianForm

abbrev Witt (R : Type u) [Ring R] [StarRing R] :=
  FreeAbelianGroup (HermitianForm R) ⧸ HermitianForm.relations R

namespace Witt

variable {R : Type u} [Ring R] [StarRing R]

def of (b : HermitianForm R) : Witt R := QuotientAddGroup.mk' _ (b.generator)

end Witt

namespace HermitianFormData

variable {R : Type u} [Ring R] [StarRing R]
  {S : Type v} [Ring S] [StarRing S] {ι : Type w} [Fintype ι]

def map (f : R →⋆ₙ+* S) (a : HermitianFormData R ι) : HermitianFormData S ι where
  projection := a.projection.map f
  gram := a.gram.map f
  inverse := a.inverse.map f
  projection_sq := by simpa only [Matrix.map_mul] using congrArg (fun p => Matrix.map p f) a.projection_sq
  gram_corner := by simpa only [Matrix.map_mul, Matrix.conjTranspose_map f (map_star f)] using congrArg (fun p => Matrix.map p f) a.gram_corner
  gram_selfAdjoint := by simpa only [Matrix.conjTranspose_map f (map_star f)] using congrArg (fun p => Matrix.map p f) a.gram_selfAdjoint
  inverse_corner := by simpa only [Matrix.map_mul, Matrix.conjTranspose_map f (map_star f)] using congrArg (fun p => Matrix.map p f) a.inverse_corner
  inverse_gram := by simpa only [Matrix.map_mul] using congrArg (fun p => Matrix.map p f) a.inverse_gram
  gram_inverse := by simpa only [Matrix.map_mul, Matrix.conjTranspose_map f (map_star f)] using congrArg (fun p => Matrix.map p f) a.gram_inverse

def Isometry.map (f : R →⋆ₙ+* S) {κ : Type*} [Fintype κ]
    {a : HermitianFormData R ι} {b : HermitianFormData R κ} (h : a.Isometry b) :
    (a.map f).Isometry (b.map f) where
  forward := h.forward.map f
  backward := h.backward.map f
  forward_corner := by simpa only [HermitianFormData.map, Matrix.map_mul] using congrArg (fun p => Matrix.map p f) h.forward_corner
  backward_corner := by simpa only [HermitianFormData.map, Matrix.map_mul] using congrArg (fun p => Matrix.map p f) h.backward_corner
  backward_forward := by simpa only [HermitianFormData.map, Matrix.map_mul] using congrArg (fun p => Matrix.map p f) h.backward_forward
  forward_backward := by simpa only [HermitianFormData.map, Matrix.map_mul] using congrArg (fun p => Matrix.map p f) h.forward_backward
  preserves_gram := by simpa only [HermitianFormData.map, Matrix.map_mul, Matrix.conjTranspose_map f (map_star f)] using congrArg (fun p => Matrix.map p f) h.preserves_gram

end HermitianFormData

namespace HermitianForm

variable {R : Type u} [Ring R] [StarRing R] {S : Type v} [Ring S] [StarRing S]

def map (f : R →⋆ₙ+* S) (a : HermitianForm R) : HermitianForm S := ⟨a.size, a.data.map f⟩

end HermitianForm

namespace Witt

variable {R : Type u} [Ring R] [StarRing R] {S : Type v} [Ring S] [StarRing S]

def mapAux (f : R →⋆ₙ+* S) : FreeAbelianGroup (HermitianForm R) →+ Witt S :=
  FreeAbelianGroup.lift fun a => of (a.map f)

def map (f : R →⋆ₙ+* S) : Witt R →+ Witt S :=
  QuotientAddGroup.lift _ (mapAux f) (by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change HermitianForm.WittRelation R x at hx
    change mapAux f x = 0
    cases hx with
    | isometry a b h =>
      simp only [mapAux, HermitianForm.generator, of]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (AddSubgroup.subset_closure (.isometry (a.map f) (b.map f) (h.map f)))
    | sum a b c h =>
      have hm : (a.data.orthogonalSum b.data).map f = (a.data.map f).orthogonalSum (b.data.map f) := by
        simp only [HermitianFormData.map, HermitianFormData.orthogonalSum, fromBlocks_map,
          Matrix.map_zero f (map_zero f)]
      have hi : ((a.data.map f).orthogonalSum (b.data.map f)).Isometry (c.data.map f) := hm ▸ h.map f
      simp only [mapAux, HermitianForm.generator, of]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (AddSubgroup.subset_closure (.sum (a.map f) (b.map f) (c.map f) hi))
    | hyperbolic b n p hp h =>
      have hp' : p.map f * p.map f = p.map f := by
        simpa only [Matrix.map_mul] using congrArg (fun p => Matrix.map p f) hp
      have hm : (HermitianFormData.hyperbolic p hp).map f = HermitianFormData.hyperbolic (p.map f) hp' := by
        simp only [HermitianFormData.map, HermitianFormData.hyperbolic, fromBlocks_map, Matrix.map_zero f (map_zero f),
          Matrix.conjTranspose_map f (map_star f)]
      have hi : (HermitianFormData.hyperbolic (p.map f) hp').Isometry (b.data.map f) := hm ▸ h.map f
      simp only [mapAux, HermitianForm.generator, FreeAbelianGroup.lift_apply_of, of]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (AddSubgroup.subset_closure (.hyperbolic (b.map f) n (p.map f) hp' hi)))

end Witt

abbrev RationalWitt (R : Type u) [Ring R] [StarRing R] := ℚ ⊗[ℤ] Witt R

namespace RationalWitt

variable {R : Type u} [Ring R] [StarRing R]

def of (b : HermitianForm R) : RationalWitt R := (1 : ℚ) ⊗ₜ[ℤ] Witt.of b

variable {S : Type v} [Ring S] [StarRing S]

def map (f : R →⋆ₙ+* S) : RationalWitt R →ₗ[ℤ] RationalWitt S :=
  TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) (Witt.map f).toIntLinearMap

end RationalWitt

section Unitization

variable (A : Type u) [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]

def augmentation : Unitization ℂ A →⋆ₙ+* ℂ :=
  { (Unitization.fstHom ℂ A).toRingHom.toNonUnitalRingHom with map_star' := fun _ => rfl }

def scalarSection : ℂ →⋆ₙ+* Unitization ℂ A :=
  { (Unitization.inlRingHom ℂ A).toNonUnitalRingHom with map_star' := Unitization.inl_star }

abbrev ReducedWitt := (Witt.map (augmentation A)).ker

abbrev ReducedRationalWitt := (RationalWitt.map (augmentation A)).ker

end Unitization

end Novikov

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

def reindex (a : HermitianFormData R ι) (e : ι ≃ κ) : HermitianFormData R κ where
  projection := a.projection.submatrix e.symm e.symm
  gram := a.gram.submatrix e.symm e.symm
  inverse := a.inverse.submatrix e.symm e.symm
  projection_sq := by rw [submatrix_mul_equiv, a.projection_sq]
  gram_corner := by rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, a.gram_corner]
  gram_selfAdjoint := by rw [conjTranspose_submatrix, a.gram_selfAdjoint]
  inverse_corner := by rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, a.inverse_corner]
  inverse_gram := by rw [submatrix_mul_equiv, a.inverse_gram]
  gram_inverse := by rw [submatrix_mul_equiv, a.gram_inverse, conjTranspose_submatrix]

def toFin (a : HermitianFormData R ι) : HermitianForm R :=
  ⟨Fintype.card ι, a.reindex (Fintype.equivFin ι)⟩

end Novikov.HermitianFormData

namespace Novikov.Witt

variable {R : Type*} [Ring R] [StarRing R] {ι : Type*} [Fintype ι]

def ofData (a : HermitianFormData R ι) : Witt R := of a.toFin

end Novikov.Witt

namespace Novikov

variable {ι d R : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  [NormedRing R] [StarRing R]

local notation "M" => Matrix ι ι (Matrix d d R)

def blockClass (p J : M) (hp : p * p = p) (hJ : star J = J) (hJJ : J * J = 1)
    (horth : star p * J = J * p) : Witt R :=
  let f := Matrix.compRingEquiv ι d R
  Witt.ofData (HermitianFormData.projectionForm (f p) (f J)
    (by rw [← map_mul, hp])
    (congrArg f hJ)
    (by rw [← map_mul, hJJ, map_one])
    ((map_mul f _ _).symm.trans ((congrArg f horth).trans (map_mul f _ _))))

end Novikov

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R]
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def reindexIsometry (a : HermitianFormData R ι) (e : ι ≃ κ) :
    a.Isometry (a.reindex e) where
  forward := a.projection.submatrix e.symm (Equiv.refl ι)
  backward := a.projection.submatrix (Equiv.refl ι) e.symm
  forward_corner := by
    change (a.projection.submatrix e.symm e.symm) * (a.projection.submatrix e.symm (Equiv.refl ι)) *
      a.projection.submatrix (Equiv.refl ι) (Equiv.refl ι) = _
    rw [submatrix_mul_equiv, submatrix_mul_equiv, a.projection_sq, a.projection_sq]
  backward_corner := by
    change (a.projection.submatrix (Equiv.refl ι) (Equiv.refl ι)) *
      (a.projection.submatrix (Equiv.refl ι) e.symm) * (a.projection.submatrix e.symm e.symm) = _
    rw [submatrix_mul_equiv, submatrix_mul_equiv, a.projection_sq, a.projection_sq]
  backward_forward := by
    simp only [submatrix_mul_equiv, a.projection_sq, Equiv.coe_refl, submatrix_id_id]
  forward_backward := by rw [submatrix_mul_equiv, a.projection_sq]; rfl
  preserves_gram := by
    rw [show (a.projection.submatrix e.symm (Equiv.refl ι))ᴴ =
      a.projectionᴴ.submatrix (Equiv.refl ι) e.symm from (conjTranspose_submatrix _ _ _)]
    simp only [HermitianFormData.reindex, submatrix_mul_equiv, a.gram_corner, Equiv.coe_refl, submatrix_id_id]

def Isometry.reindex {a : HermitianFormData R ι} {b : HermitianFormData R κ}
    (h : a.Isometry b) (e : ι ≃ ι') (e' : κ ≃ κ') :
    (a.reindex e).Isometry (b.reindex e') where
  forward := h.forward.submatrix e'.symm e.symm
  backward := h.backward.submatrix e.symm e'.symm
  forward_corner := by
    simp only [HermitianFormData.reindex, submatrix_mul_equiv, h.forward_corner]
  backward_corner := by
    simp only [HermitianFormData.reindex, submatrix_mul_equiv, h.backward_corner]
  backward_forward := by rw [submatrix_mul_equiv, h.backward_forward]; rfl
  forward_backward := by rw [submatrix_mul_equiv, h.forward_backward]; rfl
  preserves_gram := by simp only [HermitianFormData.reindex, conjTranspose_submatrix, submatrix_mul_equiv, h.preserves_gram]

def Isometry.refl (a : HermitianFormData R ι) : a.Isometry a where
  forward := a.projection
  backward := a.projection
  forward_corner := by rw [a.projection_sq, a.projection_sq]
  backward_corner := by rw [a.projection_sq, a.projection_sq]
  backward_forward := a.projection_sq
  forward_backward := a.projection_sq
  preserves_gram := a.gram_corner

end Novikov.HermitianFormData
