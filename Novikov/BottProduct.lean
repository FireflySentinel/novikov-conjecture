module

public import NovikovDefinitions.BottProduct
public import Novikov.Bott

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix

namespace Novikov

variable {K S : Type*} [CommRing K] [Ring S] [Algebra K S] [StarRing K] [StarRing S] [StarModule K S]

omit [StarRing K] [StarRing S] [StarModule K S] in
@[simp] theorem scalarTensor_apply {i j k l : Type*}
    (a : Matrix i j K) (b : Matrix k l S) (x : i×k) (y : j×l) :
    scalarTensor a b x y = a x.1 y.1 • b x.2 y.2 := rfl

omit [StarRing K] [StarRing S] [StarModule K S] in
theorem scalarTensor_mul {i j k l m n : Type*} [Fintype j] [Fintype l]
    (a : Matrix i j K) (b : Matrix j k K) (c : Matrix m l S) (d : Matrix l n S) :
    scalarTensor (a*b) (c*d) = scalarTensor a c * scalarTensor b d :=
  Matrix.kroneckerMapBilinear_mul_mul _ (fun _ _ _ _ => (smul_mul_smul_comm _ _ _ _).symm) _ _ _ _

theorem scalarTensor_star {i j k l : Type*} (a : Matrix i j K) (b : Matrix k l S) :
    (scalarTensor a b)ᴴ = scalarTensor aᴴ bᴴ := by
  ext x y
  simp [scalarTensor_apply,Matrix.conjTranspose_apply,star_smul]

omit [StarRing K] [StarRing S] [StarModule K S] in
theorem scalarTensor_zero_right {i j k l : Type*} (a : Matrix i j K) :
    scalarTensor a (0 : Matrix k l S) = 0 := by ext; simp

omit [StarRing K] [StarRing S] [StarModule K S] in
theorem scalarTensor_add_right {i j k l : Type*} (a : Matrix i j K) (b c : Matrix k l S) :
    scalarTensor a (b+c) = scalarTensor a b + scalarTensor a c := by ext; simp [smul_add]

omit [StarRing K] [StarRing S] [StarModule K S] in
theorem scalarTensor_one {i k : Type*} [DecidableEq i] [DecidableEq k] :
    scalarTensor (1 : Matrix i i K) (1 : Matrix k k S) = 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [scalarTensor_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

namespace HermitianFormData

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def Isometry.exteriorProduct {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
  {a : HermitianFormData K ι} {a' : HermitianFormData K ι'}
  {b : HermitianFormData S κ} {b' : HermitianFormData S κ'}
  (ha : a.Isometry a') (hb : b.Isometry b') :
  (a.exteriorProduct b).Isometry (a'.exteriorProduct b') where
  forward := scalarTensor ha.forward hb.forward
  backward := scalarTensor ha.backward hb.backward
  forward_corner := by
    simp only [HermitianFormData.exteriorProduct,← scalarTensor_mul,ha.forward_corner,hb.forward_corner]
  backward_corner := by
    simp only [HermitianFormData.exteriorProduct,← scalarTensor_mul,ha.backward_corner,hb.backward_corner]
  backward_forward := by simp [HermitianFormData.exteriorProduct,← scalarTensor_mul,ha.backward_forward,hb.backward_forward]
  forward_backward := by simp [HermitianFormData.exteriorProduct,← scalarTensor_mul,ha.forward_backward,hb.forward_backward]
  preserves_gram := by simp [HermitianFormData.exteriorProduct,scalarTensor_star,← scalarTensor_mul,ha.preserves_gram,hb.preserves_gram]

theorem exteriorProduct_orthogonalProjection {p J : Matrix ι ι K} {q L : Matrix κ κ S}
    [DecidableEq ι] [DecidableEq κ]
    (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p)
    (hq : q*q=q) (hL : Lᴴ=L) (hLL : L*L=1) (hqL : qᴴ*L=L*q) :
    (projectionForm p J hp hJ hJJ hpJ).exteriorProduct (projectionForm q L hq hL hLL hqL) =
      projectionForm (scalarTensor p q) (scalarTensor J L)
        (by rw [← scalarTensor_mul,hp,hq])
        (by rw [scalarTensor_star,hJ,hL])
        (by rw [← scalarTensor_mul,hJJ,hLL,scalarTensor_one])
        (by rw [scalarTensor_star,← scalarTensor_mul,← scalarTensor_mul,hpJ,hqL]) := by
  apply HermitianFormData.ext'
  · rfl
  · change scalarTensor (J*p) (L*q) = _
    rw [scalarTensor_mul]
    rfl
  · change scalarTensor (p*J) (q*L) = _
    rw [scalarTensor_mul]
    rfl

theorem exteriorProduct_sum_reindex {κ' : Type*} [Fintype κ'] (a : HermitianFormData K ι)
    (b : HermitianFormData S κ) (c : HermitianFormData S κ') :
    (a.exteriorProduct (b.orthogonalSum c)).reindex (Equiv.prodSumDistrib ι κ κ') =
      (a.exteriorProduct b).orthogonalSum (a.exteriorProduct c) := by
  apply HermitianFormData.ext'
  <;> ext ij kl
  <;> rcases ij with ⟨i,j⟩|⟨i,j⟩
  <;> rcases kl with ⟨k,l⟩|⟨k,l⟩
  <;> simp [HermitianFormData.reindex,orthogonalSum,exteriorProduct,scalarTensor_apply]

theorem exteriorProduct_sum_class {κ' : Type*} [Fintype κ'] (a : HermitianFormData K ι)
    (b : HermitianFormData S κ) (c : HermitianFormData S κ') :
    Witt.ofData (a.exteriorProduct (b.orthogonalSum c)) =
      Witt.ofData (a.exteriorProduct b) + Witt.ofData (a.exteriorProduct c) := by
  have h := Witt.ofData_isometry _ _ ((a.exteriorProduct (b.orthogonalSum c)).reindexIsometry
    (Equiv.prodSumDistrib ι κ κ'))
  rw [exteriorProduct_sum_reindex,Witt.ofData_sum] at h
  exact h

def reindexHyperbolicExterior (a : HermitianFormData K ι) (p : Matrix κ κ S) (hp : p*p=p) :
    HermitianFormData S ((ι×κ)⊕(ι×κ)) :=
  (a.exteriorProduct (hyperbolic p hp)).reindex (Equiv.prodSumDistrib ι κ κ)

theorem reindexHyperbolicExterior_projection (a : HermitianFormData K ι)
    (p : Matrix κ κ S) (hp : p*p=p) :
    (reindexHyperbolicExterior a p hp).projection =
      fromBlocks (scalarTensor a.projection p) 0 0 (scalarTensor a.projection pᴴ) := by
  ext ij kl
  rcases ij with ⟨i,j⟩|⟨i,j⟩ <;> rcases kl with ⟨k,l⟩|⟨k,l⟩ <;>
    simp [reindexHyperbolicExterior,exteriorProduct,hyperbolic,reindex,scalarTensor_apply]

theorem reindexHyperbolicExterior_gram (a : HermitianFormData K ι)
    (p : Matrix κ κ S) (hp : p*p=p) :
    (reindexHyperbolicExterior a p hp).gram =
      fromBlocks 0 (scalarTensor a.gram pᴴ) (scalarTensor a.gram p) 0 := by
  ext ij kl
  rcases ij with ⟨i,j⟩|⟨i,j⟩ <;> rcases kl with ⟨k,l⟩|⟨k,l⟩ <;>
    simp [reindexHyperbolicExterior,exteriorProduct,hyperbolic,reindex,scalarTensor_apply]

def exteriorHyperbolicIsometry (a : HermitianFormData K ι) (p : Matrix κ κ S) (hp : p*p=p) :
  (reindexHyperbolicExterior a p hp).Isometry
    (hyperbolic (scalarTensor a.projection p) (by rw [← scalarTensor_mul,a.projection_sq,hp])) where
  forward := fromBlocks (scalarTensor a.projection p) 0 0 (scalarTensor a.gram pᴴ)
  backward := fromBlocks (scalarTensor a.projection p) 0 0 (scalarTensor a.inverse pᴴ)
  forward_corner := by
    rw [reindexHyperbolicExterior_projection]
    simp [hyperbolic,scalarTensor_star,Matrix.fromBlocks_multiply,← scalarTensor_mul,
      a.projection_sq,a.projection_star_gram,a.gram_projection,hp,← Matrix.conjTranspose_mul]
  backward_corner := by
    rw [reindexHyperbolicExterior_projection]
    simp [hyperbolic,scalarTensor_star,Matrix.fromBlocks_multiply,← scalarTensor_mul,
      a.projection_sq,a.projection_inverse,a.inverse_projection_star,hp,← Matrix.conjTranspose_mul]
  backward_forward := by
    rw [reindexHyperbolicExterior_projection]
    simp [Matrix.fromBlocks_multiply,← scalarTensor_mul,a.projection_sq,a.inverse_gram,hp,← Matrix.conjTranspose_mul]
  forward_backward := by
    simp [hyperbolic,Matrix.fromBlocks_multiply,scalarTensor_star,← scalarTensor_mul,
      a.projection_sq,a.gram_inverse,hp,← Matrix.conjTranspose_mul]
  preserves_gram := by
    rw [reindexHyperbolicExterior_gram]
    simp [hyperbolic,Matrix.fromBlocks_conjTranspose,scalarTensor_star,Matrix.fromBlocks_multiply,
      ← scalarTensor_mul,a.projection_star_sq,a.gram_selfAdjoint,
      a.gram_projection,a.projection_star_gram,hp,← Matrix.conjTranspose_mul]

theorem exteriorProduct_hyperbolic_class (a : HermitianFormData K ι) (p : Matrix κ κ S)
    (hp : p*p=p) : Witt.ofData (a.exteriorProduct (hyperbolic p hp)) = 0 := by
  have h₁ := Witt.ofData_isometry _ _ ((a.exteriorProduct (hyperbolic p hp)).reindexIsometry
    (Equiv.prodSumDistrib ι κ κ))
  have h₂ := Witt.ofData_isometry _ _ (exteriorHyperbolicIsometry a p hp)
  exact h₁.trans (h₂.trans (Witt.ofData_hyperbolic _ _))

end HermitianFormData

namespace Witt

variable {ι : Type*} [Fintype ι]

theorem exteriorAux_relations (a : HermitianFormData K ι) :
    HermitianForm.relations S ≤ (exteriorAux a).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change HermitianForm.WittRelation S x at hx
  change exteriorAux a x = 0
  cases hx with
  | isometry b c h =>
    simp only [map_sub,exteriorAux,HermitianForm.generator,FreeAbelianGroup.lift_apply_of]
    exact sub_eq_zero.mpr (Witt.ofData_isometry _ _ ((HermitianFormData.Isometry.refl a).exteriorProduct h))
  | sum b c d h =>
    simp only [map_sub,exteriorAux,HermitianForm.generator,FreeAbelianGroup.lift_apply_of]
    rw [← Witt.ofData_isometry _ _ ((HermitianFormData.Isometry.refl a).exteriorProduct h),
      HermitianFormData.exteriorProduct_sum_class]
    abel
  | hyperbolic b n p hp h =>
    simp only [exteriorAux,HermitianForm.generator,FreeAbelianGroup.lift_apply_of]
    exact (Witt.ofData_isometry _ _ ((HermitianFormData.Isometry.refl a).exteriorProduct h)).symm.trans
      (HermitianFormData.exteriorProduct_hyperbolic_class a p hp)

theorem exterior_eq_lift (a : HermitianFormData K ι) :
    exterior (S:=S) a = QuotientAddGroup.lift _ (exteriorAux (S:=S) a) (exteriorAux_relations (S:=S) a) := by
  unfold exterior
  rw [dite_eq_left (exteriorAux_relations (S:=S) a)]

@[simp] theorem exterior_of (a : HermitianFormData K ι) (b : HermitianForm S) :
    exterior a (Witt.of b) = Witt.ofData (a.exteriorProduct b.data) := by
  rw [exterior_eq_lift]
  exact FreeAbelianGroup.lift_apply_of _ _

theorem exterior_ofData {κ : Type*} [Fintype κ] (a : HermitianFormData K ι)
    (b : HermitianFormData S κ) :
    exterior a (Witt.ofData b) = Witt.ofData (a.exteriorProduct b) := by
  rw [Witt.ofData,exterior_of]
  exact (Witt.ofData_isometry _ _
    ((HermitianFormData.Isometry.refl a).exteriorProduct (b.reindexIsometry (Fintype.equivFin κ)))).symm

end Witt



end Novikov
