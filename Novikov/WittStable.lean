module

public import Novikov.WittProjection

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R]
    {ι κ μ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
    {a : HermitianFormData R ι} {b : HermitianFormData R κ} {c : HermitianFormData R μ}

namespace Isometry

theorem forward_projection (h : a.Isometry b) : h.forward * a.projection = h.forward := by
  calc
    h.forward * a.projection = b.projection * h.forward * a.projection * a.projection := by rw [h.forward_corner]
    _ = b.projection * h.forward * a.projection := by rw [Matrix.mul_assoc, a.projection_sq]
    _ = _ := h.forward_corner

theorem projection_forward (h : a.Isometry b) : b.projection * h.forward = h.forward := by
  calc
    b.projection * h.forward = b.projection * (b.projection * h.forward * a.projection) := by rw [h.forward_corner]
    _ = b.projection * h.forward * a.projection := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, b.projection_sq]
    _ = _ := h.forward_corner

theorem backward_projection (h : a.Isometry b) : h.backward * b.projection = h.backward := by
  calc
    h.backward * b.projection = a.projection * h.backward * b.projection * b.projection := by rw [h.backward_corner]
    _ = a.projection * h.backward * b.projection := by rw [Matrix.mul_assoc, b.projection_sq]
    _ = _ := h.backward_corner

theorem projection_backward (h : a.Isometry b) : a.projection * h.backward = h.backward := by
  calc
    a.projection * h.backward = a.projection * (a.projection * h.backward * b.projection) := by rw [h.backward_corner]
    _ = a.projection * h.backward * b.projection := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a.projection_sq]
    _ = _ := h.backward_corner

def symm (h : a.Isometry b) : b.Isometry a where
  forward := h.backward
  backward := h.forward
  forward_corner := h.backward_corner
  backward_corner := h.forward_corner
  backward_forward := h.forward_backward
  forward_backward := h.backward_forward
  preserves_gram := by
    rw [← h.preserves_gram]
    calc
      h.backwardᴴ * (h.forwardᴴ * b.gram * h.forward) * h.backward =
        (h.forward * h.backward)ᴴ * b.gram * (h.forward * h.backward) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [h.forward_backward, b.gram_corner]

def trans (h : a.Isometry b) (g : b.Isometry c) : a.Isometry c where
  forward := g.forward * h.forward
  backward := h.backward * g.backward
  forward_corner := by rw [← Matrix.mul_assoc, g.projection_forward, Matrix.mul_assoc, h.forward_projection]
  backward_corner := by rw [← Matrix.mul_assoc, h.projection_backward, Matrix.mul_assoc, g.backward_projection]
  backward_forward := by
    calc
      h.backward * g.backward * (g.forward * h.forward) = h.backward * (g.backward*g.forward) * h.forward := by simp only [Matrix.mul_assoc]
      _ = a.projection := by rw [g.backward_forward, h.backward_projection, h.backward_forward]
  forward_backward := by
    calc
      g.forward * h.forward * (h.backward * g.backward) = g.forward * (h.forward*h.backward) * g.backward := by simp only [Matrix.mul_assoc]
      _ = c.projection := by rw [h.forward_backward, g.forward_projection, g.forward_backward]
  preserves_gram := by
    calc
      (g.forward*h.forward)ᴴ * c.gram * (g.forward*h.forward) =
        h.forwardᴴ * (g.forwardᴴ*c.gram*g.forward) * h.forward := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = a.gram := by rw [g.preserves_gram, h.preserves_gram]

def orthogonalSum {a' : HermitianFormData R ι'} {b' : HermitianFormData R κ'}
    (h : a.Isometry b) (g : a'.Isometry b') : (a.orthogonalSum a').Isometry (b.orthogonalSum b') where
  forward := fromBlocks h.forward 0 0 g.forward
  backward := fromBlocks h.backward 0 0 g.backward
  forward_corner := by simp [HermitianFormData.orthogonalSum, fromBlocks_multiply, h.forward_corner, g.forward_corner]
  backward_corner := by simp [HermitianFormData.orthogonalSum, fromBlocks_multiply, h.backward_corner, g.backward_corner]
  backward_forward := by simp [HermitianFormData.orthogonalSum, fromBlocks_multiply, h.backward_forward, g.backward_forward]
  forward_backward := by simp [HermitianFormData.orthogonalSum, fromBlocks_multiply, h.forward_backward, g.forward_backward]
  preserves_gram := by simp [HermitianFormData.orthogonalSum, fromBlocks_multiply, fromBlocks_conjTranspose, h.preserves_gram, g.preserves_gram]

end Isometry

theorem sum_comm_reindex (a : HermitianFormData R ι) (b : HermitianFormData R κ) :
    (a.orthogonalSum b).reindex (Equiv.sumComm ι κ) = b.orthogonalSum a := by
  apply HermitianFormData.ext' <;> ext (i|i) (j|j) <;> rfl

theorem sum_assoc_reindex (a : HermitianFormData R ι) (b : HermitianFormData R κ) (c : HermitianFormData R μ) :
    ((a.orthogonalSum b).orthogonalSum c).reindex (Equiv.sumAssoc ι κ μ) = a.orthogonalSum (b.orthogonalSum c) := by
  apply HermitianFormData.ext' <;> ext (i|(i|i)) (j|(j|j)) <;> rfl

def sumComm (a : HermitianFormData R ι) (b : HermitianFormData R κ) :
    (a.orthogonalSum b).Isometry (b.orthogonalSum a) := by rw [← sum_comm_reindex a b]; exact (a.orthogonalSum b).reindexIsometry _

def sumAssoc (a : HermitianFormData R ι) (b : HermitianFormData R κ) (c : HermitianFormData R μ) :
    ((a.orthogonalSum b).orthogonalSum c).Isometry (a.orthogonalSum (b.orthogonalSum c)) := by
  rw [← sum_assoc_reindex a b c]
  exact ((a.orthogonalSum b).orthogonalSum c).reindexIsometry _

def sumZero (a : HermitianFormData R ι) (κ : Type*) [Fintype κ] :
    (a.orthogonalSum (zeroForm (R := R) κ)).Isometry a where
  forward := fromCols a.projection 0
  backward := fromRows a.projection 0
  forward_corner := by simp [HermitianFormData.orthogonalSum, zeroForm, fromCols_mul_fromBlocks, a.projection_sq]
  backward_corner := by simp [HermitianFormData.orthogonalSum, zeroForm, fromBlocks_mul_fromRows, a.projection_sq]
  backward_forward := by
    simp [HermitianFormData.orthogonalSum, zeroForm, a.projection_sq]
    ext (i|i) (j|j) <;> rfl
  forward_backward := by simp [fromCols_mul_fromRows, a.projection_sq]
  preserves_gram := by
    simp [HermitianFormData.orthogonalSum, zeroForm, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul, a.gram_corner]
    ext (i|i) (j|j) <;> rfl

theorem hyperbolic_sum_reindex (p : Matrix ι ι R) (q : Matrix κ κ R) (hp : p*p=p) (hq : q*q=q) :
    ((hyperbolic p hp).orthogonalSum (hyperbolic q hq)).reindex (Equiv.sumSumSumComm ι ι κ κ) =
      hyperbolic (fromBlocks p 0 0 q) (by simp [fromBlocks_multiply, hp, hq]) := by
  apply HermitianFormData.ext' <;> ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;>
    simp [HermitianFormData.reindex, hyperbolic, orthogonalSum, fromBlocks_conjTranspose, Equiv.sumSumSumComm]

def hyperbolicSum (p : Matrix ι ι R) (q : Matrix κ κ R) (hp : p*p=p) (hq : q*q=q) :
    ((hyperbolic p hp).orthogonalSum (hyperbolic q hq)).Isometry
      (hyperbolic (fromBlocks p 0 0 q) (by simp [fromBlocks_multiply,hp,hq])) := by
  rw [← hyperbolic_sum_reindex p q hp hq]
  exact ((hyperbolic p hp).orthogonalSum (hyperbolic q hq)).reindexIsometry _

theorem hyperbolic_zero (ι : Type*) [Fintype ι] :
    hyperbolic (0 : Matrix ι ι R) (Matrix.zero_mul _) = zeroForm (ι ⊕ ι) := by
  apply HermitianFormData.ext' <;> simp [hyperbolic, zeroForm, fromBlocks_zero]

def fourSum (a : HermitianFormData R ι) (b : HermitianFormData R κ) (c : HermitianFormData R ι') (d : HermitianFormData R κ') :
    ((a.orthogonalSum b).orthogonalSum (c.orthogonalSum d)).Isometry
      ((a.orthogonalSum c).orthogonalSum (b.orthogonalSum d)) := by
  have he : ((a.orthogonalSum b).orthogonalSum (c.orthogonalSum d)).reindex
      (Equiv.sumSumSumComm ι κ ι' κ') = ((a.orthogonalSum c).orthogonalSum (b.orthogonalSum d)) := by
    apply HermitianFormData.ext' <;> ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl
  rw [← he]
  exact ((a.orthogonalSum b).orthogonalSum (c.orthogonalSum d)).reindexIsometry _

end Novikov.HermitianFormData

namespace Novikov

open HermitianFormData

variable {R : Type*} [Ring R] [StarRing R]
    {ι κ μ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

structure HyperbolicWitness (R : Type*) [Ring R] where
  size : ℕ
  projection : Matrix (Fin size) (Fin size) R
  projection_sq : projection * projection = projection

namespace HyperbolicWitness

def data (H : HyperbolicWitness R) : HermitianFormData R (Fin H.size ⊕ Fin H.size) :=
  hyperbolic H.projection H.projection_sq

def zero : HyperbolicWitness R := ⟨0, 0, by simp⟩

def ofProjection (p : Matrix ι ι R) (hp : p*p=p) : HyperbolicWitness R :=
  ⟨Fintype.card ι, p.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm, by rw [submatrix_mul_equiv,hp]⟩

def ofProjectionIsometry (p : Matrix ι ι R) (hp : p*p=p) :
    (hyperbolic p hp).Isometry (ofProjection p hp).data := by
  let e := Fintype.equivFin ι
  have h := (hyperbolic p hp).reindexIsometry (e.sumCongr e)
  rw [reindex_hyperbolic] at h
  exact h

def sum (H K : HyperbolicWitness R) : HyperbolicWitness R :=
  ofProjection (fromBlocks H.projection 0 0 K.projection) (by simp [fromBlocks_multiply,H.projection_sq,K.projection_sq])

def sumIso (H K : HyperbolicWitness R) : (H.data.orthogonalSum K.data).Isometry (H.sum K).data :=
  (hyperbolicSum H.projection K.projection H.projection_sq K.projection_sq).trans (ofProjectionIsometry _ _)

end HyperbolicWitness

def StableEq (a : HermitianFormData R ι) (b : HermitianFormData R κ) : Prop :=
  ∃ H K : HyperbolicWitness R, Nonempty ((a.orthogonalSum H.data).Isometry (b.orthogonalSum K.data))

namespace StableEq

variable {a : HermitianFormData R ι} {b : HermitianFormData R κ} {c : HermitianFormData R μ}

theorem ofIsometry (h : a.Isometry b) : StableEq a b :=
  ⟨HyperbolicWitness.zero, HyperbolicWitness.zero, ⟨h.orthogonalSum (Isometry.refl _)⟩⟩

theorem refl (a : HermitianFormData R ι) : StableEq a a := ofIsometry (Isometry.refl a)

theorem symm (h : StableEq a b) : StableEq b a := by
  obtain ⟨H,K,⟨iso⟩⟩ := h
  exact ⟨K,H,⟨iso.symm⟩⟩

theorem trans (h : StableEq a b) (g : StableEq b c) : StableEq a c := by
  obtain ⟨H,K,⟨h⟩⟩ := h
  obtain ⟨L,M,⟨g⟩⟩ := g
  refine ⟨H.sum L, M.sum K, ⟨?_⟩⟩
  exact (((((((((Isometry.refl a).orthogonalSum (H.sumIso L).symm).trans (sumAssoc a H.data L.data).symm).trans
    (h.orthogonalSum (Isometry.refl L.data))).trans (sumAssoc b K.data L.data)).trans
    ((Isometry.refl b).orthogonalSum (sumComm K.data L.data))).trans (sumAssoc b L.data K.data).symm).trans
    (g.orthogonalSum (Isometry.refl K.data))).trans (sumAssoc c M.data K.data)).trans
    ((Isometry.refl c).orthogonalSum (M.sumIso K))

theorem orthogonalSum {a' : HermitianFormData R ι'} {b' : HermitianFormData R κ'}
    (h : StableEq a b) (g : StableEq a' b') : StableEq (a.orthogonalSum a') (b.orthogonalSum b') := by
  obtain ⟨H,K,⟨h⟩⟩ := h
  obtain ⟨L,M,⟨g⟩⟩ := g
  refine ⟨H.sum L,K.sum M,⟨?_⟩⟩
  exact (((((Isometry.refl (a.orthogonalSum a')).orthogonalSum (H.sumIso L).symm).trans
    (fourSum a a' H.data L.data)).trans (h.orthogonalSum g)).trans
    (fourSum b K.data b' M.data)).trans ((Isometry.refl (b.orthogonalSum b')).orthogonalSum (K.sumIso M))

theorem hyperbolic (p : Matrix ι ι R) (hp : p*p=p) : StableEq (HermitianFormData.hyperbolic p hp) (zeroForm (R := R) κ) := by
  let H := HyperbolicWitness.ofProjection p hp
  let Z : HyperbolicWitness R := HyperbolicWitness.zero
  have hZ : Z.data = zeroForm _ := hyperbolic_zero _
  refine ⟨Z,H,⟨?_⟩⟩
  have h₁ : ((HermitianFormData.hyperbolic p hp).orthogonalSum Z.data).Isometry (HermitianFormData.hyperbolic p hp) := by
    rw [hZ]
    exact sumZero _ _
  have h₂ : ((zeroForm (R:=R) κ).orthogonalSum H.data).Isometry H.data :=
    (sumComm _ _).trans (sumZero _ _)
  exact h₁.trans ((HyperbolicWitness.ofProjectionIsometry p hp).trans h₂.symm)

end StableEq

end Novikov

namespace Novikov

open HermitianFormData

variable {R : Type*} [Ring R] [StarRing R]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem StableEq.toFin {a : HermitianFormData R ι} {b : HermitianFormData R κ}
    (h : StableEq a b) : StableEq a.toFin.data b.toFin.data :=
  (StableEq.ofIsometry (a.reindexIsometry (Fintype.equivFin ι)).symm).trans
    (h.trans (StableEq.ofIsometry (b.reindexIsometry (Fintype.equivFin κ))))

def stableSetoid (R : Type*) [Ring R] [StarRing R] : Setoid (HermitianForm R) where
  r a b := StableEq a.data b.data
  iseqv := ⟨fun a => StableEq.refl a.data, StableEq.symm, StableEq.trans⟩

abbrev StableWitt (R : Type*) [Ring R] [StarRing R] := Quotient (stableSetoid R)

namespace StableWitt

def of (a : HermitianForm R) : StableWitt R := Quotient.mk _ a

def ofData (a : HermitianFormData R ι) : StableWitt R := of a.toFin

theorem ofData_iso (a : HermitianFormData R ι) (b : HermitianFormData R κ) (h : a.Isometry b) :
    ofData a = ofData b := Quotient.sound (StableEq.ofIsometry h).toFin

theorem ofData_fin (a : HermitianForm R) : ofData a.data = of a :=
  Quotient.sound (StableEq.ofIsometry (a.data.reindexIsometry (Fintype.equivFin (Fin a.size))).symm)

instance : Zero (StableWitt R) := ⟨ofData (zeroForm (R := R) (Fin 0))⟩

instance : Add (StableWitt R) where
  add := Quotient.map₂ (fun a b => (a.data.orthogonalSum b.data).toFin)
    (fun _ _ h _ _ g => (StableEq.orthogonalSum h g).toFin)

theorem ofData_sum (a : HermitianFormData R ι) (b : HermitianFormData R κ) :
    ofData (a.orthogonalSum b) = ofData a + ofData b := by
  apply Quotient.sound
  exact (StableEq.ofIsometry ((a.reindexIsometry (Fintype.equivFin ι)).orthogonalSum
    (b.reindexIsometry (Fintype.equivFin κ)))).toFin

theorem ofData_zeroForm : ofData (zeroForm (R := R) ι) = 0 := ofData_iso _ _ (zeroFormIsometry _ _)

theorem ofData_hyperbolic (p : Matrix ι ι R) (hp : p*p=p) : ofData (hyperbolic p hp) = 0 :=
  Quotient.sound (StableEq.hyperbolic p hp (κ := Fin 0)).toFin

instance : AddCommMonoid (StableWitt R) where
  add_assoc x y z := Quotient.inductionOn₃ x y z fun a b c => by
    change (of a + of b) + of c = of a + (of b + of c)
    rw [← ofData_fin a, ← ofData_fin b, ← ofData_fin c]
    simp only [← ofData_sum]
    exact ofData_iso _ _ (sumAssoc _ _ _)
  zero_add x := Quotient.inductionOn x fun a => by
    change ofData (zeroForm (R := R) (Fin 0)) + of a = of a
    rw [← ofData_fin a, ← ofData_sum]
    exact ofData_iso _ _ ((sumComm _ _).trans (sumZero _ _))
  add_zero x := Quotient.inductionOn x fun a => by
    change of a + ofData (zeroForm (R := R) (Fin 0)) = of a
    rw [← ofData_fin a, ← ofData_sum]
    exact ofData_iso _ _ (sumZero _ _)
  add_comm x y := Quotient.inductionOn₂ x y fun a b => by
    change of a + of b = of b + of a
    rw [← ofData_fin a, ← ofData_fin b]
    simp only [← ofData_sum]
    exact ofData_iso _ _ (sumComm _ _)
  nsmul := nsmulRec

variable [Algebra ℝ R] [StarModule ℝ R]

theorem exists_add_inv (x : StableWitt R) : ∃ y, y + x = 0 := Quotient.inductionOn x fun a => by
  refine ⟨ofData a.data.negative, ?_⟩
  change ofData a.data.negative + of a = 0
  rw [← ofData_fin a, add_comm, ← ofData_sum, ← ofData_iso _ _ a.data.negativeSumIsometry, ofData_hyperbolic]

instance : Neg (StableWitt R) := ⟨fun x => (exists_add_inv x).choose⟩

instance : AddCommGroup (StableWitt R) where
  neg := Neg.neg
  neg_add_cancel x := (exists_add_inv x).choose_spec
  zsmul := zsmulRec

def presentationAux : FreeAbelianGroup (HermitianForm R) →+ StableWitt R := FreeAbelianGroup.lift of

theorem presentationAux_relations : HermitianForm.relations R ≤ (presentationAux (R := R)).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change HermitianForm.WittRelation R x at hx
  change presentationAux x = 0
  cases hx with
  | isometry a b h =>
    simp only [map_sub, presentationAux, HermitianForm.generator, FreeAbelianGroup.lift_apply_of]
    exact sub_eq_zero.mpr (Quotient.sound (StableEq.ofIsometry h))
  | sum a b c h =>
    simp only [map_sub, presentationAux, HermitianForm.generator, FreeAbelianGroup.lift_apply_of]
    rw [← ofData_fin a, ← ofData_fin b, ← ofData_fin c, sub_sub, ← ofData_sum, ofData_iso _ _ h, sub_self]
  | hyperbolic b n p hp h =>
    simp only [presentationAux, HermitianForm.generator, FreeAbelianGroup.lift_apply_of]
    rw [← ofData_fin b, ← ofData_iso _ _ h, ofData_hyperbolic]

def fromWitt : Witt R →+ StableWitt R :=
  QuotientAddGroup.lift _ presentationAux presentationAux_relations

theorem fromWitt_of (a : HermitianForm R) : fromWitt (Witt.of a) = of a := by
  change presentationAux a.generator = _
  exact FreeAbelianGroup.lift_apply_of _ _

theorem stableEq_of_witt_eq {a b : HermitianForm R} (h : Witt.of a = Witt.of b) : StableEq a.data b.data := by
  apply Quotient.exact (s := stableSetoid R)
  have h' := congrArg fromWitt h
  rwa [fromWitt_of, fromWitt_of] at h'

end StableWitt

end Novikov

namespace Novikov.Witt

open HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]

theorem exists_form (x : Witt R) : ∃ a : HermitianForm R, Witt.of a = x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (HermitianForm.relations R) x
  let q := QuotientAddGroup.mk' (HermitianForm.relations R)
  change ∃ a : HermitianForm R, Witt.of a = q z
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨(zeroForm (R := R) (Fin 0)).toFin, by rw [map_zero]; exact ofData_zeroForm⟩
  | of a => exact ⟨a,rfl⟩
  | neg a ha =>
    obtain ⟨b,hb⟩ := ha
    refine ⟨b.data.negative.toFin, ?_⟩
    change Witt.ofData b.data.negative = q (-FreeAbelianGroup.of a)
    rw [ofData_negative, ofData_fin, hb, map_neg]
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨(a.data.orthogonalSum b.data).toFin, ?_⟩
    change Witt.ofData (a.data.orthogonalSum b.data) = q (x+y)
    rw [ofData_sum, ofData_fin, ofData_fin, ha, hb, map_add]

theorem exists_hyperbolic_stabilization (a : HermitianForm R) (h : Witt.of a = 0) :
    ∃ H K : HyperbolicWitness R, Nonempty ((a.data.orthogonalSum H.data).Isometry K.data) := by
  let b : HermitianForm R := (zeroForm (R := R) (Fin 0)).toFin
  have hb : Witt.of b = 0 := ofData_zeroForm
  obtain ⟨H,K,⟨iso⟩⟩ := StableWitt.stableEq_of_witt_eq (h.trans hb.symm)
  have hzero : b.data = zeroForm _ := by apply HermitianFormData.ext' <;> rfl
  rw [hzero] at iso
  exact ⟨H,K,⟨iso.trans ((sumComm _ _).trans (sumZero _ _))⟩⟩

end Novikov.Witt
