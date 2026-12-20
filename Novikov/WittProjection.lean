module

public import NovikovDefinitions.SamplePairing
public import Novikov.Witt

@[expose] public section

noncomputable section

open Matrix

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

def projectionIsometry [DecidableEq ι] [DecidableEq κ]
    (p Jp : Matrix ι ι R) (q Jq : Matrix κ κ R)
    (hp : p * p = p) (hJp : Jpᴴ = Jp) (hJp₂ : Jp * Jp = 1)
    (hporth : pᴴ * Jp = Jp * p)
    (hq : q * q = q) (hJq : Jqᴴ = Jq) (hJq₂ : Jq * Jq = 1)
    (hqorth : qᴴ * Jq = Jq * q)
    (f : Matrix κ ι R) (b : Matrix ι κ R)
    (hfp : f * p = f) (hpb : p * b = b)
    (hbf : b * f = p) (hfb : f * b = q) (hb : b = Jp * fᴴ * Jq) :
    (projectionForm p Jp hp hJp hJp₂ hporth).Isometry
      (projectionForm q Jq hq hJq hJq₂ hqorth) where
  forward := f
  backward := b
  forward_corner := by
    change q * f * p = f
    rw [← hfb, Matrix.mul_assoc f b f, hbf, hfp, hfp]
  backward_corner := by
    change p * b * q = b
    rw [hpb, ← hfb, ← Matrix.mul_assoc, hbf, hpb]
  backward_forward := hbf
  forward_backward := hfb
  preserves_gram := by
    change fᴴ * (Jq * q) * f = Jp * p
    have hqf : q * f = f := by rw [← hfb, Matrix.mul_assoc, hbf, hfp]
    have hFJ : fᴴ * Jq = Jp * b := by
      rw [hb, ← Matrix.mul_assoc Jp (Jp * fᴴ) Jq, ← Matrix.mul_assoc Jp Jp fᴴ, hJp₂, Matrix.one_mul]
    calc
      _ = (fᴴ * Jq) * (q * f) := by simp only [Matrix.mul_assoc]
      _ = (Jp * b) * f := by rw [hqf, hFJ]
      _ = Jp * p := by rw [Matrix.mul_assoc, hbf]

end Novikov.HermitianFormData

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R]
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem reindex_orthogonalSum (a : HermitianFormData R ι) (b : HermitianFormData R κ)
    (e : ι ≃ ι') (f : κ ≃ κ') :
    (a.orthogonalSum b).reindex (e.sumCongr f) =
    (a.reindex e).orthogonalSum (b.reindex f) := by
  apply ext' <;> ext (i | i) (j | j) <;> simp [reindex, orthogonalSum]

end Novikov.HermitianFormData

namespace Novikov.Witt

variable {R : Type*} [Ring R] [StarRing R] {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem ofData_isometry (a : HermitianFormData R ι) (b : HermitianFormData R κ)
    (h : a.Isometry b) : ofData a = ofData b :=
  of_isometry _ _ (h.reindex (Fintype.equivFin ι) (Fintype.equivFin κ))

theorem ofData_sum (a : HermitianFormData R ι) (b : HermitianFormData R κ) :
    ofData (a.orthogonalSum b) = ofData a + ofData b := by
  apply of_sum
  have h := (HermitianFormData.Isometry.refl (a.orthogonalSum b)).reindex
    ((Fintype.equivFin ι).sumCongr (Fintype.equivFin κ)) (Fintype.equivFin (ι ⊕ κ))
  rw [HermitianFormData.reindex_orthogonalSum] at h
  exact h

end Novikov.Witt

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] {ι : Type*} [Fintype ι]

def negative (a : HermitianFormData R ι) : HermitianFormData R ι where
  projection := a.projection
  gram := -a.gram
  inverse := -a.inverse
  projection_sq := a.projection_sq
  gram_corner := by simp [a.gram_corner]
  gram_selfAdjoint := by simp [a.gram_selfAdjoint]
  inverse_corner := by simp [a.inverse_corner]
  inverse_gram := by simp [a.inverse_gram]
  gram_inverse := by simp [a.gram_inverse]

theorem projection_star_sq (a : HermitianFormData R ι) :
    a.projectionᴴ * a.projectionᴴ = a.projectionᴴ := by
  simpa [conjTranspose_mul] using congrArg Matrix.conjTranspose a.projection_sq

theorem gram_projection (a : HermitianFormData R ι) :
    a.gram * a.projection = a.gram := by
  calc
    _ = (a.projectionᴴ * a.gram * a.projection) * a.projection := by rw [a.gram_corner]
    _ = _ := by rw [Matrix.mul_assoc, a.projection_sq, a.gram_corner]

theorem projection_star_gram (a : HermitianFormData R ι) :
    a.projectionᴴ * a.gram = a.gram := by
  calc
    _ = a.projectionᴴ * (a.projectionᴴ * a.gram * a.projection) := by rw [a.gram_corner]
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a.projection_star_sq, a.gram_corner]

theorem projection_inverse (a : HermitianFormData R ι) :
    a.projection * a.inverse = a.inverse := by
  calc
    _ = a.projection * (a.projection * a.inverse * a.projectionᴴ) := by rw [a.inverse_corner]
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a.projection_sq, a.inverse_corner]

theorem inverse_projection_star (a : HermitianFormData R ι) :
    a.inverse * a.projectionᴴ = a.inverse := by
  calc
    _ = (a.projection * a.inverse * a.projectionᴴ) * a.projectionᴴ := by rw [a.inverse_corner]
    _ = _ := by rw [Matrix.mul_assoc, a.projection_star_sq, a.inverse_corner]

theorem inverse_selfAdjoint (a : HermitianFormData R ι) : a.inverseᴴ = a.inverse := by
  have hg : a.inverseᴴ * a.gram = a.projection := by
    simpa [conjTranspose_mul, a.gram_selfAdjoint] using congrArg Matrix.conjTranspose a.gram_inverse
  have hi : a.inverseᴴ * a.projectionᴴ = a.inverseᴴ := by
    simpa [conjTranspose_mul] using congrArg Matrix.conjTranspose a.projection_inverse
  calc
    _ = a.inverseᴴ * a.projectionᴴ := hi.symm
    _ = a.inverseᴴ * (a.gram * a.inverse) := by rw [a.gram_inverse]
    _ = _ := by rw [← Matrix.mul_assoc, hg, a.projection_inverse]

variable [Algebra ℝ R] [StarModule ℝ R]

def negativeSumIsometry (a : HermitianFormData R ι) :
    (hyperbolic a.projection a.projection_sq).Isometry (a.orthogonalSum a.negative) where
  forward := fromBlocks a.projection ((1 / 2 : ℝ) • a.inverse)
    a.projection (-((1 / 2 : ℝ) • a.inverse))
  backward := fromBlocks ((1 / 2 : ℝ) • a.projection) ((1 / 2 : ℝ) • a.projection)
    a.gram (-a.gram)
  forward_corner := by
    simp [hyperbolic, orthogonalSum, negative, fromBlocks_multiply,
      Matrix.smul_mul, Matrix.mul_smul, a.projection_sq, a.projection_inverse, a.inverse_projection_star]
  backward_corner := by
    simp [hyperbolic, orthogonalSum, negative, fromBlocks_multiply,
      Matrix.smul_mul, Matrix.mul_smul, a.projection_sq, a.gram_projection, a.projection_star_gram]
  backward_forward := by
    simp only [hyperbolic, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
      a.projection_sq, a.projection_inverse, a.gram_projection, a.gram_inverse,
      mul_neg, neg_mul, neg_neg, smul_smul]
    congr 1 <;> module
  forward_backward := by
    simp only [orthogonalSum, negative, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
      a.projection_sq, a.inverse_gram, mul_neg, neg_mul, neg_neg]
    congr 1 <;> module
  preserves_gram := by
    simp only [orthogonalSum, negative, hyperbolic, fromBlocks_conjTranspose, fromBlocks_multiply,
      conjTranspose_smul, conjTranspose_neg, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      mul_neg, neg_mul, neg_neg, mul_zero, add_zero, zero_add,
      a.inverse_selfAdjoint, a.projection_star_gram, a.gram_projection,
      a.inverse_gram, a.gram_inverse, a.projection_sq]
    congr 1 <;> module

end Novikov.HermitianFormData

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

def complementaryProjection (p J : Matrix ι ι R) (hp : p * p = p) (hJ : Jᴴ = J)
    (hJ₂ : J * J = 1) (horth : pᴴ * J = J * p) : HermitianFormData R ι :=
  projectionForm (1 - p) J (by noncomm_ring [hp]) hJ hJ₂
    (by rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, horth])

def projectionComplementIsometry (p J : Matrix ι ι R) (hp : p * p = p) (hJ : Jᴴ = J)
    (hJ₂ : J * J = 1) (horth : pᴴ * J = J * p) :
    ((projectionForm p J hp hJ hJ₂ horth).orthogonalSum
      (complementaryProjection p J hp hJ hJ₂ horth)).Isometry
      (projectionForm 1 J (by simp) hJ hJ₂ (by simp)) where
  forward := fromCols p (1 - p)
  backward := fromRows p (1 - p)
  forward_corner := by
    have hq : (1 - p) * (1 - p) = 1 - p := by noncomm_ring [hp]
    simp [orthogonalSum, projectionForm, complementaryProjection, fromCols_mul_fromBlocks, hp, hq]
  backward_corner := by
    have hq : (1 - p) * (1 - p) = 1 - p := by noncomm_ring [hp]
    simp [orthogonalSum, projectionForm, complementaryProjection, fromBlocks_mul_fromRows, hp, hq]
  backward_forward := by
    have hq : (1 - p) * (1 - p) = 1 - p := by noncomm_ring [hp]
    have h₁ : p * (1 - p) = 0 := by rw [mul_sub, Matrix.mul_one, hp, sub_self]
    have h₂ : (1 - p) * p = 0 := by rw [sub_mul, Matrix.one_mul, hp, sub_self]
    simp [orthogonalSum, projectionForm, complementaryProjection, hp, hq, h₁, h₂]
  forward_backward := by
    have hq : (1 - p) * (1 - p) = 1 - p := by noncomm_ring [hp]
    simp [projectionForm, fromCols_mul_fromRows, hp, hq]
  preserves_gram := by
    have hq : (1 - p) * (1 - p) = 1 - p := by noncomm_ring [hp]
    have h₁ : p * (1 - p) = 0 := by rw [mul_sub, Matrix.mul_one, hp, sub_self]
    have h₂ : (1 - p) * p = 0 := by rw [sub_mul, Matrix.one_mul, hp, sub_self]
    have hqorth : (1 - p)ᴴ * J = J * (1 - p) := by
      rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, horth]
    simp only [projectionForm, orthogonalSum, complementaryProjection, Matrix.mul_one,
      conjTranspose_fromCols_eq_fromRows_conjTranspose]
    rw [fromRows_mul, fromRows_mul_fromCols, horth, hqorth]
    simp [Matrix.mul_assoc, hp, hq, h₁, h₂]

end Novikov.HermitianFormData

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem reindex_hyperbolic (p : Matrix ι ι R) (hp : p * p = p) (e : ι ≃ κ) :
    (hyperbolic p hp).reindex (e.sumCongr e) =
      hyperbolic (p.submatrix e.symm e.symm) (by rw [submatrix_mul_equiv, hp]) := by
  apply ext' <;> ext (i | i) (j | j) <;> simp [reindex, hyperbolic, conjTranspose_submatrix]

def zeroForm (ι : Type*) [Fintype ι] : HermitianFormData R ι where
  projection := 0
  gram := 0
  inverse := 0
  projection_sq := by simp
  gram_corner := by simp
  gram_selfAdjoint := by simp
  inverse_corner := by simp
  inverse_gram := by simp
  gram_inverse := by simp

def zeroFormIsometry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (zeroForm (R := R) ι).Isometry (zeroForm (R := R) κ) where
  forward := 0
  backward := 0
  forward_corner := by simp
  backward_corner := by simp
  backward_forward := by simp [zeroForm]
  forward_backward := by simp [zeroForm]
  preserves_gram := by simp [zeroForm]

end Novikov.HermitianFormData

namespace Novikov.Witt

variable {R : Type*} [Ring R] [StarRing R] {ι : Type*} [Fintype ι]

theorem ofData_hyperbolic (p : Matrix ι ι R) (hp : p * p = p) :
    ofData (HermitianFormData.hyperbolic p hp) = 0 := by
  let e := Fintype.equivFin ι
  have he := (HermitianFormData.Isometry.refl (HermitianFormData.hyperbolic p hp)).reindex
    (e.sumCongr e) (Fintype.equivFin (ι ⊕ ι))
  rw [HermitianFormData.reindex_hyperbolic] at he
  exact of_hyperbolic _ _ _ _ he

theorem ofData_negative [Algebra ℝ R] [StarModule ℝ R] (a : HermitianFormData R ι) :
    ofData a.negative = -ofData a := by
  have h := ofData_isometry _ _ a.negativeSumIsometry
  rw [ofData_hyperbolic, ofData_sum] at h
  exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h.symm)

theorem ofData_zeroForm : ofData (HermitianFormData.zeroForm (R := R) ι) = 0 := by
  have h := ofData_isometry _ _ (HermitianFormData.zeroFormIsometry (R := R) ι (ι ⊕ ι))
  have hzero : HermitianFormData.zeroForm (R := R) (ι ⊕ ι) =
      HermitianFormData.hyperbolic (0 : Matrix ι ι R) (by simp) := by
    apply HermitianFormData.ext' <;> simp [HermitianFormData.hyperbolic, HermitianFormData.zeroForm]
  rwa [hzero, ofData_hyperbolic] at h

end Novikov.Witt

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def diagonalProjection (p : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks ((1 / 2 : ℝ) • p) ((1 / 2 : ℝ) • p) ((1 / 2 : ℝ) • p) ((1 / 2 : ℝ) • p)

omit [StarRing R] [StarModule ℝ R] [DecidableEq ι] in
theorem diagonalProjection_sq (p : Matrix ι ι R) (hp : p * p = p) :
    diagonalProjection p * diagonalProjection p = diagonalProjection p := by
  simp only [diagonalProjection, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul]
  congr 1 <;> module

omit [Algebra ℝ R] [StarModule ℝ R] [Fintype ι] [DecidableEq ι] in
theorem exchangeForm_selfAdjoint (J : Matrix ι ι R) (hJ : Jᴴ = J) :
    (exchangeForm J)ᴴ = exchangeForm J := by simp [exchangeForm, fromBlocks_conjTranspose, hJ]

omit [StarRing R] [Algebra ℝ R] [StarModule ℝ R] in
theorem exchangeForm_sq (J : Matrix ι ι R) (hJ₂ : J * J = 1) :
    exchangeForm J * exchangeForm J = 1 := by
  simp [exchangeForm, fromBlocks_multiply, hJ₂, fromBlocks_one]

theorem diagonalProjection_orthogonal (p J : Matrix ι ι R) (horth : pᴴ * J = J * p) :
    (diagonalProjection p)ᴴ * exchangeForm J = exchangeForm J * diagonalProjection p := by
  simp [diagonalProjection, exchangeForm, fromBlocks_conjTranspose, fromBlocks_multiply,
    conjTranspose_smul, horth]

def diagonalProjectionForm (p J : Matrix ι ι R) (hp : p * p = p) (hJ : Jᴴ = J)
    (hJ₂ : J * J = 1) (horth : pᴴ * J = J * p) : HermitianFormData R (ι ⊕ ι) :=
  projectionForm (diagonalProjection p) (exchangeForm J) (diagonalProjection_sq p hp)
    (exchangeForm_selfAdjoint J hJ) (exchangeForm_sq J hJ₂) (diagonalProjection_orthogonal p J horth)

def diagonalIsometry (p J : Matrix ι ι R) (hp : p * p = p) (hJ : Jᴴ = J)
    (hJ₂ : J * J = 1) (horth : pᴴ * J = J * p) :
    (projectionForm p J hp hJ hJ₂ horth).Isometry (diagonalProjectionForm p J hp hJ hJ₂ horth) := by
  let s := (√(2 : ℝ))⁻¹
  have hs : s * s = 1 / 2 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    change (√(2 : ℝ))⁻¹ * (√(2 : ℝ))⁻¹ = 1 / 2
    rw [← mul_inv, ← pow_two, h]
    norm_num
  apply projectionIsometry _ _ _ _ _ _ _ _ _ _ _ _
    (fromRows (s • p) (s • p)) (fromCols (s • p) (s • p))
  · simp [fromRows_mul, hp]
  · simp [mul_fromCols, hp]
  · simp only [fromCols_mul_fromRows, Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul, hs]
    module
  · rw [fromRows_mul_fromCols]
    simp only [diagonalProjection, Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul, hs]
  · rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, mul_fromCols, exchangeForm, fromCols_mul_fromBlocks]
    simp only [conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_zero, add_zero, zero_add]
    have hh : J * pᴴ * J = p := by rw [Matrix.mul_assoc, horth, ← Matrix.mul_assoc, hJ₂, Matrix.one_mul]
    rw [hh]

end Novikov.HermitianFormData

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

def flatProjectionData (p J : Matrix ι ι R) (hp : p * p = p) (hJ : Jᴴ = J)
    (hJ₂ : J * J = 1) (horth : pᴴ * J = J * p) : HermitianFormData R (((ι ⊕ ι) ⊕ ι) ⊕ ι) :=
  ((diagonalProjectionForm p J hp hJ hJ₂ horth).orthogonalSum (zeroForm ι)).orthogonalSum
    (complementaryProjection p J hp hJ hJ₂ horth).negative

def initialProjectionData (J : Matrix ι ι R) (hJ : Jᴴ = J) (hJ₂ : J * J = 1) :
    HermitianFormData R (((ι ⊕ ι) ⊕ ι) ⊕ ι) :=
  ((zeroForm (ι ⊕ ι)).orthogonalSum (zeroForm ι)).orthogonalSum
    (projectionForm 1 J (by simp) hJ hJ₂ (by simp)).negative

end Novikov.HermitianFormData

namespace Novikov.Witt

open HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem flatProjection_relativeClass (p J : Matrix ι ι R) (hp : p * p = p) (hJ : Jᴴ = J)
    (hJ₂ : J * J = 1) (horth : pᴴ * J = J * p)
    (b : HermitianFormData R κ)
    (hb : b.Isometry (projectionForm p J hp hJ hJ₂ horth)) :
    ofData (flatProjectionData p J hp hJ hJ₂ horth) -
      ofData (initialProjectionData J hJ hJ₂) = 2 • ofData b := by
  have hdiag := ofData_isometry _ _ (diagonalIsometry p J hp hJ hJ₂ horth)
  have hcomp := ofData_isometry _ _ (projectionComplementIsometry p J hp hJ hJ₂ horth)
  have hclass := ofData_isometry _ _ hb
  rw [ofData_sum] at hcomp
  simp only [flatProjectionData, initialProjectionData, ofData_sum, ofData_zeroForm,
    ofData_negative]
  rw [← hdiag, ← hcomp, ← hclass]
  abel

end Novikov.Witt

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def adjointBetween (Jp : Matrix ι ι R) (Jq : Matrix κ κ R) (i : Matrix κ ι R) :
    Matrix ι κ R := Jp * iᴴ * Jq

def gramRangeProjection (Jp : Matrix ι ι R) (Jq : Matrix κ κ R)
    (i : Matrix κ ι R) (r : Matrix ι ι R) : Matrix κ κ R :=
  (i * r) * (r * adjointBetween Jp Jq i)

omit [DecidableEq κ] in
theorem gramRangeProjection_adjoint (Jp : Matrix ι ι R) (Jq : Matrix κ κ R)
    (hJp₂ : Jp * Jp = 1) (i : Matrix κ ι R) (r : Matrix ι ι R)
    (hrorth : rᴴ * Jp = Jp * r) :
    r * adjointBetween Jp Jq i = adjointBetween Jp Jq (i * r) := by
  have hr : Jp * rᴴ = r * Jp := by
    calc
      _ = Jp * rᴴ * (Jp * Jp) := by rw [hJp₂, Matrix.mul_one]
      _ = Jp * (rᴴ * Jp) * Jp := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hrorth, ← Matrix.mul_assoc, hJp₂, Matrix.one_mul]
  simp only [adjointBetween, conjTranspose_mul, ← Matrix.mul_assoc, hr]

omit [DecidableEq ι] [DecidableEq κ] in
theorem gramRangeProjection_sq (p Jp : Matrix ι ι R) (Jq : Matrix κ κ R)
    (i : Matrix κ ι R) (r : Matrix ι ι R) (hrp : r * p = r)
    (hr : (r * adjointBetween Jp Jq i) * (i * r) = p) :
    gramRangeProjection Jp Jq i r * gramRangeProjection Jp Jq i r =
      gramRangeProjection Jp Jq i r := by
  simp only [gramRangeProjection]
  calc
    _ = (i * r) * ((r * adjointBetween Jp Jq i) * (i * r)) * (r * adjointBetween Jp Jq i) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hr, Matrix.mul_assoc i r p, hrp]

theorem gramRangeProjection_orthogonal (Jp : Matrix ι ι R) (Jq : Matrix κ κ R)
    (hJp : Jpᴴ = Jp) (hJp₂ : Jp * Jp = 1) (hJq : Jqᴴ = Jq)
    (_hJq₂ : Jq * Jq = 1) (i : Matrix κ ι R) (r : Matrix ι ι R)
    (hrorth : rᴴ * Jp = Jp * r) :
    (gramRangeProjection Jp Jq i r)ᴴ * Jq = Jq * gramRangeProjection Jp Jq i r := by
  rw [gramRangeProjection, gramRangeProjection_adjoint Jp Jq hJp₂ i r hrorth]
  simp only [adjointBetween, conjTranspose_mul, hJp, hJq, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

def gramRangeIsometry (p Jp : Matrix ι ι R) (Jq : Matrix κ κ R)
    (hp : p * p = p) (hJp : Jpᴴ = Jp) (hJp₂ : Jp * Jp = 1)
    (hporth : pᴴ * Jp = Jp * p)
    (hJq : Jqᴴ = Jq) (hJq₂ : Jq * Jq = 1)
    (i : Matrix κ ι R) (r : Matrix ι ι R) (hrp : r * p = r) (hpr : p * r = r)
    (hrorth : rᴴ * Jp = Jp * r)
    (hr : (r * adjointBetween Jp Jq i) * (i * r) = p) :
    (projectionForm p Jp hp hJp hJp₂ hporth).Isometry
    (projectionForm (gramRangeProjection Jp Jq i r) Jq
      (gramRangeProjection_sq p Jp Jq i r hrp hr) hJq hJq₂
      (gramRangeProjection_orthogonal Jp Jq hJp hJp₂ hJq hJq₂ i r hrorth)) := by
  apply projectionIsometry _ _ _ _ _ _ _ _ _ _ _ _ (i * r) (r * adjointBetween Jp Jq i)
  · rw [Matrix.mul_assoc, hrp]
  · rw [← Matrix.mul_assoc, hpr]
  · exact hr
  · rfl
  · exact gramRangeProjection_adjoint Jp Jq hJp₂ i r hrorth

end Novikov.HermitianFormData

namespace Novikov.Witt

variable {R S : Type*} [Ring R] [StarRing R] [Ring S] [StarRing S]
    {ι κ : Type*} [Fintype ι] [Fintype κ]

@[simp] theorem map_ofData (f : R →⋆ₙ+* S) (a : HermitianFormData R ι) :
    Witt.map f (Witt.ofData a) = Witt.ofData (a.map f) := by
  rw [Witt.ofData, Witt.map_of, Witt.ofData]
  congr 1

@[simp] theorem ofData_reindex (a : HermitianFormData R ι) (e : ι ≃ κ) :
    Witt.ofData (a.reindex e) = Witt.ofData a :=
  (Witt.ofData_isometry _ _ (a.reindexIsometry e)).symm

end Novikov.Witt

namespace Novikov.Witt

variable {R : Type*} [Ring R] [StarRing R]

theorem ofData_fin (b : HermitianForm R) : ofData b.data = of b :=
  (of_isometry b b.data.toFin (b.data.reindexIsometry (Fintype.equivFin (Fin b.size)))).symm

end Novikov.Witt
