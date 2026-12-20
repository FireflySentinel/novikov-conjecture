module

public import Novikov.Bott
public import Novikov.WittMorita

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix

namespace Novikov.BottIndex

variable {A : Type*} [Ring A] [Algebra ℝ A]
variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) A

def diag (p : A) : M := Matrix.diagonal fun _ => p

def forward (p : A) : M := fun i j => if i.val = j.val+1 then p else 0

def backward (p : A) : M := fun i j => if j.val = i.val+1 then p else 0

def first (p : A) : M := Matrix.diagonal fun i => if i.val = 0 then p else 0

def last (p : A) : M := Matrix.diagonal fun i => if i.val+1 = n then p else 0

omit [Algebra ℝ A] in
theorem diag_mul_forward (p q : A) : diag n p * forward n q = forward n (p*q) := by
  ext i j
  rw [diag,Matrix.diagonal_mul]
  simp [forward,mul_ite]

omit [Algebra ℝ A] in
theorem forward_mul_diag (p q : A) : forward n p * diag n q = forward n (p*q) := by
  ext i j
  rw [diag,Matrix.mul_diagonal]
  simp [forward,ite_mul]

omit [Algebra ℝ A] in
theorem diag_mul_backward (p q : A) : diag n p * backward n q = backward n (p*q) := by
  ext i j
  rw [diag,Matrix.diagonal_mul]
  simp [backward,mul_ite]

omit [Algebra ℝ A] in
theorem backward_mul_diag (p q : A) : backward n p * diag n q = backward n (p*q) := by
  ext i j
  rw [diag,Matrix.mul_diagonal]
  simp [backward,ite_mul]

omit [Algebra ℝ A] in
theorem forward_mul_backward (p q : A) : forward n p * backward n q = diag n (p*q) - first n (p*q) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i.val = 0
    · have hz (k : Fin n) : forward n p i k * backward n q k i = 0 := by
        simp [forward,backward,hi]
      simp [hz,diag,first,hi]
    · let k : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
      have hk : i.val = k.val+1 := by dsimp [k]; omega
      rw [Finset.sum_eq_single k]
      · simp [forward,backward,hk,diag,first]
      · intro l _ hl
        have he : i.val ≠ l.val+1 := by intro h; apply hl; apply Fin.ext; omega
        simp [forward,backward,he]
      · simp
  · have hz (k : Fin n) : forward n p i k * backward n q k j = 0 := by
      by_cases h : i.val = k.val+1
      · have h' : j.val ≠ k.val+1 := by intro e; apply hij; apply Fin.ext; omega
        simp [forward,backward,h,h']
      · simp [forward,h]
    simp [hz,diag,first,hij]

omit [Algebra ℝ A] in
theorem backward_mul_forward (p q : A) : backward n p * forward n q = diag n (p*q) - last n (p*q) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i.val+1 = n
    · have hz (k : Fin n) : backward n p i k * forward n q k i = 0 := by
        have h : k.val ≠ i.val+1 := by have := k.isLt; omega
        simp [backward,h]
      simp [hz,diag,last,hi]
    · let k : Fin n := ⟨i.val+1,by have := i.isLt; omega⟩
      have hk : k.val = i.val+1 := rfl
      rw [Finset.sum_eq_single k]
      · simp [forward,backward,hk,diag,last,hi]
      · intro l _ hl
        have he : l.val ≠ i.val+1 := by intro h; apply hl; apply Fin.ext; omega
        simp [backward,he]
      · simp
  · have hz (k : Fin n) : backward n p i k * forward n q k j = 0 := by
      by_cases h : k.val = i.val+1
      · have h' : k.val ≠ j.val+1 := by intro e; apply hij; apply Fin.ext; omega
        have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
        simp [forward,backward,h,hv]
      · simp [backward,h]
    simp [hz,diag,last,hij]

omit [Algebra ℝ A] in
theorem diag_mul_diag (p q : A) : diag n p * diag n q = diag n (p*q) := by
  exact Matrix.diagonal_mul_diagonal _ _

omit [Algebra ℝ A] in
theorem diag_one : diag n (1 : A) = 1 := Matrix.diagonal_one

omit [Algebra ℝ A] in
theorem diag_add (p q : A) : diag n p + diag n q = diag n (p+q) := by
  ext i j
  by_cases h : i = j <;> simp [diag,h]

omit [Algebra ℝ A] in
@[simp] theorem forward_zero : forward n (0 : A) = 0 := by ext i j; simp [forward]
omit [Algebra ℝ A] in
@[simp] theorem backward_zero : backward n (0 : A) = 0 := by ext i j; simp [backward]

omit [Algebra ℝ A] in
theorem first_idem {p : A} (hp : p*p=p) : first n p * first n p = first n p := by
  unfold first
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp_all

omit [Algebra ℝ A] in
theorem last_idem {p : A} (hp : p*p=p) : last n p * last n p = last n p := by
  unfold last
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp_all

omit [Algebra ℝ A] in
theorem diag_mul_last_zero {p q : A} (hpq : p*q=0) : diag n p * last n q = 0 := by
  ext i j
  rw [diag,last,Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst j; by_cases hj : i.val+1=n <;> simp [hpq]
  · simp [h]

omit [Algebra ℝ A] in
theorem last_mul_diag_zero {p q : A} (hpq : p*q=0) : last n p * diag n q = 0 := by
  ext i j
  rw [diag,last,Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst j; by_cases hj : i.val+1=n <;> simp [hpq]
  · simp [h]

omit [Algebra ℝ A] in
theorem diag_mul_first_zero {p q : A} (hpq : p*q=0) : diag n p * first n q = 0 := by
  ext i j
  rw [diag,first,Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst j; by_cases hj : i.val=0 <;> simp [hpq]
  · simp [h]

omit [Algebra ℝ A] in
theorem first_mul_diag_zero {p q : A} (hpq : p*q=0) : first n p * diag n q = 0 := by
  ext i j
  rw [diag,first,Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst j; by_cases hj : i.val=0 <;> simp [hpq]
  · simp [h]

omit [Algebra ℝ A] in
theorem forward_mul_last_zero (p q : A) : forward n p * last n q = 0 := by
  ext i j
  rw [last,Matrix.mul_diagonal]
  by_cases h : j.val+1=n
  · have hi : i.val ≠ n := ne_of_lt i.isLt
    simp [forward,h,hi]
  · simp [h]

omit [Algebra ℝ A] in
theorem last_mul_backward_zero (p q : A) : last n p * backward n q = 0 := by
  ext i j
  rw [last,Matrix.diagonal_mul]
  by_cases h : i.val+1=n
  · have hj : j.val ≠ n := ne_of_lt j.isLt
    simp [backward,h,hj]
  · simp [h]

omit [Algebra ℝ A] in
theorem backward_mul_first_zero (p q : A) : backward n p * first n q = 0 := by
  ext i j
  rw [first,Matrix.mul_diagonal]
  by_cases h : j.val=0
  · have hj : j.val ≠ i.val+1 := by omega
    simp [backward,h]
  · simp [h]

omit [Algebra ℝ A] in
theorem first_mul_forward_zero (p q : A) : first n p * forward n q = 0 := by
  ext i j
  rw [first,Matrix.diagonal_mul]
  by_cases h : i.val=0
  · have hi : i.val ≠ j.val+1 := by omega
    simp [forward,h]
  · simp [h]

def positiveShift (p : A) : M := diag n (1-p)+forward n p

def negativeShift (p : A) : M := diag n (1-p)+backward n p

omit [Algebra ℝ A] in
theorem positiveShift_mul_negativeShift {p : A} (hp : p*p=p) :
    positiveShift n p * negativeShift n p=1-first n p := by
  have hq : (1-p)*(1-p)=1-p := by simp [sub_mul,mul_sub,hp]
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  rw [positiveShift,negativeShift,add_mul,mul_add,mul_add,diag_mul_diag,
    diag_mul_backward,forward_mul_diag,forward_mul_backward,hq,hpq,hqp,hp,
    forward_zero,backward_zero,add_zero,zero_add,← add_sub_assoc,diag_add,sub_add_cancel,diag_one]

omit [Algebra ℝ A] in
theorem negativeShift_mul_positiveShift {p : A} (hp : p*p=p) :
    negativeShift n p * positiveShift n p=1-last n p := by
  have hq : (1-p)*(1-p)=1-p := by simp [sub_mul,mul_sub,hp]
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  rw [negativeShift,positiveShift,add_mul,mul_add,mul_add,diag_mul_diag,
    diag_mul_forward,backward_mul_diag,backward_mul_forward,hq,hpq,hqp,hp,
    backward_zero,forward_zero,add_zero,zero_add,← add_sub_assoc,diag_add,sub_add_cancel,diag_one]

theorem columnShift_positive {p : A} (hp : p*p=p) :
    Column.proj (positiveShift n p) (negativeShift n p)=
      diagonal ![last n p,0,1-first n p] := by
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have hl : positiveShift n p * last n p=0 := by
    rw [positiveShift,add_mul,diag_mul_last_zero n hqp,forward_mul_last_zero,zero_add]
  have hr : last n p * negativeShift n p=0 := by
    rw [negativeShift,mul_add,last_mul_diag_zero n hpq,last_mul_backward_zero,zero_add]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Column.proj,Column.col,Column.row,vecMulVec,negativeShift_mul_positiveShift n hp,
      positiveShift_mul_negativeShift n hp,sub_sub_cancel,hl,hr,last_idem n hp,
      ]

theorem columnShift_negative {p : A} (hp : p*p=p) :
    Column.proj (negativeShift n p) (positiveShift n p)=
      diagonal ![first n p,0,1-last n p] := by
  have hpq : p*(1-p)=0 := by rw [mul_sub,mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have hl : negativeShift n p * first n p=0 := by
    rw [negativeShift,add_mul,diag_mul_first_zero n hqp,backward_mul_first_zero,zero_add]
  have hr : first n p * positiveShift n p=0 := by
    rw [positiveShift,mul_add,first_mul_diag_zero n hpq,first_mul_forward_zero,zero_add]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Column.proj,Column.col,Column.row,vecMulVec,negativeShift_mul_positiveShift n hp,
      positiveShift_mul_negativeShift n hp,sub_sub_cancel,hl,hr,first_idem n hp,
      ]

def leftCompress (m : ℕ) (a : Matrix (Fin 3) (Fin 3) (Matrix (Fin (m+m)) (Fin (m+m)) A)) :
    Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) A) :=
  a.map (fun b => b.submatrix (Fin.castAdd m) (Fin.castAdd m))

omit [Algebra ℝ A] in
theorem first_submatrix (m : ℕ) (p : A) :
    (first (m+m) p).submatrix (Fin.castAdd m) (Fin.castAdd m) = first m p := by
  ext i j
  change (first (m+m) p) (Fin.castAdd m i) (Fin.castAdd m j) = _
  have h : Fin.castAdd m i = Fin.castAdd m j ↔ i = j :=
    (Fin.castAdd_injective (n := m) (m := m)).eq_iff
  simp [first,Matrix.diagonal_apply,h]

omit [Algebra ℝ A] in
theorem last_submatrix (m : ℕ) (_hm : 0 < m) (p : A) :
    (last (m+m) p).submatrix (Fin.castAdd m) (Fin.castAdd m) = 0 := by
  ext i j
  change (last (m+m) p) (Fin.castAdd m i) (Fin.castAdd m j) = 0
  have h : i.val+1 ≠ m+m := by have := i.isLt; omega
  simp [last,Matrix.diagonal_apply,h]

omit [Algebra ℝ A] in
theorem one_submatrix (m : ℕ) :
    (1 : Matrix (Fin (m+m)) (Fin (m+m)) A).submatrix (Fin.castAdd m) (Fin.castAdd m)=1 := by
  ext i j
  have h : Fin.castAdd m i = Fin.castAdd m j ↔ i = j :=
    (Fin.castAdd_injective (n := m) (m := m)).eq_iff
  simp [Matrix.one_apply,h]

theorem leftCompress_positive (m : ℕ) {p : A} (hm : 0 < m) (hp : p*p=p) :
    leftCompress m (Column.proj (positiveShift (m+m) p) (negativeShift (m+m) p))=
      diagonal ![0,0,1-first m p] := by
  rw [columnShift_positive (m+m) hp]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [leftCompress,first_submatrix,last_submatrix m hm,one_submatrix,Matrix.submatrix_sub]

theorem leftCompress_negative (m : ℕ) {p : A} (hm : 0 < m) (hp : p*p=p) :
    leftCompress m (Column.proj (negativeShift (m+m) p) (positiveShift (m+m) p))=
      diagonal ![first m p,0,1] := by
  rw [columnShift_negative (m+m) hp]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [leftCompress,first_submatrix,last_submatrix m hm,one_submatrix,Matrix.submatrix_sub]

section Hermitian

variable [StarRing A] [StarModule ℝ A]

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem diag_star (J : A) (hJ : star J=J) : (diag n J)ᴴ=diag n J := by
  simp [diag,Matrix.diagonal_conjTranspose,hJ]

omit [StarRing A] [StarModule ℝ A] [Algebra ℝ A] in
theorem diag_sq (J : A) (hJJ : J*J=1) : diag n J*diag n J=1 := by
  rw [diag_mul_diag,hJJ,diag_one]

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem first_orthogonal (p J : A) (hpJ : star p*J=J*p) :
    (first n p)ᴴ*diag n J=diag n J*first n p := by
  rw [first,diag,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i.val=0 <;> simp [h,hpJ]

def endpointData (J : A) (hJ : star J=J) (hJJ : J*J=1) (q : Fin 3 → M)
    (hq : ∀ i, q i*q i=q i) (horth : ∀ i, (q i)ᴴ*diag n J=diag n J*q i) :
    HermitianFormData M (Fin 3) :=
  HermitianFormData.projectionForm (diagonal q) (Cut.signedPairing (diag n J))
    (by rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; exact hq i)
    (Cut.signedPairing_star _ (diag_star n J hJ))
    (Cut.signedPairing_sq _ (diag_sq n J hJJ))
    (by
      rw [Matrix.diagonal_conjTranspose,Cut.signedPairing,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      fin_cases i
      · exact horth 0
      · change (q 1)ᴴ*(-diag n J)=(-diag n J)*q 1
        rw [Matrix.mul_neg,Matrix.neg_mul,horth]
      · exact horth 2)

def endpointReference (J : A) (hJ : star J=J) (hJJ : J*J=1) :
    HermitianFormData M (Fin 3) :=
  endpointData n J hJ hJJ ![0,0,1]
    (by intro i; fin_cases i <;> simp)
    (by intro i; fin_cases i <;> simp)

def endpointPart (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) : HermitianFormData M (Fin 3) :=
  endpointData n J hJ hJJ ![0,0,first n p]
    (by intro i; fin_cases i <;> simp [first_idem n hp])
    (by intro i; fin_cases i <;> simp [first_orthogonal n p J hpJ])

def endpointPartFirst (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) : HermitianFormData M (Fin 3) :=
  endpointData n J hJ hJJ ![first n p,0,0]
    (by intro i; fin_cases i <;> simp [first_idem n hp])
    (by intro i; fin_cases i <;> simp [first_orthogonal n p J hpJ])

omit [StarRing A] [StarModule ℝ A] [Algebra ℝ A] in
theorem first_complement_sq (p : A) (hp : p*p=p) :
    (1-first n p)*(1-first n p)=1-first n p := by simp [sub_mul,mul_sub,first_idem n hp]

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem first_complement_orth (p J : A) (hpJ : star p*J=J*p) :
    (1-first n p)ᴴ*diag n J=diag n J*(1-first n p) := by
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sub_mul,mul_sub,one_mul,mul_one,
    first_orthogonal n p J hpJ]

def endpointPositive (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) : HermitianFormData M (Fin 3) :=
  endpointData n J hJ hJJ ![0,0,1-first n p]
    (by intro i; fin_cases i <;> simp [first_complement_sq n p hp])
    (by
      intro i
      fin_cases i
      · simp
      · simp
      · exact first_complement_orth n p J hpJ)

def endpointNegative (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) : HermitianFormData M (Fin 3) :=
  endpointData n J hJ hJJ ![first n p,0,1]
    (by intro i; fin_cases i <;> simp [first_idem n hp])
    (by intro i; fin_cases i <;> simp [first_orthogonal n p J hpJ])

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem endpointPart_reindex (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) :
    (endpointPart n p J hp hJ hJJ hpJ).reindex (Equiv.swap (0:Fin 3) 2)=
      endpointPartFirst n p J hp hJ hJJ hpJ := by
  apply HermitianFormData.ext' <;>
    ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
      simp [endpointPart,endpointPartFirst,endpointData,HermitianFormData.reindex,
        HermitianFormData.projectionForm,Cut.signedPairing,Matrix.diagonal_mul_diagonal,
        Equiv.swap_apply_def]

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem endpointPart_class (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) :
    Witt.ofData (endpointPart n p J hp hJ hJJ hpJ)=
      Witt.ofData (endpointPartFirst n p J hp hJ hJJ hpJ) := by
  rw [← endpointPart_reindex n p J hp hJ hJJ hpJ]
  exact Witt.ofData_isometry _ _ ((endpointPart n p J hp hJ hJJ hpJ).reindexIsometry _)

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem fixedPairing_class_sum (J : Matrix (Fin 3) (Fin 3) M) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (a b c : HermitianFormData M (Fin 3))
    (ha : a.gram=J*a.projection) (hb : b.gram=J*b.projection) (hc : c.gram=J*c.projection)
    (hai : a.inverse=a.projection*J) (hbi : b.inverse=b.projection*J) (hci : c.inverse=c.projection*J)
    (hab : a.projection*b.projection=0) (hba : b.projection*a.projection=0)
    (hsum : a.projection+b.projection=c.projection) :
    Witt.ofData c=Witt.ofData a+Witt.ofData b := by
  have haorth : a.projectionᴴ*J=J*a.projection := by
    have h := a.gram_selfAdjoint
    rwa [ha,Matrix.conjTranspose_mul,hJ] at h
  have hborth : b.projectionᴴ*J=J*b.projection := by
    have h := b.gram_selfAdjoint
    rwa [hb,Matrix.conjTranspose_mul,hJ] at h
  have h := Cut.orthogonalProjectionSum_class a.projection b.projection J
    a.projection_sq b.projection_sq hab hba hJ hJJ haorth hborth
  have he₁ : HermitianFormData.projectionForm a.projection J a.projection_sq hJ hJJ haorth=a :=
    HermitianFormData.ext' rfl ha.symm hai.symm
  have he₂ : HermitianFormData.projectionForm b.projection J b.projection_sq hJ hJJ hborth=b :=
    HermitianFormData.ext' rfl hb.symm hbi.symm
  have he₃ :
      HermitianFormData.projectionForm (a.projection+b.projection) J
        (Cut.orthogonal_projection_sum a.projection_sq b.projection_sq hab hba) hJ hJJ
        (Cut.orthogonal_projection_sum_orth haorth hborth)=c := by
    apply HermitianFormData.ext' hsum
    · change J*(a.projection+b.projection)=c.gram
      rw [hsum,hc]
    · change (a.projection+b.projection)*J=c.inverse
      rw [hsum,hci]
  rwa [he₁,he₂,he₃] at h

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem endpointPositive_class (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) :
    Witt.ofData (endpointPositive n p J hp hJ hJJ hpJ)-
      Witt.ofData (endpointReference n J hJ hJJ)=
    -Witt.ofData (endpointPart n p J hp hJ hJJ hpJ) := by
  let a := endpointPositive n p J hp hJ hJJ hpJ
  let b := endpointPart n p J hp hJ hJJ hpJ
  let c := endpointReference n J hJ hJJ
  have hab : a.projection*b.projection=0 := by
    change diagonal ![0,0,1-first n p]*diagonal ![0,0,first n p]=0
    rw [Matrix.diagonal_mul_diagonal]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [sub_mul,first_idem n hp]
  have hba : b.projection*a.projection=0 := by
    change diagonal ![0,0,first n p]*diagonal ![0,0,1-first n p]=0
    rw [Matrix.diagonal_mul_diagonal]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [mul_sub,first_idem n hp]
  have hsum : a.projection+b.projection=c.projection := by
    change diagonal ![0,0,1-first n p]+diagonal ![0,0,first n p]=diagonal ![0,0,1]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp []
  have h := fixedPairing_class_sum n (Cut.signedPairing (diag n J))
    (Cut.signedPairing_star _ (diag_star n J hJ)) (Cut.signedPairing_sq _ (diag_sq n J hJJ))
    a b c rfl rfl rfl rfl rfl rfl hab hba hsum
  change Witt.ofData a-Witt.ofData c=-Witt.ofData b
  rw [h]
  abel

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem endpointNegative_class (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) :
    Witt.ofData (endpointNegative n p J hp hJ hJJ hpJ)-
      Witt.ofData (endpointReference n J hJ hJJ)=
    Witt.ofData (endpointPart n p J hp hJ hJJ hpJ) := by
  let a := endpointReference n J hJ hJJ
  let b := endpointPartFirst n p J hp hJ hJJ hpJ
  let c := endpointNegative n p J hp hJ hJJ hpJ
  have hab : a.projection*b.projection=0 := by
    change diagonal ![0,0,1]*diagonal ![first n p,0,0]=0
    rw [Matrix.diagonal_mul_diagonal]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp []
  have hba : b.projection*a.projection=0 := by
    change diagonal ![first n p,0,0]*diagonal ![0,0,1]=0
    rw [Matrix.diagonal_mul_diagonal]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp []
  have hsum : a.projection+b.projection=c.projection := by
    change diagonal ![0,0,1]+diagonal ![first n p,0,0]=diagonal ![first n p,0,1]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp []
  have h := fixedPairing_class_sum n (Cut.signedPairing (diag n J))
    (Cut.signedPairing_star _ (diag_star n J hJ)) (Cut.signedPairing_sq _ (diag_sq n J hJJ))
    a b c rfl rfl rfl rfl rfl rfl hab hba hsum
  change Witt.ofData c-Witt.ofData a=Witt.ofData (endpointPart n p J hp hJ hJJ hpJ)
  rw [endpointPart_class n p J hp hJ hJJ hpJ,h]
  change Witt.ofData a+Witt.ofData b-Witt.ofData a=Witt.ofData b
  abel

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem positiveShift_adjoint (p J : A) (hpJ : star p*J=J*p) :
    (positiveShift n p)ᴴ*diag n J=diag n J*negativeShift n p := by
  ext i j
  rw [diag,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply]
  by_cases h : i=j
  · subst j
    have hn : i.val ≠ i.val+1 := by omega
    simp [positiveShift,negativeShift,diag,forward,backward,star_sub,sub_mul,mul_sub,hpJ]
  · by_cases h' : j.val=i.val+1 <;>
      simp [positiveShift,negativeShift,diag,forward,backward,h,Ne.symm h,h',hpJ]

omit [Algebra ℝ A] [StarRing A] [StarModule ℝ A] in
theorem diag_mul_first (J p : A) : diag n J * first n p=first n (J*p) := by
  rw [diag,first,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i.val=0 <;> simp [h]

omit [Algebra ℝ A] [StarRing A] [StarModule ℝ A] in
theorem first_eq_single (k : Fin n) (hk : k.val=0) (p : A) : first n p=single k k p := by
  ext i j
  have he (i : Fin n) : i.val=0 ↔ i=k := by
    constructor
    · intro hi; exact Fin.ext (hi.trans hk.symm)
    · rintro rfl; exact hk
  by_cases hi : i=k
  · subst i
    by_cases hj : j=k <;> simp [first,Matrix.single,Matrix.diagonal_apply,hk,hj]
  · have hi' : k≠i := Ne.symm hi
    by_cases hj : j=k <;> simp [first,Matrix.single,Matrix.diagonal_apply,he i,hi,hi',hj]

def oneDimForm (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) : HermitianFormData A (Fin 1) :=
  HermitianFormData.projectionForm (diagonal (fun _ => p)) (diagonal (fun _ => J))
    (by simp [Matrix.diagonal_mul_diagonal,hp])
    (by simp [Matrix.diagonal_conjTranspose,hJ])
    (by simp [Matrix.diagonal_mul_diagonal,hJJ,Matrix.diagonal_one])
    (by simp [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,hpJ])

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem endpointPart_corner (k : Fin n) (hk : k.val=0) (p J : A) (hp : p*p=p)
    (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) :
    Witt.ofData (endpointPart n p J hp hJ hJJ hpJ)=
    Witt.map (cornerHom k) (Witt.ofData (oneDimForm p J hp hJ hJJ hpJ)) := by
  let a := (oneDimForm p J hp hJ hJJ hpJ).map (cornerHom k)
  let b := endpointPart n p J hp hJ hJJ hpJ
  let U : Matrix (Fin 3) (Fin 1) M := single 2 0 1
  have hUstar : Uᴴ=single 0 2 1 := by simp [U,Matrix.conjTranspose_single]
  have hU : Uᴴ*U=1 := by
    rw [hUstar]
    change single (0:Fin 1) (2:Fin 3) (1:M) * single (2:Fin 3) (0:Fin 1) (1:M)=1
    rw [Matrix.single_mul_single_same,mul_one]
    ext i j : 1
    fin_cases i
    fin_cases j
    simp [Matrix.single]
  have hap : a.projection=single 0 0 (single k k p) := by
    ext i j : 1
    fin_cases i
    fin_cases j
    rfl
  have hag : a.gram=single 0 0 (single k k (J*p)) := by
    ext i j : 1
    fin_cases i
    fin_cases j
    change (cornerHom k) ((diagonal (fun _ : Fin 1 => J)*diagonal (fun _ : Fin 1 => p)) 0 0)=_
    rw [Matrix.diagonal_mul_diagonal]
    rfl
  have hbproj : b.projection=single 2 2 (first n p) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [b,endpointPart,endpointData,HermitianFormData.projectionForm,
      Matrix.single]
  have hbgram : b.gram=single 2 2 (first n (J*p)) := by
    change diagonal ![diag n J,-diag n J,diag n J]*diagonal ![0,0,first n p]=_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.single,diag_mul_first]
  have he : b.projection=U*a.projection*Uᴴ := by
    rw [hbproj,hap,hUstar]
    change single 2 2 (first n p)=single (2:Fin 3) (0:Fin 1) (1:M)*single 0 0 (single k k p)*single (0:Fin 1) (2:Fin 3) (1:M)
    rw [Matrix.single_mul_single_same,Matrix.single_mul_single_same,one_mul,mul_one,first_eq_single n k hk]
  have hg : b.gram=U*a.gram*Uᴴ := by
    rw [hbgram,hag,hUstar]
    change single 2 2 (first n (J*p))=single (2:Fin 3) (0:Fin 1) (1:M)*single 0 0 (single k k (J*p))*single (0:Fin 1) (2:Fin 3) (1:M)
    rw [Matrix.single_mul_single_same,Matrix.single_mul_single_same,one_mul,mul_one,first_eq_single n k hk]
  rw [Witt.map_ofData]
  exact (Witt.ofData_isometry a b (HermitianFormData.isometryOfPartialEmbedding a b U hU he hg)).symm

end Hermitian

end Novikov.BottIndex
