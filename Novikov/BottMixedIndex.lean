module

public import Novikov.BottLaurent

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval
open Matrix Bost

namespace Novikov.BottIndex

section MixedShift

variable {A : Type*} [Ring A] [Algebra ℝ A]
variable (n : ℕ)

def mixedShift (p q : A) : Matrix (Fin n) (Fin n) A :=
  diag n (1-p-q)+forward n p+backward n q

omit [Algebra ℝ A] in
theorem diag_sub (p q : A) : diag n (p-q)=diag n p-diag n q := by
  ext i j
  by_cases hij : i=j <;> simp [diag,hij]

omit [Algebra ℝ A] in
theorem forward_forward_zero {p q : A} (hpq : p*q=0) :
    forward n p*forward n q=0 := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin n, forward n p i k*forward n q k j)=0
  apply Finset.sum_eq_zero
  intro k _
  simp [forward,ite_mul,mul_ite,hpq]

omit [Algebra ℝ A] in
theorem backward_backward_zero {p q : A} (hpq : p*q=0) :
    backward n p*backward n q=0 := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin n, backward n p i k*backward n q k j)=0
  apply Finset.sum_eq_zero
  intro k _
  simp [backward,ite_mul,mul_ite,hpq]

omit [Algebra ℝ A] in
theorem mixedShift_products (p q : A) (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0) :
    mixedShift n p q*mixedShift n q p=1-first n p-last n q := by
  let r := 1-p-q
  have hr : r*r=r := by simp [r,sub_mul,mul_sub,hp,hq,hpq,hqp]
  have hrp : r*p=0 := by simp [r,sub_mul,hp,hqp]
  have hrq : r*q=0 := by simp [r,sub_mul,hq,hpq]
  have hpr : p*r=0 := by simp [r,mul_sub,hp,hpq]
  have hqr : q*r=0 := by simp [r,mul_sub,hq,hqp]
  have he : 1-q-p=r := by dsimp [r]; abel
  unfold mixedShift
  rw [he]
  change (diag n r+forward n p+backward n q)*(diag n r+forward n q+backward n p)=_
  simp only [add_mul,mul_add,diag_mul_diag,diag_mul_forward,diag_mul_backward,forward_mul_diag,
    backward_mul_diag,forward_mul_backward,backward_mul_forward,forward_forward_zero n hpq,
    backward_backward_zero n hqp,hr,hrp,hrq,hpr,hqr,hp,hq,forward_zero,backward_zero,zero_add,add_zero]
  rw [show diag n r+(diag n q-last n q)+(diag n p-first n p)=
    (diag n r+diag n p+diag n q)-first n p-last n q by abel,
    diag_add,diag_add,show r+p+q=1 by dsimp [r]; abel,diag_one]

omit [Algebra ℝ A] in
theorem mixedShift_left_defect (p q : A) (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0) :
    mixedShift n p q*(last n p+first n q)=0 := by
  have hrp : (1-p-q)*p=0 := by simp [sub_mul,hp,hqp]
  have hrq : (1-p-q)*q=0 := by simp [sub_mul,hq,hpq]
  have hf : forward n p*first n q=0 := by
    ext i j
    rw [first,Matrix.mul_diagonal]
    simp [forward,ite_mul,mul_ite,hpq]
  have hb : backward n q*last n p=0 := by
    ext i j
    rw [last,Matrix.mul_diagonal]
    simp [backward,ite_mul,mul_ite,hqp]
  rw [mixedShift,add_mul,add_mul,mul_add,mul_add,mul_add,diag_mul_last_zero n hrp,
    diag_mul_first_zero n hrq,forward_mul_last_zero,hf,hb,backward_mul_first_zero]
  simp

omit [Algebra ℝ A] in
theorem mixedShift_right_defect (p q : A) (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0) :
    (last n p+first n q)*mixedShift n q p=0 := by
  have hpr : p*(1-q-p)=0 := by simp [mul_sub,hp,hpq]
  have hqr : q*(1-q-p)=0 := by simp [mul_sub,hq,hqp]
  have hf : last n p*forward n q=0 := by
    ext i j
    rw [last,Matrix.diagonal_mul]
    simp [forward,ite_mul,mul_ite,hpq]
  have hb : first n q*backward n p=0 := by
    ext i j
    rw [first,Matrix.diagonal_mul]
    simp [backward,ite_mul,mul_ite,hqp]
  rw [mixedShift,add_mul,mul_add,mul_add,mul_add,mul_add,last_mul_diag_zero n hpr,
    first_mul_diag_zero n hqr,hf,last_mul_backward_zero,first_mul_forward_zero,hb]
  simp

theorem mixedColumn_projection (p q : A) (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0) :
    Column.proj (mixedShift n p q) (mixedShift n q p)=
      diagonal ![last n p+first n q,0,1-first n p-last n q] := by
  have hd : (last n p+first n q)*(last n p+first n q)=last n p+first n q := by
    have h₁ : last n p*first n q=0 := by
      ext i j
      rw [last,first,Matrix.diagonal_mul_diagonal]
      by_cases hij : i=j <;> simp [hij,ite_mul,mul_ite,hpq]
    have h₂ : first n q*last n p=0 := by
      ext i j
      rw [last,first,Matrix.diagonal_mul_diagonal]
      by_cases hij : i=j <;> simp [hij,ite_mul,mul_ite,hqp]
    simp [add_mul,mul_add,last_idem n hp,first_idem n hq,h₁,h₂]
  have hleft := mixedShift_left_defect n p q hp hq hpq hqp
  have hright := mixedShift_right_defect n p q hp hq hpq hqp
  have hdef : 1-mixedShift n q p*mixedShift n p q=last n p+first n q := by
    rw [mixedShift_products n q p hq hp hqp hpq]
    abel
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Column.proj,Column.col,Column.row,vecMulVec,hdef,hleft,hright,hd,
      mixedShift_products n p q hp hq hpq hqp]

theorem leftCompress_mixed (m : ℕ) (hm : 0 < m)
    (p q : A) (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0) :
    leftCompress m (Column.proj (mixedShift (m+m) p q) (mixedShift (m+m) q p))=
      diagonal ![first m q,0,1-first m p] := by
  rw [mixedColumn_projection (m+m) p q hp hq hpq hqp]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [leftCompress,first_submatrix,last_submatrix m hm,one_submatrix,Matrix.submatrix_sub,Matrix.submatrix_add]

end MixedShift

section MixedLaurent

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def mixedMonomial (p q : A) : Laurent A := monomial p 1+monomial q (-1)-1

omit [NormedAlgebra ℝ A] in
theorem finite_mixed (n : ℕ) (p q : A) : finite n (mixedMonomial p q)=mixedShift n p q := by
  rw [mixedMonomial,finite_sub,finite_add,finite_monomial_pos,finite_monomial_neg,finite_one,mixedShift]
  have he : diag n (1-p-q)=diag n (1-p)+diag n (1-q)-1 := by
    rw [diag_sub,diag_sub,diag_one,diag_sub,diag_one]
    abel
  rw [he]
  abel

theorem compressedColumn_mixed {m : ℕ} (hm : 0 < m)
    (p q : A) (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0) :
    compressedColumn m (mixedMonomial p q) (mixedMonomial q p)=diagonal ![first m q,0,1-first m p] := by
  rw [compressedColumn,finite_mixed,finite_mixed]
  exact leftCompress_mixed m hm p q hp hq hpq hqp

variable [StarRing A] [StarModule ℝ A]

def endpointMixed (m : ℕ) (p q J : A) (hp : p*p=p) (hq : q*q=q) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) (hqJ : star q*J=J*q) : HermitianFormData (Matrix (Fin m) (Fin m) A) (Fin 3) :=
  endpointData m J hJ hJJ ![first m q,0,1-first m p]
    (by intro i; fin_cases i <;> simp [first_idem m hq,first_complement_sq m p hp])
    (by
      intro i
      fin_cases i
      · exact first_orthogonal m q J hqJ
      · simp
      · exact first_complement_orth m p J hpJ)

omit [StarModule ℝ A] in
theorem correctedColumn_mixed {m : ℕ} (hm : 0 < m)
    (p q J : A) (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0)
    (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) (hqJ : star q*J=J*q) :
    correctedColumn m (mixedMonomial p q) (mixedMonomial q p)=
      (endpointMixed m p q J hp hq hJ hJJ hpJ hqJ).projection := by
  unfold correctedColumn
  rw [compressedColumn_mixed hm p q hp hq hpq hqp]
  change idemFix (endpointMixed m p q J hp hq hJ hJJ hpJ hqJ).projection=_
  exact idemFix_of_idem (endpointMixed m p q J hp hq hJ hJJ hpJ hqJ).projection_sq

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] in
theorem endpointMixed_class (m : ℕ) (p q J : A) (hp : p*p=p) (hq : q*q=q)
    (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) (hqJ : star q*J=J*q) :
    Witt.ofData (endpointMixed m p q J hp hq hJ hJJ hpJ hqJ)-
      Witt.ofData (endpointReference m J hJ hJJ)=
      Witt.ofData (endpointPart m q J hq hJ hJJ hqJ)-
      Witt.ofData (endpointPart m p J hp hJ hJJ hpJ) := by
  let a := endpointPositive m p J hp hJ hJJ hpJ
  let b := endpointPartFirst m q J hq hJ hJJ hqJ
  let c := endpointMixed m p q J hp hq hJ hJJ hpJ hqJ
  have hab : a.projection*b.projection=0 := by
    change diagonal ![0,0,1-first m p]*diagonal ![first m q,0,0]=0
    rw [Matrix.diagonal_mul_diagonal]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp
  have hba : b.projection*a.projection=0 := by
    change diagonal ![first m q,0,0]*diagonal ![0,0,1-first m p]=0
    rw [Matrix.diagonal_mul_diagonal]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp
  have hsum : a.projection+b.projection=c.projection := by
    change diagonal ![0,0,1-first m p]+diagonal ![first m q,0,0]=diagonal ![first m q,0,1-first m p]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp
  have h := fixedPairing_class_sum m (Cut.signedPairing (diag m J))
    (Cut.signedPairing_star _ (diag_star m J hJ)) (Cut.signedPairing_sq _ (diag_sq m J hJJ))
    a b c rfl rfl rfl rfl rfl rfl hab hba hsum
  rw [show c=endpointMixed m p q J hp hq hJ hJJ hpJ hqJ from rfl] at h
  rw [h]
  have hbclass : Witt.ofData b=Witt.ofData (endpointPart m q J hq hJ hJJ hqJ) :=
    (endpointPart_class m q J hq hJ hJJ hqJ).symm
  rw [hbclass]
  have hpos := endpointPositive_class m p J hp hJ hJJ hpJ
  change Witt.ofData a-Witt.ofData (endpointReference m J hJ hJJ)=_ at hpos
  calc
    _ = (Witt.ofData a-Witt.ofData (endpointReference m J hJ hJJ))+
        Witt.ofData (endpointPart m q J hq hJ hJJ hqJ) := by abel
    _ = _ := by rw [hpos]; abel


omit [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A] in
theorem mixedMonomial_factor (p q : A) (hpq : p*q=0) :
    mixedMonomial p q=monomial p 1*monomial q (-1) := by
  have h₁ : (1-p)*(1-q)=1-p-q := by simp [mul_sub,sub_mul,hpq]
  have h₂ : (1-p)*q=q := by simp [sub_mul,hpq]
  have h₃ : p*(1-q)=p := by simp [mul_sub,hpq]
  unfold mixedMonomial monomial
  rw [add_mul,mul_add,mul_add,Ell1.single_mul_single,Ell1.single_mul_single,Ell1.single_mul_single,Ell1.single_mul_single,
    h₁,h₂,h₃,hpq]
  rw [mul_one,one_mul,mul_one]
  simp only [Ell1.single_zero,add_zero]
  rw [Ell1.one_def]
  have hs : Ell1.single (1 : Multiplicative ℤ) (1-p)+Ell1.single 1 (1-q)-Ell1.single 1 1=
      Ell1.single 1 (1-p-q) := by
    rw [← Ell1.single_add,← Ell1.single_sub]
    congr 1
    abel
  rw [← hs]
  abel

end MixedLaurent

section MixedAdjoint

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem sharpLaurent_mixed (p q J : A) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) (hqJ : star q*J=J*q) :
    sharpLaurent J (mixedMonomial p q)=mixedMonomial q p := by
  unfold mixedMonomial
  rw [map_sub,map_add,sharpLaurent_monomial J p hJ hJJ hpJ,
    sharpLaurent_monomial J q hJ hJJ hqJ,sharpLaurent_one J hJJ,neg_neg,add_comm]

omit [NormedAlgebra ℂ A] [StarModule ℂ A] [ContinuousStar A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A] in
theorem mixedMonomial_mul_inverse (p q : A) (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0) :
    mixedMonomial p q*mixedMonomial q p=1 := by
  rw [mixedMonomial_factor p q hpq]
  have he : mixedMonomial q p=monomial q 1*monomial p (-1) := mixedMonomial_factor q p hqp
  rw [he]
  calc
    _ = monomial p 1*(monomial q (-1)*monomial q 1)*monomial p (-1) := by noncomm_ring
    _ = 1 := by rw [show monomial q (-1)*monomial q 1=1 by simpa using monomial_mul_inverse q hq (-1),
      mul_one,monomial_mul_inverse p hp 1]

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem radius_mixedMonomial (p q : A) : radius (mixedMonomial p q) 1 :=
  radius_sub_approx (radius_add_approx (radius_monomial_one p 1 (by norm_num))
      (radius_monomial_one q (-1) (by norm_num))) (radius_mono_approx (radius_one (A := A)) (by norm_num))

omit [NormedAlgebra ℂ A] [StarModule ℂ A] in
theorem mixed_witt_eq_of_laurent_homotopy {m r : ℕ} (hm₀ : 0 < m)
    (a b : I → Laurent A) (ha : Continuous a) (hb : Continuous b)
    (hm : 4*r ≤ m) (hra : ∀ z, radius (a z) r) (hrb : ∀ z, radius (b z) r)
    {M ε : ℝ} (hM : 0 ≤ M) (hOne : ‖(1:A)‖ ≤ M) (hε : 0 ≤ ε)
    (hna : ∀ z, ‖a z‖ ≤ M) (hnb : ∀ z, ‖b z‖ ≤ M)
    (hab : ∀ z, ‖a z*b z-1‖ ≤ ε) (hba : ∀ z, ‖b z*a z-1‖ ≤ ε)
    (hsmall : 4*(ε*indexErrorConstant M)^2<1)
    (p q J : A) (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0)
    (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) (hqJ : star q*J=J*q)
    (hAdj : ∀ (z : I) (k : ℤ), star (coeff (a z) (-k))*J=J*coeff (b z) k)
    (hAdj' : ∀ (z : I) (k : ℤ), star (coeff (b z) (-k))*J=J*coeff (a z) k)
    (ha₀ : a 0=mixedMonomial p q) (hb₀ : b 0=mixedMonomial q p)
    (ha₁ : a 1=1) (hb₁ : b 1=1) :
    Witt.ofData (oneDimForm p J hp hJ hJJ hpJ)=Witt.ofData (oneDimForm q J hq hJ hJJ hqJ) := by
  let P := fun z => HermitianFormData.projectionForm (correctedColumn m (a z) (b z))
    (Cut.signedPairing (diag m J))
    (correctedColumn_idem hm (hra z) (hrb z) hM hOne hε (hna z) (hnb z) (hab z) (hba z) hsmall)
    (Cut.signedPairing_star _ (diag_star m J hJ))
    (Cut.signedPairing_sq _ (diag_sq m J hJJ))
    (correctedColumn_orthogonal m (a z) (b z) J hJ (hAdj z) (hAdj' z))
  have h : Witt.ofData (P 0)=Witt.ofData (P 1) :=
    correctedColumn_class_constant a b ha hb hm hra hrb hM hOne hε hna hnb hab hba hsmall
      J hJ hJJ hAdj hAdj' 0 1
  have h₀ : (P 0).projection=(endpointMixed m p q J hp hq hJ hJJ hpJ hqJ).projection := by
    change correctedColumn m (a 0) (b 0)=_
    rw [ha₀,hb₀,correctedColumn_mixed hm₀ p q J hp hq hpq hqp hJ hJJ hpJ hqJ]
  have h₁ : (P 1).projection=(endpointReference m J hJ hJJ).projection := by
    change correctedColumn m (a 1) (b 1)=_
    rw [ha₁,hb₁,correctedColumn_one]
  have h₀' : P 0=endpointMixed m p q J hp hq hJ hJJ hpJ hqJ := by
    apply HermitianFormData.ext' h₀
    · change Cut.signedPairing (diag m J)*(P 0).projection=
        Cut.signedPairing (diag m J)*(endpointMixed m p q J hp hq hJ hJJ hpJ hqJ).projection
      rw [h₀]
    · change (P 0).projection*Cut.signedPairing (diag m J)=
        (endpointMixed m p q J hp hq hJ hJJ hpJ hqJ).projection*Cut.signedPairing (diag m J)
      rw [h₀]
  have h₁' : P 1=endpointReference m J hJ hJJ := by
    apply HermitianFormData.ext' h₁
    · change Cut.signedPairing (diag m J)*(P 1).projection=
        Cut.signedPairing (diag m J)*(endpointReference m J hJ hJJ).projection
      rw [h₁]
    · change (P 1).projection*Cut.signedPairing (diag m J)=
        (endpointReference m J hJ hJJ).projection*Cut.signedPairing (diag m J)
      rw [h₁]
  rw [h₀',h₁'] at h
  have hclass := endpointMixed_class m p q J hp hq hJ hJJ hpJ hqJ
  rw [h,sub_self] at hclass
  have hparts := (sub_eq_zero.mp hclass.symm).symm
  let k : Fin m := ⟨0,hm₀⟩
  rw [endpointPart_corner m k rfl p J hp hJ hJJ hpJ,
    endpointPart_corner m k rfl q J hq hJ hJJ hqJ] at hparts
  exact (Witt.matrixCornerEquiv (R := A) k).injective hparts

theorem witt_eq_mixed_of_unitaryLaurent_path (J p₀ q₀ : A) (hJ : star J=J) (hJJ : J*J=1)
    (hp : p₀*p₀=p₀) (hq₀ : q₀*q₀=q₀) (hpq : p₀*q₀=0) (hqp : q₀*p₀=0)
    (hpJ : star p₀*J=J*p₀) (hqJ : star q₀*J=J*q₀)
    (u : I → Laurent A) (hu : Continuous u)
    (hL : ∀ z, sharpLaurent J (u z)*u z=1)
    (hR : ∀ z, u z*sharpLaurent J (u z)=1)
    (h₀ : u 0=mixedMonomial p₀ q₀) (h₁ : u 1=1) :
    Witt.ofData (oneDimForm p₀ J hp hJ hJJ hpJ)=Witt.ofData (oneDimForm q₀ J hq₀ hJ hJJ hqJ) := by
  let v := fun z : I => sharpLaurent J (u z)
  have hv : Continuous v := (continuous_sharpLaurent J).comp hu
  obtain ⟨Nu,hNu⟩ := (isCompact_range hu).isBounded.exists_norm_le
  obtain ⟨Nv,hNv⟩ := (isCompact_range hv).isBounded.exists_norm_le
  let M := max (max 1 ‖(1:A)‖) (max Nu Nv)
  have hM : 0 ≤ M := zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hOne : ‖(1:A)‖ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have huM (z) : ‖u z‖ ≤ M := (hNu _ ⟨z,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hvM (z) : ‖v z‖ ≤ M := (hNv _ ⟨z,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  let η := 1/(8*(M+1)*(indexErrorConstant M+1))
  have hF : 0 ≤ indexErrorConstant M := by unfold indexErrorConstant; positivity
  have hη : 0 < η := by positivity
  obtain ⟨r,htruncu⟩ := exists_radius_trunc_uniform hu hη
  obtain ⟨s,htruncv⟩ := exists_radius_trunc_uniform hv hη
  let R := max 1 (max r s)
  let a := fun z => Ell1.trunc (radiusFinset R) (u z)
  let b := fun z => Ell1.trunc (radiusFinset R) (v z)
  have ha : Continuous a := (Ell1.continuous_trunc _).comp hu
  have hb : Continuous b := (Ell1.continuous_trunc _).comp hv
  have haM (z) : ‖a z‖ ≤ M := (Ell1.norm_trunc_le _ _).trans (huM z)
  have hbM (z) : ‖b z‖ ≤ M := (Ell1.norm_trunc_le _ _).trans (hvM z)
  have haη (z) : ‖a z-u z‖ ≤ η := by
    rw [norm_sub_rev]
    exact (htruncu R ((le_max_left _ _).trans (le_max_right _ _)) z).le
  have hbη (z) : ‖b z-v z‖ ≤ η := by
    rw [norm_sub_rev]
    exact (htruncv R ((le_max_right _ _).trans (le_max_right _ _)) z).le
  have ha₀ : a 0=mixedMonomial p₀ q₀ := by
    dsimp [a]
    rw [h₀,trunc_eq_of_radius (radius_mono_approx (radius_mixedMonomial p₀ q₀) (le_max_left _ _))]
  have hv₀ : v 0=mixedMonomial q₀ p₀ := by
    dsimp [v]
    rw [h₀,sharpLaurent_mixed p₀ q₀ J hJ hJJ hpJ hqJ]
  have hb₀ : b 0=mixedMonomial q₀ p₀ := by
    dsimp [b]
    rw [hv₀,trunc_eq_of_radius (radius_mono_approx (radius_mixedMonomial q₀ p₀) (le_max_left _ _))]
  have ha₁ : a 1=1 := by
    dsimp [a]
    rw [h₁,trunc_eq_of_radius (radius_mono_approx (radius_one (A := A)) (Nat.zero_le _))]
  have hv₁ : v 1=1 := by dsimp [v]; rw [h₁,sharpLaurent_one J hJJ]
  have hb₁ : b 1=1 := by
    dsimp [b]
    rw [hv₁,trunc_eq_of_radius (radius_mono_approx (radius_one (A := A)) (Nat.zero_le _))]
  have hAdj₀ (z) : b z=sharpLaurent J (a z) := trunc_sharpLaurent J R (u z)
  have hAdj (z : I) (k : ℤ) : star (coeff (a z) (-k))*J=J*coeff (b z) k := by
    rw [hAdj₀,sharpLaurent_coeff]
    calc
      _ = (J*J)*star (coeff (a z) (-k))*J := by rw [hJJ,one_mul]
      _ = _ := by noncomm_ring
  have hAdj' (z : I) (k : ℤ) : star (coeff (b z) (-k))*J=J*coeff (a z) k := by
    have h := hAdj z (-k)
    rw [neg_neg] at h
    rw [show coeff (b z) (-k)=J*star (coeff (a z) k)*J by rw [hAdj₀,sharpLaurent_coeff,neg_neg],
      star_mul,star_mul,star_star,hJ]
    calc
      _ = J*coeff (a z) k*(J*J) := by noncomm_ring
      _ = _ := by rw [hJJ,mul_one]
  let ε := 2*M*η
  have hε : 0 ≤ ε := by positivity
  have hsmall : 4*(ε*indexErrorConstant M)^2<1 := by
    have hF' : 0 ≤ ε*indexErrorConstant M := by positivity
    have hle : ε*indexErrorConstant M ≤ 1/4 := by
      dsimp [ε,η]
      have hd : 0 < 8*(M+1)*(indexErrorConstant M+1) := by positivity
      field_simp [hd.ne']
      nlinarith [mul_nonneg hM hF]
    nlinarith [mul_nonneg hF' hF']
  have hab (z) : ‖a z*b z-1‖ ≤ ε := by
    rw [← hR z,show a z*b z-u z*v z=(a z-u z)*b z+u z*(b z-v z) by noncomm_ring]
    calc
      _ ≤ ‖(a z-u z)*b z‖+‖u z*(b z-v z)‖ := norm_add_le _ _
      _ ≤ ‖a z-u z‖*‖b z‖+‖u z‖*‖b z-v z‖ := by gcongr <;> exact norm_mul_le _ _
      _ ≤ η*M+M*η := add_le_add
        (mul_le_mul (haη z) (hbM z) (norm_nonneg _) hη.le)
        (mul_le_mul (huM z) (hbη z) (norm_nonneg _) hM)
      _ = ε := by unfold ε; ring
  have hba (z) : ‖b z*a z-1‖ ≤ ε := by
    rw [← hL z,show b z*a z-v z*u z=(b z-v z)*a z+v z*(a z-u z) by noncomm_ring]
    calc
      _ ≤ ‖(b z-v z)*a z‖+‖v z*(a z-u z)‖ := norm_add_le _ _
      _ ≤ ‖b z-v z‖*‖a z‖+‖v z‖*‖a z-u z‖ := by gcongr <;> exact norm_mul_le _ _
      _ ≤ η*M+M*η := add_le_add
        (mul_le_mul (hbη z) (haM z) (norm_nonneg _) hη.le)
        (mul_le_mul (hvM z) (haη z) (norm_nonneg _) hM)
      _ = ε := by unfold ε; ring
  exact mixed_witt_eq_of_laurent_homotopy (m := 4*R+1) (by omega) a b ha hb
    (by omega) (fun z => radius_trunc R (u z)) (fun z => radius_trunc R (v z))
    hM hOne hε haM hbM hab hba hsmall p₀ q₀ J hp hq₀ hpq hqp hJ hJJ hpJ hqJ hAdj hAdj' ha₀ hb₀ ha₁ hb₁

theorem witt_eq_mixed_of_approximate_unitary_path (J p₀ q₀ : A) (hJ : star J=J) (hJJ : J*J=1)
    (hp : p₀*p₀=p₀) (hq₀ : q₀*q₀=q₀) (hpq : p₀*q₀=0) (hqp : q₀*p₀=0)
    (hpJ : star p₀*J=J*p₀) (hqJ : star q₀*J=J*q₀)
    (q : I → Laurent A) (hq : Continuous q)
    (r : ℕ) (hr : ∀ z, radius (q z) r)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ<1)
    (hL : ∀ z, ‖evalLaurent (1-q z*sharpLaurent J (q z))‖ ≤ δ)
    (hR : ∀ z, ‖evalLaurent (1-sharpLaurent J (q z)*q z)‖ ≤ δ)
    (h₀ : q 0=mixedMonomial p₀ q₀) (h₁ : q 1=1) :
    Witt.ofData (oneDimForm p₀ J hp hJ hJJ hpJ)=Witt.ofData (oneDimForm q₀ J hq₀ hJ hJJ hqJ) := by
  let u := fun z => polarLaurent J (q z)
  have hu := continuous_polarLaurent hq J hr hδ hδ' hR
  have huL (z) : sharpLaurent J (u z)*u z=1 := by
    obtain ⟨hs,hg⟩ := quarterDefect_summable hδ hδ' (hr z) (radius_sharpLaurent J (hr z)) (hR z)
    exact polarLaurent_unitary J hJ hJJ (q z) hs hg
  have huR (z) : u z*sharpLaurent J (u z)=1 := by
    obtain ⟨hs,_⟩ := quarterDefect_summable hδ hδ' (hr z) (radius_sharpLaurent J (hr z)) (hR z)
    obtain ⟨hs',hg'⟩ := quarterDefect_summable hδ hδ' (radius_sharpLaurent J (hr z)) (hr z) (hL z)
    exact polarLaurent_unitary' J hJ hJJ (q z) hs hs' hg'
  have hu₀ : u 0=mixedMonomial p₀ q₀ := by
    dsimp [u]
    rw [h₀,polarLaurent_of_unitary]
    rw [sharpLaurent_mixed p₀ q₀ J hJ hJJ hpJ hqJ]
    exact mixedMonomial_mul_inverse q₀ p₀ hq₀ hp hqp hpq
  have hu₁ : u 1=1 := by
    dsimp [u]
    rw [h₁]
    exact polarLaurent_of_unitary J 1 (by rw [sharpLaurent_one J hJJ,mul_one])
  exact witt_eq_mixed_of_unitaryLaurent_path J p₀ q₀ hJ hJJ hp hq₀ hpq hqp hpJ hqJ u hu huL huR hu₀ hu₁

theorem witt_eq_mixed_of_continuous_unitary_path (J p₀ q₀ : A)
    (hJ : star J=J) (hJJ : J*J=1) (hp : p₀*p₀=p₀) (hq₀ : q₀*q₀=q₀) (hpq : p₀*q₀=0) (hqp : q₀*p₀=0)
    (hpJ : star p₀*J=J*p₀) (hqJ : star q₀*J=J*q₀)
    (f : I → C(LoopCircle,A)) (hf : Continuous f)
    (hL : ∀ z t, (J*star (f z t)*J)*f z t=1)
    (hR : ∀ z t, f z t*(J*star (f z t)*J)=1)
    (h₀ : f 0=evalLaurent (mixedMonomial p₀ q₀)) (h₁ : f 1=1) :
    Witt.ofData (oneDimForm p₀ J hp hJ hJJ hpJ)=Witt.ofData (oneDimForm q₀ J hq₀ hJ hJJ hqJ) := by
  obtain ⟨N₀,hN₀⟩ := (isCompact_range hf).isBounded.exists_norm_le
  let N := max 0 N₀
  have hN : 0 ≤ N := le_max_left _ _
  have hfN (z : I) : ‖f z‖ ≤ N := (hN₀ _ ⟨z,rfl⟩).trans (le_max_right _ _)
  let C := ‖sharpCLM J‖
  have hC : 0 ≤ C := norm_nonneg _
  let η := 1/(2*(C*(2*N+1)+1))
  have hη : 0 < η := by positivity
  have hη₁ : η ≤ 1 := by
    dsimp [η]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hC hN]
  have hηδ : C*(2*N+1)*η ≤ 1/2 := by
    dsimp [η]
    have hd : 0 < 2*(C*(2*N+1)+1) := by positivity
    field_simp [hd.ne']
    linarith
  let F : I × Unit → C(LoopCircle,A) := f ∘ Prod.fst
  obtain ⟨r,q,hq,hr,ha,hqEnd₀,hq₁,_⟩ := exists_relative_laurentApprox
    (f := F) (hf.comp continuous_fst)
    (a₀ := fun _ => mixedMonomial p₀ q₀) (a₁ := fun _ => 1)
    continuous_const continuous_const 1
    (fun _ => radius_mixedMonomial p₀ q₀)
    (fun _ => radius_mono_approx (radius_one (A := A)) (by norm_num))
    (fun _ => h₀) (fun _ => h₁.trans evalLaurent_one.symm) hη
  let a := fun z : I => q (z,())
  have hqa : Continuous a := hq.comp (continuous_id.prodMk continuous_const)
  have hqa₀ : a 0=mixedMonomial p₀ q₀ := hqEnd₀ ()
  have hqa₁ : a 1=1 := hq₁ ()
  have hdef (z : I) (t : LoopCircle) :
      ‖1-evalLaurent (a z) t*sharpCLM J (evalLaurent (a z) t)‖ ≤ 1/2 ∧
      ‖1-sharpCLM J (evalLaurent (a z) t)*evalLaurent (a z) t‖ ≤ 1/2 := by
    have hx : ‖evalLaurent (a z) t-f z t‖ ≤ η :=
      (ContinuousMap.norm_coe_le_norm (evalLaurent (a z)-f z) t).trans (ha (z,())).le
    have hy : ‖f z t‖ ≤ N := (ContinuousMap.norm_coe_le_norm _ _).trans (hfN z)
    obtain ⟨h₁',h₂'⟩ := sharp_defects_of_close J (evalLaurent (a z) t) (f z t)
      hN hη.le hη₁ hC (fun x => (sharpCLM J).le_opNorm x) hy hx (hL z t) (hR z t)
    exact ⟨h₁'.trans hηδ,h₂'.trans hηδ⟩
  have hL' (z : I) : ‖evalLaurent (1-a z*sharpLaurent J (a z))‖ ≤ 1/2 := by
    apply (ContinuousMap.norm_le _ (by norm_num)).2
    intro t
    rw [evalLaurent_sub,evalLaurent_one,evalLaurent_mul,ContinuousMap.sub_apply,
      ContinuousMap.mul_apply,ContinuousMap.one_apply,evalLaurent_sharp,← sharpCLM_apply]
    exact (hdef z t).1
  have hR' (z : I) : ‖evalLaurent (1-sharpLaurent J (a z)*a z)‖ ≤ 1/2 := by
    apply (ContinuousMap.norm_le _ (by norm_num)).2
    intro t
    rw [evalLaurent_sub,evalLaurent_one,evalLaurent_mul,ContinuousMap.sub_apply,
      ContinuousMap.mul_apply,ContinuousMap.one_apply,evalLaurent_sharp,← sharpCLM_apply]
    exact (hdef z t).2
  exact witt_eq_mixed_of_approximate_unitary_path J p₀ q₀ hJ hJJ hp hq₀ hpq hqp hpJ hqJ a hqa r
    (fun z => hr (z,())) (by norm_num) (by norm_num) hL' hR' hqa₀ hqa₁

end MixedAdjoint


end Novikov.BottIndex
