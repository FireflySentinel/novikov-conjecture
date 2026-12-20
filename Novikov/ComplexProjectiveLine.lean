module

public import Novikov.UniversalChern

@[expose] public section

noncomputable section

namespace Novikov

open scoped ComplexConjugate Matrix
open Set

def UnitComplexVector (n : ℕ) := {v : Fin n → ℂ // ∑ i,Complex.normSq (v i)=1}

instance (n : ℕ) : TopologicalSpace (UnitComplexVector n) := inferInstanceAs (TopologicalSpace {v : Fin n → ℂ // ∑ i,Complex.normSq (v i)=1})

def unitComplexVectorPhase {n : ℕ} (z : Circle) (v : UnitComplexVector n) : UnitComplexVector n :=
  ⟨fun i => (z:ℂ)*v.val i,by simp [Complex.normSq_mul,v.property]⟩

theorem unitComplexVectorPhase_continuous (n : ℕ) : Continuous (fun a : Circle × UnitComplexVector n => unitComplexVectorPhase a.1 a.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_subtype_val.comp continuous_fst).mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

theorem unitComplexVectorPhase_one {n : ℕ} (v : UnitComplexVector n) : unitComplexVectorPhase 1 v=v := by
  apply Subtype.ext
  ext i
  simp [unitComplexVectorPhase]

theorem unitComplexVectorPhase_mul {n : ℕ} (z w : Circle) (v : UnitComplexVector n) :
    unitComplexVectorPhase (z*w) v=unitComplexVectorPhase z (unitComplexVectorPhase w v) := by
  apply Subtype.ext
  ext i
  simp [unitComplexVectorPhase,mul_assoc]

def complexLineProjectionMatrix {n : ℕ} (v : UnitComplexVector n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => v.val i * conj (v.val j)

theorem complexLineProjectionMatrix_continuous (n : ℕ) : Continuous (complexLineProjectionMatrix (n:=n)) := by
  apply continuous_matrix
  intro i j
  exact ((continuous_apply i).comp continuous_subtype_val).mul
    (Complex.continuous_conj.comp ((continuous_apply j).comp continuous_subtype_val))

theorem complexLineProjectionMatrix_hermitian {n : ℕ} (v : UnitComplexVector n) :
    (complexLineProjectionMatrix v)ᴴ=complexLineProjectionMatrix v := by
  ext i j
  simp [complexLineProjectionMatrix,mul_comm]

theorem complexLineProjectionMatrix_idempotent {n : ℕ} (v : UnitComplexVector n) :
    complexLineProjectionMatrix v*complexLineProjectionMatrix v=complexLineProjectionMatrix v := by
  ext i j
  change (∑ k, (v.val i*conj (v.val k))*(v.val k*conj (v.val j)))=v.val i*conj (v.val j)
  have he (k : Fin n) : (v.val i*conj (v.val k))*(v.val k*conj (v.val j))=
      (v.val i*conj (v.val j))*(Complex.normSq (v.val k):ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  simp_rw [he,←Finset.mul_sum]
  rw [←Complex.ofReal_sum,v.property,Complex.ofReal_one,mul_one]

theorem complexLineProjectionMatrix_phase {n : ℕ} (v : UnitComplexVector n) (z : Circle) :
    complexLineProjectionMatrix (unitComplexVectorPhase z v)=complexLineProjectionMatrix v := by
  ext i j
  change (z:ℂ)*v.val i*conj ((z:ℂ)*v.val j)=v.val i*conj (v.val j)
  have h : (z:ℂ)*conj (z:ℂ)=1 := by
    rw [←Circle.coe_inv_eq_conj]
    exact congrArg Circle.coeHom (mul_inv_cancel z)
  rw [map_mul]
  calc
    _ = (v.val i*conj (v.val j))*((z:ℂ)*conj (z:ℂ)) := by ring
    _ = _ := by rw [h,mul_one]

theorem unitComplexVector_nonzero {n : ℕ} (v : UnitComplexVector n) : ∃ i, v.val i≠0 := by
  by_contra h
  push Not at h
  have hv := v.property
  simp [h] at hv

theorem complexLineProjectionMatrix_diag {n : ℕ} (v : UnitComplexVector n) (i : Fin n) :
    complexLineProjectionMatrix v i i=(Complex.normSq (v.val i):ℂ) := by
  change v.val i*conj (v.val i)=(Complex.normSq (v.val i):ℂ)
  rw [Complex.normSq_eq_conj_mul_self,mul_comm]

theorem complexLineProjectionMatrix_eq_iff {n : ℕ} (v w : UnitComplexVector n) :
    complexLineProjectionMatrix v=complexLineProjectionMatrix w ↔ ∃! z : Circle, unitComplexVectorPhase z v=w := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := unitComplexVector_nonzero v
    have hn : Complex.normSq (v.val j)=Complex.normSq (w.val j) := by
      apply Complex.ofReal_injective
      rw [←complexLineProjectionMatrix_diag,←complexLineProjectionMatrix_diag,h]
    have hw : w.val j≠0 := by
      intro hz
      rw [hz,Complex.normSq_zero,Complex.normSq_eq_zero] at hn
      exact hj hn
    have hn' : ‖v.val j‖=‖w.val j‖ := by
      rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hn
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn
    let z : Circle := ⟨w.val j/v.val j,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div,←hn',div_self (norm_ne_zero_iff.mpr hj)])⟩
    refine ⟨z,?_,?_⟩
    · apply Subtype.ext
      funext i
      change w.val j/v.val j*v.val i=w.val i
      have he := congrArg (fun P : Matrix (Fin n) (Fin n) ℂ => P i j) h
      change v.val i*conj (v.val j)=w.val i*conj (w.val j) at he
      have hnorm : v.val j*conj (v.val j)=w.val j*conj (w.val j) := by
        exact (complexLineProjectionMatrix_diag v j).trans ((congrArg Complex.ofReal hn).trans (complexLineProjectionMatrix_diag w j).symm)
      have hc : conj (v.val j)≠0 := (map_ne_zero (starRingEnd ℂ)).mpr hj
      have hcross : w.val j*v.val i=w.val i*v.val j := by
        apply mul_right_cancel₀ hc
        calc
          (w.val j*v.val i)*conj (v.val j)=w.val j*(v.val i*conj (v.val j)) := by ring
          _=w.val j*(w.val i*conj (w.val j)) := by rw [he]
          _=w.val i*(w.val j*conj (w.val j)) := by ring
          _=w.val i*(v.val j*conj (v.val j)) := by rw [←hnorm]
          _=(w.val i*v.val j)*conj (v.val j) := by ring
      apply mul_right_cancel₀ hj
      calc
        (w.val j/v.val j*v.val i)*v.val j=(w.val j/v.val j*v.val j)*v.val i := by ring
        _=w.val j*v.val i := by rw [div_mul_cancel₀ _ hj]
        _=w.val i*v.val j := hcross
    · intro a ha
      apply Circle.ext
      have he := congrFun (congrArg Subtype.val ha) j
      change (a:ℂ)*v.val j=w.val j at he
      exact ((eq_div_iff hj).mpr he)
  · rintro ⟨z,rfl,_⟩
    exact (complexLineProjectionMatrix_phase v z).symm

theorem unitComplexVector_isCompact (n : ℕ) : IsCompact {v : Fin n→ℂ | ∑ i,Complex.normSq (v i)=1} := by
  apply (isCompact_univ_pi (fun _ : Fin n => isCompact_closedBall (0:ℂ) 1)).of_isClosed_subset
  · apply isClosed_eq
    · exact continuous_finsetSum _ (fun i _ => Complex.continuous_normSq.comp (continuous_apply i))
    · exact continuous_const
  · intro v hv i _
    rw [Metric.mem_closedBall,dist_zero_right]
    have hs : Complex.normSq (v i)≤∑ j,Complex.normSq (v j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    change (∑ j,Complex.normSq (v j))=1 at hv
    rw [hv,Complex.normSq_eq_norm_sq] at hs
    nlinarith [norm_nonneg (v i)]

instance (n : ℕ) : CompactSpace (UnitComplexVector n) :=
  isCompact_iff_compactSpace.mp (unitComplexVector_isCompact n)

abbrev ComplexProjectiveSpace (n : ℕ) := ↥(Set.range (complexLineProjectionMatrix (n:=n)))

def complexProjectiveProjection (n : ℕ) : UnitComplexVector n → ComplexProjectiveSpace n :=
  fun v => ⟨complexLineProjectionMatrix v,mem_range_self v⟩

theorem complexProjectiveProjection_continuous (n : ℕ) : Continuous (complexProjectiveProjection n) :=
  (complexLineProjectionMatrix_continuous n).subtype_mk _

theorem complexProjectiveProjection_surjective (n : ℕ) : Function.Surjective (complexProjectiveProjection n) :=
  fun p => by obtain ⟨v,hv⟩ := p.property; exact ⟨v,Subtype.ext hv⟩

instance (n : ℕ) : CompactSpace (ComplexProjectiveSpace n) :=
  isCompact_iff_compactSpace.mp (isCompact_range (complexLineProjectionMatrix_continuous n))

theorem complexProjectiveProjection_phase {n : ℕ} (z : Circle) (v : UnitComplexVector n) :
    complexProjectiveProjection n (unitComplexVectorPhase z v)=complexProjectiveProjection n v :=
  Subtype.ext (complexLineProjectionMatrix_phase v z)

theorem complexProjectiveProjection_fibers {n : ℕ} (v w : UnitComplexVector n) :
    complexProjectiveProjection n v=complexProjectiveProjection n w ↔ ∃! z : Circle, unitComplexVectorPhase z v=w :=
  Subtype.ext_iff.trans (complexLineProjectionMatrix_eq_iff v w)

def complexProjectiveChartDomain (n : ℕ) (j : Fin n) : Set (ComplexProjectiveSpace n) :=
  {p | 0 < (p.val j j).re}

theorem complexProjectiveChartDomain_open (n : ℕ) (j : Fin n) : IsOpen (complexProjectiveChartDomain n j) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp ((continuous_apply j).comp ((continuous_apply j).comp continuous_subtype_val)))

theorem complexProjectiveChartDomain_cover (n : ℕ) (p : ComplexProjectiveSpace n) : ∃ j, p∈complexProjectiveChartDomain n j := by
  obtain ⟨v,hv⟩ := p.property
  obtain ⟨j,hj⟩ := unitComplexVector_nonzero v
  refine ⟨j,?_⟩
  change 0<(p.val j j).re
  rw [←hv,complexLineProjectionMatrix_diag,Complex.ofReal_re]
  exact Complex.normSq_pos.mpr hj

def complexProjectiveChartLiftValues {n : ℕ} (j : Fin n) (p : complexProjectiveChartDomain n j) : Fin n→ℂ :=
  fun i => p.val.val i j / (Real.sqrt (p.val.val j j).re:ℂ)

theorem complexProjectiveChartLiftValues_phase {n : ℕ} (j : Fin n) (p : complexProjectiveChartDomain n j)
    (v : UnitComplexVector n) (hv : complexProjectiveProjection n v=p.val) :
    ∃ z : Circle, complexProjectiveChartLiftValues j p=(unitComplexVectorPhase z v).val := by
  have he : complexLineProjectionMatrix v=p.val.val := congrArg Subtype.val hv
  have hj : 0<Complex.normSq (v.val j) := by
    have hp := p.property
    change 0<(p.val.val j j).re at hp
    rw [←he,complexLineProjectionMatrix_diag,Complex.ofReal_re] at hp
    exact hp
  have hnorm : 0<‖v.val j‖ := by
    rw [Complex.normSq_eq_norm_sq] at hj
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (by intro h; rw [h] at hj; norm_num at hj))
  let z : Circle := ⟨conj (v.val j)/(‖v.val j‖:ℂ),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hnorm,div_self hnorm.ne'])⟩
  refine ⟨z,?_⟩
  funext i
  change p.val.val i j/(Real.sqrt (p.val.val j j).re:ℂ)=conj (v.val j)/(‖v.val j‖:ℂ)*v.val i
  rw [←he,complexLineProjectionMatrix_diag,Complex.ofReal_re,Complex.normSq_eq_norm_sq,Real.sqrt_sq_eq_abs,abs_of_pos hnorm]
  change v.val i*conj (v.val j)/(‖v.val j‖:ℂ)=conj (v.val j)/(‖v.val j‖:ℂ)*v.val i
  ring

def complexProjectiveChartLift {n : ℕ} (j : Fin n) (p : complexProjectiveChartDomain n j) : UnitComplexVector n :=
  ⟨complexProjectiveChartLiftValues j p,by
    obtain ⟨v,hv⟩ := complexProjectiveProjection_surjective n p.val
    obtain ⟨z,hz⟩ := complexProjectiveChartLiftValues_phase j p v hv
    rw [hz]
    exact (unitComplexVectorPhase z v).property⟩

theorem complexProjectiveChartLift_section {n : ℕ} (j : Fin n) (p : complexProjectiveChartDomain n j) :
    complexProjectiveProjection n (complexProjectiveChartLift j p)=p.val := by
  obtain ⟨v,hv⟩ := complexProjectiveProjection_surjective n p.val
  obtain ⟨z,hz⟩ := complexProjectiveChartLiftValues_phase j p v hv
  have h : complexProjectiveChartLift j p=unitComplexVectorPhase z v := Subtype.ext hz
  rw [h,complexProjectiveProjection_phase,hv]

theorem complexProjectiveChartLift_continuous {n : ℕ} (j : Fin n) : Continuous (complexProjectiveChartLift j) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hc : Continuous (fun p : complexProjectiveChartDomain n j => p.val.val) :=
    (continuous_subtype_val : Continuous (fun p : ComplexProjectiveSpace n => p.val)).comp
      (continuous_subtype_val : Continuous (fun p : complexProjectiveChartDomain n j => p.val))
  have h (k l : Fin n) : Continuous (fun p : complexProjectiveChartDomain n j => p.val.val k l) :=
    (continuous_apply l).comp ((continuous_apply k).comp hc)
  exact (h i j).div (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (Complex.continuous_re.comp (h j j))))
    (fun p => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr p.property).ne')

theorem complexProjectiveChartLift_coordinate {n : ℕ} (j : Fin n) (p : complexProjectiveChartDomain n j) :
    (complexProjectiveChartLift j p).val j=(Real.sqrt (p.val.val j j).re:ℂ) := by
  have h : p.val.val j j=((p.val.val j j).re:ℂ) := by
    obtain ⟨v,hv⟩ := p.val.property
    rw [←hv,complexLineProjectionMatrix_diag,Complex.ofReal_re]
  change p.val.val j j/(Real.sqrt (p.val.val j j).re:ℂ)=(Real.sqrt (p.val.val j j).re:ℂ)
  have he : (p.val.val j j).re / Real.sqrt (p.val.val j j).re = Real.sqrt (p.val.val j j).re :=
    (div_eq_iff (Real.sqrt_pos.mpr p.property).ne').mpr (Real.mul_self_sqrt (le_of_lt p.property)).symm
  calc
    _ = ((p.val.val j j).re:ℂ)/(Real.sqrt (p.val.val j j).re:ℂ) := congrArg (fun z : ℂ => z/(Real.sqrt (p.val.val j j).re:ℂ)) h
    _ = _ := by rw [←Complex.ofReal_div,he]

abbrev ComplexProjectiveLocalTotal (n : ℕ) (j : Fin n) :=
  ↥{v : UnitComplexVector n | complexProjectiveProjection n v∈complexProjectiveChartDomain n j}

def complexProjectiveLocalBase {n : ℕ} (j : Fin n) (v : ComplexProjectiveLocalTotal n j) : complexProjectiveChartDomain n j :=
  ⟨complexProjectiveProjection n v.val,v.property⟩

theorem complexProjectiveLocalBase_continuous {n : ℕ} (j : Fin n) : Continuous (complexProjectiveLocalBase j) :=
  ((complexProjectiveProjection_continuous n).comp continuous_subtype_val).subtype_mk _

theorem complexProjectiveLocal_coordinate_nonzero {n : ℕ} (j : Fin n) (v : ComplexProjectiveLocalTotal n j) : v.val.val j≠0 := by
  have h := v.property
  change 0<(complexLineProjectionMatrix v.val j j).re at h
  rw [complexLineProjectionMatrix_diag,Complex.ofReal_re,Complex.normSq_pos] at h
  exact h

def complexProjectiveLocalPhase {n : ℕ} (j : Fin n) (v : ComplexProjectiveLocalTotal n j) : Circle :=
  ⟨v.val.val j/(‖v.val.val j‖:ℂ),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr (complexProjectiveLocal_coordinate_nonzero j v))])⟩

theorem complexProjectiveLocalPhase_continuous {n : ℕ} (j : Fin n) : Continuous (complexProjectiveLocalPhase j) := by
  have hc : Continuous (fun v : ComplexProjectiveLocalTotal n j => v.val.val j) :=
    (continuous_apply j).comp ((continuous_subtype_val : Continuous (fun v : UnitComplexVector n => v.val)).comp
      (continuous_subtype_val : Continuous (fun v : ComplexProjectiveLocalTotal n j => v.val)))
  exact (hc.div (Complex.continuous_ofReal.comp hc.norm) (fun v => Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (complexProjectiveLocal_coordinate_nonzero j v)))).subtype_mk _

theorem complexProjectiveLocal_restore {n : ℕ} (j : Fin n) (v : ComplexProjectiveLocalTotal n j) :
    unitComplexVectorPhase (complexProjectiveLocalPhase j v) (complexProjectiveChartLift j (complexProjectiveLocalBase j v))=v.val := by
  apply Subtype.ext
  funext i
  change v.val.val j/(‖v.val.val j‖:ℂ)*
    (complexLineProjectionMatrix v.val i j/(Real.sqrt (complexLineProjectionMatrix v.val j j).re:ℂ))=v.val.val i
  have hj : v.val.val j≠0 := complexProjectiveLocal_coordinate_nonzero j v
  rw [complexLineProjectionMatrix_diag,Complex.ofReal_re,Complex.normSq_eq_norm_sq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  change v.val.val j/(‖v.val.val j‖:ℂ)*(v.val.val i*conj (v.val.val j)/(‖v.val.val j‖:ℂ))=v.val.val i
  field_simp [norm_ne_zero_iff.mpr hj]
  have h : (v.val.val j)*conj (v.val.val j)=(‖v.val.val j‖:ℂ)^2 := by
    rw [←Complex.ofReal_pow,←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,mul_comm]
  calc
    _=v.val.val i*(v.val.val j*conj (v.val.val j)) := by ring
    _=_ := by rw [h]; ring

def complexProjectiveLocalFromCoordinates {n : ℕ} (j : Fin n) (a : complexProjectiveChartDomain n j × Circle) : ComplexProjectiveLocalTotal n j :=
  ⟨unitComplexVectorPhase a.2 (complexProjectiveChartLift j a.1),by
    change complexProjectiveProjection n (unitComplexVectorPhase a.2 (complexProjectiveChartLift j a.1))∈complexProjectiveChartDomain n j
    rw [complexProjectiveProjection_phase,complexProjectiveChartLift_section]
    exact a.1.property⟩

theorem complexProjectiveLocalFromCoordinates_base {n : ℕ} (j : Fin n) (a : complexProjectiveChartDomain n j × Circle) :
    complexProjectiveLocalBase j (complexProjectiveLocalFromCoordinates j a)=a.1 := by
  apply Subtype.ext
  change complexProjectiveProjection n (unitComplexVectorPhase a.2 (complexProjectiveChartLift j a.1))=a.1.val
  rw [complexProjectiveProjection_phase,complexProjectiveChartLift_section]

theorem complexProjectiveLocalFromCoordinates_phase {n : ℕ} (j : Fin n) (a : complexProjectiveChartDomain n j × Circle) :
    complexProjectiveLocalPhase j (complexProjectiveLocalFromCoordinates j a)=a.2 := by
  apply Circle.ext
  change (a.2:ℂ)*(complexProjectiveChartLift j a.1).val j /
    (‖(a.2:ℂ)*(complexProjectiveChartLift j a.1).val j‖:ℂ)=(a.2:ℂ)
  rw [complexProjectiveChartLift_coordinate,norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr a.1.property).ne')]

def complexProjectiveLocalTrivialization {n : ℕ} (j : Fin n) : ComplexProjectiveLocalTotal n j ≃ₜ complexProjectiveChartDomain n j × Circle where
  toFun v := (complexProjectiveLocalBase j v,complexProjectiveLocalPhase j v)
  invFun := complexProjectiveLocalFromCoordinates j
  left_inv v := Subtype.ext (complexProjectiveLocal_restore j v)
  right_inv a := Prod.ext (complexProjectiveLocalFromCoordinates_base j a) (complexProjectiveLocalFromCoordinates_phase j a)
  continuous_toFun := (complexProjectiveLocalBase_continuous j).prodMk (complexProjectiveLocalPhase_continuous j)
  continuous_invFun := ((unitComplexVectorPhase_continuous n).comp
    (continuous_snd.prodMk ((complexProjectiveChartLift_continuous j).comp continuous_fst))).subtype_mk _

theorem unitComplexVector_scalar_phase {n : ℕ} (v w : UnitComplexVector n) (a : ℂ)
    (h : ∀ i, w.val i=a*v.val i) : ∃ z : Circle, unitComplexVectorPhase z v=w := by
  have hn := w.property
  simp_rw [h,Complex.normSq_mul,←Finset.mul_sum,v.property,mul_one] at hn
  refine ⟨⟨a,mem_sphere_zero_iff_norm.mpr ?_⟩,?_⟩
  · rw [Complex.normSq_eq_norm_sq] at hn
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hn.trans (one_pow 2).symm)
  · apply Subtype.ext
    funext i
    exact (h i).symm

def complexProjectiveAffineRadius {n : ℕ} (z : Fin n→ℂ) : ℝ := Real.sqrt (1+∑ i,Complex.normSq (z i))

theorem complexProjectiveAffineRadius_pos {n : ℕ} (z : Fin n→ℂ) : 0<complexProjectiveAffineRadius z :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (z i))))

theorem complexProjectiveAffineRadius_continuous (n : ℕ) : Continuous (complexProjectiveAffineRadius (n:=n)) :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)))

def complexProjectiveAffineRawVector {n : ℕ} (j : Fin (n+1)) (z : Fin n→ℂ) : Fin (n+1)→ℂ :=
  Fin.insertNth (α:=fun _=>ℂ) j 1 z

theorem complexProjectiveAffineRawVector_same {n : ℕ} (j : Fin (n+1)) (z : Fin n→ℂ) :
    complexProjectiveAffineRawVector j z j=1 := Fin.insertNth_apply_same _ _ _

theorem complexProjectiveAffineRawVector_other {n : ℕ} (j : Fin (n+1)) (z : Fin n→ℂ) (i : Fin n) :
    complexProjectiveAffineRawVector j z (j.succAbove i)=z i := Fin.insertNth_apply_succAbove _ _ _ _

def complexProjectiveAffineUnitVector {n : ℕ} (j : Fin (n+1)) (z : Fin n→ℂ) : UnitComplexVector (n+1) :=
  ⟨fun i => complexProjectiveAffineRawVector j z i/(complexProjectiveAffineRadius z:ℂ),by
    simp_rw [Complex.normSq_div,div_eq_mul_inv,←Finset.sum_mul]
    rw [Fin.sum_univ_succAbove _ j]
    simp only [complexProjectiveAffineRawVector_same,complexProjectiveAffineRawVector_other,Complex.normSq_one,Complex.normSq_ofReal,complexProjectiveAffineRadius]
    have h : 0<1+∑ i,Complex.normSq (z i) := lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (z i)))
    rw [Real.mul_self_sqrt h.le,mul_inv_cancel₀ h.ne']⟩

theorem complexProjectiveAffineUnitVector_continuous {n : ℕ} (j : Fin (n+1)) : Continuous (complexProjectiveAffineUnitVector j) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have h : Continuous (fun z : Fin n→ℂ => complexProjectiveAffineRawVector j z i) := by
    refine Fin.succAboveCases j ?_ (fun i => ?_) i
    · simpa only [complexProjectiveAffineRawVector_same] using (continuous_const : Continuous (fun _ : Fin n→ℂ => (1:ℂ)))
    · simpa only [complexProjectiveAffineRawVector_other] using (continuous_apply i : Continuous (fun z : Fin n→ℂ => z i))
  exact h.div (Complex.continuous_ofReal.comp (complexProjectiveAffineRadius_continuous n))
    (fun z => Complex.ofReal_ne_zero.mpr (complexProjectiveAffineRadius_pos z).ne')

def complexProjectiveAffineCoordinates {n : ℕ} (j : Fin (n+1)) (p : complexProjectiveChartDomain (n+1) j) : Fin n→ℂ :=
  fun i => p.val.val (j.succAbove i) j/p.val.val j j

theorem complexProjectiveAffineCoordinates_eq {n : ℕ} (j : Fin (n+1)) (p : complexProjectiveChartDomain (n+1) j)
    (v : UnitComplexVector (n+1)) (hv : complexProjectiveProjection (n+1) v=p.val) (i : Fin n) :
    complexProjectiveAffineCoordinates j p i=v.val (j.succAbove i)/v.val j := by
  have he : complexLineProjectionMatrix v=p.val.val := congrArg Subtype.val hv
  have hj : v.val j≠0 := by
    have hp := p.property
    change 0<(p.val.val j j).re at hp
    rw [←he,complexLineProjectionMatrix_diag,Complex.ofReal_re,Complex.normSq_pos] at hp
    exact hp
  change p.val.val (j.succAbove i) j/p.val.val j j=v.val (j.succAbove i)/v.val j
  rw [←he]
  change (v.val (j.succAbove i)*conj (v.val j))/(v.val j*conj (v.val j))=v.val (j.succAbove i)/v.val j
  rw [mul_div_mul_right _ _ ((map_ne_zero (starRingEnd ℂ)).mpr hj)]

theorem complexProjectiveAffineCoordinates_continuous {n : ℕ} (j : Fin (n+1)) : Continuous (complexProjectiveAffineCoordinates j) := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun p : complexProjectiveChartDomain (n+1) j => p.val.val) :=
    (continuous_subtype_val : Continuous (fun p : ComplexProjectiveSpace (n+1) => p.val)).comp
      (continuous_subtype_val : Continuous (fun p : complexProjectiveChartDomain (n+1) j => p.val))
  have h (k l : Fin (n+1)) : Continuous (fun p : complexProjectiveChartDomain (n+1) j => p.val.val k l) :=
    (continuous_apply l).comp ((continuous_apply k).comp hc)
  exact (h _ _).div (h j j) fun p hp => by
    have hh := p.property
    change 0<(p.val.val j j).re at hh
    rw [hp,Complex.zero_re] at hh
    exact lt_irrefl _ hh

def complexProjectiveAffineInverse {n : ℕ} (j : Fin (n+1)) (z : Fin n→ℂ) : complexProjectiveChartDomain (n+1) j :=
  ⟨complexProjectiveProjection (n+1) (complexProjectiveAffineUnitVector j z),by
    change 0<(complexLineProjectionMatrix (complexProjectiveAffineUnitVector j z) j j).re
    rw [complexLineProjectionMatrix_diag,Complex.ofReal_re,Complex.normSq_pos]
    change complexProjectiveAffineRawVector j z j/(complexProjectiveAffineRadius z:ℂ)≠0
    rw [complexProjectiveAffineRawVector_same]
    exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr (complexProjectiveAffineRadius_pos z).ne')⟩

theorem complexProjectiveAffineInverse_continuous {n : ℕ} (j : Fin (n+1)) : Continuous (complexProjectiveAffineInverse j) :=
  ((complexProjectiveProjection_continuous (n+1)).comp (complexProjectiveAffineUnitVector_continuous j)).subtype_mk _

theorem complexProjectiveAffineCoordinates_inverse {n : ℕ} (j : Fin (n+1)) (z : Fin n→ℂ) :
    complexProjectiveAffineCoordinates j (complexProjectiveAffineInverse j z)=z := by
  funext i
  rw [complexProjectiveAffineCoordinates_eq j _ (complexProjectiveAffineUnitVector j z) rfl i]
  change (complexProjectiveAffineRawVector j z (j.succAbove i)/(complexProjectiveAffineRadius z:ℂ))/
    (complexProjectiveAffineRawVector j z j/(complexProjectiveAffineRadius z:ℂ))=z i
  rw [complexProjectiveAffineRawVector_same,complexProjectiveAffineRawVector_other]
  field_simp [Complex.ofReal_ne_zero.mpr (complexProjectiveAffineRadius_pos z).ne']

theorem complexProjectiveAffineInverse_coordinates {n : ℕ} (j : Fin (n+1)) (p : complexProjectiveChartDomain (n+1) j) :
    complexProjectiveAffineInverse j (complexProjectiveAffineCoordinates j p)=p := by
  let z := complexProjectiveAffineCoordinates j p
  let v := complexProjectiveChartLift j p
  let w := complexProjectiveAffineUnitVector j z
  have hv : complexProjectiveProjection (n+1) v=p.val := complexProjectiveChartLift_section j p
  have hj : v.val j≠0 := by
    rw [show v.val j=(Real.sqrt (p.val.val j j).re:ℂ) from complexProjectiveChartLift_coordinate j p]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr p.property).ne'
  have hz : ∀ i, complexProjectiveAffineRawVector j z i=v.val i/v.val j := by
    refine Fin.succAboveCases j ?_ (fun i => ?_)
    · rw [complexProjectiveAffineRawVector_same,div_self hj]
    · rw [complexProjectiveAffineRawVector_other]
      exact complexProjectiveAffineCoordinates_eq j p v hv i
  have hw (i : Fin (n+1)) : w.val i=(1/v.val j/(complexProjectiveAffineRadius z:ℂ))*v.val i := by
    change complexProjectiveAffineRawVector j z i/(complexProjectiveAffineRadius z:ℂ)=_
    rw [hz]
    ring
  obtain ⟨a,ha⟩ := unitComplexVector_scalar_phase v w _ hw
  apply Subtype.ext
  change complexProjectiveProjection (n+1) w=p.val
  rw [←ha,complexProjectiveProjection_phase,hv]

def complexProjectiveAffineChart {n : ℕ} (j : Fin (n+1)) : complexProjectiveChartDomain (n+1) j ≃ₜ (Fin n→ℂ) where
  toFun := complexProjectiveAffineCoordinates j
  invFun := complexProjectiveAffineInverse j
  left_inv := complexProjectiveAffineInverse_coordinates j
  right_inv := complexProjectiveAffineCoordinates_inverse j
  continuous_toFun := complexProjectiveAffineCoordinates_continuous j
  continuous_invFun := complexProjectiveAffineInverse_continuous j

def complexProjectiveOpenChart {n : ℕ} (j : Fin (n+1)) : OpenPartialHomeomorph (ComplexProjectiveSpace (n+1)) (Fin n→ℂ) :=
  let U : TopologicalSpace.Opens (ComplexProjectiveSpace (n+1)) := ⟨complexProjectiveChartDomain (n+1) j,complexProjectiveChartDomain_open (n+1) j⟩
  (U.openPartialHomeomorphSubtypeCoe ⟨complexProjectiveAffineInverse j 0⟩).symm.transHomeomorph (complexProjectiveAffineChart j)

theorem complexProjectiveOpenChart_source {n : ℕ} (j : Fin (n+1)) :
    (complexProjectiveOpenChart j).source=complexProjectiveChartDomain (n+1) j := by
  let U : TopologicalSpace.Opens (ComplexProjectiveSpace (n+1)) := ⟨complexProjectiveChartDomain (n+1) j,complexProjectiveChartDomain_open (n+1) j⟩
  change (U.openPartialHomeomorphSubtypeCoe ⟨complexProjectiveAffineInverse j 0⟩).target=complexProjectiveChartDomain (n+1) j
  exact U.openPartialHomeomorphSubtypeCoe_target ⟨complexProjectiveAffineInverse j 0⟩

instance (n : ℕ) : ChartedSpace (Fin n→ℂ) (ComplexProjectiveSpace (n+1)) where
  atlas := Set.range complexProjectiveOpenChart
  chartAt p := complexProjectiveOpenChart (complexProjectiveChartDomain_cover (n+1) p).choose
  mem_chart_source p := by
    rw [complexProjectiveOpenChart_source]
    exact (complexProjectiveChartDomain_cover (n+1) p).choose_spec
  chart_mem_atlas p := mem_range_self _

def complexProjectiveHyperplaneVector {n : ℕ} (v : UnitComplexVector n) : UnitComplexVector (n+1) :=
  ⟨Fin.snoc v.val 0,by
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc,Fin.snoc_last,v.property]⟩

def complexProjectiveHyperplaneMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j => Fin.lastCases 0 (fun i => Fin.lastCases 0 (A i) j) i

theorem complexProjectiveHyperplaneMatrix_projection {n : ℕ} (v : UnitComplexVector n) :
    complexProjectiveHyperplaneMatrix (complexLineProjectionMatrix v)=complexLineProjectionMatrix (complexProjectiveHyperplaneVector v) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [complexProjectiveHyperplaneMatrix,complexProjectiveHyperplaneVector,complexLineProjectionMatrix]

def complexProjectiveHyperplaneInclusion (n : ℕ) (p : ComplexProjectiveSpace n) : ComplexProjectiveSpace (n+1) :=
  ⟨complexProjectiveHyperplaneMatrix p.val,by
    obtain ⟨v,hv⟩ := p.property
    exact ⟨complexProjectiveHyperplaneVector v,by rw [←hv,complexProjectiveHyperplaneMatrix_projection]⟩⟩

theorem complexProjectiveHyperplaneInclusion_continuous (n : ℕ) : Continuous (complexProjectiveHyperplaneInclusion n) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  cases i using Fin.lastCases with
  | last =>
    simpa [complexProjectiveHyperplaneMatrix] using (continuous_const : Continuous (fun _ : ComplexProjectiveSpace n => (0:ℂ)))
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      simpa [complexProjectiveHyperplaneMatrix] using (continuous_const : Continuous (fun _ : ComplexProjectiveSpace n => (0:ℂ)))
    | cast j =>
      have h : Continuous (fun p : ComplexProjectiveSpace n => p.val i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
      simpa [complexProjectiveHyperplaneMatrix] using h

theorem complexProjectiveHyperplaneInclusion_injective (n : ℕ) : Function.Injective (complexProjectiveHyperplaneInclusion n) := by
  intro p q h
  apply Subtype.ext
  ext i j
  simpa [complexProjectiveHyperplaneInclusion,complexProjectiveHyperplaneMatrix] using congrArg (fun p : ComplexProjectiveSpace (n+1) => p.val i.castSucc j.castSucc) h

def complexProjectiveHyperplane (n : ℕ) : Set (ComplexProjectiveSpace (n+1)) :=
  {p | (p.val (Fin.last n) (Fin.last n)).re=0}

theorem complexProjectiveHyperplane_closed (n : ℕ) : IsClosed (complexProjectiveHyperplane n) :=
  isClosed_eq (Complex.continuous_re.comp ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val))) continuous_const

theorem complexProjectiveHyperplaneInclusion_mem (n : ℕ) (p : ComplexProjectiveSpace n) :
    complexProjectiveHyperplaneInclusion n p∈complexProjectiveHyperplane n := by
  change ((complexProjectiveHyperplaneMatrix p.val) (Fin.last n) (Fin.last n)).re=0
  simp [complexProjectiveHyperplaneMatrix]

theorem complexProjectiveHyperplaneInclusion_range (n : ℕ) : Set.range (complexProjectiveHyperplaneInclusion n)=complexProjectiveHyperplane n := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact complexProjectiveHyperplaneInclusion_mem n q
  · intro hp
    obtain ⟨v,hv⟩ := p.property
    have h : v.val (Fin.last n)=0 := by
      change (p.val (Fin.last n) (Fin.last n)).re=0 at hp
      rw [←hv,complexLineProjectionMatrix_diag,Complex.ofReal_re,Complex.normSq_eq_zero] at hp
      exact hp
    let w : UnitComplexVector n := ⟨Fin.init v.val,by
      have he := v.property
      rw [Fin.sum_univ_castSucc,h,Complex.normSq_zero,add_zero] at he
      exact he⟩
    have hw : complexProjectiveHyperplaneVector w=v := by
      apply Subtype.ext
      change Fin.snoc (Fin.init v.val) 0=v.val
      exact (congrArg (Fin.snoc (Fin.init v.val)) h.symm).trans (Fin.snoc_init_self v.val)
    refine ⟨complexProjectiveProjection n w,Subtype.ext ?_⟩
    change complexProjectiveHyperplaneMatrix (complexLineProjectionMatrix w)=p.val
    rw [complexProjectiveHyperplaneMatrix_projection,hw,hv]

theorem complexProjectiveHyperplane_complement (n : ℕ) : (complexProjectiveHyperplane n)ᶜ=complexProjectiveChartDomain (n+1) (Fin.last n) := by
  ext p
  obtain ⟨v,hv⟩ := p.property
  change ¬(p.val (Fin.last n) (Fin.last n)).re=0 ↔ 0<(p.val (Fin.last n) (Fin.last n)).re
  rw [←hv,complexLineProjectionMatrix_diag,Complex.ofReal_re]
  exact ne_comm.trans ((Complex.normSq_nonneg _).lt_iff_ne).symm

def complexProjectiveHyperplaneHomeomorph (n : ℕ) : ComplexProjectiveSpace n ≃ₜ complexProjectiveHyperplane n :=
  (Homeomorph.Set.univ _).symm.trans
    ((((complexProjectiveHyperplaneInclusion_continuous n).isClosedEmbedding
        (complexProjectiveHyperplaneInclusion_injective n)).isEmbedding.homeomorphImage Set.univ).trans
      (Homeomorph.setCongr (Set.image_univ.trans (complexProjectiveHyperplaneInclusion_range n))))

def complexProjectiveHyperplaneNeighborhood (n : ℕ) : Set (ComplexProjectiveSpace (n+1)) :=
  {p | (p.val (Fin.last n) (Fin.last n)).re < 1}

theorem complexProjectiveHyperplaneNeighborhood_open (n : ℕ) : IsOpen (complexProjectiveHyperplaneNeighborhood n) :=
  isOpen_lt (Complex.continuous_re.comp ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val))) continuous_const

theorem complexProjectiveHyperplane_subset_neighborhood (n : ℕ) : complexProjectiveHyperplane n⊆complexProjectiveHyperplaneNeighborhood n := by
  intro p hp
  change (p.val (Fin.last n) (Fin.last n)).re=0 at hp
  change (p.val (Fin.last n) (Fin.last n)).re<1
  rw [hp]
  exact zero_lt_one

def complexProjectiveHyperplaneScaleFactor (n : ℕ) (t : ℝ) (p : complexProjectiveHyperplaneNeighborhood n) : ℝ :=
  1-(p.val.val (Fin.last n) (Fin.last n)).re+t^2*(p.val.val (Fin.last n) (Fin.last n)).re

theorem complexProjectiveDiagonal_nonneg {n : ℕ} (p : ComplexProjectiveSpace n) (i : Fin n) : 0≤(p.val i i).re := by
  obtain ⟨v,hv⟩ := p.property
  rw [←hv,complexLineProjectionMatrix_diag,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem complexProjectiveHyperplaneScaleFactor_pos (n : ℕ) (t : ℝ) (p : complexProjectiveHyperplaneNeighborhood n) :
    0<complexProjectiveHyperplaneScaleFactor n t p :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr p.property) (mul_nonneg (sq_nonneg t) (complexProjectiveDiagonal_nonneg p.val _))

def complexProjectiveHyperplaneScaleEntries (n : ℕ) (t : ℝ) (i : Fin (n+1)) : ℂ :=
  if i=Fin.last n then (t:ℂ) else 1

def complexProjectiveHyperplaneScaleVector (n : ℕ) (t : ℝ) (p : complexProjectiveHyperplaneNeighborhood n)
    (v : UnitComplexVector (n+1)) (hv : complexProjectiveProjection (n+1) v=p.val) : UnitComplexVector (n+1) :=
  ⟨fun i => complexProjectiveHyperplaneScaleEntries n t i*v.val i/(Real.sqrt (complexProjectiveHyperplaneScaleFactor n t p):ℂ),by
    simp_rw [Complex.normSq_div,Complex.normSq_mul,div_eq_mul_inv,←Finset.sum_mul]
    rw [Fin.sum_univ_castSucc]
    simp only [complexProjectiveHyperplaneScaleEntries,Fin.castSucc_ne_last,ite_false,ite_true,Complex.normSq_one,one_mul,
      Complex.normSq_ofReal]
    have he := v.property
    rw [Fin.sum_univ_castSucc] at he
    have hs : (∑ i : Fin n,Complex.normSq (v.val i.castSucc))=1-Complex.normSq (v.val (Fin.last n)) := by linarith
    have hp : (p.val.val (Fin.last n) (Fin.last n)).re=Complex.normSq (v.val (Fin.last n)) := by
      rw [←congrArg Subtype.val hv]
      exact congrArg Complex.re (complexLineProjectionMatrix_diag v _) 
    have hpos := complexProjectiveHyperplaneScaleFactor_pos n t p
    rw [hs,Real.mul_self_sqrt hpos.le]
    have h : 1-Complex.normSq (v.val (Fin.last n))+ t*t*Complex.normSq (v.val (Fin.last n))=
        complexProjectiveHyperplaneScaleFactor n t p := by
      unfold complexProjectiveHyperplaneScaleFactor
      rw [hp,pow_two]
    rw [h,mul_inv_cancel₀ hpos.ne']⟩

def complexProjectiveHyperplaneScaleMatrix (n : ℕ) (t : ℝ) (p : complexProjectiveHyperplaneNeighborhood n) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j => complexProjectiveHyperplaneScaleEntries n t i*p.val.val i j*complexProjectiveHyperplaneScaleEntries n t j/
    (complexProjectiveHyperplaneScaleFactor n t p:ℂ)

theorem complexProjectiveHyperplaneScaleMatrix_projection (n : ℕ) (t : ℝ) (p : complexProjectiveHyperplaneNeighborhood n)
    (v : UnitComplexVector (n+1)) (hv : complexProjectiveProjection (n+1) v=p.val) :
    complexProjectiveHyperplaneScaleMatrix n t p=complexLineProjectionMatrix (complexProjectiveHyperplaneScaleVector n t p v hv) := by
  ext i j
  have he : complexLineProjectionMatrix v=p.val.val := congrArg Subtype.val hv
  have hconj (i : Fin (n+1)) : conj (complexProjectiveHyperplaneScaleEntries n t i)=complexProjectiveHyperplaneScaleEntries n t i := by
    unfold complexProjectiveHyperplaneScaleEntries
    split_ifs <;> simp
  change complexProjectiveHyperplaneScaleEntries n t i*p.val.val i j*complexProjectiveHyperplaneScaleEntries n t j/
    (complexProjectiveHyperplaneScaleFactor n t p:ℂ)=
      (complexProjectiveHyperplaneScaleEntries n t i*v.val i/(Real.sqrt (complexProjectiveHyperplaneScaleFactor n t p):ℂ))*
      conj (complexProjectiveHyperplaneScaleEntries n t j*v.val j/(Real.sqrt (complexProjectiveHyperplaneScaleFactor n t p):ℂ))
  rw [←he,map_div₀,map_mul,hconj,Complex.conj_ofReal]
  rw [div_mul_div_comm,←Complex.ofReal_mul,Real.mul_self_sqrt (complexProjectiveHyperplaneScaleFactor_pos n t p).le]
  change complexProjectiveHyperplaneScaleEntries n t i*(v.val i*conj (v.val j))*complexProjectiveHyperplaneScaleEntries n t j/
    (complexProjectiveHyperplaneScaleFactor n t p:ℂ)=_
  ring

def complexProjectiveHyperplaneScale (n : ℕ) (t : ℝ) (p : complexProjectiveHyperplaneNeighborhood n) : complexProjectiveHyperplaneNeighborhood n :=
  ⟨⟨complexProjectiveHyperplaneScaleMatrix n t p,by
    obtain ⟨v,hv⟩ := complexProjectiveProjection_surjective (n+1) p.val
    exact ⟨complexProjectiveHyperplaneScaleVector n t p v hv,(complexProjectiveHyperplaneScaleMatrix_projection n t p v hv).symm⟩⟩,by
    change (complexProjectiveHyperplaneScaleMatrix n t p (Fin.last n) (Fin.last n)).re<1
    simp only [complexProjectiveHyperplaneScaleMatrix,Matrix.of_apply,complexProjectiveHyperplaneScaleEntries,ite_true]
    have he : p.val.val (Fin.last n) (Fin.last n)=((p.val.val (Fin.last n) (Fin.last n)).re:ℂ) := by
      obtain ⟨v,hv⟩ := p.val.property
      rw [←hv,complexLineProjectionMatrix_diag,Complex.ofReal_re]
    rw [he,←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_div,Complex.ofReal_re]
    apply (div_lt_iff₀ (complexProjectiveHyperplaneScaleFactor_pos n t p)).mpr
    unfold complexProjectiveHyperplaneScaleFactor
    have hp := p.property
    change (p.val.val (Fin.last n) (Fin.last n)).re<1 at hp
    nlinarith⟩

theorem complexProjectiveHyperplaneScale_continuous (n : ℕ) :
    Continuous (fun a : ℝ × complexProjectiveHyperplaneNeighborhood n => complexProjectiveHyperplaneScale n a.1 a.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have hc : Continuous (fun a : ℝ × complexProjectiveHyperplaneNeighborhood n => a.2.val.val) :=
    ((continuous_subtype_val : Continuous (fun p : ComplexProjectiveSpace (n+1) => p.val)).comp
      (continuous_subtype_val : Continuous (fun p : complexProjectiveHyperplaneNeighborhood n => p.val))).comp continuous_snd
  have h (i j : Fin (n+1)) : Continuous (fun a : ℝ × complexProjectiveHyperplaneNeighborhood n => a.2.val.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hc)
  have ht (i : Fin (n+1)) : Continuous (fun a : ℝ × complexProjectiveHyperplaneNeighborhood n => complexProjectiveHyperplaneScaleEntries n a.1 i) := by
    unfold complexProjectiveHyperplaneScaleEntries
    split_ifs
    · exact Complex.continuous_ofReal.comp continuous_fst
    · exact continuous_const
  have hd : Continuous (fun a : ℝ × complexProjectiveHyperplaneNeighborhood n => complexProjectiveHyperplaneScaleFactor n a.1 a.2) :=
    (continuous_const.sub (Complex.continuous_re.comp (h _ _))).add
      ((continuous_fst.pow 2).mul (Complex.continuous_re.comp (h _ _)))
  exact ((ht i).mul (h i j) |>.mul (ht j)).div (Complex.continuous_ofReal.comp hd)
    (fun a => Complex.ofReal_ne_zero.mpr (complexProjectiveHyperplaneScaleFactor_pos n a.1 a.2).ne')

theorem complexProjectiveHyperplaneScale_one (n : ℕ) (p : complexProjectiveHyperplaneNeighborhood n) :
    complexProjectiveHyperplaneScale n 1 p=p := by
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  change complexProjectiveHyperplaneScaleMatrix n 1 p i j=p.val.val i j
  have h : complexProjectiveHyperplaneScaleFactor n 1 p=1 := by
    unfold complexProjectiveHyperplaneScaleFactor
    ring
  simp [complexProjectiveHyperplaneScaleMatrix,complexProjectiveHyperplaneScaleEntries,h]

theorem complexProjectiveHyperplaneScale_zero_mem (n : ℕ) (p : complexProjectiveHyperplaneNeighborhood n) :
    (complexProjectiveHyperplaneScale n 0 p).val∈complexProjectiveHyperplane n := by
  change (complexProjectiveHyperplaneScaleMatrix n 0 p (Fin.last n) (Fin.last n)).re=0
  simp [complexProjectiveHyperplaneScaleMatrix,complexProjectiveHyperplaneScaleEntries]

theorem complexProjectiveHyperplaneScale_fixed (n : ℕ) (t : ℝ) (p : complexProjectiveHyperplaneNeighborhood n)
    (hp : p.val∈complexProjectiveHyperplane n) : complexProjectiveHyperplaneScale n t p=p := by
  change (p.val.val (Fin.last n) (Fin.last n)).re=0 at hp
  have hd : complexProjectiveHyperplaneScaleFactor n t p=1 := by
    unfold complexProjectiveHyperplaneScaleFactor
    rw [hp]
    ring
  obtain ⟨v,hv⟩ := p.val.property
  have h : v.val (Fin.last n)=0 := by
    rw [←hv,complexLineProjectionMatrix_diag,Complex.ofReal_re,Complex.normSq_eq_zero] at hp
    exact hp
  have hr (i : Fin (n+1)) : p.val.val (Fin.last n) i=0 := by rw [←hv]; simp [complexLineProjectionMatrix,h]
  have hc (i : Fin (n+1)) : p.val.val i (Fin.last n)=0 := by rw [←hv]; simp [complexLineProjectionMatrix,h]
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  change complexProjectiveHyperplaneScaleMatrix n t p i j=p.val.val i j
  by_cases hi : i=Fin.last n
  · subst i
    simp [complexProjectiveHyperplaneScaleMatrix,hr]
  · by_cases hj : j=Fin.last n
    · subst j
      simp [complexProjectiveHyperplaneScaleMatrix,hc]
    · simp [complexProjectiveHyperplaneScaleMatrix,complexProjectiveHyperplaneScaleEntries,hi,hj,hd]

def complexProjectiveHyperplaneNeighborhoodRetract (n : ℕ) : C(complexProjectiveHyperplaneNeighborhood n,complexProjectiveHyperplane n) :=
  ⟨fun p => ⟨(complexProjectiveHyperplaneScale n 0 p).val,complexProjectiveHyperplaneScale_zero_mem n p⟩,
    (continuous_subtype_val.comp ((complexProjectiveHyperplaneScale_continuous n).comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩

def complexProjectiveHyperplaneNeighborhoodInclude (n : ℕ) : C(complexProjectiveHyperplane n,complexProjectiveHyperplaneNeighborhood n) :=
  ⟨fun p => ⟨p.val,complexProjectiveHyperplane_subset_neighborhood n p.property⟩,continuous_subtype_val.subtype_mk _⟩

def complexProjectiveHyperplaneNeighborhoodHomotopy (n : ℕ) :
    ContinuousMap.Homotopy ((complexProjectiveHyperplaneNeighborhoodInclude n).comp (complexProjectiveHyperplaneNeighborhoodRetract n))
      (ContinuousMap.id (complexProjectiveHyperplaneNeighborhood n)) where
  toFun a := complexProjectiveHyperplaneScale n a.1 a.2
  continuous_toFun := (complexProjectiveHyperplaneScale_continuous n).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  map_zero_left _ := Subtype.ext rfl
  map_one_left p := complexProjectiveHyperplaneScale_one n p

def complexProjectiveHyperplaneNeighborhoodHomotopyEquiv (n : ℕ) :
    ContinuousMap.HomotopyEquiv (complexProjectiveHyperplaneNeighborhood n) (complexProjectiveHyperplane n) where
  toFun := complexProjectiveHyperplaneNeighborhoodRetract n
  invFun := complexProjectiveHyperplaneNeighborhoodInclude n
  left_inv := ⟨complexProjectiveHyperplaneNeighborhoodHomotopy n⟩
  right_inv := by
    have h : (complexProjectiveHyperplaneNeighborhoodRetract n).comp (complexProjectiveHyperplaneNeighborhoodInclude n)=
        ContinuousMap.id (complexProjectiveHyperplane n) := by
      apply ContinuousMap.ext
      intro p
      apply Subtype.ext
      exact congrArg (fun q : complexProjectiveHyperplaneNeighborhood n => q.val)
        (complexProjectiveHyperplaneScale_fixed n 0 (complexProjectiveHyperplaneNeighborhoodInclude n p) p.property)
    rw [h]

theorem complexProjectiveAffineInverse_diagonal {n : ℕ} (j : Fin (n+1)) (z : Fin n→ℂ) :
    ((complexProjectiveAffineInverse j z).val.val j j).re=1/(1+∑ i,Complex.normSq (z i)) := by
  change (complexLineProjectionMatrix (complexProjectiveAffineUnitVector j z) j j).re=_
  rw [complexLineProjectionMatrix_diag,Complex.ofReal_re]
  change Complex.normSq (complexProjectiveAffineRawVector j z j/(complexProjectiveAffineRadius z:ℂ))=_
  rw [complexProjectiveAffineRawVector_same,Complex.normSq_div,Complex.normSq_one,Complex.normSq_ofReal]
  unfold complexProjectiveAffineRadius
  rw [Real.mul_self_sqrt]
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)

theorem complexProjectiveAffineInverse_mem_neighborhood (n : ℕ) (z : Fin n→ℂ) :
    (complexProjectiveAffineInverse (Fin.last n) z).val∈complexProjectiveHyperplaneNeighborhood n ↔ z≠0 := by
  change ((complexProjectiveAffineInverse (Fin.last n) z).val.val (Fin.last n) (Fin.last n)).re<1 ↔ z≠0
  rw [complexProjectiveAffineInverse_diagonal]
  have hs : 0≤∑ i,Complex.normSq (z i) := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  rw [div_lt_iff₀ (by linarith)]
  constructor
  · intro h hz
    have he : ∑ i,Complex.normSq (z i)=0 := by rw [hz]; simp
    linarith
  · intro hz
    have hp : 0<∑ i,Complex.normSq (z i) := by
      by_contra h
      have he : ∑ i,Complex.normSq (z i)=0 := le_antisymm (not_lt.mp h) hs
      apply hz
      funext i
      have hi : Complex.normSq (z i)≤∑ j,Complex.normSq (z j) :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
      rw [he] at hi
      exact Complex.normSq_eq_zero.mp (le_antisymm hi (Complex.normSq_nonneg _))
    linarith

def complexProjectiveIntersection (n : ℕ) : Set (ComplexProjectiveSpace (n+1)) :=
  complexProjectiveChartDomain (n+1) (Fin.last n)∩complexProjectiveHyperplaneNeighborhood n

theorem complexProjectiveCover (n : ℕ) : complexProjectiveChartDomain (n+1) (Fin.last n)∪complexProjectiveHyperplaneNeighborhood n=Set.univ := by
  ext p
  change (0<(p.val (Fin.last n) (Fin.last n)).re ∨ (p.val (Fin.last n) (Fin.last n)).re<1) ↔ True
  constructor
  · intro _; trivial
  · intro _
    by_cases h : 0<(p.val (Fin.last n) (Fin.last n)).re
    · exact Or.inl h
    · exact Or.inr (lt_of_le_of_lt (le_of_not_gt h) zero_lt_one)

def complexProjectiveIntersectionHomeomorph (n : ℕ) : complexProjectiveIntersection n ≃ₜ {z : Fin n→ℂ // z≠0} where
  toFun p := ⟨complexProjectiveAffineCoordinates (Fin.last n) ⟨p.val,p.property.1⟩,by
    apply (complexProjectiveAffineInverse_mem_neighborhood n _).mp
    rw [complexProjectiveAffineInverse_coordinates]
    exact p.property.2⟩
  invFun z := ⟨(complexProjectiveAffineInverse (Fin.last n) z.val).val,
    ⟨(complexProjectiveAffineInverse (Fin.last n) z.val).property,(complexProjectiveAffineInverse_mem_neighborhood n _).mpr z.property⟩⟩
  left_inv p := Subtype.ext (congrArg (fun q : complexProjectiveChartDomain (n+1) (Fin.last n) => q.val)
    (complexProjectiveAffineInverse_coordinates (Fin.last n) ⟨p.val,p.property.1⟩))
  right_inv z := Subtype.ext (complexProjectiveAffineCoordinates_inverse (Fin.last n) z.val)
  continuous_toFun := ((complexProjectiveAffineCoordinates_continuous (Fin.last n)).comp
    (continuous_subtype_val.subtype_mk (fun p : complexProjectiveIntersection n => p.property.1))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp ((complexProjectiveAffineInverse_continuous (Fin.last n)).comp continuous_subtype_val)).subtype_mk _

theorem complexProjectiveSpace_pathConnected (n : ℕ) : PathConnectedSpace (ComplexProjectiveSpace (n+1)) := by
  let v := complexProjectiveAffineUnitVector (0:Fin (n+1)) (fun _ => (1:ℂ))
  let p := complexProjectiveProjection (n+1) v
  have hv (j : Fin (n+1)) : v.val j≠0 := by
    have h : complexProjectiveAffineRawVector (0:Fin (n+1)) (fun _ => (1:ℂ)) j=1 := by
      refine Fin.succAboveCases (0:Fin (n+1)) ?_ (fun k => ?_) j
      · exact complexProjectiveAffineRawVector_same _ _
      · exact complexProjectiveAffineRawVector_other _ _ _
    change complexProjectiveAffineRawVector (0:Fin (n+1)) (fun _ => (1:ℂ)) j/
      (complexProjectiveAffineRadius (fun _ : Fin n => (1:ℂ)):ℂ)≠0
    rw [h]
    exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr (complexProjectiveAffineRadius_pos _).ne')
  have hp (j : Fin (n+1)) : p∈complexProjectiveChartDomain (n+1) j := by
    change 0<(complexLineProjectionMatrix v j j).re
    rw [complexLineProjectionMatrix_diag,Complex.ofReal_re,Complex.normSq_pos]
    exact hv j
  have hjoined (q : ComplexProjectiveSpace (n+1)) : Joined q p := by
    obtain ⟨j,hj⟩ := complexProjectiveChartDomain_cover (n+1) q
    have : PathConnectedSpace (complexProjectiveChartDomain (n+1) j) := (complexProjectiveAffineChart j).symm.pathConnectedSpace
    exact (PathConnectedSpace.joined (⟨q,hj⟩ : complexProjectiveChartDomain (n+1) j) ⟨p,hp j⟩).map continuous_subtype_val
  exact ⟨⟨p⟩,fun x y => (hjoined x).trans (hjoined y).symm⟩

end Novikov
