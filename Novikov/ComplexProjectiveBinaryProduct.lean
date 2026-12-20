module

public import Novikov.ComplexProjectiveLinearAction
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section

open Polynomial
open scoped BigOperators Polynomial Classical

namespace Novikov

def binaryLinearFactor (v : UnitComplexVector 2) : ℂ[X] :=
  Polynomial.C (v.val 0) + Polynomial.C (v.val 1) * Polynomial.X

theorem binaryLinearFactor_ne_zero (v : UnitComplexVector 2) : binaryLinearFactor v≠0 := by
  intro h
  have h₀ := congrArg (fun p : ℂ[X] => p.coeff 0) h
  have h₁ := congrArg (fun p : ℂ[X] => p.coeff 1) h
  norm_num [binaryLinearFactor,Polynomial.coeff_C_mul_X] at h₀ h₁
  apply unitComplexVector_val_ne_zero v
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

theorem binaryLinearFactor_degree (v : UnitComplexVector 2) : (binaryLinearFactor v).natDegree≤1 := by
  unfold binaryLinearFactor
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

def binaryProductPolynomial {n : ℕ} (v : Fin n → UnitComplexVector 2) : ℂ[X] :=
  ∏ i, binaryLinearFactor (v i)

theorem binaryProductPolynomial_ne_zero {n : ℕ} (v : Fin n → UnitComplexVector 2) :
    binaryProductPolynomial v≠0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => binaryLinearFactor_ne_zero (v i)

theorem binaryProductPolynomial_degree {n : ℕ} (v : Fin n → UnitComplexVector 2) :
    (binaryProductPolynomial v).natDegree≤n := by
  unfold binaryProductPolynomial
  exact (Polynomial.natDegree_prod_le _ _).trans (by
    calc
      _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun i _ => binaryLinearFactor_degree (v i)
      _ = _ := by simp)

theorem binaryProductPolynomial_coeff_top {n : ℕ} (v : Fin n → UnitComplexVector 2) :
    (binaryProductPolynomial v).coeff n = ∏ i, (v i).val 1 := by
  unfold binaryProductPolynomial
  have h := Polynomial.coeff_prod_of_natDegree_le (s:=(Finset.univ : Finset (Fin n)))
    (fun i => binaryLinearFactor (v i)) 1 (fun i _ => binaryLinearFactor_degree (v i))
  simpa [binaryLinearFactor] using h

def binaryProductCoefficients {n : ℕ} (v : Fin n → UnitComplexVector 2) : Fin (n+1) → ℂ :=
  fun i => (binaryProductPolynomial v).coeff i.val

theorem binaryProductCoefficients_ne_zero {n : ℕ} (v : Fin n → UnitComplexVector 2) :
    binaryProductCoefficients v≠0 := by
  let i : Fin (n+1) := ⟨(binaryProductPolynomial v).natDegree,Nat.lt_succ_of_le (binaryProductPolynomial_degree v)⟩
  intro h
  have hi : (binaryProductPolynomial v).coeff (binaryProductPolynomial v).natDegree = 0 := congrFun h i
  rw [Polynomial.coeff_natDegree] at hi
  exact (Polynomial.leadingCoeff_ne_zero.mpr (binaryProductPolynomial_ne_zero v)) hi

theorem binaryProductCoefficients_continuous (n : ℕ) :
    Continuous (binaryProductCoefficients (n:=n)) := by
  have hv (i : Fin n) (j : Fin 2) : Continuous (fun v : Fin n → UnitComplexVector 2 => (v i).val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply i))
  have h (s : Finset (Fin n)) (j : ℕ) :
      Continuous (fun v : Fin n → UnitComplexVector 2 => (∏ i ∈ s, binaryLinearFactor (v i)).coeff j) := by
    induction s using Finset.induction_on generalizing j with
    | empty => simpa only [Finset.prod_empty] using (continuous_const : Continuous (fun _ : Fin n → UnitComplexVector 2 => (1:ℂ[X]).coeff j))
    | insert i s hi ih =>
      cases j with
      | zero =>
        simpa only [Finset.prod_insert hi,binaryLinearFactor,add_mul,mul_assoc,Polynomial.coeff_add,
          Polynomial.coeff_C_mul,Polynomial.coeff_X_mul_zero,mul_zero,add_zero] using! (hv i 0).mul (ih 0)
      | succ j =>
        simpa only [Finset.prod_insert hi,binaryLinearFactor,add_mul,mul_assoc,Polynomial.coeff_add,
          Polynomial.coeff_C_mul,Polynomial.coeff_X_mul] using! ((hv i 0).mul (ih (j+1))).add ((hv i 1).mul (ih j))
  exact continuous_pi fun i => h Finset.univ i.val

theorem binaryProductCoefficients_phase {n : ℕ} (v : Fin n → UnitComplexVector 2) (z : Fin n → Circle) :
    binaryProductCoefficients (fun i => unitComplexVectorPhase (z i) (v i)) =
      (∏ i, (z i : ℂ)) • binaryProductCoefficients v := by
  have hf (i : Fin n) : binaryLinearFactor (unitComplexVectorPhase (z i) (v i)) =
      Polynomial.C (z i : ℂ) * binaryLinearFactor (v i) := by
    simp only [binaryLinearFactor,unitComplexVectorPhase,map_mul,mul_add,mul_assoc]
  funext j
  change (binaryProductPolynomial (fun i => unitComplexVectorPhase (z i) (v i))).coeff j.val =
    (∏ i, (z i : ℂ)) * (binaryProductPolynomial v).coeff j.val
  simp only [binaryProductPolynomial,hf,Finset.prod_mul_distrib,←map_prod,Polynomial.coeff_C_mul]

def projectiveFactorProjections (n : ℕ) (v : Fin n → UnitComplexVector 2) : Fin n → ComplexProjectiveSpace 2 :=
  fun i => complexProjectiveProjection 2 (v i)

theorem projectiveFactorProjections_surjective (n : ℕ) : Function.Surjective (projectiveFactorProjections n) := by
  intro p
  exact ⟨fun i => (complexProjectiveProjection_surjective 2 (p i)).choose,
    funext fun i => (complexProjectiveProjection_surjective 2 (p i)).choose_spec⟩

private theorem projectiveBinaryProduct_congr {n : ℕ} (v w : Fin n → UnitComplexVector 2)
    (h : projectiveFactorProjections n v=projectiveFactorProjections n w) :
    projectiveRawPoint (binaryProductCoefficients v) (binaryProductCoefficients_ne_zero v) =
      projectiveRawPoint (binaryProductCoefficients w) (binaryProductCoefficients_ne_zero w) := by
  have hz (i : Fin n) : ∃ z : Circle, unitComplexVectorPhase z (v i)=w i :=
    ((complexProjectiveProjection_fibers (v i) (w i)).mp (congrFun h i)).exists
  choose z hz using hz
  let a := ∏ i, (z i : ℂ)
  have ha : a≠0 := Finset.prod_ne_zero_iff.mpr fun i _ => (z i).coe_ne_zero
  have hw : binaryProductCoefficients w = a • binaryProductCoefficients v :=
    (congrArg binaryProductCoefficients (funext hz).symm).trans (binaryProductCoefficients_phase v z)
  exact ((projectiveRawPoint_congr hw _ (smul_ne_zero ha (binaryProductCoefficients_ne_zero v))).trans
    (projectiveRawPoint_smul _ (binaryProductCoefficients_ne_zero v) a ha)).symm

def projectiveBinaryProduct (n : ℕ) (p : Fin n → ComplexProjectiveSpace 2) : ComplexProjectiveSpace (n+1) :=
  let v := (projectiveFactorProjections_surjective n p).choose
  projectiveRawPoint (binaryProductCoefficients v) (binaryProductCoefficients_ne_zero v)

theorem projectiveBinaryProduct_projection (n : ℕ) (v : Fin n → UnitComplexVector 2) :
    projectiveBinaryProduct n (projectiveFactorProjections n v) =
      projectiveRawPoint (binaryProductCoefficients v) (binaryProductCoefficients_ne_zero v) :=
  projectiveBinaryProduct_congr _ _ (projectiveFactorProjections_surjective n _).choose_spec

theorem projectiveBinaryProduct_continuous (n : ℕ) : Continuous (projectiveBinaryProduct n) := by
  have hp : Continuous (projectiveFactorProjections n) := continuous_pi fun i =>
    (complexProjectiveProjection_continuous 2).comp (continuous_apply i)
  rw [(hp.isClosedMap.isQuotientMap hp (projectiveFactorProjections_surjective n)).continuous_iff]
  rw [show projectiveBinaryProduct n ∘ projectiveFactorProjections n =
    (fun v => projectiveRawPoint (binaryProductCoefficients v) (binaryProductCoefficients_ne_zero v)) from
      funext (projectiveBinaryProduct_projection n)]
  unfold projectiveRawPoint
  apply (complexProjectiveProjection_continuous (n+1)).comp
  unfold projectiveNormalizeVector
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hv := binaryProductCoefficients_continuous n
  have hd : Continuous (fun v : Fin n → UnitComplexVector 2 =>
      (Real.sqrt (projectiveVectorNormSq (binaryProductCoefficients v)) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_finsetSum _ fun j _ => Complex.continuous_normSq.comp ((continuous_apply j).comp hv)))
  exact ((continuous_apply i).comp hv).div hd (fun v => Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (projectiveVectorNormSq_pos _ (binaryProductCoefficients_ne_zero v))).ne')

def binaryRootPolynomial {n : ℕ} (z : Fin n → ℂ) : ℂ[X] :=
  ∏ i, (Polynomial.X - Polynomial.C (z i))

theorem binaryRootPolynomial_natDegree {n : ℕ} (z : Fin n → ℂ) : (binaryRootPolynomial z).natDegree=n := by
  unfold binaryRootPolynomial
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (z i))]
  simp

theorem binaryRootPolynomial_coeff_last {n : ℕ} (z : Fin n → ℂ) : (binaryRootPolynomial z).coeff n=1 := by
  have hm : (binaryRootPolynomial z).Monic := Polynomial.monic_prod_X_sub_C z Finset.univ
  calc
    _ = (binaryRootPolynomial z).coeff (binaryRootPolynomial z).natDegree :=
      congrArg (binaryRootPolynomial z).coeff (binaryRootPolynomial_natDegree z).symm
    _ = _ := hm.coeff_natDegree

theorem projectiveRawPoint_affine {n : ℕ} (i : Fin (n+1)) (z : Fin n → ℂ)
    (h : complexProjectiveAffineRawVector i z≠0) :
    projectiveRawPoint (complexProjectiveAffineRawVector i z) h=(complexProjectiveAffineInverse i z).val := by
  have hn : projectiveVectorNormSq (complexProjectiveAffineRawVector i z)=1+∑ j, Complex.normSq (z j) := by
    unfold projectiveVectorNormSq
    rw [Fin.sum_univ_succAbove _ i]
    simp only [complexProjectiveAffineRawVector_same,complexProjectiveAffineRawVector_other,Complex.normSq_one]
  apply congrArg (complexProjectiveProjection (n+1))
  apply Subtype.ext
  funext k
  change complexProjectiveAffineRawVector i z k / (Real.sqrt (projectiveVectorNormSq (complexProjectiveAffineRawVector i z)) : ℂ) =
    complexProjectiveAffineRawVector i z k / (complexProjectiveAffineRadius z : ℂ)
  rw [hn,complexProjectiveAffineRadius]

private theorem binaryLinearFactor_affine (z : ℂ) :
    binaryLinearFactor (complexProjectiveAffineUnitVector (Fin.last 1) (fun _ => -z)) =
      Polynomial.C ((complexProjectiveAffineRadius (fun _ : Fin 1 => -z) : ℂ)⁻¹) *
        (Polynomial.X - Polynomial.C z) := by
  let ρ : ℂ := complexProjectiveAffineRadius (fun _ : Fin 1 => -z)
  have h₀ : complexProjectiveAffineRawVector (Fin.last 1) (fun _ => -z) 0=-z :=
    complexProjectiveAffineRawVector_other (Fin.last 1) _ 0
  have h₁ : complexProjectiveAffineRawVector (Fin.last 1) (fun _ => -z) 1=1 :=
    complexProjectiveAffineRawVector_same (Fin.last 1) _
  change Polynomial.C (complexProjectiveAffineRawVector (Fin.last 1) (fun _ => -z) 0/ρ) +
    Polynomial.C (complexProjectiveAffineRawVector (Fin.last 1) (fun _ => -z) 1/ρ)*Polynomial.X = _
  rw [h₀,h₁]
  simp only [div_eq_mul_inv,one_mul,map_mul,map_neg]
  ring

theorem projectiveBinaryProduct_affine {n : ℕ} (z : Fin n → ℂ) :
    projectiveBinaryProduct n (fun i => (complexProjectiveAffineInverse (Fin.last 1) (fun _ => -z i)).val) =
      (complexProjectiveAffineInverse (Fin.last n) (fun i => (binaryRootPolynomial z).coeff i.val)).val := by
  let v := fun i => complexProjectiveAffineUnitVector (Fin.last 1) (fun _ => -z i)
  let b : ℂ := ∏ i, ((complexProjectiveAffineRadius (fun _ : Fin 1 => -z i) : ℂ)⁻¹)
  have hb : b≠0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (complexProjectiveAffineRadius_pos (fun _ : Fin 1 => -z i)).ne')
  let q := complexProjectiveAffineRawVector (Fin.last n) (fun i => (binaryRootPolynomial z).coeff i.val)
  have hq : q≠0 := by
    intro h
    have he : q (Fin.last n)=0 := congrFun h _
    rw [show q (Fin.last n)=1 from complexProjectiveAffineRawVector_same _ _] at he
    exact one_ne_zero he
  have hp : binaryProductPolynomial v = Polynomial.C b * binaryRootPolynomial z := by
    unfold binaryProductPolynomial binaryRootPolynomial b v
    simp only [binaryLinearFactor_affine,Finset.prod_mul_distrib,←map_prod]
  have hv : binaryProductCoefficients v=b • q := by
    funext i
    change (binaryProductPolynomial v).coeff i.val = b*q i
    rw [hp,Polynomial.coeff_C_mul]
    congr 1
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (binaryRootPolynomial_coeff_last z).trans (complexProjectiveAffineRawVector_same _ _).symm
    · simpa only [Fin.succAbove_last] using! (complexProjectiveAffineRawVector_other (Fin.last n)
        (fun i => (binaryRootPolynomial z).coeff i.val) j).symm
  change projectiveBinaryProduct n (projectiveFactorProjections n v)=_
  rw [projectiveBinaryProduct_projection]
  exact (projectiveRawPoint_congr hv _ (smul_ne_zero hb hq)).trans
    ((projectiveRawPoint_smul q hq b hb).trans (projectiveRawPoint_affine (Fin.last n) _ hq))

theorem complexProjectiveProjection_chart_iff {n : ℕ} (v : UnitComplexVector n) (j : Fin n) :
    complexProjectiveProjection n v∈complexProjectiveChartDomain n j ↔ v.val j≠0 := by
  change 0<(complexLineProjectionMatrix v j j).re ↔ _
  rw [complexLineProjectionMatrix_diag,Complex.ofReal_re,Complex.normSq_pos]

theorem projectiveRawPoint_chart_iff {n : ℕ} (v : Fin n → ℂ) (hv : v≠0) (j : Fin n) :
    projectiveRawPoint v hv∈complexProjectiveChartDomain n j ↔ v j≠0 := by
  unfold projectiveRawPoint
  rw [complexProjectiveProjection_chart_iff]
  let d : ℂ := Real.sqrt (projectiveVectorNormSq v)
  have hd : d≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (projectiveVectorNormSq_pos v hv)).ne'
  change v j / d≠0 ↔ v j≠0
  exact ⟨fun h hz => h (by rw [hz,zero_div]),fun h => div_ne_zero h hd⟩

theorem projectiveBinaryProduct_chart_iff {n : ℕ} (p : Fin n → ComplexProjectiveSpace 2) :
    projectiveBinaryProduct n p∈complexProjectiveChartDomain (n+1) (Fin.last n) ↔
      ∀ i, p i∈complexProjectiveChartDomain 2 (Fin.last 1) := by
  obtain ⟨v,rfl⟩ := projectiveFactorProjections_surjective n p
  rw [projectiveBinaryProduct_projection,projectiveRawPoint_chart_iff]
  change (binaryProductPolynomial v).coeff n≠0 ↔
    ∀ i, complexProjectiveProjection 2 (v i)∈complexProjectiveChartDomain 2 (Fin.last 1)
  rw [binaryProductPolynomial_coeff_top,Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,true_implies,complexProjectiveProjection_chart_iff]
  rfl

theorem projectiveBinaryProduct_comp_perm {n : ℕ} (p : Fin n → ComplexProjectiveSpace 2)
    (e : Equiv.Perm (Fin n)) : projectiveBinaryProduct n (p ∘ e)=projectiveBinaryProduct n p := by
  obtain ⟨v,rfl⟩ := projectiveFactorProjections_surjective n p
  change projectiveBinaryProduct n (projectiveFactorProjections n (v ∘ e)) =
    projectiveBinaryProduct n (projectiveFactorProjections n v)
  rw [projectiveBinaryProduct_projection,projectiveBinaryProduct_projection]
  have hp : binaryProductPolynomial (v ∘ e)=binaryProductPolynomial v :=
    Equiv.prod_comp e (fun i => binaryLinearFactor (v i))
  exact projectiveRawPoint_congr (congrArg (fun p : ℂ[X] => fun i : Fin (n+1) => p.coeff i.val) hp) _ _

end Novikov
