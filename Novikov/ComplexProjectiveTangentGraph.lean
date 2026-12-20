module

public import Novikov.ComplexProjectiveLinearAction
public import Novikov.ComplexProjectiveChern
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

noncomputable section

open scoped Classical ComplexConjugate Matrix
open Matrix

namespace Novikov

lemma complexLineProjectionMatrix_vecMulVec {n : ℕ} (v : UnitComplexVector n) :
    complexLineProjectionMatrix v = vecMulVec v.val (fun i => conj (v.val i)) := rfl

lemma unitComplexVector_dotProduct {n : ℕ} (v : UnitComplexVector n) :
    dotProduct (fun i => conj (v.val i)) v.val = 1 := by
  simp only [dotProduct, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum,
    v.property, Complex.ofReal_one]

@[simp] lemma complexLineProjectionMatrix_trace {n : ℕ} (v : UnitComplexVector n) :
    Matrix.trace (complexLineProjectionMatrix v) = 1 := by
  simp only [Matrix.trace, Matrix.diag, complexLineProjectionMatrix_diag, ← Complex.ofReal_sum,
    v.property, Complex.ofReal_one]

lemma complexLineProjectionMatrix_corner {n : ℕ} (v : UnitComplexVector n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    complexLineProjectionMatrix v * (A * complexLineProjectionMatrix v) =
      Matrix.trace (A * complexLineProjectionMatrix v) • complexLineProjectionMatrix v := by
  rw [complexLineProjectionMatrix_vecMulVec, Matrix.mul_vecMulVec A, vecMulVec_mul_vecMulVec,
    trace_vecMulVec, vecMulVec_smul, dotProduct_comm]

lemma complexProjectiveMatrix_trace {n : ℕ} (p : ComplexProjectiveSpace n) :
    Matrix.trace p.val = 1 := by
  obtain ⟨v,hv⟩ := p.property
  rw [← hv, complexLineProjectionMatrix_trace]

lemma complexProjectiveMatrix_mul_self {n : ℕ} (p : ComplexProjectiveSpace n) :
    p.val * p.val = p.val := by
  obtain ⟨v,hv⟩ := p.property
  rw [← hv, complexLineProjectionMatrix_idempotent]

lemma complexProjectiveMatrix_conjTranspose {n : ℕ} (p : ComplexProjectiveSpace n) :
    p.valᴴ = p.val := by
  obtain ⟨v,hv⟩ := p.property
  rw [← hv, complexLineProjectionMatrix_hermitian]

lemma complexProjectiveMatrix_corner {n : ℕ} (p : ComplexProjectiveSpace n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    p.val * (A * p.val) = Matrix.trace (A * p.val) • p.val := by
  obtain ⟨v,hv⟩ := p.property
  rw [← hv, complexLineProjectionMatrix_corner]

def projectiveGraphDomain (n : ℕ) :=
  {x : (ComplexProjectiveSpace n × ComplexProjectiveSpace n) × ℂ //
    Matrix.trace (x.1.2.val * x.1.1.val) ≠ 0}

instance (n : ℕ) : TopologicalSpace (projectiveGraphDomain n) := inferInstanceAs
  (TopologicalSpace {x : (ComplexProjectiveSpace n × ComplexProjectiveSpace n) × ℂ //
    Matrix.trace (x.1.2.val * x.1.1.val) ≠ 0})

def projectiveEulerBundle (n : ℕ) :=
  {x : ComplexProjectiveSpace n × Matrix (Fin n) (Fin n) ℂ // x.2 * x.1.val = x.2}

instance (n : ℕ) : TopologicalSpace (projectiveEulerBundle n) := inferInstanceAs
  (TopologicalSpace {x : ComplexProjectiveSpace n × Matrix (Fin n) (Fin n) ℂ // x.2 * x.1.val = x.2})

def projectiveGraphToEuler {n : ℕ} (x : projectiveGraphDomain n) : projectiveEulerBundle n :=
  let P := x.val.1.1
  let Q := x.val.1.2
  let d := Matrix.trace (Q.val * P.val)
  ⟨(P, d⁻¹ • (Q.val * P.val) + (x.val.2 - 1) • P.val), by
    change (d⁻¹ • (Q.val * P.val) + (x.val.2 - 1) • P.val) * P.val =
      d⁻¹ • (Q.val * P.val) + (x.val.2 - 1) • P.val
    rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, mul_assoc, complexProjectiveMatrix_mul_self]⟩

lemma projectiveGraphToEuler_trace {n : ℕ} (x : projectiveGraphDomain n) :
    Matrix.trace (projectiveGraphToEuler x).val.2 = x.val.2 := by
  change Matrix.trace ((Matrix.trace (x.val.1.2.val * x.val.1.1.val))⁻¹ •
    (x.val.1.2.val * x.val.1.1.val) + (x.val.2-1) • x.val.1.1.val) = x.val.2
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, complexProjectiveMatrix_trace]
  simp only [smul_eq_mul, mul_one, inv_mul_cancel₀ x.property]
  ring

def projectiveEulerAffineMatrix {n : ℕ} (x : projectiveEulerBundle n) :
    Matrix (Fin n) (Fin n) ℂ :=
  x.val.2 + (1 - Matrix.trace x.val.2) • x.val.1.val

lemma projectiveEulerAffineMatrix_right {n : ℕ} (x : projectiveEulerBundle n) :
    projectiveEulerAffineMatrix x * x.val.1.val = projectiveEulerAffineMatrix x := by
  rw [projectiveEulerAffineMatrix, add_mul, x.property, Matrix.smul_mul, complexProjectiveMatrix_mul_self]

lemma projectiveEulerAffineMatrix_trace {n : ℕ} (x : projectiveEulerBundle n) :
    Matrix.trace (projectiveEulerAffineMatrix x) = 1 := by
  rw [projectiveEulerAffineMatrix, Matrix.trace_add, Matrix.trace_smul, complexProjectiveMatrix_trace]
  simp only [smul_eq_mul, mul_one]
  ring

lemma projectiveEulerAffineMatrix_left {n : ℕ} (x : projectiveEulerBundle n) :
    x.val.1.val * projectiveEulerAffineMatrix x = x.val.1.val := by
  conv_lhs => rw [← projectiveEulerAffineMatrix_right x, complexProjectiveMatrix_corner,
    projectiveEulerAffineMatrix_right, projectiveEulerAffineMatrix_trace, one_smul]

lemma projectiveEulerAffineMatrix_square_mul {n : ℕ} (x : projectiveEulerBundle n) :
    (projectiveEulerAffineMatrix x * (projectiveEulerAffineMatrix x)ᴴ) * x.val.1.val =
      projectiveEulerAffineMatrix x := by
  have he := congrArg Matrix.conjTranspose (projectiveEulerAffineMatrix_left x)
  rw [Matrix.conjTranspose_mul, complexProjectiveMatrix_conjTranspose] at he
  rw [mul_assoc, he, projectiveEulerAffineMatrix_right]

lemma complexProjectiveRawPoint_matrix {n : ℕ} (w : Fin n → ℂ) (hw : w ≠ 0) :
    (projectiveRawPoint w hw).val =
      ((projectiveVectorNormSq w : ℂ))⁻¹ • vecMulVec w (fun i => conj (w i)) := by
  ext i j
  change w i / (Real.sqrt (projectiveVectorNormSq w) : ℂ) *
    conj (w j / (Real.sqrt (projectiveVectorNormSq w) : ℂ)) =
    (projectiveVectorNormSq w : ℂ)⁻¹ * (w i * conj (w j))
  rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (projectiveVectorNormSq_pos w hw).le, div_eq_inv_mul]

lemma projectiveEulerAffineMatrix_exists_point {n : ℕ} (x : projectiveEulerBundle n) :
    let A := projectiveEulerAffineMatrix x
    let K := A * Aᴴ
    Matrix.trace K ≠ 0 ∧ ∃ q : ComplexProjectiveSpace n, q.val = (Matrix.trace K)⁻¹ • K := by
  let A := projectiveEulerAffineMatrix x
  let K := A * Aᴴ
  obtain ⟨v,hv⟩ := x.val.1.property
  have hA : A * x.val.1.val = A := projectiveEulerAffineMatrix_right x
  rw [← hv, complexLineProjectionMatrix_vecMulVec, Matrix.mul_vecMulVec] at hA
  let w := A *ᵥ v.val
  have hwA : A = Matrix.vecMulVec w (fun i => conj (v.val i)) := hA.symm
  have hw : w ≠ 0 := by
    intro h
    have he : A = 0 := by rw [hwA, h]; simp
    have hs : Matrix.trace A = 1 := projectiveEulerAffineMatrix_trace x
    rw [he, Matrix.trace_zero] at hs
    exact zero_ne_one hs
  have hK : K = vecMulVec w (fun i => conj (w i)) := by
    change A * Aᴴ = _
    rw [hwA, Matrix.conjTranspose_vecMulVec]
    change vecMulVec w (star v.val) * vecMulVec (star (star v.val)) (star w) = vecMulVec w (star w)
    rw [star_star, Matrix.vecMulVec_mul_vecMulVec]
    change vecMulVec w ((dotProduct (fun i => conj (v.val i)) v.val) • star w) = _
    rw [unitComplexVector_dotProduct, one_smul]
  have hTr : Matrix.trace K = (projectiveVectorNormSq w : ℂ) := by
    rw [hK, trace_vecMulVec]
    simp only [dotProduct, Complex.mul_conj, ← Complex.ofReal_sum, projectiveVectorNormSq]
  exact ⟨by rw [hTr]; exact Complex.ofReal_ne_zero.mpr (projectiveVectorNormSq_pos w hw).ne',
    projectiveRawPoint w hw, by
      change (projectiveRawPoint w hw).val = (Matrix.trace K)⁻¹ • K
      rw [hTr, hK, complexProjectiveRawPoint_matrix]⟩

def projectiveEulerToGraph {n : ℕ} (x : projectiveEulerBundle n) : projectiveGraphDomain n := by
  let A := projectiveEulerAffineMatrix x
  let K := A * Aᴴ
  let d := Matrix.trace K
  have h := projectiveEulerAffineMatrix_exists_point x
  let q : ComplexProjectiveSpace n := ⟨d⁻¹ • K, by
    obtain ⟨p,hp⟩ := h.2
    obtain ⟨v,hv⟩ := p.property
    exact ⟨v,hv.trans hp⟩⟩
  refine ⟨((x.val.1,q),Matrix.trace x.val.2),?_⟩
  change Matrix.trace ((d⁻¹ • K) * x.val.1.val) ≠ 0
  rw [Matrix.smul_mul, projectiveEulerAffineMatrix_square_mul, Matrix.trace_smul,
    projectiveEulerAffineMatrix_trace, smul_eq_mul, mul_one]
  exact inv_ne_zero h.1

lemma projectiveEulerToGraph_val {n : ℕ} (x : projectiveEulerBundle n) :
    let A := projectiveEulerAffineMatrix x
    ((projectiveEulerToGraph x).val.1.2).val = (Matrix.trace (A*Aᴴ))⁻¹ • (A*Aᴴ) := rfl

lemma projectiveGraphToEuler_eulerToGraph {n : ℕ} (x : projectiveEulerBundle n) :
    projectiveGraphToEuler (projectiveEulerToGraph x) = x := by
  let P := x.val.1.val
  let A := projectiveEulerAffineMatrix x
  let K := A * Aᴴ
  let d := Matrix.trace K
  have hd : d ≠ 0 := (projectiveEulerAffineMatrix_exists_point x).1
  have hK : K * P = A := projectiveEulerAffineMatrix_square_mul x
  have htr : Matrix.trace ((d⁻¹ • K) * P) = d⁻¹ := by
    rw [Matrix.smul_mul, hK, Matrix.trace_smul, projectiveEulerAffineMatrix_trace, smul_eq_mul, mul_one]
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change (Matrix.trace ((d⁻¹ • K) * P))⁻¹ • ((d⁻¹ • K) * P) +
      (Matrix.trace x.val.2 - 1) • P = x.val.2
    rw [htr, Matrix.smul_mul, hK, inv_inv, smul_inv_smul₀ hd]
    unfold A projectiveEulerAffineMatrix
    rw [add_assoc, ← add_smul]
    have he : (1 - Matrix.trace x.val.2) + (Matrix.trace x.val.2 - 1) = 0 := by ring
    rw [he, zero_smul, add_zero]

lemma projectiveEulerAffineMatrix_graph {n : ℕ} (x : projectiveGraphDomain n) :
    projectiveEulerAffineMatrix (projectiveGraphToEuler x) =
      (Matrix.trace (x.val.1.2.val*x.val.1.1.val))⁻¹ • (x.val.1.2.val*x.val.1.1.val) := by
  unfold projectiveEulerAffineMatrix
  rw [projectiveGraphToEuler_trace]
  change _ + (x.val.2 - 1) • x.val.1.1.val + (1 - x.val.2) • x.val.1.1.val = _
  rw [add_assoc, ← add_smul]
  have he : (x.val.2-1)+(1-x.val.2)=0 := by ring
  rw [he, zero_smul, add_zero]

lemma projectiveEulerToGraph_graphToEuler {n : ℕ} (x : projectiveGraphDomain n) :
    projectiveEulerToGraph (projectiveGraphToEuler x) = x := by
  let P := x.val.1.1.val
  let Q := x.val.1.2.val
  let d := Matrix.trace (Q * P)
  have hd : d ≠ 0 := x.property
  have htr : Matrix.trace (P * Q) = d := Matrix.trace_mul_comm P Q
  have hcorner : Q * (P * Q) = d • Q :=
    (complexProjectiveMatrix_corner x.val.1.2 P).trans (by rw [htr])
  have hnormal : (d⁻¹ • (Q * P)) * (d⁻¹ • (Q * P))ᴴ = conj (d⁻¹) • Q := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, complexProjectiveMatrix_conjTranspose,
      complexProjectiveMatrix_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
      mul_assoc Q P (P * Q), ← mul_assoc P P Q, complexProjectiveMatrix_mul_self,
      hcorner, smul_comm (star d⁻¹) d Q, inv_smul_smul₀ hd]
    rfl
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply Subtype.ext
      rw [projectiveEulerToGraph_val, projectiveEulerAffineMatrix_graph]
      change (Matrix.trace ((d⁻¹ • (Q*P)) * (d⁻¹ • (Q*P))ᴴ))⁻¹ •
        ((d⁻¹ • (Q*P)) * (d⁻¹ • (Q*P))ᴴ) = Q
      rw [hnormal, Matrix.trace_smul, complexProjectiveMatrix_trace, smul_eq_mul, mul_one]
      exact inv_smul_smul₀ (star_ne_zero.mpr (inv_ne_zero hd)) Q
  · exact projectiveGraphToEuler_trace x

lemma projectiveMatrixTrace_continuous {n : ℕ} :
    Continuous (Matrix.trace : Matrix (Fin n) (Fin n) ℂ → ℂ) := by
  exact continuous_finsetSum _ (fun i _ => continuous_id.matrix_elem i i)

lemma projectiveMatrixConjTranspose_continuous {n : ℕ} :
    Continuous (Matrix.conjTranspose : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) := by
  apply continuous_matrix
  intro i j
  exact Complex.continuous_conj.comp (continuous_id.matrix_elem j i)

lemma projectiveGraphDomain_isOpen (n : ℕ) :
    IsOpen {x : (ComplexProjectiveSpace n × ComplexProjectiveSpace n) × ℂ |
      Matrix.trace (x.1.2.val * x.1.1.val) ≠ 0} := by
  have hP : Continuous (fun x : (ComplexProjectiveSpace n × ComplexProjectiveSpace n) × ℂ => x.1.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hQ : Continuous (fun x : (ComplexProjectiveSpace n × ComplexProjectiveSpace n) × ℂ => x.1.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  exact isOpen_ne_fun (projectiveMatrixTrace_continuous.comp (hQ.mul hP)) continuous_const

lemma projectiveGraphToEuler_continuous (n : ℕ) :
    Continuous (projectiveGraphToEuler (n:=n)) := by
  have hP : Continuous (fun x : projectiveGraphDomain n => x.val.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
  have hQ : Continuous (fun x : projectiveGraphDomain n => x.val.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
  have hQP : Continuous (fun x : projectiveGraphDomain n => x.val.1.2.val*x.val.1.1.val) :=
    (continuous_subtype_val.comp hQ).mul (continuous_subtype_val.comp hP)
  have hD : Continuous (fun x : projectiveGraphDomain n => (Matrix.trace (x.val.1.2.val*x.val.1.1.val))⁻¹) :=
    (projectiveMatrixTrace_continuous.comp hQP).inv₀ fun x => x.property
  have hS : Continuous (fun x : projectiveGraphDomain n => x.val.2) :=
    continuous_snd.comp continuous_subtype_val
  apply Continuous.subtype_mk
  exact hP.prodMk ((hD.smul hQP).add ((hS.sub continuous_const).smul (continuous_subtype_val.comp hP)))

lemma projectiveEulerToGraph_continuous (n : ℕ) :
    Continuous (projectiveEulerToGraph (n:=n)) := by
  have hP : Continuous (fun x : projectiveEulerBundle n => x.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hB : Continuous (fun x : projectiveEulerBundle n => x.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hS : Continuous (fun x : projectiveEulerBundle n => Matrix.trace x.val.2) :=
    projectiveMatrixTrace_continuous.comp hB
  have hA : Continuous (projectiveEulerAffineMatrix (n:=n)) :=
    hB.add ((continuous_const.sub hS).smul (continuous_subtype_val.comp hP))
  have hK : Continuous (fun x : projectiveEulerBundle n =>
      projectiveEulerAffineMatrix x * (projectiveEulerAffineMatrix x)ᴴ) :=
    hA.mul (projectiveMatrixConjTranspose_continuous.comp hA)
  have hD : Continuous (fun x : projectiveEulerBundle n =>
      (Matrix.trace (projectiveEulerAffineMatrix x * (projectiveEulerAffineMatrix x)ᴴ))⁻¹) :=
    (projectiveMatrixTrace_continuous.comp hK).inv₀ fun x => (projectiveEulerAffineMatrix_exists_point x).1
  have hQ : Continuous (fun x : projectiveEulerBundle n => (projectiveEulerToGraph x).val.1.2) := by
    apply Continuous.subtype_mk
    exact hD.smul hK
  apply Continuous.subtype_mk
  exact (hP.prodMk hQ).prodMk hS

def projectiveStableTangentHomeomorph (n : ℕ) : projectiveGraphDomain n ≃ₜ projectiveEulerBundle n where
  toFun := projectiveGraphToEuler
  invFun := projectiveEulerToGraph
  left_inv := projectiveEulerToGraph_graphToEuler
  right_inv := projectiveGraphToEuler_eulerToGraph
  continuous_toFun := projectiveGraphToEuler_continuous n
  continuous_invFun := projectiveEulerToGraph_continuous n

def projectiveGraphDiagonal {n : ℕ} (p : ComplexProjectiveSpace n) : projectiveGraphDomain n :=
  ⟨((p,p),0), by
    change Matrix.trace (p.val*p.val) ≠ 0
    rw [complexProjectiveMatrix_mul_self, complexProjectiveMatrix_trace]
    exact one_ne_zero⟩

lemma projectiveStableTangentHomeomorph_base {n : ℕ} (x : projectiveGraphDomain n) :
    ((projectiveStableTangentHomeomorph n x).val).1 = x.val.1.1 := rfl

lemma projectiveStableTangentHomeomorph_zero {n : ℕ} (p : ComplexProjectiveSpace n) :
    ((projectiveStableTangentHomeomorph n (projectiveGraphDiagonal p)).val).2 = 0 := by
  change (Matrix.trace (p.val*p.val))⁻¹ • (p.val*p.val) + (0-1 : ℂ) • p.val = 0
  rw [complexProjectiveMatrix_mul_self, complexProjectiveMatrix_trace]
  simp

def projectiveEulerFiberCoordinates {n : ℕ} (p : ComplexProjectiveSpace n) (v : UnitComplexVector n)
    (hv : complexProjectiveProjection n v = p) :
    {B : Matrix (Fin n) (Fin n) ℂ // B * p.val = B} ≃ (Fin n → ℂ) where
  toFun B := B.val *ᵥ v.val
  invFun w := ⟨vecMulVec w (fun i => conj (v.val i)), by
    have he := congrArg Subtype.val hv
    change complexLineProjectionMatrix v = p.val at he
    rw [← he, complexLineProjectionMatrix_vecMulVec, vecMulVec_mul_vecMulVec,
      unitComplexVector_dotProduct, one_smul]⟩
  left_inv B := by
    have he := congrArg Subtype.val hv
    change complexLineProjectionMatrix v = p.val at he
    apply Subtype.ext
    change vecMulVec (B.val *ᵥ v.val) (fun i => conj (v.val i)) = B.val
    rw [← mul_vecMulVec, ← complexLineProjectionMatrix_vecMulVec, he, B.property]
  right_inv w := by
    change vecMulVec w (fun i => conj (v.val i)) *ᵥ v.val = w
    rw [vecMulVec_mulVec, unitComplexVector_dotProduct, MulOpposite.op_one, one_smul]

theorem projectiveEulerFiberCoordinates_transition {n : ℕ} (i j : Fin n)
    (p : ↥(complexProjectiveChartDomain n i ∩ complexProjectiveChartDomain n j))
    (B : {B : Matrix (Fin n) (Fin n) ℂ // B * p.val.val = B}) :
    projectiveEulerFiberCoordinates p.val (complexProjectiveChartLift j ⟨p.val,p.property.2⟩)
      (complexProjectiveChartLift_section j _) B =
      (complexProjectiveTransitionCircle i j p : ℂ) •
        projectiveEulerFiberCoordinates p.val (complexProjectiveChartLift i ⟨p.val,p.property.1⟩)
          (complexProjectiveChartLift_section i _) B := by
  change B.val *ᵥ (complexProjectiveChartLift j ⟨p.val,p.property.2⟩).val =
    (complexProjectiveTransitionCircle i j p : ℂ) •
      (B.val *ᵥ (complexProjectiveChartLift i ⟨p.val,p.property.1⟩).val)
  rw [← complexProjectiveTransitionCircle_section i j p]
  exact Matrix.mulVec_smul B.val (complexProjectiveTransitionCircle i j p : ℂ)
    (complexProjectiveChartLift i ⟨p.val,p.property.1⟩).val

def projectiveEulerChartSet {n : ℕ} (i : Fin n) : Set (projectiveEulerBundle n) :=
  fun x => x.val.1 ∈ complexProjectiveChartDomain n i

lemma projectiveEulerChartSet_isOpen {n : ℕ} (i : Fin n) : IsOpen (projectiveEulerChartSet i) :=
  (complexProjectiveChartDomain_open n i).preimage (continuous_fst.comp continuous_subtype_val)

def projectiveEulerChartHomeomorph {n : ℕ} (i : Fin n) :
    projectiveEulerChartSet i ≃ₜ (complexProjectiveChartDomain n i × (Fin n → ℂ)) where
  toFun x := (⟨x.val.val.1,x.property⟩,
    projectiveEulerFiberCoordinates x.val.val.1
      (complexProjectiveChartLift i ⟨x.val.val.1,x.property⟩) (complexProjectiveChartLift_section i _)
      ⟨x.val.val.2,x.val.property⟩)
  invFun y :=
    let B := (projectiveEulerFiberCoordinates y.1.val (complexProjectiveChartLift i y.1)
      (complexProjectiveChartLift_section i y.1)).symm y.2
    ⟨⟨(y.1.val,B.val),B.property⟩,y.1.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · let e := projectiveEulerFiberCoordinates x.val.val.1
        (complexProjectiveChartLift i ⟨x.val.val.1,x.property⟩) (complexProjectiveChartLift_section i _)
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x.val.val.2,x.val.property⟩)
  right_inv y := by
    apply Prod.ext
    · rfl
    · exact (projectiveEulerFiberCoordinates y.1.val (complexProjectiveChartLift i y.1)
        (complexProjectiveChartLift_section i y.1)).apply_symm_apply y.2
  continuous_toFun := by
    have hval : Continuous (fun x : projectiveEulerChartSet i => x.val) := continuous_subtype_val
    have hprod : Continuous (fun x : projectiveEulerChartSet i => x.val.val) :=
      continuous_subtype_val.comp hval
    have hp : Continuous (fun x : projectiveEulerChartSet i =>
        (⟨x.val.val.1,x.property⟩ : complexProjectiveChartDomain n i)) :=
      (continuous_fst.comp hprod).subtype_mk _
    have hB : Continuous (fun x : projectiveEulerChartSet i => x.val.val.2) :=
      continuous_snd.comp hprod
    have hv : Continuous (fun x : projectiveEulerChartSet i =>
        (complexProjectiveChartLift i ⟨x.val.val.1,x.property⟩).val) :=
      continuous_subtype_val.comp ((complexProjectiveChartLift_continuous i).comp hp)
    exact hp.prodMk (hB.matrix_mulVec hv)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hv : Continuous (fun y : complexProjectiveChartDomain n i × (Fin n → ℂ) =>
        fun j => conj ((complexProjectiveChartLift i y.1).val j)) := by
      apply continuous_pi
      intro j
      exact Complex.continuous_conj.comp ((continuous_apply j).comp
        (continuous_subtype_val.comp ((complexProjectiveChartLift_continuous i).comp continuous_fst)))
    exact (continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd.matrix_vecMulVec hv)

end Novikov
