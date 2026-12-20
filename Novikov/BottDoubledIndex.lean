module

public import Novikov.BottMixedIndex
public import Novikov.BottLoopPair

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval
open Matrix Bost

namespace Novikov.BottIndex

section Evaluation

variable {A ι : Type*} [NormedRing A] [Fintype ι] [DecidableEq ι]

def loopMatrixEval (b : Matrix ι ι C(LoopCircle,A)) : C(LoopCircle,Matrix ι ι A) :=
  ⟨fun t i j => b i j t,continuous_matrix fun i j => (b i j).continuous⟩

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_loopMatrixEval : Continuous (loopMatrixEval (A:=A) (ι:=ι)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_matrix
  intro i j
  exact continuous_eval.comp ((continuous_fst.matrix_elem i j).prodMk continuous_snd)

omit [Fintype ι] in
theorem loopMatrixEval_one : loopMatrixEval (1 : Matrix ι ι C(LoopCircle,A))=1 := by
  ext t i j
  change ((1 : Matrix ι ι C(LoopCircle,A)) i j) t=(1:Matrix ι ι A) i j
  by_cases hij : i=j <;> simp [Matrix.one_apply,hij]

omit [DecidableEq ι] in
theorem loopMatrixEval_mul (a b : Matrix ι ι C(LoopCircle,A)) :
    loopMatrixEval (a*b)=loopMatrixEval a*loopMatrixEval b := by
  ext t i j
  change ((a*b) i j) t=∑ k, a i k t*b k j t
  rw [Matrix.mul_apply,ContinuousMap.sum_apply]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem loopMatrixEval_star [StarRing A] [ContinuousStar A] (a : Matrix ι ι C(LoopCircle,A)) :
    loopMatrixEval (star a) = star (loopMatrixEval a) := by
  ext t i j
  rfl

theorem loopMatrixEval_blockTwo (a b c d : C(LoopCircle,A)) (t : LoopCircle) :
    loopMatrixEval (blockTwo a b c d) t=blockTwo (a t) (b t) (c t) (d t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end Evaluation

section RationalIndex

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]

set_option backward.isDefEq.respectTransparency false

local instance matrixDoubleNormTopology : TopologicalSpace (Matrix (Fin 2) (Fin 2) A) :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing (Matrix (Fin 2) (Fin 2) A))))))

local instance matrixDoubleContinuousStar : ContinuousStar (Matrix (Fin 2) (Fin 2) A) :=
  inferInstanceAs (@ContinuousStar (Matrix (Fin 2) (Fin 2) A) instTopologicalSpaceMatrix inferInstance)

def normLoopMatrixEval (b : Matrix (Fin 2) (Fin 2) C(LoopCircle,A)) :
    C(LoopCircle,Matrix (Fin 2) (Fin 2) A) :=
  ⟨fun t i j => b i j t,continuous_matrix fun i j => (b i j).continuous⟩

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem continuous_normLoopMatrixEval : Continuous (normLoopMatrixEval (A:=A)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_matrix
  intro i j
  exact continuous_eval.comp ((continuous_fst.matrix_elem i j).prodMk continuous_snd)

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem normLoopMatrixEval_one : normLoopMatrixEval (1 : Matrix (Fin 2) (Fin 2) C(LoopCircle,A))=1 := by
  ext t i j
  change ((1 : Matrix (Fin 2) (Fin 2) C(LoopCircle,A)) i j) t=(1:Matrix (Fin 2) (Fin 2) A) i j
  by_cases hij : i=j <;> simp [Matrix.one_apply,hij]

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem normLoopMatrixEval_mul (a b : Matrix (Fin 2) (Fin 2) C(LoopCircle,A)) :
    normLoopMatrixEval (a*b)=normLoopMatrixEval a*normLoopMatrixEval b := by
  ext t i j
  change ((a*b) i j) t=∑ k, a i k t*b k j t
  rw [Matrix.mul_apply,ContinuousMap.sum_apply]
  rfl

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℂ A] [StarModule ℝ A] in
theorem normLoopMatrixEval_star (a : Matrix (Fin 2) (Fin 2) C(LoopCircle,A)) :
    normLoopMatrixEval (star a) = star (normLoopMatrixEval a) := by
  ext t i j
  rfl

omit [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem normLoopMatrixEval_blockTwo (a b c d : C(LoopCircle,A)) (t : LoopCircle) :
    normLoopMatrixEval (blockTwo a b c d) t=blockTwo (a t) (b t) (c t) (d t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def monomialRelativePair (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p) : RelativePair (ContinuousMap.const LoopCircle J) := by
  refine ⟨(evalLaurent (monomial p 1),evalLaurent (monomial p (-1))),?_,?_,?_⟩
  · rw [← evalLaurent_mul,monomial_mul_inverse p hp 1,evalLaurent_one]
  · rw [← evalLaurent_mul,show monomial p (-1)*monomial p 1=1 by simpa using monomial_mul_inverse p hp (-1),evalLaurent_one]
  · ext t
    have h : J*star (evalLaurent (monomial p 1) t)*J=evalLaurent (monomial p (-1)) t := by
      rw [← evalLaurent_sharp,sharpLaurent_monomial J p hJ hJJ hpJ]
    have hi : evalLaurent (monomial p (-1)) t*evalLaurent (monomial p 1) t=1 := by
      rw [← ContinuousMap.mul_apply,← evalLaurent_mul,
        show monomial p (-1)*monomial p 1=1 by simpa using monomial_mul_inverse p hp (-1),evalLaurent_one]
      rfl
    change star (evalLaurent (monomial p 1) t)*J*evalLaurent (monomial p 1) t=J
    calc
      _ = (J*J)*star (evalLaurent (monomial p 1) t)*J*evalLaurent (monomial p 1) t := by rw [hJJ,one_mul]
      _ = J*(J*star (evalLaurent (monomial p 1) t)*J)*evalLaurent (monomial p 1) t := by noncomm_ring
      _ = J := by rw [h,mul_assoc,hi,mul_one]

omit [NormedAlgebra ℝ A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] in
theorem mixedMonomial_eval (p q : A) (t : LoopCircle) :
    evalLaurent (mixedMonomial p q) t =
      1-p-q+fourier 1 t • p+fourier (-1) t • q := by
  rw [mixedMonomial,evalLaurent_sub,evalLaurent_add,ContinuousMap.sub_apply,ContinuousMap.add_apply,
    evalLaurent_monomial_apply,evalLaurent_monomial_apply,evalLaurent_one,ContinuousMap.one_apply]
  abel

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem double_monomial_eval (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) :
    normLoopMatrixEval (RelativePair.double (monomialRelativePair p J hp hJ hJJ hpJ)).u=
      evalLaurent (mixedMonomial (blockTwo p 0 0 0) (blockTwo 0 0 0 p)) := by
  ext t : 1
  change normLoopMatrixEval (blockTwo (evalLaurent (monomial p 1)) 0 0 (evalLaurent (monomial p (-1)))) t=_
  rw [normLoopMatrixEval_blockTwo]
  have hm := mixedMonomial_eval (blockTwo p 0 0 0) (blockTwo 0 0 0 p) t
  rw [hm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockTwo,evalLaurent_monomial_apply]

theorem doubled_monomial_witt_zero (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
    (hpJ : star p*J=J*p)
    (h : Path (RelativePair.double (monomialRelativePair p J hp hJ hJJ hpJ))
      (RelativePair.one (RelativePair.negativePairing (ContinuousMap.const LoopCircle J)))) :
    (1:ℚ) ⊗ₜ[ℤ] (Witt.ofData (oneDimForm p J hp hJ hJJ hpJ))=0 := by
  let P : Matrix (Fin 2) (Fin 2) A := blockTwo p 0 0 0
  let Q : Matrix (Fin 2) (Fin 2) A := blockTwo 0 0 0 p
  let K : Matrix (Fin 2) (Fin 2) A := blockTwo J 0 0 (-J)
  have hP : P*P=P := by simp [P,blockTwo_mul,hp]
  have hQ : Q*Q=Q := by simp [Q,blockTwo_mul,hp]
  have hPQ : P*Q=0 := by
    change blockTwo _ _ _ _ * blockTwo _ _ _ _ = (0 : Matrix (Fin 2) (Fin 2) A)
    rw [blockTwo_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockTwo]
  have hQP : Q*P=0 := by
    change blockTwo _ _ _ _ * blockTwo _ _ _ _ = (0 : Matrix (Fin 2) (Fin 2) A)
    rw [blockTwo_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockTwo]
  have hK : star K=K := by simp [K,blockTwo_star,hJ]
  have hKK : K*K=1 := by simp [K,blockTwo_mul,hJJ,blockTwo_one]
  have hPK : star P*K=K*P := by simp [P,K,blockTwo_star,blockTwo_mul,hpJ]
  have hQK : star Q*K=K*Q := by simp [Q,K,blockTwo_star,blockTwo_mul,hpJ]
  let f : I → C(LoopCircle,Matrix (Fin 2) (Fin 2) A) := fun s => normLoopMatrixEval (h s).u
  let g : I → C(LoopCircle,Matrix (Fin 2) (Fin 2) A) := fun s => normLoopMatrixEval (h s).v
  have hf : Continuous f := continuous_normLoopMatrixEval.comp (RelativePair.continuous_u.comp h.continuous)
  have hfg (s : I) (t : LoopCircle) : f s t*g s t=1 ∧ g s t*f s t=1 := by
    have h₁ := congrArg (fun a => normLoopMatrixEval a t) (h s).uv
    have h₂ := congrArg (fun a => normLoopMatrixEval a t) (h s).vu
    simpa only [normLoopMatrixEval_mul,normLoopMatrixEval_one,ContinuousMap.mul_apply,ContinuousMap.one_apply,f,g] using And.intro h₁ h₂
  have hfk (s : I) (t : LoopCircle) : star (f s t)*K*(f s t)=K := by
    have hh := congrArg (fun a => normLoopMatrixEval a t) (h s).unitary
    have hJ' : normLoopMatrixEval (RelativePair.negativePairing (ContinuousMap.const LoopCircle J)) t=K := by
      rw [RelativePair.negativePairing,normLoopMatrixEval_blockTwo]
      rfl
    simpa only [normLoopMatrixEval_mul,normLoopMatrixEval_star,ContinuousMap.mul_apply,ContinuousMap.star_apply,hJ',f] using hh
  have hsharp (s : I) (t : LoopCircle) : K*star (f s t)*K=g s t := by
    calc
      _ = K*star (f s t)*K*(f s t*g s t) := by rw [(hfg s t).1,mul_one]
      _ = K*(star (f s t)*K*f s t)*g s t := by noncomm_ring
      _ = _ := by rw [hfk,hKK,one_mul]
  have hf₀ : f 0=evalLaurent (mixedMonomial P Q) := by
    change normLoopMatrixEval (h 0).u=_
    rw [h.source]
    exact double_monomial_eval p J hp hJ hJJ hpJ
  have hf₁ : f 1=1 := by
    change normLoopMatrixEval (h 1).u=1
    rw [h.target]
    exact normLoopMatrixEval_one
  have he := witt_eq_mixed_of_continuous_unitary_path K P Q hK hKK hP hQ hPQ hQP hPK hQK f hf
    (fun s t => by rw [hsharp,(hfg s t).2])
    (fun s t => by rw [hsharp,(hfg s t).1]) hf₀ hf₁
  let a := oneDimForm p J hp hJ hJJ hpJ
  have hp₁ : P=cornerHom (0:Fin 2) p := by
    change blockTwo p 0 0 0=Matrix.single (0:Fin 2) 0 p
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockTwo,Matrix.single]
  have hq₁ : Q=cornerHom (1:Fin 2) p := by
    change blockTwo 0 0 0 p=Matrix.single (1:Fin 2) 1 p
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockTwo,Matrix.single]
  have hp₂ : K*P=cornerHom (0:Fin 2) (J*p) := by
    change blockTwo J 0 0 (-J)*blockTwo p 0 0 0=Matrix.single (0:Fin 2) 0 (J*p)
    rw [blockTwo_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockTwo,Matrix.single]
  have hp₃ : P*K=cornerHom (0:Fin 2) (p*J) := by
    change blockTwo p 0 0 0*blockTwo J 0 0 (-J)=Matrix.single (0:Fin 2) 0 (p*J)
    rw [blockTwo_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockTwo,Matrix.single]
  have hq₂ : K*Q=cornerHom (1:Fin 2) (-(J*p)) := by
    change blockTwo J 0 0 (-J)*blockTwo 0 0 0 p=Matrix.single (1:Fin 2) 1 (-(J*p))
    rw [blockTwo_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockTwo,Matrix.single]
  have hq₃ : Q*K=cornerHom (1:Fin 2) (-(p*J)) := by
    change blockTwo 0 0 0 p*blockTwo J 0 0 (-J)=Matrix.single (1:Fin 2) 1 (-(p*J))
    rw [blockTwo_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockTwo,Matrix.single]
  have ha : oneDimForm P K hP hK hKK hPK=a.map (cornerHom (0:Fin 2)) := by
    apply HermitianFormData.ext'
    · ext i j : 1
      fin_cases i
      fin_cases j
      exact hp₁
    · ext i j : 1
      fin_cases i
      fin_cases j
      change (diagonal (fun _ : Fin 1 => K)*diagonal (fun _ : Fin 1 => P)) 0 0 =
        (cornerHom (0:Fin 2)) ((diagonal (fun _ : Fin 1 => J)*diagonal (fun _ : Fin 1 => p)) 0 0)
      rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
      exact hp₂
    · ext i j : 1
      fin_cases i
      fin_cases j
      change (diagonal (fun _ : Fin 1 => P)*diagonal (fun _ : Fin 1 => K)) 0 0 =
        (cornerHom (0:Fin 2)) ((diagonal (fun _ : Fin 1 => p)*diagonal (fun _ : Fin 1 => J)) 0 0)
      rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
      exact hp₃
  have hb : oneDimForm Q K hQ hK hKK hQK=a.negative.map (cornerHom (1:Fin 2)) := by
    apply HermitianFormData.ext'
    · ext i j : 1
      fin_cases i
      fin_cases j
      exact hq₁
    · ext i j : 1
      fin_cases i
      fin_cases j
      change (diagonal (fun _ : Fin 1 => K)*diagonal (fun _ : Fin 1 => Q)) 0 0 =
        (cornerHom (1:Fin 2)) (-((diagonal (fun _ : Fin 1 => J)*diagonal (fun _ : Fin 1 => p)) 0 0))
      rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
      exact hq₂
    · ext i j : 1
      fin_cases i
      fin_cases j
      change (diagonal (fun _ : Fin 1 => Q)*diagonal (fun _ : Fin 1 => K)) 0 0 =
        (cornerHom (1:Fin 2)) (-((diagonal (fun _ : Fin 1 => p)*diagonal (fun _ : Fin 1 => J)) 0 0))
      rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
      exact hq₃
  rw [ha,hb,← Witt.map_ofData,← Witt.map_ofData] at he
  have he' := congrArg (Witt.flatten A (Fin 2)) he
  change (Witt.flatten A (Fin 2)).comp (Witt.map (cornerHom (0:Fin 2))) (Witt.ofData a)=
    (Witt.flatten A (Fin 2)).comp (Witt.map (cornerHom (1:Fin 2))) (Witt.ofData a.negative) at he'
  rw [Witt.flatten_comp_corner,Witt.flatten_comp_corner,AddMonoidHom.id_apply,AddMonoidHom.id_apply,Witt.ofData_negative] at he'
  let x : RationalWitt A := (1:ℚ) ⊗ₜ[ℤ] Witt.ofData a
  have hx : x=-x := by
    change (1:ℚ) ⊗ₜ[ℤ] Witt.ofData a=-((1:ℚ) ⊗ₜ[ℤ] Witt.ofData a)
    rw [← TensorProduct.tmul_neg,← he']
  have h2 : (2:ℚ) • x=0 := by
    rw [show (2:ℚ)=1+1 by norm_num,add_smul]
    simp only [one_smul]
    calc
      x+x = -x+x := congrArg (fun y => y+x) hx
      _=0 := neg_add_cancel x
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

end RationalIndex

end Novikov.BottIndex
