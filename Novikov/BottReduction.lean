module

public import Novikov.BottPeriodicity
public import Novikov.BottIndex
public import Novikov.WittStableContinuity

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct nonZeroDivisors
open Matrix

namespace Novikov.BottIndex

section MatrixForm

variable {R d : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
    [Fintype d] [DecidableEq d]

def oneProdEquiv (d : Type*) : Fin 1 × d ≃ d where
  toFun := Prod.snd
  invFun i := (0,i)
  left_inv z := by rcases z with ⟨i,j⟩; fin_cases i; rfl
  right_inv _ := rfl

omit [Algebra ℝ R] [StarModule ℝ R] in
theorem oneDim_flatten (p J : Matrix d d R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) :
    ((oneDimForm p J hp hJ hJJ hpJ).flatten).reindex (oneProdEquiv d)=
      HermitianFormData.projectionForm p J hp hJ hJJ hpJ := by
  apply HermitianFormData.ext'
  · ext i j
    rfl
  · ext i j
    change (diagonal (fun _ : Fin 1 => J)*diagonal (fun _ : Fin 1 => p)) 0 0 i j=(J*p) i j
    rw [Matrix.diagonal_mul_diagonal]
    rfl
  · ext i j
    change (diagonal (fun _ : Fin 1 => p)*diagonal (fun _ : Fin 1 => J)) 0 0 i j=(p*J) i j
    rw [Matrix.diagonal_mul_diagonal]
    rfl

omit [Algebra ℝ R] [StarModule ℝ R] in
theorem oneDim_flatten_class (p J : Matrix d d R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) :
    Witt.flatten R d (Witt.ofData (oneDimForm p J hp hJ hJJ hpJ)) =
      Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ hpJ) := by
  rw [Witt.flatten_ofData]
  have h := Witt.ofData_isometry _ _ ((oneDimForm p J hp hJ hJJ hpJ).flatten.reindexIsometry (oneProdEquiv d))
  rwa [oneDim_flatten] at h

omit [Algebra ℝ R] [StarModule ℝ R] in
theorem oneDim_corner_class (k : d) (p J : Matrix d d R) (hp : p*p=p) (hJ : Jᴴ=J)
    (hJJ : J*J=1) (hpJ : pᴴ*J=J*p) :
    Witt.ofData (oneDimForm p J hp hJ hJJ hpJ)=
      Witt.map (cornerHom k) (Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ hpJ)) := by
  rw [← oneDim_flatten_class p J hp hJ hJJ hpJ]
  have h := DFunLike.congr_fun (Witt.corner_comp_flatten (R:=R) k)
    (Witt.ofData (oneDimForm p J hp hJ hJJ hpJ))
  exact h.symm

end MatrixForm

section Rational

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R]
    [StarModule ℂ R] [ContinuousStar R]

theorem betaRational_injective_of_integralForms {δ : ℝ} (hδ : 0<δ)
    (h : ∀ b : HermitianForm R, BottPeriodicity.betaExterior R hδ (Witt.of b)=0 →
      RationalWitt.of b=0) :
    Function.Injective (BottPeriodicity.betaRational R hδ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let : IsLocalization ℤ⁰ ℚ := Rat.isFractionRing
  let mi := TensorProduct.mk ℤ ℚ (Witt R) 1
  have : IsLocalizedModule ℤ⁰ mi := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalizedModule.surj ℤ⁰ mi x
  change (s : ℤ) • x=(1:ℚ) ⊗ₜ[ℤ] a at hs
  have heq := congrArg (BottPeriodicity.betaRational R hδ) hs
  rw [map_smul,hx,smul_zero,BottPeriodicity.betaRational_tmul] at heq
  let mt := TensorProduct.mk ℤ ℚ (Witt C(Cut.Sphere,R)) 1
  have : IsLocalizedModule ℤ⁰ mt := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_zero_iff ℤ⁰ (f:=mt)).mp heq.symm
  have hz : BottPeriodicity.betaExterior R hδ ((t:ℤ) • a)=0 := by
    rw [map_zsmul]
    exact ht
  obtain ⟨b,hb⟩ := Witt.exists_form ((t:ℤ) • a)
  have hb₀ : RationalWitt.of b=0 := h b (by rwa [hb])
  apply IsLocalizedModule.smul_injective mi s
  apply IsLocalizedModule.smul_injective mi t
  change (t:ℤ) • ((s:ℤ) • x)=(t:ℤ) • ((s:ℤ) • 0)
  rw [hs,← TensorProduct.tmul_smul,← hb,smul_zero,smul_zero]
  exact hb₀

end Rational

section FreeHyperbolicReduction

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]

theorem betaRational_injective_of_freeHyperbolicIntegral {δ : ℝ} (hδ : 0<δ)
    (h : ∀ (d : Type) [Fintype d] [DecidableEq d]
      (p : Matrix (d⊕d) (d⊕d) R) (hp : p*p=p)
      (hpJ : pᴴ*freeHyperbolicPairing=freeHyperbolicPairing*p),
      BottPeriodicity.betaExterior R hδ
        (Witt.ofData (HermitianFormData.projectionForm p freeHyperbolicPairing hp
          freeHyperbolicPairing_star freeHyperbolicPairing_sq hpJ))=0 →
      (1:ℚ) ⊗ₜ[ℤ] Witt.ofData (HermitianFormData.projectionForm p freeHyperbolicPairing hp
        freeHyperbolicPairing_star freeHyperbolicPairing_sq hpJ)=0) :
    Function.Injective (BottPeriodicity.betaRational R hδ) := by
  apply betaRational_injective_of_integralForms hδ
  intro b hb
  let d := Fin b.size ⊕ Fin 1
  let b' : HermitianFormData R d := b.data.orthogonalSum (HermitianFormData.zeroForm (Fin 1))
  have hb' : Witt.ofData b'=Witt.of b := by
    change Witt.ofData (b.data.orthogonalSum (HermitianFormData.zeroForm (Fin 1)))=_
    rw [Witt.ofData_sum,Witt.ofData_zeroForm,add_zero,Witt.ofData_fin]
  obtain ⟨p,hp,hpJ,⟨e⟩⟩ := HermitianFormData.exists_freeProjection b'
  have hclass : Witt.ofData (HermitianFormData.projectionForm p freeHyperbolicPairing hp
      freeHyperbolicPairing_star freeHyperbolicPairing_sq hpJ)=Witt.of b :=
    (Witt.ofData_isometry _ _ e).symm.trans hb'
  have hz := h d p hp hpJ (by rwa [hclass])
  rw [hclass] at hz
  exact hz

end FreeHyperbolicReduction

end Novikov.BottIndex
