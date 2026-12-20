module

public import Novikov.BottMatrixRepeat
public import Novikov.BottSurjectivityReduction
public import Novikov.BottDoubleSphere

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct nonZeroDivisors
open Matrix

namespace Novikov.BottIndex

open BottPeriodicity

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]

local notation "S" => Cut.Sphere
local notation "A" => C(S,R)
local notation "B" => C(S,A)

local instance ampContinuousStarA : ContinuousStar A :=
  ⟨by apply ContinuousMap.continuous_of_continuous_uncurry; exact continuous_star.comp continuous_eval⟩

local instance ampMatrixTopology (T : Type*) [NormedRing T] (n : ℕ) :
    TopologicalSpace (Matrix (Fin n) (Fin n) T) :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
      (Matrix.linftyOpNormedRing : NormedRing (Matrix (Fin n) (Fin n) T))))))

local instance ampMatrixStar (T : Type*) [NormedRing T] [StarRing T] [ContinuousStar T] (n : ℕ) :
    ContinuousStar (Matrix (Fin n) (Fin n) T) :=
  inferInstanceAs (@ContinuousStar (Matrix (Fin n) (Fin n) T) instTopologicalSpaceMatrix inferInstance)

local notation "D" n => Matrix (Fin n) (Fin n) R

def repeatNestedStar (n : ℕ) : B →⋆ₙ+* C(S,C(S,D n)) :=
  functionStarMap S (repeatFunctionStar n) (repeatFunctionStar_continuous n)

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] in
theorem repeatNestedStar_swap (n : ℕ) :
    (repeatNestedStar (R:=R) n).comp (sphereSwapEquiv (R:=R)).toNonUnitalStarRingHom=
      (sphereSwapEquiv (R:=D n)).toNonUnitalStarRingHom.comp (repeatNestedStar n) := by
  ext a x y i j
  rfl

omit [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] in
theorem repeatFunctionStar_smul (n : ℕ) (c : ℂ) (a : A) :
    repeatFunctionStar n (c • a)=c • repeatFunctionStar n a := by
  apply ContinuousMap.ext
  intro x
  exact diagonalRepeatStar_smul n c (a x)

omit [NormedAlgebra ℝ R] [StarModule ℝ R] in
theorem repeatNestedStar_betaExterior (n : ℕ) {δ : ℝ} (hδ : 0<δ) (x : Witt A) :
    Witt.map (repeatNestedStar n) (betaExterior A hδ x)=
      betaExterior C(S,D n) hδ (Witt.map (repeatFunctionStar n) x) :=
  DFunLike.congr_fun (betaExterior_natural (R:=A) («D»:=C(S,D n))
    (repeatFunctionStar n) (repeatFunctionStar_continuous n) (repeatFunctionStar_smul n) hδ) x

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] in
theorem sectionMatrixEquiv_continuous (n : ℕ) :
    Continuous (Cut.sectionMatrixEquiv (Y:=S) (R:=R) (d:=Fin n)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_matrix
  intro i j
  change Continuous (fun w : Matrix (Fin n) (Fin n) A × S => w.1 i j w.2)
  have hc : Continuous (fun w : Matrix (Fin n) (Fin n) A × S => w.1 i j) :=
    ((continuous_apply j : Continuous (fun x : Fin n→A => x j)).comp
      (continuous_apply i : Continuous (fun x : Matrix (Fin n) (Fin n) A => x i))).comp
        (continuous_fst : Continuous (Prod.fst : Matrix (Fin n) (Fin n) A × S → Matrix (Fin n) (Fin n) A))
  exact (continuous_eval : Continuous (fun w : A×S =>w.1 w.2)).comp (hc.prodMk continuous_snd)

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] in
theorem repeatNestedStar_factor (n : ℕ) :
    repeatNestedStar (R:=R) n=
      (functionStarMap S (Cut.sectionMatrixEquiv (Y:=S) (R:=R) (d:=Fin n)).toNonUnitalStarRingHom
        (sectionMatrixEquiv_continuous n)).comp
        ((Cut.sectionMatrixEquiv (Y:=S) (R:=A) (d:=Fin n)).toNonUnitalStarRingHom.comp (diagonalRepeatStar n)) := by
  ext a x y i j
  change diagonalRepeatStar n (a x y) i j=((diagonalRepeatStar n a) i j x) y
  by_cases he : i=j <;> simp [diagonalRepeatStar_apply,he]

omit [NormedAlgebra ℂ R] [StarModule ℂ R] in
theorem repeatNestedStar_kills (n : ℕ) (k : Fin n) (w : Witt B) (hw : n • w=0) :
    Witt.map (repeatNestedStar n) w=0 := by
  have h := flatten_repeatClass n w
  rw [hw] at h
  have he := DFunLike.congr_fun (Witt.corner_comp_flatten (R:=B) k)
    (Witt.map (diagonalRepeatStar n) w)
  change Witt.map (cornerHom k) (Witt.flatten B (Fin n) (Witt.map (diagonalRepeatStar n) w))=
    Witt.map (diagonalRepeatStar n) w at he
  rw [h,map_zero] at he
  rw [repeatNestedStar_factor,Witt.map_comp,AddMonoidHom.comp_apply,Witt.map_comp,AddMonoidHom.comp_apply,← he,map_zero,map_zero]

omit [NormedAlgebra ℂ R] [StarModule ℂ R] in
theorem repeatFunctionStar_corner (n : ℕ) (k : Fin n) (w : Witt A) :
    Witt.map (repeatFunctionStar n) w=Witt.map (sphereCornerStar k) (n • w) := by
  have h := flatten_repeatClass n w
  have he := DFunLike.congr_fun (Witt.corner_comp_flatten (R:=A) k)
    (Witt.map (diagonalRepeatStar n) w)
  change Witt.map (cornerHom k) (Witt.flatten A (Fin n) (Witt.map (diagonalRepeatStar n) w))=
    Witt.map (diagonalRepeatStar n) w at he
  rw [h] at he
  rw [← repeatFunctionStar_eq,sphereCornerStar_eq,Witt.map_comp,Witt.map_comp,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,he]

theorem beta_preimage_descends_repeat (n : ℕ) (k : Fin n) {δ : ℝ} (hδ : 0<δ) (w : Witt A)
    (x : RationalWitt (D n))
    (hx : betaRational (D n) hδ x=(1:ℚ) ⊗ₜ[ℤ] Witt.map (repeatFunctionStar n) w) :
    ∃ y : RationalWitt R, betaRational R hδ y=(1:ℚ) ⊗ₜ[ℤ] w := by
  let E := RationalWitt.matrixCornerEquiv (R:=R) k
  let x₀ := E.symm x
  have hE : RationalWitt.map (cornerHom k) x₀=x := by
    rw [← RationalWitt.matrixCornerEquiv_toLinearMap]
    exact E.apply_symm_apply x
  have hn := DFunLike.congr_fun (betaRational_natural (cornerHom (R:=R) k)
    (continuous_cornerHom k) (cornerHom_smul_complex k) hδ) x₀
  change RationalWitt.map (sphereCornerStar k) (betaRational R hδ x₀)=
    betaRational (D n) hδ (RationalWitt.map (cornerHom k) x₀) at hn
  rw [hE,hx,repeatFunctionStar_corner n k,← RationalWitt.map_tmul] at hn
  have hz := sphereCornerStar_injective (R:=R) k hn
  let s : ℤ⁰ := ⟨(n:ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)))⟩
  let : IsLocalization ℤ⁰ ℚ := Rat.isFractionRing
  let mR := TensorProduct.mk ℤ ℚ (Witt R) 1
  let mS := TensorProduct.mk ℤ ℚ (Witt A) 1
  have : IsLocalizedModule ℤ⁰ mR := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  have : IsLocalizedModule ℤ⁰ mS := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  have hu : IsUnit (algebraMap ℤ (Module.End ℤ (RationalWitt R)) (s:ℤ)) := IsLocalizedModule.map_units mR s
  obtain ⟨y,hy⟩ := (Module.End.isUnit_iff _).mp hu |>.surjective x₀
  refine ⟨y,IsLocalizedModule.smul_injective mS s ?_⟩
  change (s : ℤ) • betaRational R hδ y=(s : ℤ) • ((1:ℚ)⊗ₜ[ℤ] w)
  rw [← map_smul,show (s:ℤ) • y=x₀ from hy,hz,← TensorProduct.tmul_smul]
  rfl

end Novikov.BottIndex
