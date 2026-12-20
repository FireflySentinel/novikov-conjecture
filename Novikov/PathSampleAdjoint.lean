module

public import NovikovDefinitions.ProjectionMesh
public import Novikov.PathDegree
public import Novikov.PathSampling

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open MeasureTheory Function Set
open scoped Classical Matrix.Norms.Operator

variable {G : Type*} [Group G] {ι : Type*} [Fintype ι]

def HomogeneousMatrix (deg : ι → ZMod 2) (k : ZMod 2) (M : Matrix ι ι ℝ) : Prop :=
  ∀ i j, deg i ≠ deg j+k → M i j=0

def SmoothedWord.parityDegree (w : SmoothedWord G) : ZMod 2 :=
  (degreeChange w.letters : ZMod 2) + w.outer

theorem SmoothedWord.output_degree (w : SmoothedWord G) (J : w.Monomial) :
    (w.output J).degree = (J.card : ZMod 2) := by
  rw [SmoothedWord.output,RowIndex.degree,RowIndex.ofPath_monomial,Finset.card_map]

omit [Fintype ι] in
theorem SmoothedWord.sampledRows_homogeneous (w : SmoothedWord G) (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (cells : ι → Set (RowIndex G)) (points : ι → RowIndex G) (hw : w.valid)
    (hC : ∀ j, MeasurableSet (cells j))
    (hdegree : ∀ j z, z ∈ cells j → z.degree=(points j).degree) :
    HomogeneousMatrix (fun j => (points j).degree) w.parityDegree (w.sampledRows C weight cells points) := by
  intro i j h
  rw [w.sampledRows_apply C weight cells points hC]
  apply Finset.sum_eq_zero
  intro J _
  by_cases hJ : w.output J ∈ cells j
  · rw [ite_eq_left hJ]
    have hz : w.rowCoefficient C (points i) J = 0 := by
      by_contra hz
      apply h
      have he := w.rowCoefficient_degree C (points i) J hw hz
      have hh := congrArg (fun x : ℤ => (x:ZMod 2)) he
      push_cast at hh
      change (points i).degree = (points j).degree + w.parityDegree
      rw [← hdegree j (w.output J) hJ,w.output_degree]
      unfold SmoothedWord.parityDegree RowIndex.degree
      simpa [add_assoc] using hh
    simp [SmoothedWord.weightedRowCoefficient,hz]
  · rw [ite_eq_right hJ]

section Adjoint

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A]
  [DecidableEq ι]

def rightParity (deg : ι → ZMod 2) (k : ZMod 2) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
    Matrix.of fun i j => paritySign (k * deg j) * M i j

def leftParity (deg : ι → ZMod 2) (k : ZMod 2) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
    Matrix.of fun i j => paritySign (k * deg i) * M i j

theorem zmod2_cases (a : ZMod 2) : a=0 ∨ a=1 := by
  fin_cases a
  · left; rfl
  · right; rfl

theorem paritySign_mul (a b : ZMod 2) :
    paritySign a * paritySign b = paritySign (a+b) := by
  rcases zmod2_cases a with rfl|rfl <;> rcases zmod2_cases b with rfl|rfl <;>
    simp [paritySign,show (1:ZMod 2)+1=0 by decide,show (1:ZMod 2)≠0 by decide]

omit [Fintype ι] [StarRing A] [StarModule ℝ A] [DecidableEq ι] in
theorem signed_eq_smul (deg : ι → ZMod 2) (i : ι × ι) (J : A) :
    Cut.signed deg i J = paritySign (deg i.1*deg i.2) • J := by
  unfold Cut.signed Cut.oddPair
  rcases zmod2_cases (deg i.1) with h|h <;> rcases zmod2_cases (deg i.2) with h'|h' <;>
    simp [h,h',paritySign,show (1:ZMod 2)≠0 by decide,show (0:ZMod 2)≠1 by decide]

theorem pairedTensor_adjoint (deg : ι → ZMod 2) (k l : ZMod 2) (L R : Matrix ι ι ℝ)
    (hL : HomogeneousMatrix deg k L) (hR : HomogeneousMatrix deg l R) (a J : A) :
    Cut.pair deg J * star (Sampling.pairedTensor L R a) * Cut.pair deg J =
      paritySign (k*l) • Sampling.pairedTensor (rightParity deg k R) (leftParity deg l L) (J * star a * J) := by
  ext i j
  rw [Cut.mul_pair_apply,Cut.pair_mul_apply]
  change Cut.signed deg i J * star (Sampling.pairedTensor L R a j.swap i.swap) * Cut.signed deg j J = _
  change Cut.signed deg i J * star ((L j.2 i.2 * R i.1 j.1) • a) * Cut.signed deg j J =
    paritySign (k*l) • ((paritySign (k*deg j.1) * R i.1 j.1 *
      (paritySign (l*deg j.2) * L j.2 i.2)) • (J * star a * J))
  by_cases h₁ : deg j.2=deg i.2+k
  · by_cases h₂ : deg i.1=deg j.1+l
    · simp only [signed_eq_smul,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul]
      congr 1
      have he : deg i.1*deg i.2 + deg j.1*deg j.2 =
        k*l + (k*deg j.1+l*deg j.2) := by
        rw [h₂,h₁]
        have hh (x y k l : ZMod 2) : (x+l)*y+x*(y+k)=k*l+(k*x+l*(y+k)) := by
          fin_cases x <;> fin_cases y <;> fin_cases k <;> fin_cases l <;> decide
        exact hh _ _ _ _
      calc
        _ = paritySign (deg i.1*deg i.2 + deg j.1*deg j.2) * (L j.2 i.2 * R i.1 j.1) := by
          rw [← paritySign_mul]; ring
        _ = _ := by rw [he,← paritySign_mul,← paritySign_mul]; ring
    · simp [hR _ _ h₂]
  · simp [hL _ _ h₁]

end Adjoint

end Novikov.PathCalculus
