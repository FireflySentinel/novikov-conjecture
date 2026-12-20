module

public import NovikovDefinitions.SampleClass
public import NovikovDefinitions.KernelEstimates

public import Novikov.Moment
public import Novikov.GradedPairing
public import Novikov.WittStable
public import Mathlib.Geometry.Group.WordMetric

@[expose] public section

noncomputable section

open Bost Matrix
open scoped Classical Matrix Matrix.Norms.Operator

namespace Novikov

section Isometry

variable {R ι : Type*} [Ring R] [StarRing R] [Fintype ι] [DecidableEq ι]

open HermitianFormData

def conjugationIsometry {p q J u v : Matrix ι ι R}
    (hp : p * p = p) (hq : q * q = q) (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (hpJ : pᴴ * J = J * p) (hqJ : qᴴ * J = J * q)
    (huv : u * v = 1) (hvu : v * u = 1) (hi : u * p = q * u) (hu : uᴴ * J * u = J) :
    (HermitianFormData.projectionForm p J hp hJ hJJ hpJ).Isometry (HermitianFormData.projectionForm q J hq hJ hJJ hqJ) where
  forward := u * p
  backward := p * v
  forward_corner := by
    change q * (u*p) * p = u*p
    rw [← mul_assoc q u, ← hi, mul_assoc, hp, mul_assoc, hp]
  backward_corner := by
    change p * (p*v) * q = p*v
    have hv : v * q = p * v := by
      calc
        _ = v * (q*u) * v := by rw [mul_assoc, mul_assoc, huv, Matrix.mul_one]
        _ = p*v := by rw [← hi, ← mul_assoc v u, hvu, Matrix.one_mul]
    rw [← mul_assoc p p v, hp, mul_assoc, hv, ← mul_assoc, hp]
  backward_forward := by
    change p*v*(u*p) = p
    rw [mul_assoc, ← mul_assoc v, hvu, Matrix.one_mul, hp]
  forward_backward := by
    change u*p*(p*v) = q
    rw [mul_assoc, ← mul_assoc p, hp, ← mul_assoc, hi, mul_assoc, huv, Matrix.mul_one]
  preserves_gram := by
    change (u*p)ᴴ * (J*q) * (u*p) = J*p
    have hqf : q * (u*p) = u*p := by rw [← mul_assoc, ← hi, mul_assoc, hp]
    rw [mul_assoc, mul_assoc, hqf, conjTranspose_mul]
    calc
      pᴴ*uᴴ*(J*(u*p)) = pᴴ*(uᴴ*J*u)*p := by simp only [mul_assoc]
      _ = J*p := by rw [hu,hpJ,mul_assoc,hp]

end Isometry

namespace Cut

variable {G A d : Type*} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
  [Fintype d]

theorem cNorm_le_card_sq (a : Matrix d d A) :
    cNorm a ≤ (Fintype.card d : ℝ) ^ 2 * ‖a‖ := by
  apply (cNorm_le_sum a).trans
  calc
    _ ≤ ∑ _ : d, ∑ _ : d, ‖a‖ :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => norm_entry_le_op a i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring



theorem pointWeight_nonneg (a : Matrix d d (CutAlgebra α)) (g : G) : 0 ≤ pointWeight a g := by
  unfold pointWeight
  split <;> simp [add_nonneg (cNorm_nonneg _) (cNorm_nonneg _), cNorm_nonneg]

theorem moment_cNorm {a : Matrix d d (CutAlgebra α)} {L : G → ℝ} {κ : ℝ}
    (h : Summable fun g => Real.exp (κ * L g) * (‖Moment.coefficientMatrix a g‖ +
      if g = 1 then ‖Moment.scalarMatrix a‖ else 0)) :
    Summable fun g => Real.exp (κ * L g) * pointWeight a g := by
  refine Summable.of_nonneg_of_le (fun g => mul_nonneg (Real.exp_pos _).le
    (pointWeight_nonneg _ _)) ?_ (h.mul_right ((Fintype.card d : ℝ)^2))
  intro g
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  change pointWeight a g ≤ (‖coeffBlock a g‖ + if g = 1 then ‖scalarBlock a‖ else 0) * _
  rw [mul_comm, mul_add, pointWeight]
  apply add_le_add (cNorm_le_card_sq _)
  split
  · exact cNorm_le_card_sq _
  · rw [mul_zero]

variable [α.PreservesStar]

omit [Fintype d] [α.PreservesStar] in
theorem scalar_freePairing [DecidableEq d] :
    Moment.scalarPairing (α := α) (freeHyperbolicPairing (ι := d)) =
      (freeHyperbolicPairing : Matrix (d ⊕ d) (d ⊕ d) (CutAlgebra α)) := by
  simp [Moment.scalarPairing, freeHyperbolicPairing, fromBlocks_map]

theorem initialProjection (b : HermitianForm (CutAlgebra α)) {r : ℕ}
    (P : Group.Generators G (Fin r)) :
    Nonempty (InitialProjection b (fun g => P.wordLength g)) := by
  obtain ⟨p,hp,hpJ,⟨i⟩⟩ := b.data.exists_freeProjection
  have hj : pᴴ * Moment.scalarPairing (freeHyperbolicPairing (ι := Fin b.size)) =
      Moment.scalarPairing (freeHyperbolicPairing (ι := Fin b.size)) * p := by
    rw [scalar_freePairing]
    exact hpJ
  obtain ⟨q,κ,hκ,hq,hqJ,hs,hm,u,v,huv,hvu,hi,hu⟩ :=
    Moment.exponential_moment (fun g => (P.wordLength g : ℝ)) (fun _ => Nat.cast_nonneg _)
      (by simp) (fun g => by rw [P.wordLength_inv])
      (fun g h => by exact_mod_cast P.wordLength_mul_le g h)
      p freeHyperbolicPairing hp freeHyperbolicPairing_star freeHyperbolicPairing_sq hj
  rw [scalar_freePairing] at hqJ hu
  exact ⟨q, κ, hκ, hq, hqJ, i.trans (conjugationIsometry hp hq
    freeHyperbolicPairing_star freeHyperbolicPairing_sq hpJ hqJ huv hvu hi hu),
    hs, moment_cNorm hm⟩

theorem exists_initialProjection [Group.FG G] (b : HermitianForm (CutAlgebra α)) :
    ∃ (r : ℕ) (P : Group.Generators G (Fin r)),
      Nonempty (InitialProjection b (fun g => P.wordLength g)) := by
  obtain ⟨r,⟨P⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp (inferInstance : Group.FG G)
  exact ⟨r,P,initialProjection b P⟩

end Cut

end Novikov
