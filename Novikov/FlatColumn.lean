module

public import Novikov.GradedPairing
public import Novikov.SamplingEndpoint

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Matrix HermitianFormData
open scoped Matrix BigOperators Classical

variable {R X : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
  [Fintype X] [DecidableEq X]

def scalarUnit (a : R) : Matrix Unit Unit R := Matrix.of fun _ _ => a

def sharp (J a : R) : R := J * star a * J

def flatColumn (zeroMonomial : X → Prop) (w : X → ℝ) (J : R) (c : X → R) :
    Matrix (X × X) Unit R := by
  classical
  exact Matrix.of fun x _ => if zeroMonomial x.1 ∧ zeroMonomial x.2 then
    (w x.2 / w x.1) • sharp J (c x.2) else 0

omit [Algebra ℝ R] [StarModule ℝ R] in
theorem sharp_mul_projection (J p c : R) (_hJ : star J = J) (hpJ : star p * J = J * p)
    (hpc : p*c=c) : sharp J c * p = sharp J c := by
  have hc : star c * star p = star c := by simpa [star_mul] using congrArg star hpc
  unfold sharp
  calc
    _ = J*star c*(J*p) := by simp only [mul_assoc]
    _ = J*star c*(star p*J) := by rw [hpJ]
    _ = (J*(star c*star p))*J := by simp only [mul_assoc]
    _ = _ := by rw [hc]

omit [Fintype X] [DecidableEq X] [StarModule ℝ R] in
theorem flatColumn_corner (zeroMonomial : X → Prop) (w : X → ℝ) (J p : R) (c : X → R)
    (hJ : star J=J) (hpJ : star p * J = J*p) (hpc : ∀ x, p*c x=c x) :
    flatColumn zeroMonomial w J c * scalarUnit p = flatColumn zeroMonomial w J c := by
  classical
  ext x u
  cases u
  simp [Matrix.mul_apply, scalarUnit, flatColumn]
  split_ifs <;> simp [ sharp_mul_projection J p _ hJ hpJ (hpc x.2)]

omit [StarRing R] [Algebra ℝ R] [StarModule ℝ R] in
theorem mul_pair_rect {U : Type*} (deg : X → ZMod 2) (J : R) (a : Matrix U (X × X) R)
    (i : U) (j : X × X) : (a * Novikov.Cut.pair deg J) i j = a i j.swap * Novikov.Cut.signed deg j J := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.swap]
  · simp [Novikov.Cut.pair, Novikov.Cut.signed_swap]
  · intro k _ hk
    have h : k.swap ≠ j := fun he => hk (by rw [← he, Prod.swap_swap])
    simp [Novikov.Cut.pair, h]
  · simp

theorem flatColumn_adjoint_apply (zeroMonomial : X → Prop) (w : X → ℝ)
    (deg : X → ZMod 2) (hz : ∀ x, zeroMonomial x → deg x=0)
    (J : R) (hJ : star J=J) (hJJ : J*J=1) (c : X → R)
    (x y : X) :
    HermitianFormData.adjointBetween (scalarUnit J) (Novikov.Cut.pair deg J)
      (flatColumn zeroMonomial w J c) () (x,y) =
      if zeroMonomial x ∧ zeroMonomial y then (w x/w y) • c x else 0 := by
  classical
  rw [HermitianFormData.adjointBetween, mul_pair_rect]
  simp only [Matrix.mul_apply, Fintype.sum_unique, scalarUnit, Matrix.of_apply, conjTranspose_apply]
  change J * star (flatColumn zeroMonomial w J c (y,x) ()) *
    Novikov.Cut.signed deg (x,y) J = _
  by_cases h : zeroMonomial x ∧ zeroMonomial y
  · have h' : zeroMonomial y ∧ zeroMonomial x := ⟨h.2,h.1⟩
    have hs : Novikov.Cut.signed deg (x,y) J=J := by
      simp [Novikov.Cut.signed, Novikov.Cut.oddPair, hz x h.1]
    have he : flatColumn zeroMonomial w J c (y,x) () = (w x/w y) • sharp J (c x) := by
      simp [flatColumn, h'.1, h'.2]
    rw [he, hs, ite_eq_left h]
    simp only [sharp, star_smul, star_trivial, star_mul, star_star, hJ, smul_mul_assoc, mul_smul_comm]
    congr 1
    calc
      _ = (J*J)*c x*(J*J) := by simp only [mul_assoc]
      _ = _ := by rw [hJJ,one_mul,mul_one]
  · have h' : ¬(zeroMonomial y ∧ zeroMonomial x) := fun hh => h ⟨hh.2,hh.1⟩
    have hzero : flatColumn zeroMonomial w J c (y,x) () = 0 := by
      unfold flatColumn
      exact ite_eq_right h'
    rw [hzero, star_zero, mul_zero, zero_mul, ite_eq_right h]

theorem flatColumn_gram (zeroMonomial : X → Prop) (w : X → ℝ) (hw : ∀ x, w x ≠ 0)
    (deg : X → ZMod 2) (hz : ∀ x, zeroMonomial x → deg x=0)
    (J : R) (hJ : star J=J) (hJJ : J*J=1) (c : X → R)
    (hzero : ∀ x, ¬zeroMonomial x → c x=0) :
    HermitianFormData.adjointBetween (scalarUnit J) (Novikov.Cut.pair deg J)
      (flatColumn zeroMonomial w J c) * flatColumn zeroMonomial w J c =
      scalarUnit ((∑ x, c x) * sharp J (∑ x, c x)) := by
  classical
  ext u v
  cases u; cases v
  change (∑ z : X × X, (adjointBetween (scalarUnit J) (Novikov.Cut.pair deg J)
    (flatColumn zeroMonomial w J c)) () z * flatColumn zeroMonomial w J c z ()) =
      (∑ x, c x) * sharp J (∑ x, c x)
  rw [Fintype.sum_prod_type]
  have hterm (x y : X) :
      (if zeroMonomial x ∧ zeroMonomial y then (w x / w y) • c x else 0) *
        flatColumn zeroMonomial w J c (x,y) () = c x * sharp J (c y) := by
    by_cases h : zeroMonomial x ∧ zeroMonomial y
    · have he : flatColumn zeroMonomial w J c (x,y) () = (w y/w x) • sharp J (c y) := by simp [flatColumn,h.1,h.2]
      have hw' : (w x / w y)*(w y / w x) = 1 := by field_simp [hw x, hw y]
      rw [ite_eq_left h, he, smul_mul_smul_comm, hw', one_smul]
    · simp only [h, ↓reduceIte, zero_mul]
      push Not at h
      by_cases hx : zeroMonomial x
      · rw [hzero y (h hx)]
        simp [sharp]
      · rw [hzero x hx, zero_mul]
  calc
    _ = ∑ x, ∑ y, c x * sharp J (c y) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [flatColumn_adjoint_apply zeroMonomial w deg hz J hJ hJJ c x y]
      exact hterm x y
    _ = _ := by
      unfold sharp
      rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]

end Novikov.Sampling

namespace Novikov.Sampling

open Matrix Filter Topology
open scoped Matrix.Norms.Operator BigOperators

theorem flatColumn_gram_tendsto {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R]
    [StarRing R] [StarModule ℝ R] [ContinuousStar R]
    (X : ℕ → Type*) [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    (zero : ∀ n, X n → Prop) (w : ∀ n, X n → ℝ) (hw : ∀ n x, w n x ≠ 0)
    (deg : ∀ n, X n → ZMod 2) (hz : ∀ n x, zero n x → deg n x=0)
    (J p : R) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    (c : ∀ n, X n → R) (hzero : ∀ n x, ¬zero n x → c n x=0)
    (hmoment : Tendsto (fun n => ∑ x, c n x) atTop (𝓝 p)) :
    Tendsto (fun n => HermitianFormData.adjointBetween (scalarUnit J) (Novikov.Cut.pair (deg n) J)
        (flatColumn (zero n) (w n) J (c n)) * flatColumn (zero n) (w n) J (c n))
      atTop (𝓝 (scalarUnit p)) := by
  have hsharp : sharp J p=p := by
    unfold sharp
    rw [mul_assoc, hpJ, ← mul_assoc, hJJ, one_mul]
  simp_rw [flatColumn_gram (zero _) (w _) (hw _) (deg _) (hz _) J hJ hJJ _ (hzero _)]
  have hc : Continuous (sharp J) := by unfold sharp; fun_prop
  have ht : Tendsto (fun n => (∑ x, c n x) * sharp J (∑ x, c n x)) atTop (𝓝 p) := by
    have hh := hmoment.mul (hc.tendsto p |>.comp hmoment)
    simpa only [Function.comp_def, hsharp, hp] using hh
  have hunit : Continuous (scalarUnit (R := R)) := by
    apply continuous_matrix
    intro k l
    change Continuous (fun a : R => a)
    exact continuous_id
  exact (hunit.tendsto p).comp ht

end Novikov.Sampling
