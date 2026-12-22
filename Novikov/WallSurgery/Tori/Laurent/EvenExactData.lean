module

public import Novikov.WallSurgery.Tori.Laurent.EvenHom
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Novikov.WallSurgery.Odd (planes)
open Matrix
open scoped Matrix

variable {n k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "A" => LaurentCoeff n

local notation "R" => LaurentCoeff (n + 1)

theorem kappa_identities {S : Type*} [Ring S] [StarRing S] (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (ψ Φ Ψ χ : S) (hΦ : Φ = ψ + ε • star ψ) (h₁ : Φ * Ψ = 1) (h₂ : Ψ * Φ = 1)
    (hΨ : star Ψ = ε • Ψ) :
    (Ψ * ψ * Ψ + (ε • star χ - χ)) + ε • star (Ψ * ψ * Ψ + (ε • star χ - χ)) = Ψ ∧
      star (Ψ * ψ * Ψ + (ε • star χ - χ)) * ψ * Ψ +
          star Ψ * ψ * (Ψ * ψ * Ψ + (ε • star χ - χ)) - star Ψ * ψ * Ψ =
        (ε • (Ψ * ψ * (ε • star χ - χ)) + ε • χ) -
          ε • star (ε • (Ψ * ψ * (ε • star χ - χ)) + ε • χ) := by
  rcases hε with rfl | rfl
  · simp only [one_zsmul] at hΦ hΨ ⊢
    have hψ : star ψ = Φ - ψ := by rw [hΦ, add_sub_cancel_left]
    have k₀ : star (Ψ * ψ * Ψ) = Ψ - Ψ * ψ * Ψ := by
      rw [star_mul, star_mul, hΨ, hψ, ← mul_assoc, mul_sub, sub_mul, h₂, one_mul]
    have d : star (star χ - χ) = -(star χ - χ) := by rw [star_sub, star_star, neg_sub]
    have e : (Φ - ψ) * Ψ = 1 - ψ * Ψ := by rw [sub_mul, h₁]
    have x : star (Ψ * ψ * (star χ - χ) + χ) =
        -(star χ - χ) * (1 - ψ * Ψ) + star χ := by
      rw [star_add, star_mul, star_mul, d, hψ, hΨ, e]
    rw [star_add, k₀, d, x, hΨ]
    constructor
    · abel
    · noncomm_ring
  · simp only [neg_one_zsmul] at hΦ hΨ ⊢
    have hψ : star ψ = ψ - Φ := by rw [hΦ]; abel
    have k₀ : star (Ψ * ψ * Ψ) = Ψ * ψ * Ψ - Ψ := by
      rw [star_mul, star_mul, hΨ, hψ]
      simp only [neg_mul, mul_neg, neg_neg]
      rw [← mul_assoc, mul_sub, sub_mul, h₂, one_mul]
    have d : star (-star χ - χ) = -star χ - χ := by
      rw [star_sub, star_neg, star_star]; abel
    have e : (ψ - Φ) * Ψ = ψ * Ψ - 1 := by rw [sub_mul, h₁]
    have x : star (-(Ψ * ψ * (-star χ - χ)) + -χ) =
        (-star χ - χ) * (ψ * Ψ - 1) + -star χ := by
      rw [star_add, star_neg, star_neg, star_mul, star_mul, d, hψ, hΨ]
      simp only [mul_neg, neg_neg]
      rw [e]
    rw [star_add, k₀, d, x, hΨ]
    constructor
    · abel
    · noncomm_ring

theorem sign_cases (k : ℕ) : sign k = 1 ∨ sign k = -1 := by
  rcases neg_one_pow_eq_or ℤ k with h | h
  · exact Or.inl h
  · exact Or.inr h

def cpair (x y : ι → LaurentCoeff (n + 1)) : LaurentCoeff n := coef n 0 (star x ⬝ᵥ y)

omit [DecidableEq ι] in
theorem cpair_eq_zero {a : ℤ} {x y : ι → R}
    (h : (HasDegreeLT a x ∧ HasDegreeGE a y) ∨ (HasDegreeGE a x ∧ HasDegreeLT a y)) :
    cpair x y = 0 :=
  coef_zero_dot_eq_zero h

omit [DecidableEq ι] in
theorem cpair_sub_left (x x' y : ι → R) : cpair (x - x') y = cpair x y - cpair x' y := by
  rw [cpair, cpair, cpair, star_sub, sub_dotProduct, map_sub]

omit [DecidableEq ι] in
theorem cpair_sub_right (x y y' : ι → R) : cpair x (y - y') = cpair x y - cpair x y' := by
  rw [cpair, cpair, cpair, dotProduct_sub, map_sub]

omit [DecidableEq ι] in
theorem cpair_add_right (x y y' : ι → R) : cpair x (y + y') = cpair x y + cpair x y' := by
  rw [cpair, cpair, cpair, dotProduct_add, map_add]

omit [DecidableEq ι] in
theorem cpair_star (x y : ι → R) : star (cpair x y) = cpair y x := by
  rw [cpair, cpair, star_dotProduct y x, coef_star, neg_zero]

omit [DecidableEq ι] in
theorem cpair_mulVec (M : Matrix ι ι R) (x y : ι → R) : cpair x (M *ᵥ y) = cpair (Mᴴ *ᵥ x) y := by
  rw [cpair, cpair, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

omit [DecidableEq ι] in
theorem cpair_smul (a b : A) (x y : ι → R) :
    cpair (incl n a • x) (incl n b • y) = star a * cpair x y * b := by
  rw [cpair, cpair, star_smul, smul_dotProduct, dotProduct_smul, ← incl_star, smul_eq_mul,
    smul_eq_mul, coef_incl_mul, coef_incl_mul]
  ring

def sesq {J : Type} [Fintype J] [DecidableEq J]
    (F G : (J → LaurentCoeff n) →+ (ι → LaurentCoeff (n + 1))) :
    Matrix J J (LaurentCoeff n) :=
  Matrix.of fun i j => cpair (F (Pi.single i 1)) (G (Pi.single j 1))

omit [Fintype ι] [DecidableEq ι] in
theorem expand_linear {J : Type} [Fintype J] [DecidableEq J]
    (F : (J → A) →+ (ι → R)) (hF : ∀ (c : A) (x), F (c • x) = incl n c • F x) (q : J → A) :
    F q = ∑ i, incl n (q i) • F (Pi.single i 1) := by
  have e : q = ∑ i, q i • (Pi.single i 1 : J → A) := by
    refine funext fun j => ?_
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · simp
  conv_lhs => rw [e]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => hF _ _

omit [DecidableEq ι] in
theorem dot_sesq {J : Type} [Fintype J] [DecidableEq J]
    (F G : (J → A) →+ (ι → R)) (hF : ∀ (c : A) (x), F (c • x) = incl n c • F x)
    (hG : ∀ (c : A) (x), G (c • x) = incl n c • G x) (q q' : J → A) :
    star q ⬝ᵥ sesq F G *ᵥ q' = cpair (F q) (G q') := by
  have suml (s : Finset J) (f : J → ι → R) (y : ι → R) :
      cpair (∑ i ∈ s, f i) y = ∑ i ∈ s, cpair (f i) y := by
    rw [cpair, star_sum, sum_dotProduct, map_sum]
    rfl
  have sumr (s : Finset J) (f : J → ι → R) (x : ι → R) :
      cpair x (∑ i ∈ s, f i) = ∑ i ∈ s, cpair x (f i) := by
    rw [cpair, dotProduct_sum, map_sum]
    rfl
  rw [expand_linear F hF q, expand_linear G hG q', suml]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumr]
  change star (q i) * ∑ j, sesq F G i j * q' j = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cpair_smul, mul_assoc]
  rfl

end Novikov.WallSurgery.Tori.EvenResidue
