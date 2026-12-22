module

public import Novikov.WallSurgery.Tori.Laurent.EvenExactData
public import Novikov.WallSurgery.Tori.Laurent.EvenHom

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Novikov.WallSurgery.Odd (planes)
open Matrix
open scoped Matrix

variable {n k : ℕ}

local notation "B" => LaurentCoeff n

local notation "C" => LaurentCoeff (n + 1)

local notation "D" => LaurentCoeff (n + 2)

local notation "W" => (1 : FreeAbelian n →* ℤˣ)

def swapLast (n : ℕ) : FreeAbelian (n + 2) →* FreeAbelian (n + 2) where
  toFun v := .ofAdd (v.toAdd ∘ Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1)))
  map_one' := rfl
  map_mul' _ _ := rfl

theorem swapLast_swapLast (v : FreeAbelian (n + 2)) : swapLast n (swapLast n v) = v := by
  refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
  change v.toAdd (Equiv.swap _ _ (Equiv.swap _ _ i)) = v.toAdd i
  rw [Equiv.swap_apply_self]

theorem swapLast_freeIncl (g : FreeAbelian (n + 1)) :
    swapLast n (freeIncl (n + 1) g) = freeStabilize (freeIncl n) g := by
  change _ = freeIncl (n + 1) (freeIncl n (freeInit n g)) *
    freeVar (n + 1) (freeLast n g)
  refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
  change (Fin.snoc (α := fun _ => ℤ) g.toAdd 0 : Fin (n + 2) → ℤ)
      (Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1)) i) =
    (Fin.snoc (α := fun _ => ℤ) (freeIncl n (freeInit n g)).toAdd 0 : Fin (n + 2) → ℤ) i +
      (Pi.single (Fin.last (n + 1)) (g.toAdd (Fin.last n)) : Fin (n + 2) → ℤ) i
  have hi : (freeIncl n (freeInit n g)).toAdd =
      Fin.snoc (α := fun _ => ℤ) (Fin.init (α := fun _ => ℤ) g.toAdd) 0 := rfl
  rw [hi]
  induction i using Fin.lastCases with
  | last =>
    rw [Equiv.swap_apply_right, Fin.snoc_castSucc, Fin.snoc_last, Pi.single_eq_same, zero_add]
  | cast j =>
    have hj : (Fin.castSucc j : Fin (n + 2)) ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last j).ne
    rw [Fin.snoc_castSucc (α := fun _ => ℤ), Pi.single_eq_of_ne hj, add_zero]
    induction j using Fin.lastCases with
    | last => rw [Equiv.swap_apply_left, Fin.snoc_last, Fin.snoc_last]
    | cast m =>
      have h₁ : (Fin.castSucc (Fin.castSucc m) : Fin (n + 2)) ≠ Fin.castSucc (Fin.last n) :=
        fun e => (Fin.castSucc_lt_last m).ne (Fin.castSucc_injective _ e)
      rw [Equiv.swap_apply_of_ne_of_ne h₁ hj, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rfl

theorem swapLast_freeVar (t : Multiplicative ℤ) :
    swapLast n (freeVar (n + 1) t) = freeIncl (n + 1) (freeVar n t) := by
  refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
  change (Pi.single (Fin.last (n + 1)) t.toAdd : Fin (n + 2) → ℤ)
      (Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1)) i) =
    (Fin.snoc (α := fun _ => ℤ) (Pi.single (Fin.last n) t.toAdd : Fin (n + 1) → ℤ) 0 :
      Fin (n + 2) → ℤ) i
  induction i using Fin.lastCases with
  | last =>
    rw [Equiv.swap_apply_right, Fin.snoc_last,
      Pi.single_eq_of_ne (Fin.castSucc_lt_last (Fin.last n)).ne]
  | cast j =>
    rw [Fin.snoc_castSucc]
    induction j using Fin.lastCases with
    | last => rw [Equiv.swap_apply_left, Pi.single_eq_same, Pi.single_eq_same]
    | cast m =>
      have h₁ : (Fin.castSucc (Fin.castSucc m) : Fin (n + 2)) ≠ Fin.castSucc (Fin.last n) :=
        fun e => (Fin.castSucc_lt_last m).ne (Fin.castSucc_injective _ e)
      have h₂ : (Fin.castSucc (Fin.castSucc m) : Fin (n + 2)) ≠ Fin.last (n + 1) :=
        (Fin.castSucc_lt_last _).ne
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, Pi.single_eq_of_ne h₂,
        Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne]

def alpha (n : ℕ) : LaurentCoeff (n + 1) →+* LaurentCoeff (n + 2) :=
  (untwisted (freeStabilize (freeIncl n))).ringHom

def swapHom (n : ℕ) : LaurentCoeff (n + 2) →+* LaurentCoeff (n + 2) :=
  (untwisted (swapLast n)).ringHom

theorem swapHom_incl (x : C) : swapHom n (incl (n + 1) x) = alpha n x := by
  induction x using Novikov.WallSurgery.Tori.laurent_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g c =>
    rw [incl_monomial, swapHom, alpha, Novikov.WallSurgery.Tori.ringHom_monomial,
      Novikov.WallSurgery.Tori.ringHom_monomial, swapLast_freeIncl]

theorem swapHom_zMon (j : ℤ) : swapHom n (zMon (n + 1) j) = incl (n + 1) (zMon n j) := by
  rw [zMon, zMon, swapHom, Novikov.WallSurgery.Tori.ringHom_monomial, incl_monomial,
    swapLast_freeVar]

theorem coef_alpha (j : ℤ) (x : C) : coef (n + 1) j (alpha n x) = incl n (coef n j x) :=
  coef_ringHom (freeIncl n) j x

theorem alpha_incl (a : B) : alpha n (incl n a) = incl (n + 1) (incl n a) :=
  ringHom_incl (freeIncl n) a

theorem alpha_zMon (j : ℤ) : alpha n (zMon n j) = zMon (n + 1) j :=
  ringHom_zMon (freeIncl n) j

theorem alpha_star (x : C) : alpha n (star x) = star (alpha n x) :=
  (untwisted (freeStabilize (freeIncl n))).ringHom_star x

theorem map_alpha_conjTranspose {ι κ : Type} (M : Matrix ι κ C) :
    Mᴴ.map (alpha n) = (M.map (alpha n))ᴴ :=
  Matrix.ext fun i j => alpha_star (M j i)

theorem alpha_mulVec {ι κ : Type} [Fintype κ] (M : Matrix ι κ C) (x : κ → C) :
    (fun i => alpha n ((M *ᵥ x) i)) = M.map (alpha n) *ᵥ fun j => alpha n (x j) :=
  funext fun i => RingHom.map_mulVec (alpha n) M x i

theorem alpha_tr {ι : Type} (x : ι → C) :
    (fun i => alpha n (tr 0 x i)) = tr 0 fun i => alpha n (x i) :=
  funext fun i => laurent_ext fun j => by
    rw [coef_tr, coef_alpha, coef_alpha, coef_tr]
    split_ifs
    · rfl
    · exact map_zero _

theorem alpha_poly {ι : Type} (N : ℕ) (a : ι × Fin N → B) :
    (fun i => alpha n (poly N a i)) = poly N fun p => incl n (a p) :=
  funext fun i => by
    simp only [poly, map_sum, map_mul, alpha_zMon, alpha_incl]

theorem cpair_alpha {ι : Type} [Fintype ι] (x y : ι → C) :
    cpair (fun i => alpha n (x i)) (fun i => alpha n (y i)) = incl n (cpair x y) := by
  have h : star (fun i => alpha n (x i)) ⬝ᵥ (fun i => alpha n (y i)) =
      alpha n (star x ⬝ᵥ y) := by
    rw [dotProduct, dotProduct, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, Pi.star_apply, Pi.star_apply, alpha_star]
  rw [cpair, cpair, h, coef_alpha]

theorem pair_gamma_beta {ι : Type} [Fintype ι] [DecidableEq ι] {Φ ψ : Matrix ι ι C}
    (hψ : IsHermitianLift k Φ ψ) {N : ℕ} (bΦ : Bounded (N : ℤ) Φ) {x y : ι → C}
    (hx : InL Φ N x) (hy : InK Φ N y) :
    (planes W k (ι × Fin N)).pairing (gamma Φ N y) (beta Φ N x) = -cpair y (Φ *ᵥ x) := by
  rw [planes_pairing]
  change star (-coords N y) ⬝ᵥ coords N (Φ *ᵥ x) +
    sign k • (star (coords N (Φ *ᵥ (y - tr 0 y))) ⬝ᵥ coords N x) = _
  have first : star (-coords N y) ⬝ᵥ coords N (Φ *ᵥ x) = -cpair (tr 0 y) (Φ *ᵥ x) := by
    rw [star_neg, neg_dotProduct, dot_coords, poly_coords, tr_of_degLT hy.lt, sub_zero]
    rfl
  have second : star (coords N (Φ *ᵥ (y - tr 0 y))) ⬝ᵥ coords N x =
      sign (k + 1) • cpair (y - tr 0 y) (Φ *ᵥ x) := by
    have zero : cpair (Φ *ᵥ (y - tr 0 y)) (tr (N : ℤ) x) = 0 :=
      cpair_eq_zero (a := (N : ℤ)) (Or.inl ⟨degLT_mulVec (b := (N : ℤ)) bΦ (degLT_sub_tr 0 y)
        (by omega), degGE_tr _ _⟩)
    rw [coords_dot, poly_coords, tr_of_degGE hx.ge]
    change cpair (Φ *ᵥ (y - tr 0 y)) (x - tr (N : ℤ) x) = _
    rw [cpair_sub_right, zero, sub_zero]
    exact pair_star hψ _ _
  rw [first, second, smul_smul, sign_succ, mul_neg, QuadraticQuotient.sign_mul_sign, neg_one_smul,
    cpair_sub_left, neg_sub]
  abel

end Novikov.WallSurgery.Tori.EvenResidue
