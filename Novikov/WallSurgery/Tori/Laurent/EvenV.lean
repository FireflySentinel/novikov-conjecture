module

public import Novikov.WallSurgery.Tori.Laurent.EvenSwap
public import Novikov.WallSurgery.Tori.Laurent.Bbar

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Novikov.WallSurgery.Odd (planes simpleGL_eq_top)
open Matrix
open scoped Matrix

variable {n k r N : ℕ}

local notation "B" => LaurentCoeff n

local notation "C" => LaurentCoeff (n + 1)

local notation "W" => (1 : FreeAbelian n →* ℤˣ)

local notation "Wz" => (1 : FreeAbelian (n + 1) →* ℤˣ)

def polyHom (N : ℕ) : (Fin r × Fin N → LaurentCoeff n) →+ (Fin r → LaurentCoeff (n + 1)) :=
  AddMonoidHom.mk' (poly N) (poly_add N)

def lowHom (Φ : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 1))) (N : ℕ) :
    (Fin r × Fin N → LaurentCoeff n) →+ (Fin r → LaurentCoeff (n + 1)) :=
  AddMonoidHom.mk' (fun p => Φ *ᵥ poly N p - tr 0 (Φ *ᵥ poly N p)) fun p p' => by
    rw [poly_add, mulVec_add, tr_add]
    abel

def mulHom (M : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 1)))
    (F : (Fin r × Fin N → LaurentCoeff n) →+ (Fin r → LaurentCoeff (n + 1))) :
    (Fin r × Fin N → LaurentCoeff n) →+ (Fin r → LaurentCoeff (n + 1)) :=
  (mulVecLin M).toAddMonoidHom.comp F

theorem polyHom_smul (c : B) (p : Fin r × Fin N → B) :
    polyHom N (c • p) = incl n c • polyHom N p :=
  poly_smul N c p

theorem lowHom_smul (Φ : Matrix (Fin r) (Fin r) C) (c : B) (p : Fin r × Fin N → B) :
    lowHom Φ N (c • p) = incl n c • lowHom Φ N p := by
  change Φ *ᵥ poly N (c • p) - tr 0 (Φ *ᵥ poly N (c • p)) =
    incl n c • (Φ *ᵥ poly N p - tr 0 (Φ *ᵥ poly N p))
  rw [poly_smul, mulVec_smul, tr_smul, smul_sub]

theorem mulHom_smul (M : Matrix (Fin r) (Fin r) C)
    (F : (Fin r × Fin N → B) →+ (Fin r → C))
    (hF : ∀ (c : B) (p), F (c • p) = incl n c • F p) (c : B) (p : Fin r × Fin N → B) :
    mulHom M F (c • p) = incl n c • mulHom M F p := by
  change M *ᵥ F (c • p) = incl n c • (M *ᵥ F p)
  rw [hF, mulVec_smul]

def lamQ (κ : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 1))) (N : ℕ) :
    Matrix (Fin r × Fin N) (Fin r × Fin N) (LaurentCoeff n) :=
  -sesq (polyHom N) (mulHom κᴴ (polyHom N))

def lamU (Φ κ : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 1))) (N : ℕ) :
    Matrix (Fin r × Fin N) (Fin r × Fin N) (LaurentCoeff n) :=
  -sesq (lowHom Φ N) (mulHom κᴴ (lowHom Φ N))

def mixed (Φ Ψ : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 1))) (N : ℕ) :
    Matrix (Fin r × Fin N) (Fin r × Fin N) (LaurentCoeff n) :=
  sesq (polyHom N) (mulHom Ψ (lowHom Φ N))

def residueMatrix (Φ Ψ κ : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 1))) (N : ℕ) :
    Matrix ((Fin r × Fin N) ⊕ (Fin r × Fin N)) ((Fin r × Fin N) ⊕ (Fin r × Fin N))
      (LaurentCoeff (n + 1)) :=
  fromBlocks ((lamQ κ N).map (incl n)) ((1 - zMon n 1) • (mixed Φ Ψ N).map (incl n) - 1) 0
    (((1 - zMon n 1) * (1 - zMon n (-1))) • (lamU Φ κ N).map (incl n))

theorem matrix_ext_dot {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M M' : Matrix I J B} (h : ∀ (q : I → B) (p : J → B),
      star q ⬝ᵥ M *ᵥ p = star q ⬝ᵥ M' *ᵥ p) : M = M' := by
  refine Matrix.ext fun i j => ?_
  have h' := h (Pi.single i 1) (Pi.single j 1)
  rwa [mulVec_single_one, mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct,
    single_one_dotProduct] at h'

theorem dot_conjTranspose {I : Type} [Fintype I] (M : Matrix I I B) (q p : I → B) :
    star q ⬝ᵥ Mᴴ *ᵥ p = star (star p ⬝ᵥ M *ᵥ q) := by
  rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]

theorem relation_of_sesq {I : Type} [Fintype I] [DecidableEq I]
    (F : (I → B) →+ (Fin r → C)) (hF : ∀ (c : B) (p), F (c • p) = incl n c • F p)
    {Ψ κ : Matrix (Fin r) (Fin r) C} (hκ : κ + sign (k + 1) • κᴴ = Ψ)
    (M : Matrix I I B)
    (hM : ∀ q p, star q ⬝ᵥ M *ᵥ p = -(sign (k + 1) • cpair (F q) (Ψ *ᵥ F p))) :
    M = -sesq F ((mulVecLin κᴴ).toAddMonoidHom.comp F) -
      sign k • (-sesq F ((mulVecLin κᴴ).toAddMonoidHom.comp F))ᴴ := by
  set G := (mulVecLin κᴴ).toAddMonoidHom.comp F with hG
  have Gs (c : B) (p : I → B) : G (c • p) = incl n c • G p := by
    change κᴴ *ᵥ F (c • p) = incl n c • (κᴴ *ᵥ F p)
    rw [hF, mulVec_smul]
  have val (q p : I → B) : star q ⬝ᵥ (-sesq F G) *ᵥ p = -cpair (F q) (κᴴ *ᵥ F p) := by
    rw [neg_mulVec, dotProduct_neg, dot_sesq F G hF Gs]
    rfl
  have εε : sign (k + 1) * sign (k + 1) = 1 := QuadraticQuotient.sign_mul_sign
  have κH : κᴴ + sign (k + 1) • κ = sign (k + 1) • Ψ := by
    rw [← hκ, smul_add, smul_smul, εε, one_smul]
    exact add_comm _ _
  refine matrix_ext_dot fun q p => ?_
  have flip : star (cpair (F p) (κᴴ *ᵥ F q)) = cpair (F q) (κ *ᵥ F p) := by
    rw [cpair_star, cpair_mulVec]
  rw [hM, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, dot_conjTranspose, val, val,
    star_neg, flip]
  have e : cpair (F q) (κᴴ *ᵥ F p) + sign (k + 1) • cpair (F q) (κ *ᵥ F p) =
      sign (k + 1) • cpair (F q) (Ψ *ᵥ F p) := by
    have h := congrArg (fun X : Matrix (Fin r) (Fin r) C => cpair (F q) (X *ᵥ F p)) κH
    simp only [add_mulVec, smul_mulVec, cpair_add_right] at h
    have z (x y : Fin r → C) (s : ℤ) : cpair x (s • y) = s • cpair x y := by
      rw [cpair, cpair, dotProduct_smul, map_zsmul]
    rwa [z, z] at h
  rw [← e, show sign k = -sign (k + 1) from by rw [sign_succ, neg_neg], neg_smul, smul_neg,
    neg_neg]
  abel

theorem cpair_zsmul (x y : Fin r → C) (s t : ℤ) :
    cpair (s • x) (t • y) = (s * t) • cpair x y := by
  rw [cpair, cpair, star_zsmul, smul_dotProduct, dotProduct_smul, smul_smul, map_zsmul]

section Decompose

variable {Φ Ψ ψ : Matrix (Fin r) (Fin r) (LaurentCoeff (n + 1))}
  (h : IsBoundedInverse N Φ Ψ) (herm : IsHermitianLift k Φ ψ)

include h

theorem first_split (Q : Fin r → C) (Q0 : HasDegreeGE 0 Q) (QN : HasDegreeLT (N : ℤ) Q) :
    InL Φ N (sign k • tr 0 (Ψ *ᵥ Q)) ∧
      InK Φ N (sign k • (Ψ *ᵥ Q - tr (N : ℤ) (Ψ *ᵥ Q))) ∧
      gamma Φ N (sign k • (Ψ *ᵥ Q - tr (N : ℤ) (Ψ *ᵥ Q))) +
          beta Φ N (sign k • tr 0 (Ψ *ᵥ Q)) =
        Sum.elim (0 : Fin r × Fin N → LaurentCoeff n) (sign k • coords N Q) := by
  have ΦΨ (z : Fin r → C) : Φ *ᵥ (Ψ *ᵥ z) = z := by rw [mulVec_mulVec, h.left, one_mulVec]
  set R := Ψ *ᵥ Q with hR
  have ΦR : Φ *ᵥ R = Q := ΦΨ Q
  have zs (s : ℤ) {e : ℤ} {x : Fin r → C} (hx : HasDegreeGE e x) : HasDegreeGE e (s • x) :=
    fun i d hd => by rw [Pi.smul_apply, map_zsmul, hx i d hd, smul_zero]
  have zl (s : ℤ) {e : ℤ} {x : Fin r → C} (hx : HasDegreeLT e x) : HasDegreeLT e (s • x) :=
    fun i d hd => by rw [Pi.smul_apply, map_zsmul, hx i d hd, smul_zero]
  have low : HasDegreeLT 0 (R - tr 0 R) := degLT_sub_tr _ _
  have trR : HasDegreeGE (N : ℤ) (tr (N : ℤ) R) := degGE_tr _ _
  have e₁ : Φ *ᵥ tr 0 R = Q - Φ *ᵥ (R - tr 0 R) := by
    rw [mulVec_sub, ΦR, sub_sub_cancel]
  have e₂ : Φ *ᵥ (R - tr (N : ℤ) R) = Q - Φ *ᵥ tr (N : ℤ) R := by rw [mulVec_sub, ΦR]
  have trtr : tr 0 (R - tr (N : ℤ) R) = tr 0 R - tr (N : ℤ) R := by
    rw [tr_sub, tr_of_degGE (degGE_mono trR (by omega))]
  refine ⟨⟨zs _ (degGE_tr _ _), ?_⟩, ⟨zl _ (degLT_sub_tr _ _), ?_⟩, ?_⟩
  · rw [mulVec_smul, e₁]
    exact zl _ (degLT_sub QN (degLT_mulVec h.bound low (by omega)))
  · rw [mulVec_smul, e₂]
    exact zs _ (degGE_sub Q0 (degGE_mulVec h.bound trR (by omega)))
  · have e₃ : sign k • (R - tr (N : ℤ) R) - tr 0 (sign k • (R - tr (N : ℤ) R)) =
        sign k • (R - tr 0 R) := by
      have t : tr 0 (sign k • (R - tr (N : ℤ) R)) = sign k • (tr 0 R - tr (N : ℤ) R) := by
        rw [← trtr]
        exact funext fun i => map_zsmul (truncGE n 0) _ _
      rw [t, ← smul_sub]
      congr 1
      abel
    have zc (s : ℤ) (x : Fin r → C) : coords N (s • x) = s • coords N x :=
      funext fun p => map_zsmul (coef n _) _ _
    have c₁ : coords N (tr 0 R) = coords N R := by
      funext p
      change coef n _ (tr 0 R p.1) = coef n _ (R p.1)
      rw [coef_tr, ite_eq_left (by omega)]
    have c₂ : coords N (tr (N : ℤ) R) = 0 := by
      funext p
      change coef n _ (tr (N : ℤ) R p.1) = 0
      have := p.2.isLt
      rw [coef_tr, ite_eq_right (by omega)]
    rw [beta, gamma, ← Sum.elim_add_add, e₃, zc, coords_sub, c₂, sub_zero, zc, c₁,
      neg_add_cancel, mulVec_smul, mulVec_smul, zc, zc, ← smul_add, ← coords_add, ← mulVec_add,
      sub_add_cancel, ΦR]

theorem second_split (P : Fin r → C) (P0 : HasDegreeGE 0 P) (PN : HasDegreeLT (N : ℤ) P) :
    InL Φ N (tr 0 (Ψ *ᵥ (Φ *ᵥ P - tr 0 (Φ *ᵥ P)))) ∧
      InK Φ N (-(Ψ *ᵥ tr 0 (Φ *ᵥ P))) ∧
      gamma Φ N (-(Ψ *ᵥ tr 0 (Φ *ᵥ P))) +
          beta Φ N (tr 0 (Ψ *ᵥ (Φ *ᵥ P - tr 0 (Φ *ᵥ P)))) =
        Sum.elim (coords N P) (0 : Fin r × Fin N → LaurentCoeff n) := by
  have ΦΨ (z : Fin r → C) : Φ *ᵥ (Ψ *ᵥ z) = z := by rw [mulVec_mulVec, h.left, one_mulVec]
  have ΨΦ (z : Fin r → C) : Ψ *ᵥ (Φ *ᵥ z) = z := by rw [mulVec_mulVec, h.right, one_mulVec]
  set u := Φ *ᵥ P - tr 0 (Φ *ᵥ P) with hu
  have low : HasDegreeLT 0 u := degLT_sub_tr _ _
  set w := Ψ *ᵥ u with hw
  have y : -(Ψ *ᵥ tr 0 (Φ *ᵥ P)) = w - P := by
    rw [hw, hu, mulVec_sub, ΨΦ]
    abel
  have lowW : HasDegreeLT (N : ℤ) w := degLT_mulVec h.boundInv low (by omega)
  have e₁ : Φ *ᵥ tr 0 w = u - Φ *ᵥ (w - tr 0 w) := by
    rw [mulVec_sub, hw, ΦΨ, sub_sub_cancel]
  have trP : tr 0 P = P := tr_of_degGE P0
  have e₃ : (w - P) - tr 0 (w - P) = w - tr 0 w := by
    rw [tr_sub, trP]
    abel
  refine ⟨⟨degGE_tr _ _, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [e₁]
    exact degLT_sub (degLT_mono low (by omega))
      (degLT_mulVec h.bound (degLT_sub_tr 0 w) (by omega))
  · rw [y]
    exact degLT_sub lowW PN
  · rw [mulVec_neg, ΦΨ]
    intro i d hd
    rw [Pi.neg_apply, map_neg, degGE_tr 0 (Φ *ᵥ P) i d hd, neg_zero]
  · have c₁ : coords N (tr 0 w) = coords N w := by
      funext p
      change coef n _ (tr 0 w p.1) = coef n _ (w p.1)
      rw [coef_tr, ite_eq_left (by omega)]
    have c₂ : coords N u = 0 := by
      funext p
      exact low p.1 _ (by omega)
    rw [beta, gamma, ← Sum.elim_add_add, y, e₃, coords_sub, c₁, neg_sub, sub_add_cancel,
      ← coords_add, ← mulVec_add, sub_add_cancel, hw, ΦΨ, c₂]

include herm

theorem value_first (Q Q' : Fin r → C) (QN' : HasDegreeLT (N : ℤ) Q')
    (Q0 : HasDegreeGE 0 Q) :
    cpair (Ψ *ᵥ Q - tr (N : ℤ) (Ψ *ᵥ Q)) (Φ *ᵥ tr 0 (Ψ *ᵥ Q')) =
      sign (k + 1) • cpair Q (Ψ *ᵥ Q') := by
  have ΦΨ (z : Fin r → C) : Φ *ᵥ (Ψ *ᵥ z) = z := by rw [mulVec_mulVec, h.left, one_mulVec]
  set R := Ψ *ᵥ Q with hR
  set R' := Ψ *ᵥ Q' with hR'
  have e : Φ *ᵥ tr 0 R' = Q' - Φ *ᵥ (R' - tr 0 R') := by
    rw [mulVec_sub, hR', ΦΨ, sub_sub_cancel]
  have lt : HasDegreeLT (N : ℤ) (Φ *ᵥ tr 0 R') := by
    rw [e]
    exact degLT_sub QN' (degLT_mulVec h.bound (degLT_sub_tr 0 R') (by omega))
  have z₁ : cpair (tr (N : ℤ) R) (Φ *ᵥ tr 0 R') = 0 :=
    cpair_eq_zero (a := (N : ℤ)) (Or.inr ⟨degGE_tr _ _, lt⟩)
  have ΦHR : Φᴴ *ᵥ R = sign (k + 1) • Q := by
    rw [herm.conjTranspose, smul_mulVec, hR, ΦΨ]
  have z₂ : cpair R (Φ *ᵥ (R' - tr 0 R')) = 0 := by
    rw [cpair_mulVec, ΦHR]
    refine cpair_eq_zero (a := 0) (Or.inr ⟨?_, degLT_sub_tr _ _⟩)
    intro i d hd
    rw [Pi.smul_apply, map_zsmul, Q0 i d hd, smul_zero]
  have εε : sign (k + 1) * sign (k + 1) = 1 := QuadraticQuotient.sign_mul_sign
  have ΨH : Ψᴴ = sign (k + 1) • Ψ := by
    have h₁ : Ψᴴ * Φᴴ = 1 := by rw [← conjTranspose_mul, h.left, conjTranspose_one]
    have h₃ : Φᴴ * (sign (k + 1) • Ψ) = 1 := by
      rw [herm.conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, εε, one_smul, h.left]
    calc Ψᴴ = Ψᴴ * (Φᴴ * (sign (k + 1) • Ψ)) := by rw [h₃, Matrix.mul_one]
      _ = sign (k + 1) • Ψ := by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have adj : cpair R Q' = cpair Q (Ψᴴ *ᵥ Q') := by rw [cpair_mulVec, conjTranspose_conjTranspose]
  have z (x y : Fin r → C) (s : ℤ) : cpair x (s • y) = s • cpair x y := by
    rw [cpair, cpair, dotProduct_smul, map_zsmul]
  rw [cpair_sub_left, z₁, sub_zero, e, cpair_sub_right, z₂, sub_zero, adj, ΨH, smul_mulVec, z]

theorem cpair_sign_left (Q u : Fin r → C) (hu : HasDegreeLT 0 u) (Q0 : HasDegreeGE 0 Q) :
    -cpair (sign k • (Ψ *ᵥ Q - tr (N : ℤ) (Ψ *ᵥ Q))) (Φ *ᵥ tr 0 (Ψ *ᵥ u)) =
      cpair Q (Ψ *ᵥ u) := by
  have ΦΨ (z : Fin r → C) : Φ *ᵥ (Ψ *ᵥ z) = z := by rw [mulVec_mulVec, h.left, one_mulVec]
  have εε : sign (k + 1) * sign (k + 1) = 1 := QuadraticQuotient.sign_mul_sign
  set R := Ψ *ᵥ Q with hR
  set w := Ψ *ᵥ u with hw
  have e : Φ *ᵥ tr 0 w = u - Φ *ᵥ (w - tr 0 w) := by
    rw [mulVec_sub, hw, ΦΨ, sub_sub_cancel]
  have lt : HasDegreeLT (N : ℤ) (Φ *ᵥ tr 0 w) := by
    rw [e]
    exact degLT_sub (degLT_mono hu (by omega))
      (degLT_mulVec h.bound (degLT_sub_tr 0 w) (by omega))
  have z₁ : cpair (tr (N : ℤ) R) (Φ *ᵥ tr 0 w) = 0 :=
    cpair_eq_zero (a := (N : ℤ)) (Or.inr ⟨degGE_tr _ _, lt⟩)
  have ΦHR : Φᴴ *ᵥ R = sign (k + 1) • Q := by
    rw [herm.conjTranspose, smul_mulVec, hR, ΦΨ]
  have z₂ : cpair R (Φ *ᵥ (w - tr 0 w)) = 0 := by
    rw [cpair_mulVec, ΦHR]
    refine cpair_eq_zero (a := 0) (Or.inr ⟨?_, degLT_sub_tr _ _⟩)
    intro i d hd
    rw [Pi.smul_apply, map_zsmul, Q0 i d hd, smul_zero]
  have ΨH : Ψᴴ = sign (k + 1) • Ψ := by
    have h₁ : Ψᴴ * Φᴴ = 1 := by rw [← conjTranspose_mul, h.left, conjTranspose_one]
    have h₃ : Φᴴ * (sign (k + 1) • Ψ) = 1 := by
      rw [herm.conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, εε, one_smul, h.left]
    calc Ψᴴ = Ψᴴ * (Φᴴ * (sign (k + 1) • Ψ)) := by rw [h₃, Matrix.mul_one]
      _ = sign (k + 1) • Ψ := by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have adj : cpair R u = cpair Q (Ψᴴ *ᵥ u) := by rw [cpair_mulVec, conjTranspose_conjTranspose]
  have z (x y : Fin r → C) (s : ℤ) : cpair x (s • y) = s • cpair x y := by
    rw [cpair, cpair, dotProduct_smul, map_zsmul]
  have zl (x y : Fin r → C) (s : ℤ) : cpair (s • x) y = s • cpair x y := by
    rw [cpair, cpair, star_zsmul, smul_dotProduct, map_zsmul]
  rw [zl, cpair_sub_left, z₁, sub_zero, e, cpair_sub_right, z₂, sub_zero, adj, ΨH, smul_mulVec,
    z, smul_smul, ← neg_smul, show -(sign k * sign (k + 1)) = 1 by
      rw [sign_succ, mul_neg, neg_neg, QuadraticQuotient.sign_mul_sign], one_smul]

theorem value_second (P P' : Fin r → C) (P0 : HasDegreeGE 0 P) :
    -cpair (-(Ψ *ᵥ tr 0 (Φ *ᵥ P))) (Φ *ᵥ tr 0 (Ψ *ᵥ (Φ *ᵥ P' - tr 0 (Φ *ᵥ P')))) =
      -(sign (k + 1) • cpair (Φ *ᵥ P - tr 0 (Φ *ᵥ P))
        (Ψ *ᵥ (Φ *ᵥ P' - tr 0 (Φ *ᵥ P')))) := by
  have ΦΨ (z : Fin r → C) : Φ *ᵥ (Ψ *ᵥ z) = z := by rw [mulVec_mulVec, h.left, one_mulVec]
  have ΨΦ (z : Fin r → C) : Ψ *ᵥ (Φ *ᵥ z) = z := by rw [mulVec_mulVec, h.right, one_mulVec]
  set u := Φ *ᵥ P - tr 0 (Φ *ᵥ P) with hu
  set u' := Φ *ᵥ P' - tr 0 (Φ *ᵥ P') with hu'
  have low : HasDegreeLT 0 u := degLT_sub_tr _ _
  have low' : HasDegreeLT 0 u' := degLT_sub_tr _ _
  set w' := Ψ *ᵥ u' with hw'
  have y : -(Ψ *ᵥ tr 0 (Φ *ᵥ P)) = Ψ *ᵥ u - P := by
    rw [hu, mulVec_sub, ΨΦ]
    abel
  have e : Φ *ᵥ tr 0 w' = u' - Φ *ᵥ (w' - tr 0 w') := by
    rw [mulVec_sub, hw', ΦΨ, sub_sub_cancel]
  have z₁ : cpair P u' = 0 := cpair_eq_zero (a := 0) (Or.inr ⟨P0, low'⟩)
  have z₂ : cpair (Φᴴ *ᵥ P) (w' - tr 0 w') = sign (k + 1) • cpair (Φ *ᵥ P) (w' - tr 0 w') := by
    rw [herm.conjTranspose, smul_mulVec, cpair, cpair, star_zsmul, smul_dotProduct, map_zsmul]
  have εε : sign (k + 1) * sign (k + 1) = 1 := QuadraticQuotient.sign_mul_sign
  have adj : cpair (Ψ *ᵥ u) u' = sign (k + 1) • cpair u (Ψ *ᵥ u') := by
    have ΨH : Ψᴴ = sign (k + 1) • Ψ := by
      have h₁ : Ψᴴ * Φᴴ = 1 := by rw [← conjTranspose_mul, h.left, conjTranspose_one]
      have h₃ : Φᴴ * (sign (k + 1) • Ψ) = 1 := by
        rw [herm.conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, εε, one_smul, h.left]
      calc Ψᴴ = Ψᴴ * (Φᴴ * (sign (k + 1) • Ψ)) := by rw [h₃, Matrix.mul_one]
        _ = sign (k + 1) • Ψ := by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
    have a₁ : cpair (Ψ *ᵥ u) u' = cpair u (Ψᴴ *ᵥ u') := by
      rw [cpair_mulVec, conjTranspose_conjTranspose]
    rw [a₁, ΨH, smul_mulVec, cpair, cpair, dotProduct_smul, map_zsmul]
  have adj' : cpair (Ψ *ᵥ u) (Φ *ᵥ (w' - tr 0 w')) =
      sign (k + 1) • cpair u (w' - tr 0 w') := by
    have ΦHΨ : Φᴴ *ᵥ (Ψ *ᵥ u) = sign (k + 1) • u := by
      rw [herm.conjTranspose, smul_mulVec, ΦΨ]
    rw [cpair_mulVec, ΦHΨ, cpair, cpair, star_zsmul, smul_dotProduct, map_zsmul]
  have split : cpair (Φ *ᵥ P) (w' - tr 0 w') = cpair u (w' - tr 0 w') := by
    have z : cpair (tr 0 (Φ *ᵥ P)) (w' - tr 0 w') = 0 :=
      cpair_eq_zero (a := 0) (Or.inr ⟨degGE_tr _ _, degLT_sub_tr _ _⟩)
    rw [hu, cpair_sub_left, z, sub_zero]
  have main : cpair (Ψ *ᵥ u - P) (Φ *ᵥ tr 0 w') = sign (k + 1) • cpair u (Ψ *ᵥ u') := by
    have expand (z z' : Fin r → C) : cpair (Ψ *ᵥ u - P) (z - z') =
        cpair (Ψ *ᵥ u) z - cpair (Ψ *ᵥ u) z' - (cpair P z - cpair P z') := by
      rw [cpair_sub_left, cpair_sub_right, cpair_sub_right]
    rw [e, expand, z₁, zero_sub, adj, adj', cpair_mulVec Φ P, z₂, split]
    abel
  rw [y, main]

end Decompose

end Novikov.WallSurgery.Tori.EvenResidue
