module

public import Novikov.WallSurgery.Tori.Laurent.Degrees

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

def beta (Φ : Matrix ι ι R) (N : ℕ) (x : ι → R) : ι × Fin N ⊕ ι × Fin N → A :=
  Sum.elim (coords N x) (coords N (Φ *ᵥ x))

def gamma (Φ : Matrix ι ι R) (N : ℕ) (y : ι → R) : ι × Fin N ⊕ ι × Fin N → A :=
  Sum.elim (-coords N y) (coords N (Φ *ᵥ (y - tr 0 y)))

structure InL (Φ : Matrix ι ι (LaurentCoeff (n + 1))) (N : ℕ)
    (x : ι → LaurentCoeff (n + 1)) : Prop where
  ge : HasDegreeGE 0 x
  lt : HasDegreeLT (N : ℤ) (Φ *ᵥ x)

structure InK (Φ : Matrix ι ι (LaurentCoeff (n + 1))) (N : ℕ)
    (y : ι → LaurentCoeff (n + 1)) : Prop where
  lt : HasDegreeLT (N : ℤ) y
  ge : HasDegreeGE 0 (Φ *ᵥ y)

def lagL (Φ : Matrix ι ι (LaurentCoeff (n + 1))) (N : ℕ) :
    Submodule (LaurentCoeff n) (ι × Fin N ⊕ ι × Fin N → LaurentCoeff n) where
  carrier := {v | ∃ x, InL Φ N x ∧ v = beta Φ N x}
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨x + y, ⟨degGE_add hx.ge hy.ge, ?_⟩, ?_⟩
    · rw [mulVec_add]
      exact degLT_add hx.lt hy.lt
    · rw [beta, beta, beta, mulVec_add, coords_add, coords_add, Sum.elim_add_add]
  zero_mem' := by
    refine ⟨0, ⟨fun _ _ _ => map_zero _, ?_⟩, ?_⟩
    · rw [mulVec_zero]
      exact fun _ _ _ => map_zero _
    · rw [beta, mulVec_zero, coords_zero, Sum.elim_zero_zero]
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    refine ⟨incl n c • x, ⟨degGE_smul hx.ge c, ?_⟩, ?_⟩
    · rw [mulVec_smul]
      exact degLT_smul hx.lt c
    · rw [beta, beta, mulVec_smul, coords_smul, coords_smul]
      funext i
      rcases i with i | i <;> rfl

def lagK (Φ : Matrix ι ι (LaurentCoeff (n + 1))) (N : ℕ) :
    Submodule (LaurentCoeff n) (ι × Fin N ⊕ ι × Fin N → LaurentCoeff n) where
  carrier := {v | ∃ y, InK Φ N y ∧ v = gamma Φ N y}
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨x + y, ⟨degLT_add hx.lt hy.lt, ?_⟩, ?_⟩
    · rw [mulVec_add]
      exact degGE_add hx.ge hy.ge
    · have e : x + y - tr 0 (x + y) = (x - tr 0 x) + (y - tr 0 y) := by
        rw [tr_add]
        abel
      rw [gamma, gamma, gamma, e, mulVec_add, coords_add, coords_add, neg_add, Sum.elim_add_add]
  zero_mem' := by
    refine ⟨0, ⟨fun _ _ _ => map_zero _, ?_⟩, ?_⟩
    · rw [mulVec_zero]
      exact fun _ _ _ => map_zero _
    · have e : (0 : ι → R) - tr 0 0 = 0 := by
        rw [tr_of_degLT (x := (0 : ι → R)) (fun _ _ _ => map_zero _), sub_zero]
      rw [gamma, e, mulVec_zero, coords_zero, neg_zero, Sum.elim_zero_zero]
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    refine ⟨incl n c • x, ⟨degLT_smul hx.lt c, ?_⟩, ?_⟩
    · rw [mulVec_smul]
      exact degGE_smul hx.ge c
    · have e : incl n c • x - tr 0 (incl n c • x) = incl n c • (x - tr 0 x) := by
        rw [tr_smul, smul_sub]
      rw [gamma, gamma, e, mulVec_smul, coords_smul, coords_smul]
      funext i
      rcases i with i | i
      · exact smul_neg c (coords N x i)
      · rfl

structure IsHermitianLift (k : ℕ) (Φ ψ : Matrix ι ι (LaurentCoeff (n + 1))) : Prop where
  eq : Φ = ψ + sign (k + 1) • ψᴴ

omit [Fintype ι] [DecidableEq ι] in
theorem IsHermitianLift.conjTranspose {Φ ψ : Matrix ι ι R} (h : IsHermitianLift k Φ ψ) :
    Φᴴ = sign (k + 1) • Φ := by
  rw [h.eq, conjTranspose_add, conjTranspose_zsmul, conjTranspose_conjTranspose, smul_add,
    smul_smul, QuadraticQuotient.sign_mul_sign, one_smul]
  exact add_comm _ _

theorem sign_succ (k : ℕ) : sign (k + 1) = -sign k := by
  rw [sign, sign, pow_succ, mul_neg_one]

def pair (Φ : Matrix ι ι (LaurentCoeff (n + 1))) (x y : ι → LaurentCoeff (n + 1)) :
    LaurentCoeff n :=
  coef n 0 (star x ⬝ᵥ Φ *ᵥ y)

omit [DecidableEq ι] in
theorem pair_star {Φ ψ : Matrix ι ι R} (h : IsHermitianLift k Φ ψ) (x y : ι → R) :
    coef n 0 (star (Φ *ᵥ x) ⬝ᵥ y) = sign (k + 1) • pair Φ x y := by
  rw [pair, star_mulVec, ← dotProduct_mulVec, h.conjTranspose, smul_mulVec, dotProduct_smul,
    map_zsmul]

omit [DecidableEq ι] in
theorem coef_pair_mem {Φ ψ : Matrix ι ι R} (h : IsHermitianLift k Φ ψ) (x : ι → R) :
    QuadraticQuotient.mk (w := (1 : FreeAbelian n →* ℤˣ)) (k := k) (pair Φ x x) = 0 := by
  set t := coef n 0 (star x ⬝ᵥ ψ *ᵥ x) with ht
  have e : pair Φ x x = t - sign k • star t := by
    have h₁ : star x ⬝ᵥ ψᴴ *ᵥ x = star (star x ⬝ᵥ ψ *ᵥ x) := by
      rw [dotProduct_mulVec, ← star_mulVec]
      exact star_dotProduct _ _
    rw [pair, h.eq, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, map_add,
      map_zsmul, h₁, coef_star, neg_zero, ← ht, sign_succ, neg_smul, ← sub_eq_add_neg]
  rw [e]
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨t, rfl⟩

omit [DecidableEq ι] in
theorem pair_eq_zero {Φ : Matrix ι ι R} {x y : ι → R} {a : ℤ}
    (h : (HasDegreeLT a x ∧ HasDegreeGE a (Φ *ᵥ y)) ∨
      (HasDegreeGE a x ∧ HasDegreeLT a (Φ *ᵥ y))) : pair Φ x y = 0 :=
  coef_zero_dot_eq_zero h

omit [DecidableEq ι] in
theorem pair_sub_left (Φ : Matrix ι ι R) (x x' y : ι → R) :
    pair Φ (x - x') y = pair Φ x y - pair Φ x' y := by
  rw [pair, pair, pair, star_sub, sub_dotProduct, map_sub]

omit [DecidableEq ι] in
theorem pair_sub_right (Φ : Matrix ι ι R) (x y y' : ι → R) :
    pair Φ x (y - y') = pair Φ x y - pair Φ x y' := by
  rw [pair, pair, pair, mulVec_sub, dotProduct_sub, map_sub]

theorem isIsotropic_lagL {Φ ψ : Matrix ι ι R} (h : IsHermitianLift k Φ ψ) (N : ℕ) :
    IsIsotropic k (lagL Φ N) := by
  have first (x y : ι → R) (hx : InL Φ N x) (hy : InL Φ N y) :
      star (coords N x) ⬝ᵥ coords N (Φ *ᵥ y) = pair Φ x y := by
    rw [dot_coords, poly_coords, tr_of_degGE hx.ge]
    change pair Φ (x - tr (N : ℤ) x) y = _
    rw [pair_sub_left, pair_eq_zero (x := tr (N : ℤ) x) (Or.inr ⟨degGE_tr _ _, hy.lt⟩), sub_zero]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [planes_pairing]
    change star (coords N x) ⬝ᵥ coords N (Φ *ᵥ y) +
      sign k • (star (coords N (Φ *ᵥ x)) ⬝ᵥ coords N y) = 0
    have second : star (coords N (Φ *ᵥ x)) ⬝ᵥ coords N y = sign (k + 1) • pair Φ x y := by
      rw [coords_dot, poly_coords, tr_of_degGE hy.ge, dotProduct_sub, map_sub,
        coef_zero_dot_eq_zero (u := Φ *ᵥ x) (v := tr (N : ℤ) y) (Or.inl ⟨hx.lt, degGE_tr _ _⟩),
        sub_zero, pair_star h]
    rw [first x y hx hy, second, smul_smul, sign_succ, mul_neg, QuadraticQuotient.sign_mul_sign,
      neg_one_smul, add_neg_cancel]
  · rintro _ ⟨x, hx, rfl⟩
    rw [planes_selfInt]
    change QuadraticQuotient.mk (star (coords N x) ⬝ᵥ coords N (Φ *ᵥ x)) = 0
    rw [first x x hx hx]
    exact coef_pair_mem h x

theorem isIsotropic_lagK {Φ ψ : Matrix ι ι R} (h : IsHermitianLift k Φ ψ) (N : ℕ) :
    IsIsotropic k (lagK Φ N) := by
  have polyc (y : ι → R) (hy : InK Φ N y) : poly N (coords N y) = tr 0 y := by
    rw [poly_coords, tr_of_degLT hy.lt, sub_zero]
  have low (y : ι → R) : HasDegreeLT 0 (y - tr 0 y) := degLT_sub_tr _ _
  have key (x y : ι → R) (hx : InK Φ N x) (hy : InK Φ N y) :
      star (-coords N x) ⬝ᵥ coords N (Φ *ᵥ (y - tr 0 y)) =
        -(pair Φ x y - pair Φ (tr 0 x) (tr 0 y)) := by
    rw [star_neg, neg_dotProduct, dot_coords, polyc x hx]
    change -(pair Φ (tr 0 x) (y - tr 0 y)) = _
    have h₁ : pair Φ (x - tr 0 x) y = 0 := pair_eq_zero (a := 0) (Or.inl ⟨low x, hy.ge⟩)
    rw [pair_sub_left, sub_eq_zero] at h₁
    rw [pair_sub_right, ← h₁]
  have flip (x y : ι → R) (hx : InK Φ N x) (hy : InK Φ N y) :
      pair Φ x (tr 0 y) = pair Φ x y := by
    have h₁ : coef n 0 (star (Φ *ᵥ x) ⬝ᵥ (y - tr 0 y)) = 0 :=
      coef_zero_dot_eq_zero (a := 0) (Or.inr ⟨hx.ge, low y⟩)
    rw [pair_star h, pair_sub_right, smul_sub, sub_eq_zero] at h₁
    have h₂ := congrArg (fun t => sign (k + 1) • t) h₁
    simp only [smul_smul, QuadraticQuotient.sign_mul_sign, one_smul] at h₂
    exact h₂.symm
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [planes_pairing]
    change star (-coords N x) ⬝ᵥ coords N (Φ *ᵥ (y - tr 0 y)) +
      sign k • (star (coords N (Φ *ᵥ (x - tr 0 x))) ⬝ᵥ -coords N y) = 0
    have second : star (coords N (Φ *ᵥ (x - tr 0 x))) ⬝ᵥ -coords N y =
        -(sign (k + 1) • (pair Φ x y - pair Φ (tr 0 x) (tr 0 y))) := by
      rw [dotProduct_neg, coords_dot, polyc y hy, pair_star h, pair_sub_left, flip x y hx hy]
    rw [key x y hx hy, second, smul_neg, smul_smul, sign_succ, mul_neg,
      QuadraticQuotient.sign_mul_sign, neg_one_smul, neg_neg, neg_add_cancel]
  · rintro _ ⟨x, hx, rfl⟩
    rw [planes_selfInt]
    change QuadraticQuotient.mk (star (-coords N x) ⬝ᵥ coords N (Φ *ᵥ (x - tr 0 x))) = 0
    rw [key x x hx hx, map_neg, map_sub, coef_pair_mem h, coef_pair_mem h, sub_zero, neg_zero]

structure IsBoundedInverse (m : ℕ) (Φ Ψ : Matrix ι ι (LaurentCoeff (n + 1))) : Prop where
  left : Φ * Ψ = 1
  right : Ψ * Φ = 1
  bound : Bounded (m : ℤ) Φ
  boundInv : Bounded (m : ℤ) Ψ

theorem lagK_sup_lagL {Φ Ψ : Matrix ι ι R} {m N : ℕ} (h : IsBoundedInverse m Φ Ψ)
    (hmN : m ≤ N) : lagK Φ N ⊔ lagL Φ N = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  set s := v ∘ Sum.inl with hs
  set t := v ∘ Sum.inr with ht
  set S := poly N s with hS
  set T := poly N t with hT
  set u := Φ *ᵥ S with hu
  set w := Ψ *ᵥ (u - tr 0 u + T) with hw
  set x := tr 0 w with hx
  set y := -(Ψ *ᵥ tr 0 u) + (Ψ *ᵥ T - tr (N : ℤ) (Ψ *ᵥ T)) with hy
  have S0 : HasDegreeGE 0 S := degGE_poly _ _
  have SN : HasDegreeLT (N : ℤ) S := degLT_poly _ _
  have T0 : HasDegreeGE 0 T := degGE_poly _ _
  have TN : HasDegreeLT (N : ℤ) T := degLT_poly _ _
  have low : HasDegreeLT 0 (u - tr 0 u) := degLT_sub_tr _ _
  have bN : Bounded (N : ℤ) Φ := h.bound.mono (by omega)
  have bN' : Bounded (N : ℤ) Ψ := h.boundInv.mono (by omega)
  have ΦΨ (z : ι → R) : Φ *ᵥ (Ψ *ᵥ z) = z := by rw [mulVec_mulVec, h.left, one_mulVec]
  have ΨΦ (z : ι → R) : Ψ *ᵥ (Φ *ᵥ z) = z := by rw [mulVec_mulVec, h.right, one_mulVec]
  have Φx : Φ *ᵥ x = (u - tr 0 u + T) - Φ *ᵥ (w - tr 0 w) := by
    have e : Φ *ᵥ w = u - tr 0 u + T := by rw [hw, ΦΨ]
    rw [mulVec_sub, e, ← hx]
    abel
  have xL : InL Φ N x := by
    refine ⟨degGE_tr _ _, ?_⟩
    rw [Φx]
    refine degLT_sub (degLT_add (degLT_mono low (by omega)) TN) ?_
    exact degLT_mulVec bN (degLT_sub_tr 0 w) (by omega)
  have ye : y = Ψ *ᵥ (u - tr 0 u) - S - tr (N : ℤ) (Ψ *ᵥ T) + Ψ *ᵥ T := by
    have e : Ψ *ᵥ tr 0 u = S - Ψ *ᵥ (u - tr 0 u) := by
      rw [mulVec_sub, hu, ΨΦ, sub_sub_cancel]
    rw [hy, e]
    abel
  have Φy : Φ *ᵥ y = -tr 0 u + T - Φ *ᵥ tr (N : ℤ) (Ψ *ᵥ T) := by
    rw [hy, mulVec_add, mulVec_neg, mulVec_sub, ΦΨ, ΦΨ]
    abel
  have yK : InK Φ N y := by
    refine ⟨?_, ?_⟩
    · rw [hy]
      refine degLT_add ?_ (degLT_sub_tr _ _)
      have e : Ψ *ᵥ tr 0 u = S - Ψ *ᵥ (u - tr 0 u) := by
        rw [mulVec_sub, hu, ΨΦ, sub_sub_cancel]
      have h' : HasDegreeLT (N : ℤ) (Ψ *ᵥ tr 0 u) := by
        rw [e]
        exact degLT_sub SN (degLT_mulVec bN' low (by omega))
      intro i j hj
      rw [Pi.neg_apply, map_neg, h' i j hj, neg_zero]
    · rw [Φy]
      refine degGE_sub (degGE_add ?_ T0) (degGE_mulVec bN (degGE_tr _ _) (by omega))
      intro i j hj
      rw [Pi.neg_apply, map_neg, degGE_tr 0 u i j hj, neg_zero]
  have wy : w - y = S + tr (N : ℤ) (Ψ *ᵥ T) := by
    rw [ye, hw, mulVec_add]
    abel
  have diff : w - tr 0 w = y - tr 0 y := by
    have h0 : HasDegreeGE 0 (w - y) := by
      rw [wy]
      exact degGE_add S0 (degGE_mono (degGE_tr _ _) (by omega))
    have e := tr_of_degGE h0
    rw [tr_sub] at e
    calc w - tr 0 w = (w - y) - (tr 0 w - tr 0 y) + (y - tr 0 y) := by abel
      _ = y - tr 0 y := by rw [e, sub_self, zero_add]
  have first : coords N x - coords N y = s := by
    have h₁ : coords N x = coords N w := by
      funext p
      change coef n _ (tr 0 w p.1) = coef n _ (w p.1)
      rw [coef_tr, ite_eq_left (by omega)]
    rw [h₁, ← coords_sub, wy, coords_add]
    have h₂ : coords N (tr (N : ℤ) (Ψ *ᵥ T)) = 0 := by
      rw [← coords_zero (ι := ι) (n := n) N]
      exact coords_eq_of_degGE (by rw [sub_zero]; exact degGE_tr _ _)
    rw [h₂, add_zero, hS, coords_poly]
  have second : coords N (Φ *ᵥ x) + coords N (Φ *ᵥ (y - tr 0 y)) = t := by
    rw [Φx, diff, ← coords_add, sub_add_cancel, coords_add]
    have h₁ : coords N (u - tr 0 u) = 0 := by
      funext p
      exact low p.1 _ (by omega)
    rw [h₁, zero_add, hT, coords_poly]
  refine Submodule.mem_sup.2 ⟨gamma Φ N y, ⟨y, yK, rfl⟩, beta Φ N x, ⟨x, xL, rfl⟩, ?_⟩
  rw [beta, gamma, ← Sum.elim_add_add, neg_add_eq_sub, first, add_comm, second, hs, ht,
    Sum.elim_comp_inl_inr]
end Novikov.WallSurgery.Tori.EvenResidue
