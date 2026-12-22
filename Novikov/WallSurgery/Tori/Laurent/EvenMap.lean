module

public import Novikov.WallSurgery.Tori.Laurent.EvenTransport
public import Novikov.WallSurgery.Tori.Laurent.Transfer

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Novikov.WallSurgery.Odd (planes)
open Matrix
open scoped Matrix

variable {n k : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "A" => LaurentCoeff n

local notation "R" => LaurentCoeff (n + 1)

local notation "W" => (1 : FreeAbelian n →* ℤˣ)

local notation "Wz" => (1 : FreeAbelian (n + 1) →* ℤˣ)

def Residue (k : ℕ) (Φ : Matrix ι ι (LaurentCoeff (n + 1)))
    (θ : OddLGroup (1 : FreeAbelian n →* ℤˣ) k) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, IsStableClass k (lagL Φ N) θ

theorem Residue.unique {Φ : Matrix ι ι R} {θ θ' : OddLGroup W k} (h : Residue k Φ θ)
    (h' : Residue k Φ θ') : θ = θ' := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨M, hM⟩ := h'
  exact (hN _ (le_max_left N M)).unique (hM _ (le_max_right N M))

structure IsEvenMatrix (k : ℕ) (Φ : Matrix ι ι (LaurentCoeff (n + 1))) : Prop where
  lift : ∃ ψ, IsHermitianLift k Φ ψ
  inverse : ∃ Ψ, Φ * Ψ = 1 ∧ Ψ * Φ = 1

theorem exists_boundedInverse {Φ Ψ : Matrix ι ι R} (h₁ : Φ * Ψ = 1) (h₂ : Ψ * Φ = 1) :
    ∃ m : ℕ, IsBoundedInverse m Φ Ψ := by
  obtain ⟨a, ha⟩ := exists_bounded Φ
  obtain ⟨b, hb⟩ := exists_bounded Ψ
  exact ⟨max a b, h₁, h₂, ha.mono (by omega), hb.mono (by omega)⟩

omit [Fintype ι] in
theorem bounded_one (m : ℤ) (hm : 0 ≤ m) : Bounded m (1 : Matrix ι ι R) := by
  intro i j d hd
  rw [one_apply] at hd
  split_ifs at hd
  · have e : coef n d (1 : R) = if d = 0 then 1 else 0 := by
      rw [← map_one (incl n), coef_incl]
    rw [e] at hd
    split_ifs at hd with h
    · omega
    · exact absurd rfl hd
  · rw [map_zero] at hd
    exact absurd rfl hd

theorem boundedInverse_one : IsBoundedInverse 0 (1 : Matrix ι ι R) 1 :=
  ⟨Matrix.one_mul _, Matrix.one_mul _, bounded_one _ le_rfl, bounded_one _ le_rfl⟩

theorem exists_residue_of_bounded {Φ Ψ ψ : Matrix ι ι R} (hψ : IsHermitianLift k Φ ψ) {m : ℕ}
    (h : IsBoundedInverse m Φ Ψ) :
    ∃ θ : OddLGroup W k, ∀ N ≥ m, IsStableClass k (lagL Φ N) θ := by
  obtain ⟨θ, hθ⟩ := exists_isStableClass (isIsotropic_lagL hψ m) (isIsotropic_lagK hψ m)
    (lagK_sup_lagL h le_rfl)
  refine ⟨θ, fun N hN => ?_⟩
  have data : ChangeData m 0 N Φ Ψ 1 1 := ⟨h, boundedInverse_one, by omega⟩
  have t := data.transport hψ hθ
  rwa [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at t

theorem exists_residue {Φ : Matrix ι ι R} (h : IsEvenMatrix k Φ) :
    ∃ θ : OddLGroup W k, Residue k Φ θ := by
  obtain ⟨ψ, hψ⟩ := h.lift
  obtain ⟨Ψ, h₁, h₂⟩ := h.inverse
  obtain ⟨m, hm⟩ := exists_boundedInverse h₁ h₂
  obtain ⟨θ, hθ⟩ := exists_residue_of_bounded hψ hm
  exact ⟨θ, m, hθ⟩

theorem Residue.change {Φ P Q : Matrix ι ι R} {θ : OddLGroup W k} (h : Residue k Φ θ)
    (hΦ : IsEvenMatrix k Φ) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    Residue k (Pᴴ * Φ * P) θ := by
  obtain ⟨ψ, hψ⟩ := hΦ.lift
  obtain ⟨Ψ, h₁, h₂⟩ := hΦ.inverse
  obtain ⟨m, hm⟩ := exists_boundedInverse h₁ h₂
  obtain ⟨M, hM⟩ := exists_boundedInverse hPQ hQP
  obtain ⟨N₀, hN₀⟩ := h
  refine ⟨max N₀ m + 2 * M, fun N hN => ?_⟩
  have data : ChangeData (max N₀ m) M N Φ Ψ P Q :=
    ⟨⟨hm.left, hm.right, hm.bound.mono (by omega), hm.boundInv.mono (by omega)⟩, hM, hN⟩
  exact data.transport hψ (hN₀ _ (le_max_left _ _))

omit [DecidableEq ι] [DecidableEq κ] in
theorem lagL_submatrix (e : ι ≃ κ) (Φ : Matrix ι ι R) (N : ℕ) :
    lagL (Φ.submatrix e.symm e.symm) N =
      lagReindex (e.prodCongr (Equiv.refl (Fin N))) (lagL Φ N) := by
  have key (x : κ → R) : beta Φ N (x ∘ e) =
      beta (Φ.submatrix e.symm e.symm) N x ∘
        (e.prodCongr (Equiv.refl (Fin N))).sumCongr (e.prodCongr (Equiv.refl (Fin N))) := by
    have h : Φ *ᵥ (x ∘ e) = (Φ.submatrix e.symm e.symm *ᵥ x) ∘ e := by
      rw [submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id]
    funext p
    rcases p with p | p
    · rfl
    · exact congrArg (coef n _) (congrFun h p.1)
  have inL (x : κ → R) : InL Φ N (x ∘ e) ↔ InL (Φ.submatrix e.symm e.symm) N x := by
    have h : Φ *ᵥ (x ∘ e) = (Φ.submatrix e.symm e.symm *ᵥ x) ∘ e := by
      rw [submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id]
    constructor
    · intro hx
      refine ⟨fun i d hd => ?_, fun i d hd => ?_⟩
      · have := hx.ge (e.symm i) d hd
        rwa [Function.comp_apply, e.apply_symm_apply] at this
      · have := hx.lt (e.symm i) d hd
        rwa [h, Function.comp_apply, e.apply_symm_apply] at this
    · intro hx
      refine ⟨fun i d hd => hx.ge (e i) d hd, fun i d hd => ?_⟩
      rw [h]
      exact hx.lt (e i) d hd
  ext v
  rw [mem_lagReindex]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x ∘ e, (inL x).2 hx, (key x).symm⟩
  · rintro ⟨y, hy, hv⟩
    have ye : y = (y ∘ e.symm) ∘ e := by
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    refine ⟨y ∘ e.symm, (inL _).1 (ye ▸ hy), ?_⟩
    refine ((e.prodCongr (Equiv.refl (Fin N))).sumCongr
      (e.prodCongr (Equiv.refl (Fin N)))).surjective.injective_comp_right ?_
    exact hv.trans ((congrArg (beta Φ N) ye).trans (key _))

theorem Residue.submatrix {Φ : Matrix ι ι R} {θ : OddLGroup W k} (h : Residue k Φ θ)
    (e : ι ≃ κ) : Residue k (Φ.submatrix e.symm e.symm) θ := by
  obtain ⟨N₀, hN₀⟩ := h
  refine ⟨N₀, fun N hN => ?_⟩
  rw [lagL_submatrix]
  exact (hN₀ N hN).reindex _

omit [DecidableEq ι] [DecidableEq κ] in
theorem lagL_fromBlocks (Φ : Matrix ι ι R) (Φ' : Matrix κ κ R) (N : ℕ) :
    lagL (fromBlocks Φ 0 0 Φ') N =
      lagReindex (Equiv.sumProdDistrib ι κ (Fin N)).symm (lagSum (lagL Φ N) (lagL Φ' N)) := by
  have mv (x : ι ⊕ κ → R) : fromBlocks Φ 0 0 Φ' *ᵥ x =
      Sum.elim (Φ *ᵥ (x ∘ Sum.inl)) (Φ' *ᵥ (x ∘ Sum.inr)) := by
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  have inL (x : ι ⊕ κ → R) : InL (fromBlocks Φ 0 0 Φ') N x ↔
      InL Φ N (x ∘ Sum.inl) ∧ InL Φ' N (x ∘ Sum.inr) := by
    constructor
    · intro hx
      refine ⟨⟨fun i d hd => hx.ge _ d hd, fun i d hd => ?_⟩,
        ⟨fun i d hd => hx.ge _ d hd, fun i d hd => ?_⟩⟩
      · have := hx.lt (Sum.inl i) d hd
        rwa [mv] at this
      · have := hx.lt (Sum.inr i) d hd
        rwa [mv] at this
    · rintro ⟨h₁, h₂⟩
      refine ⟨fun i d hd => ?_, fun i d hd => ?_⟩
      · rcases i with i | i
        · exact h₁.ge i d hd
        · exact h₂.ge i d hd
      · rw [mv]
        rcases i with i | i
        · exact h₁.lt i d hd
        · exact h₂.lt i d hd
  set f := (Equiv.sumProdDistrib ι κ (Fin N)).symm with hf
  have left (x : ι ⊕ κ → R) :
      (beta (fromBlocks Φ 0 0 Φ') N x ∘ f.sumCongr f) ∘ leftPlane (ι × Fin N) (κ × Fin N) =
        beta Φ N (x ∘ Sum.inl) := by
    funext p
    rcases p with p | p
    · rfl
    · change coef n _ ((fromBlocks Φ 0 0 Φ' *ᵥ x) (Sum.inl p.1)) = _
      rw [mv]
      rfl
  have right (x : ι ⊕ κ → R) :
      (beta (fromBlocks Φ 0 0 Φ') N x ∘ f.sumCongr f) ∘ rightPlane (ι × Fin N) (κ × Fin N) =
        beta Φ' N (x ∘ Sum.inr) := by
    funext p
    rcases p with p | p
    · rfl
    · change coef n _ ((fromBlocks Φ 0 0 Φ' *ᵥ x) (Sum.inr p.1)) = _
      rw [mv]
      rfl
  ext v
  rw [mem_lagReindex, mem_lagSum]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x ∘ Sum.inl, ((inL x).1 hx).1, left x⟩, x ∘ Sum.inr, ((inL x).1 hx).2, right x⟩
  · rintro ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩
    refine ⟨Sum.elim a b, (inL _).2 ⟨ha, hb⟩, ?_⟩
    refine (f.sumCongr f).surjective.injective_comp_right ?_
    change v ∘ f.sumCongr f = beta (fromBlocks Φ 0 0 Φ') N (Sum.elim a b) ∘ f.sumCongr f
    conv_lhs => rw [← sumVec_eta (v ∘ f.sumCongr f), h₁, h₂]
    conv_rhs => rw [← sumVec_eta (beta (fromBlocks Φ 0 0 Φ') N (Sum.elim a b) ∘ f.sumCongr f),
      left, right]
    rfl

theorem Residue.fromBlocks {Φ : Matrix ι ι R} {Φ' : Matrix κ κ R} {θ φ : OddLGroup W k}
    (h : Residue k Φ θ) (h' : Residue k Φ' φ) :
    Residue k (Matrix.fromBlocks Φ 0 0 Φ') (θ + φ) := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨M, hM⟩ := h'
  refine ⟨max N M, fun L hL => ?_⟩
  rw [lagL_fromBlocks]
  exact ((hN L (by omega)).sum (hM L (by omega))).reindex _

theorem residue_of_constant {Φ Ψ ψ : Matrix ι ι R} (hψ : IsHermitianLift k Φ ψ)
    (h : IsBoundedInverse 0 Φ Ψ) : Residue k Φ (0 : OddLGroup W k) := by
  obtain ⟨θ, hθ⟩ := exists_residue_of_bounded hψ h
  have z : lagL Φ 0 = lagF n (ι × Fin 0) := by
    have sub : Subsingleton (ι × Fin 0 ⊕ ι × Fin 0 → A) := inferInstance
    refine Submodule.ext fun v => ?_
    rw [Subsingleton.elim v 0]
    exact iff_of_true (zero_mem _) (zero_mem _)
  have h0 : IsStableClass k (lagL Φ 0) (0 : OddLGroup W k) := by
    rw [z]
    exact isLagClass_lagF.isStableClass
  have e : θ = 0 := (hθ 0 le_rfl).unique h0
  exact ⟨0, e ▸ hθ⟩

def tau {m p d : ℕ} (ρ : MatrixRep m p d) (u₀ : Fin d) (x : κ → LaurentRing m) :
    κ × Fin d → LaurentRing p :=
  fun q => ρ.toRingHom (x q.1) q.2 u₀

omit [DecidableEq κ] in
theorem mat_mulVec_tau {m p d : ℕ} (ρ : MatrixRep m p d) (u₀ : Fin d) {ι' : Type}
    (M : Matrix ι' κ (LaurentRing m)) (x : κ → LaurentRing m) :
    ρ.mat M *ᵥ tau ρ u₀ x = tau ρ u₀ (M *ᵥ x) := by
  funext q
  change ∑ r : κ × Fin d, ρ.toRingHom (M q.1 r.1) q.2 r.2 * ρ.toRingHom (x r.1) r.2 u₀ =
    ρ.toRingHom (∑ j, M q.1 j * x j) q.2 u₀
  rw [map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, Matrix.mul_apply]

section Transfer

variable {m : ℕ} (l : Fin m → ℕ) (hl : ∀ i, l i ≠ 0)

def zeroCoset (hl : ∀ i, l i ≠ 0) : Fin (∏ i, l i) :=
  finPiFinEquiv fun i => ⟨0, Nat.pos_of_ne_zero (hl i)⟩

theorem coeff_transferRingHom (a : LaurentCoeff m) (v : ∀ i, Fin (l i)) (h : Fin m → ℤ) :
    (OrientedGroupRing.toGroupRing (transferRingHom l hl a (finPiFinEquiv v)
      (zeroCoset l hl))).coeff (.ofAdd h) =
      (OrientedGroupRing.toGroupRing a).coeff (.ofAdd fun i => v i + l i * h i) := by
  classical
  induction a using Novikov.WallSurgery.Tori.laurent_induction with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Matrix.add_apply, map_add, map_add, MonoidAlgebra.coeff_add,
      MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy]
  | single g c =>
    have e : (transferRingHom l hl (Novikov.WallSurgery.Tori.monomial g c)
        (finPiFinEquiv v) (zeroCoset l hl)) =
        if cosetRem l hl g.toAdd (fun i => ⟨0, Nat.pos_of_ne_zero (hl i)⟩) = v then
          Novikov.WallSurgery.Tori.monomial (Multiplicative.ofAdd (cosetQuot l g.toAdd
            (fun i => ⟨0, Nat.pos_of_ne_zero (hl i)⟩))) c
        else 0 :=
      transferRingHom_monomial l hl g c v _
    rw [e]
    set z : ∀ i, Fin (l i) := fun i => ⟨0, Nat.pos_of_ne_zero (hl i)⟩ with hz
    have key : (cosetRem l hl g.toAdd z = v ∧ cosetQuot l g.toAdd z = h) ↔
        g = .ofAdd fun i => v i + l i * h i := by
      constructor
      · rintro ⟨h₁, h₂⟩
        refine Multiplicative.toAdd.injective (funext fun i => ?_)
        have := coset_spec l hl g.toAdd z i
        rw [h₁, h₂] at this
        rw [toAdd_ofAdd, this]
        simp [z]
      · rintro rfl
        refine coset_unique l hl _ _ _ _ fun i => ?_
        simp [z]
    change (OrientedGroupRing.toGroupRing _).coeff (Multiplicative.ofAdd h) =
      (Finsupp.single g c) (Multiplicative.ofAdd fun i => v i + l i * h i)
    rw [Finsupp.single_apply]
    split_ifs with h₁ h₂ h₂
    · change (Finsupp.single (Multiplicative.ofAdd (cosetQuot l g.toAdd z)) c) (Multiplicative.ofAdd h) = c
      have h₃ := (key.2 h₂).2
      rw [h₃, Finsupp.single_eq_same]
    · change (Finsupp.single (Multiplicative.ofAdd (cosetQuot l g.toAdd z)) c) (Multiplicative.ofAdd h) = 0
      refine Finsupp.single_eq_of_ne fun h₃ => h₂ ?_
      exact key.1 ⟨h₁, (Multiplicative.ofAdd.injective h₃).symm⟩
    · exact absurd (key.2 h₂).1 h₁
    · rw [map_zero]
      rfl

def cosetSection (y : Fin (∏ i, l i) → LaurentCoeff m) : LaurentCoeff m :=
  ∑ v : ∀ i, Fin (l i), Novikov.WallSurgery.Tori.monomial (.ofAdd fun i => ((v i : ℕ) : ℤ)) 1 *
    (untwisted (MonoidHom.mk' (fun g : FreeAbelian m =>
      (.ofAdd fun i => l i * g.toAdd i : FreeAbelian m))
      (fun _ _ => congrArg Multiplicative.ofAdd (funext fun _ => mul_add _ _ _)))).ringHom
      (y (finPiFinEquiv v))

theorem transferRingHom_section (y : Fin (∏ i, l i) → LaurentCoeff m) :
    (fun u => transferRingHom l hl (cosetSection l y) u (zeroCoset l hl)) = y := by
  set σ := (untwisted (MonoidHom.mk' (fun g : FreeAbelian m =>
    (.ofAdd fun i => l i * g.toAdd i : FreeAbelian m))
    (fun _ _ => congrArg Multiplicative.ofAdd (funext fun _ => mul_add _ _ _)))).ringHom with hσ
  have key (v w : ∀ i, Fin (l i)) (a : LaurentCoeff m) :
      transferRingHom l hl (Novikov.WallSurgery.Tori.monomial (.ofAdd fun i => ((v i : ℕ) : ℤ)) 1 *
        σ a) (finPiFinEquiv w) (zeroCoset l hl) = if v = w then a else 0 := by
    induction a using Novikov.WallSurgery.Tori.laurent_induction with
    | zero => rw [map_zero, mul_zero, map_zero, Matrix.zero_apply, ite_self]
    | add x y hx hy =>
      rw [map_add, mul_add, map_add, Matrix.add_apply, hx, hy]
      split_ifs
      · rfl
      · rw [add_zero]
    | single g c =>
      set z : ∀ i, Fin (l i) := fun i => ⟨0, Nat.pos_of_ne_zero (hl i)⟩ with hz
      have e₁ : Novikov.WallSurgery.Tori.monomial (.ofAdd fun i => ((v i : ℕ) : ℤ)) 1 *
          σ (Novikov.WallSurgery.Tori.monomial g c) =
          Novikov.WallSurgery.Tori.monomial (.ofAdd fun i => (v i : ℕ) + l i * g.toAdd i) c := by
        rw [hσ, Novikov.WallSurgery.Tori.ringHom_monomial,
          Novikov.WallSurgery.Tori.monomial_mul_monomial, one_mul]
        rfl
      have h := coset_unique l hl (fun i => (v i : ℕ) + l i * g.toAdd i) z v g.toAdd fun i => by
        simp [z]
      have e₂ := transferRingHom_monomial l hl (.ofAdd fun i => (v i : ℕ) + l i * g.toAdd i) c w z
      rw [e₁]
      refine e₂.trans ?_
      simp only [toAdd_ofAdd]
      rw [h.1, h.2, ofAdd_toAdd]
  funext u
  obtain ⟨w, rfl⟩ := finPiFinEquiv.surjective u
  rw [cosetSection, map_sum, Matrix.sum_apply, Finset.sum_congr rfl fun v _ => key v w _,
    Finset.sum_ite_eq' Finset.univ w, ite_eq_left (Finset.mem_univ _)]

omit [Fintype κ] [DecidableEq κ] in
theorem tau_surjective (y : κ × Fin (∏ i, l i) → LaurentCoeff m) :
    ∃ x : κ → LaurentCoeff m, tau (transferRep l hl) (zeroCoset l hl) x = y :=
  ⟨fun i => cosetSection l fun u => y (i, u), funext fun q =>
    congrFun (transferRingHom_section l hl fun u => y (q.1, u)) q.2⟩

theorem eq_zero_of_transferRingHom (a : LaurentCoeff m)
    (h : ∀ u, transferRingHom l hl a u (zeroCoset l hl) = 0) : a = 0 := by
  refine OrientedGroupRing.toGroupRing.injective (MonoidAlgebra.ext (Finsupp.ext fun g => ?_))
  set z : ∀ i, Fin (l i) := fun i => ⟨0, Nat.pos_of_ne_zero (hl i)⟩ with hz
  have h₁ := coeff_transferRingHom l hl a (cosetRem l hl g.toAdd z) (cosetQuot l g.toAdd z)
  rw [h, map_zero] at h₁
  have e : (Multiplicative.ofAdd fun i => ((cosetRem l hl g.toAdd z i : ℕ) : ℤ) +
      l i * cosetQuot l g.toAdd z i) = g := by
    refine Multiplicative.toAdd.injective (funext fun i => ?_)
    rw [toAdd_ofAdd, coset_spec]
    simp [z]
  rw [e] at h₁
  rw [map_zero]
  exact h₁.symm

end Transfer

def restrictLag {m p d : ℕ} (ρ : MatrixRep m p d) (u₀ : Fin d)
    (M : Submodule (LaurentCoeff m) (κ ⊕ κ → LaurentCoeff m))
    (σ : LaurentCoeff p →+* LaurentCoeff m)
    (hσ : ∀ c (x : κ → LaurentCoeff m), tau ρ u₀ (σ c • x) = c • tau ρ u₀ x) :
    Submodule (LaurentCoeff p) ((κ × Fin d) ⊕ (κ × Fin d) → LaurentCoeff p) where
  carrier := {v | ∃ w ∈ M, v = Sum.elim (tau ρ u₀ (w ∘ Sum.inl)) (tau ρ u₀ (w ∘ Sum.inr))}
  add_mem' := by
    have add (x y : κ → LaurentCoeff m) : tau ρ u₀ (x + y) = tau ρ u₀ x + tau ρ u₀ y :=
      funext fun q => by
        change ρ.toRingHom (x q.1 + y q.1) q.2 u₀ = _
        rw [map_add]
        rfl
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨x + y, add_mem hx hy, ?_⟩
    rw [← Sum.elim_add_add, ← add, ← add]
    rfl
  zero_mem' := by
    refine ⟨0, zero_mem _, funext fun q => ?_⟩
    rcases q with q | q
    all_goals
      change 0 = ρ.toRingHom 0 q.2 u₀
      rw [map_zero]
      rfl
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    refine ⟨σ c • x, M.smul_mem _ hx, funext fun q => ?_⟩
    rcases q with q | q
    · exact (congrFun (hσ c (x ∘ Sum.inl)) q).symm
    · exact (congrFun (hσ c (x ∘ Sum.inr)) q).symm

section Rescale

variable (l : Fin n → ℕ) (hl : ∀ i, l i ≠ 0)

def scaleHom : FreeAbelian n →* FreeAbelian n :=
  MonoidHom.mk' (fun g => .ofAdd fun i => l i * g.toAdd i)
    (fun _ _ => congrArg Multiplicative.ofAdd (funext fun _ => mul_add _ _ _))

omit [Fintype κ] [DecidableEq κ] in
theorem tau_scale (c : A) (x : κ → A) :
    tau (transferRep l hl) (zeroCoset l hl) ((untwisted (scaleHom l)).ringHom c • x) =
      c • tau (transferRep l hl) (zeroCoset l hl) x := by
  have diag : transferRingHom l hl ((untwisted (scaleHom l)).ringHom c) =
      Matrix.scalar (Fin (∏ i, l i)) c := by
    induction c using Novikov.WallSurgery.Tori.laurent_induction with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single g c =>
      refine Matrix.ext fun i j => ?_
      obtain ⟨u, rfl⟩ := finPiFinEquiv.surjective i
      obtain ⟨v, rfl⟩ := finPiFinEquiv.surjective j
      have h := coset_unique l hl (fun i => l i * g.toAdd i) v v g.toAdd fun i => by ring
      rw [Novikov.WallSurgery.Tori.ringHom_monomial]
      rw [transferRingHom_monomial, scalar_apply, diagonal_apply,
        show (scaleHom l g).toAdd = fun i => l i * g.toAdd i from rfl, h.1, h.2, ofAdd_toAdd]
      exact if_congr ⟨fun e => by rw [e], fun e => (finPiFinEquiv.injective e).symm⟩ rfl rfl
  funext q
  change transferRingHom l hl ((untwisted (scaleHom l)).ringHom c * x q.1) q.2 _ =
    c * transferRingHom l hl (x q.1) q.2 _
  rw [map_mul, diag, scalar_apply, diagonal_mul]

def rescale (M : Submodule (LaurentCoeff n) (κ ⊕ κ → LaurentCoeff n)) :
    Submodule (LaurentCoeff n)
      ((κ × Fin (∏ i, l i)) ⊕ (κ × Fin (∏ i, l i)) → LaurentCoeff n) :=
  restrictLag (transferRep l hl) (zeroCoset l hl) M (untwisted (scaleHom l)).ringHom
    (tau_scale l hl)

theorem isLagClass_rescale {M : Submodule A (κ ⊕ κ → A)} {θ : OddLGroup W k}
    (h : IsLagClass k M θ) :
    IsLagClass k (rescale l hl M) ((transferRep l hl).oddMap k θ) := by
  obtain ⟨U, hU, rfl⟩ := h
  set d := ∏ i, l i with hd
  set ρ : MatrixRep n n d := transferRep l hl with hρ
  set f := Equiv.sumProdDistrib κ κ (Fin d) with hf
  set V : GL ((κ × Fin d) ⊕ (κ × Fin d)) A := reindexGL (w := W) f (ρ.mapGL (κ ⊕ κ) U.1)
  have Vval : V.val = (ρ.mat U.1.val).submatrix f.symm f.symm := val_reindexGL f _
  have psi : (ρ.mat (fromBlocks 0 1 0 0 : Matrix (κ ⊕ κ) (κ ⊕ κ) A)).submatrix f.symm f.symm =
      fromBlocks 0 1 0 0 := by
    rw [MatrixRep.mat_fromBlocks, MatrixRep.mat_zero, MatrixRep.mat_one, submatrix_submatrix,
      Equiv.self_comp_symm, submatrix_id_id]
  have unitary : V ∈ (planes W k (κ × Fin d)).unitaryGroup := by
    obtain ⟨χ, hχ⟩ := Wall.HermitianForm.ofMatrix_eq_ofMatrix_iff.1
      (Wall.HermitianForm.mem_unitaryGroup_ofMatrix_iff.1 U.2)
    refine Wall.HermitianForm.mem_unitaryGroup_ofMatrix_iff.2
      (Wall.HermitianForm.ofMatrix_eq_ofMatrix_iff.2 ⟨(ρ.mat χ).submatrix f.symm f.symm, ?_⟩)
    have h := congrArg (fun X => (ρ.mat X).submatrix f.symm f.symm) hχ
    simp only [MatrixRep.mat_mul, MatrixRep.mat_add, MatrixRep.mat_sub, MatrixRep.mat_zsmul,
      MatrixRep.mat_conjTranspose] at h
    rw [Vval, ← psi, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, h]
    rfl
  set V' : PlaneUnitary n k (κ × Fin d) := ⟨V, unitary⟩ with hV'
  have class_eq : unitaryClass V' = ρ.oddMap k (unitaryClass U) := by
    set e := Fintype.equivFin κ with he
    set g : κ × Fin d ≃ Fin (Fintype.card κ * d) :=
      (e.prodCongr (Equiv.refl _)).trans finProdFinEquiv with hg
    have h : suOf g V' = ρ.suMap k _ (suOf e U) := by
      refine Subtype.ext (Units.ext (Matrix.ext fun a b => ?_))
      obtain ⟨⟨a, u⟩, rfl⟩ := (planeIndex (Fintype.card κ) d).surjective a
      obtain ⟨⟨b, v⟩, rfl⟩ := (planeIndex (Fintype.card κ) d).surjective b
      rw [MatrixRep.val_suMap_apply]
      change (reindexGL (w := W) (g.sumCongr g) V).val _ _ =
        ρ.toRingHom ((reindexGL (w := W) (e.sumCongr e) U.1).val a b) u v
      rw [val_reindexGL (g.sumCongr g), submatrix_apply, Vval, submatrix_apply,
        val_reindexGL (e.sumCongr e), submatrix_apply]
      have key (a : Fin (Fintype.card κ) ⊕ Fin (Fintype.card κ)) (u : Fin d) :
          f.symm ((g.sumCongr g).symm (planeIndex (Fintype.card κ) d (a, u))) =
            ((e.sumCongr e).symm a, u) := by
        rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
        rcases a with a | a
        · change Sum.inl (finProdFinEquiv (a, u)) =
            Sum.inl (finProdFinEquiv (e (e.symm a), u))
          rw [e.apply_symm_apply]
        · change Sum.inr (finProdFinEquiv (a, u)) =
            Sum.inr (finProdFinEquiv (e (e.symm a), u))
          rw [e.apply_symm_apply]
      rw [key, key]
      rfl
    rw [unitaryClass_eq g, unitaryClass_eq e, h, MatrixRep.oddMap_mk]
  refine ⟨V', fun x => ?_, class_eq.symm⟩
  have act (y : κ → A) : V'.1.val *ᵥ Sum.elim (tau ρ (zeroCoset l hl) y) 0 =
      Sum.elim (tau ρ (zeroCoset l hl) ((U.1.val *ᵥ Sum.elim y 0) ∘ Sum.inl))
        (tau ρ (zeroCoset l hl) ((U.1.val *ᵥ Sum.elim y 0) ∘ Sum.inr)) := by
    have h₁ : Sum.elim (tau ρ (zeroCoset l hl) y) 0 =
        tau ρ (zeroCoset l hl) (Sum.elim y (0 : κ → A)) ∘ f.symm := by
      funext q
      rcases q with q | q
      · rfl
      · change 0 = ρ.toRingHom 0 q.2 (zeroCoset l hl)
        rw [map_zero]
        rfl
    change V.val *ᵥ _ = _
    rw [h₁, Vval, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, mat_mulVec_tau]
    funext q
    rcases q with q | q <;> rfl
  change _ ↔ ∃ y, x = V'.1.val *ᵥ Sum.elim y 0
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨y, rfl⟩ := (hU w).1 hw
    exact ⟨tau ρ (zeroCoset l hl) y, (act y).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y', rfl⟩ := tau_surjective l hl y
    exact ⟨_, (hU _).2 ⟨y', rfl⟩, act y'⟩

theorem isStableClass_rescale {M : Submodule A (κ ⊕ κ → A)} {θ : OddLGroup W k}
    (h : IsStableClass k M θ) :
    IsStableClass k (rescale l hl M) ((transferRep l hl).oddMap k θ) := by
  obtain ⟨s, hs⟩ := h
  set d := ∏ i, l i with hd
  refine ⟨s * d, ?_⟩
  have h₁ := isLagClass_rescale l hl hs
  set f : (κ ⊕ Fin s) × Fin d ≃ (κ × Fin d) ⊕ Fin (s * d) :=
    (Equiv.sumProdDistrib κ (Fin s) (Fin d)).trans
      ((Equiv.refl (κ × Fin d)).sumCongr finProdFinEquiv) with hf
  have h₂ := h₁.reindex f
  have e : lagReindex f (rescale l hl (lagSum M (lagG n (Fin s)))) =
      lagSum (rescale l hl M) (lagG n (Fin (s * d))) := by
    set τ₁ := tau (transferRep l hl) (zeroCoset l hl) (κ := κ) with hτ₁
    ext v
    rw [mem_lagReindex, mem_lagSum, mem_lagG]
    change (∃ w ∈ lagSum M (lagG n (Fin s)), v ∘ f.sumCongr f = Sum.elim
      (tau (transferRep l hl) (zeroCoset l hl) (w ∘ Sum.inl))
      (tau (transferRep l hl) (zeroCoset l hl) (w ∘ Sum.inr))) ↔
      (∃ w ∈ M, v ∘ leftPlane (κ × Fin d) (Fin (s * d)) = Sum.elim
        (tau (transferRep l hl) (zeroCoset l hl) (w ∘ Sum.inl))
        (tau (transferRep l hl) (zeroCoset l hl) (w ∘ Sum.inr))) ∧
      (v ∘ rightPlane (κ × Fin d) (Fin (s * d))) ∘ Sum.inl = 0
    constructor
    · rintro ⟨w, ⟨hw, hG⟩, hv⟩
      rw [SetLike.mem_coe, Submodule.mem_comap] at hG
      have hG' : (w ∘ rightPlane κ (Fin s)) ∘ Sum.inl = 0 := hG
      refine ⟨⟨w ∘ leftPlane κ (Fin s), hw, funext fun q => ?_⟩, funext fun t => ?_⟩
      · rcases q with ⟨i, u⟩ | ⟨i, u⟩
        · exact congrFun hv (Sum.inl (Sum.inl i, u))
        · exact congrFun hv (Sum.inr (Sum.inl i, u))
      · obtain ⟨⟨j, u⟩, rfl⟩ := finProdFinEquiv.surjective t
        have h := congrFun hv (Sum.inl (Sum.inr j, u))
        have h0 : w (Sum.inl (Sum.inr j)) = 0 := congrFun hG' j
        change v (Sum.inl (Sum.inr (finProdFinEquiv (j, u)))) = 0
        refine (show v (Sum.inl (Sum.inr (finProdFinEquiv (j, u)))) =
          (transferRep l hl).toRingHom (w (Sum.inl (Sum.inr j))) u (zeroCoset l hl) from h).trans ?_
        rw [h0, map_zero]
        rfl
    · rintro ⟨⟨w, hw, hv⟩, hG⟩
      set y : (Fin s ⊕ Fin s) → A := fun q => q.elim (fun _ => 0)
        (fun j => cosetSection l fun u => v (rightPlane (κ × Fin d) (Fin (s * d))
          (Sum.inr (finProdFinEquiv (j, u))))) with hy
      refine ⟨sumVec w y, ⟨?_, ?_⟩, funext fun q => ?_⟩
      · rw [SetLike.mem_coe, Submodule.mem_comap]
        change sumVec w y ∘ leftPlane κ (Fin s) ∈ M
        rwa [sumVec_left]
      · rw [SetLike.mem_coe, Submodule.mem_comap]
        change (sumVec w y ∘ rightPlane κ (Fin s)) ∘ Sum.inl = 0
        rw [sumVec_right]
        rfl
      · rcases q with ⟨i | j, u⟩ | ⟨i | j, u⟩
        · exact congrFun hv (Sum.inl (i, u))
        · change v (Sum.inl (Sum.inr (finProdFinEquiv (j, u)))) =
            (transferRep l hl).toRingHom 0 u (zeroCoset l hl)
          rw [map_zero]
          exact congrFun hG (finProdFinEquiv (j, u))
        · exact congrFun hv (Sum.inr (i, u))
        · exact (congrFun (transferRingHom_section l hl fun u => v (rightPlane (κ × Fin d)
            (Fin (s * d)) (Sum.inr (finProdFinEquiv (j, u))))) u).symm
  rwa [e] at h₂

end Rescale

end Novikov.WallSurgery.Tori.EvenResidue
