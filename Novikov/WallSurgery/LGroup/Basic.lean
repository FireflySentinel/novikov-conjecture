module

public import Novikov.WhiteheadGroup.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Algebra.Star.Pi
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix MonoidAlgebra MulOpposite
open scoped Matrix

variable {π : Type*} [Group π] {w : π →* ℤˣ}

def OrientedGroupRing (_w : π →* ℤˣ) := MonoidAlgebra ℤ π

namespace OrientedGroupRing

instance : Ring (OrientedGroupRing w) := inferInstanceAs (Ring (MonoidAlgebra ℤ π))

def toGroupRing : OrientedGroupRing w ≃+* MonoidAlgebra ℤ π := RingEquiv.refl _

def barMonoidHom (w : π →* ℤˣ) : π →* (MonoidAlgebra ℤ π)ᵐᵒᵖ where
  toFun g := op (single g⁻¹ (w g : ℤ))
  map_one' := by simp [one_def]
  map_mul' g h := by
    rw [← op_mul, single_mul_single, _root_.mul_inv_rev, map_mul, Units.val_mul,
      mul_comm (w g : ℤ)]

def bar (w : π →* ℤˣ) : MonoidAlgebra ℤ π →+* (MonoidAlgebra ℤ π)ᵐᵒᵖ :=
  (MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ π)ᵐᵒᵖ π (barMonoidHom w)).toRingHom

theorem bar_single (w : π →* ℤˣ) (g : π) (n : ℤ) :
    bar w (single g n) = op (single g⁻¹ ((w g : ℤ) * n)) := by
  change MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ π)ᵐᵒᵖ π (barMonoidHom w) (single g n) = _
  rw [lift_single]
  change n • op (single g⁻¹ (w g : ℤ)) = _
  rw [← op_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_comm]

theorem unop_bar_unop_bar (w : π →* ℤˣ) (x : MonoidAlgebra ℤ π) :
    (bar w (bar w x).unop).unop = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g n =>
    have h : (w g : ℤ) * (w g : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [bar_single, unop_op, bar_single, unop_op, inv_inv, map_inv, Int.units_inv_eq_self,
      ← mul_assoc, h, one_mul]

instance : StarRing (OrientedGroupRing w) where
  star x := toGroupRing.symm (bar w (toGroupRing x)).unop
  star_involutive := unop_bar_unop_bar w
  star_mul x y := by
    change (bar w (toGroupRing x * toGroupRing y)).unop = _
    rw [map_mul, unop_mul]
    rfl
  star_add x y := by
    change (bar w (toGroupRing x + toGroupRing y)).unop = _
    rw [map_add, unop_add]
    rfl

end OrientedGroupRing

section Simple

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Λ" => OrientedGroupRing w

def groupRingGL (ι : Type*) [Fintype ι] [DecidableEq ι] :
    GL ι Λ →* GL (Fin (Fintype.card ι)) (MonoidAlgebra ℤ π) :=
  Units.map ((reindexRingEquiv (MonoidAlgebra ℤ π) (Fintype.equivFin ι)).toMulEquiv.toMonoidHom.comp
    (OrientedGroupRing.toGroupRing (w := w)).mapMatrix.toMulEquiv.toMonoidHom)

def whiteheadClass (ι : Type*) [Fintype ι] [DecidableEq ι] :
    GL ι Λ →* Multiplicative (WhiteheadGroup π) where
  toFun A := .ofAdd (WhiteheadGroup.mk (groupRingGL ι A))
  map_one' := by
    rw [map_one, WhiteheadGroup.mk_one, ofAdd_zero]
  map_mul' A B := by
    rw [map_mul, ← WhiteheadGroup.mk_add_mk, ofAdd_add]

def simpleGL (ι : Type*) [Fintype ι] [DecidableEq ι] : Subgroup (GL ι Λ) :=
  (whiteheadClass ι).ker

end Simple

local notation "Λ" => OrientedGroupRing w

def sign (k : ℕ) : ℤ := (-1) ^ k

def formRelations (w : π →* ℤˣ) (k : ℕ) : AddSubgroup (OrientedGroupRing w) :=
  (AddMonoidHom.id _ - sign k • (starAddEquiv : _ ≃+ OrientedGroupRing w).toAddMonoidHom).range

abbrev QuadraticQuotient (w : π →* ℤˣ) (k : ℕ) := OrientedGroupRing w ⧸ formRelations w k

namespace QuadraticQuotient

variable {k : ℕ}

def mk : Λ →+ QuadraticQuotient w k := QuotientAddGroup.mk' _

theorem sign_mul_sign : sign k * sign k = 1 := by
  rw [sign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

def symmetrize : QuadraticQuotient w k →+ Λ :=
  QuotientAddGroup.lift _
    (AddMonoidHom.id _ + sign k • (starAddEquiv : _ ≃+ Λ).toAddMonoidHom) <| by
    rintro _ ⟨ν, rfl⟩
    change (ν - sign k • star ν) + sign k • star (ν - sign k • star ν) = 0
    rw [star_sub, star_zsmul, star_star, smul_sub, smul_smul, sign_mul_sign, one_smul]
    abel

def conj (a : Λ) : QuadraticQuotient w k →+ QuadraticQuotient w k :=
  QuotientAddGroup.map _ _ ((AddMonoidHom.mulRight a).comp (AddMonoidHom.mulLeft (star a))) <| by
    rintro _ ⟨ν, rfl⟩
    refine ⟨star a * ν * a, ?_⟩
    change star a * ν * a - sign k • star (star a * ν * a) =
      star a * (ν - sign k • star ν) * a
    simp only [star_mul, star_star, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]

end QuadraticQuotient

structure HermitianForm (w : π →* ℤˣ) (k : ℕ) (ι : Type*) where
  pairing : (ι → OrientedGroupRing w) → (ι → OrientedGroupRing w) → OrientedGroupRing w
  selfInt : (ι → OrientedGroupRing w) → QuadraticQuotient w k
  pairing_add_right : ∀ x y z, pairing x (y + z) = pairing x y + pairing x z
  pairing_smul_right : ∀ x y a, pairing x (op a • y) = pairing x y * a
  pairing_swap : ∀ x y, pairing y x = sign k • star (pairing x y)
  pairing_self : ∀ x, pairing x x = QuadraticQuotient.symmetrize (selfInt x)
  selfInt_add : ∀ x y, selfInt (x + y) = selfInt x + selfInt y + QuadraticQuotient.mk (pairing x y)
  selfInt_smul : ∀ x a, selfInt (op a • x) = QuadraticQuotient.conj a (selfInt x)

namespace HermitianForm

variable {k : ℕ} {ι κ : Type*}

def gram [DecidableEq ι] (a : HermitianForm w k ι) : Matrix ι ι Λ :=
  Matrix.of fun i j => a.pairing (Pi.single i 1) (Pi.single j 1)

def IsNonsingular [Fintype ι] [DecidableEq ι] (a : HermitianForm w k ι) : Prop :=
  ∃ P ∈ simpleGL (w := w) ι, (P : Matrix ι ι Λ) = a.gram

def ofMatrix [Fintype ι] (k : ℕ) (ψ : Matrix ι ι Λ) : HermitianForm w k ι where
  pairing x y := star x ⬝ᵥ (ψ + sign k • ψᴴ) *ᵥ y
  selfInt x := QuadraticQuotient.mk (star x ⬝ᵥ ψ *ᵥ x)
  pairing_add_right x y z := by rw [mulVec_add, dotProduct_add]
  pairing_smul_right x y a := by rw [mulVec_smul, dotProduct_smul, op_smul_eq_mul]
  pairing_swap x y := by
    have h : star (star x ⬝ᵥ (ψ + sign k • ψᴴ) *ᵥ y) =
        star y ⬝ᵥ (ψ + sign k • ψᴴ)ᴴ *ᵥ x := by
      rw [star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec]
    rw [h, conjTranspose_add, conjTranspose_zsmul, conjTranspose_conjTranspose, ← dotProduct_smul,
      ← smul_mulVec, smul_add, smul_smul, QuadraticQuotient.sign_mul_sign, one_smul, add_comm]
  pairing_self x := by
    change _ = star x ⬝ᵥ ψ *ᵥ x + sign k • star (star x ⬝ᵥ ψ *ᵥ x)
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, star_dotProduct, star_star,
      star_mulVec, ← dotProduct_mulVec]
  selfInt_add x y := by
    rw [← map_add, ← map_add]
    refine (QuotientAddGroup.eq_iff_sub_mem).2 ⟨star y ⬝ᵥ ψ *ᵥ x, ?_⟩
    have h : star (star y ⬝ᵥ ψ *ᵥ x) = star x ⬝ᵥ ψᴴ *ᵥ y := by
      rw [star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec]
    change star y ⬝ᵥ ψ *ᵥ x - sign k • star (star y ⬝ᵥ ψ *ᵥ x) = _
    have h2 : star (x + y) = star x + star y := star_add x y
    rw [h, h2, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, add_mulVec,
      dotProduct_add, smul_mulVec, dotProduct_smul]
    abel
  selfInt_smul x a := by
    have h : star (op a • x) ⬝ᵥ ψ *ᵥ (op a • x) = star a * (star x ⬝ᵥ ψ *ᵥ x) * a := by
      have h1 : star (op a • x) = star a • star x := funext fun i => star_mul (x i) a
      have h2 : ψ *ᵥ (op a • x) = op a • (ψ *ᵥ x) := by
        refine funext fun i => ?_
        change (fun j => ψ i j) ⬝ᵥ (fun j => x j * a) = ((fun j => ψ i j) ⬝ᵥ x) * a
        simp only [dotProduct, Finset.sum_mul, mul_assoc]
      have h3 (u v : ι → Λ) : (star a • u) ⬝ᵥ (op a • v) = star a * (u ⬝ᵥ v) * a := by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul, Finset.mul_sum,
          Finset.sum_mul, mul_assoc]
      rw [h1, h2, h3]
    exact congrArg QuadraticQuotient.mk h

def neg (a : HermitianForm w k ι) : HermitianForm w k ι where
  pairing x y := -a.pairing x y
  selfInt x := -a.selfInt x
  pairing_add_right x y z := by rw [a.pairing_add_right, neg_add]
  pairing_smul_right x y c := by rw [a.pairing_smul_right, neg_mul]
  pairing_swap x y := by rw [a.pairing_swap, star_neg, smul_neg]
  pairing_self x := by rw [a.pairing_self, map_neg]
  selfInt_add x y := by rw [a.selfInt_add, map_neg, neg_add, neg_add]
  selfInt_smul x c := by rw [a.selfInt_smul, map_neg]

def sum (a : HermitianForm w k ι) (b : HermitianForm w k κ) : HermitianForm w k (ι ⊕ κ) where
  pairing x y := a.pairing (x ∘ Sum.inl) (y ∘ Sum.inl) + b.pairing (x ∘ Sum.inr) (y ∘ Sum.inr)
  selfInt x := a.selfInt (x ∘ Sum.inl) + b.selfInt (x ∘ Sum.inr)
  pairing_add_right x y z := by
    change a.pairing _ (y ∘ Sum.inl + z ∘ Sum.inl) + b.pairing _ (y ∘ Sum.inr + z ∘ Sum.inr) = _
    rw [a.pairing_add_right, b.pairing_add_right]
    abel
  pairing_smul_right x y c := by
    change a.pairing _ (op c • (y ∘ Sum.inl)) + b.pairing _ (op c • (y ∘ Sum.inr)) = _
    rw [a.pairing_smul_right, b.pairing_smul_right, add_mul]
  pairing_swap x y := by
    rw [a.pairing_swap (x ∘ Sum.inl), b.pairing_swap (x ∘ Sum.inr), star_add, smul_add]
  pairing_self x := by rw [a.pairing_self, b.pairing_self, map_add]
  selfInt_add x y := by
    change a.selfInt (x ∘ Sum.inl + y ∘ Sum.inl) + b.selfInt (x ∘ Sum.inr + y ∘ Sum.inr) = _
    rw [a.selfInt_add, b.selfInt_add, map_add]
    abel
  selfInt_smul x c := by
    change a.selfInt (op c • (x ∘ Sum.inl)) + b.selfInt (op c • (x ∘ Sum.inr)) = _
    rw [a.selfInt_smul, b.selfInt_smul, map_add]

def reindex (e : ι ≃ κ) (a : HermitianForm w k ι) : HermitianForm w k κ where
  pairing x y := a.pairing (x ∘ e) (y ∘ e)
  selfInt x := a.selfInt (x ∘ e)
  pairing_add_right _ _ _ := a.pairing_add_right _ _ _
  pairing_smul_right _ _ _ := a.pairing_smul_right _ _ _
  pairing_swap _ _ := a.pairing_swap _ _
  pairing_self _ := a.pairing_self _
  selfInt_add _ _ := a.selfInt_add _ _
  selfInt_smul _ _ := a.selfInt_smul _ _

def IsIsometric [Fintype κ] [DecidableEq κ] (a : HermitianForm w k ι)
    (b : HermitianForm w k κ) : Prop :=
  ∃ (e : ι ≃ κ), ∃ P ∈ simpleGL (w := w) κ,
    (∀ x y, b.pairing ((P : Matrix κ κ Λ) *ᵥ (x ∘ e.symm)) ((P : Matrix κ κ Λ) *ᵥ (y ∘ e.symm)) =
      a.pairing x y) ∧
    ∀ x, b.selfInt ((P : Matrix κ κ Λ) *ᵥ (x ∘ e.symm)) = a.selfInt x

def hyperbolic (w : π →* ℤˣ) (k r : ℕ) : HermitianForm w k (Fin r ⊕ Fin r) :=
  ofMatrix k (fromBlocks 0 1 0 0)

end HermitianForm

structure SimpleHermitianForm (w : π →* ℤˣ) (k : ℕ) where
  rank : ℕ
  form : HermitianForm w k (Fin rank)
  isNonsingular : form.IsNonsingular

def IsStablyIsometric {k : ℕ} (a b : SimpleHermitianForm w k) : Prop :=
  ∃ r s : ℕ, (a.form.sum (HermitianForm.hyperbolic w k r)).IsIsometric
    (b.form.sum (HermitianForm.hyperbolic w k s))

def EvenLGroup (w : π →* ℤˣ) (k : ℕ) := Quot (IsStablyIsometric (w := w) (k := k))

section Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

def HermitianForm.unitaryGroup (a : HermitianForm w k ι) : Subgroup (GL ι Λ) where
  carrier := {U | (∀ x y, a.pairing ((U : Matrix ι ι Λ) *ᵥ x) ((U : Matrix ι ι Λ) *ᵥ y) =
      a.pairing x y) ∧ ∀ x, a.selfInt ((U : Matrix ι ι Λ) *ᵥ x) = a.selfInt x}
  one_mem' := by simp
  mul_mem' {U V} hU hV := by
    constructor
    · intro x y
      rw [Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hU.1, hV.1]
    · intro x
      rw [Units.val_mul, ← mulVec_mulVec, hU.2, hV.2]
  inv_mem' {U} hU := by
    have h (x : ι → Λ) : (U : Matrix ι ι Λ) *ᵥ ((↑U⁻¹ : Matrix ι ι Λ) *ᵥ x) = x := by
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    constructor
    · intro x y
      rw [← hU.1, h, h]
    · intro x
      rw [← hU.2, h]

end Unitary

def SU (w : π →* ℤˣ) (k r : ℕ) : Subgroup (GL (Fin r ⊕ Fin r) (OrientedGroupRing w)) :=
  (HermitianForm.hyperbolic w k r).unitaryGroup ⊓ simpleGL (Fin r ⊕ Fin r)

abbrev blockMatrix {w : π →* ℤˣ} {r : ℕ} (U : GL (Fin r ⊕ Fin r) (OrientedGroupRing w)) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (OrientedGroupRing w) :=
  U

def TU (w : π →* ℤˣ) (k r : ℕ) : Subgroup (SU w k r) where
  carrier := {U | (blockMatrix U.1).toBlocks₂₁ = 0 ∧
    ∃ A ∈ simpleGL (w := w) (Fin r),
      (A : Matrix (Fin r) (Fin r) (OrientedGroupRing w)) = (blockMatrix U.1).toBlocks₁₁}
  one_mem' := by
    have h : blockMatrix (1 : SU w k r).1 =
        fromBlocks (1 : Matrix (Fin r) (Fin r) (OrientedGroupRing w)) 0 0 1 :=
      fromBlocks_one.symm
    refine ⟨?_, 1, one_mem _, ?_⟩
    · rw [h, toBlocks_fromBlocks₂₁]
    · rw [h, toBlocks_fromBlocks₁₁, Units.val_one]
  mul_mem' {U V} hU hV := by
    obtain ⟨hU0, A, hA, hAU⟩ := hU
    obtain ⟨hV0, B, hB, hBV⟩ := hV
    set M := blockMatrix U.1
    set N := blockMatrix V.1
    have h : blockMatrix (U * V).1 = fromBlocks (M.toBlocks₁₁ * N.toBlocks₁₁)
        (M.toBlocks₁₁ * N.toBlocks₁₂ + M.toBlocks₁₂ * N.toBlocks₂₂)
        0 (M.toBlocks₂₂ * N.toBlocks₂₂) := by
      change M * N = _
      conv_lhs => rw [← fromBlocks_toBlocks M, ← fromBlocks_toBlocks N, hU0, hV0]
      simp [fromBlocks_multiply]
    refine ⟨?_, A * B, mul_mem hA hB, ?_⟩
    · rw [h, toBlocks_fromBlocks₂₁]
    · rw [h, toBlocks_fromBlocks₁₁, Units.val_mul, hAU, hBV]
  inv_mem' {U} hU := by
    obtain ⟨hU0, A, hA, hAU⟩ := hU
    set M := blockMatrix U.1
    set N := blockMatrix (U⁻¹).1
    set B := (A⁻¹ : GL (Fin r) (OrientedGroupRing w))
    have hAB : (A : Matrix (Fin r) (Fin r) (OrientedGroupRing w)) * B = 1 := A.mul_inv
    have hNM : N * M = 1 := Units.inv_mul U.1
    have hM : M = fromBlocks A.val M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
      conv_lhs => rw [← fromBlocks_toBlocks M, hU0, ← hAU]
    have h11 : N.toBlocks₁₁ * A.val = 1 := by
      have := congrArg toBlocks₁₁ hNM
      rw [← fromBlocks_toBlocks N, hM, fromBlocks_multiply, ← fromBlocks_one,
        toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₁] at this
      simpa using this
    have h21 : N.toBlocks₂₁ * A.val = 0 := by
      have := congrArg toBlocks₂₁ hNM
      rw [← fromBlocks_toBlocks N, hM, fromBlocks_multiply, ← fromBlocks_one,
        toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₁] at this
      simpa using this
    refine ⟨?_, A⁻¹, inv_mem hA, ?_⟩
    · calc N.toBlocks₂₁ = N.toBlocks₂₁ * A.val * B.val := by
            rw [Matrix.mul_assoc, hAB, Matrix.mul_one]
        _ = 0 := by rw [h21, Matrix.zero_mul]
    · calc B.val = N.toBlocks₁₁ * A.val * B.val := by rw [h11, Matrix.one_mul]
        _ = N.toBlocks₁₁ := by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]

end Novikov.Wall
