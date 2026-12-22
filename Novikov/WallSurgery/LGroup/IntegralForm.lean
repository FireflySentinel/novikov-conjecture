module

public import Novikov.WallSurgery.LGroup.Even
public import Novikov.WallSurgery.LGroup.Stable
public import Novikov.WallSurgery.LGroup.TrivialGroup

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix Module
open scoped Matrix

variable {π : Type*} [Group π] [Subsingleton π] {w : π →* ℤˣ} {k : ℕ}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Λ" => OrientedGroupRing w
local notation "ρ" => trivialRingEquiv w

def intVector (w : π →* ℤˣ) (ι : Type*) : (ι → ℤ) ≃+ (ι → OrientedGroupRing w) :=
  AddEquiv.piCongrRight fun _ => (trivialRingEquiv w).symm.toAddEquiv

omit [Subsingleton π] in
theorem HermitianForm.pairing_add_left {ι : Type*} (a : HermitianForm w k ι)
    (x y z : ι → OrientedGroupRing w) : a.pairing (x + y) z = a.pairing x z + a.pairing y z := by
  rw [a.pairing_swap z, a.pairing_add_right, star_add, smul_add, ← a.pairing_swap,
    ← a.pairing_swap]

def intForm (a : HermitianForm w k ι) : LinearMap.BilinForm ℤ (ι → ℤ) :=
  (AddMonoidHom.mk' (fun x : ι → ℤ =>
      (AddMonoidHom.mk' (fun y : ι → ℤ => ρ (a.pairing (intVector w ι x) (intVector w ι y)))
        fun y z => by
          rw [map_add, a.pairing_add_right, map_add]).toIntLinearMap) fun x y => by
    refine LinearMap.ext fun z => ?_
    change ρ (a.pairing (intVector w ι (x + y)) (intVector w ι z)) =
      ρ (a.pairing (intVector w ι x) (intVector w ι z)) +
        ρ (a.pairing (intVector w ι y) (intVector w ι z))
    rw [map_add, a.pairing_add_left, map_add]).toIntLinearMap

omit [Fintype ι] [DecidableEq ι] in
theorem intForm_apply (a : HermitianForm w k ι) (x y : ι → ℤ) :
    intForm a x y = ρ (a.pairing (intVector w ι x) (intVector w ι y)) := rfl

theorem intForm_eq_dotProduct (a : HermitianForm w k ι) (x y : ι → ℤ) :
    intForm a x y = x ⬝ᵥ (a.gram.map ρ) *ᵥ y := by
  have h : star (intVector w ι x) = intVector w ι x :=
    funext fun _ => star_eq_self_of_subsingleton _
  rw [intForm_apply, a.pairing_eq_dotProduct, h]
  change (trivialRingEquiv w).toRingHom _ = _
  rw [RingHom.map_dotProduct]
  have hx (z : ι → ℤ) : (trivialRingEquiv w).toRingHom ∘ intVector w ι z = z :=
    funext fun i => (trivialRingEquiv w).apply_symm_apply (z i)
  have hm : (trivialRingEquiv w).toRingHom ∘ (a.gram *ᵥ intVector w ι y) =
      (a.gram.map ρ) *ᵥ y := by
    refine funext fun i => ?_
    change (trivialRingEquiv w).toRingHom ((a.gram *ᵥ intVector w ι y) i) = _
    rw [RingHom.map_mulVec, hx]
    rfl
  rw [hx, hm]

theorem intForm_bijective {a : HermitianForm w k ι} (ha : a.IsNonsingular) :
    Function.Bijective (intForm a) := by
  obtain ⟨P, -, hP⟩ := ha
  set G : GL ι ℤ := Units.map (trivialRingEquiv w).toRingHom.mapMatrix.toMonoidHom P
  have hG : a.gram.map ρ = G.val := by
    rw [← hP]
    rfl
  have h (x y : ι → ℤ) : intForm a x y = (x ᵥ* G.val) ⬝ᵥ y := by
    rw [intForm_eq_dotProduct, hG, dotProduct_mulVec]
  constructor
  · intro x x' hx
    have hv : x ᵥ* G.val = x' ᵥ* G.val := by
      refine funext fun i => ?_
      have h₁ := h x (Pi.single i 1)
      have h₂ := h x' (Pi.single i 1)
      rw [dotProduct_single_one] at h₁ h₂
      rw [← h₁, ← h₂, hx]
    have := congrArg (· ᵥ* (G⁻¹).val) hv
    simpa only [vecMul_vecMul, Units.mul_inv, vecMul_one] using this
  · intro φ
    refine ⟨(fun i => φ (Pi.single i 1)) ᵥ* (G⁻¹).val, LinearMap.pi_ext' fun i => ?_⟩
    refine LinearMap.ext_ring ?_
    change intForm a _ (Pi.single i 1) = φ (Pi.single i 1)
    rw [h, vecMul_vecMul, Units.inv_mul, vecMul_one, dotProduct_single_one]

def elimLeft (ι κ : Type*) : (ι → ℤ) →ₗ[ℤ] (ι ⊕ κ → ℤ) where
  toFun x := Sum.elim x 0
  map_add' x y := by
    ext (i | i) <;> simp
  map_smul' c x := by
    ext (i | i) <;> simp

def elimRight (ι κ : Type*) : (κ → ℤ) →ₗ[ℤ] (ι ⊕ κ → ℤ) where
  toFun x := Sum.elim 0 x
  map_add' x y := by
    ext (i | i) <;> simp
  map_smul' c x := by
    ext (i | i) <;> simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem intVector_elim (x : ι → ℤ) (y : κ → ℤ) :
    intVector w (ι ⊕ κ) (Sum.elim x y) = Sum.elim (intVector w ι x) (intVector w κ y) := by
  ext (i | i) <;> rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem intForm_sum (a : HermitianForm w k ι) (b : HermitianForm w k κ) (x x' : ι → ℤ)
    (y y' : κ → ℤ) :
    intForm (a.sum b) (Sum.elim x y) (Sum.elim x' y') = intForm a x x' + intForm b y y' := by
  rw [intForm_apply, intForm_apply, intForm_apply, ← map_add, intVector_elim, intVector_elim]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem exists_linearEquiv_of_isIsometric {a : HermitianForm w k ι} {a' : HermitianForm w k κ}
    (h : a.IsIsometric a') : ∃ E : (ι → ℤ) ≃ₗ[ℤ] (κ → ℤ),
      (∀ x y, intForm a x y = intForm a' (E x) (E y)) ∧
        ∀ x, a.selfInt (intVector w ι x) = a'.selfInt (intVector w κ (E x)) := by
  obtain ⟨e₀, P, -, hp, hs⟩ := h
  have back (y : κ → Λ) : P.val *ᵥ (((P⁻¹).val *ᵥ y) ∘ e₀ ∘ e₀.symm) = y := by
    rw [Equiv.self_comp_symm, Function.comp_id, mulVec_mulVec, Units.mul_inv, one_mulVec]
  let f : (ι → Λ) ≃+ (κ → Λ) :=
    { toFun := fun x => P.val *ᵥ (x ∘ e₀.symm)
      invFun := fun y => ((P⁻¹).val *ᵥ y) ∘ e₀
      left_inv := fun x => by
        change ((P⁻¹).val *ᵥ (P.val *ᵥ (x ∘ e₀.symm))) ∘ e₀ = x
        rw [mulVec_mulVec, Units.inv_mul, one_mulVec, Function.comp_assoc, Equiv.symm_comp_self,
          Function.comp_id]
      right_inv := fun y => back y
      map_add' := fun x y => by
        change P.val *ᵥ (x ∘ e₀.symm + y ∘ e₀.symm) = _
        rw [mulVec_add] }
  set E : (ι → ℤ) ≃ₗ[ℤ] (κ → ℤ) :=
    (((intVector w ι).trans f).trans (intVector w κ).symm).toIntLinearEquiv
  have hE (x : ι → ℤ) : intVector w κ (E x) = P.val *ᵥ (intVector w ι x ∘ e₀.symm) :=
    (intVector w κ).apply_symm_apply _
  refine ⟨E, fun x y => ?_, fun x => ?_⟩
  · rw [intForm_apply, intForm_apply, hE, hE, hp]
  · rw [hE, hs]

theorem exists_isIsometric_hyperbolic_of_basis {n m : ℕ} (a : HermitianForm w k (Fin n))
    (c : Basis (Fin m ⊕ Fin m) ℤ (Fin n → ℤ))
    (lam_lam : ∀ i j, intForm a (c (Sum.inl i)) (c (Sum.inl j)) = 0)
    (lam_mu : ∀ i j, intForm a (c (Sum.inl i)) (c (Sum.inr j)) = if i = j then 1 else 0)
    (q : ∀ x : Fin m → ℤ, a.selfInt (intVector w _ (∑ i, x i • c (Sum.inl i))) = 0) :
    ∃ r, a.IsIsometric (HermitianForm.hyperbolic w k r) := by
  have hcard : Fintype.card (Fin m ⊕ Fin m) = Fintype.card (Fin n) := by
    rw [← finrank_eq_card_basis c, finrank_fintype_fun_eq_card]
  set e : Fin m ⊕ Fin m ≃ Fin n := Fintype.equivOfCardEq hcard
  set v : Fin n → (Fin n → ℤ) := fun j => c (e.symm j) with hv
  set M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => v j i with hM
  have hMunit : IsUnit M := by
    have h : M = (Pi.basisFun ℤ (Fin n)).toMatrix (c.reindex e) := by
      refine Matrix.ext fun i j => ?_
      rw [Basis.toMatrix_apply, Pi.basisFun_repr, Basis.reindex_apply]
      rfl
    rw [h]
    let := (Pi.basisFun ℤ (Fin n)).invertibleToMatrix (c.reindex e)
    exact isUnit_of_invertible _
  set P : GL (Fin n) Λ :=
    Units.map (trivialRingEquiv w).symm.toRingHom.mapMatrix.toMonoidHom hMunit.unit
  set a' := (a.comp P.val).reindex e.symm with ha'
  have hiso : a'.IsIsometric a :=
    ((a.comp P.val).isIsometric_reindex e.symm).symm.trans
      (a.isIsometric_comp (mem_simpleGL_of_subsingleton P))
  have hP (x : Fin m ⊕ Fin m → ℤ) : P.val *ᵥ (intVector w _ x ∘ e.symm) =
      intVector w _ (∑ j, x j • c j) := by
    refine funext fun i => (trivialRingEquiv w).injective ?_
    change (trivialRingEquiv w).toRingHom ((P.val *ᵥ (intVector w _ x ∘ e.symm)) i) =
      ρ ((ρ).symm ((∑ j, x j • c j) i))
    have hmap : (trivialRingEquiv w).toRingHom.mapMatrix P.val = M :=
      Matrix.ext fun p q => (trivialRingEquiv w).apply_symm_apply _
    have hvec : (trivialRingEquiv w).toRingHom ∘ (intVector w _ x ∘ e.symm) = x ∘ e.symm :=
      funext fun j => (trivialRingEquiv w).apply_symm_apply _
    rw [RingEquiv.apply_symm_apply, RingHom.map_mulVec, hvec]
    change ((trivialRingEquiv w).toRingHom.mapMatrix P.val *ᵥ (x ∘ e.symm)) i = _
    rw [hmap, Finset.sum_apply, ← e.symm.sum_comp fun j => (x j • c j) i]
    change ∑ j, M i j * x (e.symm j) = ∑ j, x (e.symm j) * c (e.symm j) i
    exact Finset.sum_congr rfl fun j _ => (mul_comm (M i j) (x (e.symm j)) :)
  have pull (x y : Fin m ⊕ Fin m → ℤ) : ρ (a'.pairing (intVector w _ x) (intVector w _ y)) =
      intForm a (∑ j, x j • c j) (∑ j, y j • c j) := by
    change ρ (a.pairing (P.val *ᵥ (intVector w _ x ∘ e.symm))
      (P.val *ᵥ (intVector w _ y ∘ e.symm))) = _
    rw [hP, hP, intForm_apply]
  have left (x : Fin m → ℤ) : (∑ j, (Sum.elim x 0 : Fin m ⊕ Fin m → ℤ) j • c j) =
      ∑ i, x i • c (Sum.inl i) := by
    rw [Fintype.sum_sum_type]
    simp
  have lag (x y : Fin m → ℤ) :
      intForm a (∑ i, x i • c (Sum.inl i)) (∑ i, y i • c (Sum.inl i)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_zsmul, map_zsmul, LinearMap.smul_apply, lam_lam, smul_zero, smul_zero]
  have vec (x : Fin m → Λ) : (Sum.elim x 0 : Fin m ⊕ Fin m → Λ) =
      intVector w _ (Sum.elim ((intVector w (Fin m)).symm x) 0) := by
    rw [intVector_elim, AddEquiv.apply_symm_apply, map_zero]
  have hlag : a'.IsLagrangianBasis := by
    refine ⟨fun x y => ?_, fun x => ?_, 1, one_mem _, ?_⟩
    · refine (trivialRingEquiv w).injective ?_
      rw [vec x, vec y, pull, left, left, lag, map_zero]
    · rw [vec x]
      change a.selfInt (P.val *ᵥ (intVector w _ _ ∘ e.symm)) = 0
      rw [hP, left]
      exact q _
    · refine Matrix.ext fun i j => (trivialRingEquiv w).injective ?_
      have single (s : Fin m ⊕ Fin m) : (Pi.single s 1 : Fin m ⊕ Fin m → Λ) =
          intVector w _ (Pi.single s 1) := by
        refine funext fun t => (trivialRingEquiv w).injective ?_
        change _ = ρ ((ρ).symm ((Pi.single s 1 : Fin m ⊕ Fin m → ℤ) t))
        rw [RingEquiv.apply_symm_apply]
        simp [Pi.single_apply, apply_ite (trivialRingEquiv w)]
      have basisSum (s : Fin m ⊕ Fin m) :
          (∑ t, (Pi.single s 1 : Fin m ⊕ Fin m → ℤ) t • c t) = c s := by
        simp [Pi.single_apply, ite_smul]
      change ρ ((1 : Matrix (Fin m) (Fin m) Λ) i j) =
        ρ (a'.pairing (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inr j) 1))
      rw [single (Sum.inl i), single (Sum.inr j), pull, basisSum, basisSum, lam_mu]
      simp [one_apply, apply_ite (trivialRingEquiv w)]
  exact (a.exists_isIsometric_hyperbolic_iff).2 ⟨m, a', hiso.symm, hlag⟩

omit [Subsingleton π] in
theorem isNonsingular_hyperbolic (r : ℕ) :
    (HermitianForm.hyperbolic w k r).IsNonsingular := by
  refine ⟨sigmaGL w k r, (sigmaGL_mem_SU w k r).2, ?_⟩
  refine Matrix.ext fun i j => ?_
  change (fromBlocks 0 1 (sign k • 1) 0 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ) i j =
    star (Pi.single i 1) ⬝ᵥ (fromBlocks 0 1 0 0 + sign k • (fromBlocks 0 1 0 0)ᴴ) *ᵥ
      Pi.single j 1
  rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct, col_apply,
    fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
  simp

end Novikov.Wall
