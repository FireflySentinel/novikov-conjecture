module

public import Novikov.WhiteheadGroup.Grothendieck
public import Novikov.WhiteheadGroup.Resolution
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Novikov

open Matrix Polynomial Module TensorProduct

theorem StablyFreeProjectives.of_ringEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (h : StablyFreeProjectives R) : StablyFreeProjectives S := by
  intro P _ _ _ _
  let : Algebra R S := e.toRingHom.toAlgebra
  let : Module R P := Module.compHom P (algebraMap R S)
  have : IsScalarTower R S P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite R S :=
    Module.Finite.equiv (LinearEquiv.ofBijective (Algebra.linearMap R S) e.bijective)
  have : Module.Free R S :=
    Module.Free.of_equiv (LinearEquiv.ofBijective (Algebra.linearMap R S) e.bijective)
  have : Module.Finite R P := Module.Finite.trans S P
  have : Module.Projective R P := by
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' S P
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
    exact Module.Projective.of_split (s.restrictScalars R) (f.restrictScalars R)
      (LinearMap.ext fun x => LinearMap.congr_fun hs x)
  have := h P
  let g : S ⊗[R] P →ₗ[S] P := LinearMap.liftBaseChange S LinearMap.id
  have hg : Function.Bijective g := by
    have key (z : TensorProduct R S P) : (1 : S) ⊗ₜ[R] g z = z := by
      induction z using TensorProduct.inductionOn with
      | tmul b m =>
        obtain ⟨r, rfl⟩ := e.surjective b
        change (1 : S) ⊗ₜ[R] (algebraMap R S r • m) = algebraMap R S r ⊗ₜ m
        rw [algebraMap_smul, ← TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
      | add x y hx hy => rw [map_add, TensorProduct.tmul_add, hx, hy]
    exact ⟨fun x y hxy => by rw [← key x, ← key y, hxy], fun m => ⟨1 ⊗ₜ m, one_smul S m⟩⟩
  have := isStablyFree_baseChange R S P
  exact Module.IsStablyFree.equiv (LinearEquiv.ofBijective g hg)

theorem stablyFreeProjectives_int : StablyFreeProjectives ℤ := by
  intro P _ _ _ _
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hsi : Function.Injective s := fun x y h => by
    have := congrArg f h
    rwa [show f (s x) = x from LinearMap.congr_fun hs x,
      show f (s y) = y from LinearMap.congr_fun hs y] at this
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) (LinearMap.range s)
  have : Module.Free ℤ (LinearMap.range s) := Module.Free.of_basis b
  have : Module.Free ℤ P := Module.Free.of_equiv (LinearEquiv.ofInjective s hsi).symm
  infer_instance

theorem exists_linear_decomposition {C : Type} [CommRing C] {n N : ℕ} (hN : N ≠ 0)
    (β : Matrix (Fin n) (Fin n) C) (s si : C) (hs : s * si = 1) (g f : C[X])
    (hgf : g * X ^ N + f * (1 - X) ^ N = 1)
    (hβ : Polynomial.aeval β ((X : C[X]) ^ N * (1 - X) ^ N) = 0) :
    ∃ u t b v : GL (Fin n) C, 1 + (s - 1) • β = (u * t * b * v).val ∧
      IsNilpotent (u.val - 1) ∧ IsNilpotent (b.val - 1) ∧ IsNilpotent (v.val - 1) ∧
        t.val = 1 + (s - 1) • Polynomial.aeval β (X ^ N * g) := by
  let I : Ideal C[X] := Ideal.span {X ^ N * (1 - X) ^ N}
  let Φ : (C[X] ⧸ I) →ₐ[C] Matrix (Fin n) (Fin n) C :=
    Ideal.Quotient.liftₐ I (Polynomial.aeval β) fun p hp => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
      rw [map_mul, hβ, zero_mul]
  let q : C[X] →+* C[X] ⧸ I := Ideal.Quotient.mk I
  have hΦ (p : C[X]) : Φ (q p) = Polynomial.aeval β p := rfl
  let x : C[X] ⧸ I := q X
  let sq : C[X] ⧸ I := q (Polynomial.C s)
  let siq : C[X] ⧸ I := q (Polynomial.C si)
  let gq : C[X] ⧸ I := q g
  let fq : C[X] ⧸ I := q f
  have hsi : sq * siq = 1 := by
    change q (Polynomial.C s) * q (Polynomial.C si) = 1
    rw [← map_mul, ← map_mul, hs, map_one, map_one]
  have hx : x ^ N * (1 - x) ^ N = 0 := by
    change q X ^ N * (1 - q X) ^ N = 0
    rw [← map_one q, ← map_sub, ← map_pow, ← map_pow, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have hbez : gq * x ^ N + fq * (1 - x) ^ N = 1 := by
    have h := congrArg q hgf
    rwa [map_add, map_mul, map_mul, map_pow, map_pow, map_sub, map_one] at h
  let E : C[X] ⧸ I := x ^ N * gq
  have hE : E * E = E := by
    change (x ^ N * gq) * (x ^ N * gq) = x ^ N * gq
    linear_combination (x ^ N * gq) * hbez - (gq * fq) * hx
  have hE1 : 1 - E = (1 - x) ^ N * fq := by
    change 1 - x ^ N * gq = (1 - x) ^ N * fq
    linear_combination -hbez
  have nil1 : IsNilpotent ((1 - x) * E) := by
    refine ⟨N, ?_⟩
    rw [mul_pow, IsIdempotentElem.pow_eq (show IsIdempotentElem E from hE) hN]
    change (1 - x) ^ N * (x ^ N * gq) = 0
    linear_combination gq * hx
  have nil2 : IsNilpotent (x * (1 - E)) := by
    refine ⟨N, ?_⟩
    rw [mul_pow, IsIdempotentElem.pow_eq (IsIdempotentElem.one_sub hE) hN, hE1]
    linear_combination fq * hx
  obtain ⟨b, hb⟩ : IsUnit (1 - (1 - x) * E) := nil1.isUnit_one_sub
  let ν : C[X] ⧸ I := (b⁻¹ : (C[X] ⧸ I)ˣ) * ((1 - x) * E)
  have nilν : IsNilpotent (siq * ν) :=
    (Commute.all _ _).isNilpotent_mul_left ((Commute.all _ _).isNilpotent_mul_left nil1)
  have nilu : IsNilpotent ((sq - 1) * (x * (1 - E))) :=
    (Commute.all _ _).isNilpotent_mul_left nil2
  obtain ⟨u, hu⟩ : IsUnit (1 + (sq - 1) * (x * (1 - E))) := nilu.isUnit_one_add
  obtain ⟨v, hv⟩ : IsUnit (1 + siq * ν) := nilν.isUnit_one_add
  have ht : (1 + (sq - 1) * E) * (1 + (siq - 1) * E) = 1 := by
    linear_combination (sq - 1) * (siq - 1) * hE + E * hsi
  let t : (C[X] ⧸ I)ˣ := Units.mkOfMulEqOne _ _ ht
  have hbb : (b : C[X] ⧸ I) * (b⁻¹ : (C[X] ⧸ I)ˣ) = 1 := b.mul_inv
  have hprod : (u : C[X] ⧸ I) * t * b * v = 1 + (sq - 1) * x := by
    have h1 : (b : C[X] ⧸ I) * v = 1 - (1 - x) * E + siq * ((1 - x) * E) := by
      rw [hv, mul_add, mul_one, hb]
      congr 1
      change (1 - (1 - x) * E) * (siq * ((b⁻¹ : (C[X] ⧸ I)ˣ) * ((1 - x) * E))) =
        siq * ((1 - x) * E)
      rw [← hb]
      linear_combination (siq * ((1 - x) * E)) * hbb
    have h2 : (1 + (sq - 1) * E) * (1 - (1 - x) * E + siq * ((1 - x) * E)) =
        1 + (sq - 1) * (x * E) := by
      linear_combination ((sq - 1) * (1 - x) * (siq - 1)) * hE + ((1 - x) * E) * hsi
    have h3 : (1 + (sq - 1) * (x * (1 - E))) * (1 + (sq - 1) * (x * E)) = 1 + (sq - 1) * x := by
      linear_combination (-(sq - 1) ^ 2 * x ^ 2) * hE
    rw [mul_assoc, mul_assoc, ← mul_assoc (t : C[X] ⧸ I), mul_assoc (t : C[X] ⧸ I), h1]
    rw [show (t : C[X] ⧸ I) = 1 + (sq - 1) * E from rfl, h2, hu, h3]
  let Ψ : (C[X] ⧸ I) →* Matrix (Fin n) (Fin n) C := Φ.toRingHom.toMonoidHom
  have hΨs : Φ sq = s • 1 := by
    rw [hΦ, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have hΨx : Φ x = β := by
    change Φ (q X) = β
    rw [hΦ, Polynomial.aeval_X]
  have nil (w : (C[X] ⧸ I)ˣ) (h : IsNilpotent ((w : C[X] ⧸ I) - 1)) :
      IsNilpotent ((Units.map Ψ w).val - 1) := by
    have : (Units.map Ψ w).val - 1 = Φ ((w : C[X] ⧸ I) - 1) := by
      rw [map_sub, map_one]
      rfl
    rw [this]
    exact h.map Φ
  refine ⟨Units.map Ψ u, Units.map Ψ t, Units.map Ψ b, Units.map Ψ v, ?_,
    nil u (by rwa [hu, add_sub_cancel_left]), nil b (by
      rw [hb, sub_sub_cancel_left]
      exact nil1.neg), nil v (by rwa [hv, add_sub_cancel_left]), ?_⟩
  · change _ = Φ u * Φ t * Φ b * Φ v
    rw [← map_mul, ← map_mul, ← map_mul, hprod, map_add, map_one, map_mul, map_sub, map_one,
      hΨx, hΨs, sub_mul, smul_mul, one_mul, sub_smul, one_smul]
  · change Φ (1 + (sq - 1) * E) = _
    have hEq : E = q (X ^ N * g) := by
      change q X ^ N * q g = _
      rw [map_mul, map_pow]
    rw [map_add, map_one, map_mul, map_sub, map_one, hΨs, hEq, hΦ, sub_mul, smul_mul, one_mul,
      sub_smul, one_smul]

namespace WhiteheadGroup

section Map

variable {π' π : Type} [CommGroup π'] [CommGroup π]

theorem eq_zero_of_mulEquiv (e : π' ≃* π) (h : ∀ x : WhiteheadGroup π', x = 0)
    (x : WhiteheadGroup π) : x = 0 := by
  have h1 : map e.toMonoidHom (map e.symm.toMonoidHom x) = x := by
    rw [map_map, show e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id π from
      MonoidHom.ext fun x => e.apply_symm_apply x, map_id]
  rw [← h1, h (map e.symm.toMonoidHom x), map_zero]

end Map

section Blocks

variable {π : Type} [CommGroup π]

theorem mk_glBlock {m n : ℕ} (A : GL (Fin m) (MonoidAlgebra ℤ π))
    (B : GL (Fin n) (MonoidAlgebra ℤ π)) : mk (glBlock m n (A, B)) = mk A + mk B := by
  let R := MonoidAlgebra ℤ π
  let toEquiv {k : ℕ} (C : GL (Fin k) R) : (Fin k → R) ≃ₗ[R] (Fin k → R) :=
    LinearMap.GeneralLinearGroup.generalLinearEquiv _ _ (GeneralLinearGroup.toLin C)
  have h {k : ℕ} (C : GL (Fin k) R) : freeClass (toEquiv C) = mk C :=
    freeClass_toLin C (toEquiv C) fun _ => rfl
  rw [← h, ← h A, ← h B, ← freeClass_prod]
  let φ : ((Fin m → R) × (Fin n → R)) ≃ₗ[R] (Fin (m + n) → R) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) R R).symm.trans
      (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)
  refine freeClass_conj φ _ _ fun x => ?_
  have hsum : φ x ∘ finSumFinEquiv = Sum.elim x.1 x.2 := by
    funext i
    change Sum.elim x.1 x.2 (finSumFinEquiv.symm (finSumFinEquiv i)) = _
    rw [Equiv.symm_apply_apply]
  change (glBlock m n (A, B)).val *ᵥ φ x = φ (A.val *ᵥ x.1, B.val *ᵥ x.2)
  funext i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rw [val_glBlock, reindex_apply, submatrix_mulVec_equiv, Function.comp_apply,
    Equiv.symm_apply_apply, Equiv.symm_symm, hsum, fromBlocks_mulVec]
  change _ = Sum.elim (A.val *ᵥ x.1) (B.val *ᵥ x.2) (finSumFinEquiv.symm (finSumFinEquiv i))
  rw [Equiv.symm_apply_apply]
  simp [Function.comp_def]

theorem mk_scalar (γ : π) (n : ℕ) (u : (MonoidAlgebra ℤ π)ˣ)
    (hu : (u : MonoidAlgebra ℤ π) = MonoidAlgebra.single γ 1) :
    mk (GeneralLinearGroup.scalar (Fin n) u) = 0 := by
  have key (s : Finset (Fin n)) : ∃ D ∈ whiteheadElementary π n,
      D.val = diagonal fun i => if i ∈ s then (u : MonoidAlgebra ℤ π) else 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert a s ha ih =>
      obtain ⟨D, hD, hv⟩ := ih
      have hg : (glDiagonal (R := MonoidAlgebra ℤ π) a u).val =
          diagonal (Function.update 1 a (MonoidAlgebra.single γ 1)) := by
        rw [val_glDiagonal (R := MonoidAlgebra ℤ π)]
        refine congrArg diagonal (funext fun i => ?_)
        rcases eq_or_ne i a with rfl | hi
        · simp [hu]
        · simp [hi]
      refine ⟨glDiagonal (R := MonoidAlgebra ℤ π) a u * D,
        mul_mem (Subgroup.subset_closure (Or.inl ⟨a, 1, γ, hg⟩)) hD, ?_⟩
      rw [Units.val_mul, hg, hv, diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun i => ?_)
      rcases eq_or_ne i a with rfl | hi
      · simp [ha, hu]
      · simp [hi]
  obtain ⟨D, hD, hv⟩ := key Finset.univ
  have : GeneralLinearGroup.scalar (Fin n) u = D * 1 := by
    refine Units.ext ?_
    rw [mul_one, hv]
    simp [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  rw [this, mk_elementary_mul hD, mk_one]

end Blocks

section Laurent

open LaurentPolynomial

variable {π' π : Type} [CommGroup π'] [CommGroup π]
  (e : LaurentPolynomial (MonoidAlgebra ℤ π') ≃+* MonoidAlgebra ℤ π)

local notation "𝔸" => MonoidAlgebra ℤ π'

def laurentClass {n : ℕ} (U : GL (Fin n) (LaurentPolynomial (MonoidAlgebra ℤ π'))) :
    WhiteheadGroup π :=
  mk (GeneralLinearGroup.map e.toRingHom U)

theorem laurentClass_mul {n : ℕ} (U V : GL (Fin n) (LaurentPolynomial (MonoidAlgebra ℤ π'))) :
    laurentClass e (U * V) = laurentClass e U + laurentClass e V := by
  rw [laurentClass, map_mul, ← mk_add_mk]
  rfl

theorem laurentClass_one (n : ℕ) :
    laurentClass e (1 : GL (Fin n) (LaurentPolynomial (MonoidAlgebra ℤ π'))) = 0 := by
  rw [laurentClass, map_one, mk_one]

theorem laurentClass_glBlock {m n : ℕ} (U : GL (Fin m) (LaurentPolynomial (MonoidAlgebra ℤ π')))
    (V : GL (Fin n) (LaurentPolynomial (MonoidAlgebra ℤ π'))) :
    laurentClass e (glBlock m n (U, V)) = laurentClass e U + laurentClass e V := by
  change mk (glMap e.toRingHom _ (glBlock m n (U, V))) = _
  rw [glMap_glBlock, mk_glBlock]
  rfl

variable [IsNoetherianRing (MonoidAlgebra ℤ π)]
  (hpd : ∀ (M : Type) [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M]
    [Module.Finite (MonoidAlgebra ℤ π) M],
      ∃ n, CategoryTheory.HasProjectiveDimensionLT
        (ModuleCat.of (MonoidAlgebra ℤ π) M) n)

include hpd in
theorem laurentClass_of_isNilpotent {n : ℕ}
    (U : GL (Fin n) (LaurentPolynomial (MonoidAlgebra ℤ π'))) (h : IsNilpotent (U.val - 1)) :
    laurentClass e U = 0 := by
  refine mk_eq_zero_of_isNilpotent hpd _ ?_
  have : (GeneralLinearGroup.map e.toRingHom U).val - 1 = e.toRingHom.mapMatrix (U.val - 1) := by
    rw [map_sub, map_one]
    rfl
  rw [this]
  exact h.map _

variable (hA : StablyFreeProjectives (MonoidAlgebra ℤ π')) (z : π)
  (hT : e (T 1) = MonoidAlgebra.single z 1)

omit [IsNoetherianRing (MonoidAlgebra ℤ π)] in
include hT in
theorem laurentClass_scalar_T (n : ℕ) (k : ℤ)
    (u : (LaurentPolynomial (MonoidAlgebra ℤ π'))ˣ)
    (hu : (u : LaurentPolynomial (MonoidAlgebra ℤ π')) = T k) :
    laurentClass e (GeneralLinearGroup.scalar (Fin n) u) = 0 := by
  have hTu : IsUnit (T 1 : LaurentPolynomial (MonoidAlgebra ℤ π')) := isUnit_T 1
  have hk : u = hTu.unit ^ k := by
    refine Units.ext ?_
    have (j : ℤ) : ((hTu.unit ^ j : (LaurentPolynomial 𝔸)ˣ) : LaurentPolynomial 𝔸) = T j := by
      induction j using Int.induction_on with
      | zero => simp
      | succ j ih =>
        rw [_root_.zpow_add, zpow_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
      | pred j ih =>
        have hinv : ((hTu.unit⁻¹ : (LaurentPolynomial 𝔸)ˣ) : LaurentPolynomial 𝔸) = T (-1) := by
          refine Units.inv_eq_of_mul_eq_one_right ?_
          rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero]
        rw [_root_.zpow_sub, zpow_one, Units.val_mul, ih, hinv, ← T_add, sub_eq_add_neg]
    rw [hu, this]
  let v := Units.map e.toRingHom.toMonoidHom hTu.unit
  have hv : (v : MonoidAlgebra ℤ π) = MonoidAlgebra.single z 1 := by
    change e (hTu.unit : LaurentPolynomial 𝔸) = _
    rw [IsUnit.unit_spec, hT]
  have hvk : ((v ^ k : (MonoidAlgebra ℤ π)ˣ) : MonoidAlgebra ℤ π) =
      MonoidAlgebra.single (z ^ k) 1 := by
    have : v = Units.map (MonoidAlgebra.of ℤ π) (toUnits z) :=
      Units.ext (hv.trans (by simp [MonoidAlgebra.of_apply]))
    rw [this, ← map_zpow, ← map_zpow]
    rfl
  have : GeneralLinearGroup.map e.toRingHom (GeneralLinearGroup.scalar (Fin n) u) =
      GeneralLinearGroup.scalar (Fin n) (v ^ k) := by
    have hw : v ^ k = Units.map e.toRingHom.toMonoidHom u := by
      rw [hk, map_zpow]
    refine Units.ext (Matrix.ext fun i j => ?_)
    change e ((GeneralLinearGroup.scalar (Fin n) u).val i j) = _
    rw [GeneralLinearGroup.coe_scalar, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.scalar_apply, diagonal_apply, diagonal_apply, hw]
    split_ifs
    · rfl
    · exact map_zero e
  rw [laurentClass, this, mk_scalar (z ^ k) n _ hvk]

include hpd hA hT

theorem laurentClass_linear {n : ℕ} (β : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ π'))
    (V : GL (Fin n) (LaurentPolynomial (MonoidAlgebra ℤ π')))
    (hV : V.val = 1 + (T 1 - 1 : LaurentPolynomial (MonoidAlgebra ℤ π')) •
      β.map LaurentPolynomial.C) :
    laurentClass e V = 0 := by
  let β' : Matrix (Fin n) (Fin n) (LaurentPolynomial 𝔸) := β.map LaurentPolynomial.C
  let W : Matrix (Fin n) (Fin n) (LaurentPolynomial 𝔸) := (V⁻¹).val
  let γ (i : ℤ) : Matrix (Fin n) (Fin n) 𝔸 := W.map fun p => p.coeff i
  have hcoeffC (a : 𝔸) (p : LaurentPolynomial 𝔸) (i : ℤ) :
      (LaurentPolynomial.C a * p).coeff i = a * p.coeff i := by
    rw [← LaurentPolynomial.smul_eq_C_mul]
    rfl
  have hcoeffT (p : LaurentPolynomial 𝔸) (i : ℤ) : (T 1 * p).coeff i = p.coeff (i - 1) := by
    change (AddMonoidAlgebra.single (1 : ℤ) (1 : 𝔸) * p).coeff i = _
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]
  have hmul (M : Matrix (Fin n) (Fin n) 𝔸) (N : Matrix (Fin n) (Fin n) (LaurentPolynomial 𝔸))
      (i : ℤ) : (M.map LaurentPolynomial.C * N).map (fun p => p.coeff i) =
        M * N.map (fun p => p.coeff i) := by
    ext a b
    simp only [Matrix.map_apply, mul_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      hcoeffC]
  have heq (i : ℤ) : (1 - β) * γ i + β * γ (i - 1) = if i = 0 then 1 else 0 := by
    have h1 : (V.val * W).map (fun p => p.coeff i) = if i = 0 then 1 else 0 := by
      rw [show V.val * W = 1 from V.mul_inv]
      refine Matrix.ext fun a b => ?_
      rw [Matrix.map_apply, one_apply]
      split_ifs with hab hi hi
      · subst hab hi
        rw [one_apply_eq]
        change (AddMonoidAlgebra.single (0 : ℤ) (1 : 𝔸)).coeff 0 = 1
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · subst hab
        change (AddMonoidAlgebra.single (0 : ℤ) (1 : 𝔸)).coeff i = 0
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hi]
      · rw [one_apply_ne hab]
        rfl
      · rfl
    have h2 : V.val * W = (1 - β).map LaurentPolynomial.C * W +
        (T 1 : LaurentPolynomial 𝔸) • (β' * W) := by
      have : (1 - β).map (LaurentPolynomial.C : 𝔸 →+* LaurentPolynomial 𝔸) = 1 - β' := by
        change LaurentPolynomial.C.mapMatrix (1 - β) = 1 - LaurentPolynomial.C.mapMatrix β
        rw [map_sub, map_one]
      rw [hV, this, Matrix.add_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul,
        Matrix.smul_mul]
      refine Matrix.ext fun a b => ?_
      simp only [β', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [← h1, h2]
    have h3 : (((1 - β).map LaurentPolynomial.C * W +
        (T 1 : LaurentPolynomial 𝔸) • (β' * W)).map fun p => p.coeff i) =
          ((1 - β).map LaurentPolynomial.C * W).map (fun p => p.coeff i) +
            (β' * W).map (fun p => p.coeff (i - 1)) := by
      ext a b
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hcoeffT]
    rw [h3, hmul, show β' = β.map LaurentPolynomial.C from rfl, hmul]
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i : ℤ, B < i.natAbs → γ i = 0 := by
    refine ⟨Finset.univ.sup fun a => Finset.univ.sup fun b => (W a b).coeff.support.sup Int.natAbs,
      fun i hi => Matrix.ext fun a b => ?_⟩
    refine Finsupp.notMem_support_iff.1 fun h => ?_
    have h1 : i.natAbs ≤ (W a b).coeff.support.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) h
    have h2 := Finset.le_sup (f := fun b => (W a b).coeff.support.sup Int.natAbs)
      (Finset.mem_univ b)
    have h3 := Finset.le_sup
      (f := fun a => Finset.univ.sup fun b => (W a b).coeff.support.sup Int.natAbs)
      (Finset.mem_univ a)
    exact absurd (h1.trans (h2.trans h3)) (not_le.2 hi)
  have hcomm : Commute β (1 - β) := (Commute.one_right β).sub_right (Commute.refl β)
  have up (k : ℕ) : ∀ i : ℤ, 0 ≤ i → (B : ℤ) < i + k → β ^ k * γ i = 0 := by
    induction k with
    | zero =>
      intro i h0 h
      rw [hB i (by omega), mul_zero]
    | succ k ih =>
      intro i h0 h
      have h1 := heq (i + 1)
      rw [ite_eq_right (by omega), add_sub_cancel_right] at h1
      rw [pow_succ, Matrix.mul_assoc, show β * γ i = -((1 - β) * γ (i + 1)) from
        eq_neg_of_add_eq_zero_right h1, mul_neg, ← Matrix.mul_assoc,
        (hcomm.pow_left k).eq, Matrix.mul_assoc, ih (i + 1) (by omega) (by omega), mul_zero,
        neg_zero]
  have down (k : ℕ) : ∀ i : ℤ, i < 0 → i - k < -(B : ℤ) → (1 - β) ^ k * γ i = 0 := by
    induction k with
    | zero =>
      intro i h0 h
      rw [hB i (by omega), mul_zero]
    | succ k ih =>
      intro i h0 h
      have h1 := heq i
      rw [ite_eq_right (by omega)] at h1
      rw [pow_succ, Matrix.mul_assoc, show (1 - β) * γ i = -(β * γ (i - 1)) from
        eq_neg_of_add_eq_zero_left h1, mul_neg, ← Matrix.mul_assoc,
        (hcomm.symm.pow_left k).eq, Matrix.mul_assoc, ih (i - 1) (by omega) (by omega), mul_zero,
        neg_zero]
  let N := B + 1
  have hN : β ^ N * (1 - β) ^ N = 0 := by
    have h0 := heq 0
    rw [ite_eq_left rfl, zero_sub] at h0
    have a1 : β ^ N * γ 0 = 0 := up N 0 le_rfl (by omega)
    have a2 : (1 - β) ^ N * γ (-1) = 0 := down N (-1) (by omega) (by omega)
    have c1 : β ^ N * (1 - β) ^ N * ((1 - β) * γ 0) = 0 := by
      rw [(hcomm.pow_pow N N).eq, Matrix.mul_assoc, ← Matrix.mul_assoc (β ^ N),
        (hcomm.pow_left N).eq, Matrix.mul_assoc (1 - β), a1, mul_zero, mul_zero]
    have c2 : β ^ N * (1 - β) ^ N * (β * γ (-1)) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 - β) ^ N),
        (hcomm.symm.pow_left N).eq, Matrix.mul_assoc β, a2, mul_zero, mul_zero]
    calc β ^ N * (1 - β) ^ N = β ^ N * (1 - β) ^ N * ((1 - β) * γ 0 + β * γ (-1)) := by
          rw [h0, mul_one]
      _ = 0 := by rw [mul_add, c1, c2, add_zero]
  have hN0 : N ≠ 0 := Nat.succ_ne_zero B
  obtain ⟨g, f, hgf⟩ : IsCoprime ((Polynomial.X : 𝔸[X]) ^ N) ((1 - Polynomial.X) ^ N) :=
    IsCoprime.pow ⟨1, 1, by ring⟩
  let eA : Matrix (Fin n) (Fin n) 𝔸 := Polynomial.aeval β (Polynomial.X ^ N * g)
  have hrel : Polynomial.aeval β ((Polynomial.X : 𝔸[X]) ^ N * (1 - Polynomial.X) ^ N) = 0 := by
    simpa using hN
  have heA : eA * eA = eA := by
    have : (Polynomial.X ^ N * g) * (Polynomial.X ^ N * g) =
        Polynomial.X ^ N * g -
          (Polynomial.X ^ N * (1 - Polynomial.X) ^ N) * (g * f : 𝔸[X]) := by
      linear_combination (Polynomial.X ^ N * g : 𝔸[X]) * hgf
    change Polynomial.aeval β _ * Polynomial.aeval β _ = Polynomial.aeval β _
    rw [← map_mul, this, map_sub, map_mul (Polynomial.aeval β)
      (Polynomial.X ^ N * (1 - Polynomial.X) ^ N), hrel, zero_mul, sub_zero]
  have hβ' : Polynomial.aeval β' ((Polynomial.X : (LaurentPolynomial 𝔸)[X]) ^ N *
      (1 - Polynomial.X) ^ N) = 0 := by
    have : β' ^ N * (1 - β') ^ N = 0 := by
      have h := congrArg (LaurentPolynomial.C.mapMatrix (m := Fin n)) hN
      rwa [map_mul, map_pow, map_pow, map_sub, map_one, map_zero] at h
    simpa using this
  have hbez : g.map LaurentPolynomial.C * (Polynomial.X : (LaurentPolynomial 𝔸)[X]) ^ N +
      f.map LaurentPolynomial.C * (1 - Polynomial.X) ^ N = 1 := by
    have h := congrArg (Polynomial.map (LaurentPolynomial.C : 𝔸 →+* LaurentPolynomial 𝔸)) hgf
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X] using h
  obtain ⟨u, t, b, v, hprod, hu, hb, hv, ht⟩ := exists_linear_decomposition hN0 β' (T 1) (T (-1))
    (by rw [← T_add, add_neg_cancel, T_zero]) _ _ hbez hβ'
  have hV4 : V = u * t * b * v := Units.ext (hV.trans hprod)
  have unip (w : GL (Fin n) (LaurentPolynomial 𝔸)) (h : IsNilpotent (w.val - 1)) :
      laurentClass e w = 0 := laurentClass_of_isNilpotent e hpd w h
  suffices hct : laurentClass e t = 0 by
    rw [hV4, laurentClass_mul, laurentClass_mul, laurentClass_mul, unip u hu, unip v hv,
      unip b hb, hct]
    simp
  let P1 : Submodule 𝔸 (Fin n → 𝔸) := LinearMap.range eA.mulVecLin
  have hfix (y : P1) : eA *ᵥ y.1 = y.1 := by
    obtain ⟨w, hw⟩ := y.2
    rw [← hw, mulVecLin_apply, mulVec_mulVec, heA]
  let r : (Fin n → 𝔸) →ₗ[𝔸] P1 := eA.mulVecLin.rangeRestrict
  have hr (y : P1) : r y.1 = y := Subtype.ext (hfix y)
  have : Module.Finite 𝔸 P1 := Module.Finite.of_surjective r fun y => ⟨y.1, hr y⟩
  have : Module.Projective 𝔸 P1 := Module.Projective.of_split P1.subtype r (LinearMap.ext hr)
  have := hA P1
  obtain ⟨G, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod 𝔸 P1
  let k := finrank 𝔸 G
  let m := finrank 𝔸 (P1 × G)
  let bG : G ≃ₗ[𝔸] (Fin k → 𝔸) := (finBasis 𝔸 G).equivFun
  let bm : (P1 × G) ≃ₗ[𝔸] (Fin m → 𝔸) := (finBasis 𝔸 (P1 × G)).equivFun
  let split : ((Fin n → 𝔸) × (Fin k → 𝔸)) ≃ₗ[𝔸] (Fin (n + k) → 𝔸) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin k) 𝔸 𝔸).symm.trans
      (LinearEquiv.funCongrLeft 𝔸 𝔸 finSumFinEquiv.symm)
  let a : (Fin m → 𝔸) →ₗ[𝔸] (Fin (n + k) → 𝔸) :=
    split.toLinearMap ∘ₗ P1.subtype.prodMap bG.toLinearMap ∘ₗ bm.symm.toLinearMap
  let c : (Fin (n + k) → 𝔸) →ₗ[𝔸] (Fin m → 𝔸) :=
    bm.toLinearMap ∘ₗ r.prodMap bG.symm.toLinearMap ∘ₗ split.symm.toLinearMap
  have hca : c ∘ₗ a = LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    change bm ((r.prodMap bG.symm.toLinearMap) (split.symm (split
      ((P1.subtype.prodMap bG.toLinearMap) (bm.symm y))))) = y
    rw [split.symm_apply_apply]
    change bm (r (bm.symm y).1.1, bG.symm (bG (bm.symm y).2)) = y
    rw [hr, bG.symm_apply_apply, Prod.mk.eta, bm.apply_symm_apply]
  have hac : a ∘ₗ c = (glBlock n k (1, 1)).val.mulVecLin ∘ₗ
      (split.toLinearMap ∘ₗ eA.mulVecLin.prodMap LinearMap.id ∘ₗ split.symm.toLinearMap) := by
    refine LinearMap.ext fun y => ?_
    change split ((P1.subtype.prodMap bG.toLinearMap) (bm.symm (bm
      ((r.prodMap bG.symm.toLinearMap) (split.symm y))))) =
        (glBlock n k (1, 1)).val *ᵥ split (eA *ᵥ (split.symm y).1, (split.symm y).2)
    rw [bm.symm_apply_apply, Prod.mk_one_one, map_one, Units.val_one, one_mulVec]
    refine congrArg split (Prod.ext rfl ?_)
    exact bG.apply_symm_apply _
  let Um : Matrix (Fin (n + k)) (Fin m) 𝔸 := LinearMap.toMatrix' a
  let Vm : Matrix (Fin m) (Fin (n + k)) 𝔸 := LinearMap.toMatrix' c
  have hVU : Vm * Um = 1 := by
    change LinearMap.toMatrix' c * LinearMap.toMatrix' a = 1
    rw [← LinearMap.toMatrix'_comp, hca, LinearMap.toMatrix'_id]
  have hUV : Um * Vm = reindex finSumFinEquiv finSumFinEquiv (fromBlocks eA 0 0 1) := by
    have h : (reindex finSumFinEquiv finSumFinEquiv (fromBlocks eA 0 0 1)).mulVecLin =
        split.toLinearMap ∘ₗ eA.mulVecLin.prodMap LinearMap.id ∘ₗ split.symm.toLinearMap := by
      refine LinearMap.ext fun y => ?_
      obtain ⟨⟨y1, y2⟩, rfl⟩ := split.surjective y
      change _ = split (eA *ᵥ (split.symm (split (y1, y2))).1, (split.symm (split (y1, y2))).2)
      rw [split.symm_apply_apply]
      have hsum (w1 : Fin n → 𝔸) (w2 : Fin k → 𝔸) :
          split (w1, w2) ∘ finSumFinEquiv = Sum.elim w1 w2 := by
        funext i
        change Sum.elim w1 w2 (finSumFinEquiv.symm (finSumFinEquiv i)) = _
        rw [Equiv.symm_apply_apply]
      funext i
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      rw [mulVecLin_apply, reindex_apply, submatrix_mulVec_equiv, Function.comp_apply,
        Equiv.symm_apply_apply, Equiv.symm_symm, hsum, fromBlocks_mulVec]
      change _ = Sum.elim (eA *ᵥ y1) y2 (finSumFinEquiv.symm (finSumFinEquiv i))
      rw [Equiv.symm_apply_apply]
      simp [Function.comp_def]
    change LinearMap.toMatrix' a * LinearMap.toMatrix' c = _
    rw [← LinearMap.toMatrix'_comp, hac, Prod.mk_one_one, map_one, Units.val_one,
      mulVecLin_one, LinearMap.id_comp, ← h, ← toLin'_apply', LinearMap.toMatrix'_toLin']
  let U' : Matrix (Fin (n + k)) (Fin m) (LaurentPolynomial 𝔸) := Um.map LaurentPolynomial.C
  let V' : Matrix (Fin m) (Fin (n + k)) (LaurentPolynomial 𝔸) := Vm.map LaurentPolynomial.C
  have hVU' : V' * U' = 1 := by
    change Vm.map LaurentPolynomial.C * Um.map LaurentPolynomial.C = 1
    rw [← Matrix.map_mul, hVU, Matrix.map_one _ (map_zero _) (map_one _)]
  let Q := U' * V'
  have hQQ : Q * Q = Q := by
    change U' * V' * (U' * V') = U' * V'
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V', hVU', Matrix.one_mul]
  have hQU : Q * U' = U' := by
    change U' * V' * U' = U'
    rw [Matrix.mul_assoc, hVU', Matrix.mul_one]
  have hVQ : V' * Q = V' := by
    change V' * (U' * V') = V'
    rw [← Matrix.mul_assoc, hVU', Matrix.one_mul]
  let S : Matrix (Fin (n + k) ⊕ Fin m) (Fin (n + k) ⊕ Fin m) (LaurentPolynomial 𝔸) := fromBlocks (1 - Q) U' V' 0
  have hS : S * S = 1 := by
    change fromBlocks (1 - Q) U' V' 0 * fromBlocks (1 - Q) U' V' 0 = 1
    rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · change (1 - Q) * (1 - Q) + Q = 1
      rw [sub_mul, one_mul, mul_sub, mul_one, hQQ]
      abel
    · rw [Matrix.sub_mul, Matrix.one_mul, hQU, sub_self, Matrix.mul_zero, add_zero]
    · rw [Matrix.mul_sub, Matrix.mul_one, hVQ, sub_self, Matrix.zero_mul, add_zero]
    · rw [Matrix.zero_mul, add_zero, hVU']
  let Sr : GL (Fin (n + k + m)) (LaurentPolynomial 𝔸) :=
    Units.map (reindexRingEquiv (LaurentPolynomial 𝔸) finSumFinEquiv).toMulEquiv.toMonoidHom
      (Units.mkOfMulEqOne S S hS)
  have hTu : IsUnit (T 1 : (LaurentPolynomial 𝔸)) := isUnit_T 1
  let τ (j : ℕ) : GL (Fin j) (LaurentPolynomial 𝔸) := GeneralLinearGroup.scalar (Fin j) hTu.unit
  have hτval (j : ℕ) : (τ j).val = (T 1 : (LaurentPolynomial 𝔸)) • 1 := by
    change (GeneralLinearGroup.scalar (Fin j) hTu.unit).val = _
    rw [GeneralLinearGroup.coe_scalar, IsUnit.unit_spec, Matrix.scalar_apply,
      smul_one_eq_diagonal]
  have hτ (j : ℕ) : laurentClass e (τ j) = 0 :=
    laurentClass_scalar_T e z hT j 1 _ hTu.unit_spec
  let Wg := glBlock n k (t, τ k)
  have hWg : Wg.val = reindex finSumFinEquiv finSumFinEquiv
      (1 : Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) (LaurentPolynomial 𝔸)) + ((T 1 : (LaurentPolynomial 𝔸)) - 1) • Q := by
    have hQ : Q = reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (eA.map LaurentPolynomial.C) 0 0 1) := by
      change Um.map LaurentPolynomial.C * Vm.map LaurentPolynomial.C = _
      rw [← Matrix.map_mul, hUV, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map,
        Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
        Matrix.map_one _ (map_zero _) (map_one _)]
    have htval : t.val =
        1 + ((T 1 : (LaurentPolynomial 𝔸)) - 1) • eA.map LaurentPolynomial.C := by
      have hmap (p : 𝔸[X]) : Polynomial.aeval β' (p.map LaurentPolynomial.C) =
          LaurentPolynomial.C.mapMatrix (Polynomial.aeval β p) := by
        induction p using Polynomial.induction_on' with
        | add p r hp hr => rw [Polynomial.map_add, map_add, map_add, map_add, hp, hr]
        | monomial j y =>
          rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
            map_mul, map_pow]
          congr 1
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
          refine Matrix.ext fun a' b' => ?_
          change (LaurentPolynomial.C y • (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial 𝔸))) a' b' =
            LaurentPolynomial.C ((y • (1 : Matrix (Fin n) (Fin n) 𝔸)) a' b')
          rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
            one_apply, one_apply]
          split_ifs <;> simp
      have h := hmap (Polynomial.X ^ N * g)
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at h
      rw [ht, h]
      rfl
    change reindex finSumFinEquiv finSumFinEquiv (fromBlocks t.val 0 0 (τ k).val) = _
    rw [htval, hτval, hQ, ← fromBlocks_one]
    refine Matrix.ext fun i j => ?_
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    simp only [reindex_apply, submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, mul_zero, add_zero]
    ring
  have hconj : Sr * glBlock (n + k) m (Wg, 1) = glBlock (n + k) m (1, τ m) * Sr := by
    refine Units.ext ?_
    have h1 : Wg.val = 1 + ((T 1 : (LaurentPolynomial 𝔸)) - 1) • Q := by
      rw [hWg, reindex_apply, submatrix_one_equiv]
    change reindexRingEquiv (LaurentPolynomial 𝔸) finSumFinEquiv S *
        reindexRingEquiv (LaurentPolynomial 𝔸) finSumFinEquiv (fromBlocks Wg.val 0 0 1) =
      reindexRingEquiv (LaurentPolynomial 𝔸) finSumFinEquiv (fromBlocks 1 0 0 (τ m).val) *
        reindexRingEquiv (LaurentPolynomial 𝔸) finSumFinEquiv S
    rw [← map_mul, ← map_mul, h1, hτval]
    refine congrArg _ ?_
    change fromBlocks (1 - Q) U' V' 0 * fromBlocks (1 + ((T 1 : (LaurentPolynomial 𝔸)) - 1) • Q) 0 0 1 =
      fromBlocks 1 0 0 ((T 1 : (LaurentPolynomial 𝔸)) • 1) * fromBlocks (1 - Q) U' V' 0
    rw [fromBlocks_multiply, fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero, Matrix.one_mul, Matrix.mul_add,
        Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul 1 Q Q, Matrix.one_mul, hQQ, sub_self,
        smul_zero, add_zero]
    · rw [Matrix.mul_zero, zero_add, Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, add_zero]
    · rw [Matrix.zero_mul, add_zero, Matrix.zero_mul, zero_add, Matrix.mul_add, Matrix.mul_one,
        Matrix.mul_smul, hVQ, Matrix.smul_mul, Matrix.one_mul]
      refine Matrix.ext fun a' b' => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.zero_mul, Matrix.mul_zero,
        add_zero]
  have h := congrArg (laurentClass e) hconj
  have hW : laurentClass e Wg = laurentClass e t := by
    rw [show Wg = glBlock n k (t, τ k) from rfl, laurentClass_glBlock, hτ, add_zero]
  rw [laurentClass_mul, laurentClass_mul, laurentClass_glBlock e Wg,
    laurentClass_glBlock e (1 : GL (Fin (n + k)) (LaurentPolynomial 𝔸)), laurentClass_one,
    laurentClass_one, hτ, add_zero, add_zero, zero_add, hW] at h
  exact add_eq_left.1 h

theorem laurentClass_polynomial
    (hWh : ∀ {n : ℕ} (A : GL (Fin n) (MonoidAlgebra ℤ π')),
      laurentClass e (GeneralLinearGroup.map LaurentPolynomial.C A) = 0)
    (d : ℕ) : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ π')[X])
      (U : GL (Fin n) (LaurentPolynomial (MonoidAlgebra ℤ π'))),
      U.val = P.map Polynomial.toLaurent → (∀ i j, (P i j).natDegree ≤ d) →
        laurentClass e U = 0 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro n P U hU hdeg
    by_cases hd : d ≤ 1
    · let f : LaurentPolynomial 𝔸 →+* 𝔸 := LaurentPolynomial.eval₂ (RingHom.id 𝔸) 1
      have hfC (a : 𝔸) : f (LaurentPolynomial.C a) = a := by
        simp [f]
      have hfp (p : 𝔸[X]) : f (Polynomial.toLaurent p) = p.eval 1 := by
        induction p using Polynomial.induction_on' with
        | add p r hp hr => rw [map_add, map_add, hp, hr, eval_add]
        | monomial j a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow, map_mul,
            hfC, eval_mul, eval_C, eval_pow, eval_X, one_pow]
          simp [f]
      let γ : GL (Fin n) 𝔸 := GeneralLinearGroup.map f U
      let P0 : Matrix (Fin n) (Fin n) 𝔸 := P.map fun p => p.coeff 0
      let P1 : Matrix (Fin n) (Fin n) 𝔸 := P.map fun p => p.coeff 1
      have hP (i j : Fin n) : P i j = Polynomial.C (P0 i j) + Polynomial.C (P1 i j) * Polynomial.X := by
        change P i j = Polynomial.C ((P i j).coeff 0) + Polynomial.C ((P i j).coeff 1) * Polynomial.X
        conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_trans (hdeg i j) hd)]
        rw [add_comm]
      have hγ : γ.val = P0 + P1 := by
        refine Matrix.ext fun i j => ?_
        change f (U.val i j) = P0 i j + P1 i j
        rw [hU, Matrix.map_apply, hfp, hP]
        simp
      let β : Matrix (Fin n) (Fin n) 𝔸 := (γ⁻¹).val * P1
      let V := (GeneralLinearGroup.map LaurentPolynomial.C γ)⁻¹ * U
      have hV : V.val = 1 + (T 1 - 1 : LaurentPolynomial 𝔸) • β.map LaurentPolynomial.C := by
        have hUv : U.val = (GeneralLinearGroup.map LaurentPolynomial.C γ).val *
            (1 + (T 1 - 1 : LaurentPolynomial 𝔸) • β.map LaurentPolynomial.C) := by
          have h1 : (GeneralLinearGroup.map LaurentPolynomial.C γ).val *
              β.map LaurentPolynomial.C = P1.map LaurentPolynomial.C := by
            change γ.val.map LaurentPolynomial.C * β.map LaurentPolynomial.C = _
            rw [← Matrix.map_mul, show γ.val * β = P1 by
              change γ.val * ((γ⁻¹).val * P1) = P1
              rw [← Matrix.mul_assoc, γ.mul_inv, Matrix.one_mul]]
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h1,
            show (GeneralLinearGroup.map LaurentPolynomial.C γ).val =
              P0.map LaurentPolynomial.C + P1.map LaurentPolynomial.C by
                change γ.val.map LaurentPolynomial.C = _
                rw [hγ, Matrix.map_add _ (map_add _)], hU]
          ext1 i j
          simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          rw [hP, map_add, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_C,
            Polynomial.toLaurent_X]
          ring
        change (GeneralLinearGroup.map LaurentPolynomial.C γ)⁻¹.val * U.val = _
        rw [hUv, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      have h0 := laurentClass_linear e hpd hA z hT β V hV
      have : U = GeneralLinearGroup.map LaurentPolynomial.C γ * V := (mul_inv_cancel_left _ _).symm
      rw [this, laurentClass_mul, hWh, h0, add_zero]
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
      let G : Matrix (Fin n) (Fin n) 𝔸[X] :=
        P.map fun p => Polynomial.C (p.coeff (d' + 2)) * Polynomial.X ^ (d' + 1)
      let P' : Matrix (Fin (n + n)) (Fin (n + n)) 𝔸[X] :=
        reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks (P - (Polynomial.X : 𝔸[X]) • G) G (-((Polynomial.X : 𝔸[X]) • 1)) 1)
      let U' := glUpper (R := LaurentPolynomial 𝔸) n n (.ofAdd (G.map Polynomial.toLaurent)) *
        glBlock n n (U, 1) *
        glLower (R := LaurentPolynomial 𝔸) n n (.ofAdd (-((T 1 : LaurentPolynomial 𝔸) • 1)))
      have hU' : U'.val = P'.map Polynomial.toLaurent := by
        have hR : P'.map Polynomial.toLaurent = reindexRingEquiv (LaurentPolynomial 𝔸)
            finSumFinEquiv (fromBlocks (U.val - (T 1 : LaurentPolynomial 𝔸) •
              G.map Polynomial.toLaurent) (G.map Polynomial.toLaurent)
              (-((T 1 : LaurentPolynomial 𝔸) • 1)) 1) := by
          change (reindex finSumFinEquiv finSumFinEquiv _).map _ = reindex _ _ _
          rw [reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, hU]
          congr 2
          · ext1 i j
            simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
              map_sub, map_mul, Polynomial.toLaurent_X]
          · ext1 i j
            simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
              map_neg, map_mul, Polynomial.toLaurent_X, one_apply]
            split_ifs <;> simp
          · exact Matrix.map_one _ (map_zero _) (map_one _)
        rw [hR]
        change reindexRingEquiv (LaurentPolynomial 𝔸) finSumFinEquiv
            (fromBlocks 1 (G.map Polynomial.toLaurent) 0 1) *
          reindexRingEquiv (LaurentPolynomial 𝔸) finSumFinEquiv (fromBlocks U.val 0 0 1) *
          reindexRingEquiv (LaurentPolynomial 𝔸) finSumFinEquiv
            (fromBlocks 1 0 (-((T 1 : LaurentPolynomial 𝔸) • 1)) 1) = _
        rw [← map_mul, ← map_mul, fromBlocks_multiply, fromBlocks_multiply]
        refine congrArg _ ?_
        simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
          zero_add, Matrix.mul_neg, Matrix.mul_smul, ← sub_eq_add_neg, zero_sub]
      have hdeg' : ∀ i j, (P' i j).natDegree ≤ d' + 1 := by
        intro i j
        obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
        obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
        have hP' : P' (finSumFinEquiv i) (finSumFinEquiv j) =
            fromBlocks (P - (Polynomial.X : 𝔸[X]) • G) G (-((Polynomial.X : 𝔸[X]) • 1)) 1 i j := by
          change fromBlocks _ _ _ _ (finSumFinEquiv.symm _) (finSumFinEquiv.symm _) = _
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rw [hP']
        rcases i with i | i <;> rcases j with j | j
        · change (P i j - Polynomial.X *
            (Polynomial.C ((P i j).coeff (d' + 2)) * Polynomial.X ^ (d' + 1))).natDegree ≤ d' + 1
          rw [show Polynomial.X * (Polynomial.C ((P i j).coeff (d' + 2)) * Polynomial.X ^ (d' + 1)) =
              Polynomial.C ((P i j).coeff (d' + 2)) * Polynomial.X ^ (d' + 2) by ring]
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
          split_ifs with h
          · rw [h, sub_self]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg i j) (by omega)),
              sub_zero]
        · exact Polynomial.natDegree_C_mul_X_pow_le _ _
        · change (-(Polynomial.X * (1 : Matrix (Fin n) (Fin n) 𝔸[X]) i j)).natDegree ≤ d' + 1
          rw [Polynomial.natDegree_neg, one_apply]
          split_ifs
          · rw [mul_one]
            exact Polynomial.natDegree_X_le.trans (by omega)
          · simp
        · change ((1 : Matrix (Fin n) (Fin n) 𝔸[X]) i j).natDegree ≤ d' + 1
          rw [one_apply]
          split_ifs <;> simp
      have h0 := ih (d' + 1) (by omega) (n + n) P' U' hU' hdeg'
      have hup : laurentClass e (glUpper (R := LaurentPolynomial 𝔸) n n
          (.ofAdd (G.map Polynomial.toLaurent))) = 0 := by
        refine laurentClass_of_isNilpotent e hpd _ ⟨2, ?_⟩
        change (reindexRingEquiv (LaurentPolynomial 𝔸) finSumFinEquiv
          (fromBlocks 1 (G.map Polynomial.toLaurent) 0 1) - 1) ^ 2 = 0
        rw [← map_one (reindexRingEquiv (LaurentPolynomial 𝔸) (finSumFinEquiv (m := n) (n := n))),
          ← map_sub, ← map_pow, ← fromBlocks_one, sq, sub_eq_add_neg, fromBlocks_neg,
          fromBlocks_add, fromBlocks_multiply]
        simp
      have hlo : laurentClass e (glLower (R := LaurentPolynomial 𝔸) n n
          (.ofAdd (-((T 1 : LaurentPolynomial 𝔸) • 1)))) = 0 := by
        refine laurentClass_of_isNilpotent e hpd _ ⟨2, ?_⟩
        change (reindexRingEquiv (LaurentPolynomial 𝔸) finSumFinEquiv
          (fromBlocks 1 0 (-((T 1 : LaurentPolynomial 𝔸) • 1)) 1) - 1) ^ 2 = 0
        rw [← map_one (reindexRingEquiv (LaurentPolynomial 𝔸) (finSumFinEquiv (m := n) (n := n))),
          ← map_sub, ← map_pow, ← fromBlocks_one, sq, sub_eq_add_neg, fromBlocks_neg,
          fromBlocks_add, fromBlocks_multiply]
        simp
      change laurentClass e (_ * _ * _) = 0 at h0
      rwa [laurentClass_mul, laurentClass_mul, laurentClass_glBlock, laurentClass_one, hup, hlo,
        add_zero, zero_add, add_zero] at h0

theorem eq_zero_of_laurent (inl : π' →* π)
    (hC : ∀ a, e (LaurentPolynomial.C a) = MonoidAlgebra.mapDomainRingHom ℤ inl a)
    (hWh : ∀ x : WhiteheadGroup π', x = 0) (x : WhiteheadGroup π) : x = 0 := by
  obtain ⟨n, α, rfl⟩ := exists_mk x
  let U := GeneralLinearGroup.map e.symm.toRingHom α
  have hU : laurentClass e U = mk α := by
    refine congrArg mk (Units.ext (Matrix.ext fun i j => ?_))
    exact e.apply_symm_apply _
  have hGA {k : ℕ} (A : GL (Fin k) (MonoidAlgebra ℤ π')) :
      laurentClass e (GeneralLinearGroup.map LaurentPolynomial.C A) = 0 := by
    have : GeneralLinearGroup.map e.toRingHom (GeneralLinearGroup.map LaurentPolynomial.C A) =
        GeneralLinearGroup.map (MonoidAlgebra.mapDomainRingHom ℤ inl) A := by
      refine Units.ext (Matrix.ext fun i j => ?_)
      exact hC _
    rw [laurentClass, this]
    change map inl (mk A) = 0
    rw [hWh (mk A), map_zero]
  obtain ⟨N, P, hP⟩ : ∃ (N : ℕ) (P : Matrix (Fin n) (Fin n) 𝔸[X]),
      P.map Polynomial.toLaurent = (T (N : ℤ) : LaurentPolynomial 𝔸) • U.val := by
    choose k f hf using fun i j => LaurentPolynomial.exists_T_pow (U.val i j)
    let N := Finset.univ.sup fun i => Finset.univ.sup fun j => k i j
    have hk (i j : Fin n) : k i j ≤ N :=
      le_trans (Finset.le_sup (f := fun j => k i j) (Finset.mem_univ j))
        (Finset.le_sup (f := fun i => Finset.univ.sup fun j => k i j) (Finset.mem_univ i))
    refine ⟨N, Matrix.of fun i j => f i j * Polynomial.X ^ (N - k i j), Matrix.ext fun i j => ?_⟩
    rw [Matrix.map_apply, Matrix.of_apply, map_mul, Polynomial.toLaurent_X_pow, hf, mul_assoc,
      ← T_add, Matrix.smul_apply, smul_eq_mul, mul_comm (T (N : ℤ))]
    congr 2
    have := hk i j
    omega
  have hTN : IsUnit (T (N : ℤ) : LaurentPolynomial 𝔸) := isUnit_T _
  let U' := GeneralLinearGroup.scalar (Fin n) hTN.unit * U
  have hU' : U'.val = P.map Polynomial.toLaurent := by
    rw [hP]
    change (GeneralLinearGroup.scalar (Fin n) hTN.unit).val * U.val = _
    rw [GeneralLinearGroup.coe_scalar, IsUnit.unit_spec, Matrix.scalar_apply,
      ← smul_one_eq_diagonal, smul_mul, one_mul]
  have h0 := laurentClass_polynomial e hpd hA z hT hGA
    (Finset.univ.sup fun i => Finset.univ.sup fun j => (P i j).natDegree) n P U' hU'
    fun i j => le_trans (Finset.le_sup (f := fun j => (P i j).natDegree) (Finset.mem_univ j))
      (Finset.le_sup (f := fun i => Finset.univ.sup fun j => (P i j).natDegree)
        (Finset.mem_univ i))
  change laurentClass e (_ * _) = 0 at h0
  rwa [laurentClass_mul, laurentClass_scalar_T e z hT n (N : ℤ) _ hTN.unit_spec, zero_add,
    hU] at h0

end Laurent

def laurentEquiv (π : Type) [CommGroup π] :
    LaurentPolynomial (MonoidAlgebra ℤ π) ≃+* MonoidAlgebra ℤ (π × Multiplicative ℤ) :=
  (AddMonoidAlgebra.toMultiplicative (MonoidAlgebra ℤ π) ℤ).trans <|
    MonoidAlgebra.curryRingEquiv.symm.trans <|
      MonoidAlgebra.mapDomainRingEquiv ℤ (MulEquiv.prodComm (M := Multiplicative ℤ) (N := π))

theorem laurentEquiv_single (π : Type) [CommGroup π] (m : ℤ) (g : π) (k : ℤ) :
    laurentEquiv π (AddMonoidAlgebra.single m (MonoidAlgebra.single g k)) =
      MonoidAlgebra.single (g, Multiplicative.ofAdd m) k := by
  change MonoidAlgebra.mapDomainRingEquiv ℤ MulEquiv.prodComm (MonoidAlgebra.curryRingEquiv.symm
    (AddMonoidAlgebra.toMultiplicative (MonoidAlgebra ℤ π) ℤ
      (AddMonoidAlgebra.single m (MonoidAlgebra.single g k)))) = _
  rw [AddMonoidAlgebra.toMultiplicative_single, MonoidAlgebra.curryRingEquiv_symm_single,
    MonoidAlgebra.mapDomainRingEquiv_single]
  rfl

theorem laurentEquiv_C (π : Type) [CommGroup π] (a : MonoidAlgebra ℤ π) :
    laurentEquiv π (LaurentPolynomial.C a) =
      MonoidAlgebra.mapDomainRingHom ℤ (MonoidHom.inl π (Multiplicative ℤ)) a := by
  rw [← LaurentPolynomial.single_eq_C]
  change _ = MonoidAlgebra.mapDomain (MonoidHom.inl π (Multiplicative ℤ)) a
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [AddMonoidAlgebra.single_zero, map_zero, MonoidAlgebra.mapDomain_zero]
  | add x y hx hy => rw [AddMonoidAlgebra.single_add, map_add, hx, hy, MonoidAlgebra.mapDomain_add]
  | single g k =>
    rw [laurentEquiv_single, MonoidAlgebra.mapDomain_single]
    rfl

theorem laurentEquiv_T (π : Type) [CommGroup π] :
    laurentEquiv π (LaurentPolynomial.T 1) =
      MonoidAlgebra.single (1, Multiplicative.ofAdd 1) 1 := by
  change laurentEquiv π (AddMonoidAlgebra.single (1 : ℤ) (MonoidAlgebra.single (1 : π) 1)) = _
  rw [laurentEquiv_single]

theorem freeAbelian_zero_eq_zero (x : WhiteheadGroup (Multiplicative (Fin 0 → ℤ))) : x = 0 := by
  let R := MonoidAlgebra ℤ (Multiplicative (Fin 0 → ℤ))
  let ρ : ℤ ≃+* R := (MonoidAlgebra.uniqueRingEquiv (R := ℤ) (Multiplicative (Fin 0 → ℤ))).symm
  have main : ∀ (n : ℕ) (e : (Fin n → R) ≃ₗ[R] (Fin n → R)), freeClass e = 0 := by
    intro n
    induction n with
    | zero =>
      intro e
      rw [show e = 1 from LinearEquiv.ext fun x => Subsingleton.elim _ _, freeClass_one]
    | succ n ih =>
      intro e
      let H := whiteheadElementary (Multiplicative (Fin 0 → ℤ)) (n + 1)
      let act (E : GL (Fin (n + 1)) R) (v : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ :=
        fun i => ρ.symm ((E.val *ᵥ fun j => ρ (v j)) i)
      have hact (E : GL (Fin (n + 1)) R) (v : Fin (n + 1) → ℤ) :
          (fun j => ρ (act E v j)) = E.val *ᵥ fun j => ρ (v j) :=
        funext fun i => ρ.apply_symm_apply _
      have hmul (E F : GL (Fin (n + 1)) R) (v : Fin (n + 1) → ℤ) :
          act (E * F) v = act E (act F v) := by
        funext i
        change ρ.symm (((E * F).val *ᵥ fun j => ρ (v j)) i) =
          ρ.symm ((E.val *ᵥ fun j => ρ (act F v j)) i)
        rw [hact, mulVec_mulVec, Units.val_mul]
      have htr (i j : Fin (n + 1)) (h : i ≠ j) (c : ℤ) :
          ∃ E ∈ H, ∀ v, act E v = Function.update v i (v i + c * v j) := by
        refine ⟨glTransvection (R := R) h (.ofAdd (ρ c)),
          glTransvection_mem h _, fun v => funext fun a => ?_⟩
        refine ρ.injective ?_
        change ρ (ρ.symm (((1 + single i j (ρ c) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) *ᵥ
          fun j => ρ (v j)) a)) = _
        rw [ρ.apply_symm_apply, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec,
          Function.update_apply, Function.update_apply]
        split_ifs with ha
        · subst ha
          rw [map_add, map_mul]
        · rw [Pi.zero_apply, add_zero]
      have hneg (i : Fin (n + 1)) : ∃ E ∈ H, ∀ v, act E v = Function.update v i (-v i) := by
        have hg : (glDiagonal (R := R) i (-1)).val =
            diagonal (Function.update 1 i (MonoidAlgebra.single 1 (((-1 : ℤˣ)) : ℤ))) := by
          rw [val_glDiagonal (R := R)]
          refine congrArg diagonal (funext fun a => ?_)
          rcases eq_or_ne a i with rfl | ha
          · simp [MonoidAlgebra.single_neg]
            exact MonoidAlgebra.one_def
          · simp [ha]
        refine ⟨glDiagonal (R := R) i (-1),
          Subgroup.subset_closure (Or.inl ⟨i, -1, 1, hg⟩), fun v => funext fun a => ?_⟩
        refine ρ.injective ?_
        change ρ (ρ.symm (((glDiagonal (R := R) i (-1)).val *ᵥ fun j => ρ (v j)) a)) = _
        rw [ρ.apply_symm_apply, val_glDiagonal (R := R), mulVec_diagonal, Function.update_apply]
        rcases eq_or_ne a i with rfl | ha
        · simp
        · simp [ha]
      have reduce : ∀ (m : ℕ) (v : Fin (n + 1) → ℤ), ∑ i, (v i).natAbs = m →
          (∃ w : Fin (n + 1) → ℤ, ∑ i, w i * v i = 1) → ∃ E ∈ H, act E v = Pi.single 0 1 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih' =>
          intro v hm hw
          have uni (E : GL (Fin (n + 1)) R) (u : Fin (n + 1) → ℤ) (hu : ∃ w : Fin (n + 1) → ℤ, ∑ i, w i * u i = 1) :
              ∃ w : Fin (n + 1) → ℤ, ∑ i, w i * act E u i = 1 := by
            obtain ⟨w, hw⟩ := hu
            let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := (E⁻¹).val.map ρ.symm
            refine ⟨w ᵥ* M, ?_⟩
            have h1 : M *ᵥ act E u = u := by
              funext i
              refine ρ.injective ?_
              change ρ.toRingHom ((M *ᵥ act E u) i) = ρ (u i)
              rw [RingHom.map_mulVec]
              have hM : M.map ρ.toRingHom = (E⁻¹).val :=
                Matrix.ext fun a b => ρ.apply_symm_apply _
              rw [hM, show (ρ.toRingHom ∘ act E u) = E.val *ᵥ fun j => ρ (u j) from hact E u,
                mulVec_mulVec, E.inv_mul, one_mulVec]
            change (w ᵥ* M) ⬝ᵥ act E u = 1
            rw [← dotProduct_mulVec, h1]
            exact hw
          by_cases two : ∃ i j, i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0 ∧ (v i).natAbs ≤ (v j).natAbs
          · obtain ⟨i, j, hij, hi, hj, hle⟩ := two
            obtain ⟨c, hc⟩ : ∃ c : ℤ, (v j + c * v i).natAbs < (v j).natAbs := by
              rcases lt_or_gt_of_ne hi with h1 | h1 <;> rcases lt_or_gt_of_ne hj with h2 | h2
              · exact ⟨-1, by omega⟩
              · exact ⟨1, by omega⟩
              · exact ⟨1, by omega⟩
              · exact ⟨-1, by omega⟩
            obtain ⟨E, hE, hEv⟩ := htr j i hij.symm c
            have hlt : ∑ a, (act E v a).natAbs < m := by
              rw [← hm, hEv]
              refine Finset.sum_lt_sum (fun a _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
              · rcases eq_or_ne a j with rfl | ha
                · rw [Function.update_self]
                  exact hc.le
                · rw [Function.update_of_ne ha]
              · rwa [Function.update_self]
            obtain ⟨F, hF, hFv⟩ := ih' _ hlt (act E v) rfl (uni E v hw)
            exact ⟨F * E, mul_mem hF hE, by rw [hmul, hFv]⟩
          · obtain ⟨w, hw1⟩ := hw
            obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
              by_contra h
              push Not at h
              rw [Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero]] at hw1
              exact zero_ne_one hw1
            have others (a : Fin (n + 1)) (ha : a ≠ k) : v a = 0 := by
              by_contra h
              rcases le_total (v a).natAbs (v k).natAbs with hle | hle
              · exact two ⟨a, k, ha, h, hk, hle⟩
              · exact two ⟨k, a, ha.symm, hk, h, hle⟩
            have hvk : v k = 1 ∨ v k = -1 := by
              rw [Finset.sum_eq_single k (fun a _ ha => by rw [others a ha, mul_zero])
                (by simp)] at hw1
              exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ hw1)
            have finish (u : Fin (n + 1) → ℤ) (h0 : u 0 = 1 ∨ u 0 = -1)
                (hz : ∀ a, a ≠ 0 → u a = 0) : ∃ E ∈ H, act E u = Pi.single 0 1 := by
              rcases h0 with h0 | h0
              · refine ⟨1, one_mem _, funext fun a => ?_⟩
                have : act 1 u = u := funext fun b => by
                  change ρ.symm (((1 : GL (Fin (n + 1)) R).val *ᵥ fun j => ρ (u j)) b) = u b
                  rw [Units.val_one, one_mulVec, ρ.symm_apply_apply]
                rw [this]
                rcases eq_or_ne a 0 with rfl | ha
                · rw [Pi.single_eq_same, h0]
                · rw [Pi.single_eq_of_ne ha, hz a ha]
              · obtain ⟨E, hE, hEv⟩ := hneg 0
                refine ⟨E, hE, funext fun a => ?_⟩
                rw [hEv, Function.update_apply]
                split_ifs with ha
                · rw [ha, Pi.single_eq_same, h0, neg_neg]
                · rw [Pi.single_eq_of_ne ha, hz a ha]
            by_cases hk0 : k = 0
            · subst hk0
              exact finish v hvk others
            · have h0k : (0 : Fin (n + 1)) ≠ k := Ne.symm hk0
              obtain ⟨E, hE, hEv⟩ := htr 0 k h0k 1
              obtain ⟨F, hF, hFv⟩ := htr k 0 hk0 (-1)
              have hv0 : v 0 = 0 := others 0 h0k
              have h1 : act E v = Function.update v 0 (v k) := by
                rw [hEv, hv0, zero_add, one_mul]
              have h2 : act (F * E) v = Function.update (Function.update v 0 (v k)) k 0 := by
                rw [hmul, h1, hFv]
                congr 1
                rw [Function.update_self, Function.update_of_ne hk0]
                ring
              obtain ⟨G, hG, hGv⟩ := finish (act (F * E) v)
                (by
                  rw [h2, Function.update_of_ne h0k, Function.update_self]
                  exact hvk)
                (fun a ha => by
                  rw [h2, Function.update_apply]
                  split_ifs with hak
                  · rfl
                  · rw [Function.update_of_ne ha, others a hak])
              exact ⟨G * (F * E), mul_mem hG (mul_mem hF hE), by rw [hmul, hGv]⟩
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := LinearMap.toMatrix' e.toLinearMap
      let Mi : Matrix (Fin (n + 1)) (Fin (n + 1)) R := LinearMap.toMatrix' e.symm.toLinearMap
      have hMiM : Mi * M = 1 := by
        change LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1
        rw [← LinearMap.toMatrix'_comp, show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id from
          LinearMap.ext e.symm_apply_apply, LinearMap.toMatrix'_id]
      let v : Fin (n + 1) → ℤ := fun i => ρ.symm (M i 0)
      have huni : ∃ w : Fin (n + 1) → ℤ, ∑ i, w i * v i = 1 := by
        refine ⟨fun i => ρ.symm (Mi 0 i), ρ.injective ?_⟩
        rw [map_sum, map_one]
        have := congrFun (congrFun hMiM 0) 0
        rw [mul_apply, one_apply_eq] at this
        refine (Finset.sum_congr rfl fun i _ => ?_).trans this
        change ρ (ρ.symm (Mi 0 i) * ρ.symm (M i 0)) = Mi 0 i * M i 0
        rw [map_mul, ρ.apply_symm_apply, ρ.apply_symm_apply]
      obtain ⟨E, hE, hEv⟩ := reduce _ v rfl huni
      let eE : (Fin (n + 1) → R) ≃ₗ[R] (Fin (n + 1) → R) :=
        LinearMap.GeneralLinearGroup.generalLinearEquiv _ _ (GeneralLinearGroup.toLin E)
      have heE : freeClass eE = 0 := by
        have hmk : mk E = 0 := by
          rw [← mul_one E, mk_elementary_mul hE, mk_one]
        rw [freeClass_toLin E eE (fun _ => rfl), hmk]
      let f := e.trans eE
      have hf : freeClass f = freeClass e := by
        rw [show f = eE * e from LinearEquiv.ext fun _ => rfl, freeClass_mul, heE, zero_add]
      have hf0 : f (Pi.single 0 1) = Pi.single 0 1 := by
        change E.val *ᵥ (e (Pi.single 0 1)) = _
        have h1 : e (Pi.single 0 1) = fun j => ρ (v j) := by
          funext j
          change e (Pi.single 0 1) j = ρ (ρ.symm (M j 0))
          rw [ρ.apply_symm_apply]
          change e (Pi.single 0 1) j = LinearMap.toMatrix' e.toLinearMap j 0
          rw [LinearMap.toMatrix'_apply]
          refine congrArg (fun y => e y j) (funext fun a => ?_)
          rw [Pi.single_apply]
        rw [h1, ← hact, hEv]
        funext a
        change ρ ((Pi.single 0 1 : Fin (n + 1) → ℤ) a) = (Pi.single 0 1 : Fin (n + 1) → R) a
        rw [Pi.single_apply, Pi.single_apply]
        split_ifs
        · exact map_one ρ
        · exact map_zero ρ
      let c : (R × (Fin n → R)) ≃ₗ[R] (Fin (n + 1) → R) :=
        Fin.consLinearEquiv R fun _ : Fin (n + 1) => R
      let g : (R × (Fin n → R)) ≃ₗ[R] (R × (Fin n → R)) := c.trans (f.trans c.symm)
      have hg : freeClass g = freeClass f :=
        (freeClass_conj c g f fun x => (c.apply_symm_apply _).symm).symm
      have hg1 : g (1, 0) = (1, 0) := by
        have h1 : c (1, 0) = Pi.single 0 1 := by
          funext a
          refine Fin.cases ?_ (fun b => ?_) a
          · rfl
          · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero b)]
            rfl
        change c.symm (f (c (1, 0))) = (1, 0)
        rw [h1, hf0, ← h1, c.symm_apply_apply]
      let h : (Fin n → R) →ₗ[R] R := LinearMap.fst R R (Fin n → R) ∘ₗ g.toLinearMap ∘ₗ
        LinearMap.inr R R (Fin n → R)
      let D : (Fin n → R) →ₗ[R] (Fin n → R) := LinearMap.snd R R (Fin n → R) ∘ₗ g.toLinearMap ∘ₗ
        LinearMap.inr R R (Fin n → R)
      have hgx (a : R) (y : Fin n → R) : g (a, y) = (a + h y, D y) := by
        have : (a, y) = a • ((1 : R), (0 : Fin n → R)) + (0, y) := by
          simp [Prod.smul_mk]
        rw [this, map_add, map_smul, hg1]
        refine Prod.ext ?_ ?_
        · change a * 1 + h y = a + h y
          rw [mul_one]
        · change a • (0 : Fin n → R) + D y = D y
          rw [smul_zero, zero_add]
      have hD : Function.Bijective D := by
        constructor
        · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
          intro y hy
          have h1 : g (-(h y), y) = 0 := by
            rw [hgx, neg_add_cancel, hy]
            rfl
          have h2 := congrArg Prod.snd (g.map_eq_zero_iff.1 h1)
          exact h2
        · intro y
          obtain ⟨⟨a, y'⟩, hy'⟩ := g.surjective (0, y)
          rw [hgx] at hy'
          exact ⟨y', congrArg Prod.snd hy'⟩
      let eD := LinearEquiv.ofBijective D hD
      have hdec : g = shear (h ∘ₗ eD.symm.toLinearMap) *
          (LinearEquiv.refl R R).prodCongr eD := by
        refine LinearEquiv.ext fun x => ?_
        change g x = (x.1 + h (eD.symm (eD x.2)), eD x.2)
        rw [eD.symm_apply_apply]
        exact hgx x.1 x.2
      rw [← hf, ← hg, hdec, freeClass_mul, freeClass_shear, zero_add, freeClass_prod, ih eD,
        add_zero, ← freeClass_one (π := Multiplicative (Fin 0 → ℤ)) (F := R)]
      rfl
  obtain ⟨n, A, rfl⟩ := exists_mk x
  let e : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
    LinearMap.GeneralLinearGroup.generalLinearEquiv _ _ (GeneralLinearGroup.toLin A)
  rw [← freeClass_toLin A e (fun _ => rfl)]
  exact main n e

structure Regular (π : Type) [CommGroup π] (N : ℕ) : Prop where
  globalDimension : GlobalDimensionLT (MonoidAlgebra ℤ π) N
  noetherian : IsNoetherianRing (MonoidAlgebra ℤ π)
  stablyFree : StablyFreeProjectives (MonoidAlgebra ℤ π)
  whitehead : ∀ x : WhiteheadGroup π, x = 0

theorem Regular.of_mulEquiv {π' π : Type} [CommGroup π'] [CommGroup π] {N : ℕ} (e : π' ≃* π)
    (h : Regular π' N) : Regular π N where
  globalDimension := h.globalDimension.of_ringEquiv (MonoidAlgebra.mapDomainRingEquiv ℤ e)
  noetherian :=
    have := h.noetherian
    isNoetherianRing_of_ringEquiv _ (MonoidAlgebra.mapDomainRingEquiv ℤ e)
  stablyFree := h.stablyFree.of_ringEquiv (MonoidAlgebra.mapDomainRingEquiv ℤ e)
  whitehead := eq_zero_of_mulEquiv e h.whitehead

theorem Regular.prod_int {π : Type} [CommGroup π] {N : ℕ} (h : Regular π N) :
    Regular (π × Multiplicative ℤ) (N + 1) := by
  have := h.noetherian
  let A := MonoidAlgebra ℤ π
  have hC : GlobalDimensionLT (LaurentPolynomial A) (N + 1) :=
    h.globalDimension.polynomial.of_isLocalization (Submonoid.powers (Polynomial.X : A[X]))
  have hCn : IsNoetherianRing (LaurentPolynomial A) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : A[X])) _ inferInstance
  have hR : GlobalDimensionLT (MonoidAlgebra ℤ (π × Multiplicative ℤ)) (N + 1) :=
    hC.of_ringEquiv (laurentEquiv π)
  have hRn : IsNoetherianRing (MonoidAlgebra ℤ (π × Multiplicative ℤ)) :=
    isNoetherianRing_of_ringEquiv _ (laurentEquiv π)
  refine ⟨hR, hRn,
    (stablyFreeProjectives_laurentPolynomial h.stablyFree h.globalDimension).of_ringEquiv
      (laurentEquiv π), fun x => ?_⟩
  refine eq_zero_of_laurent (laurentEquiv π) (fun M _ _ _ => ⟨N + 1, hR _⟩) h.stablyFree
    (1, Multiplicative.ofAdd 1) (laurentEquiv_T π) (MonoidHom.inl π (Multiplicative ℤ))
    (laurentEquiv_C π) h.whitehead x

theorem regular_freeAbelian (r : ℕ) : Regular (Multiplicative (Fin r → ℤ)) (r + 2) := by
  induction r with
  | zero =>
    let ρ : MonoidAlgebra ℤ (Multiplicative (Fin 0 → ℤ)) ≃+* ℤ :=
      MonoidAlgebra.uniqueRingEquiv (R := ℤ) (Multiplicative (Fin 0 → ℤ))
    exact ⟨globalDimensionLT_int.of_ringEquiv ρ.symm, isNoetherianRing_of_ringEquiv ℤ ρ.symm,
      stablyFreeProjectives_int.of_ringEquiv ρ.symm, freeAbelian_zero_eq_zero⟩
  | succ r ih =>
    let e : (Multiplicative (Fin r → ℤ) × Multiplicative ℤ) ≃*
        Multiplicative (Fin (r + 1) → ℤ) :=
      (MulEquiv.prodComm.trans (MulEquiv.prodMultiplicative ℤ (Fin r → ℤ)).symm).trans
        (AddEquiv.toMultiplicative (Fin.consLinearEquiv ℤ fun _ : Fin (r + 1) => ℤ).toAddEquiv)
    exact ih.prod_int.of_mulEquiv e

theorem freeAbelian_eq_zero (r : ℕ) (x : WhiteheadGroup (Multiplicative (Fin r → ℤ))) : x = 0 :=
  (regular_freeAbelian r).whitehead x

theorem stablyFreeProjectives_freeAbelian (r : ℕ) :
    StablyFreeProjectives (MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ))) :=
  (regular_freeAbelian r).stablyFree

end WhiteheadGroup

end Novikov
