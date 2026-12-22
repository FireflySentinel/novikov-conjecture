module

public import Novikov.WallSurgery.LGroup.IntegralForm
public import Novikov.WallSurgery.LGroup.EvenLattice
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix Module
open scoped Matrix
open Novikov.HomotopySphere.EvenSurgery

variable {π : Type*} [Group π] [Subsingleton π] {w : π →* ℤˣ} {k : ℕ}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Λ" => OrientedGroupRing w
local notation "ρ" => trivialRingEquiv w

theorem sign_of_even (hk : Even k) : sign k = 1 := hk.neg_one_pow

omit [Fintype ι] [DecidableEq ι] in
theorem intForm_symm (hk : Even k) (a : HermitianForm w k ι) : (intForm a).IsSymm := by
  refine ⟨fun x y => ?_⟩
  change ρ (a.pairing (intVector w ι x) (intVector w ι y)) =
    ρ (a.pairing (intVector w ι y) (intVector w ι x))
  rw [a.pairing_swap (intVector w ι x), sign_of_even hk, one_zsmul,
    star_eq_self_of_subsingleton]

omit [Fintype ι] [DecidableEq ι] in
theorem intForm_self (hk : Even k) (a : HermitianForm w k ι) (x : ι → ℤ) {ν : Λ}
    (hν : QuadraticQuotient.mk ν = a.selfInt (intVector w ι x)) : intForm a x x = 2 * ρ ν := by
  rw [intForm_apply, a.pairing_self, ← hν]
  change ρ (ν + sign k • star ν) = _
  rw [sign_of_even hk, one_zsmul, star_eq_self_of_subsingleton, map_add, two_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem intForm_even (hk : Even k) (a : HermitianForm w k ι) (x : ι → ℤ) :
    Even (intForm a x x) := by
  obtain ⟨ν, hν⟩ := QuotientAddGroup.mk_surjective (a.selfInt (intVector w ι x))
  exact ⟨ρ ν, by rw [intForm_self hk a x hν, two_mul]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem selfInt_eq_zero_of_intForm (hk : Even k) (a : HermitianForm w k ι) (x : ι → ℤ)
    (h : intForm a x x = 0) : a.selfInt (intVector w ι x) = 0 := by
  obtain ⟨ν, hν⟩ := QuotientAddGroup.mk_surjective (a.selfInt (intVector w ι x))
  rw [intForm_self hk a x hν] at h
  have h0 : ρ ν = 0 := by omega
  have : ν = 0 := (trivialRingEquiv w).injective (h0.trans (map_zero _).symm)
  rw [← hν, this]
  exact map_zero (QuadraticQuotient.mk (w := w) (k := k))

theorem isUnimodularForm_intForm (hk : Even k) {a : HermitianForm w k ι} (ha : a.IsNonsingular) :
    IsUnimodularForm (intForm a) :=
  ⟨intForm_symm hk a, intForm_bijective ha⟩

def formSignature (a : HermitianForm w k ι) : ℤ := signature (intForm a)

omit [Fintype ι] [DecidableEq ι] in
theorem formSignature_of_isIsometric {a : HermitianForm w k ι} {a' : HermitianForm w k κ}
    (h : a.IsIsometric a') : formSignature a = formSignature a' := by
  obtain ⟨E, hE, -⟩ := exists_linearEquiv_of_isIsometric h
  exact signature_congr E hE

theorem formSignature_sum (hk : Even k) {a : HermitianForm w k ι} {b : HermitianForm w k κ}
    (ha : a.IsNonsingular) (hb : b.IsNonsingular) :
    formSignature (a.sum b) = formSignature a + formSignature b := by
  have h : formSignature (a.sum b) = signature (sumForm (intForm a) (intForm b)) := by
    refine signature_congr (LinearEquiv.sumArrowLequivProdArrow ι κ ℤ ℤ) fun x y => ?_
    have e (z : ι ⊕ κ → ℤ) : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) :=
      (Sum.elim_comp_inl_inr z).symm
    conv_lhs => rw [e x, e y]
    rw [intForm_sum]
    rfl
  rw [h]
  exact signature_sumForm (intForm_symm hk a) (intForm_symm hk b)
    (fun _ h => (isUnimodularForm_intForm hk ha).eq_zero h)
    (fun _ h => (isUnimodularForm_intForm hk hb).eq_zero h)

omit [Fintype ι] [DecidableEq ι] in
theorem intForm_neg (a : HermitianForm w k ι) : intForm a.neg = -intForm a := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  change ρ (-a.pairing (intVector w ι x) (intVector w ι y)) =
    -ρ (a.pairing (intVector w ι x) (intVector w ι y))
  rw [map_neg]

theorem formSignature_hyperbolic (r : ℕ) :
    formSignature (HermitianForm.hyperbolic w k r) = 0 := by
  have h := formSignature_of_isIsometric
    (HermitianForm.isIsometric_neg_hyperbolic (w := w) (k := k) r)
  rw [formSignature, formSignature, intForm_neg, signature_neg] at h
  rw [formSignature]
  omega

def SimpleHermitianForm.signature (a : SimpleHermitianForm w k) : ℤ := formSignature a.form

theorem SimpleHermitianForm.signature_congr (hk : Even k) {a b : SimpleHermitianForm w k}
    (h : IsStablyIsometric a b) : a.signature = b.signature := by
  obtain ⟨r, s, h⟩ := h
  have := formSignature_of_isIsometric h
  rw [formSignature_sum hk a.isNonsingular (isNonsingular_hyperbolic r),
    formSignature_sum hk b.isNonsingular (isNonsingular_hyperbolic s),
    formSignature_hyperbolic, formSignature_hyperbolic, add_zero, add_zero] at this
  exact this

def EvenLGroup.signature (hk : Even k) : EvenLGroup w k →+ ℤ :=
  AddMonoidHom.mk' (Quot.lift SimpleHermitianForm.signature fun _ _ h =>
    SimpleHermitianForm.signature_congr hk h) fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    change formSignature (a.add b).form = formSignature a.form + formSignature b.form
    rw [← formSignature_of_isIsometric (SimpleHermitianForm.isIsometric_add a b),
      formSignature_sum hk a.isNonsingular b.isNonsingular]

theorem EvenLGroup.signature_mk (hk : Even k) (a : SimpleHermitianForm w k) :
    EvenLGroup.signature hk (EvenLGroup.mk a) = a.signature := rfl

theorem EvenLGroup.eight_dvd_signature
    (hk : Even k) (x : EvenLGroup w k) : (8 : ℤ) ∣ EvenLGroup.signature hk x := by
  induction x using Quot.ind with | _ a =>
  exact Novikov.Wall.eight_dvd_signature (isUnimodularForm_intForm hk a.isNonsingular)
    (intForm_even hk a.form)

theorem exists_isIsometric_hyperbolic_of_formSignature_eq_zero
    (hk : Even k) {n : ℕ}
    {a : HermitianForm w k (Fin n)} (ha : a.IsNonsingular) (h : formSignature a = 0) :
    ∃ r, a.IsIsometric (HermitianForm.hyperbolic w k r) := by
  have hσ : sigPos (intForm a).toQuadraticMap = sigNeg (intForm a).toQuadraticMap := by
    have h' : (sigPos (intForm a).toQuadraticMap : ℤ) - sigNeg (intForm a).toQuadraticMap = 0 := h
    omega
  obtain ⟨m, ⟨b⟩⟩ := exists_hyperbolicBasis_of_signature_zero (intForm a)
    (intForm_symm hk a) (intForm_bijective ha) hσ
  have mu_lam (i j : Fin m) : intForm a (b.mu i) (b.lam j) = if j = i then 1 else 0 := by
    rw [(intForm_symm hk a).eq, b.lam_mu]
  have hli : LinearIndependent ℤ (Sum.elim b.lam b.mu) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    rw [Fintype.sum_sum_type] at hc
    simp only [Sum.elim_inl, Sum.elim_inr] at hc
    have pair (v : Fin n → ℤ) : (∑ i, c (.inl i) * intForm a v (b.lam i)) +
        ∑ i, c (.inr i) * intForm a v (b.mu i) = 0 := by
      have h := congrArg (intForm a v) hc
      rw [map_add, map_sum, map_sum, map_zero] at h
      refine Eq.trans ?_ h
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => (map_zsmul (intForm a v) _ _).symm
    have h₁ (j : Fin m) : c (.inr j) = 0 := by
      simpa [b.lam_lam, b.lam_mu] using pair (b.lam j)
    intro i
    rcases i with j | j
    · simpa [mu_lam, h₁] using pair (b.mu j)
    · exact h₁ j
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range (Sum.elim b.lam b.mu)) := by
    rw [Set.Sum.elim_range, b.span_eq_top]
  set c : Basis (Fin m ⊕ Fin m) ℤ (Fin n → ℤ) := Basis.mk hli hsp
  have cl (i : Fin m) : c (.inl i) = b.lam i := by
    rw [Basis.mk_apply]
    rfl
  have cr (i : Fin m) : c (.inr i) = b.mu i := by
    rw [Basis.mk_apply]
    rfl
  refine exists_isIsometric_hyperbolic_of_basis a c (fun i j => ?_) (fun i j => ?_) fun x => ?_
  · rw [cl, cl, b.lam_lam]
  · rw [cl, cr, b.lam_mu]
  · simp only [cl]
    refine selfInt_eq_zero_of_intForm hk a _ ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_zsmul, map_zsmul, LinearMap.smul_apply, b.lam_lam, smul_zero, smul_zero]

def e8Cocycle : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if i < j then CartanMatrix.E 8 i j else 0

def e8Form (w : π →* ℤˣ) (k : ℕ) : HermitianForm w k (Fin 8) :=
  HermitianForm.ofMatrix k (e8Cocycle.map (trivialRingEquiv w).symm)

theorem intForm_e8Form (hk : Even k) (x y : Fin 8 → ℤ) :
    intForm (e8Form w k) x y = x ⬝ᵥ CartanMatrix.E 8 *ᵥ y := by
  have hsum : e8Cocycle + e8Cocycle.transpose = CartanMatrix.E 8 := by decide
  have hg : (e8Form w k).gram.map ρ = CartanMatrix.E 8 := by
    refine Matrix.ext fun i j => ?_
    have h : (e8Form w k).gram i j = (ρ).symm (e8Cocycle i j) + (ρ).symm (e8Cocycle j i) := by
      change star (Pi.single i 1) ⬝ᵥ (e8Cocycle.map (ρ).symm +
        sign k • (e8Cocycle.map (ρ).symm)ᴴ) *ᵥ Pi.single j 1 = _
      rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct, col_apply,
        sign_of_even hk, one_zsmul, Matrix.add_apply, conjTranspose_apply,
        star_eq_self_of_subsingleton]
      rfl
    rw [Matrix.map_apply, h, map_add, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
      ← hsum]
    rfl
  rw [intForm_eq_dotProduct, hg]

theorem isNonsingular_e8Form (hk : Even k) : (e8Form w k).IsNonsingular := by
  have hdet : IsUnit (CartanMatrix.E 8) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [CartanMatrix.E₈_det]; exact isUnit_one)
  set P : GL (Fin 8) Λ :=
    Units.map (trivialRingEquiv w).symm.toRingHom.mapMatrix.toMonoidHom hdet.unit
  refine ⟨P, mem_simpleGL_of_subsingleton P, ?_⟩
  have h : (e8Form w k).gram.map ρ = CartanMatrix.E 8 := by
    refine Matrix.ext fun i j => ?_
    have := intForm_e8Form (w := w) hk (Pi.single i 1) (Pi.single j 1)
    rw [intForm_eq_dotProduct, mulVec_single_one, mulVec_single_one, single_one_dotProduct,
      single_one_dotProduct] at this
    exact this
  refine Matrix.ext fun i j => (trivialRingEquiv w).injective ?_
  change ρ ((ρ).symm (CartanMatrix.E 8 i j)) = ρ ((e8Form w k).gram i j)
  rw [RingEquiv.apply_symm_apply, ← h]
  rfl

theorem e8_posDef (x : Fin 8 → ℤ) (hx : x ≠ 0) : 0 < x ⬝ᵥ CartanMatrix.E 8 *ᵥ x := by
  have h : 60 * (x ⬝ᵥ CartanMatrix.E 8 *ᵥ x) =
      30 * (2 * x 0 - x 2) ^ 2 + 30 * (2 * x 1 - x 3) ^ 2 + 10 * (3 * x 2 - 2 * x 3) ^ 2 +
        2 * (5 * x 3 - 6 * x 4) ^ 2 + 3 * (4 * x 4 - 5 * x 5) ^ 2 + 5 * (3 * x 5 - 4 * x 6) ^ 2 +
          10 * (2 * x 6 - 3 * x 7) ^ 2 + 30 * x 7 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_eight, CartanMatrix.E]
    ring
  by_contra! hle
  have s₁ := sq_nonneg (2 * x 0 - x 2)
  have s₂ := sq_nonneg (2 * x 1 - x 3)
  have s₃ := sq_nonneg (3 * x 2 - 2 * x 3)
  have s₄ := sq_nonneg (5 * x 3 - 6 * x 4)
  have s₅ := sq_nonneg (4 * x 4 - 5 * x 5)
  have s₆ := sq_nonneg (3 * x 5 - 4 * x 6)
  have s₇ := sq_nonneg (2 * x 6 - 3 * x 7)
  have s₈ := sq_nonneg (x 7)
  have z (t : ℤ) (ht : t ^ 2 = 0) : t = 0 := pow_eq_zero_iff two_ne_zero |>.1 ht
  have h₈ := z (x 7) (by omega)
  have h₇ := z (2 * x 6 - 3 * x 7) (by omega)
  have h₆ := z (3 * x 5 - 4 * x 6) (by omega)
  have h₅ := z (4 * x 4 - 5 * x 5) (by omega)
  have h₄ := z (5 * x 3 - 6 * x 4) (by omega)
  have h₃ := z (3 * x 2 - 2 * x 3) (by omega)
  have h₂ := z (2 * x 1 - x 3) (by omega)
  have h₁ := z (2 * x 0 - x 2) (by omega)
  refine hx (funext fun i => ?_)
  fin_cases i <;> simp <;> omega

theorem formSignature_e8Form (hk : Even k) : formSignature (e8Form w k) = 8 := by
  have hpos : finrank ℤ (⊤ : Submodule ℤ (Fin 8 → ℤ)) ≤
      sigPos (intForm (e8Form w k)).toQuadraticMap := by
    refine le_sigPos_of_posDef _ fun y hy => ?_
    change 0 < intForm (e8Form w k) (y : Fin 8 → ℤ) y
    rw [intForm_e8Form hk]
    exact e8_posDef _ fun h => hy (Subtype.ext h)
  have h := sigPos_add_sigNeg_eq_finrank _ (intForm_symm hk (e8Form w k)) fun x h =>
    (isUnimodularForm_intForm hk (isNonsingular_e8Form hk)).eq_zero h
  rw [finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin] at hpos
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have h' : formSignature (e8Form w k) =
      (sigPos (intForm (e8Form w k)).toQuadraticMap : ℤ) -
        sigNeg (intForm (e8Form w k)).toQuadraticMap := rfl
  omega

theorem EvenLGroup.exists_addEquiv_int
    (hk : Even k) : ∃ e : EvenLGroup w k ≃+ ℤ, ∀ a : SimpleHermitianForm w k,
      8 * e (EvenLGroup.mk a) = a.signature := by
  have h8 := EvenLGroup.eight_dvd_signature (w := w) hk
  choose σ hσ using h8
  have add (x y : EvenLGroup w k) : σ (x + y) = σ x + σ y := by
    have := hσ (x + y)
    rw [map_add, hσ x, hσ y] at this
    omega
  set f : EvenLGroup w k →+ ℤ := AddMonoidHom.mk' σ add
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h0 : EvenLGroup.signature hk x = 0 := by
      rw [hσ x, show σ x = 0 from hx, mul_zero]
    induction x using Quot.ind with | _ a =>
    obtain ⟨r, h⟩ := exists_isIsometric_hyperbolic_of_formSignature_eq_zero hk
      a.isNonsingular h0
    refine EvenLGroup.mk_eq_mk ⟨0, r, ?_⟩
    have : IsEmpty (Fin (SimpleHermitianForm.zero (w := w) (k := k)).rank) :=
      inferInstanceAs (IsEmpty (Fin 0))
    exact ((HermitianForm.isIsometric_sum_of_isEmpty a.form
      (HermitianForm.hyperbolic w k 0)).symm.trans h).trans
        ((HermitianForm.isIsometric_sum_of_isEmpty _ SimpleHermitianForm.zero.form).trans
          (HermitianForm.isIsometric_sum_comm _ _))
  have surj : Function.Surjective f := by
    let a : SimpleHermitianForm w k := ⟨8, e8Form w k, isNonsingular_e8Form hk⟩
    have ha : f (EvenLGroup.mk a) = 1 := by
      have h := hσ (EvenLGroup.mk a)
      rw [EvenLGroup.signature_mk, show a.signature = 8 from formSignature_e8Form hk] at h
      change σ (EvenLGroup.mk a) = 1
      omega
    intro t
    refine ⟨t • EvenLGroup.mk a, ?_⟩
    rw [map_zsmul, ha, smul_eq_mul, mul_one]
  refine ⟨AddEquiv.ofBijective f ⟨inj, surj⟩, fun a => ?_⟩
  exact (hσ (EvenLGroup.mk a)).symm

end Novikov.Wall
