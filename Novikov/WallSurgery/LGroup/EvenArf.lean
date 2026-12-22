module

public import Novikov.WallSurgery.LGroup.IntegralForm
public import Novikov.HomotopySphere.EvenSurgery.Assembly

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

theorem sign_of_odd (hk : Odd k) : sign k = -1 := hk.neg_one_pow

def quadraticReduction (hk : Odd k) : QuadraticQuotient w k →+ ZMod 2 :=
  QuotientAddGroup.lift (formRelations w k)
    ((Int.castAddHom (ZMod 2)).comp (trivialRingEquiv w).toAddEquiv.toAddMonoidHom) <| by
    rintro _ ⟨ν, rfl⟩
    change ((ρ (ν - sign k • star ν) : ℤ) : ZMod 2) = 0
    rw [star_eq_self_of_subsingleton, sign_of_odd hk, neg_one_zsmul, sub_neg_eq_add, map_add,
      Int.cast_add]
    exact CharTwo.add_self_eq_zero _

theorem quadraticReduction_injective (hk : Odd k) :
    Function.Injective (quadraticReduction (w := w) hk) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  obtain ⟨ν, rfl⟩ := QuotientAddGroup.mk_surjective q
  change ((ρ ν : ℤ) : ZMod 2) = 0 at hq
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hq
  refine (QuotientAddGroup.eq_zero_iff _).2 ⟨(trivialRingEquiv w).symm m, ?_⟩
  change (ρ).symm m - sign k • star ((ρ).symm m) = ν
  refine (trivialRingEquiv w).injective ?_
  rw [star_eq_self_of_subsingleton, sign_of_odd hk, neg_one_zsmul, sub_neg_eq_add, map_add,
    RingEquiv.apply_symm_apply, hm]
  push_cast
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem intForm_isAlt (hk : Odd k) (a : HermitianForm w k ι) : (intForm a).IsAlt := by
  intro x
  obtain ⟨ν, hν⟩ := QuotientAddGroup.mk_surjective (a.selfInt (intVector w ι x))
  have h : a.pairing (intVector w ι x) (intVector w ι x) = 0 := by
    rw [a.pairing_self, ← hν]
    change ν + sign k • star ν = 0
    rw [star_eq_self_of_subsingleton, sign_of_odd hk, neg_one_zsmul, add_neg_cancel]
  rw [intForm_apply, h, map_zero]

def intRefinement (hk : Odd k) (a : HermitianForm w k ι) : IntegralRefinement (intForm a) where
  toFun x := quadraticReduction (w := w) hk (a.selfInt (intVector w ι x))
  isAlt := intForm_isAlt hk a
  map_add x y := by
    rw [map_add, a.selfInt_add, map_add, map_add]
    rfl

theorem exists_symplecticBasis_intForm (hk : Odd k) {a : HermitianForm w k ι}
    (ha : a.IsNonsingular) : ∃ n, Nonempty (SymplecticBasis (intForm a) (Fin n)) :=
  exists_symplecticBasis _ (intForm_isAlt hk a) (intForm_bijective ha)

def arfInvariant (hk : Odd k) (a : HermitianForm w k ι) (ha : a.IsNonsingular) : ZMod 2 :=
  (Classical.choice (exists_symplecticBasis_intForm hk ha).choose_spec).arf (intRefinement hk a)

theorem arfInvariant_eq (hk : Odd k) {a : HermitianForm w k ι} (ha : a.IsNonsingular)
    {μ : Type*} [Fintype μ] [DecidableEq μ] (b : SymplecticBasis (intForm a) μ) :
    arfInvariant hk a ha = b.arf (intRefinement hk a) :=
  SymplecticBasis.arf_eq _ _ _

theorem arfInvariant_of_isIsometric (hk : Odd k) {a : HermitianForm w k ι}
    {a' : HermitianForm w k κ} (h : a.IsIsometric a') (ha : a.IsNonsingular)
    (ha' : a'.IsNonsingular) : arfInvariant hk a ha = arfInvariant hk a' ha' := by
  obtain ⟨E, hform, hself⟩ := exists_linearEquiv_of_isIsometric h
  obtain ⟨n, ⟨b⟩⟩ := exists_symplecticBasis_intForm hk ha'
  rw [arfInvariant_eq hk ha' b, arfInvariant_eq hk ha (b.comap E hform)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hq (z : κ → ℤ) : (intRefinement hk a).toFun (E.symm z) = (intRefinement hk a').toFun z := by
    change quadraticReduction (w := w) hk (a.selfInt (intVector w ι (E.symm z))) =
      quadraticReduction (w := w) hk (a'.selfInt (intVector w κ z))
    rw [hself, E.apply_symm_apply]
  change (intRefinement hk a).toFun (E.symm (b.lam i)) *
    (intRefinement hk a).toFun (E.symm (b.mu i)) = _
  rw [hq, hq]

theorem arfInvariant_sum (hk : Odd k) {a : HermitianForm w k ι} {b : HermitianForm w k κ}
    (ha : a.IsNonsingular) (hb : b.IsNonsingular) :
    arfInvariant hk (a.sum b) (ha.sum hb) = arfInvariant hk a ha + arfInvariant hk b hb := by
  obtain ⟨n, ⟨c⟩⟩ := exists_symplecticBasis_intForm hk ha
  obtain ⟨m, ⟨d⟩⟩ := exists_symplecticBasis_intForm hk hb
  have zl (z : ι → ℤ) : intForm a 0 z = 0 ∧ intForm a z 0 = 0 := ⟨by simp, by simp⟩
  have zr (z : κ → ℤ) : intForm b 0 z = 0 ∧ intForm b z 0 = 0 := ⟨by simp, by simp⟩
  let g : SymplecticBasis (intForm (a.sum b)) (Fin n ⊕ Fin m) :=
    { lam := Sum.elim (fun i => elimLeft ι κ (c.lam i)) fun j => elimRight ι κ (d.lam j)
      mu := Sum.elim (fun i => elimLeft ι κ (c.mu i)) fun j => elimRight ι κ (d.mu j)
      lam_lam := by
        rintro (i | i) (j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
          dsimp only [elimLeft, elimRight, LinearMap.coe_mk, AddHom.coe_mk] <;>
          rw [intForm_sum] <;> simp [c.lam_lam, d.lam_lam]
      lam_mu := by
        rintro (i | i) (j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
          dsimp only [elimLeft, elimRight, LinearMap.coe_mk, AddHom.coe_mk] <;>
          rw [intForm_sum] <;> simp [c.lam_mu, d.lam_mu]
      mu_mu := by
        rintro (i | i) (j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
          dsimp only [elimLeft, elimRight, LinearMap.coe_mk, AddHom.coe_mk] <;>
          rw [intForm_sum] <;> simp [c.mu_mu, d.mu_mu]
      span_eq_top := by
        set S := Submodule.span ℤ (Set.range (Sum.elim (fun i => elimLeft ι κ (c.lam i))
            fun j => elimRight ι κ (d.lam j)) ∪
          Set.range (Sum.elim (fun i => elimLeft ι κ (c.mu i)) fun j => elimRight ι κ (d.mu j)))
          with hS
        have hl : (⊤ : Submodule ℤ (ι → ℤ)).map (elimLeft ι κ) ≤ S := by
          rw [← c.span_eq_top, Submodule.map_span_le]
          rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
          · exact Submodule.subset_span (Or.inl ⟨Sum.inl i, rfl⟩)
          · exact Submodule.subset_span (Or.inr ⟨Sum.inl i, rfl⟩)
        have hr : (⊤ : Submodule ℤ (κ → ℤ)).map (elimRight ι κ) ≤ S := by
          rw [← d.span_eq_top, Submodule.map_span_le]
          rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
          · exact Submodule.subset_span (Or.inl ⟨Sum.inr i, rfl⟩)
          · exact Submodule.subset_span (Or.inr ⟨Sum.inr i, rfl⟩)
        refine eq_top_iff.2 fun z _ => ?_
        have hz : z = elimLeft ι κ (z ∘ Sum.inl) + elimRight ι κ (z ∘ Sum.inr) := by
          ext (i | i) <;> simp [elimLeft, elimRight]
        rw [hz]
        exact add_mem (hl ⟨_, trivial, rfl⟩) (hr ⟨_, trivial, rfl⟩) }
  have qsum (x : ι → ℤ) (y : κ → ℤ) : (intRefinement hk (a.sum b)).toFun (Sum.elim x y) =
      (intRefinement hk a).toFun x + (intRefinement hk b).toFun y := by
    change quadraticReduction (w := w) hk ((a.sum b).selfInt (intVector w (ι ⊕ κ) (Sum.elim x y))) =
      quadraticReduction (w := w) hk (a.selfInt (intVector w ι x)) +
        quadraticReduction (w := w) hk (b.selfInt (intVector w κ y))
    rw [← map_add, intVector_elim]
    rfl
  have q0 : (intRefinement hk a).toFun 0 = 0 ∧ (intRefinement hk b).toFun 0 = 0 :=
    ⟨(intRefinement hk a).map_zero, (intRefinement hk b).map_zero⟩
  rw [arfInvariant_eq hk (ha.sum hb) g, arfInvariant_eq hk ha c, arfInvariant_eq hk hb d,
    SymplecticBasis.arf, SymplecticBasis.arf, SymplecticBasis.arf, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · change (intRefinement hk (a.sum b)).toFun (Sum.elim (c.lam i) 0) *
      (intRefinement hk (a.sum b)).toFun (Sum.elim (c.mu i) 0) = _
    rw [qsum, qsum, q0.2, add_zero, add_zero]
  · change (intRefinement hk (a.sum b)).toFun (Sum.elim 0 (d.lam i)) *
      (intRefinement hk (a.sum b)).toFun (Sum.elim 0 (d.mu i)) = _
    rw [qsum, qsum, q0.1, zero_add, zero_add]

theorem exists_isIsometric_hyperbolic_of_arfInvariant_eq_zero (hk : Odd k) {n : ℕ}
    {a : HermitianForm w k (Fin n)} (ha : a.IsNonsingular) (h : arfInvariant hk a ha = 0) :
    ∃ r, a.IsIsometric (HermitianForm.hyperbolic w k r) := by
  obtain ⟨m, ⟨b⟩⟩ := exists_symplecticBasis_intForm hk ha
  rw [arfInvariant_eq hk ha b] at h
  obtain ⟨c, hc⟩ := exists_symplecticBasis_of_arf_eq_zero b _ h
  have pair (s t : ℤ) (i j : Fin m) : intForm a (s • c.lam i) (t • c.lam j) = 0 := by
    rw [map_zsmul, map_zsmul, LinearMap.smul_apply, c.lam_lam, smul_zero, smul_zero]
  have q (x : Fin m → ℤ) : (intRefinement hk a).toFun (∑ i, x i • c.lam i) = 0 := by
    have hsm (t : ℤ) (i : Fin m) : (intRefinement hk a).toFun (t • c.lam i) = 0 := by
      have add (p r : ℤ) : (intRefinement hk a).toFun ((p + r) • c.lam i) =
          (intRefinement hk a).toFun (p • c.lam i) +
            (intRefinement hk a).toFun (r • c.lam i) := by
        rw [add_smul, (intRefinement hk a).map_add, pair, Int.cast_zero, add_zero]
      induction t using Int.induction_on with
      | zero => rw [zero_smul, (intRefinement hk a).map_zero]
      | succ t ih => rw [add, ih, one_smul, hc, add_zero]
      | pred t ih =>
        have h := add (-t - 1) 1
        rw [sub_add_cancel, ih, one_smul, hc, add_zero] at h
        exact h.symm
    have hsum (s : Finset (Fin m)) : (intRefinement hk a).toFun (∑ i ∈ s, x i • c.lam i) = 0 := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, (intRefinement hk a).map_zero]
      | insert i s hi ih =>
        have h : intForm a (x i • c.lam i) (∑ j ∈ s, x j • c.lam j) = 0 := by
          rw [map_sum]
          exact Finset.sum_eq_zero fun j _ => pair _ _ _ _
        rw [Finset.sum_insert hi, (intRefinement hk a).map_add, hsm, ih, h, Int.cast_zero,
          add_zero, add_zero]
    exact hsum _
  refine exists_isIsometric_hyperbolic_of_basis a c.basis (fun i j => ?_) (fun i j => ?_)
    fun x => ?_
  · rw [c.basis_inl, c.basis_inl, c.lam_lam]
  · rw [c.basis_inl, c.basis_inr, c.lam_mu]
  · simp only [c.basis_inl]
    refine quadraticReduction_injective hk ?_
    rw [map_zero]
    exact q x

theorem arfInvariant_hyperbolic (hk : Odd k) (r : ℕ) :
    arfInvariant hk (HermitianForm.hyperbolic w k r) (isNonsingular_hyperbolic r) = 0 := by
  have single (s : Fin r ⊕ Fin r) : intVector w (Fin r ⊕ Fin r) (Pi.single s 1) =
      Pi.single s 1 := by
    refine funext fun t => ?_
    change (ρ).symm ((Pi.single s 1 : Fin r ⊕ Fin r → ℤ) t) =
      (Pi.single s 1 : Fin r ⊕ Fin r → Λ) t
    simp [Pi.single_apply, apply_ite (trivialRingEquiv w).symm]
  have entry (s t : Fin r ⊕ Fin r) : intForm (HermitianForm.hyperbolic w k r) (Pi.single s 1)
      (Pi.single t 1) = ρ (fromBlocks 0 1 (sign k • 1) 0 s t) := by
    rw [intForm_eq_dotProduct]
    have hg : (HermitianForm.hyperbolic w k r).gram = fromBlocks 0 1 (sign k • 1) 0 := by
      refine Matrix.ext fun i j => ?_
      change star (Pi.single i 1) ⬝ᵥ (fromBlocks 0 1 0 0 + sign k • (fromBlocks 0 1 0 0)ᴴ) *ᵥ
        Pi.single j 1 = (fromBlocks 0 1 (sign k • 1) 0 :
          Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) Λ) i j
      rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct, col_apply,
        fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add]
      simp
    rw [hg, mulVec_single_one, single_one_dotProduct]
    rfl
  let b : SymplecticBasis (intForm (HermitianForm.hyperbolic w k r)) (Fin r) :=
    { lam := fun i => Pi.single (Sum.inl i) 1
      mu := fun i => Pi.single (Sum.inr i) 1
      lam_lam := fun i j => by simp [entry]
      lam_mu := fun i j => by simp [entry, one_apply, apply_ite (trivialRingEquiv w)]
      mu_mu := fun i j => by simp [entry]
      span_eq_top := by
        have h : Set.range (fun i : Fin r => (Pi.single (Sum.inl i) 1 : Fin r ⊕ Fin r → ℤ)) ∪
            Set.range (fun i : Fin r => (Pi.single (Sum.inr i) 1 : Fin r ⊕ Fin r → ℤ)) =
              Set.range (Pi.basisFun ℤ (Fin r ⊕ Fin r)) := by
          have e : ⇑(Pi.basisFun ℤ (Fin r ⊕ Fin r)) = fun s => Pi.single s 1 :=
            funext fun s => Pi.basisFun_apply _ _ _
          rw [e]
          exact (Set.Sum.elim_range (α := Fin r) (β := Fin r) _ _).symm.trans
            (congrArg Set.range (Sum.elim_comp_inl_inr fun s => (Pi.single s 1 :
              Fin r ⊕ Fin r → ℤ)))
        rw [h, Basis.span_eq] }
  rw [arfInvariant_eq hk _ b]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : (intRefinement hk (HermitianForm.hyperbolic w k r)).toFun (b.lam i) = 0 := by
    change quadraticReduction (w := w) hk ((HermitianForm.hyperbolic w k r).selfInt
      (intVector w _ (Pi.single (Sum.inl i) 1))) = 0
    rw [single]
    have h : (HermitianForm.hyperbolic w k r).selfInt (Pi.single (Sum.inl i) 1) = 0 := by
      change QuadraticQuotient.mk (star (Pi.single (Sum.inl i) 1) ⬝ᵥ fromBlocks 0 1 0 0 *ᵥ
        Pi.single (Sum.inl i) 1) = 0
      rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct, col_apply,
        fromBlocks_apply₁₁, Matrix.zero_apply, map_zero]
    rw [h, map_zero]
  rw [h, zero_mul]

def rankTwoForm (w : π →* ℤˣ) (k : ℕ) : HermitianForm w k (Fin 1 ⊕ Fin 1) :=
  HermitianForm.ofMatrix k (fromBlocks 1 1 0 1)

omit [Subsingleton π] in
theorem isNonsingular_rankTwoForm (hk : Odd k) : (rankTwoForm w k).IsNonsingular := by
  have h : (rankTwoForm w k).gram = (sigmaGL w k 1).val := by
    refine Matrix.ext fun i j => ?_
    change star (Pi.single i 1) ⬝ᵥ (fromBlocks 1 1 0 1 + sign k • (fromBlocks 1 1 0 1)ᴴ) *ᵥ
      Pi.single j 1 = (fromBlocks 0 1 (sign k • 1) 0 :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) Λ) i j
    rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct, col_apply,
      fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add, sign_of_odd hk]
    simp
  exact ⟨sigmaGL w k 1, (sigmaGL_mem_SU w k 1).2, h.symm⟩

theorem arfInvariant_rankTwoForm (hk : Odd k) :
    arfInvariant hk (rankTwoForm w k) (isNonsingular_rankTwoForm hk) = 1 := by
  have single (s : Fin 1 ⊕ Fin 1) : intVector w (Fin 1 ⊕ Fin 1) (Pi.single s 1) =
      Pi.single s 1 := by
    refine funext fun t => ?_
    change (ρ).symm ((Pi.single s 1 : Fin 1 ⊕ Fin 1 → ℤ) t) =
      (Pi.single s 1 : Fin 1 ⊕ Fin 1 → Λ) t
    simp [Pi.single_apply, apply_ite (trivialRingEquiv w).symm]
  have entry (s t : Fin 1 ⊕ Fin 1) : intForm (rankTwoForm w k) (Pi.single s 1)
      (Pi.single t 1) = ρ (fromBlocks 0 1 (sign k • 1) 0 s t) := by
    rw [intForm_eq_dotProduct]
    have hg : (rankTwoForm w k).gram = fromBlocks 0 1 (sign k • 1) 0 := by
      refine Matrix.ext fun i j => ?_
      change star (Pi.single i 1) ⬝ᵥ (fromBlocks 1 1 0 1 + sign k • (fromBlocks 1 1 0 1)ᴴ) *ᵥ
        Pi.single j 1 = (fromBlocks 0 1 (sign k • 1) 0 :
          Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) Λ) i j
      rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct, col_apply,
        fromBlocks_conjTranspose, fromBlocks_smul, fromBlocks_add, sign_of_odd hk]
      simp
    rw [hg, mulVec_single_one, single_one_dotProduct]
    rfl
  let b : SymplecticBasis (intForm (rankTwoForm w k)) (Fin 1) :=
    { lam := fun i => Pi.single (Sum.inl i) 1
      mu := fun i => Pi.single (Sum.inr i) 1
      lam_lam := fun i j => by simp [entry]
      lam_mu := fun i j => by simp [entry, one_apply, apply_ite (trivialRingEquiv w)]
      mu_mu := fun i j => by simp [entry]
      span_eq_top := by
        have h : Set.range (fun i : Fin 1 => (Pi.single (Sum.inl i) 1 : Fin 1 ⊕ Fin 1 → ℤ)) ∪
            Set.range (fun i : Fin 1 => (Pi.single (Sum.inr i) 1 : Fin 1 ⊕ Fin 1 → ℤ)) =
              Set.range (Pi.basisFun ℤ (Fin 1 ⊕ Fin 1)) := by
          have e : ⇑(Pi.basisFun ℤ (Fin 1 ⊕ Fin 1)) = fun s => Pi.single s 1 :=
            funext fun s => Pi.basisFun_apply _ _ _
          rw [e]
          exact (Set.Sum.elim_range (α := Fin 1) (β := Fin 1) _ _).symm.trans
            (congrArg Set.range (Sum.elim_comp_inl_inr fun s => (Pi.single s 1 :
              Fin 1 ⊕ Fin 1 → ℤ)))
        rw [h, Basis.span_eq] }
  have q (s : Fin 1 ⊕ Fin 1) (hs : (fromBlocks 1 1 0 1 :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) Λ) s s = 1) :
      (intRefinement hk (rankTwoForm w k)).toFun (Pi.single s 1) = 1 := by
    change quadraticReduction (w := w) hk ((rankTwoForm w k).selfInt (intVector w _ (Pi.single s
      1))) = 1
    rw [single]
    have h : (rankTwoForm w k).selfInt (Pi.single s 1) = QuadraticQuotient.mk 1 := by
      change QuadraticQuotient.mk (star (Pi.single s 1) ⬝ᵥ fromBlocks 1 1 0 1 *ᵥ
        Pi.single s 1) = _
      rw [mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct, col_apply, hs]
    rw [h]
    change ((ρ 1 : ℤ) : ZMod 2) = 1
    rw [map_one, Int.cast_one]
  rw [arfInvariant_eq hk _ b, SymplecticBasis.arf, Fin.sum_univ_one]
  change (intRefinement hk (rankTwoForm w k)).toFun (Pi.single (Sum.inl 0) 1) *
    (intRefinement hk (rankTwoForm w k)).toFun (Pi.single (Sum.inr 0) 1) = 1
  rw [q _ (by simp), q _ (by simp), mul_one]

def SimpleHermitianForm.arf (hk : Odd k) (a : SimpleHermitianForm w k) : ZMod 2 :=
  arfInvariant hk a.form a.isNonsingular

theorem SimpleHermitianForm.arf_congr (hk : Odd k) {a b : SimpleHermitianForm w k}
    (h : IsStablyIsometric a b) : a.arf hk = b.arf hk := by
  obtain ⟨r, s, h⟩ := h
  have := arfInvariant_of_isIsometric hk h
    (a.isNonsingular.sum (isNonsingular_hyperbolic r))
    (b.isNonsingular.sum (isNonsingular_hyperbolic s))
  rw [arfInvariant_sum hk a.isNonsingular (isNonsingular_hyperbolic r),
    arfInvariant_sum hk b.isNonsingular (isNonsingular_hyperbolic s), arfInvariant_hyperbolic,
    arfInvariant_hyperbolic, add_zero, add_zero] at this
  exact this

def EvenLGroup.arf (hk : Odd k) : EvenLGroup w k →+ ZMod 2 :=
  AddMonoidHom.mk' (Quot.lift (SimpleHermitianForm.arf hk) fun _ _ h =>
    SimpleHermitianForm.arf_congr hk h) fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    change arfInvariant hk (a.add b).form (a.add b).isNonsingular = _
    rw [← arfInvariant_of_isIsometric hk (SimpleHermitianForm.isIsometric_add a b)
      (a.isNonsingular.sum b.isNonsingular) (a.add b).isNonsingular]
    exact arfInvariant_sum hk _ _

theorem EvenLGroup.arf_bijective (hk : Odd k) :
    Function.Bijective (EvenLGroup.arf (w := w) hk) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    induction x using Quot.ind with | _ a =>
    obtain ⟨r, h⟩ := exists_isIsometric_hyperbolic_of_arfInvariant_eq_zero hk a.isNonsingular hx
    refine EvenLGroup.mk_eq_mk ⟨0, r, ?_⟩
    have : IsEmpty (Fin (SimpleHermitianForm.zero (w := w) (k := k)).rank) :=
      inferInstanceAs (IsEmpty (Fin 0))
    exact ((HermitianForm.isIsometric_sum_of_isEmpty a.form
      (HermitianForm.hyperbolic w k 0)).symm.trans h).trans
        ((HermitianForm.isIsometric_sum_of_isEmpty _ SimpleHermitianForm.zero.form).trans
          (HermitianForm.isIsometric_sum_comm _ _))
  · intro t
    have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases two t with rfl | rfl
    · exact ⟨0, map_zero _⟩
    let a : SimpleHermitianForm w k :=
      ⟨1 + 1, (rankTwoForm w k).reindex finSumFinEquiv,
        (isNonsingular_rankTwoForm hk).reindex _⟩
    refine ⟨EvenLGroup.mk a, ?_⟩
    change arfInvariant hk a.form a.isNonsingular = 1
    rw [← arfInvariant_of_isIsometric hk
      ((rankTwoForm w k).isIsometric_reindex finSumFinEquiv) (isNonsingular_rankTwoForm hk)
      a.isNonsingular]
    exact arfInvariant_rankTwoForm hk

theorem EvenLGroup.exists_addEquiv_zmod_two (hk : Odd k) :
    ∃ e : EvenLGroup w k ≃+ ZMod 2, ∀ a : SimpleHermitianForm w k,
      e (EvenLGroup.mk a) = a.arf hk :=
  ⟨AddEquiv.ofBijective (EvenLGroup.arf hk) (EvenLGroup.arf_bijective hk), fun _ => rfl⟩

end Novikov.Wall
