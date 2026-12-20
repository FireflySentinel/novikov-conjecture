module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace Novikov.PontryaginNumbers

open Finset MvPolynomial Function
open scoped Classical

noncomputable section

section MonomialSpan

variable {A : Type*} [CommRing A] [Algebra ℚ A] (q : ℕ → A)

def monomialSpan (a : ℕ) : Submodule ℚ A :=
  Submodule.span ℚ (Set.range fun K : Nat.Partition a => (K.parts.map q).prod)

theorem one_mem_monomialSpan : (1 : A) ∈ monomialSpan q 0 :=
  Submodule.subset_span ⟨⟨0,fun h => absurd h (Multiset.notMem_zero _),Multiset.sum_zero⟩,
    by simp⟩

theorem variable_mem_monomialSpan (m : ℕ) (hm : 0 < m) : q m ∈ monomialSpan q m :=
  Submodule.subset_span ⟨⟨{m},fun h => (Multiset.mem_singleton.mp h).symm ▸ hm,
    Multiset.sum_singleton m⟩,by simp⟩

theorem mul_mem_monomialSpan {a b : ℕ} {f g : A} (hf : f ∈ monomialSpan q a)
    (hg : g ∈ monomialSpan q b) : f*g ∈ monomialSpan q (a+b) := by
  have h : monomialSpan q a * monomialSpan q b ≤ monomialSpan q (a+b) := by
    rw [monomialSpan,monomialSpan,Submodule.span_mul_span,Submodule.span_le]
    rintro _ ⟨_,⟨K,rfl⟩,_,⟨L,rfl⟩,rfl⟩
    refine Submodule.subset_span ⟨⟨K.parts+L.parts,fun h => ?_,?_⟩,?_⟩
    · exact (Multiset.mem_add.mp h).elim K.parts_pos L.parts_pos
    · rw [Multiset.sum_add,K.parts_sum,L.parts_sum]
    · dsimp only
      rw [Multiset.map_add,Multiset.prod_add]
  exact h (Submodule.mul_mem_mul hf hg)

def inverseClass (k : ℕ) : A :=
  match k with
  | 0 => 1
  | k+1 => -∑ m : Fin (k+1), q (m+1) * inverseClass (k-m)
termination_by k

def powerClass (k : ℕ) : A :=
  (-1)^(k+1) * k * inverseClass q k -
    ∑ a ∈ ({a ∈ antidiagonal k | 0 < a.1 ∧ a.1 < k}).attach,
      (-1)^a.val.1 * inverseClass q a.val.1 * powerClass a.val.2
termination_by k
decreasing_by
  obtain ⟨h1,h2⟩ := mem_filter.mp a.property
  have h3 := mem_antidiagonal.mp h1
  omega

omit [Algebra ℚ A] in
theorem powerClass_eq (k : ℕ) : powerClass q k = (-1)^(k+1) * k * inverseClass q k -
    ∑ a ∈ antidiagonal k with 0 < a.1 ∧ a.1 < k,
      (-1)^a.1 * inverseClass q a.1 * powerClass q a.2 := by
  rw [powerClass]
  exact congrArg _ (sum_attach _ fun a : ℕ × ℕ => (-1)^a.1 * inverseClass q a.1 * powerClass q a.2)

theorem map_inverseClass {B : Type*} [CommRing B] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (k : ℕ) :
    f (inverseClass q k) = inverseClass (fun m => f (q m)) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [inverseClass,inverseClass,map_one]
    · rw [inverseClass,inverseClass,map_neg,map_sum]
      refine congrArg _ (sum_congr rfl fun m _ => ?_)
      rw [map_mul,ih _ (by omega)]

theorem map_powerClass {B : Type*} [CommRing B] [Algebra ℚ B] (f : A →ₐ[ℚ] B) (k : ℕ) :
    f (powerClass q k) = powerClass (fun m => f (q m)) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [powerClass_eq,powerClass_eq,map_sub,map_sum]
    refine congrArg₂ _ ?_ (sum_congr rfl fun a ha => ?_)
    · rw [map_mul,map_mul,map_pow,map_neg,map_one,map_natCast,map_inverseClass]
    · obtain ⟨h1,h2,h3⟩ := mem_filter.mp ha
      have h4 := mem_antidiagonal.mp h1
      rw [map_mul,map_mul,map_pow,map_neg,map_one,map_inverseClass,ih a.2 (by omega)]

theorem inverseClass_mem_monomialSpan (k : ℕ) : inverseClass q k ∈ monomialSpan q k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [inverseClass]
      exact one_mem_monomialSpan q
    · rw [inverseClass]
      refine neg_mem (sum_mem fun m _ => ?_)
      have h := m.isLt
      have e : m.val+1+(k-m.val) = k+1 := by omega
      have h2 := mul_mem_monomialSpan q (variable_mem_monomialSpan q (m.val+1) m.val.succ_pos)
        (ih (k-m.val) (by omega))
      rwa [e] at h2

theorem powerClass_mem_monomialSpan (k : ℕ) (hk : 0 < k) : powerClass q k ∈ monomialSpan q k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [powerClass_eq]
    refine sub_mem ?_ (sum_mem fun a ha => ?_)
    · have e : (-1)^(k+1) * (k : A) * inverseClass q k =
          ((-1 : ℚ)^(k+1) * (k : ℚ)) • inverseClass q k := by
        rw [Algebra.smul_def,map_mul,map_pow,map_neg,map_one,map_natCast]
      rw [e]
      exact Submodule.smul_mem _ _ (inverseClass_mem_monomialSpan q k)
    · obtain ⟨h1,h2,h3⟩ := mem_filter.mp ha
      have h4 := mem_antidiagonal.mp h1
      have e : (-1)^a.1 * inverseClass q a.1 * powerClass q a.2 =
          (-1 : ℚ)^a.1 • (inverseClass q a.1 * powerClass q a.2) := by
        rw [Algebra.smul_def,map_pow,map_neg,map_one,mul_assoc]
      rw [e]
      refine Submodule.smul_mem _ _ ?_
      exact h4 ▸ mul_mem_monomialSpan q (inverseClass_mem_monomialSpan q a.1)
        (ih a.2 (by omega) (by omega))

theorem prod_powerClass_mem_monomialSpan (s : Multiset ℕ) (hs : ∀ k ∈ s, 0 < k) :
    (s.map (powerClass q)).prod ∈ monomialSpan q s.sum := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,Multiset.sum_zero]
    exact one_mem_monomialSpan q
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    exact mul_mem_monomialSpan q
      (powerClass_mem_monomialSpan q a (hs a (Multiset.mem_cons_self a s)))
      (ih fun k hk => hs k (Multiset.mem_cons_of_mem hk))

variable {σ : Type*} [Fintype σ] (x : σ → A)
  (hq : ∀ k, aeval x (esymm σ ℚ (k+1)) +
    ∑ m ∈ range (k+1), q (m+1) * aeval x (esymm σ ℚ (k-m)) = 0)

include hq in
theorem aeval_esymm_eq_inverseClass (k : ℕ) : aeval x (esymm σ ℚ k) = inverseClass q k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [esymm_zero,map_one,inverseClass]
    · rw [eq_neg_of_add_eq_zero_left (hq k),inverseClass,
        Fin.sum_univ_eq_sum_range fun m => q (m+1) * inverseClass q (k-m)]
      refine congrArg _ (sum_congr rfl fun m _ => ?_)
      rw [ih (k-m) (by omega)]

include hq in
theorem aeval_psum_eq_powerClass (k : ℕ) (hk : 0 < k) :
    aeval x (psum σ ℚ k) = powerClass q k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [psum_eq_mul_esymm_sub_sum σ ℚ k hk,powerClass_eq,map_sub,map_sum]
    refine congrArg₂ _ ?_ (sum_congr (filter_congr fun _ _ => Iff.rfl) fun a ha => ?_)
    · rw [map_mul,map_mul,map_pow,map_neg,map_one,map_natCast,
        aeval_esymm_eq_inverseClass q x hq]
    · obtain ⟨h1,h2,h3⟩ := mem_filter.mp ha
      have h4 := mem_antidiagonal.mp h1
      rw [map_mul,map_mul,map_pow,map_neg,map_one,aeval_esymm_eq_inverseClass q x hq,
        ih a.2 (by omega) (by omega)]

end MonomialSpan

theorem coeff_prod_one_add {A σ : Type*} [CommRing A] [Algebra ℚ A] [Fintype σ] (x : σ → A)
    (k : ℕ) : (∏ r, (1 + Polynomial.C (x r) * Polynomial.X)).coeff k = aeval x (esymm σ ℚ k) := by
  classical
  rw [prod_one_add,Polynomial.finsetSum_coeff,esymm,map_sum,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl (fun t _ => ?_)
  rw [prod_mul_distrib,← map_prod,prod_const,Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm,map_prod,aeval_X]

section Matrix

variable {i : ℕ}

abbrev Root (I : Nat.Partition i) := Σ j : I.parts, Fin (2*(j : ℕ)+1)

def refinementNumber (J I : Nat.Partition i) : ℚ :=
  ∑ φ : J.parts → I.parts,
    if ∀ j, ∑ t with φ t = j, (t : ℕ) = (j : ℕ) then ∏ t, ((2*(φ t : ℕ)+1 : ℕ) : ℚ) else 0

theorem refinementNumber_self_pos (I : Nat.Partition i) : 0 < refinementNumber I I := by
  refine sum_pos' (fun φ _ => ?_) ⟨id,mem_univ _,?_⟩
  · split_ifs
    · exact prod_nonneg fun _ _ => Nat.cast_nonneg _
    · exact le_rfl
  · rw [ite_eq_left]
    · exact prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.succ_pos _)
    · intro j
      have e : univ.filter (fun t : I.parts => id t = j) = {j} := by
        ext t
        rw [mem_filter,mem_singleton]
        exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩
      rw [e,sum_singleton]

theorem eq_or_card_lt_of_refinementNumber_ne_zero (J I : Nat.Partition i)
    (h : refinementNumber J I ≠ 0) : J = I ∨ I.parts.card < J.parts.card := by
  obtain ⟨φ,_,hφ⟩ := exists_ne_zero_of_sum_ne_zero h
  have hf : ∀ j, ∑ t with φ t = j, (t : ℕ) = (j : ℕ) := by
    by_contra hc
    exact hφ (ite_eq_right hc)
  have hs : Surjective φ := by
    intro j
    have hj : 0 < (j : ℕ) := I.parts_pos Multiset.coe_mem
    obtain ⟨t,ht,_⟩ := exists_ne_zero_of_sum_ne_zero ((hf j).trans_ne hj.ne')
    exact ⟨t,(mem_filter.mp ht).2⟩
  have hc := Fintype.card_le_of_surjective φ hs
  rw [Multiset.card_coe,Multiset.card_coe] at hc
  rcases hc.lt_or_eq with hlt | he
  · exact Or.inr hlt
  refine Or.inl (Nat.Partition.ext ?_)
  have hb : Bijective φ := (Fintype.bijective_iff_surjective_and_card φ).mpr
    ⟨hs,by rw [Multiset.card_coe,Multiset.card_coe,he]⟩
  have hv : ∀ t, ((φ t : ℕ)) = (t : ℕ) := by
    intro t
    have e : univ.filter (fun u => φ u = φ t) = {t} := by
      ext u
      rw [mem_filter,mem_singleton]
      exact ⟨fun h => hb.1 h.2,fun h => ⟨mem_univ _,congrArg φ h⟩⟩
    have h1 := hf (φ t)
    rw [e,sum_singleton] at h1
    exact h1.symm
  have hu : (univ : Finset J.parts).val.map φ = (univ : Finset I.parts).val := by
    have h1 := congrArg Finset.val (map_univ_equiv (Equiv.ofBijective φ hb))
    exact h1
  calc J.parts = (univ : Finset J.parts).val.map (fun t : J.parts => (t : ℕ)) :=
        (Multiset.map_univ_coe J.parts).symm
    _ = ((univ : Finset J.parts).val.map φ).map (fun j : I.parts => (j : ℕ)) := by
        rw [Multiset.map_map]
        exact Multiset.map_congr rfl fun t _ => (hv t).symm
    _ = I.parts := by rw [hu,Multiset.map_univ_coe]

theorem eq_zero_of_refinementNumber (c : Nat.Partition i → ℚ)
    (h : ∀ I, ∑ J, c J * refinementNumber J I = 0) : c = 0 := by
  by_contra hc
  obtain ⟨K,hK⟩ := ne_iff.mp hc
  obtain ⟨I,hI,hmax⟩ := exists_max_image (univ.filter fun J => c J ≠ 0) (fun J => J.parts.card)
    ⟨K,mem_filter.mpr ⟨mem_univ _,hK⟩⟩
  have hcI := (mem_filter.mp hI).2
  have h1 := h I
  rw [sum_eq_single I] at h1
  · exact (mul_eq_zero.mp h1).elim hcI (refinementNumber_self_pos I).ne'
  · intro J _ hJ
    by_contra hne
    obtain ⟨hcJ,hr⟩ := mul_ne_zero_iff.mp hne
    rcases eq_or_card_lt_of_refinementNumber_ne_zero J I hr with e | hlt
    · exact hJ e
    · exact absurd (hmax J (mem_filter.mpr ⟨mem_univ _,hcJ⟩)) (not_le.mpr hlt)
  · exact fun h => absurd (mem_univ _) h

variable {A : Nat.Partition i → Type*} [∀ I, CommRing (A I)] [∀ I, Algebra ℚ (A I)]
  (y : ∀ I : Nat.Partition i, I.parts → A I) (ev : ∀ I, A I →ₗ[ℚ] ℚ)
  (hev : ∀ (I : Nat.Partition i) (d : I.parts → ℕ), ∑ j, d j = i →
    ev I (∏ j, y I j ^ d j) = if ∀ j, d j = (j : ℕ) then 1 else 0)

include hev in
theorem eval_prod_psum (J I : Nat.Partition i) :
    ev I ((J.parts.map fun k => aeval (fun r : Root I => y I r.1) (psum (Root I) ℚ k)).prod) =
      refinementNumber J I := by
  have hp : ∀ k, aeval (fun r : Root I => y I r.1) (psum (Root I) ℚ k) =
      ∑ j : I.parts, ((2*(j : ℕ)+1 : ℕ) : ℚ) • y I j ^ k := by
    intro k
    rw [psum,map_sum]
    simp only [map_pow,aeval_X]
    rw [Fintype.sum_sigma]
    refine sum_congr rfl (fun j _ => ?_)
    change ∑ _r : Fin (2*(j : ℕ)+1), y I j ^ k = _
    rw [sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  have hprod : (J.parts.map fun k => aeval (fun r : Root I => y I r.1) (psum (Root I) ℚ k)).prod =
      ∏ t : J.parts, ∑ j : I.parts, ((2*(j : ℕ)+1 : ℕ) : ℚ) • y I j ^ (t : ℕ) := by
    rw [prod_eq_multiset_prod,← Multiset.map_univ J.parts
      (fun k => aeval (fun r : Root I => y I r.1) (psum (Root I) ℚ k))]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun t _ => hp _)
  rw [hprod,Fintype.prod_sum,map_sum,refinementNumber]
  refine sum_congr rfl (fun φ _ => ?_)
  have hm : ∏ t : J.parts, y I (φ t) ^ (t : ℕ) =
      ∏ j : I.parts, y I j ^ (∑ t with φ t = j, (t : ℕ)) := by
    rw [← prod_fiberwise univ φ]
    refine prod_congr rfl (fun j _ => ?_)
    rw [← prod_pow_eq_pow_sum]
    refine prod_congr rfl (fun t ht => ?_)
    rw [(mem_filter.mp ht).2]
  have hd : ∑ j : I.parts, ∑ t with φ t = j, (t : ℕ) = i := by
    rw [sum_fiberwise univ φ,sum_eq_multiset_sum,Multiset.map_univ_coe,J.parts_sum]
  rw [prod_smul,map_smul,hm,hev I _ hd,smul_eq_mul,mul_ite,mul_one,mul_zero]

variable (q : ∀ I : Nat.Partition i, ℕ → A I) (hq₀ : ∀ I, q I 0 = 1)
  (hq : ∀ (I : Nat.Partition i) (k : ℕ), ∑ a ∈ antidiagonal (k+1),
    q I a.1 * (∏ j, (1 + Polynomial.C (y I j) * Polynomial.X)^(2*(j : ℕ)+1)).coeff a.2 = 0)

include hev hq₀ hq in
theorem det_pontryaginNumber_ne_zero :
    (Matrix.of fun J I : Nat.Partition i => ev I ((J.parts.map (q I)).prod)).det ≠ 0 := by
  have hroot : ∀ I k, aeval (fun r : Root I => y I r.1) (esymm (Root I) ℚ (k+1)) +
      ∑ m ∈ range (k+1), q I (m+1) *
        aeval (fun r : Root I => y I r.1) (esymm (Root I) ℚ (k-m)) = 0 := by
    intro I k
    have e : ∀ b, (∏ j, (1 + Polynomial.C (y I j) * Polynomial.X)^(2*(j : ℕ)+1)).coeff b =
        aeval (fun r : Root I => y I r.1) (esymm (Root I) ℚ b) := by
      intro b
      rw [← coeff_prod_one_add,Fintype.prod_sigma]
      simp only [prod_const,card_univ,Fintype.card_fin]
    have h := hq I k
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',hq₀,one_mul,add_comm] at h
    simp only [e,Nat.sub_zero,Nat.succ_sub_succ_eq_sub] at h
    exact h
  have hC : ∀ J : Nat.Partition i, ∃ c : Nat.Partition i → ℚ, ∀ I,
      (J.parts.map fun k => aeval (fun r : Root I => y I r.1) (psum (Root I) ℚ k)).prod =
        ∑ K, c K • (K.parts.map (q I)).prod := by
    intro J
    let X : ℕ → MvPolynomial ℕ ℚ := fun m => if m = 0 then 1 else MvPolynomial.X m
    have h := prod_powerClass_mem_monomialSpan X J.parts fun k hk => J.parts_pos hk
    rw [J.parts_sum,monomialSpan,Submodule.mem_span_range_iff_exists_fun] at h
    obtain ⟨c,hc⟩ := h
    refine ⟨c,fun I => ?_⟩
    have hX : (fun m => aeval (q I) (X m)) = q I := by
      funext m
      by_cases hm : m = 0
      · simp only [X,hm,ite_true,map_one,hq₀]
      · simp only [X,hm,ite_false,aeval_X]
    have h := congrArg (aeval (q I)) hc
    rw [map_sum,map_multiset_prod,Multiset.map_map] at h
    have hr : (J.parts.map fun k => aeval (fun r : Root I => y I r.1) (psum (Root I) ℚ k)) =
        J.parts.map (aeval (q I) ∘ powerClass X) := by
      refine Multiset.map_congr rfl fun k hk => ?_
      rw [aeval_psum_eq_powerClass (q I) _ (hroot I) k (J.parts_pos hk),comp_apply,
        map_powerClass,hX]
    rw [hr,← h]
    refine sum_congr rfl fun K _ => ?_
    rw [map_smul,map_multiset_prod,Multiset.map_map]
    exact congrArg (fun t => c K • t) (congrArg Multiset.prod (Multiset.map_congr rfl fun k _ =>
      congrFun hX k))
  choose C hC using hC
  intro h0
  have hS : (Matrix.of fun J I : Nat.Partition i => refinementNumber J I) =
      (Matrix.of C) * Matrix.of fun K I : Nat.Partition i => ev I ((K.parts.map (q I)).prod) := by
    ext J I
    rw [Matrix.mul_apply,Matrix.of_apply,← eval_prod_psum y ev hev,hC J I,map_sum]
    exact sum_congr rfl fun K _ => map_smul _ _ _
  have hd : (Matrix.of fun J I : Nat.Partition i => refinementNumber J I).det = 0 := by
    rw [hS,Matrix.det_mul,h0,mul_zero]
  obtain ⟨v,hv,hmul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  exact hv (eq_zero_of_refinementNumber v fun I => congrFun hmul I)

end Matrix

theorem span_eq_top_of_det_ne_zero {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V]
    [Module ℚ V] (P : ι → Module.Dual ℚ V) (hP : Submodule.span ℚ (Set.range P) = ⊤) (z : ι → V)
    (h : (Matrix.of fun j k => P j (z k)).det ≠ 0) : Submodule.span ℚ (Set.range z) = ⊤ := by
  refine eq_top_iff.mpr (fun v _ => ?_)
  let N : Matrix ι ι ℚ := Matrix.of fun j k => P j (z k)
  let c := N⁻¹.mulVec fun j => P j v
  have hc : N.mulVec c = fun j => P j v := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec]
  have hw : v - ∑ k, c k • z k = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff ℚ _).mp (fun f => ?_)
    have hf : f ∈ Submodule.span ℚ (Set.range P) := hP ▸ Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j,rfl⟩ := hf
      rw [map_sub,map_sum,sub_eq_zero,← congrFun hc j]
      refine sum_congr rfl (fun k _ => ?_)
      rw [map_smul,smul_eq_mul,mul_comm]
      rfl
    | zero => rfl
    | add a b _ _ ha hb => rw [LinearMap.add_apply,ha,hb,add_zero]
    | smul r a _ ha => rw [LinearMap.smul_apply,ha,smul_zero]
  rw [sub_eq_zero.mp hw]
  exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)

theorem span_eq_top_of_pontryaginNumbers {i : ℕ} {A : Nat.Partition i → Type*}
    [∀ I, CommRing (A I)] [∀ I, Algebra ℚ (A I)] (y : ∀ I : Nat.Partition i, I.parts → A I)
    (ev : ∀ I, A I →ₗ[ℚ] ℚ)
    (hev : ∀ (I : Nat.Partition i) (d : I.parts → ℕ), ∑ j, d j = i →
      ev I (∏ j, y I j ^ d j) = if ∀ j, d j = (j : ℕ) then 1 else 0)
    (q : ∀ I : Nat.Partition i, ℕ → A I) (hq₀ : ∀ I, q I 0 = 1)
    (hq : ∀ (I : Nat.Partition i) (k : ℕ), ∑ a ∈ antidiagonal (k+1),
      q I a.1 * (∏ j, (1 + Polynomial.C (y I j) * Polynomial.X)^(2*(j : ℕ)+1)).coeff a.2 = 0)
    {V : Type*} [AddCommGroup V] [Module ℚ V] (P : Nat.Partition i → Module.Dual ℚ V)
    (hP : Submodule.span ℚ (Set.range P) = ⊤) (z : Nat.Partition i → V)
    (h : ∀ J I, P J (z I) = ev I ((J.parts.map (q I)).prod)) :
    Submodule.span ℚ (Set.range z) = ⊤ := by
  refine span_eq_top_of_det_ne_zero P hP z ?_
  simp only [h]
  exact det_pontryaginNumber_ne_zero y ev hev q hq₀ hq

end

end Novikov.PontryaginNumbers
