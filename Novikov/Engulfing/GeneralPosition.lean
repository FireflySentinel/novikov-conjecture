module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Independent

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Pointwise

namespace Novikov.Engulfing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*}

def IsGeneric (P : ι → E) (X : Set ι) (I : Finset ι) : Prop :=
  ∀ i ∈ I, i ∉ X → ∀ A : Finset ι, A ⊆ I → i ∉ A → affineSpan ℝ (P '' A) ≠ ⊤ →
    P i ∉ affineSpan ℝ (P '' A)

omit [FiniteDimensional ℝ E] in
theorem IsGeneric.mono {P : ι → E} {X : Set ι} {I J : Finset ι} (h : IsGeneric P X I)
    (hJ : J ⊆ I) : IsGeneric P X J :=
  fun i hi hX A hA => h i (hJ hi) hX A (hA.trans hJ)

theorem dense_compl_iUnion_affine {κ : Type*} (s : Finset κ) (Q : κ → AffineSubspace ℝ E)
    (h : ∀ k ∈ s, Q k ≠ ⊤) : Dense (⋃ k ∈ s, (Q k : Set E))ᶜ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert, compl_union]
    have hcl : IsClosed (Q a : Set E) := (Q a).closed_of_finiteDimensional
    have hd : Dense (Q a : Set E)ᶜ := by
      refine interior_eq_empty_iff_dense_compl.1 (not_nonempty_iff_eq_empty.1 fun hne => ?_)
      refine h a (Finset.mem_insert_self _ _) (top_unique ?_)
      rw [← isOpen_interior.affineSpan_eq_top hne]
      exact affineSpan_le.2 interior_subset
    exact hd.inter_of_isOpen_left (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
      hcl.isOpen_compl

theorem exists_avoid_affine [DecidableEq ι] (P : ι → E) (I : Finset ι) (p : E) {ε : ℝ}
    (hε : 0 < ε) : ∃ q, dist q p < ε ∧ ∀ A : Finset ι, A ⊆ I → affineSpan ℝ (P '' A) ≠ ⊤ →
      q ∉ affineSpan ℝ (P '' A) := by
  classical
  set s := I.powerset.filter fun A : Finset ι => affineSpan ℝ (P '' (A : Set ι)) ≠ ⊤ with hs
  have hd := dense_compl_iUnion_affine s (fun A : Finset ι => affineSpan ℝ (P '' (A : Set ι)))
    fun A hA => (Finset.mem_filter.1 hA).2
  obtain ⟨q, hq, hqs⟩ := hd.exists_dist_lt p hε
  refine ⟨q, by rwa [dist_comm], fun A hA htop h => hq ?_⟩
  exact mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hA, htop⟩) h

omit [FiniteDimensional ℝ E] in
theorem mem_affineSpan_exchange {s : Set E} {p q : E} (hq : q ∈ affineSpan ℝ (insert p s))
    (hqs : q ∉ affineSpan ℝ s) : p ∈ affineSpan ℝ (insert q s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · rw [insert_empty_eq, AffineSubspace.mem_affineSpan_singleton] at hq
    subst hq
    exact subset_affineSpan ℝ _ (mem_insert _ _)
  have hb' : b ∈ affineSpan ℝ s := subset_affineSpan ℝ _ hb
  rw [← affineSpan_insert_affineSpan, AffineSubspace.mem_affineSpan_insert_iff hb'] at hq
  obtain ⟨r, v, hv, rfl⟩ := hq
  have hr : r ≠ 0 := by
    rintro rfl
    apply hqs
    simpa using hv
  have hbq : b ∈ affineSpan ℝ (insert (r • (p -ᵥ b) +ᵥ v) s) :=
    subset_affineSpan ℝ _ (mem_insert_of_mem _ hb)
  have hvq : v ∈ affineSpan ℝ (insert (r • (p -ᵥ b) +ᵥ v) s) :=
    affineSpan_mono ℝ (subset_insert _ _) hv
  have hqq : r • (p -ᵥ b) +ᵥ v ∈ affineSpan ℝ (insert (r • (p -ᵥ b) +ᵥ v) s) :=
    subset_affineSpan ℝ _ (mem_insert _ _)
  have h1 := AffineSubspace.vsub_mem_direction hqq hvq
  rw [vadd_vsub] at h1
  have h2 := Submodule.smul_mem _ r⁻¹ h1
  rw [inv_smul_smul₀ hr] at h2
  have h3 := AffineSubspace.vadd_mem_of_mem_direction h2 hbq
  rwa [vsub_vadd] at h3

omit [FiniteDimensional ℝ E] in
theorem IsGeneric.insert [DecidableEq ι] {P : ι → E} {X : Set ι} {I : Finset ι}
    (h : IsGeneric P X I) {i : ι} (hi : i ∉ I) {q : E}
    (hq : ∀ A : Finset ι, A ⊆ I → affineSpan ℝ (P '' A) ≠ ⊤ → q ∉ affineSpan ℝ (P '' A)) :
    IsGeneric (update P i q) X (Insert.insert i I) := by
  have img : ∀ A : Finset ι, i ∉ A → update P i q '' A = P '' A := fun A hiA =>
    image_congr fun a ha => update_of_ne (fun e => hiA (by rw [← e]; exact ha)) _ _
  intro j hj hjX A hA hjA htop
  rcases Finset.mem_insert.1 hj with rfl | hjI
  · have hAI : A ⊆ I := fun a ha => by
      rcases Finset.mem_insert.1 (hA ha) with rfl | h
      · exact absurd ha hjA
      · exact h
    rw [img A hjA] at htop ⊢
    rw [update_self]
    exact hq A hAI htop
  have hji : j ≠ i := fun e => hi (e ▸ hjI)
  rw [update_of_ne hji]
  by_cases hiA : i ∈ A
  swap
  · have hAI : A ⊆ I := fun a ha => by
      rcases Finset.mem_insert.1 (hA ha) with rfl | h
      · exact absurd ha hiA
      · exact h
    rw [img A hiA] at htop ⊢
    exact h j hjI hjX A hAI hjA htop
  set A0 := A.erase i with hA0
  have hA0I : A0 ⊆ I := fun a ha => by
    obtain ⟨hne, haA⟩ := Finset.mem_erase.1 ha
    rcases Finset.mem_insert.1 (hA haA) with h | h
    · exact absurd h hne
    · exact h
  have hiA0 : i ∉ A0 := Finset.notMem_erase _ _
  have eA : update P i q '' A = Insert.insert q (P '' A0) := by
    have : (A : Set ι) = Insert.insert i (A0 : Set ι) := by
      rw [hA0, Finset.coe_erase, insert_sdiff_singleton, insert_eq_of_mem (Finset.mem_coe.2 hiA)]
    rw [this, image_insert_eq, update_self, img A0 hiA0]
  rw [eA] at htop ⊢
  intro hmem
  have hle : affineSpan ℝ (P '' A0) ≤ affineSpan ℝ (Insert.insert q (P '' A0)) :=
    affineSpan_mono ℝ (subset_insert _ _)
  have htop0 : affineSpan ℝ (P '' A0) ≠ ⊤ := fun e => htop (top_unique (e ▸ hle))
  have hj0 : P j ∉ affineSpan ℝ (P '' A0) :=
    h j hjI hjX A0 hA0I (fun hc => hjA (Finset.mem_of_mem_erase hc)) htop0
  have hex := mem_affineSpan_exchange hmem hj0
  have e : Insert.insert (P j) (P '' A0) = P '' (Insert.insert j A0 : Finset ι) := by
    rw [Finset.coe_insert, image_insert_eq]
  have hsub : affineSpan ℝ (Insert.insert (P j) (P '' A0)) ≤
      affineSpan ℝ (Insert.insert q (P '' A0)) := by
    refine affineSpan_le.2 (insert_subset hmem ?_)
    exact (subset_insert _ _).trans (subset_affineSpan ℝ _)
  rw [e] at hex hsub
  refine hq _ (Finset.insert_subset hjI hA0I) (fun e' => htop (top_unique (e' ▸ hsub))) hex

theorem IsGeneric.extend [DecidableEq ι] {X : Set ι} [DecidablePred (· ∈ X)] (P0 : ι → E)
    (I : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ι → E, (∀ i ∈ X, P i = P0 i) ∧ (∀ i, dist (P i) (P0 i) < ε) ∧ IsGeneric P X I := by
  have base : ∃ P : ι → E, (∀ i ∈ X, P i = P0 i) ∧ (∀ i, dist (P i) (P0 i) < ε) ∧
      IsGeneric P X (I.filter (· ∈ X)) :=
    ⟨P0, fun _ _ => rfl, fun i => by simpa using hε, fun i hi hX =>
      absurd (Finset.mem_filter.1 hi).2 hX⟩
  have step : ∀ J : Finset ι, (∀ i ∈ J, i ∉ X) → ∃ P : ι → E, (∀ i ∈ X, P i = P0 i) ∧
      (∀ i, dist (P i) (P0 i) < ε) ∧ IsGeneric P X (J ∪ I.filter (· ∈ X)) := by
    intro J
    induction J using Finset.induction with
    | empty =>
      intro _
      rw [Finset.empty_union]
      exact base
    | insert a J ha ih =>
      intro hJ
      obtain ⟨P, h1, h2, h3⟩ := ih fun i hi => hJ i (Finset.mem_insert_of_mem hi)
      have haX := hJ a (Finset.mem_insert_self _ _)
      have hanot : a ∉ J ∪ I.filter (· ∈ X) := by
        rw [Finset.mem_union, not_or]
        exact ⟨ha, fun h => haX (Finset.mem_filter.1 h).2⟩
      obtain ⟨q, hq, hqa⟩ := exists_avoid_affine P (J ∪ I.filter (· ∈ X)) (P0 a) hε
      refine ⟨update P a q, fun i hi => ?_, fun i => ?_, ?_⟩
      · rw [update_of_ne (fun e : i = a => haX (by rw [← e]; exact hi)), h1 i hi]
      · by_cases h : i = a
        · subst h
          rwa [update_self]
        · rw [update_of_ne h]
          exact h2 i
      · rw [Finset.insert_union]
        exact h3.insert hanot hqa
  obtain ⟨P, h1, h2, h3⟩ := step (I.filter (· ∉ X)) fun i hi => (Finset.mem_filter.1 hi).2
  refine ⟨P, h1, h2, h3.mono fun i hi => ?_⟩
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_cases h : i ∈ X
  · exact Or.inr ⟨hi, h⟩
  · exact Or.inl ⟨hi, h⟩

omit [FiniteDimensional ℝ E] in
theorem affineSpan_image_ne_top (P : ι → E) (A : Finset ι) (h : A.card ≤ finrank ℝ E) :
    affineSpan ℝ (P '' A) ≠ ⊤ := by
  classical
  intro htop
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.coe_empty, image_empty, AffineSubspace.span_empty] at htop
    exact bot_ne_top htop
  obtain ⟨n, hn⟩ : ∃ n, A.card = n + 1 := ⟨A.card - 1, by
    have := hne.card_pos
    omega⟩
  have h1 := finrank_vectorSpan_image_finset_le ℝ P A hn
  rw [Finset.coe_image, ← direction_affineSpan, htop, AffineSubspace.direction_top,
    finrank_top] at h1
  omega

omit [FiniteDimensional ℝ E] in
theorem sum_smul_mem_affineSpan [DecidableEq ι] (P : ι → E) (A : Finset ι) (w : ι → ℝ)
    (hw : ∑ i ∈ A, w i = 1) : ∑ i ∈ A, w i • P i ∈ affineSpan ℝ (P '' A) := by
  have h := affineCombination_mem_affineSpan_image (k := ℝ) (s := A) (w := w)
    (s' := (A : Set ι)) hw (fun i hi hn => absurd hi hn) P
  rwa [A.affineCombination_eq_linear_combination P w hw] at h

omit [FiniteDimensional ℝ E] in
theorem mem_affineSpan_of_sum_eq [DecidableEq ι] (P : ι → E) {A B : Finset ι} {i : ι}
    (hA : i ∈ A) (hB : i ∉ B) (w v : ι → ℝ) (hw : ∑ j ∈ A, w j = 1) (hv : ∑ j ∈ B, v j = 1)
    (he : ∑ j ∈ A, w j • P j = ∑ j ∈ B, v j • P j) (hi : w i ≠ 0) :
    P i ∈ affineSpan ℝ (P '' ((A ∪ B).erase i : Finset ι)) := by
  set C := (A ∪ B).erase i with hC
  set c : ι → ℝ := fun j => (if j ∈ B then v j else 0) - (if j ∈ A then w j else 0) with hc
  have hAC : ∑ j ∈ C, (if j ∈ A then w j else 0) = 1 - w i := by
    rw [← Finset.sum_filter]
    have : C.filter (· ∈ A) = A.erase i := by
      ext j
      simp only [hC, Finset.mem_filter, Finset.mem_erase, Finset.mem_union]
      tauto
    rw [this, ← hw, ← Finset.add_sum_erase A w hA]
    ring
  have hBC : ∑ j ∈ C, (if j ∈ B then v j else 0) = 1 := by
    rw [← Finset.sum_filter]
    have : C.filter (· ∈ B) = B := by
      ext j
      simp only [hC, Finset.mem_filter, Finset.mem_erase, Finset.mem_union]
      constructor
      · exact And.right
      · exact fun h => ⟨⟨fun e => hB (e ▸ h), Or.inr h⟩, h⟩
    rw [this, hv]
  have hc1 : ∑ j ∈ C, (w i)⁻¹ * c j = 1 := by
    rw [← Finset.mul_sum, hc]
    simp only
    rw [Finset.sum_sub_distrib, hAC, hBC, sub_sub_cancel, inv_mul_cancel₀ hi]
  have hcP : ∑ j ∈ C, c j • P j = w i • P i := by
    have h1 : ∑ j ∈ C, (if j ∈ A then w j else 0) • P j =
        (∑ j ∈ A, w j • P j) - w i • P i := by
      simp_rw [ite_smul, zero_smul]
      rw [← Finset.sum_filter]
      have : C.filter (· ∈ A) = A.erase i := by
        ext j
        simp only [hC, Finset.mem_filter, Finset.mem_erase, Finset.mem_union]
        tauto
      rw [this, ← Finset.add_sum_erase A (fun j => w j • P j) hA, add_sub_cancel_left]
    have h2 : ∑ j ∈ C, (if j ∈ B then v j else 0) • P j = ∑ j ∈ B, v j • P j := by
      simp_rw [ite_smul, zero_smul]
      rw [← Finset.sum_filter]
      have : C.filter (· ∈ B) = B := by
        ext j
        simp only [hC, Finset.mem_filter, Finset.mem_erase, Finset.mem_union]
        constructor
        · exact And.right
        · exact fun h => ⟨⟨fun e => hB (e ▸ h), Or.inr h⟩, h⟩
      rw [this]
    simp_rw [hc, sub_smul]
    rw [Finset.sum_sub_distrib, h1, h2, he, sub_sub_cancel]
  have := sum_smul_mem_affineSpan P C (fun j => (w i)⁻¹ * c j) hc1
  simp_rw [mul_smul] at this
  rwa [← Finset.smul_sum, hcP, inv_smul_smul₀ hi] at this

omit [FiniteDimensional ℝ E] in
theorem convexHull_image_eq_sum [DecidableEq ι] (P : ι → E) (S : Finset ι) {x : E}
    (hx : x ∈ convexHull ℝ (P '' S)) : ∃ w : ι → ℝ, (∀ i ∈ S, 0 ≤ w i) ∧ ∑ i ∈ S, w i = 1 ∧
      ∑ i ∈ S, w i • P i = x := by
  have key : convexHull ℝ (P '' S) ⊆ {x | ∃ w : ι → ℝ, (∀ i ∈ S, 0 ≤ w i) ∧ ∑ i ∈ S, w i = 1 ∧
      ∑ i ∈ S, w i • P i = x} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, fun j _ => by positivity, ?_, ?_⟩
      · rw [Finset.sum_ite_eq' S i fun _ => (1 : ℝ), ite_eq_left (Finset.mem_coe.1 hi)]
      · simp_rw [ite_smul, one_smul, zero_smul]
        rw [Finset.sum_ite_eq' S i P, ite_eq_left (Finset.mem_coe.1 hi)]
    · rintro y ⟨w, w0, w1, wy⟩ z ⟨v, v0, v1, vz⟩ a b ha hb hab
      refine ⟨fun i => a * w i + b * v i, fun i hi => add_nonneg (mul_nonneg ha (w0 i hi))
        (mul_nonneg hb (v0 i hi)), ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, w1, v1, mul_one, mul_one,
          hab]
      · simp_rw [add_smul, mul_smul]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, wy, vz]
  exact key hx

omit [FiniteDimensional ℝ E] in
theorem sum_mem_convexHull_image (P : ι → E) (S : Finset ι) (w : ι → ℝ) (h0 : ∀ i ∈ S, 0 ≤ w i)
    (h1 : ∑ i ∈ S, w i = 1) : ∑ i ∈ S, w i • P i ∈ convexHull ℝ (P '' S) :=
  (convex_convexHull ℝ _).sum_mem h0 h1 fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem IsGeneric.weight_eq_zero [DecidableEq ι] {P : ι → E} {X : Set ι} {I : Finset ι}
    (h : IsGeneric P X I) {S T : Finset ι} (hS : S ⊆ I) (hT : T ⊆ I)
    (htop : affineSpan ℝ (P '' (S ∪ T : Finset ι)) ≠ ⊤) {i : ι} (hi : i ∈ S) (hiT : i ∉ T)
    (hiX : i ∉ X) (w v : ι → ℝ) (hw : ∑ j ∈ S, w j = 1) (hv : ∑ j ∈ T, v j = 1)
    (he : ∑ j ∈ S, w j • P j = ∑ j ∈ T, v j • P j) : w i = 0 := by
  by_contra hne
  have hmem := mem_affineSpan_of_sum_eq P hi hiT w v hw hv he hne
  have hsub : (S ∪ T).erase i ⊆ I := (Finset.erase_subset _ _).trans (Finset.union_subset hS hT)
  refine h i (hS hi) hiX _ hsub (Finset.notMem_erase _ _) (fun e => htop (top_unique ?_)) hmem
  rw [← e]
  exact affineSpan_mono ℝ (image_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))

omit [FiniteDimensional ℝ E] in
theorem IsGeneric.weight_eq [DecidableEq ι] {P : ι → E} {X : Set ι} {I : Finset ι}
    (h : IsGeneric P X I) {S T : Finset ι} (hS : S ⊆ I) (hT : T ⊆ I)
    (htop : affineSpan ℝ (P '' (S ∪ T : Finset ι)) ≠ ⊤) {i : ι} (hi : i ∈ S) (hiT : i ∈ T)
    (hiX : i ∉ X) (w v : ι → ℝ) (hw : ∑ j ∈ S, w j = 1) (hv : ∑ j ∈ T, v j = 1)
    (he : ∑ j ∈ S, w j • P j = ∑ j ∈ T, v j • P j) : w i = v i := by
  by_contra hne
  set u : ι → ℝ := fun j => (if j ∈ S then w j else 0) - (if j ∈ T then v j else 0) with hu
  have hui : u i ≠ 0 := by simpa [hu, hi, hiT, sub_eq_zero] using hne
  have hu0 : ∑ j ∈ S ∪ T, u j = 0 := by
    simp only [hu, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right, hw, hv, sub_self]
  have huP : ∑ j ∈ S ∪ T, u j • P j = 0 := by
    simp only [hu, sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, he, sub_self]
  have hiU : i ∈ S ∪ T := Finset.mem_union_left _ hi
  set C := (S ∪ T).erase i with hC
  have h1 : ∑ j ∈ C, -(u i)⁻¹ * u j = 1 := by
    have : ∑ j ∈ C, u j = -u i := by
      rw [← Finset.add_sum_erase _ _ hiU, ← hC] at hu0
      linarith
    rw [← Finset.mul_sum, this, neg_mul_neg, inv_mul_cancel₀ hui]
  have h2 : ∑ j ∈ C, (-(u i)⁻¹ * u j) • P j = P i := by
    have : ∑ j ∈ C, u j • P j = -(u i • P i) := by
      rw [← Finset.add_sum_erase _ _ hiU, ← hC, add_comm] at huP
      exact eq_neg_of_add_eq_zero_left huP
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, this, neg_smul, smul_neg, neg_neg, inv_smul_smul₀ hui]
  have hmem := sum_smul_mem_affineSpan P C _ h1
  rw [h2] at hmem
  have hsub : C ⊆ I := (Finset.erase_subset _ _).trans (Finset.union_subset hS hT)
  refine h i (hS hi) hiX C hsub (Finset.notMem_erase _ _) (fun e => htop (top_unique ?_)) hmem
  rw [← e]
  exact affineSpan_mono ℝ (image_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))

theorem sum_free_exact [DecidableEq ι] {M : Type*} [AddCommMonoid M] {S T : Finset ι} {X : Set ι}
    [DecidablePred (· ∈ X)] (g : ι → M) (hg : ∀ i ∈ S, i ∉ X → i ∉ T → g i = 0) :
    ∑ i ∈ S, g i = ∑ i ∈ (S ∩ T).filter (· ∉ X), g i + ∑ i ∈ S.filter (· ∈ X), g i := by
  rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ X), add_comm]
  congr 1
  symm
  refine Finset.sum_subset (fun i hi => ?_) fun i hi hiF => ?_
  · rw [Finset.mem_filter, Finset.mem_inter] at hi
    exact Finset.mem_filter.2 ⟨hi.1.1, hi.2⟩
  · obtain ⟨hiS, hiX⟩ := Finset.mem_filter.1 hi
    exact hg i hiS hiX fun hiT =>
      hiF (Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hiS, hiT⟩, hiX⟩)

omit [FiniteDimensional ℝ E] in
theorem IsGeneric.convexHull_inter_subset [DecidableEq ι] {P : ι → E} {X : Set ι}
    [DecidablePred (· ∈ X)] {I : Finset ι} (h : IsGeneric P X I) {S T : Finset ι} (hS : S ⊆ I)
    (hT : T ⊆ I) (htop : affineSpan ℝ (P '' (S ∪ T : Finset ι)) ≠ ⊤)
    (hX : convexHull ℝ (P '' (S.filter (· ∈ X) : Finset ι)) ∩
        convexHull ℝ (P '' (T.filter (· ∈ X) : Finset ι)) ⊆
      convexHull ℝ (P '' (S ∩ T : Finset ι))) :
    convexHull ℝ (P '' S) ∩ convexHull ℝ (P '' T) ⊆ convexHull ℝ (P '' (S ∩ T : Finset ι)) := by
  rintro x ⟨hxS, hxT⟩
  obtain ⟨w, w0, w1, wx⟩ := convexHull_image_eq_sum P S hxS
  obtain ⟨v, v0, v1, vx⟩ := convexHull_image_eq_sum P T hxT
  have he : ∑ j ∈ S, w j • P j = ∑ j ∈ T, v j • P j := wx.trans vx.symm
  have zS : ∀ i ∈ S, i ∉ X → i ∉ T → w i = 0 := fun i hi hiX hiT =>
    h.weight_eq_zero hS hT htop hi hiT hiX w v w1 v1 he
  have zT : ∀ i ∈ T, i ∉ X → i ∉ S → v i = 0 := fun i hi hiX hiS =>
    h.weight_eq_zero hT hS (by rwa [Finset.union_comm]) hi hiS hiX v w v1 w1 he.symm
  have zz : ∀ i ∈ S, i ∈ T → i ∉ X → w i = v i := fun i hi hiT hiX =>
    h.weight_eq hS hT htop hi hiT hiX w v w1 v1 he
  set F := (S ∩ T).filter (· ∉ X) with hF
  set SX := S.filter (· ∈ X) with hSX
  set TX := T.filter (· ∈ X) with hTX
  have sw := sum_free_exact (S := S) (T := T) (X := X) w zS
  have sv := sum_free_exact (S := T) (T := S) (X := X) v zT
  have swP := sum_free_exact (S := S) (T := T) (X := X) (fun i => w i • P i)
    fun i hi hiX hiT => by rw [zS i hi hiX hiT, zero_smul]
  have svP := sum_free_exact (S := T) (T := S) (X := X) (fun i => v i • P i)
    fun i hi hiX hiS => by rw [zT i hi hiX hiS, zero_smul]
  rw [Finset.inter_comm T S] at sv svP
  rw [← hF] at sw sv swP svP
  rw [w1, ← hSX] at sw
  rw [v1, ← hTX] at sv
  rw [wx, ← hSX] at swP
  rw [vx, ← hTX] at svP
  have FwFv : ∀ i ∈ F, w i = v i := fun i hi => by
    rw [hF, Finset.mem_filter, Finset.mem_inter] at hi
    exact zz i hi.1.1 hi.1.2 hi.2
  have e1 : ∑ i ∈ F, v i = ∑ i ∈ F, w i := Finset.sum_congr rfl fun i hi => (FwFv i hi).symm
  have e2 : ∑ i ∈ F, v i • P i = ∑ i ∈ F, w i • P i :=
    Finset.sum_congr rfl fun i hi => by rw [FwFv i hi]
  rw [e1] at sv
  rw [e2] at svP
  set r := ∑ i ∈ SX, w i with hr
  have hrv : ∑ i ∈ TX, v i = r := by linarith
  have hPr : ∑ i ∈ TX, v i • P i = ∑ i ∈ SX, w i • P i := add_left_cancel (svP.symm.trans swP)
  have r0 : 0 ≤ r := Finset.sum_nonneg fun i hi => w0 i (Finset.mem_filter.1 hi).1
  have hFsub : F ⊆ S ∩ T := Finset.filter_subset _ _
  have hFw : ∀ i ∈ F, 0 ≤ w i := fun i hi => w0 i (Finset.mem_inter.1 (hFsub hi)).1
  rcases r0.eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ SX, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
      w0 i (Finset.mem_filter.1 hi).1).1 h0.symm
    have : ∑ i ∈ SX, w i • P i = 0 := Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_smul]
    rw [swP, this, add_zero]
    refine convexHull_mono (image_mono (Finset.coe_subset.2 hFsub))
      (sum_mem_convexHull_image P F w hFw ?_)
    linarith
  · set y := r⁻¹ • ∑ i ∈ SX, w i • P i with hy
    have hyS : y ∈ convexHull ℝ (P '' SX) := by
      have := sum_mem_convexHull_image P SX (fun i => r⁻¹ * w i)
        (fun i hi => mul_nonneg (inv_nonneg.2 r0) (w0 i (Finset.mem_filter.1 hi).1))
        (by rw [← Finset.mul_sum, ← hr, inv_mul_cancel₀ hpos.ne'])
      simpa only [mul_smul, ← Finset.smul_sum] using this
    have hyT : y ∈ convexHull ℝ (P '' TX) := by
      have := sum_mem_convexHull_image P TX (fun i => r⁻¹ * v i)
        (fun i hi => mul_nonneg (inv_nonneg.2 r0) (v0 i (Finset.mem_filter.1 hi).1))
        (by rw [← Finset.mul_sum, hrv, inv_mul_cancel₀ hpos.ne'])
      simpa only [mul_smul, ← Finset.smul_sum, hPr] using this
    have hyST := hX ⟨hyS, hyT⟩
    obtain ⟨u, u0, u1, uy⟩ := convexHull_image_eq_sum P (S ∩ T) hyST
    have hxe : x = ∑ i ∈ S ∩ T, ((if i ∈ F then w i else 0) + r * u i) • P i := by
      simp_rw [add_smul, mul_smul, ite_smul, zero_smul]
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hFsub,
        ← Finset.smul_sum, uy, hy, smul_inv_smul₀ hpos.ne', swP]
    rw [hxe]
    refine sum_mem_convexHull_image P _ _ (fun i hi => add_nonneg ?_ (mul_nonneg r0 (u0 i hi))) ?_
    · split
      · rename_i hiF
        exact hFw i hiF
      · exact le_rfl
    · rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hFsub,
        ← Finset.mul_sum, u1, mul_one]
      exact sw.symm

theorem sum_of_subtype_support {M : Type*} [AddCommMonoid M] [DecidableEq ι] (S : Finset ι)
    (s : Finset S) (f : S → M) (g : ι → M) (h : ∀ a : S, g a = if a ∈ s then f a else 0) :
    ∑ j ∈ S, g j = ∑ a ∈ s, f a := by
  rw [← Finset.sum_coe_sort S g]
  simp_rw [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem sum_coe_filter {M : Type*} [AddCommMonoid M] {X : Set ι} [DecidablePred (· ∈ X)]
    (S : Finset ι) (g : ι → M) (hg : ∀ k ∈ S, k ∉ X → g k = 0) :
    ∑ a : (S.filter (· ∈ X) : Finset ι), g a = ∑ k ∈ S, g k := by
  rw [Finset.sum_coe_sort (S.filter (· ∈ X)) g]
  refine Finset.sum_filter_of_ne fun k hk hne => ?_
  by_contra hkX
  exact hne (hg k hk hkX)

omit [FiniteDimensional ℝ E] in
theorem IsGeneric.affineIndependent [DecidableEq ι] {P : ι → E} {X : Set ι}
    [DecidablePred (· ∈ X)] {I : Finset ι} (h : IsGeneric P X I) {S : Finset ι} (hS : S ⊆ I)
    (hcard : S.card ≤ finrank ℝ E + 1)
    (hX : AffineIndependent ℝ fun i : (S.filter (· ∈ X) : Finset ι) => P i) :
    AffineIndependent ℝ fun i : S => P i := by
  rw [affineIndependent_iff]
  intro s w hw0 hwP i hi
  set u : ι → ℝ := fun j => if hj : j ∈ S then (if (⟨j, hj⟩ : S) ∈ s then w ⟨j, hj⟩ else 0) else 0
    with hu
  have huval : ∀ a : S, u a = if a ∈ s then w a else 0 := fun a => by
    rw [hu]
    exact dite_eq_left a.2
  have u0 : ∑ j ∈ S, u j = 0 := by
    rw [sum_of_subtype_support S s w u huval, hw0]
  have uP : ∑ j ∈ S, u j • P j = 0 := by
    rw [sum_of_subtype_support S s (fun a => w a • P a) (fun j => u j • P j), hwP]
    intro a
    rw [huval]
    split
    · rfl
    · exact zero_smul _ _
  have free : ∀ j ∈ S, j ∉ X → u j = 0 := by
    intro j hj hjX
    by_contra hne
    set C := S.erase j with hC
    have h1 : ∑ k ∈ C, -(u j)⁻¹ * u k = 1 := by
      have : ∑ k ∈ C, u k = -u j := by
        rw [← Finset.add_sum_erase _ _ hj, ← hC] at u0
        linarith
      rw [← Finset.mul_sum, this, neg_mul_neg, inv_mul_cancel₀ hne]
    have h2 : ∑ k ∈ C, (-(u j)⁻¹ * u k) • P k = P j := by
      have : ∑ k ∈ C, u k • P k = -(u j • P j) := by
        rw [← Finset.add_sum_erase _ _ hj, ← hC, add_comm] at uP
        exact eq_neg_of_add_eq_zero_left uP
      simp_rw [mul_smul]
      rw [← Finset.smul_sum, this, neg_smul, smul_neg, neg_neg, inv_smul_smul₀ hne]
    have hmem := sum_smul_mem_affineSpan P C _ h1
    rw [h2] at hmem
    refine h j (hS hj) hjX C ((Finset.erase_subset _ _).trans hS) (Finset.notMem_erase _ _)
      (affineSpan_image_ne_top P C ?_) hmem
    rw [hC, Finset.card_erase_of_mem hj]
    omega
  have exact0 : ∀ j ∈ S, u j = 0 := by
    intro j hj
    by_cases hjX : j ∈ X
    swap
    · exact free j hj hjX
    have key := affineIndependent_iff.1 hX Finset.univ
      (fun a : (S.filter (· ∈ X) : Finset ι) => u a)
    refine key (by rw [sum_coe_filter S u free, u0]) ?_ ⟨j, Finset.mem_filter.2 ⟨hj, hjX⟩⟩
      (Finset.mem_univ _)
    rw [sum_coe_filter S (fun k => u k • P k) fun k hk hkX => by rw [free k hk hkX, zero_smul], uP]
  have := exact0 i i.2
  rwa [huval, ite_eq_left hi] at this

theorem finrank_direction_inf_le {S T : Set E} {s t : ℕ} (hS : finrank ℝ (vectorSpan ℝ S) + 1 ≤ s)
    (hT : finrank ℝ (vectorSpan ℝ T) + 1 ≤ t) (htop : affineSpan ℝ (S ∪ T) = ⊤) {a : E}
    (haS : a ∈ affineSpan ℝ S) (haT : a ∈ affineSpan ℝ T) :
    finrank ℝ (affineSpan ℝ S ⊓ affineSpan ℝ T).direction + finrank ℝ E + 2 ≤ s + t := by
  have h1 : (affineSpan ℝ S ⊓ affineSpan ℝ T).direction =
      (affineSpan ℝ S).direction ⊓ (affineSpan ℝ T).direction :=
    AffineSubspace.direction_inf_of_mem haS haT
  have h2 : (affineSpan ℝ S).direction ⊔ (affineSpan ℝ T).direction = ⊤ := by
    have := AffineSubspace.direction_sup_eq_sup_direction haS haT
    rw [← this, ← AffineSubspace.span_union, htop, AffineSubspace.direction_top]
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (affineSpan ℝ S).direction
    (affineSpan ℝ T).direction
  rw [h2, finrank_top, ← h1, direction_affineSpan, direction_affineSpan] at h3
  omega

theorem exists_simplices_cover_flat {K O : Set E} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (a : E) (W : Submodule ℝ E) (hW : ∀ x ∈ K, x - a ∈ W) :
    ∃ 𝒮 : Finset (Finset E), (∀ S ∈ 𝒮, S.card ≤ finrank ℝ W + 1 ∧ convexHull ℝ (S : Set E) ⊆ O) ∧
      K ⊆ ⋃ S ∈ 𝒮, convexHull ℝ (S : Set E) := by
  classical
  set f : W → E := fun v => a + v with hf
  have fc : Continuous f := continuous_const.add continuous_subtype_val
  have fa : ∀ t : Finset W, f '' convexHull ℝ (t : Set W) =
      convexHull ℝ ((t.image f : Finset E) : Set E) := by
    intro t
    rw [Finset.coe_image]
    exact ((AffineEquiv.constVAdd ℝ E a).toAffineMap.comp W.subtype.toAffineMap).image_convexHull
      (t : Set W)
  set K' := f ⁻¹' K with hK'
  have emb : IsClosedEmbedding f :=
    (Homeomorph.addLeft a).isClosedEmbedding.comp
      (Submodule.closed_of_finiteDimensional W).isClosedEmbedding_subtypeVal
  have K'c : IsCompact K' := emb.isCompact_preimage hK
  have key : ∀ v ∈ K', ∃ t : Finset W, t.card ≤ finrank ℝ W + 1 ∧
      convexHull ℝ (t : Set W) ⊆ f ⁻¹' O ∧ v ∈ interior (convexHull ℝ (t : Set W)) := by
    intro v hv
    have hn : f ⁻¹' O ∈ 𝓝 v := (hO.preimage fc).mem_nhds (hKO hv)
    obtain ⟨b, hb, hbs⟩ := exists_mem_interior_convexHull_affineBasis hn
    refine ⟨Finset.univ.image b, ?_, ?_, ?_⟩
    · exact Finset.card_image_le.trans (by simp)
    · rwa [Finset.coe_image, Finset.coe_univ, image_univ]
    · rwa [Finset.coe_image, Finset.coe_univ, image_univ]
  choose! t ht1 ht2 ht3 using key
  obtain ⟨s, hsK, hs⟩ := K'c.elim_nhds_subcover (fun v => interior (convexHull ℝ (t v : Set W)))
    fun v hv => isOpen_interior.mem_nhds (ht3 v hv)
  refine ⟨s.image fun v => (t v).image f, ?_, ?_⟩
  · intro S hS
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hS
    refine ⟨Finset.card_image_le.trans (ht1 v (hsK v hv)), ?_⟩
    rw [← fa]
    exact image_subset_iff.2 (ht2 v (hsK v hv))
  · intro x hx
    have hfx : f ⟨x - a, hW x hx⟩ = x := by simp [hf]
    have hmem : (⟨x - a, hW x hx⟩ : W) ∈ K' := by
      rw [hK', mem_preimage, hfx]
      exact hx
    obtain ⟨v, hv, hvx⟩ := mem_iUnion₂.1 (hs hmem)
    refine mem_iUnion₂.2 ⟨(t v).image f, Finset.mem_image_of_mem _ hv, ?_⟩
    rw [← fa]
    exact ⟨_, interior_subset hvx, hfx⟩

omit [FiniteDimensional ℝ E] in
theorem IsGeneric.image [DecidableEq ι] [DecidableEq E] {P : ι → E} {X : Set ι}
    [DecidablePred (· ∈ X)] {I : Finset ι} (h : IsGeneric P X I) :
    IsGeneric id ((I.filter (· ∈ X)).image P : Set E) (I.image P) := by
  intro x hx hxX A hA hxA htop
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  have hjX : j ∉ X := fun hjX =>
    hxX (Finset.mem_coe.2 (Finset.mem_image_of_mem P (Finset.mem_filter.2 ⟨hj, hjX⟩)))
  set J := I.filter fun i => P i ∈ A with hJ
  have e : P '' (J : Set ι) = id '' (A : Set E) := by
    rw [image_id]
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.1 hi).2
    · intro hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hA hy)
      exact ⟨i, Finset.mem_filter.2 ⟨hi, hy⟩, rfl⟩
  rw [← e] at htop ⊢
  exact h j hj hjX J (Finset.filter_subset _ _) (fun hjJ => hxA (Finset.mem_filter.1 hjJ).2) htop

end Novikov.Engulfing
