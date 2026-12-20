module

public import NovikovDefinitions.BottGaps

public import Mathlib

@[expose] public section

noncomputable section
open scoped Classical

namespace Novikov.Cut

namespace Layers
variable {G : Type*}
variable (u : Layers G) {F A B : Finset G} {g : G}

@[ext] theorem ext {u v : Layers G} (hs : u.sets = v.sets) (hw : ∀ A, u.weight A = v.weight A) :
    u = v := by
  cases u; cases v; congr; exact funext hw

theorem nn (A : Finset G) : 0 ≤ u.weight A := by
  by_cases ha : A ∈ u.sets
  · exact (u.pos _ ha).le
  rw [u.zero _ ha]

theorem nonneg (g : G) : 0 ≤ u.profile g :=
  Finset.sum_nonneg fun A _ => ite_nonneg (u.nn A) le_rfl

theorem weight_le (hF : F ∈ u.sets) (hg : g ∈ F) : u.weight F ≤ u.profile g := by
  have h := Finset.single_le_sum (f:=fun S => if g ∈ S then u.weight S else 0)
    (fun S _ => ite_nonneg (u.nn S) le_rfl) hF
  rwa [ite_eq_left hg] at h

theorem supp_le {S : Finset G} (hs : ∀ A ∈ u.sets, A ⊆ S) :
    u.profile.support ⊆ (S : Set G) := by
  intro g hg
  by_contra h
  exact hg (Finset.sum_eq_zero fun A ha => ite_eq_right (fun hga => h (hs A ha hga)))

theorem subset_supp (hA : A ∈ u.sets) : (A : Set G) ⊆ u.profile.support :=
  fun _ hg => ((u.pos _ hA).trans_le (u.weight_le hA hg)).ne'

theorem below (hA : A ∈ u.sets) (hB : B ∈ u.sets) (hle : A.card ≤ B.card) : A ⊆ B := by
  rcases u.chain A hA B hB with h|h
  · exact h
  exact (Finset.eq_of_subset_of_card_le h hle).ge

end Layers

namespace Layers

variable {G H X : Type*}

variable (u : Layers G) {F : Finset G} {t : ℝ}

theorem adjoin_profile (hF : F.Nonempty) (h : ∀ A ∈ u.sets, A ⊂ F) (ht : 0 < t) (g : G) :
    (u.adjoin hF h ht).profile g = (if g ∈ F then t else 0) + u.profile g := by
  have hn : F ∉ u.sets := fun hh => (h F hh).2 (Finset.Subset.refl _)
  simp only [profile,adjoin,Finset.sum_insert hn,ite_true]
  congr 1
  exact Finset.sum_congr rfl fun A ha => by
    rw [ite_eq_right (show A ≠ F from fun he => hn (he ▸ ha))]

theorem exists_profile (x : G → ℝ) (hn : ∀ g, 0 ≤ x g) (hf : x.support.Finite) :
    ∃ u : Layers G, u.profile = x := by
  suffices h : ∀ (n : ℕ) (x : G → ℝ), (∀ g, 0 ≤ x g) → x.support.Finite →
      x.support.ncard ≤ n → ∃ u : Layers G, u.profile = x from h _ x hn hf le_rfl
  clear x hn hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hn hf hc
    let F := hf.toFinset
    have mem (i : G) : i ∈ F ↔ x i ≠ 0 := Set.Finite.mem_toFinset hf
    rcases F.eq_empty_or_nonempty with hF|hF
    · refine ⟨empty G,funext fun i => ?_⟩
      have hx : x i = 0 := by
        by_contra h
        simpa [hF] using (mem i).mpr h
      simp [empty,profile,hx]
    obtain ⟨g,hg,hmin⟩ := Finset.exists_min_image F x hF
    have ht := (hn g).lt_of_ne ((mem g).mp hg).symm
    let y := fun i => x i - (if i ∈ F then x g else 0)
    have hy (i : G) : 0 ≤ y i := by
      unfold y
      split
      · exact sub_nonneg.mpr (hmin _ ‹_›)
      · simpa using hn i
    have hs : y.support ⊆ x.support := by
      intro i hi he
      have hx : x i = 0 := he
      exact hi (by simp [y,mem,hx])
    have hz : y g = 0 := by simp [y,hg]
    have hlt : y.support ⊂ x.support := ⟨hs,fun h => h ht.ne' hz⟩
    obtain ⟨u,hu⟩ := ih _ ((Set.ncard_lt_ncard hlt hf).trans_le hc) y hy (hf.subset hs) le_rfl
    have hsub (A : Finset G) (ha : A ∈ u.sets) : A ⊂ F := by
      have he := u.subset_supp ha
      rw [hu] at he
      exact ⟨fun i hi => (mem i).mpr (hs (he hi)),fun h => he (h hg) hz⟩
    refine ⟨u.adjoin hF hsub ht,funext fun i => ?_⟩
    rw [u.adjoin_profile,hu]
    exact add_sub_cancel _ _

theorem total (u : Layers G) :
    ∑ F : ↥u.sets, (F.val.card : ℝ) * u.weight F.val = ∑ᶠ g, u.profile g := by
  let D := u.sets.biUnion id
  have hv (F : Finset G) (h : F ∈ u.sets) : F ⊆ D :=
    fun x hx => Finset.mem_biUnion.mpr ⟨F, h, hx⟩
  have hs : u.profile.support ⊆ (D : Set G) := u.supp_le hv
  rw [finsum_eq_sum_of_support_subset _ hs]
  unfold profile
  rw [Finset.sum_comm,Finset.sum_subtype u.sets (p:=fun i => i ∈ u.sets) (fun _ => Iff.rfl)]
  symm
  apply Finset.sum_congr rfl
  intro F hF
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (hv F F.property),Finset.sum_const,nsmul_eq_mul]

def relabel (u : Layers G) (e : G ≃ H) : Layers H where
  sets := u.sets.map e.finsetCongr.toEmbedding
  weight F := u.weight (e.finsetCongr.symm F)
  pos F hF := u.pos _ (Finset.mem_map_equiv.mp hF)
  zero F hF := u.zero _ (mt Finset.mem_map_equiv.mpr hF)
  inhabited F hF := by
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp hF
    exact (u.inhabited D hD).map
  chain E hE F hF := by
    obtain ⟨D, hD, rfl⟩ := Finset.mem_map.mp hE
    obtain ⟨C, hC, rfl⟩ := Finset.mem_map.mp hF
    exact (u.chain D hD C hC).imp Finset.map_subset_map.mpr Finset.map_subset_map.mpr

theorem relabel_profile (u : Layers G) (e : G ≃ H) (a : H) :
    (u.relabel e).profile a = u.profile (e.symm a) := by
  simp only [profile, relabel, Finset.sum_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro F _
  change (if a ∈ F.map e.toEmbedding then u.weight F else 0) = _
  have hm : a ∈ F.map e.toEmbedding ↔ e.symm a ∈ F := Finset.mem_map_equiv
  by_cases h : e.symm a ∈ F
  · simp only [ite_eq_left (hm.mpr h), ite_eq_left h]
  · simp only [ite_eq_right (mt hm.mp h), ite_eq_right h]

theorem weight_le_profile_sub (L : Layers X) {D : Finset X} (hD : D ∈ L.sets)
    {a b : X} (ha : a ∈ D) (hb : b ∉ D) : L.weight D ≤ L.profile a - L.profile b := by
  unfold profile
  rw [← Finset.sum_sub_distrib]
  have hm (E : Finset X) (hE : E ∈ L.sets) (hbE : b ∈ E) : a ∈ E :=
    (L.chain E hE D hD).elim (fun h => (hb (h hbE)).elim) (fun h => h ha)
  have hs (E : Finset X) (hE : E ∈ L.sets) :
      0 ≤ (if a ∈ E then L.weight E else 0) - (if b ∈ E then L.weight E else 0) := by
    by_cases hbE : b ∈ E
    · rw [ite_eq_left hbE, ite_eq_left (hm E hE hbE), sub_self]
    · rw [ite_eq_right hbE, sub_zero]
      exact ite_nonneg (L.nn E) le_rfl
  have h := Finset.single_le_sum hs hD
  simpa only [ite_eq_left ha, ite_eq_right hb, sub_zero] using h

theorem eq_of_card_eq_of_profile_error (L M : Layers X) {D E : Finset X}
    (hD : D ∈ L.sets) (hE : E ∈ M.sets) (hcard : D.card = E.card) {ε : ℝ}
    (hgap : 2 * ε < L.weight D) (hclose : ∀ a, |L.profile a - M.profile a| ≤ ε) :
    D = E := by
  by_contra hne
  have hde : ¬ D ⊆ E := fun h => hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  have hed : ¬ E ⊆ D := fun h => hne (Finset.eq_of_subset_of_card_le h hcard.le).symm
  obtain ⟨a, ha, haE⟩ := Finset.not_subset.mp hde
  obtain ⟨b, hb, hbD⟩ := Finset.not_subset.mp hed
  have h₁ := L.weight_le_profile_sub hD ha hbD
  have h₂ := M.weight_le_profile_sub hE hb haE
  have h₃ := (abs_le.mp (hclose a)).2
  have h₄ := (abs_le.mp (hclose b)).1
  linarith [M.pos E hE]

@[simp] theorem probabilityLayers_profile (x : EFin X) : (probabilityLayers x).profile = x.val :=
  (exists_profile x.val x.property.1 x.property.2.1).choose_spec

theorem probabilityLayers_rank_le (x : EFin X) {D : Finset X}
    (h : D ∈ (probabilityLayers x).sets) : D.card ≤ x.val.support.ncard := by
  have hs : (D : Set X) ⊆ x.val.support := by
    rw [← probabilityLayers_profile x]
    exact (probabilityLayers x).subset_supp h
  exact (Set.ncard_coe_finset D).symm.trans_le (Set.ncard_le_ncard hs x.property.2.1)

theorem probabilityLayers_mass (x : EFin X) :
    ∑ D ∈ (probabilityLayers x).sets, (D.card : ℝ) * (probabilityLayers x).weight D = 1 := by
  calc
    _ = ∑ D : ↥(probabilityLayers x).sets, (D.val.card : ℝ) * (probabilityLayers x).weight D.val :=
      Finset.sum_subtype _ (fun _ => Iff.rfl) _
    _ = ∑ᶠ a, (probabilityLayers x).profile a := (probabilityLayers x).total
    _ = 1 := by rw [probabilityLayers_profile]; exact x.property.2.2

theorem pointwise_error_le (x y : EFin X) (a : X) :
    |x.val a - y.val a| ≤ ∑ᶠ b, |x.val b - y.val b| := by
  let D := x.property.2.1.toFinset ∪ y.property.2.1.toFinset ∪ {a}
  have hs : (fun b => |x.val b - y.val b|).support ⊆ (D : Set X) := by
    intro b hb
    by_contra h
    have hx : x.val b = 0 := by
      by_contra hx
      exact h (Finset.mem_union_left _ (Finset.mem_union_left _
        ((Set.Finite.mem_toFinset _).mpr (show b ∈ Function.support x.val from hx))))
    have hy : y.val b = 0 := by
      by_contra hy
      exact h (Finset.mem_union_left _ (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset _).mpr (show b ∈ Function.support y.val from hy))))
    apply hb
    change |x.val b - y.val b| = 0
    rw [hx,hy,sub_zero,abs_zero]
  rw [finsum_eq_sum_of_support_subset _ hs]
  exact Finset.single_le_sum (f := fun b => |x.val b - y.val b|) (fun _ _ => abs_nonneg _) (by simp [D])

theorem rankValue_nonneg (L : Layers X) (k : ℕ) : 0 ≤ L.rankValue k :=
  Finset.sum_nonneg fun D _ => L.nn D

private theorem exists_set_le_rankValue (L : Layers X) {k : ℕ} (h : 0 < L.rankValue k) :
    ∃ D : Finset X, k ≤ D.card ∧ ∀ a ∈ D, L.rankValue k ≤ L.profile a := by
  let S := L.sets.filter (fun D => k ≤ D.card)
  have hS : S.Nonempty := by
    by_contra hs
    have he := Finset.not_nonempty_iff_eq_empty.mp hs
    change 0 < ∑ E ∈ S, L.weight E at h
    simp [he] at h
  obtain ⟨D,hD,hmin⟩ := Finset.exists_min_image S Finset.card hS
  refine ⟨D,(Finset.mem_filter.mp hD).2,fun a ha => ?_⟩
  change (∑ E ∈ S, L.weight E) ≤ L.profile a
  have haE (E : Finset X) (hE : E ∈ S) : a ∈ E :=
    L.below (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hE).1 (hmin E hE) ha
  unfold profile
  calc
    ∑ E ∈ S, L.weight E = ∑ E ∈ S, (if a ∈ E then L.weight E else 0) :=
      Finset.sum_congr rfl fun E hE => (ite_eq_left (haE E hE)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun E _ _ => ite_nonneg (L.nn E) le_rfl)

private theorem exists_mem_profile_le_rankValue (L : Layers X) {k : ℕ} (hk : 0 < k)
    {D : Finset X} (hD : k ≤ D.card) : ∃ a ∈ D, L.profile a ≤ L.rankValue k := by
  let S := L.sets.filter (fun E => E.card < k)
  have hmiss : ∃ a ∈ D, ∀ E ∈ S, a ∉ E := by
    rcases S.eq_empty_or_nonempty with he | hn
    · obtain ⟨a,ha⟩ := Finset.card_pos.mp (hk.trans_le hD)
      exact ⟨a,ha,by simp [he]⟩
    · obtain ⟨K,hK,hmax⟩ := Finset.exists_max_image S Finset.card hn
      have hlt := (Finset.mem_filter.mp hK).2.trans_le hD
      obtain ⟨a,ha,haK⟩ := Finset.not_subset.mp (fun h => hlt.not_ge (Finset.card_le_card h))
      exact ⟨a,ha,fun E hE haE => haK
        (L.below (Finset.mem_filter.mp hE).1 (Finset.mem_filter.mp hK).1 (hmax E hE) haE)⟩
  obtain ⟨a,ha,hm⟩ := hmiss
  refine ⟨a,ha,?_⟩
  unfold profile rankValue
  calc
    _ = ∑ E ∈ L.sets.filter (fun E => k ≤ E.card), (if a ∈ E then L.weight E else 0) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro E hE hN
      refine ite_eq_right (hm E (Finset.mem_filter.mpr ⟨hE,?_⟩))
      exact Nat.lt_of_not_ge fun h => hN (Finset.mem_filter.mpr ⟨hE,h⟩)
    _ ≤ _ := Finset.sum_le_sum (fun E _ => by
      split
      · exact le_rfl
      · exact L.nn E)

theorem rankValue_le_of_profile_le (L M : Layers X) {k : ℕ} (hk : 0 < k) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ a, L.profile a ≤ M.profile a + ε) :
    L.rankValue k ≤ M.rankValue k + ε := by
  by_cases hp : 0 < L.rankValue k
  · obtain ⟨D,hD,hd⟩ := L.exists_set_le_rankValue hp
    obtain ⟨a,ha,hM⟩ := M.exists_mem_profile_le_rankValue hk hD
    exact (hd a ha).trans ((h a).trans (add_le_add_left hM _))
  · exact (not_lt.mp hp).trans (add_nonneg (M.rankValue_nonneg k) hε)

theorem abs_rankValue_sub_le (L M : Layers X) {k : ℕ} (hk : 0 < k) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ a, |L.profile a - M.profile a| ≤ ε) :
    |L.rankValue k - M.rankValue k| ≤ ε := by
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  have hrev := M.rankValue_le_of_profile_le L hk hε (fun a => by linarith [(abs_le.mp (h a)).1])
  have hfwd := L.rankValue_le_of_profile_le M hk hε (fun a => by linarith [(abs_le.mp (h a)).2])
  exact ⟨by linarith, by linarith⟩

theorem abs_rankGap_sub_le (L M : Layers X) {j : ℕ} (hj : 0 < j) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ a, |L.profile a - M.profile a| ≤ ε) :
    |L.rankGap j - M.rankGap j| ≤ 2 * j * ε := by
  have h₁ := abs_le.mp (L.abs_rankValue_sub_le M hj hε h)
  have h₂ := abs_le.mp (L.abs_rankValue_sub_le M (Nat.zero_lt_succ j) hε h)
  unfold rankGap
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
  have hle : |L.rankValue j - L.rankValue (j+1) - (M.rankValue j - M.rankValue (j+1))| ≤ 2 * ε :=
    abs_le.mpr ⟨by linarith [h₁.1,h₂.2], by linarith [h₁.2,h₂.1]⟩
  exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg j)).trans_eq (by ring)

theorem rankGap_eq_sum (L : Layers X) (j : ℕ) :
    L.rankGap j = ∑ D ∈ L.sets.filter (fun D => D.card = j), (D.card : ℝ) * L.weight D := by
  let E := L.sets.filter (fun D => D.card = j)
  let F := L.sets.filter (fun D => j + 1 ≤ D.card)
  have hE : Disjoint E F := by
    rw [Finset.disjoint_left]
    intro D he hf
    have he' := (Finset.mem_filter.mp he).2
    have hf' := (Finset.mem_filter.mp hf).2
    omega
  have hs : L.sets.filter (fun D => j ≤ D.card) = E ∪ F := by
    ext D
    simp only [E,F,Finset.mem_union,Finset.mem_filter]
    constructor
    · intro ⟨hm,hD⟩
      rcases Nat.eq_or_lt_of_le hD with h | h
      · exact Or.inl ⟨hm,h.symm⟩
      · exact Or.inr ⟨hm,h⟩
    · rintro (⟨hm,h⟩ | ⟨hm,h⟩)
      · exact ⟨hm,h.ge⟩
      · exact ⟨hm,(Nat.le_succ j).trans h⟩
  unfold rankGap rankValue
  rw [hs, Finset.sum_union hE, add_sub_cancel_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D hD
  rw [(Finset.mem_filter.mp hD).2]

theorem rankGap_nonneg (L : Layers X) (j : ℕ) : 0 ≤ L.rankGap j := by
  rw [rankGap_eq_sum]
  exact Finset.sum_nonneg fun D _ => mul_nonneg (Nat.cast_nonneg _) (L.nn D)

theorem exists_rank_of_rankGap_pos (L : Layers X) {j : ℕ} (h : 0 < L.rankGap j) :
    ∃ D ∈ L.sets, D.card = j := by
  by_contra hn
  have hE : (L.sets.filter (fun D => D.card = j)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro D hD
    exact hn ⟨D, (Finset.mem_filter.mp hD).1, (Finset.mem_filter.mp hD).2⟩
  rw [rankGap_eq_sum, hE, Finset.sum_empty] at h
  exact (lt_irrefl _ h)

theorem rankGap_eq_weight (L : Layers X) {D : Finset X} (hD : D ∈ L.sets) :
    L.rankGap D.card = (D.card : ℝ) * L.weight D := by
  rw [rankGap_eq_sum]
  have hm : D ∈ L.sets.filter (fun E => E.card = D.card) := Finset.mem_filter.mpr ⟨hD,rfl⟩
  apply Finset.sum_eq_single_of_mem D hm
  intro E hE hNE
  obtain ⟨he,hcard⟩ := Finset.mem_filter.mp hE
  exact (hNE (Finset.Subset.antisymm (L.below he hD hcard.le) (L.below hD he hcard.ge))).elim

theorem sum_rankGap_probability (x : EFin X) {m : ℕ} (hm : x.val.support.ncard ≤ m) :
    ∑ j ∈ Finset.Icc 1 m, (probabilityLayers x).rankGap j = 1 := by
  simp_rw [rankGap_eq_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun D hD => ?_).trans (probabilityLayers_mass x)
  have hcard : D.card ∈ Finset.Icc 1 m :=
    Finset.mem_Icc.mpr ⟨(probabilityLayers x).inhabited D hD |>.card_pos,
      (probabilityLayers_rank_le x hD).trans hm⟩
  rw [Finset.sum_eq_single_of_mem D.card hcard]
  · rw [ite_eq_left rfl]
  · intro i _ hi
    rw [ite_eq_right (Ne.symm hi)]

theorem rankLabel_mem (L : Layers X) {j : ℕ} (h : 0 < L.rankGap j) :
    L.rankLabel j ∈ L.sets := by
  rw [rankLabel, dite_eq_left h]
  exact (L.exists_rank_of_rankGap_pos h).choose_spec.1

theorem rankLabel_card (L : Layers X) {j : ℕ} (h : 0 < L.rankGap j) :
    (L.rankLabel j).card = j := by
  rw [rankLabel, dite_eq_left h]
  exact (L.exists_rank_of_rankGap_pos h).choose_spec.2

theorem rankGap_eq_rankLabel_weight (L : Layers X) {j : ℕ} (h : 0 < L.rankGap j) :
    L.rankGap j = j * L.weight (L.rankLabel j) := by
  simpa only [L.rankLabel_card h] using L.rankGap_eq_weight (L.rankLabel_mem h)

theorem not_mem_all_windows_of_le (x : EFin X) {m : ℕ} (hm : x.val.support.ncard ≤ m)
    {δ : ℝ} (hδ : (m : ℝ) * δ = 1 / 20) (t : ℕ → ℝ)
    (ht : ∀ j ∈ Finset.Icc 1 m, t j ≤ 6 * δ) :
    ¬ ∀ j ∈ Finset.Icc 1 m, |t j - (probabilityLayers x).rankGap j| < 3 * δ := by
  intro h
  have he (j : ℕ) (hj : j ∈ Finset.Icc 1 m) :
      (probabilityLayers x).rankGap j ≤ 9 * δ := by
    linarith [(abs_lt.mp (h j hj)).1, ht j hj]
  have hs := Finset.sum_le_sum he
  rw [sum_rankGap_probability x hm, Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega,
    nsmul_eq_mul] at hs
  nlinarith

end Layers

open Layers

variable {X : Type*}

theorem gap_eq_rankGap (z : EFin X) (j : ℕ) : gap z j = (probabilityLayers z).rankGap j := rfl

theorem gap_nonneg (z : EFin X) (j : ℕ) : 0 ≤ gap z j := rankGap_nonneg _ j

theorem dist1_nonneg (z z' : EFin X) : 0 ≤ dist1 z z' :=
  finsum_nonneg fun _ => abs_nonneg _

theorem dist1_comm (z z' : EFin X) : dist1 z z' = dist1 z' z := by
  unfold dist1
  congr 1
  funext x
  exact abs_sub_comm _ _

theorem abs_sub_le_dist1 (z z' : EFin X) (a : X) : |z.val a - z'.val a| ≤ dist1 z z' :=
  pointwise_error_le z z' a

theorem abs_gap_sub_le (z z' : EFin X) (j : ℕ) :
    |gap z j - gap z' j| ≤ 2 * j * dist1 z z' := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [gap]
  have h := abs_rankGap_sub_le (probabilityLayers z) (probabilityLayers z') hj (dist1_nonneg z z')
    (fun a => by
      rw [probabilityLayers_profile, probabilityLayers_profile]
      exact abs_sub_le_dist1 z z' a)
  exact h

theorem sum_gap (z : EFin X) {N : ℕ} (hN : z.val.support.ncard ≤ N) :
    ∑ j ∈ Finset.Icc 1 N, gap z j = 1 :=
  sum_rankGap_probability z hN

theorem heavySet_card (z : EFin X) {j : ℕ} (h : 0 < gap z j) : (heavySet z j).card = j :=
  rankLabel_card _ h

theorem heavy (z z' : EFin X) {j : ℕ} (hj : 0 < j) (h : dist1 z z' < gap z j / (2 * j)) :
    0 < gap z' j ∧ heavySet z j = heavySet z' j := by
  set ε := dist1 z z'
  have hε : 0 ≤ ε := dist1_nonneg z z'
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hgz : 0 < gap z j := by
    have := hε.trans_lt h
    exact (div_pos_iff_of_pos_right (by positivity)).mp this
  have hsmall : 2 * j * ε < gap z j := by
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have hgz' : 0 < gap z' j := by
    have := abs_le.mp (abs_gap_sub_le z z' j)
    linarith [this.1]
  refine ⟨hgz', ?_⟩
  let L := probabilityLayers z
  let M := probabilityLayers z'
  have hw : 2 * ε < L.weight (L.rankLabel j) := by
    have he := L.rankGap_eq_rankLabel_weight hgz
    change gap z j = _ at he
    have : (j : ℝ) * (2 * ε) < j * L.weight (L.rankLabel j) := by nlinarith
    exact lt_of_mul_lt_mul_left this hj'.le
  exact eq_of_card_eq_of_profile_error L M (L.rankLabel_mem hgz) (M.rankLabel_mem hgz')
    ((L.rankLabel_card hgz).trans (M.rankLabel_card hgz').symm) hw (fun a => by
      rw [probabilityLayers_profile, probabilityLayers_profile]
      exact abs_sub_le_dist1 z z' a)

theorem dist1_self (z : EFin X) : dist1 z z = 0 := by
  simp [dist1]

theorem dist1_triangle (z y w : EFin X) : dist1 z w ≤ dist1 z y + dist1 y w := by
  let S := z.property.2.1.toFinset ∪ y.property.2.1.toFinset ∪ w.property.2.1.toFinset
  have hz : z.val.support ⊆ (S : Set X) := by
    intro x hx
    simp [S, hx]
  have hy : y.val.support ⊆ (S : Set X) := by
    intro x hx
    simp [S, hx]
  have hw : w.val.support ⊆ (S : Set X) := by
    intro x hx
    simp [S, hx]
  have hs {a b : EFin X} (ha : a.val.support ⊆ (S : Set X))
      (hb : b.val.support ⊆ (S : Set X)) : dist1 a b = ∑ x ∈ S, |a.val x - b.val x| := by
    unfold dist1
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    by_contra h
    exact hx (by simp [Function.notMem_support.mp (fun h' => h (ha h')),
      Function.notMem_support.mp (fun h' => h (hb h'))])
  rw [hs hz hw, hs hz hy, hs hy hw, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => abs_sub_le _ _ _

section Translate

variable {G : Type*} [Group G] [MulAction G X]

@[simp] theorem translate_apply (g : G) (z : EFin X) (x : X) :
    (translate g z).val x = z.val (g⁻¹ • x) := rfl

theorem translate_mul (g h : G) (z : EFin X) :
    translate (g * h) z = translate g (translate h z) :=
  Subtype.ext (funext fun x => by simp [mul_smul])

theorem translate_one (z : EFin X) : translate (1 : G) z = z :=
  Subtype.ext (funext fun x => by simp)

private theorem rankValue_eq_of_profile (L M : Layers X) (h : L.profile = M.profile) {k : ℕ}
    (hk : 0 < k) : L.rankValue k = M.rankValue k := by
  have := L.abs_rankValue_sub_le M hk le_rfl (fun a => by rw [h, sub_self, abs_zero])
  linarith [abs_nonneg (L.rankValue k - M.rankValue k), abs_le.mp this]

private theorem rankGap_eq_of_profile (L M : Layers X) (h : L.profile = M.profile) (j : ℕ) :
    L.rankGap j = M.rankGap j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [rankGap]
  unfold rankGap
  rw [rankValue_eq_of_profile L M h hj, rankValue_eq_of_profile L M h (Nat.succ_pos j)]

private theorem rankValue_relabel (L : Layers X) (e : X ≃ X) (k : ℕ) :
    (L.relabel e).rankValue k = L.rankValue k := by
  unfold rankValue relabel
  simp only [Finset.filter_map, Finset.sum_map]
  apply Finset.sum_congr
  · ext D
    simp [Equiv.finsetCongr_apply, Finset.card_map]
  · intro D _
    exact congrArg L.weight ((Equiv.symm_apply_eq _).mpr rfl)

private theorem rankGap_relabel (L : Layers X) (e : X ≃ X) (j : ℕ) :
    (L.relabel e).rankGap j = L.rankGap j := by
  unfold rankGap
  rw [rankValue_relabel, rankValue_relabel]

private theorem profile_translate (g : G) (z : EFin X) :
    (probabilityLayers (translate g z)).profile =
      ((probabilityLayers z).relabel (MulAction.toPerm g)).profile := by
  funext a
  rw [relabel_profile, probabilityLayers_profile, probabilityLayers_profile]
  rfl

theorem gap_translate (g : G) (z : EFin X) (j : ℕ) : gap (translate g z) j = gap z j := by
  rw [gap_eq_rankGap, gap_eq_rankGap, rankGap_eq_of_profile _ _ (profile_translate g z),
    rankGap_relabel]

theorem heavySet_translate (g : G) (z : EFin X) (j : ℕ) :
    heavySet (translate g z) j = (heavySet z j).map (MulAction.toPerm g).toEmbedding := by
  let L := probabilityLayers z
  let M := probabilityLayers (translate g z)
  let L' := L.relabel (MulAction.toPerm g)
  by_cases hp : 0 < L.rankGap j
  · have hp' : 0 < M.rankGap j := by
      rw [rankGap_eq_of_profile _ _ (profile_translate g z), rankGap_relabel]
      exact hp
    have hmem : (L.rankLabel j).map (MulAction.toPerm g).toEmbedding ∈ L'.sets :=
      Finset.mem_map.mpr ⟨_, L.rankLabel_mem hp, rfl⟩
    have hpos : 2 * (0 : ℝ) < M.weight (M.rankLabel j) := by
      rw [mul_zero]
      exact M.pos _ (M.rankLabel_mem hp')
    have hc : (M.rankLabel j).card = ((L.rankLabel j).map (MulAction.toPerm g).toEmbedding).card := by
      rw [Finset.card_map, M.rankLabel_card hp', L.rankLabel_card hp]
    exact eq_of_card_eq_of_profile_error M L' (M.rankLabel_mem hp') hmem hc hpos (fun a => by
        rw [profile_translate g z, sub_self, abs_zero])
  · have hp' : ¬ 0 < M.rankGap j := by
      rw [rankGap_eq_of_profile _ _ (profile_translate g z), rankGap_relabel]
      exact hp
    change M.rankLabel j = (L.rankLabel j).map _
    rw [rankLabel, dite_eq_right_iff.mpr (fun h => absurd h hp'), rankLabel,
      dite_eq_right_iff.mpr (fun h => absurd h hp), Finset.map_empty]

theorem dist1_translate (g : G) (z z' : EFin X) :
    dist1 (translate g z) (translate g z') = dist1 z z' := by
  unfold dist1
  exact finsum_comp_equiv (MulAction.toPerm g⁻¹) (f := fun x => |z.val x - z'.val x|)

end Translate

theorem exists_topSet (z : EFin X) : ∀ j : ℕ, ∃ S : Finset X, IsTopSet z j S := by
  intro j
  induction j with
  | zero => exact ⟨∅, by simp [IsTopSet]⟩
  | succ j ih =>
    obtain ⟨S, hS, horder⟩ := ih
    by_cases hall : ∀ x : X, x ∈ S
    · exact ⟨S, ⟨Or.inr ⟨hall, (hS.elim le_of_eq And.right).trans (Nat.le_succ j)⟩, horder⟩⟩
    · have hc : S.card = j := hS.resolve_right fun h => hall h.1
      have hmax : ∃ x ∉ S, ∀ y ∉ S, z.val y ≤ z.val x := by
        let T := z.property.2.1.toFinset \ S
        rcases T.eq_empty_or_nonempty with hT | hT
        · push Not at hall
          obtain ⟨x,hx⟩ := hall
          refine ⟨x,hx,fun y hy => ?_⟩
          have hy' : y ∉ z.val.support := by
            intro hys
            have : y ∈ T := Finset.mem_sdiff.mpr ⟨(Set.Finite.mem_toFinset _).2 hys, hy⟩
            rw [hT] at this
            exact Finset.notMem_empty y this
          rw [Function.notMem_support.mp hy']
          exact z.property.1 x
        · obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image T z.val hT
          refine ⟨x,(Finset.mem_sdiff.mp hx).2, fun y hy => ?_⟩
          by_cases hys : y ∈ z.val.support
          · exact hmax y (Finset.mem_sdiff.mpr ⟨(Set.Finite.mem_toFinset _).2 hys,hy⟩)
          · rw [Function.notMem_support.mp hys]
            exact z.property.1 x
      obtain ⟨x,hx,hmax⟩ := hmax
      refine ⟨insert x S,Or.inl (by rw [Finset.card_insert_of_notMem hx,hc]),?_⟩
      intro a ha b hb
      have hbS : b ∉ S := fun h => hb (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hmax b hbS
      · exact horder a ha b hbS

theorem heavySet_isTopSet (z : EFin X) {j : ℕ} (h : 0 < gap z j) :
    IsTopSet z j (heavySet z j) := by
  refine ⟨Or.inl (heavySet_card z h),?_⟩
  intro a ha b hb
  let L := probabilityLayers z
  have hD : heavySet z j ∈ L.sets := L.rankLabel_mem h
  have hle := L.weight_le_profile_sub hD ha hb
  rw [probabilityLayers_profile] at hle
  linarith [L.pos _ hD]

theorem topSet_spec (z : EFin X) (j : ℕ) : IsTopSet z j (topSet z j) := by
  unfold topSet
  split
  · exact heavySet_isTopSet z ‹_›
  · exact (exists_topSet z j).choose_spec

section Group

variable {G : Type*} [Group G]

theorem matching_topSets (z z' : EFin G) (g : G) {m j : ℕ}
    (hj : j ∈ Finset.Icc 1 m) (t : ℝ) (ht : 6 * delta m ≤ t)
    (hwin : |t - gap z j| < 3 * delta m)
    (hprop : dist1 z (translate g z') < delta m / m) :
    topSet z j = (topSet z' j).map (MulAction.toPerm g).toEmbedding := by
  have hj' : 0 < j := (Finset.mem_Icc.mp hj).1
  have hm : 0 < m := hj'.trans_le (Finset.mem_Icc.mp hj).2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj'
  have hjm : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hj).2
  have hd : 0 < delta m := by unfold delta; positivity
  have hg : 3 * delta m < gap z j := by linarith [(abs_lt.mp hwin).2]
  have hsmall : dist1 z (translate g z') < gap z j / (2 * j) := by
    rw [lt_div_iff₀ (by positivity)] at hprop ⊢
    have hdist := dist1_nonneg z (translate g z')
    nlinarith [mul_le_mul_of_nonneg_right hjm hdist]
  obtain ⟨hpos,hEq⟩ := heavy z (translate g z') hj' hsmall
  rw [gap_translate] at hpos
  rw [topSet,ite_eq_left (by linarith : 0 < gap z j), topSet,ite_eq_left hpos]
  exact hEq.trans (heavySet_translate g z' j)

omit [Group G] in theorem some_window_inactive (z : EFin G) {m : ℕ}
    (hm : 0 < m) (hs : z.val.support.ncard ≤ m) (t : ℕ → ℝ)
    (ht : ∀ j ∈ Finset.Icc 1 m, t j ≤ 6 * delta m) :
    ∃ j ∈ Finset.Icc 1 m, 3 * delta m ≤ |t j - gap z j| := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hd : (m : ℝ) * delta m = 1 / 20 := by
    unfold delta
    field_simp
  by_contra! h
  exact (not_mem_all_windows_of_le z hs hd t ht) h

end Group

end Novikov.Cut
