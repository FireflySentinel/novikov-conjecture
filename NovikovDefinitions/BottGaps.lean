module

public import Mathlib
public import NovikovDefinitions.Positions

@[expose] public section

noncomputable section
open scoped Classical

namespace Novikov.Cut

structure Layers (G : Type*) where
  sets : Finset (Finset G)
  weight : Finset G → ℝ
  pos : ∀ F ∈ sets, 0 < weight F
  zero : ∀ F ∉ sets, weight F = 0
  inhabited : ∀ F ∈ sets, F.Nonempty
  chain : ∀ A ∈ sets, ∀ B ∈ sets, A ⊆ B ∨ B ⊆ A

namespace Layers

variable {G : Type*}
variable (u : Layers G)

def profile (g : G) := ∑ F ∈ u.sets, if g ∈ F then u.weight F else 0

def empty (G : Type*) : Layers G where
  sets := ∅
  weight _ := 0
  pos := by simp
  zero := by simp
  inhabited := by simp
  chain := by simp

variable {F : Finset G} {t : ℝ}

def adjoin (hF : F.Nonempty) (h : ∀ A ∈ u.sets, A ⊂ F) (ht : 0 < t) : Layers G where
  sets := insert F u.sets
  weight A := if A = F then t else u.weight A
  pos := by
    intro A hA
    split
    · exact ht
    · rename_i hne
      exact u.pos A ((Finset.mem_insert.mp hA).resolve_left hne)
  zero := by
    intro A hA
    simp only [Finset.mem_insert,not_or] at hA
    rw [ite_eq_right hA.1,u.zero _ hA.2]
  inhabited := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl|ha
    · exact hF
    exact u.inhabited A ha
  chain := by
    intro A hA B hB
    rcases Finset.mem_insert.mp hA with rfl|ha <;> rcases Finset.mem_insert.mp hB with rfl|hb
    · exact Or.inl (Finset.Subset.refl _)
    · exact Or.inr (h _ hb).1
    · exact Or.inl (h _ ha).1
    exact u.chain A ha B hb

variable {X : Type*}

def probabilityLayers (x : EFin X) : Layers X := by
  have nn (u : Layers X) (A : Finset X) : 0 ≤ u.weight A := by
    by_cases ha : A ∈ u.sets
    · exact (u.pos _ ha).le
    rw [u.zero _ ha]
  have weight_le (u : Layers X) {F : Finset X} {g : X} (hF : F ∈ u.sets) (hg : g ∈ F) : u.weight F ≤ u.profile g := by
    have h := Finset.single_le_sum (f:=fun S => if g ∈ S then u.weight S else 0)
      (fun S _ => ite_nonneg (nn u S) le_rfl) hF
    rwa [ite_eq_left hg] at h
  have subset_supp (u : Layers X) {A : Finset X} (hA : A ∈ u.sets) : (A : Set X) ⊆ u.profile.support :=
    fun _ hg => ((u.pos _ hA).trans_le (weight_le u hA hg)).ne'
  have adjoin_profile (u : Layers X) {F : Finset X} {t : ℝ} (hF : F.Nonempty) (h : ∀ A ∈ u.sets, A ⊂ F) (ht : 0 < t) (g : X) :
      (u.adjoin hF h ht).profile g = (if g ∈ F then t else 0) + u.profile g := by
    have hn : F ∉ u.sets := fun hh => (h F hh).2 (Finset.Subset.refl _)
    simp only [profile,adjoin,Finset.sum_insert hn,ite_true]
    congr 1
    exact Finset.sum_congr rfl fun A ha => by
      rw [ite_eq_right (show A ≠ F from fun he => hn (he ▸ ha))]
  have exists_profile (x : X → ℝ) (hn : ∀ g, 0 ≤ x g) (hf : x.support.Finite) :
      ∃ u : Layers X, u.profile = x := by
    suffices h : ∀ (n : ℕ) (x : X → ℝ), (∀ g, 0 ≤ x g) → x.support.Finite →
        x.support.ncard ≤ n → ∃ u : Layers X, u.profile = x from h _ x hn hf le_rfl
    clear x hn hf
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hn hf hc
      let F := hf.toFinset
      have mem (i : X) : i ∈ F ↔ x i ≠ 0 := Set.Finite.mem_toFinset hf
      rcases F.eq_empty_or_nonempty with hF|hF
      · refine ⟨empty X,funext fun i => ?_⟩
        have hx : x i = 0 := by
          by_contra h
          simpa [hF] using (mem i).mpr h
        simp [empty,profile,hx]
      obtain ⟨g,hg,hmin⟩ := Finset.exists_min_image F x hF
      have ht := (hn g).lt_of_ne ((mem g).mp hg).symm
      let y := fun i => x i - (if i ∈ F then x g else 0)
      have hy (i : X) : 0 ≤ y i := by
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
      have hsub (A : Finset X) (ha : A ∈ u.sets) : A ⊂ F := by
        have he := subset_supp u ha
        rw [hu] at he
        exact ⟨fun i hi => (mem i).mpr (hs (he hi)),fun h => he (h hg) hz⟩
      refine ⟨u.adjoin hF hsub ht,funext fun i => ?_⟩
      rw [adjoin_profile,hu]
      exact add_sub_cancel _ _
  exact (exists_profile x.val x.property.1 x.property.2.1).choose

def rankValue (L : Layers X) (k : ℕ) : ℝ :=
  ∑ D ∈ L.sets.filter (fun D => k ≤ D.card), L.weight D

def rankGap (L : Layers X) (j : ℕ) : ℝ := j * (L.rankValue j - L.rankValue (j+1))

def rankLabel (L : Layers X) (j : ℕ) : Finset X :=
  if h : 0 < L.rankGap j then (show ∃ D ∈ L.sets, D.card = j from by
    have rankGap_eq_sum (L : Layers X) (j : ℕ) :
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
    have exists_rank_of_rankGap_pos (L : Layers X) {j : ℕ} (h : 0 < L.rankGap j) :
        ∃ D ∈ L.sets, D.card = j := by
      by_contra hn
      have hE : (L.sets.filter (fun D => D.card = j)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro D hD
        exact hn ⟨D, (Finset.mem_filter.mp hD).1, (Finset.mem_filter.mp hD).2⟩
      rw [rankGap_eq_sum, hE, Finset.sum_empty] at h
      exact (lt_irrefl _ h)
    exact exists_rank_of_rankGap_pos L h).choose else ∅

end Layers

open Layers

variable {X : Type*}

def mass (z : EFin X) (k : ℕ) : ℝ := (probabilityLayers z).rankValue k

def gap (z : EFin X) (j : ℕ) : ℝ := j * (mass z j - mass z (j+1))

def heavySet (z : EFin X) (j : ℕ) : Finset X := (probabilityLayers z).rankLabel j

def IsTopSet (z : EFin X) (j : ℕ) (S : Finset X) : Prop :=
  (S.card = j ∨ (∀ x, x ∈ S) ∧ S.card ≤ j) ∧
    ∀ a ∈ S, ∀ b ∉ S, z.val b ≤ z.val a

def topSet (z : EFin X) (j : ℕ) : Finset X :=
  if 0 < gap z j then heavySet z j else (show ∃ S : Finset X, IsTopSet z j S from by
    have exists_topSet (z : EFin X) : ∀ j : ℕ, ∃ S : Finset X, IsTopSet z j S := by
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
    exact exists_topSet z j).choose

def delta (m : ℕ) : ℝ := 1 / (20 * (m : ℝ))

end Novikov.Cut
