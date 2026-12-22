module

public import Novikov.SmoothCobordism.Fundamental.Bottom
public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Slide.MorseReverse

@[expose] public section

noncomputable section

open Set Function Filter Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism.HandleHomology

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

theorem subsingleton_relative_univ {X : Type u} [TopologicalSpace X] {A : Set X} (h : A = univ)
    (n : ℕ) : Subsingleton (Relative.Homology ℤ A n) := by
  subst h
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have h0 : x = 0 := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 (mem_supportedIn_univ y)
  subst h0
  exact Submodule.Quotient.mk_zero _

section Triple

variable {X : Type u} [TopologicalSpace X] {E : Type u} [TopologicalSpace E] (p : C(E, X))
  {A M Y : Set X} (hAM : A ⊆ M) (hMY : M ⊆ Y)

include hAM hMY in
theorem subsingleton_of_triple {n : ℕ}
    (h₁ : Subsingleton (Relative.Homology ℤ (sublevelPair p A M) n))
    (h₂ : Subsingleton (Relative.Homology ℤ (sublevelPair p M Y) n)) :
    Subsingleton (Relative.Homology ℤ (sublevelPair p A Y) n) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨w, rfl⟩ := ((shortExact_triple p hAM hMY).exact_middle n z).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim w 0, map_zero]

include hAM hMY in
theorem surjective_tripleIn {n : ℕ}
    (h : Subsingleton (Relative.Homology ℤ (sublevelPair p M Y) n)) :
    Surjective ((tripleIn p (A := A) hMY).homologyMap n) := fun z =>
  ((shortExact_triple p hAM hMY).exact_middle n z).1 (Subsingleton.elim _ _)

include hAM hMY in
theorem injective_tripleOut {n : ℕ}
    (h : Subsingleton (Relative.Homology ℤ (sublevelPair p A M) n)) :
    Injective ((tripleOut p (Y := Y) hAM).homologyMap n) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨w, rfl⟩ := ((shortExact_triple p hAM hMY).exact_middle n z).1 hz
  rw [Subsingleton.elim w 0, map_zero]

end Triple

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

def niceValue (k n : ℕ) : ℝ := (2 * n + 2) / (2 * k + 8)

def niceLevel (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (2 * n + 3) / (2 * k + 8)

def IsNice (η : f.GradientLikeField) : Prop :=
  ∀ n, ∀ p ∈ η.criticalOfIndex n, f p = niceValue k n

theorem exists_nice (ξ : f.GradientLikeField) (hξ : ξ.IsOrdered) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField),
      g.criticalPoints = f.criticalPoints ∧ η.toFun = ξ.toFun ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧ η.IsNice ∧ η.IsOrdered ∧
      ∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x := by
  classical
  set a : c.total → ℝ := fun p =>
    if h : p ∈ f.criticalPoints then niceValue k (ξ.index p h) else 0 with ha
  have hav : ∀ p (h : p ∈ f.criticalPoints), a p = niceValue k (ξ.index p h) :=
    fun p h => dite_eq_left h
  have hD : (0 : ℝ) < 2 * k + 8 := by positivity
  have hmono : ∀ p ∈ f.criticalPoints, ∀ q ∈ f.criticalPoints, p ≠ q →
      (ξ.rightHandSet p ∩ ξ.leftHandSet q).Nonempty → a p < a q := by
    intro p hp q hq hne h
    have hl := hξ (ξ.index p hp) (ξ.index q hq) p q ⟨hp, rfl⟩ ⟨hq, rfl⟩ hne h
    rw [hav p hp, hav q hq]
    have : (ξ.index p hp : ℝ) < ξ.index q hq := by exact_mod_cast hl
    unfold niceValue
    gcongr
  obtain ⟨g, η, hc, hη, hidx, hv, hbd⟩ := ξ.exists_values_fixing a
    (fun p hp => by
      rw [hav p hp]
      have h := ξ.index_le p hp
      have h' : (ξ.index p hp : ℝ) ≤ k + 2 := by exact_mod_cast h
      exact ⟨by unfold niceValue; positivity, (div_lt_one hD).2 (by linarith)⟩)
    hmono
  have hnice : η.IsNice := by
    intro n p hp
    rw [hidx] at hp
    obtain ⟨h, rfl⟩ := hp
    exact (hv p h).trans (hav p h)
  refine ⟨g, η, hc, hη, hidx, hnice, fun l m p q hp hq hne htraj => ?_, hbd⟩
  have hr : η.rightHandSet p = ξ.rightHandSet p := by
    unfold rightHandSet
    rw [hη]
  have hl : η.leftHandSet q = ξ.leftHandSet q := by
    unfold leftHandSet
    rw [hη]
  rw [hr, hl] at htraj
  rw [hidx] at hp hq
  exact hξ l m p q hp hq hne htraj

theorem niceLevel_nonneg (n : ℕ) : 0 ≤ niceLevel k n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact div_nonneg (by positivity) (by positivity)

theorem niceLevel_lt_niceValue (n : ℕ) : niceLevel k n < niceValue k n := by
  cases n with
  | zero => exact div_pos (by positivity) (by positivity)
  | succ n =>
    change (2 * (n : ℝ) + 3) / (2 * k + 8) < (2 * ((n + 1 : ℕ) : ℝ) + 2) / (2 * k + 8)
    gcongr ?_ / _
    push_cast
    linarith

theorem niceValue_lt_niceLevel (n : ℕ) : niceValue k n < niceLevel k (n + 1) := by
  change (2 * (n : ℝ) + 2) / (2 * k + 8) < (2 * n + 3) / (2 * k + 8)
  gcongr ?_ / _
  linarith

theorem niceLevel_strictMono : StrictMono (niceLevel k) :=
  strictMono_nat_of_lt_succ fun n => (niceLevel_lt_niceValue n).trans (niceValue_lt_niceLevel n)

theorem niceLevel_le_one {n : ℕ} (hn : n ≤ k + 3) : niceLevel k n ≤ 1 := by
  refine (niceLevel_strictMono.monotone hn).trans ?_
  change (2 * ((k + 2 : ℕ) : ℝ) + 3) / (2 * k + 8) ≤ 1
  rw [div_le_one (by positivity)]
  push_cast
  linarith

theorem niceValue_ne_niceLevel (m n : ℕ) : niceValue k m ≠ niceLevel k n := by
  intro h
  rcases lt_or_ge m n with hmn | hmn
  · exact ((niceValue_lt_niceLevel (k := k) m).trans_le
      (niceLevel_strictMono.monotone hmn)).ne h
  · exact ((niceLevel_strictMono.monotone hmn).trans_lt
      (niceLevel_lt_niceValue (k := k) m)).ne' h

theorem IsNice.value_eq {ξ : f.GradientLikeField} (hξ : ξ.IsNice) {p : c.total}
    (hp : p ∈ f.criticalPoints) : f p = niceValue k (ξ.index p hp) :=
  hξ _ p ⟨hp, rfl⟩

theorem IsNice.ne_niceLevel {ξ : f.GradientLikeField} (hξ : ξ.IsNice) {p : c.total}
    (hp : p ∈ f.criticalPoints) (n : ℕ) : f p ≠ niceLevel k n := by
  rw [hξ.value_eq hp]
  exact niceValue_ne_niceLevel _ _

theorem IsNice.mem_slab {ξ : f.GradientLikeField} (hξ : ξ.IsNice) {p : c.total}
    (hp : p ∈ f.criticalPoints) {n : ℕ}
    (h : f p ∈ Ioo (niceLevel k n) (niceLevel k (n + 1))) : p ∈ ξ.criticalOfIndex n := by
  refine ⟨hp, ?_⟩
  rw [hξ.value_eq hp] at h
  refine le_antisymm (Nat.lt_succ_iff.1 ?_) ?_
  · by_contra hlt
    exact absurd ((niceLevel_strictMono.monotone (not_lt.1 hlt)).trans_lt
      (niceLevel_lt_niceValue _)) (not_lt.2 h.2.le)
  · by_contra hlt
    exact absurd ((niceValue_lt_niceLevel _).trans_le
      (niceLevel_strictMono.monotone (not_le.1 hlt))) (not_lt.2 h.1.le)

section Cover

variable {ξ : f.GradientLikeField} {E : Type u} [TopologicalSpace E] {π : Type u} [Group π]
  [MulAction π E] [ContinuousConstSMul π E] (P : C(E, c.total)) (hP : IsQuotientCoveringMap P π)
  (hπ : ∀ (g : π) x, P (g • x) = P x)

include hP in
theorem IsNice.handleBasis (hξ : ξ.IsNice) {n : ℕ} (hn : 2 ≤ n) (hnk : n + 1 ≤ k + 3) :
    HandleBasis P hπ (f ⁻¹' Iic (niceLevel k n)) (f ⁻¹' Iic (niceLevel k (n + 1))) n
      {q // q ∈ f.criticalPoints ∧ f q ∈ Ioo (niceLevel k n) (niceLevel k (n + 1))} :=
  handleBasis_sublevel ξ.speedFlow P hP hπ hn (niceLevel_nonneg n)
    (niceLevel_strictMono n.lt_succ_self) (niceLevel_le_one hnk)
    (fun _ hq => ⟨hξ.ne_niceLevel hq _, hξ.ne_niceLevel hq _⟩) fun _ hq h => hξ.mem_slab hq h

include hP hπ in
theorem IsNice.subsingleton_slab (hξ : ξ.IsNice) {n : ℕ} (hnk : n + 1 ≤ k + 3)
    (h01 : n < 2 → ξ.criticalOfIndex n = ∅) {i : ℕ} (hi : i ≠ n) :
    Subsingleton (Relative.Homology ℤ
      (sublevelPair P (f ⁻¹' Iic (niceLevel k n)) (f ⁻¹' Iic (niceLevel k (n + 1)))) i) := by
  rcases lt_or_ge n 2 with h | h
  · have : IsEmpty {q // q ∈ f.criticalPoints ∧
        f q ∈ Ioo (niceLevel k n) (niceLevel k (n + 1))} :=
      ⟨fun q => (h01 h).le (hξ.mem_slab q.2.1 q.2.2)⟩
    have H := handleBasis_sublevel ξ.speedFlow P hP hπ (l := i + 2) (by omega)
      (niceLevel_nonneg (k := k) n) (niceLevel_strictMono n.lt_succ_self) (niceLevel_le_one hnk)
      (fun _ hq => ⟨hξ.ne_niceLevel hq _, hξ.ne_niceLevel hq _⟩)
      fun q hq hm => ((h01 h).le (hξ.mem_slab hq hm)).elim
    exact H.1 i (by omega)
  · exact (hξ.handleBasis P hP hπ h hnk).1 i hi

include hP hπ in
theorem IsNice.subsingleton_slabs (hξ : ξ.IsNice) (h01 : ∀ n < 2, ξ.criticalOfIndex n = ∅)
    {j m : ℕ} (hjm : j ≤ m) (hmk : m ≤ k + 3) {i : ℕ} (hi : i < j ∨ m ≤ i) :
    Subsingleton (Relative.Homology ℤ
      (sublevelPair P (f ⁻¹' Iic (niceLevel k j)) (f ⁻¹' Iic (niceLevel k m))) i) := by
  induction m, hjm using Nat.le_induction with
  | base =>
    exact subsingleton_relative_univ (eq_univ_of_forall fun x => x.2) i
  | succ m hjm ih =>
    have hsub : ∀ {a b : ℕ}, a ≤ b →
        f ⁻¹' Iic (niceLevel k a) ⊆ f ⁻¹' Iic (niceLevel k b) := fun h =>
      preimage_mono (Iic_subset_Iic.2 (niceLevel_strictMono.monotone h))
    exact subsingleton_of_triple P (hsub hjm) (hsub m.le_succ)
      (ih (by omega) (by omega))
      (hξ.subsingleton_slab P hP hπ hmk (fun h => h01 m h) (by omega))

include hP hπ in
theorem IsNice.subsingleton_top (hξ : ξ.IsNice) (i : ℕ) :
    Subsingleton (Relative.Homology ℤ
      (sublevelPair P (f ⁻¹' Iic (niceLevel k (k + 3))) (f ⁻¹' Iic 1)) i) := by
  have hlt : niceLevel k (k + 3) < 1 := by
    change (2 * ((k + 2 : ℕ) : ℝ) + 3) / (2 * k + 8) < 1
    rw [div_lt_one (by positivity)]
    push_cast
    linarith
  have hno : ∀ q ∈ f.criticalPoints, f q ∉ Ioo (niceLevel k (k + 3)) 1 := by
    intro q hq h
    have h1 := hξ.value_eq hq
    have h2 := ξ.index_le q hq
    have h3 : niceValue k (ξ.index q hq) < niceLevel k (k + 3) :=
      (niceValue_lt_niceLevel _).trans_le (niceLevel_strictMono.monotone (by omega))
    exact absurd h.1 (not_lt.2 (h1 ▸ h3.le))
  have : IsEmpty {q // q ∈ f.criticalPoints ∧ f q ∈ Ioo (niceLevel k (k + 3)) 1} :=
    ⟨fun q => hno q.1 q.2.1 q.2.2⟩
  have H := handleBasis_sublevel ξ.speedFlow P hP hπ (l := i + 2) (by omega)
    (niceLevel_nonneg (k := k) (k + 3)) hlt le_rfl
    (fun q hq => ⟨hξ.ne_niceLevel hq _, (Rearrange.mem_Ioo_of_mem_criticalPoints hq).2.ne⟩)
    fun q hq hm => (hno q hq hm).elim
  exact H.1 i (by omega)

include hP hπ in
theorem IsNice.surjective_sublevel (hξ : ξ.IsNice) (h01 : ∀ n < 2, ξ.criticalOfIndex n = ∅)
    {l : ℕ} (hl : l + 1 ≤ k + 3) :
    Surjective ((tripleIn P (A := f ⁻¹' Iic (niceLevel k 0))
      (M := f ⁻¹' Iic (niceLevel k (l + 1))) (Y := f ⁻¹' Iic 1)
      (preimage_mono (Iic_subset_Iic.2 (niceLevel_le_one hl)))).homologyMap l) := by
  have hsub : ∀ {a b : ℕ}, a ≤ b →
      f ⁻¹' Iic (niceLevel k a) ⊆ f ⁻¹' Iic (niceLevel k b) := fun h =>
    preimage_mono (Iic_subset_Iic.2 (niceLevel_strictMono.monotone h))
  refine surjective_tripleIn P (hsub (Nat.zero_le _)) _ ?_
  exact subsingleton_of_triple P (hsub hl)
    (preimage_mono (Iic_subset_Iic.2 (niceLevel_le_one le_rfl)))
    (hξ.subsingleton_slabs P hP hπ h01 hl le_rfl (Or.inl (Nat.lt_succ_self l)))
    (hξ.subsingleton_top P hP hπ l)

include hP hπ in
theorem IsNice.injective_slab (hξ : ξ.IsNice) (h01 : ∀ n < 2, ξ.criticalOfIndex n = ∅)
    {l : ℕ} (hl : l ≤ k + 3) :
    Injective ((tripleOut P (A := f ⁻¹' Iic (niceLevel k 0))
      (M := f ⁻¹' Iic (niceLevel k l)) (Y := f ⁻¹' Iic (niceLevel k (l + 1)))
      (preimage_mono (Iic_subset_Iic.2
        (niceLevel_strictMono.monotone (Nat.zero_le _))))).homologyMap l) :=
  injective_tripleOut P _
    (preimage_mono (Iic_subset_Iic.2 (niceLevel_strictMono.monotone l.le_succ)))
    (hξ.subsingleton_slabs P hP hπ h01 (Nat.zero_le _) hl (Or.inr le_rfl))

end Cover

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
