module

public import Novikov.WallSurgery.Odd.LagrangianEvenDefs
public import Novikov.LefschetzDuality.Statements
public import Novikov.HomotopySphere.EvenSurgery.Orthogonality
public import Novikov.HomotopySphere.EvenSurgery.Naturality

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.SingularHomology.BarycentricSubdivision
open scoped unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.LefschetzDuality
open Novikov.HomotopySphere.EvenSurgery

universe u

theorem nonempty_chartedSpace_of_isLocalHomeomorph {H X X' : Type*} [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace X'] [Nonempty (ChartedSpace H X)] {p : X' → X}
    (hp : IsLocalHomeomorph p) : Nonempty (ChartedSpace H X') := by
  obtain ⟨c⟩ := ‹Nonempty (ChartedSpace H X)›
  let : ChartedSpace X X' :=
    { atlas := range fun x => (hp x).choose
      chartAt := fun x => (hp x).choose
      mem_chart_source := fun x => (hp x).choose_spec.1
      chart_mem_atlas := fun x => mem_range_self x }
  exact ⟨ChartedSpace.comp H X X'⟩

theorem isCollaredManifold_of_isLocalHomeomorph {X X' : Type*} [TopologicalSpace X]
    [TopologicalSpace X'] {n : ℕ} {A : Set X} (hX : IsCollaredManifold n A) {p : X' → X}
    (h₁ : IsLocalHomeomorph (A.restrictPreimage p))
    (h₂ : IsLocalHomeomorph (Aᶜ.restrictPreimage p)) (C : Collar (p ⁻¹' A)) :
    IsCollaredManifold n (p ⁻¹' A) := by
  have := hX.interiorCharts
  have := hX.boundaryCharts
  exact ⟨⟨C.map, C.closedEmbedding, C.zero, C.open_initial⟩,
    nonempty_chartedSpace_of_isLocalHomeomorph h₂,
    nonempty_chartedSpace_of_isLocalHomeomorph h₁⟩

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] {A : Set X}

theorem relativeClass_eq_of_sub_mem {m : ℕ} {c c' : Chains ℤ X m}
    (hc : (supportedComplex ℤ A).projection.f m c ∈ (Relative.complex ℤ A).cycles m)
    (hc' : (supportedComplex ℤ A).projection.f m c' ∈ (Relative.complex ℤ A).cycles m)
    (h : c - c' ∈ LinearMap.range (boundary ℤ m) ⊔ supportedIn ℤ A m) :
    (Relative.complex ℤ A).cycleClass _ hc = (Relative.complex ℤ A).cycleClass _ hc' := by
  refine ((Relative.complex ℤ A).cycleClass_eq_iff hc hc').2 ?_
  obtain ⟨a, ⟨b, rfl⟩, r, hr, e⟩ := Submodule.mem_sup.1 h
  have h₁ : (supportedComplex ℤ A).projection.f m (c - c') ∈
      (Relative.complex ℤ A).boundaries m :=
    (supportedComplex ℤ A).projection_mem_boundaries.2 ⟨b, by
      rw [← e]
      change boundary ℤ m b + r - boundary ℤ m b ∈ supportedIn ℤ A m
      rwa [add_sub_cancel_left]⟩
  exact Eq.mp (congrArg (· ∈ (Relative.complex ℤ A).boundaries m) (map_sub _ _ _)) h₁

theorem supportedIn_inf_sup {Z : Type*} [TopologicalSpace Z] {S P Q : Set Z} {m : ℕ}
    {c : Chains ℤ Z m} (hc : c ∈ supportedIn ℤ S m)
    (h : c ∈ supportedIn ℤ P m ⊔ supportedIn ℤ Q m) :
    c ∈ supportedIn ℤ (S ∩ P) m ⊔ supportedIn ℤ (S ∩ Q) m := by
  have h' : c ∈ Chains.supported ℤ (simplicesIn P m ∪ simplicesIn Q m) := by
    rw [Chains.supported_union]
    exact h
  have k : ∀ T : Set Z, simplicesIn (S ∩ T) m = simplicesIn S m ∩ simplicesIn T m := fun T => by
    ext τ
    exact forall_and
  have : c ∈ Chains.supported ℤ (simplicesIn (S ∩ P) m ∪ simplicesIn (S ∩ Q) m) := by
    rw [k, k, ← inter_union_distrib_left]
    change c ∈ Finsupp.supported ℤ ℤ _
    rw [Finsupp.supported_inter]
    exact ⟨hc, h'⟩
  rwa [Chains.supported_union] at this

theorem iterate_preserves_supportedIn {Z : Type*} [TopologicalSpace Z] {S : Set Z} {m : ℕ} (i : ℕ)
    {c : Chains ℤ Z m} (hc : c ∈ supportedIn ℤ S m) : iterate ℤ i m c ∈ supportedIn ℤ S m := by
  induction i with
  | zero => exact hc
  | succ i ih =>
    rw [BarycentricSubdivision.iterate_succ]
    exact subdivide_supported ℤ S m ih

theorem capAt_mem_supportedIn {Z : Type*} [TopologicalSpace Z] {S : Set Z} {p q r : ℕ}
    (h : p + q = r) (φ : LefschetzDuality.Cochain ℤ Z q) {c : Chains ℤ Z r}
    (hc : c ∈ supportedIn ℤ S r) : capAt ℤ p q r h φ c ∈ supportedIn ℤ S p := by
  rw [← range_push_inclusion] at hc
  obtain ⟨c', rfl⟩ := hc
  rw [cap_push]
  exact push_inclusion_mem ℤ S _

theorem capAt_coboundary_mem {Z : Type u} [TopologicalSpace Z] (p k m : ℕ)
    (h : p + (k + 1) = m + 1) (χ : LefschetzDuality.Cochain ℤ Z k) (c : Chains ℤ Z (m + 1))
    (S K : Set Z) (hχ : ∀ a ∈ supportedIn ℤ K k, χ a = 0)
    (hc : Chains.boundary ℤ m c ∈ supportedIn ℤ S m ⊔ supportedIn ℤ K m) :
    capAt ℤ p (k + 1) (m + 1) h (coboundary ℤ k χ) c ∈
      LinearMap.range (Chains.boundary ℤ p) ⊔ supportedIn ℤ S p := by
  let := trivialDeck Z
  have : ContinuousConstSMul PUnit.{1} Z := ⟨fun _ => continuous_id⟩
  have hpk : p + k = m := by omega
  have e := groupCapAt_boundary_succ (R := ℤ) (π := PUnit.{1}) (E := Z) hpk
    (trivialCochain ℤ k χ) c
  rw [trivialCochain_comp_boundary] at e
  simp only [groupCapAt_trivialCochain] at e
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hc
  have h₁ : capAt ℤ p k m hpk χ (Chains.boundary ℤ m c) ∈ supportedIn ℤ S p := by
    rw [← hab, map_add, cap_eq_zero K p k m hpk χ hχ b hb, add_zero]
    exact capAt_mem_supportedIn hpk χ ha
  have s := congrArg ((-1 : ℤ) ^ (p + 1) • ·) e
  rw [smul_add, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at s
  have t : capAt ℤ p (k + 1) (m + 1) h (coboundary ℤ k χ) c =
      (-1 : ℤ) ^ (p + 1) • Chains.boundary ℤ p (capAt ℤ (p + 1) k (m + 1) (by omega) χ c) -
        (-1 : ℤ) ^ (p + 1) • capAt ℤ p k m hpk χ (Chains.boundary ℤ m c) := by
    rw [s]
    abel
  rw [t]
  refine sub_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (Submodule.smul_mem _ _ h₁))
  exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)

theorem sub_iterate_mem {Z : Type u} [TopologicalSpace Z] {S P : Set Z} {m : ℕ} (i : ℕ)
    {c : Chains ℤ Z (m + 1)}
    (hc : Chains.boundary ℤ m c ∈ supportedIn ℤ S m ⊔ supportedIn ℤ P m) :
    c - iterate ℤ i (m + 1) c ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔
      (supportedIn ℤ S (m + 1) ⊔ supportedIn ℤ P (m + 1)) := by
  refine iterate_homotopic_two ℤ i (P := S) (Q := P) (c := c) fun a e => ?_
  obtain rfl : m = a := by omega
  exact hc

theorem mem_boundaries_of_push {j : C(N, X)} (hj : IsOpenEmbedding j) {K : Set N}
    (hK : IsCompact (j '' K)) [T2Space X] {m : ℕ} {d : Chains ℤ N (m + 1)}
    (hd : Chains.boundary ℤ m d ∈ supportedIn ℤ (j ⁻¹' A) m ⊔ supportedIn ℤ Kᶜ m)
    {e : Chains ℤ X (m + 2)} {a b : Chains ℤ X (m + 1)} (ha : a ∈ supportedIn ℤ A (m + 1))
    (hb : b ∈ supportedIn ℤ (j '' K)ᶜ (m + 1))
    (h : push ℤ j (m + 1) d = boundary ℤ (m + 1) e + a + b) :
    d ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔
      (supportedIn ℤ (j ⁻¹' A) (m + 1) ⊔ supportedIn ℤ Kᶜ (m + 1)) := by
  obtain ⟨i, hi⟩ := eventually_iterate_two ℤ (P := range j) (Q := (j '' K)ᶜ) hj.isOpen_range
    hK.isClosed.isOpen_compl (c := e) (by
      have : range j ∪ (j '' K)ᶜ = univ := eq_univ_of_forall fun y => by
        by_cases hy : y ∈ j '' K
        · exact Or.inl (image_subset_range _ _ hy)
        · exact Or.inr hy
      rw [this]
      exact mem_supportedIn_univ _)
  obtain ⟨e₁, he₁, e₂, he₂, hee⟩ := Submodule.mem_sup.1 hi
  rw [← range_push_inclusion] at he₁
  obtain ⟨e₀, he₀⟩ : e₁ ∈ LinearMap.range (push ℤ j (m + 2)) := by
    rw [range_push_inclusion] at he₁
    have := map_supportedIn ℤ j hj.isInducing (A := univ) (n := m + 2)
    rw [image_univ] at this
    rw [← this] at he₁
    obtain ⟨x, -, hx⟩ := he₁
    exact ⟨x, hx⟩
  set r := iterate ℤ i (m + 1) d - boundary ℤ (m + 1) e₀ with hr
  have hpush : push ℤ j (m + 1) r =
      boundary ℤ (m + 1) e₂ + iterate ℤ i (m + 1) a + iterate ℤ i (m + 1) b := by
    rw [hr, map_sub, ← iterate_push, h, map_add, map_add, iterate_boundary, ← hee, map_add,
      push_boundary, he₀]
    abel
  have hrange : push ℤ j (m + 1) r ∈ supportedIn ℤ (range j) (m + 1) := by
    rw [← image_univ, ← map_supportedIn ℤ j hj.isInducing]
    exact Submodule.mem_map_of_mem (mem_supportedIn_univ _)
  have hsum : push ℤ j (m + 1) r ∈
      supportedIn ℤ A (m + 1) ⊔ supportedIn ℤ (j '' K)ᶜ (m + 1) := by
    rw [hpush]
    refine add_mem (add_mem (Submodule.mem_sup_right ?_)
      (Submodule.mem_sup_left ?_)) (Submodule.mem_sup_right ?_)
    · exact (supportedComplex ℤ (j '' K)ᶜ).d_mem he₂
    · exact iterate_preserves_supportedIn i ha
    · exact iterate_preserves_supportedIn i hb
  have hr' : r ∈ supportedIn ℤ (j ⁻¹' A) (m + 1) ⊔ supportedIn ℤ Kᶜ (m + 1) := by
    have h₂ := supportedIn_inf_sup hrange hsum
    have h₃ : supportedIn ℤ (range j ∩ A) (m + 1) ⊔
        supportedIn ℤ (range j ∩ (j '' K)ᶜ) (m + 1) ≤
          (supportedIn ℤ (j ⁻¹' A) (m + 1) ⊔ supportedIn ℤ Kᶜ (m + 1)).map
            (push ℤ j (m + 1)) := by
      rw [Submodule.map_sup, map_supportedIn ℤ j hj.isInducing,
        map_supportedIn ℤ j hj.isInducing, image_preimage_eq_range_inter,
        image_compl_eq_range_sdiff_image hj.injective, Set.sdiff_eq]
    obtain ⟨s, hs, hsr⟩ := h₃ h₂
    rwa [injective_push ℤ j hj.injective (m + 1) hsr] at hs
  have h₁ := sub_iterate_mem i hd
  have : d = (d - iterate ℤ i (m + 1) d) + (boundary ℤ (m + 1) e₀ + r) := by
    rw [hr]
    abel
  rw [this]
  exact add_mem h₁ (add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
    (Submodule.mem_sup_right hr'))

theorem exists_fundamentalFamily_restrictPair [T2Space X] [T2Space N] {j : C(N, X)}
    (hj : IsOpenEmbedding j) {n : ℕ} (μ : FundamentalFamily A n) :
    ∃ μ' : FundamentalFamily (j ⁻¹' A) n, ∀ (K : Set N) (hK : IsCompact K),
      push ℤ j (n + 1) (μ'.chain K hK) - μ.chain (j '' K) (hK.image j.continuous) ∈
        LinearMap.range (boundary ℤ (n + 1)) ⊔
          (supportedIn ℤ A (n + 1) ⊔ supportedIn ℤ (j '' K)ᶜ (n + 1)) := by
  have hK' (K : Set N) (hK : IsCompact K) : IsCompact (j '' K) := hK.image j.continuous
  have key : ∀ (K : Set N) (hK : IsCompact K), ∃ d : Chains ℤ N (n + 1),
      Chains.boundary ℤ n d ∈ supportedIn ℤ (j ⁻¹' A) n ⊔ supportedIn ℤ Kᶜ n ∧
      push ℤ j (n + 1) d - μ.chain (j '' K) (hK' K hK) ∈
        LinearMap.range (boundary ℤ (n + 1)) ⊔
          (supportedIn ℤ A (n + 1) ⊔ supportedIn ℤ (j '' K)ᶜ (n + 1)) := by
    intro K hK
    set c := μ.chain (j '' K) (hK' K hK) with hc
    have hbd : Chains.boundary ℤ n c ∈ supportedIn ℤ A n ⊔ supportedIn ℤ (j '' K)ᶜ n :=
      μ.boundary_mem _ _
    obtain ⟨i, hi⟩ := eventually_iterate_two ℤ (P := range j) (Q := (j '' K)ᶜ) hj.isOpen_range
      (hK' K hK).isClosed.isOpen_compl (c := c) (by
        have : range j ∪ (j '' K)ᶜ = univ := eq_univ_of_forall fun y => by
          by_cases hy : y ∈ j '' K
          · exact Or.inl (image_subset_range _ _ hy)
          · exact Or.inr hy
        rw [this]
        exact mem_supportedIn_univ _)
    obtain ⟨c₁, hc₁, c₂, hc₂, hcc⟩ := Submodule.mem_sup.1 hi
    obtain ⟨d, hd⟩ : c₁ ∈ LinearMap.range (push ℤ j (n + 1)) := by
      have := map_supportedIn ℤ j hj.isInducing (A := univ) (n := n + 1)
      rw [image_univ] at this
      rw [← this] at hc₁
      obtain ⟨x, -, hx⟩ := hc₁
      exact ⟨x, hx⟩
    have hdiff : push ℤ j (n + 1) d - c ∈ LinearMap.range (boundary ℤ (n + 1)) ⊔
        (supportedIn ℤ A (n + 1) ⊔ supportedIn ℤ (j '' K)ᶜ (n + 1)) := by
      have h₁ := sub_iterate_mem i hbd
      have : push ℤ j (n + 1) d - c = -(c - iterate ℤ i (n + 1) c) - c₂ := by
        rw [hd, ← hcc]
        abel
      rw [this]
      exact sub_mem (neg_mem h₁) (Submodule.mem_sup_right (Submodule.mem_sup_right hc₂))
    refine ⟨d, ?_, hdiff⟩
    have hsum : push ℤ j n (Chains.boundary ℤ n d) ∈
        supportedIn ℤ A n ⊔ supportedIn ℤ (j '' K)ᶜ n := by
      rw [push_boundary, hd]
      have h₁ : boundary ℤ n (iterate ℤ i (n + 1) c) ∈
          supportedIn ℤ A n ⊔ supportedIn ℤ (j '' K)ᶜ n := by
        rw [← iterate_boundary]
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hbd
        rw [← hab, map_add]
        exact add_mem (Submodule.mem_sup_left (iterate_preserves_supportedIn i ha))
          (Submodule.mem_sup_right (iterate_preserves_supportedIn i hb))
      rw [← hcc, map_add] at h₁
      have h₂ := sub_mem h₁ (show boundary ℤ n c₂ ∈
          supportedIn ℤ A n ⊔ supportedIn ℤ (j '' K)ᶜ n from
        Submodule.mem_sup_right ((supportedComplex ℤ (j '' K)ᶜ).d_mem hc₂))
      rwa [add_sub_cancel_right] at h₂
    have hrange : push ℤ j n (Chains.boundary ℤ n d) ∈ supportedIn ℤ (range j) n := by
      rw [← image_univ, ← map_supportedIn ℤ j hj.isInducing]
      exact Submodule.mem_map_of_mem (mem_supportedIn_univ _)
    have h₂ := supportedIn_inf_sup hrange hsum
    have h₃ : supportedIn ℤ (range j ∩ A) n ⊔ supportedIn ℤ (range j ∩ (j '' K)ᶜ) n ≤
        (supportedIn ℤ (j ⁻¹' A) n ⊔ supportedIn ℤ Kᶜ n).map (push ℤ j n) := by
      rw [Submodule.map_sup, map_supportedIn ℤ j hj.isInducing,
        map_supportedIn ℤ j hj.isInducing, image_preimage_eq_range_inter,
        image_compl_eq_range_sdiff_image hj.injective, Set.sdiff_eq]
    obtain ⟨s, hs, hsr⟩ := h₃ h₂
    rwa [injective_push ℤ j hj.injective n hsr] at hs
  choose d hd hdc using key
  refine ⟨⟨d, hd, fun K L hK hL hKL => ?_, fun K hK x hx hxA => ?_⟩, hdc⟩
  · have hsub : (j '' L)ᶜ ⊆ (j '' K)ᶜ := compl_subset_compl.2 (image_mono hKL)
    have hbd : Chains.boundary ℤ n (d L hL - d K hK) ∈
        supportedIn ℤ (j ⁻¹' A) n ⊔ supportedIn ℤ Kᶜ n := by
      rw [map_sub]
      refine sub_mem ?_ (hd K hK)
      exact (sup_le_sup_left (supportedComplex_mono (compl_subset_compl.2 hKL) n) _ :
        _ ≤ supportedIn ℤ (j ⁻¹' A) n ⊔ supportedIn ℤ Kᶜ n) (hd L hL)
    have hpush : push ℤ j (n + 1) (d L hL - d K hK) ∈ LinearMap.range (boundary ℤ (n + 1)) ⊔
        (supportedIn ℤ A (n + 1) ⊔ supportedIn ℤ (j '' K)ᶜ (n + 1)) := by
      have h₁ := (sup_le_sup_left (sup_le_sup_left (supportedComplex_mono hsub (n + 1)) _) _ :
        _ ≤ LinearMap.range (boundary ℤ (n + 1)) ⊔
          (supportedIn ℤ A (n + 1) ⊔ supportedIn ℤ (j '' K)ᶜ (n + 1))) (hdc L hL)
      have h₂ := hdc K hK
      have h₃ := (sup_le (sup_le le_sup_left (le_sup_of_le_right le_sup_left))
        (le_sup_of_le_right le_sup_right) :
          LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ A (n + 1) ⊔
            supportedIn ℤ (j '' K)ᶜ (n + 1) ≤ LinearMap.range (boundary ℤ (n + 1)) ⊔
              (supportedIn ℤ A (n + 1) ⊔ supportedIn ℤ (j '' K)ᶜ (n + 1)))
        (μ.sub_mem _ _ (hK' K hK) (hK' L hL) (image_mono hKL))
      have := add_mem (sub_mem h₁ h₂) h₃
      rw [map_sub]
      convert this using 1
      abel
    obtain ⟨y, ⟨e, rfl⟩, s, hs, hys⟩ := Submodule.mem_sup.1 hpush
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hs
    have := mem_boundaries_of_push (A := A) hj (hK' K hK) hbd (e := e) ha hb (by
      rw [← hys, ← hab]
      exact (add_assoc _ _ _).symm)
    rwa [sup_assoc]
  · have hxn : j x ∉ A := hxA
    have hloc := μ.isLocalGenerator _ (hK' K hK) (j x) (mem_image_of_mem _ hx) hxn
    have hA : A ⊆ ({j x}ᶜ : Set X) := fun y hy (h : y = j x) => hxn (h ▸ hy)
    have hKx : (j '' K)ᶜ ⊆ ({j x}ᶜ : Set X) :=
      compl_subset_compl.2 (singleton_subset_iff.2 (mem_image_of_mem _ hx))
    have hdx : (supportedComplex ℤ ({x}ᶜ : Set N)).projection.f (n + 1) (d K hK) ∈
        (Relative.complex ℤ ({x}ᶜ : Set N)).cycles (n + 1) := by
      refine (Subcomplex.projection_mem_cycles _).2 ?_
      refine (sup_le (supportedComplex_mono (fun y hy (h : y = x) => hxA (h ▸ hy)) n)
        (supportedComplex_mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)) n) :
          supportedIn ℤ (j ⁻¹' A) n ⊔ supportedIn ℤ Kᶜ n ≤ supportedIn ℤ {x}ᶜ n) (hd K hK)
    refine (localGenerator_push hj hdx).2 ?_
    refine isLocalGenerator_of_sub_mem hloc ?_
    exact (sup_le_sup_left (sup_le (supportedComplex_mono hA _)
      (supportedComplex_mono hKx _)) _ :
        _ ≤ LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ {j x}ᶜ (n + 1)) (hdc K hK)

end Novikov.WallSurgery.Odd
