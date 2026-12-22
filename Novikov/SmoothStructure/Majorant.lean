module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

open Set Function Topology TopologicalSpace Filter

namespace Novikov

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def FullyNormal (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ 𝒰 : Set (Set Z), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
    ∃ 𝒲 : Set (Set Z), (∀ W ∈ 𝒲, IsOpen W) ∧ ⋃₀ 𝒲 = univ ∧
      ∀ W ∈ 𝒲, ∃ U ∈ 𝒰, ⋃₀ {W' ∈ 𝒲 | (W' ∩ W).Nonempty} ⊆ U

def IsCoverNear (𝒱 : Set (Set Z)) (f g : X → Z) : Prop :=
  ∀ x, ∃ V ∈ 𝒱, f x ∈ V ∧ g x ∈ V

def EqOver (π : C(Y, Z)) (f g : C(X, Y)) (N : Set Z) : Prop :=
  ∀ x, (π (f x) ∈ N ↔ π (g x) ∈ N) ∧ (π (f x) ∈ N → f x = g x)

def EqNear (π : C(Y, Z)) (f g : C(X, Y)) (C : Set Z) : Prop :=
  ∃ N, IsOpen N ∧ C ⊆ N ∧ EqOver π f g N

namespace EqOver

variable {π : C(Y, Z)} {f g h : C(X, Y)} {N P : Set Z}

theorem refl : EqOver π f f N :=
  fun _ => ⟨Iff.rfl, fun _ => rfl⟩

theorem symm (e : EqOver π f g N) : EqOver π g f N :=
  fun x => ⟨(e x).1.symm, fun hx => ((e x).2 ((e x).1.2 hx)).symm⟩

theorem trans (e : EqOver π f g N) (e' : EqOver π g h N) : EqOver π f h N :=
  fun x => ⟨(e x).1.trans (e' x).1, fun hx => ((e x).2 hx).trans ((e' x).2 ((e x).1.1 hx))⟩

theorem mono (e : EqOver π f g N) (hP : P ⊆ N) : EqOver π f g P := fun x => by
  refine ⟨⟨fun hx => ?_, fun hx => ?_⟩, fun hx => (e x).2 (hP hx)⟩
  · rwa [← (e x).2 (hP hx)]
  · rwa [(e x).2 ((e x).1.2 (hP hx))]

theorem sUnion {A : Set (Set Z)} (e : ∀ N ∈ A, EqOver π f g N) : EqOver π f g (⋃₀ A) := by
  intro x
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨N, hN, hx⟩
    exact ⟨N, hN, (e N hN x).1.1 hx⟩
  · rintro ⟨N, hN, hx⟩
    exact ⟨N, hN, (e N hN x).1.2 hx⟩
  · rintro ⟨N, hN, hx⟩
    exact (e N hN x).2 hx

end EqOver

structure MapSheaf (X : Type*) [TopologicalSpace X] (π : C(Y, Z)) where
  mem : C(X, Y) → Set Z → Prop
  mono : ∀ f N P, IsOpen P → P ⊆ N → mem f N → mem f P
  congr : ∀ f g N, IsOpen N → EqOver π f g N → mem f N → mem g N
  paste : ∀ f (A : Set (Set Z)), (∀ N ∈ A, IsOpen N) → (∀ N ∈ A, mem f N) → mem f (⋃₀ A)

namespace MapSheaf

variable {π : C(Y, Z)} (S Sp : MapSheaf X π) {f g : C(X, Y)} {C N : Set Z}

def MemNear (f : C(X, Y)) (C : Set Z) : Prop :=
  ∃ N, IsOpen N ∧ C ⊆ N ∧ S.mem f N

def LocalCriterion (S Sp : MapSheaf X π) (𝒰 : Set (Set Z)) : Prop :=
  ∀ C D V : Set Z, IsClosed C → IsClosed D → (∃ U ∈ 𝒰, D ⊆ U) → IsOpen V → D \ C ⊆ V →
    ∀ f, S.mem f univ → Sp.MemNear f C →
      ∃ g, S.mem g univ ∧ EqNear π g f (C ∪ Vᶜ) ∧ Sp.MemNear g (C ∪ D)

theorem mem_of_local (hN : IsOpen N)
    (h : ∀ z ∈ N, ∃ P, IsOpen P ∧ z ∈ P ∧ S.mem f P) : S.mem f N :=
  have sub : N ⊆ ⋃₀ {P | IsOpen P ∧ S.mem f P} := fun z hz =>
    let ⟨P, hP, hz, hf⟩ := h z hz
    ⟨P, show IsOpen P ∧ S.mem f P from ⟨hP, hf⟩, hz⟩
  S.mono f _ N hN sub (S.paste f {P | IsOpen P ∧ S.mem f P} (fun _ h => h.1) fun _ h => h.2)

end MapSheaf

theorem exists_glue_of_pairwise_disjoint {ι : Type*} (π : C(Y, Z)) {N E : ι → Set Z}
    (hN : ∀ i, IsOpen (N i)) (hdisj : Pairwise (Disjoint on N)) (hfin : LocallyFinite N)
    (hE : ∀ i, IsOpen (E i)) (hNE : ∀ i, (N i)ᶜ ⊆ E i) (f : C(X, Y)) (g : ι → C(X, Y))
    (hg : ∀ i, EqOver π (g i) f (E i)) :
    ∃ G : C(X, Y), (∀ i, EqOver π G (g i) (N i)) ∧
      (∀ z, (∀ i, z ∉ N i) → ∃ P, IsOpen P ∧ z ∈ P ∧ EqOver π G f P) ∧
      ∀ P : Set Z, (∀ i, Disjoint (N i) P) → EqOver π G f P := by
  classical
  have key : ∀ i x, π (g i x) ∈ N i ↔ π (f x) ∈ N i := by
    refine fun i x => ⟨fun h => ?_, fun h => ?_⟩ <;> by_contra c
    · have e := (hg i x).1.2 (hNE i c)
      exact c ((hg i x).2 e ▸ h)
    · have e := hNE i c
      exact c (((hg i x).2 e).symm ▸ h)
  let G : X → Y := fun x => if h : ∃ i, π (f x) ∈ N i then g h.choose x else f x
  have hG : ∀ i x, π (f x) ∈ N i → G x = g i x := by
    intro i x h
    have ex : ∃ j, π (f x) ∈ N j := ⟨i, h⟩
    have : ex.choose = i := by
      by_contra c
      exact disjoint_left.1 (hdisj c) ex.choose_spec h
    simp only [G, dite_eq_left ex, this]
  have hG' : ∀ x, (∀ i, π (f x) ∉ N i) → G x = f x := fun x h =>
    dite_eq_right (not_exists.2 h)
  have second : ∀ z, (∀ i, z ∉ N i) → ∃ P, IsOpen P ∧ z ∈ P ∧
      ∀ x, (π (G x) ∈ P ↔ π (f x) ∈ P) ∧ (π (G x) ∈ P → G x = f x) := by
    intro z hz
    obtain ⟨W, hW, hWfin⟩ := hfin z
    obtain ⟨W', hW'W, hW', hzW'⟩ := mem_nhds_iff.1 hW
    refine ⟨W' ∩ ⋂ i ∈ hWfin.toFinset, E i,
      hW'.inter (isOpen_biInter_finset fun i _ => hE i),
      ⟨hzW', mem_iInter₂.2 fun i _ => hNE i (hz i)⟩, fun x => ?_⟩
    have fix : ∀ i, π (f x) ∈ N i → ∀ y ∈ N i,
        y ∈ W' ∩ ⋂ i ∈ hWfin.toFinset, E i → y ∈ E i := fun i _ y hy hyP =>
      mem_iInter₂.1 hyP.2 i (hWfin.mem_toFinset.2 ⟨y, hy, hW'W hyP.1⟩)
    have back : π (f x) ∈ W' ∩ ⋂ i ∈ hWfin.toFinset, E i → G x = f x := by
      intro hx
      by_cases h : ∃ i, π (f x) ∈ N i
      · obtain ⟨i, hi⟩ := h
        have e := fix i hi _ hi hx
        rw [hG i x hi]
        exact (hg i x).2 ((hg i x).1.2 e)
      · exact hG' x (not_exists.1 h)
    have forth : π (G x) ∈ W' ∩ ⋂ i ∈ hWfin.toFinset, E i → G x = f x := by
      intro hx
      by_cases h : ∃ i, π (f x) ∈ N i
      · obtain ⟨i, hi⟩ := h
        rw [hG i x hi] at hx ⊢
        exact (hg i x).2 (fix i hi _ ((key i x).2 hi) hx)
      · exact hG' x (not_exists.1 h)
    refine ⟨⟨fun hx => ?_, fun hx => ?_⟩, forth⟩
    · rwa [forth hx] at hx
    · rwa [back hx]
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases h : ∃ i, π (f x) ∈ N i
    · obtain ⟨i, hi⟩ := h
      refine (g i).continuous.continuousAt.congr (eventuallyEq_of_mem
        (((hN i).preimage (π.continuous.comp f.continuous)).mem_nhds hi) fun y hy => ?_)
      exact (hG i y hy).symm
    · obtain ⟨P, hP, hxP, hPG⟩ := second _ (not_exists.1 h)
      refine f.continuous.continuousAt.congr (eventuallyEq_of_mem
        ((hP.preimage (π.continuous.comp f.continuous)).mem_nhds hxP) fun y hy => ?_)
      exact ((hPG y).2 ((hPG y).1.2 hy)).symm
  have away : ∀ P : Set Z, (∀ i, Disjoint (N i) P) → EqOver π ⟨G, hGc⟩ f P := by
    intro P hP x
    change (π (G x) ∈ P ↔ π (f x) ∈ P) ∧ (π (G x) ∈ P → G x = f x)
    have back : π (f x) ∈ P → G x = f x := fun hx =>
      hG' x fun i hi => disjoint_left.1 (hP i) hi hx
    have forth : π (G x) ∈ P → G x = f x := by
      intro hx
      by_cases h : ∃ i, π (f x) ∈ N i
      · obtain ⟨i, hi⟩ := h
        rw [hG i x hi] at hx
        exact absurd hx (disjoint_left.1 (hP i) ((key i x).2 hi))
      · exact hG' x (not_exists.1 h)
    exact ⟨⟨fun hx => by rwa [forth hx] at hx, fun hx => by rwa [back hx]⟩, forth⟩
  refine ⟨⟨G, hGc⟩, fun i x => ?_, second, away⟩
  change (π (G x) ∈ N i ↔ π (g i x) ∈ N i) ∧ (π (G x) ∈ N i → G x = g i x)
  have iff : π (G x) ∈ N i ↔ π (f x) ∈ N i := by
    by_cases h : ∃ j, π (f x) ∈ N j
    · obtain ⟨j, hj⟩ := h
      rw [hG j x hj]
      rcases eq_or_ne j i with rfl | c
      · exact key j x
      · exact iff_of_false (disjoint_left.1 (hdisj c) ((key j x).2 hj))
          (disjoint_left.1 (hdisj c) hj)
    · rw [hG' x (not_exists.1 h)]
  refine ⟨iff.trans (key i x).symm, fun h => hG i x (iff.1 h)⟩

section Approximation

variable [T2Space Z] [LocallyCompactSpace Z] [ParacompactSpace Z] {π : C(Y, Z)}

private theorem exists_mem_of_localCriterion (hZ : FullyNormal Z) (S Sp : MapSheaf X π)
    {𝒰 : Set (Set Z)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : ⋃₀ 𝒰 = univ)
    (hℓ : S.LocalCriterion Sp 𝒰) (f : C(X, Y)) (hf : S.mem f univ)
    {𝒱 : Set (Set Z)} (h𝒱o : ∀ V ∈ 𝒱, IsOpen V) (h𝒱c : ⋃₀ 𝒱 = univ) :
    ∃ g, S.mem g univ ∧ Sp.mem g univ ∧ IsCoverNear 𝒱 (π ∘ f) (π ∘ g) := by
  classical
  let 𝒯 : Set (Set Z) := {T | IsOpen T ∧ IsCompact (closure T) ∧ (∃ U ∈ 𝒰, T ⊆ U) ∧
    ∃ V ∈ 𝒱, T ⊆ V}
  have h𝒯 : ⋃₀ 𝒯 = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨U, hU, hzU⟩ := mem_sUnion.1 (h𝒰c.symm ▸ mem_univ z : z ∈ ⋃₀ 𝒰)
    obtain ⟨V, hV, hzV⟩ := mem_sUnion.1 (h𝒱c.symm ▸ mem_univ z : z ∈ ⋃₀ 𝒱)
    obtain ⟨K, hK, hzK⟩ := exists_compact_mem_nhds z
    refine ⟨interior K ∩ U ∩ V, ⟨(isOpen_interior.inter (h𝒰o U hU)).inter (h𝒱o V hV), ?_,
      ⟨U, hU, fun _ h => h.1.2⟩, ⟨V, hV, fun _ h => h.2⟩⟩,
      ⟨mem_interior_iff_mem_nhds.2 hzK, hzU⟩, hzV⟩
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ h => interior_subset h.1.1) hK.isClosed)
  obtain ⟨𝒲, h𝒲o, h𝒲c, h𝒲⟩ := hZ 𝒯 (fun _ h => h.1) h𝒯
  obtain ⟨α, hα⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun W : 𝒲 => (W : Set Z)) (fun W => h𝒲o _ W.2)
    (by rw [← sUnion_eq_iUnion, h𝒲c])
  have pos_mem : ∀ (i : 𝒲) z, 0 < α i z → z ∈ (i : Set Z) := fun i z h =>
    hα i (subset_tsupport _ h.ne')
  have pos_open : ∀ i : 𝒲, IsOpen {z | 0 < α i z} := fun i =>
    isOpen_lt continuous_const (α i).continuous
  let supp : Z → Set 𝒲 := fun z => {i | 0 < α i z}
  have supp_fin : ∀ z, (supp z).Finite := fun z =>
    (α.locallyFinite.point_finite z).subset fun i h => (show α i z ≠ 0 from ne_of_gt h)
  have supp_ne : ∀ z, (supp z).Nonempty := by
    intro z
    by_contra c
    have h0 : ∀ i, α i z = 0 := fun i =>
      le_antisymm (not_lt.1 fun h => c ⟨i, h⟩) (α.nonneg i z)
    have := α.sum_eq_one (mem_univ z)
    simp [h0] at this
  have near : ∀ z, ∃ t ∈ 𝓝 z, ∃ F : Finset 𝒲, ∀ y ∈ t, ∀ i, 0 < α i y → i ∈ F := by
    intro z
    obtain ⟨t, ht, hfin⟩ := α.locallyFinite z
    exact ⟨t, ht, hfin.toFinset, fun y hy i h =>
      hfin.mem_toFinset.2 ⟨y, show α i y ≠ 0 from ne_of_gt h, hy⟩⟩
  let J : 𝒲 → Set 𝒲 := fun w => {j | ∃ z, 0 < α w z ∧ 0 < α j z}
  have J_fin : ∀ w, (J w).Finite := by
    intro w
    obtain ⟨T, hT, hsub⟩ := h𝒲 w w.2
    have hc : IsCompact (closure (w : Set Z)) := by
      refine hT.2.1.of_isClosed_subset isClosed_closure (closure_mono fun z hz => hsub ?_)
      exact ⟨w, ⟨w.2, z, hz, hz⟩, hz⟩
    refine (α.locallyFinite.finite_nonempty_inter_compact hc).subset ?_
    rintro j ⟨z, hw, hj⟩
    exact ⟨z, show α j z ≠ 0 from ne_of_gt hj, subset_closure (pos_mem w z hw)⟩
  let K : ℕ → Set Z := fun r => {z | (supp z).ncard ≤ r}
  have K_closed : ∀ r, IsClosed (K r) := by
    intro r
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    have : (⋂ i ∈ supp z, {y | 0 < α i y}) ∈ 𝓝 z :=
      (biInter_mem (supp_fin z)).2 fun i hi => (pos_open i).mem_nhds hi
    refine mem_of_superset this fun y hy h => hz ?_
    exact (ncard_le_ncard (fun i hi => mem_iInter₂.1 hy i hi) (supp_fin y)).trans h
  let D : Finset 𝒲 → Set Z := fun σ => {z | supp z ⊆ σ}
  have D_closed : ∀ σ, IsClosed (D σ) := by
    intro σ
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    obtain ⟨i, hi, hiσ⟩ := not_subset.1 hz
    exact mem_of_superset ((pos_open i).mem_nhds hi) fun y hy h => hiσ (h hy)
  let N : Finset 𝒲 → Set Z := fun σ =>
    {z | (∀ i ∈ σ, 0 < α i z) ∧ ∀ j ∉ σ, ∀ i ∈ σ, α j z < α i z}
  have N_open : ∀ σ, IsOpen (N σ) := by
    intro σ
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    obtain ⟨t, ht, F, hF⟩ := near z
    have h1 : (⋂ i ∈ σ, {y | 0 < α i y}) ∈ 𝓝 z :=
      (biInter_finset_mem σ).2 fun i hi => (pos_open i).mem_nhds (hz.1 i hi)
    have h2 : (⋂ j ∈ F.filter (· ∉ σ), ⋂ i ∈ σ, {y | α j y < α i y}) ∈ 𝓝 z :=
      (biInter_finset_mem _).2 fun j hj => (biInter_finset_mem σ).2 fun i hi =>
        (isOpen_lt (α j).continuous (α i).continuous).mem_nhds
          (hz.2 j (Finset.mem_filter.1 hj).2 i hi)
    refine mem_of_superset (inter_mem ht (inter_mem h1 h2)) fun y hy => ?_
    have p : ∀ i ∈ σ, 0 < α i y := fun i hi => mem_iInter₂.1 hy.2.1 i hi
    refine ⟨p, fun j hj i hi => ?_⟩
    by_cases hjF : j ∈ F
    · exact mem_iInter₂.1 (mem_iInter₂.1 hy.2.2 j (Finset.mem_filter.2 ⟨hjF, hj⟩)) i hi
    · have : α j y = 0 :=
        le_antisymm (not_lt.1 fun h => hjF (hF y hy.1 j h)) (α.nonneg j y)
      exact this ▸ p i hi
  have N_sub : ∀ σ τ : Finset 𝒲, σ.card < τ.card → (N σ ∩ N τ).Nonempty → σ ⊆ τ := by
    rintro σ τ hc ⟨z, hσ, hτ⟩ i hi
    by_contra hiτ
    obtain ⟨j, hj, hjσ⟩ : ∃ j ∈ τ, j ∉ σ := by
      by_contra c
      push Not at c
      exact absurd (Finset.card_le_card c) (not_le.2 hc)
    exact lt_asymm (hσ.2 j hjσ i hi) (hτ.2 i hiτ j hj)
  let ι : ℕ → Type _ := fun r =>
    {σ : Finset 𝒲 // σ.card = r + 1 ∧ (⋂ i ∈ σ, (i : Set Z)).Nonempty}
  have N_simplex : ∀ r (σ : Finset 𝒲), σ.card = r + 1 → ∀ z ∈ N σ,
      (⋂ i ∈ σ, (i : Set Z)).Nonempty := fun _ _ _ z hz =>
    ⟨z, mem_iInter₂.2 fun i hi => pos_mem i z (hz.1 i hi)⟩
  have N_disj : ∀ r, Pairwise (Disjoint on fun σ : ι r => N σ.1) := by
    intro r σ τ hne
    refine disjoint_left.2 fun z hσ hτ => hne (Subtype.ext ?_)
    have c : σ.1.card = τ.1.card := σ.2.1.trans τ.2.1.symm
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) c.ge
    by_contra hiτ
    obtain ⟨j, hj, hjσ⟩ : ∃ j ∈ τ.1, j ∉ σ.1 := by
      by_contra h
      push Not at h
      have := Finset.eq_of_subset_of_card_le h c.le
      exact hiτ (this.symm ▸ hi)
    exact lt_asymm (hσ.2 j hjσ i hi) (hτ.2 i hiτ j hj)
  have N_fin : ∀ r, LocallyFinite fun σ : ι r => N σ.1 := by
    intro r z
    obtain ⟨t, ht, F, hF⟩ := near z
    refine ⟨t, ht, (F.powerset.finite_toSet.preimage Subtype.val_injective.injOn).subset ?_⟩
    rintro σ ⟨y, hy, hyt⟩
    exact Finset.mem_powerset.2 fun i hi => hF y hyt i (hy.1 i hi)
  have step : ∀ r (h : C(X, Y)), S.mem h univ → Sp.MemNear h (K r) →
      ∃ h' : C(X, Y), S.mem h' univ ∧ Sp.MemNear h' (K (r + 1)) ∧
        (∀ x, h' x = h x ∨ ∃ σ : ι r, π (h x) ∈ N σ.1 ∧ π (h' x) ∈ N σ.1) ∧
        ∀ P : Set Z, (∀ σ : ι r, Disjoint (N σ.1) P) → EqOver π h' h P := by
    intro r h hS hSp
    have each : ∀ σ : ι r, ∃ g : C(X, Y), S.mem g univ ∧
        EqNear π g h (K r ∪ (N σ.1)ᶜ) ∧ Sp.MemNear g (K r ∪ D σ.1) := by
      intro σ
      obtain ⟨w, hw⟩ : σ.1.Nonempty := Finset.card_pos.1 (by rw [σ.2.1]; omega)
      obtain ⟨T, hT, hsub⟩ := h𝒲 w w.2
      obtain ⟨U, hU, hTU⟩ := hT.2.2.1
      refine hℓ (K r) (D σ.1) (N σ.1) (K_closed r) (D_closed σ.1) ⟨U, hU, fun z hz => ?_⟩
        (N_open σ.1) (fun z hz => ?_) h hS hSp
      · obtain ⟨i, hi⟩ := supp_ne z
        obtain ⟨y, hy⟩ := σ.2.2
        have hiσ : i ∈ σ.1 := hz hi
        exact hTU (hsub ⟨i, ⟨i.2, y, mem_iInter₂.1 hy i hiσ, mem_iInter₂.1 hy w hw⟩,
          pos_mem i z hi⟩)
      · have e : supp z = σ.1 := by
          refine eq_of_subset_of_ncard_le hz.1 ?_ σ.1.finite_toSet
          have : r < (supp z).ncard := not_le.1 hz.2
          rw [ncard_coe_finset, σ.2.1]
          omega
        have p : ∀ i ∈ σ.1, 0 < α i z := fun i hi => by
          have : i ∈ supp z := e.symm ▸ hi
          exact this
        refine ⟨p, fun j hj i hi => ?_⟩
        have : α j z = 0 := by
          refine le_antisymm (not_lt.1 fun c => hj ?_) (α.nonneg j z)
          exact hz.1 c
        exact this ▸ p i hi
    choose g hgS hgE hgSp using each
    choose E hE hKE hEq using hgE
    obtain ⟨G, hGN, hGf, hGP⟩ := exists_glue_of_pairwise_disjoint π (fun σ : ι r => N_open σ.1)
      (N_disj r) (N_fin r) hE (fun σ z hz => hKE σ (Or.inr hz)) h g hEq
    have K_N : ∀ z ∈ K r, ∀ σ : ι r, z ∉ N σ.1 := by
      intro z hz σ hzσ
      have : σ.1.card ≤ (supp z).ncard := by
        rw [← ncard_coe_finset]
        exact ncard_le_ncard (fun i hi => hzσ.1 i hi) (supp_fin z)
      have : (supp z).ncard ≤ r := hz
      have := σ.2.1
      omega
    refine ⟨G, ?_, ?_, fun x => ?_, fun P hP => ?_⟩
    · refine S.mem_of_local isOpen_univ fun z _ => ?_
      by_cases hz : ∃ σ : ι r, z ∈ N σ.1
      · obtain ⟨σ, hσ⟩ := hz
        exact ⟨N σ.1, N_open σ.1, hσ, S.congr (g σ) G _ (N_open σ.1) (hGN σ).symm
          (S.mono _ _ _ (N_open σ.1) (subset_univ _) (hgS σ))⟩
      · obtain ⟨P, hP, hzP, e⟩ := hGf z (not_exists.1 hz)
        exact ⟨P, hP, hzP, S.congr h G P hP e.symm (S.mono _ _ _ hP (subset_univ _) hS)⟩
    · have loc : ∀ z ∈ K (r + 1), ∃ P, IsOpen P ∧ z ∈ P ∧ Sp.mem G P := by
        intro z hz
        by_cases hzr : z ∈ K r
        · obtain ⟨M, hM, hKM, hMh⟩ := hSp
          obtain ⟨P, hP, hzP, e⟩ := hGf z (K_N z hzr)
          exact ⟨M ∩ P, hM.inter hP, ⟨hKM hzr, hzP⟩,
            Sp.congr h G _ (hM.inter hP) (e.mono inter_subset_right).symm
              (Sp.mono _ _ _ (hM.inter hP) inter_subset_left hMh)⟩
        · have c : (supp z).ncard = r + 1 := by
            have : r < (supp z).ncard := not_le.1 hzr
            have : (supp z).ncard ≤ r + 1 := hz
            omega
          have cs : (supp_fin z).toFinset.card = r + 1 := by
            rw [← ncard_eq_toFinset_card _ (supp_fin z), c]
          have ne : (⋂ i ∈ (supp_fin z).toFinset, (i : Set Z)).Nonempty :=
            ⟨z, mem_iInter₂.2 fun i hi => pos_mem i z ((supp_fin z).mem_toFinset.1 hi)⟩
          let σ : ι r := ⟨(supp_fin z).toFinset, cs, ne⟩
          have hzN : z ∈ N σ.1 := by
            refine ⟨fun i hi => (supp_fin z).mem_toFinset.1 hi, fun j hj i hi => ?_⟩
            have : α j z = 0 :=
              le_antisymm (not_lt.1 fun c => hj ((supp_fin z).mem_toFinset.2 c)) (α.nonneg j z)
            exact this ▸ (supp_fin z).mem_toFinset.1 hi
          obtain ⟨M, hM, hKM, hMg⟩ := hgSp σ
          have hzM : z ∈ M := hKM (Or.inr fun i hi => (supp_fin z).mem_toFinset.2 hi)
          exact ⟨M ∩ N σ.1, hM.inter (N_open _), ⟨hzM, hzN⟩,
            Sp.congr (g σ) G _ (hM.inter (N_open _)) ((hGN σ).mono inter_subset_right).symm
              (Sp.mono _ _ _ (hM.inter (N_open _)) inter_subset_left hMg)⟩
      refine ⟨⋃₀ {P | IsOpen P ∧ Sp.mem G P}, isOpen_sUnion fun _ h => h.1, fun z hz => ?_,
        Sp.paste G _ (fun _ h => h.1) fun _ h => h.2⟩
      obtain ⟨P, hP, hzP, hPG⟩ := loc z hz
      exact ⟨P, ⟨hP, hPG⟩, hzP⟩
    · by_cases hx : ∃ σ : ι r, π (h x) ∈ N σ.1
      · obtain ⟨σ, hσ⟩ := hx
        have hg : π (g σ x) ∈ N σ.1 := by
          by_contra c
          have e := hKE σ (Or.inr c)
          exact c (((hEq σ x).2 e).symm ▸ hσ)
        have e := (hGN σ x).1.2 hg
        exact Or.inr ⟨σ, hσ, e⟩
      · obtain ⟨P, hP, hzP, e⟩ := hGf _ (not_exists.1 hx)
        have hG : π (G x) ∈ P := (e x).1.2 hzP
        exact Or.inl ((e x).2 hG)
    · exact hGP P hP
  let Good : ℕ → C(X, Y) → Prop := fun r h => S.mem h univ ∧ Sp.MemNear h (K r)
  have K0 : Sp.MemNear f (K 0) := by
    refine ⟨∅, isOpen_empty, fun z hz => ?_, by simpa using Sp.paste f ∅ (by simp) (by simp)⟩
    have : (supp z).ncard = 0 := Nat.le_zero.1 hz
    rw [ncard_eq_zero (supp_fin z)] at this
    exact absurd this (supp_ne z).ne_empty
  choose next nS nSp nmove nfix using step
  let F : (r : ℕ) → {h : C(X, Y) // Good r h} := fun r =>
    Nat.rec (motive := fun r => {h : C(X, Y) // Good r h}) ⟨f, hf, K0⟩
      (fun r h => ⟨next r h.1 h.2.1 h.2.2, nS r h.1 h.2.1 h.2.2, nSp r h.1 h.2.1 h.2.2⟩) r
  let fr : ℕ → C(X, Y) := fun r => (F r).1
  have fr0 : fr 0 = f := rfl
  have move : ∀ r x, fr (r + 1) x = fr r x ∨
      ∃ σ : ι r, π (fr r x) ∈ N σ.1 ∧ π (fr (r + 1) x) ∈ N σ.1 := fun r x =>
    nmove r (F r).1 (F r).2.1 (F r).2.2 x
  have stable : ∀ r (P : Set Z), (∀ σ : ι r, Disjoint (N σ.1) P) →
      EqOver π (fr (r + 1)) (fr r) P := fun r P h =>
    nfix r (F r).1 (F r).2.1 (F r).2.2 P h
  have inv : ∀ r x, fr r x = f x ∨ ∃ σ : Finset 𝒲, ∃ w ∈ σ, σ.card ≤ r ∧
      π (fr r x) ∈ N σ ∧ 0 < α w (π (f x)) ∧ 0 < α w (π (fr r x)) := by
    intro r x
    induction r with
    | zero => exact Or.inl (by rw [fr0])
    | succ r ih =>
      rcases move r x with e | ⟨σ, h1, h2⟩
      · rw [e]
        rcases ih with h | ⟨τ, w, hw, hc, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨τ, w, hw, hc.trans (Nat.le_succ r), h⟩
      · rcases ih with h | ⟨τ, w, hw, hc, hτ, h0, _⟩
        · obtain ⟨w, hw⟩ : σ.1.Nonempty := Finset.card_pos.1 (by rw [σ.2.1]; omega)
          exact Or.inr ⟨σ.1, w, hw, σ.2.1.le, h2, h ▸ h1.1 w hw, h2.1 w hw⟩
        · have hsub := N_sub τ σ.1 (by rw [σ.2.1]; omega) ⟨_, hτ, h1⟩
          exact Or.inr ⟨σ.1, w, hsub hw, σ.2.1.le, h2, h0, h2.1 w (hsub hw)⟩
  let B : Finset 𝒲 → ℕ := fun F => F.sup fun w => (J w).ncard
  have still : ∀ (F : Finset 𝒲) x, (∀ i, 0 < α i (π (f x)) → i ∈ F) → ∀ r, B F ≤ r →
      fr (r + 1) x = fr r x := by
    intro F x hF r hr
    rcases move r x with e | ⟨σ, h1, h2⟩
    · exact e
    obtain ⟨w, hwσ, hw⟩ : ∃ w ∈ σ.1, 0 < α w (π (f x)) := by
      rcases inv r x with h | ⟨τ, w, hw, hc, hτ, h0, _⟩
      · obtain ⟨w, hw⟩ : σ.1.Nonempty := Finset.card_pos.1 (by rw [σ.2.1]; omega)
        exact ⟨w, hw, h ▸ h1.1 w hw⟩
      · exact ⟨w, N_sub τ σ.1 (by rw [σ.2.1]; omega) ⟨_, hτ, h1⟩ hw, h0⟩
    have : σ.1.card ≤ (J w).ncard := by
      rw [← ncard_coe_finset]
      exact ncard_le_ncard (fun i hi => ⟨_, h2.1 w hwσ, h2.1 i hi⟩) (J_fin w)
    have : (J w).ncard ≤ B F := Finset.le_sup (f := fun w => (J w).ncard) (hF w hw)
    have := σ.2.1
    omega
  have const : ∀ (F : Finset 𝒲) x, (∀ i, 0 < α i (π (f x)) → i ∈ F) → ∀ r, B F ≤ r →
      fr r x = fr (B F) x := by
    intro F x hF r hr
    induction r, hr using Nat.le_induction with
    | base => rfl
    | succ r hr ih => rw [still F x hF r hr, ih]
  let b : X → ℕ := fun x => B (supp_fin (π (f x))).toFinset
  have hb : ∀ x r, b x ≤ r → fr r x = fr (b x) x := fun x r hr =>
    const _ x (fun i hi => (supp_fin _).mem_toFinset.2 hi) r hr
  let g : X → Y := fun x => fr (b x) x
  have hg : ∀ x r, b x ≤ r → g x = fr r x := fun x r hr => (hb x r hr).symm
  have gc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨t, ht, F, hF⟩ := near (π (f x))
    refine (fr (B F)).continuous.continuousAt.congr (eventuallyEq_of_mem
      ((π.continuous.comp f.continuous).continuousAt.preimage_mem_nhds ht) fun y hy => ?_)
    have h1 := const F y (fun i hi => hF _ hy i hi) (max (B F) (b y)) (le_max_left _ _)
    exact h1.symm.trans (hg y _ (le_max_right _ _)).symm
  have loc : ∀ z, ∃ P n, IsOpen P ∧ z ∈ P ∧ EqOver π ⟨g, gc⟩ (fr n) P ∧ z ∈ K n ∧
      ∀ s, n ≤ s → EqOver π ⟨g, gc⟩ (fr s) P := by
    intro z
    obtain ⟨t, ht, F, hF⟩ := near z
    obtain ⟨P, hPt, hP, hzP⟩ := mem_nhds_iff.1 ht
    have disj : ∀ r, F.card ≤ r → ∀ σ : ι r, Disjoint (N σ.1) P := by
      intro r hr σ
      refine disjoint_left.2 fun y hy hyP => ?_
      have : σ.1 ⊆ F := fun i hi => hF y (hPt hyP) i (hy.1 i hi)
      have := Finset.card_le_card this
      have := σ.2.1
      omega
    have chain : ∀ n s, F.card ≤ n → n ≤ s → EqOver π (fr s) (fr n) P := by
      intro n s hn hs
      induction s, hs using Nat.le_induction with
      | base => exact EqOver.refl
      | succ s hs ih => exact (stable s P (disj s (hn.trans hs))).trans ih
    have main : ∀ n, F.card ≤ n → EqOver π ⟨g, gc⟩ (fr n) P := by
      intro n hn x
      have big : g x = fr (max n (b x)) x := hg x _ (le_max_right _ _)
      have e := chain n (max n (b x)) hn (le_max_left _ _) x
      change (π (g x) ∈ P ↔ π (fr n x) ∈ P) ∧ (π (g x) ∈ P → g x = fr n x)
      rw [big]
      exact e
    refine ⟨P, F.card, hP, hzP, main _ le_rfl, ?_, fun s hs => main s hs⟩
    change (supp z).ncard ≤ F.card
    rw [← ncard_coe_finset]
    exact ncard_le_ncard (fun i hi => hF z (mem_of_mem_nhds ht) i hi) F.finite_toSet
  refine ⟨⟨g, gc⟩, ?_, ?_, fun x => ?_⟩
  · refine S.mem_of_local isOpen_univ fun z _ => ?_
    obtain ⟨P, n, hP, hzP, e, -⟩ := loc z
    exact ⟨P, hP, hzP, S.congr (fr n) _ P hP e.symm (S.mono _ _ _ hP (subset_univ _) (F n).2.1)⟩
  · refine Sp.mem_of_local isOpen_univ fun z _ => ?_
    obtain ⟨P, n, hP, hzP, e, hzK, -⟩ := loc z
    obtain ⟨M, hM, hKM, hMf⟩ := (F n).2.2
    exact ⟨M ∩ P, hM.inter hP, ⟨hKM hzK, hzP⟩,
      Sp.congr (fr n) _ _ (hM.inter hP) (e.mono inter_subset_right).symm
        (Sp.mono _ _ _ (hM.inter hP) inter_subset_left hMf)⟩
  · change ∃ V ∈ 𝒱, π (f x) ∈ V ∧ π (fr (b x) x) ∈ V
    rcases inv (b x) x with h | ⟨σ, w, -, -, -, h0, h1⟩
    · rw [h]
      obtain ⟨V, hV, hz⟩ := mem_sUnion.1 (h𝒱c.symm ▸ mem_univ (π (f x)) : π (f x) ∈ ⋃₀ 𝒱)
      exact ⟨V, hV, hz, hz⟩
    · obtain ⟨T, hT, hsub⟩ := h𝒲 w w.2
      obtain ⟨V, hV, hTV⟩ := hT.2.2.2
      have inV : ∀ y ∈ (w : Set Z), y ∈ V := fun y hy =>
        hTV (hsub ⟨w, ⟨w.2, y, hy, hy⟩, hy⟩)
      exact ⟨V, hV, inV _ (pos_mem w _ h0), inV _ (pos_mem w _ h1)⟩

theorem MapSheaf.approximation (hZ : FullyNormal Z) (S Sp : MapSheaf X π)
    {𝒰 : Set (Set Z)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : ⋃₀ 𝒰 = univ)
    (hℓ : S.LocalCriterion Sp 𝒰) (f : C(X, Y)) (hf : S.mem f univ) {C D V : Set Z}
    (hC : IsClosed C) (hD : IsClosed D) (hV : IsOpen V) (hDV : D \ C ⊆ V)
    (hfC : Sp.MemNear f C) {𝒱 : Set (Set Z)} (h𝒱o : ∀ W ∈ 𝒱, IsOpen W) (h𝒱c : ⋃₀ 𝒱 = univ) :
    ∃ g, S.mem g univ ∧ IsCoverNear 𝒱 (π ∘ f) (π ∘ g) ∧ Sp.MemNear g (C ∪ D) ∧
      EqNear π g f (C ∪ Vᶜ) := by
  let S' : MapSheaf X π :=
    { mem := fun h N => S.mem h N ∧ ∀ z ∈ N, z ∈ C ∪ Vᶜ → ∃ P, IsOpen P ∧ z ∈ P ∧ EqOver π h f P
      mono := fun h N P hP sub m => ⟨S.mono h N P hP sub m.1, fun z hz => m.2 z (sub hz)⟩
      congr := fun h h' N hN e m => ⟨S.congr h h' N hN e m.1, fun z hz hzC => by
        obtain ⟨P, hP, hzP, eP⟩ := m.2 z hz hzC
        exact ⟨P ∩ N, hP.inter hN, ⟨hzP, hz⟩,
          (e.symm.mono inter_subset_right).trans (eP.mono inter_subset_left)⟩⟩
      paste := fun h A hA m => ⟨S.paste h A hA fun N hN => (m N hN).1, fun z ⟨N, hN, hz⟩ =>
        (m N hN).2 z hz⟩ }
  let Sp' : MapSheaf X π :=
    { mem := fun h N => S'.mem h N ∧ ∀ z ∈ N, z ∈ D → ∃ P, IsOpen P ∧ z ∈ P ∧ Sp.mem h P
      mono := fun h N P hP sub m => ⟨S'.mono h N P hP sub m.1, fun z hz => m.2 z (sub hz)⟩
      congr := fun h h' N hN e m => ⟨S'.congr h h' N hN e m.1, fun z hz hzD => by
        obtain ⟨P, hP, hzP, mP⟩ := m.2 z hz hzD
        exact ⟨P ∩ N, hP.inter hN, ⟨hzP, hz⟩, Sp.congr h h' _ (hP.inter hN)
          (e.mono inter_subset_right) (Sp.mono h P _ (hP.inter hN) inter_subset_left mP)⟩⟩
      paste := fun h A hA m => ⟨S'.paste h A hA fun N hN => (m N hN).1, fun z ⟨N, hN, hz⟩ =>
        (m N hN).2 z hz⟩ }
  have near_f : ∀ h : C(X, Y), S'.mem h univ → EqNear π h f (C ∪ Vᶜ) := by
    intro h m
    refine ⟨⋃₀ {P | IsOpen P ∧ EqOver π h f P}, isOpen_sUnion fun _ h => h.1, fun z hz => ?_,
      EqOver.sUnion fun _ h => h.2⟩
    obtain ⟨P, hP, hzP, e⟩ := m.2 z (mem_univ z) hz
    exact ⟨P, ⟨hP, e⟩, hzP⟩
  have near_D : ∀ (h : C(X, Y)) (N : Set Z), Sp'.mem h N →
      ∃ Q, IsOpen Q ∧ N ∩ D ⊆ Q ∧ Sp.mem h Q := by
    intro h N m
    refine ⟨⋃₀ {P | IsOpen P ∧ Sp.mem h P}, isOpen_sUnion fun _ h => h.1, fun z hz => ?_,
      Sp.paste h _ (fun _ h => h.1) fun _ h => h.2⟩
    obtain ⟨P, hP, hzP, mP⟩ := m.2 z hz.1 hz.2
    exact ⟨P, ⟨hP, mP⟩, hzP⟩
  have near_C : ∀ h : C(X, Y), S'.mem h univ → Sp.MemNear h C := by
    intro h m
    obtain ⟨Q, hQ, hCQ, e⟩ := near_f h m
    obtain ⟨M, hM, hCM, mM⟩ := hfC
    exact ⟨M ∩ Q, hM.inter hQ, fun z hz => ⟨hCM hz, hCQ (Or.inl hz)⟩,
      Sp.congr f h _ (hM.inter hQ) (e.symm.mono inter_subset_right)
        (Sp.mono f M _ (hM.inter hQ) inter_subset_left mM)⟩
  have paste₂ : ∀ (h : C(X, Y)) (A B : Set Z), IsOpen A → IsOpen B → Sp.mem h A → Sp.mem h B →
      Sp.mem h (A ∪ B) := by
    intro h A B hA hB mA mB
    rw [← sUnion_pair]
    refine Sp.paste h {A, B} ?_ ?_
    · rintro N (rfl | rfl)
      exacts [hA, hB]
    · rintro N (rfl | rfl)
      exacts [mA, mB]
  have crit : S'.LocalCriterion Sp' 𝒰 := by
    intro C₁ D₁ V₁ hC₁ hD₁ hU hV₁ hDV₁ f₁ hf₁ hfC₁
    obtain ⟨N, hN, hCN, mN⟩ := hfC₁
    obtain ⟨Q, hQ, hNQ, mQ⟩ := near_D f₁ N mN
    obtain ⟨M, hM, hCM, mM⟩ := near_C f₁ hf₁
    obtain ⟨U, hU𝒰, hDU⟩ := hU
    have hC₂ : IsClosed (C ∪ C₁ ∩ D) := hC.union (hC₁.inter hD)
    obtain ⟨g, hg, ⟨E, hE, hCE, eg⟩, ⟨G, hG, hCG, mG⟩⟩ :=
      hℓ (C ∪ C₁ ∩ D) (D₁ ∩ D) (V₁ ∩ V ∩ C₁ᶜ) hC₂ (hD₁.inter hD)
        ⟨U, hU𝒰, inter_subset_left.trans hDU⟩ ((hV₁.inter hV).inter hC₁.isOpen_compl)
        (fun z hz => by
          have c1 : z ∉ C₁ := fun c => hz.2 (Or.inr ⟨c, hz.1.2⟩)
          exact ⟨⟨hDV₁ ⟨hz.1.1, c1⟩, hDV ⟨hz.1.2, fun c => hz.2 (Or.inl c)⟩⟩, c1⟩)
        f₁ hf₁.1 ⟨M ∪ Q, hM.union hQ,
          union_subset (hCM.trans subset_union_left)
            (fun z hz => Or.inr (hNQ ⟨hCN hz.1, hz.2⟩)), paste₂ f₁ M Q hM hQ mM mQ⟩
    have gf : S'.mem g univ := by
      refine ⟨hg, fun z _ hz => ?_⟩
      obtain ⟨P, hP, hzP, e⟩ := hf₁.2 z (mem_univ z) hz
      have zE : z ∈ E := by
        refine hCE ?_
        rcases hz with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr fun c => h c.1.2
      exact ⟨E ∩ P, hE.inter hP, ⟨zE, hzP⟩,
        (eg.mono inter_subset_left).trans (e.mono inter_subset_right)⟩
    refine ⟨g, gf, ⟨E, hE, fun z hz => hCE ?_, eg⟩, G ∪ Dᶜ, hG.union hD.isOpen_compl,
      fun z hz => ?_, S'.mono g univ _ (hG.union hD.isOpen_compl) (subset_univ _) gf,
      fun z hz hzD => ⟨G, hG, hz.resolve_right fun h => h hzD, mG⟩⟩
    · rcases hz with h | h
      · exact Or.inr fun c => c.2 h
      · exact Or.inr fun c => h c.1.1
    · by_cases hzD : z ∈ D
      · rcases hz with h | h
        · exact Or.inl (hCG (Or.inl (Or.inr ⟨h, hzD⟩)))
        · exact Or.inl (hCG (Or.inr ⟨h, hzD⟩))
      · exact Or.inr hzD
  obtain ⟨g, hg, hgp, near⟩ := exists_mem_of_localCriterion hZ S' Sp' h𝒰o h𝒰c crit f
    ⟨hf, fun z _ _ => ⟨univ, isOpen_univ, mem_univ z, EqOver.refl⟩⟩ h𝒱o h𝒱c
  obtain ⟨Q, hQ, hDQ, mQ⟩ := near_D g univ hgp
  obtain ⟨M, hM, hCM, mM⟩ := near_C g hg
  exact ⟨g, hg.1, near, ⟨M ∪ Q, hM.union hQ,
    union_subset (hCM.trans subset_union_left)
      (fun z hz => Or.inr (hDQ ⟨mem_univ z, hz⟩)), paste₂ g M Q hM hQ mM mQ⟩, near_f g hg⟩

end Approximation

section Majorant

variable (M : Type*) [MetricSpace M]

def majorantNhd {M : Type*} [MetricSpace M] (f : M ≃ₜ M) (δ : C(M, ℝ)) : Set (M ≃ₜ M) :=
  {g | ∀ x, dist (f x) (g x) < δ (f x)}

@[instance_reducible] def majorantTopology : TopologicalSpace (M ≃ₜ M) :=
  generateFrom {N | ∃ (f : M ≃ₜ M) (δ : C(M, ℝ)), (∀ x, 0 < δ x) ∧ N = majorantNhd f δ}

variable {M}

private theorem exists_majorant_of_local {P : M → ℝ → Prop}
    (down : ∀ u a b, 0 < a → a ≤ b → P u b → P u a)
    (loc : ∀ u₀, ∃ r > 0, ∀ᶠ u in 𝓝 u₀, P u r) :
    ∃ δ : C(M, ℝ), (∀ x, 0 < δ x) ∧ ∀ u, P u (δ u) := by
  have convex : ∀ u, Convex ℝ {a : ℝ | 0 < a ∧ P u a} := by
    intro u
    refine Set.OrdConnected.convex ⟨fun a ha b hb c hc => ?_⟩
    exact ⟨ha.1.trans_le hc.1, down u c b (ha.1.trans_le hc.1) hc.2 hb.2⟩
  obtain ⟨δ, hδ⟩ := exists_continuous_forall_mem_convex_of_local_const convex fun u₀ => by
    obtain ⟨r, hr, h⟩ := loc u₀
    exact ⟨r, h.mono fun _ h => ⟨hr, h⟩⟩
  exact ⟨δ, fun x => (hδ x).1, fun u => (hδ u).2⟩

private theorem exists_majorant_comp (g : M ≃ₜ M) (ε : C(M, ℝ)) (hε : ∀ x, 0 < ε x) :
    ∃ δ : C(M, ℝ), (∀ x, 0 < δ x) ∧ ∀ u y, dist y u < δ u →
      dist (g y) (g u) < ε (g u) / 4 ∧ ε (g y) < 2 * ε (g u) := by
  refine exists_majorant_of_local (P := fun u d => ∀ y, dist y u < d →
    dist (g y) (g u) < ε (g u) / 4 ∧ ε (g y) < 2 * ε (g u))
    (fun u a b _ ab h y hy => h y (hy.trans_le ab)) fun u₀ => ?_
  have c : ContinuousAt (fun y => (g y, ε (g y))) u₀ :=
    (g.continuous.prodMk (ε.continuous.comp g.continuous)).continuousAt
  have e₀ := hε (g u₀)
  have nhd : ∀ᶠ y in 𝓝 u₀, dist (g y) (g u₀) < ε (g u₀) / 16 ∧
      dist (ε (g y)) (ε (g u₀)) < ε (g u₀) / 4 :=
    (Metric.tendsto_nhds.1 g.continuous.continuousAt _ (by linarith)).and
      (Metric.tendsto_nhds.1 (ε.continuous.comp g.continuous).continuousAt _ (by linarith))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 nhd
  refine ⟨r / 2, half_pos hr, Metric.eventually_nhds_iff.2 ⟨r / 2, half_pos hr,
    fun u hu y hy => ?_⟩⟩
  have hu' := h (hu.trans (half_lt_self hr))
  have hy' := h (show dist y u₀ < r by linarith [dist_triangle y u u₀])
  rw [Real.dist_eq, abs_lt] at hu' hy'
  refine ⟨?_, by linarith [hu'.2.1, hy'.2.2]⟩
  linarith [dist_triangle_right (g y) (g u) (g u₀), hu'.1, hy'.1, hu'.2.1]

private theorem exists_majorantNhd_subset (f g : M ≃ₜ M) (δ : C(M, ℝ))
    (hg : g ∈ majorantNhd f δ) :
    ∃ δ' : C(M, ℝ), (∀ x, 0 < δ' x) ∧ majorantNhd g δ' ⊆ majorantNhd f δ := by
  let δ' : C(M, ℝ) := ⟨fun y => δ (f (g.symm y)) - dist (f (g.symm y)) y,
    (δ.continuous.comp (f.continuous.comp g.symm.continuous)).sub
      ((f.continuous.comp g.symm.continuous).dist continuous_id)⟩
  refine ⟨δ', fun y => ?_, fun h hh x => ?_⟩
  · have := hg (g.symm y)
    rw [g.apply_symm_apply] at this
    exact sub_pos.2 this
  · have := hh x
    change dist (g x) (h x) < δ (f (g.symm (g x))) - dist (f (g.symm (g x))) (g x) at this
    rw [g.symm_apply_apply] at this
    linarith [dist_triangle (f x) (g x) (h x)]

private theorem isOpen_majorantTopology_iff (s : Set (M ≃ₜ M)) :
    IsOpen[majorantTopology M] s ↔
      ∀ g ∈ s, ∃ δ : C(M, ℝ), (∀ x, 0 < δ x) ∧ majorantNhd g δ ⊆ s := by
  have mem : ∀ (g : M ≃ₜ M) (δ : C(M, ℝ)), (∀ x, 0 < δ x) → g ∈ majorantNhd g δ :=
    fun g δ h x => by simpa using h (g x)
  refine ⟨fun hs => ?_, fun h => ?_⟩
  · induction hs with
    | basic N hN =>
      obtain ⟨f, δ, -, rfl⟩ := hN
      exact fun g hg => exists_majorantNhd_subset f g δ hg
    | univ => exact fun _ _ => ⟨1, fun _ => one_pos, subset_univ _⟩
    | inter a b _ _ ha hb =>
      intro g hg
      obtain ⟨δ, hδ, sa⟩ := ha g hg.1
      obtain ⟨δ', hδ', sb⟩ := hb g hg.2
      exact ⟨δ ⊓ δ', fun x => lt_min (hδ x) (hδ' x), subset_inter
        (fun h hh => sa fun x => (hh x).trans_le (min_le_left _ _))
        (fun h hh => sb fun x => (hh x).trans_le (min_le_right _ _))⟩
    | sUnion A _ ih =>
      rintro g ⟨t, ht, hg⟩
      obtain ⟨δ, hδ, sub⟩ := ih t ht g hg
      exact ⟨δ, hδ, sub.trans (subset_sUnion_of_mem ht)⟩
  · let _ := majorantTopology M
    refine isOpen_iff_forall_mem_open.2 fun g hg => ?_
    obtain ⟨δ, hδ, sub⟩ := h g hg
    exact ⟨majorantNhd g δ, sub, isOpen_generateFrom_of_mem ⟨g, δ, hδ, rfl⟩, mem g δ hδ⟩

theorem continuous_trans_majorantTopology :
    Continuous[@instTopologicalSpaceProd _ _ (majorantTopology M) (majorantTopology M),
      majorantTopology M] fun p : (M ≃ₜ M) × (M ≃ₜ M) => p.1.trans p.2 := by
  let _ := majorantTopology M
  refine continuous_def.2 fun s hs => isOpen_prod_iff.2 fun g₁ g₂ hg => ?_
  obtain ⟨ε, hε, sub⟩ := (isOpen_majorantTopology_iff s).1 hs _ hg
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_majorant_comp g₂ ε hε
  let δ₂ : C(M, ℝ) := ⟨fun w => ε w / 8, ε.continuous.div_const 8⟩
  have hδ₂ : ∀ w, 0 < δ₂ w := fun w => div_pos (hε w) (by norm_num)
  refine ⟨majorantNhd g₁ δ₁, majorantNhd g₂ δ₂,
    isOpen_generateFrom_of_mem ⟨g₁, δ₁, hδ₁, rfl⟩,
    isOpen_generateFrom_of_mem ⟨g₂, δ₂, hδ₂, rfl⟩,
    fun x => by simpa using hδ₁ (g₁ x), fun x => by simpa using hδ₂ (g₂ x), ?_⟩
  rintro ⟨k₁, k₂⟩ ⟨hk₁, hk₂⟩
  refine sub fun x => ?_
  have a := h₁ (g₁ x) (k₁ x) (by rw [dist_comm]; exact hk₁ x)
  have b : dist (g₂ (k₁ x)) (k₂ (k₁ x)) < ε (g₂ (k₁ x)) / 8 := hk₂ (k₁ x)
  change dist (g₂ (g₁ x)) (k₂ (k₁ x)) < ε (g₂ (g₁ x))
  have := hε (g₂ (g₁ x))
  linarith [dist_triangle (g₂ (g₁ x)) (g₂ (k₁ x)) (k₂ (k₁ x)), a.1, a.2,
    dist_comm (g₂ (g₁ x)) (g₂ (k₁ x))]

theorem continuous_symm_majorantTopology :
    Continuous[majorantTopology M, majorantTopology M] fun g : M ≃ₜ M => g.symm := by
  let _ := majorantTopology M
  refine continuous_def.2 fun s hs => (isOpen_majorantTopology_iff _).2 fun g hg => ?_
  obtain ⟨ε, hε, sub⟩ := (isOpen_majorantTopology_iff s).1 hs _ hg
  have loc : ∀ u₀ : M, ∃ r > 0, ∀ᶠ u in 𝓝 u₀, ∀ y, dist y u < r →
      dist (g.symm y) (g.symm u) < ε (g.symm y) := by
    intro u₀
    have e₀ := hε (g.symm u₀)
    have nhd : ∀ᶠ y in 𝓝 u₀, dist (g.symm y) (g.symm u₀) < ε (g.symm u₀) / 4 ∧
        dist (ε (g.symm y)) (ε (g.symm u₀)) < ε (g.symm u₀) / 4 :=
      (Metric.tendsto_nhds.1 g.symm.continuous.continuousAt _ (by linarith)).and
        (Metric.tendsto_nhds.1 (ε.continuous.comp g.symm.continuous).continuousAt _
          (by linarith))
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 nhd
    refine ⟨r / 2, half_pos hr, Metric.eventually_nhds_iff.2 ⟨r / 2, half_pos hr,
      fun u hu y hy => ?_⟩⟩
    have hu' := h (hu.trans (half_lt_self hr))
    have hy' := h (show dist y u₀ < r by linarith [dist_triangle y u u₀])
    rw [Real.dist_eq, abs_lt] at hy'
    linarith [dist_triangle_right (g.symm y) (g.symm u) (g.symm u₀), hu'.1, hy'.1, hy'.2.1]
  obtain ⟨δ, hδ, h⟩ := exists_majorant_of_local
    (P := fun u d => ∀ y, dist y u < d → dist (g.symm y) (g.symm u) < ε (g.symm y))
    (fun u a b _ ab h y hy => h y (hy.trans_le ab)) loc
  refine ⟨δ, hδ, fun k hk => sub fun y => ?_⟩
  have near := hk (k.symm y)
  rw [k.apply_symm_apply, dist_comm] at near
  have := h (g (k.symm y)) y near
  rw [g.symm_apply_apply] at this
  exact this

end Majorant

end Novikov
