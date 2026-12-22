module

public import Novikov.HomotopySphere.Gluing
public import Novikov.HomotopySphere.Framed.SumLemma.Neck

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (CompactManifold IsSmoothOpenEmbedding)

theorem isSmoothOpenEmbedding_of_inverse {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    [Nonempty M] {f : M → N} (hf : IsOpenEmbedding f) (hs : ContMDiff I J ∞ f) (g : N → M)
    (hgf : ∀ a, g (f a) = a) (hg : ∀ a, ContMDiffAt J I ∞ g (f a)) :
    IsSmoothOpenEmbedding I J f := by
  refine ⟨hf, fun x => ?_⟩
  set e := hf.toOpenPartialHomeomorph f with he
  have h : Framed.SumLemma.SmoothPair I J e := by
    refine ⟨hs.contMDiffOn, fun y hy => ?_⟩
    rw [he, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hy
    obtain ⟨a, rfl⟩ := hy
    refine ((hg a).congr_of_eventuallyEq ?_).contMDiffWithinAt
    have ht : range f ∈ 𝓝 (f a) := hf.isOpen_range.mem_nhds (mem_range_self a)
    filter_upwards [ht] with w hw
    obtain ⟨b, rfl⟩ := hw
    rw [hgf]
    exact hf.toOpenPartialHomeomorph_left_inv f
  exact h.isLocalDiffeomorphAt (fun _ _ => rfl) (by simp [he])

theorem contMDiffAt_sum_inl {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {A B C : Type*}
    [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H B]
    [TopologicalSpace C] [ChartedSpace H' C] [Nonempty H] {f : A ⊕ B → C} {a : A}
    (h : ContMDiffAt I J ∞ (f ∘ Sum.inl) a) : ContMDiffAt I J ∞ f (Sum.inl a) := by
  have r : ContMDiff I I ∞ (Sum.elim id fun _ : B => a) := contMDiff_id.sumElim contMDiff_const
  have h' := ContMDiffAt.comp (Sum.inl a) (g := f ∘ Sum.inl) h (r _)
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_range_inl.mem_nhds (mem_range_self a)] with x hx
  obtain ⟨b, rfl⟩ := hx
  rfl

theorem contMDiffAt_sum_inr {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {A B C : Type*}
    [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H B]
    [TopologicalSpace C] [ChartedSpace H' C] [Nonempty H] {f : A ⊕ B → C} {b : B}
    (h : ContMDiffAt I J ∞ (f ∘ Sum.inr) b) : ContMDiffAt I J ∞ f (Sum.inr b) := by
  have r : ContMDiff I I ∞ (Sum.elim (fun _ : A => b) id) := contMDiff_const.sumElim contMDiff_id
  have h' := ContMDiffAt.comp (Sum.inr b) (g := f ∘ Sum.inr) h (r _)
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_range_inr.mem_nhds (mem_range_self b)] with x hx
  obtain ⟨a, rfl⟩ := hx
  rfl

def CompactManifold.puncture {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (M : CompactManifold.{u} I) (p : M) :
    Opens M :=
  ⟨{p}ᶜ, isOpen_compl_singleton⟩

theorem exists_gluingAlong {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [LocallyCompactSpace H]
    [SecondCountableTopology H] {Z : Type} [TopologicalSpace Z] [ChartedSpace H' Z]
    (M₁ M₂ : CompactManifold.{u} I) (d₁ : Z → M₁) (d₂ : Z → M₂)
    (h₁ : IsSmoothOpenEmbedding J I d₁) (h₂ : IsSmoothOpenEmbedding J I d₂) (K : Set Z)
    (hKc : IsClosed K) (A₁ : Opens M₁) (A₂ : Opens M₂)
    (hA₁ : (A₁ : Set M₁) = (d₁ '' K)ᶜ) (hA₂ : (A₂ : Set M₂) = (d₂ '' K)ᶜ) (flip : Z → Z)
    (ρ : Z → ℝ) (hρ : Continuous ρ) (hρ0 : ∀ z, 0 ≤ ρ z) (hρz : ∀ z, ρ z = 0 ↔ z ∈ K)
    (hρc : ∀ b < (1 : ℝ), IsCompact {z | ρ z ≤ b}) (hfz : ∀ {z}, z ∉ K → flip z ∉ K)
    (hff : ∀ {z}, z ∉ K → flip (flip z) = z) (hρf : ∀ z, z ∉ K → ρ (flip z) = 1 - ρ z)
    (hflips : ∀ z, z ∉ K → ContMDiffAt J J ∞ flip z) (hz : ∃ z, z ∉ K) :
    ∃ (W : CompactManifold.{u} I) (o₁ : A₁ → W) (o₂ : A₂ → W), IsSmoothOpenEmbedding I I o₁ ∧
        IsSmoothOpenEmbedding I I o₂ ∧ range o₁ ∪ range o₂ = univ ∧
        ∀ a b, o₁ a = o₂ b ↔ ∃ z, z ∉ K ∧ d₁ z = a ∧ d₂ (flip z) = b := by
  have : Nonempty Z := ⟨hz.choose⟩
  have : Nonempty H := ⟨chartAt H (d₁ hz.choose) (d₁ hz.choose)⟩
  have m₁ : ∀ a : M₁, a ∈ A₁ ↔ a ∉ d₁ '' K := fun a => by
    change a ∈ (A₁ : Set M₁) ↔ _
    rw [hA₁]
    rfl
  have m₂ : ∀ a : M₂, a ∈ A₂ ↔ a ∉ d₂ '' K := fun a => by
    change a ∈ (A₂ : Set M₂) ↔ _
    rw [hA₂]
    rfl
  have hd₁ : ∀ z : Z, z ∉ K → d₁ z ∈ A₁ := fun z hz =>
    (m₁ _).2 fun h => hz (h₁.isOpenEmbedding.injective.mem_set_image.1 h)
  have hd₂ : ∀ z : Z, z ∉ K → d₂ z ∈ A₂ := fun z hz =>
    (m₂ _).2 fun h => hz (h₂.isOpenEmbedding.injective.mem_set_image.1 h)
  set R : A₁ → A₂ → Prop := fun a b => ∃ z : Z,
    z ∉ K ∧ d₁ z = a ∧ d₂ (flip z) = b with hR
  have hRa : ∀ a a' b, R a b → R a' b → a = a' := by
    rintro a a' b ⟨z, hz, ha, hb⟩ ⟨z', hz', ha', hb'⟩
    have h := h₂.isOpenEmbedding.injective (hb.trans hb'.symm)
    have e : z = z' := by
      rw [← hff hz, h, hff hz']
    exact Subtype.ext (ha.symm.trans (e ▸ ha'))
  have hRb : ∀ a b b', R a b → R a b' → b = b' := by
    rintro a b b' ⟨z, -, ha, hb⟩ ⟨z', -, ha', hb'⟩
    have e : z = z' := h₁.isOpenEmbedding.injective (ha.trans ha'.symm)
    exact Subtype.ext (hb.symm.trans (e ▸ hb'))
  set Q : A₁ ⊕ A₂ → A₁ ⊕ A₂ → Prop := fun a b => a = b ∨
    (∃ x y, R x y ∧ a = Sum.inl x ∧ b = Sum.inr y) ∨
      (∃ x y, R x y ∧ a = Sum.inr y ∧ b = Sum.inl x) with hQ
  have hQe : Equivalence Q := by
    refine ⟨fun a => Or.inl rfl, fun {a b} h => ?_, fun {a b c} h h' => ?_⟩
    · rcases h with rfl | ⟨x, y, hxy, ha, hb⟩ | ⟨x, y, hxy, ha, hb⟩
      exacts [Or.inl rfl, Or.inr (Or.inr ⟨x, y, hxy, hb, ha⟩),
        Or.inr (Or.inl ⟨x, y, hxy, hb, ha⟩)]
    · rcases h with rfl | ⟨x, y, hxy, ha, hb⟩ | ⟨x, y, hxy, ha, hb⟩
      · exact h'
      · rcases h' with rfl | ⟨x', y', hxy', hb', hc⟩ | ⟨x', y', hxy', hb', hc⟩
        · exact Or.inr (Or.inl ⟨x, y, hxy, ha, hb⟩)
        · exact absurd (hb.symm.trans hb') Sum.inr_ne_inl
        · have e : y = y' := Sum.inr_injective (hb.symm.trans hb')
          exact Or.inl (by rw [ha, hc, hRa x x' y hxy (e ▸ hxy')])
      · rcases h' with rfl | ⟨x', y', hxy', hb', hc⟩ | ⟨x', y', hxy', hb', hc⟩
        · exact Or.inr (Or.inr ⟨x, y, hxy, ha, hb⟩)
        · have e : x = x' := Sum.inl_injective (hb.symm.trans hb')
          exact Or.inl (by rw [ha, hc, hRb x y y' hxy (e ▸ hxy')])
        · exact absurd (hb.symm.trans hb') Sum.inl_ne_inr
  let S : Setoid (A₁ ⊕ A₂) := ⟨Q, hQe⟩
  set X := Quotient S with hX
  set q : A₁ ⊕ A₂ → X := Quotient.mk S with hq
  have hqc : Continuous q := continuous_quotient_mk'
  have hquot : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hqs : Surjective q := Quotient.mk_surjective
  have hqeq : ∀ a b, q a = q b ↔ Q a b := fun a b => Quotient.eq
  have hll : Injective (q ∘ Sum.inl) := fun a b h => by
    rcases (hqeq _ _).1 h with h | ⟨x, y, -, -, h⟩ | ⟨x, y, -, h, -⟩
    exacts [Sum.inl_injective h, absurd h Sum.inl_ne_inr, absurd h Sum.inl_ne_inr]
  have hrr : Injective (q ∘ Sum.inr) := fun a b h => by
    rcases (hqeq _ _).1 h with h | ⟨x, y, -, h, -⟩ | ⟨x, y, -, -, h⟩
    exacts [Sum.inr_injective h, absurd h Sum.inr_ne_inl, absurd h Sum.inr_ne_inl]
  have hlr : ∀ a b, q (Sum.inl a) = q (Sum.inr b) ↔ R a b := fun a b => by
    rw [hqeq]
    constructor
    · rintro (h | ⟨x, y, hxy, ha, hb⟩ | ⟨x, y, -, ha, -⟩)
      · exact absurd h Sum.inl_ne_inr
      · rwa [Sum.inl_injective ha, Sum.inr_injective hb]
      · exact absurd ha Sum.inl_ne_inr
    · exact fun h => Or.inr (Or.inl ⟨a, b, h, rfl, rfl⟩)
  obtain ⟨g₁, hg₁, hg₁s⟩ := exists_smooth_inverse h₁
  obtain ⟨g₂, hg₂, hg₂s⟩ := exists_smooth_inverse h₂
  set F₁₂ : Z → M₂ := fun z => d₂ (flip z) with hF₁₂
  set F₂₁ : Z → M₁ := fun z => d₁ (flip z) with hF₂₁
  have hRsymm : ∀ a b, R a b ↔ ∃ z : Z,
      z ∉ K ∧ d₂ z = b ∧ d₁ (flip z) = a := fun a b => by
    constructor
    · rintro ⟨z, hz, ha, hb⟩
      exact ⟨flip z, hfz hz, hb, by rw [hff hz]; exact ha⟩
    · rintro ⟨z, hz, hb, ha⟩
      exact ⟨flip z, hfz hz, ha, by rw [hff hz]; exact hb⟩
  have hflipo : ∀ O : Set (Z), IsOpen O →
      IsOpen {z : Z | z ∉ K ∧ flip z ∈ O} := by
    intro O hO
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    have h₀ : ∀ᶠ y : Z in 𝓝 z, y ∉ K := hKc.isOpen_compl.mem_nhds hz.1
    exact h₀.and ((hflips _ hz.1).continuousAt.preimage_mem_nhds (hO.mem_nhds hz.2))
  have hqo₁ : IsOpenMap (q ∘ Sum.inl) := by
    intro V hV
    rw [← hquot.isOpen_preimage, isOpen_sum_iff]
    constructor
    · have e : Sum.inl ⁻¹' (q ⁻¹' ((q ∘ Sum.inl) '' V)) = V :=
        hll.preimage_image V
      rwa [e]
    · have e : Sum.inr ⁻¹' (q ⁻¹' ((q ∘ Sum.inl) '' V)) =
          Subtype.val ⁻¹' (d₂ '' {z : Z |
            z ∉ K ∧ flip z ∈ d₁ ⁻¹' (Subtype.val '' V)}) := by
        ext b
        constructor
        · rintro ⟨a, ha, h⟩
          obtain ⟨z, hz, hb, ha'⟩ := (hRsymm a b).1 ((hlr a b).1 h)
          exact ⟨z, ⟨hz, a, ha, ha'.symm⟩, hb⟩
        · rintro ⟨z, ⟨hz, a, ha, ha'⟩, hb⟩
          exact ⟨a, ha, (hlr a b).2 ((hRsymm a b).2 ⟨z, hz, hb, ha'.symm⟩)⟩
      rw [e]
      exact (h₂.isOpenEmbedding.isOpenMap _ (hflipo _ ((A₁.isOpen.isOpenMap_subtype_val V hV).preimage
        h₁.isOpenEmbedding.continuous))).preimage continuous_subtype_val
  have hqo₂ : IsOpenMap (q ∘ Sum.inr) := by
    intro V hV
    rw [← hquot.isOpen_preimage, isOpen_sum_iff]
    constructor
    · have e : Sum.inl ⁻¹' (q ⁻¹' ((q ∘ Sum.inr) '' V)) =
          Subtype.val ⁻¹' (d₁ '' {z : Z |
            z ∉ K ∧ flip z ∈ d₂ ⁻¹' (Subtype.val '' V)}) := by
        ext a
        constructor
        · rintro ⟨b, hb, h⟩
          obtain ⟨z, hz, ha, hb'⟩ := (hlr a b).1 h.symm
          exact ⟨z, ⟨hz, b, hb, hb'.symm⟩, ha⟩
        · rintro ⟨z, ⟨hz, b, hb, hb'⟩, ha⟩
          exact ⟨b, hb, ((hlr a b).2 ⟨z, hz, ha, hb'.symm⟩).symm⟩
      rw [e]
      exact (h₁.isOpenEmbedding.isOpenMap _ (hflipo _ ((A₂.isOpen.isOpenMap_subtype_val V hV).preimage
        h₂.isOpenEmbedding.continuous))).preimage continuous_subtype_val
    · have e : Sum.inr ⁻¹' (q ⁻¹' ((q ∘ Sum.inr) '' V)) = V :=
        hrr.preimage_image V
      rwa [e]
  have hqo : IsOpenMap q := by
    have e : q = Sum.elim (q ∘ Sum.inl) (q ∘ Sum.inr) := by
      funext x
      cases x <;> rfl
    rw [e]
    exact isOpenMap_sumElim.2 ⟨hqo₁, hqo₂⟩
  have hgraph : IsClosed {p : A₁ × A₂ | R p.1 p.2} := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
    have : LocallyCompactSpace M₁ := inferInstance
    have : LocallyCompactSpace A₁ := A₁.isOpen.locallyCompactSpace
    have : LocallyCompactSpace A₂ := A₂.isOpen.locallyCompactSpace
    obtain ⟨K₁, hK₁, hp₁K⟩ := exists_compact_mem_nhds p.1
    obtain ⟨K₂, hK₂, hp₂K⟩ := exists_compact_mem_nhds p.2
    have away : ∀ {M : CompactManifold.{u} I} (d : Z → M),
        Continuous d → ∀ (A : Opens M) (L : Set A), IsCompact L → (∀ a ∈ A, a ∉ d '' K) →
        ∃ ε > (0 : ℝ), ∀ z : Z, d z ∈ Subtype.val '' L → ε ≤ ρ z := by
      intro M d hd A L hL hA
      have hc : IsClosed (Subtype.val '' L : Set M) := (hL.image continuous_subtype_val).isClosed
      have h0 : ∀ z ∈ K, d z ∉ Subtype.val '' L := by
        rintro z hz ⟨a, -, ha⟩
        exact hA a a.2 ⟨z, hz, ha.symm⟩
      set S := {z : Z | ρ z ≤ 1 / 2} ∩ d ⁻¹' (Subtype.val '' L) with hS
      have hSc : IsCompact S := (hρc _ (by norm_num)).inter_right (hc.preimage hd)
      rcases S.eq_empty_or_nonempty with h | h
      · refine ⟨1 / 2, by norm_num, fun z hz => le_of_not_gt fun hlt => ?_⟩
        have : z ∈ S := ⟨hlt.le, hz⟩
        rwa [h] at this
      · obtain ⟨m, hm, hmin⟩ := hSc.exists_isMinOn h hρ.continuousOn
        have hm0 : 0 < ρ m := (hρ0 m).lt_of_ne' fun e => h0 m ((hρz m).1 e) hm.2
        refine ⟨min (ρ m) (1 / 2), lt_min hm0 (by norm_num), fun z hz => ?_⟩
        by_cases c' : ρ z ≤ 1 / 2
        · exact (min_le_left _ _).trans (hmin ⟨c', hz⟩)
        · exact (min_le_right _ _).trans (not_le.mp c').le
    obtain ⟨ε₁, hε₁, ha₁⟩ := away d₁ h₁.isOpenEmbedding.continuous A₁ K₁ hK₁ fun a => (m₁ a).1
    obtain ⟨ε₂, hε₂, ha₂⟩ := away d₂ h₂.isOpenEmbedding.continuous A₂ K₂ hK₂ fun a => (m₂ a).1
    set L' : Set (Z) := {z | ε₁ ≤ ρ z ∧ ρ z ≤ 1 - ε₂} with hL'
    have hL'c : IsCompact L' :=
      (hρc _ (sub_lt_self 1 hε₂)).of_isClosed_subset
        ((isClosed_le continuous_const hρ).inter (isClosed_le hρ continuous_const))
        fun _ hz => hz.2
    have hL'0 : ∀ z ∈ L', z ∉ K := fun z hz e => by
      have h := hz.1
      rw [(hρz z).2 e] at h
      exact (hε₁.trans_le h).false
    set G : Z → M₁ × M₂ := fun z => (d₁ z, d₂ (flip z)) with hG
    have hGc : ContinuousOn G L' := fun z hz =>
      (h₁.isOpenEmbedding.continuous.continuousAt.prodMk
        (h₂.isOpenEmbedding.continuous.continuousAt.comp
          (hflips z (hL'0 z hz)).continuousAt)).continuousWithinAt
    have hGL : IsClosed (G '' L') := (hL'c.image_of_continuousOn hGc).isClosed
    set j : A₁ × A₂ → M₁ × M₂ := Prod.map Subtype.val Subtype.val with hj
    have hjc : Continuous j := continuous_subtype_val.prodMap continuous_subtype_val
    have hpG : j p ∉ G '' L' := by
      rintro ⟨z, hz, h⟩
      exact hp ⟨z, hL'0 z hz, congrArg Prod.fst h, congrArg Prod.snd h⟩
    filter_upwards [prod_mem_nhds hp₁K hp₂K,
      hjc.continuousAt.preimage_mem_nhds (hGL.isOpen_compl.mem_nhds hpG)] with r hr hrG
    rintro ⟨z, hz, ha, hb⟩
    refine hrG ⟨z, ⟨ha₁ z ⟨r.1, hr.1, ha.symm⟩, ?_⟩, Prod.ext ha hb⟩
    have h := ha₂ (flip z) ⟨r.2, hr.2, hb.symm⟩
    rw [hρf z hz] at h
    linarith
  have : T2Space X := by
    refine (t2Space_iff_of_isOpenQuotientMap ⟨hqs, hqc, hqo⟩).2 ?_
    have e : {p : (A₁ ⊕ A₂) × (A₁ ⊕ A₂) | q p.1 = q p.2} =
        (diagonal (A₁ ⊕ A₂)) ∪
          (Prod.map Sum.inl Sum.inr '' {p : A₁ × A₂ | R p.1 p.2}) ∪
          (Prod.map Sum.inr Sum.inl '' (Prod.swap '' {p : A₁ × A₂ | R p.1 p.2})) := by
      ext ⟨a, b⟩
      constructor
      · intro h
        rcases (hqeq a b).1 h with h | ⟨x, y, hxy, ha, hb⟩ | ⟨x, y, hxy, ha, hb⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨(x, y), hxy, Prod.ext ha.symm hb.symm⟩)
        · exact Or.inr ⟨(y, x), ⟨(x, y), hxy, rfl⟩, Prod.ext ha.symm hb.symm⟩
      · rintro ((h | ⟨⟨x, y⟩, hxy, h⟩) | ⟨_, ⟨⟨x, y⟩, hxy, rfl⟩, h⟩)
        · exact congrArg q h
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
          exact (hlr x y).2 hxy
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
          exact ((hlr x y).2 hxy).symm
    rw [e]
    refine (isClosed_diagonal.union ?_).union ?_
    · exact (IsClosedEmbedding.inl.prodMap IsClosedEmbedding.inr).isClosedMap _ hgraph
    · exact (IsClosedEmbedding.inr.prodMap IsClosedEmbedding.inl).isClosedMap _
        ((Homeomorph.prodComm A₁ A₂).isClosedMap _ hgraph)
  have : CompactSpace X := by
    set B : Set (Z) := {z | ρ z < 1 / 2} with hB
    have hBo : IsOpen B := isOpen_lt hρ continuous_const
    have hC : ∀ {M : CompactManifold.{u} I} (d : Z → M) (A : Opens M),
        IsOpenEmbedding d → (∀ a, a ∈ A ↔ a ∉ d '' K) →
        IsCompact (Subtype.val ⁻¹' (d '' B)ᶜ : Set A) := by
      intro M d A hd hA
      refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
      have e : Subtype.val '' (Subtype.val ⁻¹' (d '' B)ᶜ : Set A) = (d '' B)ᶜ := by
        refine Subset.antisymm ?_ fun x hx => ⟨⟨x, (hA x).2 fun h => hx ?_⟩, hx, rfl⟩
        · rintro _ ⟨a, ha, rfl⟩
          exact ha
        · refine image_mono (fun z hz => ?_) h
          change ρ z < 1 / 2
          rw [(hρz _).2 hz]
          norm_num
      rw [e]
      exact (hd.isOpenMap _ hBo).isClosed_compl.isCompact
    refine ⟨?_⟩
    have e : (univ : Set X) =
        (q ∘ Sum.inl) '' (Subtype.val ⁻¹' (d₁ '' B)ᶜ) ∪
          (q ∘ Sum.inr) '' (Subtype.val ⁻¹' (d₂ '' B)ᶜ) := by
      refine (eq_univ_of_forall fun x => ?_).symm
      obtain ⟨a | b, rfl⟩ := hqs x
      · by_cases ha : a.1 ∈ d₁ '' B
        · obtain ⟨z, hz, ha⟩ := ha
          have hz0 : z ∉ K := fun e => (m₁ _).1 a.2 ⟨z, e, ha⟩
          refine Or.inr ⟨⟨d₂ (flip z), hd₂ _ (hfz hz0)⟩, ?_,
            ((hlr a _).2 ⟨z, hz0, ha, rfl⟩).symm⟩
          rintro ⟨w, hw, h⟩
          have e := h₂.isOpenEmbedding.injective h
          rw [e] at hw
          have h' : ρ (flip z) < 1 / 2 := hw
          rw [hρf z hz0] at h'
          have h'' : ρ z < 1 / 2 := hz
          linarith
        · exact Or.inl ⟨a, ha, rfl⟩
      · by_cases hb : b.1 ∈ d₂ '' B
        · obtain ⟨z, hz, hb⟩ := hb
          have hz0 : z ∉ K := fun e => (m₂ _).1 b.2 ⟨z, e, hb⟩
          refine Or.inl ⟨⟨d₁ (flip z), hd₁ _ (hfz hz0)⟩, ?_,
            (hlr _ b).2 ((hRsymm _ b).2 ⟨z, hz0, hb, rfl⟩)⟩
          rintro ⟨w, hw, h⟩
          have e := h₁.isOpenEmbedding.injective h
          rw [e] at hw
          have h' : ρ (flip z) < 1 / 2 := hw
          rw [hρf z hz0] at h'
          have h'' : ρ z < 1 / 2 := hz
          linarith
        · exact Or.inr ⟨b, hb, rfl⟩
    rw [e]
    exact ((hC d₁ A₁ h₁.isOpenEmbedding m₁).image (hqc.comp continuous_inl)).union
      ((hC d₂ A₂ h₂.isOpenEmbedding m₂).image (hqc.comp continuous_inr))
  have hlocal : IsLocalHomeomorph q := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun u => ?_
    rcases u with a | b
    · refine ⟨range Sum.inl, isOpen_range_inl.mem_nhds (mem_range_self a),
        IsOpenEmbedding.of_continuous_injective_isOpenMap
          (hqc.comp continuous_subtype_val) ?_ ?_⟩
      · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
        exact Subtype.ext (congrArg Sum.inl (hll h))
      · intro V hV
        have e : (range Sum.inl : Set (A₁ ⊕ A₂)).domRestrict q '' V =
            (q ∘ Sum.inl) '' (Sum.inl ⁻¹' (Subtype.val '' V)) := by
          rw [image_comp, image_preimage_eq_of_subset (Subtype.coe_image_subset _ _), image_image]
          rfl
        rw [e]
        exact hqo₁ _ ((isOpen_range_inl.isOpenMap_subtype_val V hV).preimage continuous_inl)
    · refine ⟨range Sum.inr, isOpen_range_inr.mem_nhds (mem_range_self b),
        IsOpenEmbedding.of_continuous_injective_isOpenMap
          (hqc.comp continuous_subtype_val) ?_ ?_⟩
      · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
        exact Subtype.ext (congrArg Sum.inr (hrr h))
      · intro V hV
        have e : (range Sum.inr : Set (A₁ ⊕ A₂)).domRestrict q '' V =
            (q ∘ Sum.inr) '' (Sum.inr ⁻¹' (Subtype.val '' V)) := by
          rw [image_comp, image_preimage_eq_of_subset (Subtype.coe_image_subset _ _), image_image]
          rfl
        rw [e]
        exact hqo₂ _ ((isOpen_range_inr.isOpenMap_subtype_val V hV).preimage continuous_inr)
  have htrans : ∀ a b, q a = q b → ∃ g : A₁ ⊕ A₂ → A₁ ⊕ A₂,
      ContMDiffAt (I) (I) ∞ g a ∧ g a = b ∧
        ∀ᶠ v in 𝓝 a, q (g v) = q v := by
    intro a b h
    rcases (hqeq a b).1 h with rfl | ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
    · exact ⟨id, contMDiffAt_id, rfl, Eventually.of_forall fun _ => rfl⟩
    · obtain ⟨z, hz, hx, hy⟩ := hxy
      classical
      let φ : A₁ → A₂ := fun a =>
        if h : d₂ (flip (g₁ a)) ∈ A₂ then ⟨_, h⟩ else y
      have hg₁x : g₁ x = z := by rw [← hx, hg₁]
      have hev : ∀ᶠ a : A₁ in 𝓝 x, ∃ w : Z,
          w ∉ K ∧ d₁ w = a ∧ g₁ a = w := by
        have ho : IsOpen (d₁ '' Kᶜ) := h₁.isOpenEmbedding.isOpenMap _ hKc.isOpen_compl
        filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
          (ho.mem_nhds ⟨z, hz, hx⟩)] with a ha
        obtain ⟨w, hw, hwa⟩ := ha
        exact ⟨w, hw, hwa, by rw [← hwa, hg₁]⟩
      have hφ : ∀ᶠ a : A₁ in 𝓝 x, (φ a : M₂) = d₂ (flip (g₁ a)) ∧ R a (φ a) := by
        filter_upwards [hev] with a ha
        obtain ⟨w, hw, hwa, hga⟩ := ha
        have hm : d₂ (flip (g₁ a)) ∈ A₂ := hga.symm ▸ hd₂ _ (hfz hw)
        have e : φ a = ⟨_, hm⟩ := dite_eq_left hm
        refine ⟨congrArg Subtype.val e, w, hw, hwa, ?_⟩
        rw [e, ← hga]
      have hφs : ContMDiffAt (I) (I) ∞ φ x := by
        refine contMDiffAt_opens ?_
        have c₁ : ContMDiffAt (I) J ∞ (fun a : A₁ => g₁ a) x := by
          have h := hg₁s z
          rw [hx] at h
          exact h.comp x contMDiff_subtype_val.contMDiffAt
        have c₂ : ContMDiffAt (I) J ∞ (fun a : A₁ => flip (g₁ a)) x := by
          have h := hflips z hz
          rw [← hg₁x] at h
          exact h.comp x c₁
        have c₃ := (h₂.isLocalDiffeomorph.contMDiff _).comp x c₂
        exact c₃.congr_of_eventuallyEq (hφ.mono fun a ha => ha.1)
      refine ⟨Sum.elim (Sum.inr ∘ φ) Sum.inr, ?_, ?_, ?_⟩
      · have c : ContMDiffAt (I) (I) ∞ (Sum.inr ∘ φ) x :=
          (ContMDiff.inr (M := A₁) (φ x)).comp x hφs
        exact contMDiffAt_sum_inl c
      · have e : φ x = y := by
          refine Subtype.ext ?_
          rw [hφ.self_of_nhds.1, hg₁x]
          exact hy
        exact congrArg Sum.inr e
      · rw [nhds_inl, eventually_map]
        filter_upwards [hφ] with a ha
        exact ((hlr a (φ a)).2 ha.2).symm
    · obtain ⟨z, hz, hy, hx⟩ := (hRsymm x y).1 hxy
      classical
      let φ : A₂ → A₁ := fun b =>
        if h : d₁ (flip (g₂ b)) ∈ A₁ then ⟨_, h⟩ else x
      have hg₂y : g₂ y = z := by rw [← hy, hg₂]
      have hev : ∀ᶠ b : A₂ in 𝓝 y, ∃ w : Z,
          w ∉ K ∧ d₂ w = b ∧ g₂ b = w := by
        have ho : IsOpen (d₂ '' Kᶜ) := h₂.isOpenEmbedding.isOpenMap _ hKc.isOpen_compl
        filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
          (ho.mem_nhds ⟨z, hz, hy⟩)] with b hb
        obtain ⟨w, hw, hwb⟩ := hb
        exact ⟨w, hw, hwb, by rw [← hwb, hg₂]⟩
      have hφ : ∀ᶠ b : A₂ in 𝓝 y, (φ b : M₁) = d₁ (flip (g₂ b)) ∧ R (φ b) b := by
        filter_upwards [hev] with b hb
        obtain ⟨w, hw, hwb, hgb⟩ := hb
        have hm : d₁ (flip (g₂ b)) ∈ A₁ := hgb.symm ▸ hd₁ _ (hfz hw)
        have e : φ b = ⟨_, hm⟩ := dite_eq_left hm
        refine ⟨congrArg Subtype.val e, (hRsymm _ _).2 ⟨w, hw, hwb, ?_⟩⟩
        rw [e, ← hgb]
      have hφs : ContMDiffAt (I) (I) ∞ φ y := by
        refine contMDiffAt_opens ?_
        have c₁ : ContMDiffAt (I) J ∞ (fun b : A₂ => g₂ b) y := by
          have h := hg₂s z
          rw [hy] at h
          exact h.comp y contMDiff_subtype_val.contMDiffAt
        have c₂ : ContMDiffAt (I) J ∞ (fun b : A₂ => flip (g₂ b)) y := by
          have h := hflips z hz
          rw [← hg₂y] at h
          exact h.comp y c₁
        have c₃ := (h₁.isLocalDiffeomorph.contMDiff _).comp y c₂
        exact c₃.congr_of_eventuallyEq (hφ.mono fun b hb => hb.1)
      refine ⟨Sum.elim Sum.inl (Sum.inl ∘ φ), ?_, ?_, ?_⟩
      · have c : ContMDiffAt (I) (I) ∞ (Sum.inl ∘ φ) y :=
          (ContMDiff.inl (M' := A₂) (φ y)).comp y hφs
        exact contMDiffAt_sum_inr c
      · have e : φ y = x := by
          refine Subtype.ext ?_
          rw [hφ.self_of_nhds.1, hg₂y]
          exact hx
        exact congrArg Sum.inl e
      · rw [nhds_inr, eventually_map]
        filter_upwards [hφ] with b hb
        exact (hlr (φ b) b).2 hb.2
  obtain ⟨cs, hXm, hqsm, hσ⟩ := exists_manifold_of_surjective (I := I) q hlocal
    hqs htrans
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact H X
  have emb : ∀ {A : Type u} [TopologicalSpace A] [ChartedSpace H A] [Nonempty A]
      (i : A → A₁ ⊕ A₂), ContMDiff (I) (I) ∞ i → IsOpenEmbedding (q ∘ i) →
      (∀ _ : A, ∃ r : A₁ ⊕ A₂ → A, (∀ b, r (i b) = b) ∧
        ContMDiff (I) (I) ∞ r) →
      IsSmoothOpenEmbedding (I) (I) (q ∘ i) := by
    intro A _ _ _ i hi he hr
    have hqs' : ContMDiff (I) (I) ∞ q := hqsm
    refine isSmoothOpenEmbedding_of_inverse he (hqs'.comp hi) (invFun (q ∘ i))
      (leftInverse_invFun he.injective) fun a => ?_
    obtain ⟨σ, ha, hσq, hσs⟩ := hσ (i a)
    obtain ⟨r, hri, hr⟩ := hr a
    have ht : (q ∘ i) a ∈ σ.target := by
      have h := σ.map_source ha
      rwa [hσq] at h
    have c₁ : ContMDiffAt (I) (I) ∞ σ.symm ((q ∘ i) a) :=
      (hσs _ ht).contMDiffAt (σ.open_target.mem_nhds ht)
    have c₂ := (hr _).comp ((q ∘ i) a) c₁
    refine c₂.congr_of_eventuallyEq ?_
    have hU : (q ∘ i) '' (i ⁻¹' σ.source) ∈ 𝓝 ((q ∘ i) a) :=
      (he.isOpenMap _ (σ.open_source.preimage hi.continuous)).mem_nhds (mem_image_of_mem _ ha)
    filter_upwards [hU] with x hx
    obtain ⟨b, hb, rfl⟩ := hx
    have h₁ : σ.symm ((q ∘ i) b) = i b := by
      change σ.symm (q (i b)) = i b
      rw [← hσq]
      exact σ.left_inv hb
    change invFun (q ∘ i) ((q ∘ i) b) = r (σ.symm ((q ∘ i) b))
    rw [leftInverse_invFun he.injective, h₁, hri]
  have hoe₁ : IsOpenEmbedding (q ∘ Sum.inl) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hqc.comp continuous_inl) hll hqo₁
  have hoe₂ : IsOpenEmbedding (q ∘ Sum.inr) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hqc.comp continuous_inr) hrr hqo₂
  let W : CompactManifold.{u} (I) := { carrier := X }
  have key₁ : ∀ a : A₁, IsSmoothOpenEmbedding (I) (I) (q ∘ Sum.inl) :=
    fun a =>
      have : Nonempty A₁ := ⟨a⟩
      emb Sum.inl (ContMDiff.inl) hoe₁ fun b =>
        ⟨Sum.elim id fun _ => b, fun _ => rfl, contMDiff_id.sumElim contMDiff_const⟩
  have key₂ : ∀ a : A₂, IsSmoothOpenEmbedding (I) (I) (q ∘ Sum.inr) :=
    fun a =>
      have : Nonempty A₂ := ⟨a⟩
      emb Sum.inr (ContMDiff.inr) hoe₂ fun b =>
        ⟨Sum.elim (fun _ => b) id, fun _ => rfl, contMDiff_const.sumElim contMDiff_id⟩
  obtain ⟨z₀, hz₀⟩ := hz
  refine ⟨W, q ∘ Sum.inl, q ∘ Sum.inr, key₁ ⟨_, hd₁ z₀ hz₀⟩, key₂ ⟨_, hd₂ z₀ hz₀⟩,
    eq_univ_of_forall fun x => ?_, hlr⟩
  obtain ⟨a | b, rfl⟩ := hqs x
  exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨b, rfl⟩]

theorem exists_puncturedGluing {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [LocallyCompactSpace H]
    [SecondCountableTopology H] {Z : Type} [TopologicalSpace Z] [T1Space Z] [ChartedSpace H' Z]
    (M₁ M₂ : CompactManifold.{u} I) (d₁ : Z → M₁) (d₂ : Z → M₂)
    (h₁ : IsSmoothOpenEmbedding J I d₁) (h₂ : IsSmoothOpenEmbedding J I d₂) (c : Z) (flip : Z → Z)
    (ρ : Z → ℝ) (hρ : Continuous ρ) (hρ0 : ∀ z, 0 ≤ ρ z) (hρz : ∀ z, ρ z = 0 ↔ z = c)
    (hρc : ∀ b < (1 : ℝ), IsCompact {z | ρ z ≤ b}) (hfz : ∀ {z}, z ≠ c → flip z ≠ c)
    (hff : ∀ {z}, z ≠ c → flip (flip z) = z) (hρf : ∀ z, z ≠ c → ρ (flip z) = 1 - ρ z)
    (hflips : ∀ z, z ≠ c → ContMDiffAt J J ∞ flip z) (hz : ∃ z, z ≠ c) :
    ∃ (W : CompactManifold.{u} I) (o₁ : CompactManifold.puncture M₁ (d₁ c) → W)
      (o₂ : CompactManifold.puncture M₂ (d₂ c) → W), IsSmoothOpenEmbedding I I o₁ ∧
        IsSmoothOpenEmbedding I I o₂ ∧ range o₁ ∪ range o₂ = univ ∧
        ∀ a b, o₁ a = o₂ b ↔ ∃ z, z ≠ c ∧ d₁ z = a ∧ d₂ (flip z) = b := by
  have himg : ∀ (M : CompactManifold.{u} I) (d : Z → M),
      (CompactManifold.puncture M (d c) : Set M) = (d '' {c})ᶜ := fun M d => by
    rw [image_singleton]
    rfl
  exact exists_gluingAlong M₁ M₂ d₁ d₂ h₁ h₂ {c} isClosed_singleton _ _
    (himg M₁ d₁) (himg M₂ d₂) flip ρ hρ hρ0 hρz hρc hfz hff hρf hflips hz

end Novikov.HomotopySphere
