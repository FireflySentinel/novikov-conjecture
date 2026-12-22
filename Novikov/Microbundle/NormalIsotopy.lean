module

public import Novikov.Microbundle.MapHomotopy
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

noncomputable section

open Set Topology Function Filter

namespace Novikov

universe u

variable {Y : Type u} [TopologicalSpace Y]

namespace NormalMicrobundle

variable {X : Set Y} {k : ℕ} (ν : NormalMicrobundle X k)

open Classical in
def proj (y : Y) : Y := if h : y ∈ ν.total then (ν.bundle.projection ⟨y, h⟩).1 else y

theorem proj_eq {y : Y} (h : y ∈ ν.total) : ν.proj y = (ν.bundle.projection ⟨y, h⟩).1 :=
  dite_eq_left h

theorem proj_mem {y : Y} (h : y ∈ ν.total) : ν.proj y ∈ X := by
  rw [ν.proj_eq h]; exact (ν.bundle.projection ⟨y, h⟩).2

theorem proj_self {x : Y} (hx : x ∈ X) : ν.proj x = x := by
  have h := ν.subset_total hx
  have e : (⟨x, h⟩ : ν.total) = ν.bundle.sectionMap ⟨x, hx⟩ :=
    Subtype.ext (ν.section_eq ⟨x, hx⟩).symm
  rw [ν.proj_eq h, e, ν.bundle.projection_section]

theorem continuousOn_proj : ContinuousOn ν.proj ν.total := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_subtype_val.comp ν.bundle.projection.continuous).congr
    fun y => (ν.proj_eq y.2).symm

theorem exists_chart {x : Y} (hx : x ∈ X) :
    ∃ c : OpenPartialHomeomorph Y (X × (Fin k → ℝ)), x ∈ c.source ∧ c.source ⊆ ν.total ∧
      (∀ z ∈ c.source, (c z).1.1 = ν.proj z) ∧ ∀ y : X, y.1 ∈ c.source → c y.1 = (y, 0) := by
  obtain ⟨e, he, hp, hs⟩ := ν.bundle.localCoordinates ⟨x, hx⟩
  have : Nonempty ν.total := ⟨⟨x, ν.subset_total hx⟩⟩
  let j := ν.isOpen_total.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : ν.total → Y)
  have hj : ∀ y : ν.total, j.symm y.1 = y := fun y =>
    ν.isOpen_total.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv _
  have hjt : j.target = ν.total := by
    simp [j, Subtype.range_coe_subtype]
  have hsec : ∀ y : X, y.1 = (ν.bundle.sectionMap y).1 := fun y => (ν.section_eq y).symm
  refine ⟨j.symm.trans e, ?_, ?_, ?_, ?_⟩
  · refine ⟨show x ∈ j.target by rw [hjt]; exact ν.subset_total hx, ?_⟩
    change j.symm x ∈ e.source
    have e0 : j.symm x = ν.bundle.sectionMap ⟨x, hx⟩ :=
      (congrArg j.symm (hsec ⟨x, hx⟩)).trans (hj _)
    rw [e0]; exact he
  · intro z hz
    rw [← hjt]; exact hz.1
  · intro z hz
    have hzt : z ∈ ν.total := hjt ▸ hz.1
    have ez : j.symm z = ⟨z, hzt⟩ := hj ⟨z, hzt⟩
    have hze : (⟨z, hzt⟩ : ν.total) ∈ e.source := ez ▸ hz.2
    change (e (j.symm z)).1.1 = _
    rw [ez, ν.proj_eq hzt, hp _ hze]
  · intro y hy
    have e0 : j.symm y.1 = ν.bundle.sectionMap y := (congrArg j.symm (hsec y)).trans (hj _)
    change e (j.symm y.1) = _
    have hy' : ν.bundle.sectionMap y ∈ e.source := e0 ▸ hy.2
    rw [e0, hs y hy']

theorem agreeNear_iff {k : ℕ} {L L' : Set Y} (ν : NormalMicrobundle L k)
    (ν' : NormalMicrobundle L' k) (A : Set Y) :
    ν.AgreeNear ν' A ↔ ∃ G : Set Y, IsOpen G ∧ A ⊆ G ∧ G ⊆ ν.total ∧ G ⊆ ν'.total ∧
      ∀ z ∈ G, ν.proj z = ν'.proj z := by
  constructor
  · rintro ⟨G, hG, hA, h, h', he⟩
    exact ⟨G, hG, hA, h, h', fun z hz => by
      rw [ν.proj_eq (h hz), ν'.proj_eq (h' hz)]; exact he ⟨z, hz⟩⟩
  · rintro ⟨G, hG, hA, h, h', he⟩
    refine ⟨G, hG, hA, h, h', fun z => ?_⟩
    rw [← ν.proj_eq (h z.2), ← ν'.proj_eq (h' z.2)]
    exact he z z.2

end NormalMicrobundle

structure AmbientIsotopy (X Z : Set Y) where
  domain : Set Y
  isOpen_domain : IsOpen domain
  subset_domain : X ⊆ domain
  map : unitInterval → Y → Y
  isOpenEmbedding : IsOpenEmbedding fun w : unitInterval × domain => (w.1, map w.1 w.2.1)
  zero : ∀ z ∈ domain, map 0 z = z
  fixes : ∀ t, ∀ x ∈ X, map t x = x
  rel : ∃ N : Set Y, IsOpen N ∧ Z ⊆ N ∧ ∀ t, ∀ z ∈ N, z ∈ domain → map t z = z

def AmbientIsotopy.Carries {X Z : Set Y} {k : ℕ} (φ : AmbientIsotopy X Z)
    (ξ ξ' : NormalMicrobundle X k) (A : Set Y) : Prop :=
  ∃ G : Set Y, IsOpen G ∧ A ⊆ G ∧ G ⊆ φ.domain ∧ G ⊆ ξ.total ∧
    ∀ z ∈ G, φ.map 1 z ∈ ξ'.total ∧ ξ'.proj (φ.map 1 z) = ξ.proj z

theorem exists_retraction_onto_charted {Y : Type u} [TopologicalSpace Y]
    [TopologicalSpace.MetrizableSpace Y] {m : ℕ} {J : Type*} [TopologicalSpace J]
    [DiscreteTopology J] {Q : Set Y} (hQ : IsLocallyClosed Q)
    (ε : Q → J × (Fin m → ℝ)) (hε : IsOpenEmbedding ε) :
    ∃ (W : Set Y) (_ : IsOpen W) (h : Q ⊆ W) (r : C(W, Q)), ∀ q : Q, r ⟨q.1, h q.2⟩ = q := by
  classical
  let := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨O, C₀, hO, hC₀, hQe⟩ := hQ
  have hQO : Q ⊆ O := hQe ▸ inter_subset_left
  let Qa : J → Set Y := fun a => Subtype.val '' {q : Q | (ε q).1 = a}
  have hQa : ∀ a, Qa a ⊆ Q := fun a => by rintro _ ⟨q, -, rfl⟩; exact q.2
  have hclopen : ∀ a, IsClopen {q : Q | (ε q).1 = a} := fun a =>
    (isClopen_discrete ({a} : Set J)).preimage (continuous_fst.comp hε.continuous)
  have hsep : ∀ a, ∀ y ∈ Qa a, ∃ δ > 0, ∀ q : Q, dist q.1 y < δ → (ε q).1 = a := by
    rintro a _ ⟨q₀, hq₀, rfl⟩
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.mp (hclopen a).isOpen q₀ hq₀
    exact ⟨δ, hδ, fun q hq => h hq⟩
  let U : J → Set Y := fun a => {y | y ∈ O ∧ (Qa a).Nonempty ∧ (Q \ Qa a = ∅ ∨
    Metric.infDist y (Qa a) < Metric.infDist y (Q \ Qa a))}
  have hUo : ∀ a, IsOpen (U a) := by
    intro a
    by_cases hne : (Qa a).Nonempty
    swap
    · have : U a = ∅ := eq_empty_of_forall_notMem fun y hy => hne hy.2.1
      rw [this]; exact isOpen_empty
    by_cases he : Q \ Qa a = ∅
    · have : U a = O := by
        ext y; exact ⟨fun h => h.1, fun h => ⟨h, hne, Or.inl he⟩⟩
      rw [this]; exact hO
    have : U a = O ∩ {y | Metric.infDist y (Qa a) < Metric.infDist y (Q \ Qa a)} := by
      ext y
      exact ⟨fun h => ⟨h.1, h.2.2.resolve_left he⟩, fun h => ⟨h.1, hne, Or.inr h.2⟩⟩
    rw [this]
    exact hO.inter (isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _))
  have hmemU : ∀ q : Q, q.1 ∈ U (ε q).1 := by
    intro q
    have hq : q.1 ∈ Qa (ε q).1 := ⟨q, rfl, rfl⟩
    refine ⟨hQO q.2, ⟨_, hq⟩, ?_⟩
    by_cases he : Q \ Qa (ε q).1 = ∅
    · exact Or.inl he
    refine Or.inr ?_
    rw [Metric.infDist_zero_of_mem hq]
    obtain ⟨δ, hδ, h⟩ := hsep _ _ hq
    refine lt_of_lt_of_le hδ ((Metric.le_infDist (nonempty_iff_ne_empty.mpr he)).mpr ?_)
    intro y hy
    by_contra hlt
    rw [not_le, dist_comm] at hlt
    exact hy.2 ⟨⟨y, hy.1⟩, h ⟨y, hy.1⟩ hlt, rfl⟩
  have hUQ : ∀ a, ∀ q : Q, q.1 ∈ U a → (ε q).1 = a := by
    intro a q hq
    by_contra hne
    have hnm : q.1 ∈ Q \ Qa a := ⟨q.2, fun ⟨q', hq', e⟩ => hne (by
      rw [Subtype.ext e] at hq'; exact hq')⟩
    rcases hq.2.2 with he | hlt
    · rw [he] at hnm; exact hnm
    rw [Metric.infDist_zero_of_mem hnm] at hlt
    exact absurd hlt (not_lt.mpr Metric.infDist_nonneg)
  have hUd : ∀ a a', a ≠ a' → Disjoint (U a) (U a') := by
    intro a a' hne
    refine disjoint_left.mpr fun y hy hy' => ?_
    have hsub : Qa a' ⊆ Q \ Qa a := by
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨q.2, fun ⟨q', hq', e⟩ => hne ?_⟩
      rw [Subtype.ext e] at hq'
      exact hq'.symm.trans hq
    have hsub' : Qa a ⊆ Q \ Qa a' := by
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨q.2, fun ⟨q', hq', e⟩ => hne ?_⟩
      rw [Subtype.ext e] at hq'
      exact hq.symm.trans hq'
    have h₁ : Metric.infDist y (Qa a) < Metric.infDist y (Q \ Qa a) :=
      hy.2.2.resolve_left fun he => by
        obtain ⟨z, hz⟩ := hy'.2.1
        exact absurd (hsub hz) (he ▸ notMem_empty z)
    have h₂ : Metric.infDist y (Qa a') < Metric.infDist y (Q \ Qa a') :=
      hy'.2.2.resolve_left fun he => by
        obtain ⟨z, hz⟩ := hy.2.1
        exact absurd (hsub' hz) (he ▸ notMem_empty z)
    exact absurd (h₁.trans_le ((Metric.infDist_le_infDist_of_subset hsub hy'.2.1).trans
      (h₂.le.trans (Metric.infDist_le_infDist_of_subset hsub' hy.2.1)))) (lt_irrefl _)
  have hext : ∀ a, ∃ g : C(U a, Fin m → ℝ), ∀ (q : Q) (h : q.1 ∈ U a), g ⟨q.1, h⟩ = (ε q).2 := by
    intro a
    let S : Set (U a) := Subtype.val ⁻¹' Q
    have hS : IsClosed S := by
      have : S = Subtype.val ⁻¹' C₀ := by
        ext y
        change y.1 ∈ Q ↔ y.1 ∈ C₀
        rw [hQe]
        exact ⟨fun h => h.2, fun h => ⟨y.2.1, h⟩⟩
      rw [this]; exact hC₀.preimage continuous_subtype_val
    let f : C(S, Fin m → ℝ) := ⟨fun y => (ε ⟨y.1.1, y.2⟩).2,
      continuous_snd.comp (hε.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))⟩
    obtain ⟨g, hg⟩ := f.exists_restrict_eq hS
    exact ⟨g, fun q h => ContinuousMap.congr_fun hg ⟨⟨q.1, h⟩, q.2⟩⟩
  choose g hg using hext
  let W : Set Y := ⋃ a, Subtype.val '' {y : U a | (a, g a y) ∈ range ε}
  have hW : IsOpen W := isOpen_iUnion fun a =>
    (hUo a).isOpenMap_subtype_val _ (hε.isOpen_range.preimage
      (continuous_const.prodMk (g a).continuous))
  have hmem : ∀ y ∈ W, ∃ a, ∃ h : y ∈ U a, (a, g a ⟨y, h⟩) ∈ range ε := by
    intro y hy
    obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.mp hy
    exact ⟨a, z.2, hz⟩
  have hQW : Q ⊆ W := by
    intro y hy
    refine mem_iUnion.mpr ⟨(ε ⟨y, hy⟩).1, ⟨y, hmemU ⟨y, hy⟩⟩, ?_, rfl⟩
    refine ⟨⟨y, hy⟩, Prod.ext rfl ?_⟩
    exact (hg _ ⟨y, hy⟩ (hmemU ⟨y, hy⟩)).symm
  choose a ha hr using fun w : W => hmem w.1 w.2
  let r : W → Q := fun w => (hr w).choose
  have hrs : ∀ w : W, ε (r w) = (a w, g (a w) ⟨w.1, ha w⟩) := fun w => (hr w).choose_spec
  have hrc : Continuous r := by
    rw [hε.isInducing.continuous_iff, continuous_iff_continuousAt]
    intro w₀
    let V : Set W := Subtype.val ⁻¹' U (a w₀)
    have hV : IsOpen V := (hUo _).preimage continuous_subtype_val
    have hw₀ : w₀ ∈ V := ha w₀
    have hav : ∀ w ∈ V, a w = a w₀ := fun w hw => by
      by_contra hne
      exact disjoint_left.mp (hUd _ _ hne) (ha w) hw
    have hc : ContinuousOn (ε ∘ r) V := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun w : V => (a w₀, g (a w₀) ⟨w.1.1, w.2⟩) :=
        continuous_const.prodMk ((g _).continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
      refine this.congr fun w => ?_
      change _ = ε (r w.1)
      rw [hrs]
      have e : ∀ (b : J) (hb : w.1.1 ∈ U b), b = a w₀ →
          (a w₀, g (a w₀) ⟨w.1.1, w.2⟩) = (b, g b ⟨w.1.1, hb⟩) := by
        rintro b hb rfl; rfl
      exact e _ (ha w.1) (hav _ w.2)
    exact hc.continuousAt (hV.mem_nhds hw₀)
  refine ⟨W, hW, hQW, ⟨r, hrc⟩, fun q => hε.injective ?_⟩
  have hb : a ⟨q.1, hQW q.2⟩ = (ε q).1 := (hUQ _ q (ha _)).symm
  change ε (r ⟨q.1, hQW q.2⟩) = ε q
  rw [hrs]
  refine Prod.ext hb ?_
  exact hg _ q (ha ⟨q.1, hQW q.2⟩)

end Novikov
