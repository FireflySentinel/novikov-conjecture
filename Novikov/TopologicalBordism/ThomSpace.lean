module

public import Novikov.TopologicalTransversality
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

noncomputable section

open Set Topology

namespace Novikov

def TopologicalMicrobundle.transport {B B' E E' H : Type*} [TopologicalSpace B]
    [TopologicalSpace B'] [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace H]
    [Zero H] (b : TopologicalMicrobundle B E H) (α : B ≃ₜ B') (β : E ≃ₜ E') :
    TopologicalMicrobundle B' E' H where
  sectionMap := ⟨fun x => β (b.sectionMap (α.symm x)),
    β.continuous.comp (b.sectionMap.continuous.comp α.symm.continuous)⟩
  projection := ⟨fun z => α (b.projection (β.symm z)),
    α.continuous.comp (b.projection.continuous.comp β.symm.continuous)⟩
  projection_section x := by
    change α (b.projection (β.symm (β (b.sectionMap (α.symm x))))) = x
    rw [β.symm_apply_apply, b.projection_section, α.apply_symm_apply]
  localCoordinates x := by
    obtain ⟨e, hx, hp, hs⟩ := b.localCoordinates (α.symm x)
    refine ⟨(β.symm.transOpenPartialHomeomorph e).transHomeomorph
      (α.prodCongr (Homeomorph.refl H)), ?_, ?_, ?_⟩
    · change β.symm (β (b.sectionMap (α.symm x))) ∈ e.source
      rwa [β.symm_apply_apply]
    · intro z hz
      change α (e (β.symm z)).1 = α (b.projection (β.symm z))
      exact congrArg α (hp _ hz)
    · intro y hy
      change β.symm (β (b.sectionMap (α.symm y))) ∈ e.source at hy
      rw [β.symm_apply_apply] at hy
      change (α (e (β.symm (β (b.sectionMap (α.symm y))))).1,
        (e (β.symm (β (b.sectionMap (α.symm y))))).2) = (y, 0)
      rw [β.symm_apply_apply, hs _ hy, α.apply_symm_apply]

section ProperOver

variable {B E H : Type*} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace H]
  [Zero H] (ξ : TopologicalMicrobundle B E H)

def ProperOver (A : Set E) : Prop := IsProperMap (A.domRestrict ξ.projection)

theorem continuous_restrict_projection (A : Set E) : Continuous (A.domRestrict ξ.projection) :=
  ξ.projection.continuous.comp continuous_subtype_val

theorem properOver_empty : ProperOver ξ ∅ := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_restrict_projection ξ _, fun C _ => ?_, fun y => ?_⟩
  · rw [eq_empty_of_isEmpty C, image_empty]
    exact isClosed_empty
  · rw [eq_empty_of_isEmpty ((∅ : Set E).domRestrict ξ.projection ⁻¹' {y})]
    exact isCompact_empty

variable {ξ}

theorem ProperOver.mono {A A' : Set E} (h : ProperOver ξ A) (hA' : IsClosed A') (hsub : A' ⊆ A) :
    ProperOver ξ A' := by
  have hi : IsClosedEmbedding (inclusion hsub) :=
    ⟨IsEmbedding.inclusion hsub, by
      rw [range_inclusion]
      exact hA'.preimage continuous_subtype_val⟩
  exact IsProperMap.comp (g := A.domRestrict ξ.projection) (f := inclusion hsub) h hi.isProperMap

theorem ProperOver.union {A A' : Set E} (h : ProperOver ξ A) (h' : ProperOver ξ A') :
    ProperOver ξ (A ∪ A') := by
  obtain ⟨-, hc, hf⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp h
  obtain ⟨-, hc', hf'⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp h'
  have hl : A ⊆ A ∪ A' := subset_union_left
  have hr : A' ⊆ A ∪ A' := subset_union_right
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_restrict_projection ξ _, fun C hC => ?_, fun y => ?_⟩
  · have e : (A ∪ A').domRestrict ξ.projection '' C =
        A.domRestrict ξ.projection '' (inclusion hl ⁻¹' C) ∪
          A'.domRestrict ξ.projection '' (inclusion hr ⁻¹' C) := by
      ext y
      constructor
      · rintro ⟨⟨z, hz | hz⟩, hzC, rfl⟩
        · exact Or.inl ⟨⟨z, hz⟩, hzC, rfl⟩
        · exact Or.inr ⟨⟨z, hz⟩, hzC, rfl⟩
      · rintro (⟨z, hzC, rfl⟩ | ⟨z, hzC, rfl⟩)
        · exact ⟨_, hzC, rfl⟩
        · exact ⟨_, hzC, rfl⟩
    rw [e]
    exact (hc _ (hC.preimage (continuous_inclusion hl))).union
      (hc' _ (hC.preimage (continuous_inclusion hr)))
  · have e : (A ∪ A').domRestrict ξ.projection ⁻¹' {y} =
        inclusion hl '' (A.domRestrict ξ.projection ⁻¹' {y}) ∪
          inclusion hr '' (A'.domRestrict ξ.projection ⁻¹' {y}) := by
      ext ⟨z, hz⟩
      constructor
      · intro hy
        rcases hz with hz | hz
        · exact Or.inl ⟨⟨z, hz⟩, hy, rfl⟩
        · exact Or.inr ⟨⟨z, hz⟩, hy, rfl⟩
      · rintro (⟨w, hw, e⟩ | ⟨w, hw, e⟩)
        · have : w.val = z := congrArg Subtype.val e
          subst this
          exact hw
        · have : w.val = z := congrArg Subtype.val e
          subst this
          exact hw
    rw [e]
    exact ((hf y).image (continuous_inclusion hl)).union ((hf' y).image (continuous_inclusion hr))

end ProperOver

def MicrobundleThomSpace {B E H : Type*} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace H] [Zero H] (_ξ : TopologicalMicrobundle B E H) := Option E

namespace MicrobundleThomSpace

variable {B E H : Type*} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace H]
  [Zero H] (ξ : TopologicalMicrobundle B E H)

def of (z : E) : MicrobundleThomSpace ξ := some z

def infinity : MicrobundleThomSpace ξ := none

instance : TopologicalSpace (MicrobundleThomSpace ξ) where
  IsOpen U := IsOpen (of ξ ⁻¹' U) ∧ (infinity ξ ∈ U → ProperOver ξ (of ξ ⁻¹' U)ᶜ)
  isOpen_univ := ⟨isOpen_univ, fun _ => by
    rw [preimage_univ, compl_univ]
    exact properOver_empty ξ⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, fun h => by
    rw [preimage_inter, compl_inter]
    exact (hU.2 h.1).union (hV.2 h.2)⟩
  isOpen_sUnion S hS := by
    have ho : IsOpen (of ξ ⁻¹' ⋃₀ S) := by
      rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU => (hS U hU).1
    refine ⟨ho, fun h => ?_⟩
    obtain ⟨U, hU, h⟩ := h
    exact ((hS U hU).2 h).mono ho.isClosed_compl
      (compl_subset_compl.mpr (preimage_mono (subset_sUnion_of_mem hU)))

theorem isOpenEmbedding_of : IsOpenEmbedding (of ξ) := by
  have hinj : Function.Injective (of ξ) := Option.some_injective E
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_def.mpr fun U hU => hU.1) hinj fun V hV => ?_
  refine ⟨by rwa [preimage_image_eq _ hinj], fun h => ?_⟩
  obtain ⟨z, -, hz⟩ := h
  exact (Option.some_ne_none z hz).elim

def zeroSection : Set (MicrobundleThomSpace ξ) := range fun b => of ξ (ξ.sectionMap b)

theorem preimage_zeroSection : of ξ ⁻¹' zeroSection ξ = range ξ.sectionMap := by
  ext z
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, (isOpenEmbedding_of ξ).injective hb⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, rfl⟩

theorem infinity_notMem_zeroSection : infinity ξ ∉ zeroSection ξ := by
  rintro ⟨b, hb⟩
  exact Option.some_ne_none _ hb

theorem properOver_range_section : ProperOver ξ (range ξ.sectionMap) := by
  let h := ξ.sectionMap_isEmbedding.toHomeomorph
  have e : (range ξ.sectionMap).domRestrict ξ.projection = h.symm := by
    funext z
    obtain ⟨b, rfl⟩ := h.surjective z
    rw [h.symm_apply_apply]
    exact ξ.projection_section b
  unfold ProperOver
  rw [e]
  exact h.symm.isProperMap

theorem isClosed_zeroSection_of_isClosed_range (hr : IsClosed (range ξ.sectionMap)) :
    IsClosed (zeroSection ξ) := by
  refine isOpen_compl_iff.mp ⟨?_, fun _ => ?_⟩
  · rw [preimage_compl, preimage_zeroSection]
    exact hr.isOpen_compl
  · rw [preimage_compl, compl_compl, preimage_zeroSection]
    exact properOver_range_section ξ

end MicrobundleThomSpace

def thomNormalMicrobundle {B E : Type} [TopologicalSpace B] [TopologicalSpace E] {k : ℕ}
    (ξ : TopologicalMicrobundle B E (Fin k → ℝ)) :
    NormalMicrobundle (MicrobundleThomSpace.zeroSection ξ) k where
  total := range (MicrobundleThomSpace.of ξ)
  isOpen_total := (MicrobundleThomSpace.isOpenEmbedding_of ξ).isOpen_range
  bundle := ξ.transport
    ((MicrobundleThomSpace.isOpenEmbedding_of ξ).isEmbedding.comp
      ξ.sectionMap_isEmbedding).toHomeomorph
    (MicrobundleThomSpace.isOpenEmbedding_of ξ).isEmbedding.toHomeomorph
  section_eq x := by
    let α := ((MicrobundleThomSpace.isOpenEmbedding_of ξ).isEmbedding.comp
      ξ.sectionMap_isEmbedding).toHomeomorph
    exact congrArg Subtype.val (α.apply_symm_apply x)

end Novikov
