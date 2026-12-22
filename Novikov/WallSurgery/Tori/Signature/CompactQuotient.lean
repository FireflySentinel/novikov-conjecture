module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Bases

@[expose] public section

open Set Function Topology TopologicalSpace

namespace Novikov.CollarPinch

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] (s : Setoid X)

theorem isClosedMap_quotientMk (hs : IsClosed {p : X × X | s p.1 p.2}) :
    IsClosedMap (Quotient.mk s) := fun F hF => by
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
  have e : Quotient.mk s ⁻¹' (Quotient.mk s '' F) =
      Prod.snd '' ({p : X × X | s p.1 p.2} ∩ F ×ˢ univ) := by
    ext y
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨(x, y), ⟨Quotient.exact h, hx, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨x, z⟩, ⟨h, hx, -⟩, rfl⟩
      exact ⟨x, hx, Quotient.sound h⟩
  change IsClosed (Quotient.mk s ⁻¹' (Quotient.mk s '' F))
  rw [e]
  exact ((hs.inter (hF.prod isClosed_univ)).isCompact.image continuous_snd).isClosed

theorem t2Space_quotient (hs : IsClosed {p : X × X | s p.1 p.2}) : T2Space (Quotient s) := by
  have hc := isClosedMap_quotientMk s hs
  have hm : Continuous (Quotient.mk s) := continuous_quotient_mk'
  refine ⟨fun a b hab => ?_⟩
  have hfib : ∀ c : Quotient s, IsCompact (Quotient.mk s ⁻¹' {c}) := fun c => by
    induction c using Quotient.inductionOn with
    | h x =>
      have h := hc _ (isClosed_singleton (x := x))
      rw [image_singleton] at h
      exact (h.preimage hm).isCompact
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hfib a) (hfib b)
    ((disjoint_singleton.mpr hab).preimage _)
  refine ⟨(Quotient.mk s '' Uᶜ)ᶜ, (Quotient.mk s '' Vᶜ)ᶜ,
    (hc _ hU.isClosed_compl).isOpen_compl, (hc _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx (haU rfl)
  · rintro ⟨x, hx, rfl⟩
    exact hx (hbV rfl)
  · refine disjoint_left.mpr fun c hcU hcV => ?_
    induction c using Quotient.inductionOn with
    | h x =>
      exact disjoint_left.mp hUV (by_contra fun h => hcU ⟨x, h, rfl⟩)
        (by_contra fun h => hcV ⟨x, h, rfl⟩)

theorem secondCountableTopology_quotient [SecondCountableTopology X]
    (hs : IsClosed {p : X × X | s p.1 p.2}) : SecondCountableTopology (Quotient s) := by
  have hc := isClosedMap_quotientMk s hs
  have hm : Continuous (Quotient.mk s) := continuous_quotient_mk'
  let O : Set (Set X) → Set (Quotient s) := fun F => (Quotient.mk s '' (⋃₀ F)ᶜ)ᶜ
  have hb : IsTopologicalBasis (O '' {F | F.Finite ∧ F ⊆ countableBasis X}) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun c V hcV hV => ?_
    · rintro _ ⟨F, ⟨-, hF⟩, rfl⟩
      exact (hc _ (isOpen_sUnion fun U hU =>
        (isBasis_countableBasis X).isOpen (hF hU)).isClosed_compl).isOpen_compl
    · have hfib : IsCompact (Quotient.mk s ⁻¹' {c}) := by
        induction c using Quotient.inductionOn with
        | h x =>
          have h := hc _ (isClosed_singleton (x := x))
          rw [image_singleton] at h
          exact (h.preimage hm).isCompact
      have hcover : Quotient.mk s ⁻¹' {c} ⊆
          ⋃ U : {U : Set X // U ∈ countableBasis X ∧ U ⊆ Quotient.mk s ⁻¹' V}, U.1 := by
        intro x hx
        have hxV : x ∈ Quotient.mk s ⁻¹' V := by
          change Quotient.mk s x ∈ V
          rw [show Quotient.mk s x = c from hx]
          exact hcV
        obtain ⟨U, hU, hxU, hUV⟩ :=
          (isBasis_countableBasis X).exists_subset_of_mem_open hxV (hV.preimage hm)
        exact mem_iUnion.mpr ⟨⟨U, hU, hUV⟩, hxU⟩
      obtain ⟨t, ht⟩ := hfib.elim_finite_subcover _
        (fun U => (isBasis_countableBasis X).isOpen U.2.1) hcover
      let F : Set (Set X) := Subtype.val ''
        (t : Set {U : Set X // U ∈ countableBasis X ∧ U ⊆ Quotient.mk s ⁻¹' V})
      have hfin : F.Finite := t.finite_toSet.image _
      have hsub : F ⊆ countableBasis X := by
        rintro _ ⟨U, -, rfl⟩
        exact U.2.1
      refine ⟨O F, mem_image_of_mem O ⟨hfin, hsub⟩, ?_, ?_⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp
          (ht (show x ∈ Quotient.mk s ⁻¹' {Quotient.mk s x} from rfl))
        exact hx ⟨U.1, mem_image_of_mem _ hU, hxU⟩
      · intro d hd
        induction d using Quotient.inductionOn with
        | h x =>
          have hx : x ∈ ⋃₀ F := by_contra fun h => hd ⟨x, h, rfl⟩
          obtain ⟨_, ⟨U, -, rfl⟩, hxU⟩ := hx
          exact U.2.2 hxU
  exact hb.secondCountableTopology
    ((countable_ofPred_finite_subset (countable_countableBasis X)).image _)

end Novikov.CollarPinch
