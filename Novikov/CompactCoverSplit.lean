module

public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Sets.Compacts

@[expose] public section

open TopologicalSpace
open scoped Topology

namespace Novikov

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X]

theorem compact_subset_open_union_split (K U V : Set X) (hK : IsCompact K) (hU : IsOpen U) (hV : IsOpen V)
    (hKUV : K ⊆ U ∪ V) : ∃ L M : Compacts X, (L : Set X) ⊆ U ∧ (M : Set X) ⊆ V ∧ (L : Set X) ∪ (M : Set X) = K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F := (Subtype.val : K → X) ⁻¹' Uᶜ
  let G := (Subtype.val : K → X) ⁻¹' Vᶜ
  have hFG : Disjoint F G := Set.disjoint_left.mpr (fun x hx hy => (hKUV x.property).elim hx hy)
  obtain ⟨A,B,hA,hB,hFA,hGB,hAB⟩ := normal_separation
    (hU.isClosed_compl.preimage continuous_subtype_val) (hV.isClosed_compl.preimage continuous_subtype_val) hFG
  let L : Compacts X := ⟨Subtype.val '' Aᶜ,hA.isClosed_compl.isCompact.image continuous_subtype_val⟩
  let M : Compacts X := ⟨Subtype.val '' Bᶜ,hB.isClosed_compl.isCompact.image continuous_subtype_val⟩
  refine ⟨L,M,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    by_contra hu
    exact hx (hFA hu)
  · rintro _ ⟨x,hx,rfl⟩
    by_contra hv
    exact hx (hGB hv)
  · ext x
    constructor
    · rintro (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩) <;> exact y.property
    · intro hx
      let y : K := ⟨x,hx⟩
      by_cases hy : y ∈ A
      · exact Or.inr ⟨y,fun hb => Set.disjoint_left.mp hAB hy hb,rfl⟩
      · exact Or.inl ⟨y,hy,rfl⟩

end Novikov
