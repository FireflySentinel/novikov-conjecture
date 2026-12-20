module

public import Novikov.CompactCoverSupports

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u v

variable {X : TopCat.{u}} [T2Space X]

set_option backward.isDefEq.respectTransparency false in
theorem compactSupportExtension_relative_surjective (U : Set X) (hU : IsOpen U) (K : Compacts X) (hK : (K : Set X) ⊆ U)
    (q : ℕ) (a : relativeCohomology ((K : Set X)ᶜ) q) :
    ∃ b : compactlySupportedCohomology (TopCat.of U) q, compactSupportExtension U hU q b =
      compactRelativeCohomologyMap (X := X) (K : Set X) K.isCompact q a := by
  let L := subspaceCompact U K hK
  have hL : ambientCompact U L = K := ambientCompact_subspaceCompact U K hK
  have he : ∃ L : Compacts U, ambientCompact U L = K := ⟨L,hL⟩
  obtain ⟨L',rfl⟩ := he
  let e := openCompactCohomologyIso U hU L' q
  refine ⟨compactRelativeCohomologyMap (X := TopCat.of U) (L' : Set U) L'.isCompact q (e.hom a),?_⟩
  rw [compactSupportExtension_on_relative U hU q L']
  exact congrArg (fun b => compactRelativeCohomologyMap (X := X) (ambientCompact U L' : Set X) (ambientCompact U L').isCompact q b)
    (ConcreteCategory.congr_hom e.hom_inv_id a)

set_option backward.isDefEq.respectTransparency false in
theorem compactSupportExtension_directed_cover_surjective {ι : Type v} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (U : ι → Set X) (hmono : Monotone U) (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i)
    (q : ℕ) (a : compactlySupportedCohomology X q) :
    ∃ (i : ι) (b : compactlySupportedCohomology (TopCat.of (U i)) q), compactSupportExtension (U i) (hU i) q b = a := by
  obtain ⟨K,hK,t,ht⟩ := compactlySupportedCohomology_relative_surjective X q a
  obtain ⟨i,hi⟩ := hK.elim_directed_cover U hU ((Set.subset_univ _).trans hcov) hmono.directed_le
  obtain ⟨b,hb⟩ := compactSupportExtension_relative_surjective (U i) (hU i) ⟨K,hK⟩ hi q t
  exact ⟨i,b,hb.trans ht⟩

end Novikov
