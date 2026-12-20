module

public import Novikov.CapExcisiveSupport
public import Novikov.ChainClassNaturality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

theorem relativeProject_inside_excisiveCover (U V K L : Set X) (n : ℕ)
    (z : smallSingularSubmodule (excisiveSupportCover U V K L) n) :
    (relativeSingularProject (Kᶜ ∪ Lᶜ) n z.1).1 ∈ insideChainDegree (U∩V) n := by
  rw [Finsupp.mem_supported]
  intro s hs
  change s ∈ (basisProjection (singularInside (Kᶜ ∪ Lᶜ) n) z.1).1.support at hs
  rw [basisProjection_apply,Finsupp.support_filter,Finset.mem_filter] at hs
  obtain ⟨hc,hn⟩ := hs
  obtain ⟨hu,hv⟩ := excisiveSupportCover_inside U V K L n z s hc
  rw [singularInside_inter]
  exact ⟨hu.resolve_right (fun h => hn (h.trans Set.subset_union_left)),hv.resolve_right (fun h => hn (h.trans Set.subset_union_right))⟩

set_option backward.isDefEq.respectTransparency false in
theorem relativeSubspaceMap_lift_inside (A W : Set X) (n : ℕ) (c : relativeSingularDegree A n) (hc : c.1 ∈ insideChainDegree W n) :
    ∃ b : relativeSingularDegree (X := TopCat.of W) ((Subtype.val : W → X) ⁻¹' A) n, relativeSubspaceMap A W n b = c := by
  obtain ⟨w,hw⟩ := (singularSubspaceInsideEquiv W n).surjective ⟨c.1,hc⟩
  have he : freeSimplicialMap (singularSubspaceMap W) n w = c.1 := congrArg Subtype.val hw
  refine ⟨relativeSingularProject ((Subtype.val : W → X) ⁻¹' A) n w,?_⟩
  rw [relativeSubspaceMap_project,he,basisProjection_retract]

set_option backward.isDefEq.respectTransparency false in
theorem relativeSubspaceCycle_lift_inside (A W : Set X) (n : ℕ) (c : relativeCycle A n) (hc : c.1.1 ∈ insideChainDegree W n) :
    ∃ b : relativeCycle (X := TopCat.of W) ((Subtype.val : W → X) ⁻¹' A) n,
      shortComplexCycleMap ((shortComplexFunctor' _ _ (n+1) n (n-1)).map (relativeSubspaceComplexMap A W)) b = c := by
  let A' := (Subtype.val : W → X) ⁻¹' A
  let f := relativeSubspaceComplexMap A W
  obtain ⟨w,hw⟩ := relativeSubspaceMap_lift_inside A W n c.1 hc
  have he : (relativeSingularComplex (X := TopCat.of W) A').d n (n-1) w = 0 := by
    have hz : (relativeSingularComplex A).d n (n-1) c.1 = 0 := LinearMap.mem_ker.mp c.2
    have hf : Function.Injective (f.f (n-1)) := relativeSubspaceMap_injective A W (n-1)
    apply hf
    have hm := ConcreteCategory.congr_hom (f.comm n (n-1)) w
    change (relativeSingularComplex A).d n (n-1) (f.f n w) =
      f.f (n-1) ((relativeSingularComplex (X := TopCat.of W) A').d n (n-1) w) at hm
    rw [show f.f n w = c.1 from hw,hz] at hm
    exact hm.symm.trans (map_zero (f.f (n-1)).hom).symm
  let b : relativeCycle (X := TopCat.of W) A' n := ⟨w,LinearMap.mem_ker.mpr he⟩
  exact ⟨b,Subtype.ext hw⟩

set_option backward.isDefEq.respectTransparency false in
theorem homologyClass_has_excisive_small_cycle (U V K L : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hK : IsClosed K) (hL : IsClosed L) (hKU : K ⊆ U) (hLV : L ⊆ V) (n : ℕ)
    (z : (freeSimplicialComplex (TopCat.toSSet.obj X)).homology n) :
    ∃ a : LinearMap.ker (chainDegreeShortComplex (smallSingularComplex (excisiveSupportCover U V K L)) n).g.hom,
      HomologicalComplex.homologyMap (smallSingularInclusion (excisiveSupportCover U V K L)) n
        (chainClass (smallSingularComplex (excisiveSupportCover U V K L)) n a) = z := by
  let C := smallSingularComplex (excisiveSupportCover U V K L)
  let f := smallSingularInclusion (excisiveSupportCover U V K L)
  have : QuasiIso f := smallSingularInclusion_quasiIso (excisiveSupportCover U V K L) (excisiveSupportCover_isOpen U V K L hU hV hK hL)
    (excisiveSupportCover_covers U V K L hKU hLV)
  let e := asIso (HomologicalComplex.homologyMap f n)
  obtain ⟨a,ha⟩ := chainClass_surjective C n (e.inv z)
  refine ⟨a,?_⟩
  change e.hom (chainClass C n a) = z
  rw [ha]
  exact ConcreteCategory.congr_hom e.inv_hom_id z

set_option backward.isDefEq.respectTransparency false in
theorem relativeHomologyClass_has_excisive_small_cycle (R U V K L : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hK : IsClosed K) (hL : IsClosed L) (hKU : K ⊆ U) (hLV : L ⊆ V) (n : ℕ)
    (z : (relativeSingularComplex R).homology (n+1)) :
    ∃ (a : relativeCycle R (n+1)), a.1.1 ∈ smallSingularSubmodule (excisiveSupportCover U V K L) (n+1) ∧
      freeSimplicialBoundary (TopCat.toSSet.obj X) n a.1.1 ∈ insideChainDegree R n ∧ relativeHomologyClass R (n+1) a = z := by
  let C := relativeSmallComplex R (excisiveSupportCover U V K L)
  let f := relativeSmallInclusion R (excisiveSupportCover U V K L)
  have : QuasiIso f := relativeSmallInclusion_quasiIso R (excisiveSupportCover U V K L) (excisiveSupportCover_isOpen U V K L hU hV hK hL)
    (excisiveSupportCover_covers U V K L hKU hLV)
  let e := asIso (HomologicalComplex.homologyMap f (n+1))
  obtain ⟨b,hb⟩ := chainClass_surjective C (n+1) (e.inv z)
  let a : relativeCycle R (n+1) := shortComplexCycleMap ((shortComplexFunctor' _ _ (n+2) (n+1) n).map f) b
  refine ⟨a,b.1.2,?_,?_⟩
  · apply (basisProjection_eq_zero_iff _ _).mp
    rw [←relativeSingularBoundary_project,basisProjection_retract]
    have he := LinearMap.mem_ker.mp a.2
    change (relativeSingularComplex R).d (n+1) n a.1 = 0 at he
    rw [relativeSingularComplex_d] at he
    exact he
  · have he := chainClass_natural f (n+1) b
    change e.hom (chainClass C (n+1) b) = relativeHomologyClass R (n+1) a at he
    rw [hb] at he
    exact he.symm.trans (ConcreteCategory.congr_hom e.inv_hom_id z)

end Novikov
