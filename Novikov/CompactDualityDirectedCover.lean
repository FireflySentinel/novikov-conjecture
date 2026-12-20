module

public import Novikov.CompactDualityMayerVietoris
public import Novikov.SingularDirectedCoverMaps
public import Novikov.CompactSupportDirectedCover

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex TopologicalSpace
open scoped Classical Topology

namespace Novikov

universe u v

variable {X : TopCat.{u}} [T2Space X]

set_option backward.isDefEq.respectTransparency false in
lemma compactSupportClassOf_extension (U : Set X) (hU : IsOpen U) (K : Compacts U) (n : ℕ)
    (a : relativeCohomology ((ambientCompact U K : Set X)ᶜ) n) :
    compactSupportExtension U hU n (compactSupportClassOf U hU K n a) =
      compactRelativeCohomologyMap (X := X) (ambientCompact U K : Set X) (ambientCompact U K).isCompact n a := by
  unfold compactSupportClassOf
  rw [compactSupportExtension_on_relative]
  exact congrArg _ (ConcreteCategory.congr_hom (openCompactCohomologyIso U hU K n).hom_inv_id a)

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma compactRelativeCohomologyMap_congr {J L : Compacts X} (h : J = L) (n : ℕ) (a : relativeCohomology ((J : Set X)ᶜ) n) :
    compactRelativeCohomologyMap (X := X) (L : Set X) L.isCompact n ((ambientRelativeClassIso h n).hom a) =
      compactRelativeCohomologyMap (X := X) (J : Set X) J.isCompact n a := by
  subst L
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma nestedCompactClassOf_extension (U W : Set X) (hU : IsOpen U) (hW : IsOpen W) (h : W ⊆ U)
    (K : Compacts W) (q : ℕ) (a : relativeCohomology ((ambientCompact W K : Set X)ᶜ) q) :
    let L := nestedCompact U W h K
    let E := ambientRelativeClassIso (ambientCompact_nestedCompact U W h K).symm q
    compactSupportExtension U hU q (compactSupportClassOf U hU L q (E.hom a)) =
      compactSupportExtension W hW q (compactSupportClassOf W hW K q a) := by
  dsimp only
  rw [compactSupportClassOf_extension,compactSupportClassOf_extension]
  exact compactRelativeCohomologyMap_congr (ambientCompact_nestedCompact U W h K).symm q a

variable {ι : Type v} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]

set_option backward.isDefEq.respectTransparency false in
theorem compactDuality_directed_homology_above {d : ℕ} (z : CompactHomologyClasses X d)
    (U : ι → Set X) (hmono : Monotone U) (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i)
    (hdual : ∀ i, CompactDuality (z.restrict (U i) (hU i))) (n : ℕ) (hn : d < n) : Subsingleton (rationalHomology X n) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨i,x,rfl⟩ := rationalHomology_directed_surjective U hmono hU hcov n a
  obtain ⟨j,y,rfl⟩ := rationalHomology_directed_surjective U hmono hU hcov n b
  rw [@Subsingleton.elim _ ((hdual i).2.1 n hn) x 0,@Subsingleton.elim _ ((hdual j).2.1 n hn) y 0,map_zero,map_zero]

set_option backward.isDefEq.respectTransparency false in
theorem compactDuality_directed_cohomology_above {d : ℕ} (z : CompactHomologyClasses X d)
    (U : ι → Set X) (hmono : Monotone U) (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i)
    (hdual : ∀ i, CompactDuality (z.restrict (U i) (hU i))) (n : ℕ) (hn : d < n) : Subsingleton (compactlySupportedCohomology X n) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨i,x,rfl⟩ := compactSupportExtension_directed_cover_surjective U hmono hU hcov n a
  obtain ⟨j,y,rfl⟩ := compactSupportExtension_directed_cover_surjective U hmono hU hcov n b
  rw [@Subsingleton.elim _ ((hdual i).2.2 n hn) x 0,@Subsingleton.elim _ ((hdual j).2.2 n hn) y 0,map_zero,map_zero]

set_option backward.isDefEq.respectTransparency false in
theorem compactDuality_directed_cap_surjective {d : ℕ} (z : CompactHomologyClasses X d)
    (U : ι → Set X) (hmono : Monotone U) (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i)
    (hdual : ∀ i, CompactDuality (z.restrict (U i) (hU i))) (p q : ℕ) (h : p+q=d) :
    Function.Surjective (compactSupportCap z p q h) := by
  intro a
  obtain ⟨i,x,rfl⟩ := rationalHomology_directed_surjective U hmono hU hcov p a
  obtain ⟨b,rfl⟩ := ((hdual i).1 p q h).2 x
  exact ⟨compactSupportExtension (U i) (hU i) q b,(compactSupportCap_open_natural z (U i) (hU i) p q h b).symm⟩

set_option backward.isDefEq.respectTransparency false in
theorem compactDuality_directed_cap_injective {d : ℕ} (z : CompactHomologyClasses X d)
    (U : ι → Set X) (hmono : Monotone U) (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i)
    (hdual : ∀ i, CompactDuality (z.restrict (U i) (hU i))) (p q : ℕ) (h : p+q=d) :
    Function.Injective (compactSupportCap z p q h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨i,x,rfl⟩ := compactSupportExtension_directed_cover_surjective U hmono hU hcov q a
  obtain ⟨K,b,rfl⟩ := compactSupportClassOf_surjective (U i) (hU i) q x
  let x := compactSupportClassOf (U i) (hU i) K q b
  have hz := (compactSupportCap_open_natural z (U i) (hU i) p q h x).trans ha
  obtain ⟨j,hij,hj⟩ := rationalHomology_directed_eventually_zero U hmono hU hcov p i
    (compactSupportCap (z.restrict (U i) (hU i)) p q h x) hz
  let L := nestedCompact (U j) (U i) (hmono hij) K
  let E := ambientRelativeClassIso (ambientCompact_nestedCompact (U j) (U i) (hmono hij) K).symm q
  let y := compactSupportClassOf (U j) (hU j) L q (E.hom b)
  have he : rationalHomologyMap (singularSubspaceInclusion (hmono hij)) p (compactSupportCap (z.restrict (U i) (hU i)) p q h x) =
      compactSupportCap (z.restrict (U j) (hU j)) p q h y :=
    nestedCompactCap_natural z (U j) (U i) (hU j) (hU i) (hmono hij) p q h K b
  have hy : y=0 := ((hdual j).1 p q h).1 (he.symm.trans (hj.trans (map_zero _).symm))
  have hc : compactSupportExtension (U j) (hU j) q y = compactSupportExtension (U i) (hU i) q x :=
    nestedCompactClassOf_extension (U j) (U i) (hU j) (hU i) (hmono hij) K q b
  change compactSupportExtension (U i) (hU i) q x = 0
  rw [←hc,hy,map_zero]

theorem compactDuality_directed {d : ℕ} (z : CompactHomologyClasses X d)
    (U : ι → Set X) (hmono : Monotone U) (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i)
    (hdual : ∀ i, CompactDuality (z.restrict (U i) (hU i))) : CompactDuality z :=
  ⟨fun p q h => ⟨compactDuality_directed_cap_injective z U hmono hU hcov hdual p q h,
    compactDuality_directed_cap_surjective z U hmono hU hcov hdual p q h⟩,
    compactDuality_directed_homology_above z U hmono hU hcov hdual,
    compactDuality_directed_cohomology_above z U hmono hU hcov hdual⟩

end Novikov
