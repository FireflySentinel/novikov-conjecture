module

public import Novikov.ClassifyingPullback
public import Novikov.RealizationHomology
public import Novikov.CompactlySupportedCohomology

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Topology
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G]

omit [Group G] in
theorem tuplePowerDistribution_support_normal (z : UniversalGroupSpace G) (k : ℕ) :
    (↑(tuplePowerDistribution k z).weights.support : Set G) ⊆
      Set.range (realizationNormalForm (tupleSimplicial G) z).2.1 := by
  let r := realizationNormalForm (tupleSimplicial G) z
  have hz : Quot.mk (RealizationRelation (tupleSimplicial G)) r=z := realizationNormalForm_represents _ _
  intro g hg
  rw [← hz] at hg
  change g ∈ Set.range r.2.1
  rcases r with ⟨n,x,t⟩
  change Fin (n.len+1) → G at x
  change g∈((minSimplexPower t k).map x).weights.support at hg
  rw [StdSimplex.weights_map] at hg
  change g ∈ Set.range x
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hg)
  exact ⟨a,ha⟩

omit [Group G] in
theorem tuplePowerDistribution_compact_support (K : Set (UniversalGroupSpace G)) (hK : IsCompact K) :
    ∃ F : Finset G, ∀ z∈K, ∀ k : ℕ, (tuplePowerDistribution k z).weights.support ⊆ F := by
  let L := realizationNormalLabel (tupleSimplicial G) '' K
  have hL : L.Finite := realizationModel_compact_normalLabels_finite _ hK
  let E : Set G := ⋃ l∈L, Set.range l.2
  have hE : E.Finite := hL.biUnion (fun l _ => Set.finite_range l.2)
  refine ⟨hE.toFinset,?_⟩
  intro z hz k g hg
  apply hE.mem_toFinset.mpr
  exact Set.mem_iUnion₂.mpr ⟨realizationNormalLabel (tupleSimplicial G) z,⟨z,hz,rfl⟩,
    tuplePowerDistribution_support_normal z k hg⟩

theorem universalGroupTranslate_inter_finite (K L : Set (UniversalGroupSpace G))
    (hK : IsCompact K) (hL : IsCompact L) :
    (Set.ofPred (fun g : G=>∃ x∈K, g • x∈L)).Finite := by
  obtain ⟨F,hF⟩ := tuplePowerDistribution_compact_support K hK
  obtain ⟨E,hE⟩ := tuplePowerDistribution_compact_support L hL
  apply ((F.product E).finite_toSet.image (fun ab : G × G => ab.2⁻¹*ab.1)).subset
  rintro g ⟨x,hx,hy⟩
  obtain ⟨a,k,ha⟩ := tuplePowerDistribution_concentration x
  have hka : a∈(tuplePowerDistribution k x).weights.support := Finsupp.mem_support_iff.mpr (by linarith)
  have hkb : a*g⁻¹∈(tuplePowerDistribution k (g • x)).weights.support := by
    rw [tuplePowerDistribution_translate,StdSimplex.weights_map]
    apply Finsupp.mem_support_iff.mpr
    rw [Finsupp.mapDomain_apply_of_injective (fun _ _ h=>mul_right_cancel h)]
    exact Finsupp.mem_support_iff.mp hka
  refine ⟨(a,a*g⁻¹),Finset.mem_product.mpr ⟨hF x hx k hka,hE (g • x) hy k hkb⟩,?_⟩
  simp [mul_inv_rev,mul_assoc]

variable {X : TopCat.{u}} (f : X ⟶ classifyingSpace G)

theorem classifyingCoverTranslate_inter_finite (K L : Set (ClassifyingCover f))
    (hK : IsCompact K) (hL : IsCompact L) :
    (Set.ofPred (fun g : G=>∃ x∈K, classifyingCoverTranslate f g x∈L)).Finite := by
  let a := classifyingCoverSecond f
  have h := universalGroupTranslate_inter_finite (a '' K) (a '' L)
    (hK.image a.hom.continuous) (hL.image a.hom.continuous)
  apply h.subset
  rintro g ⟨x,hx,hy⟩
  exact ⟨a x,⟨x,hx,rfl⟩,⟨classifyingCoverTranslate f g x,hy,rfl⟩⟩

theorem classifyingCoverSimplexTranslate_range (q : ℕ) (s : classifyingCoverSingular f _⦋q⦌) (g : G) :
    singularSimplexRange (classifyingCoverTop f) q
      (@SMul.smul G _ ((classifyingCoverSingularAction f).action q).toSMul g s) =
      classifyingCoverTranslate f g '' singularSimplexRange (classifyingCoverTop f) q s := by
  change Set.range (((classifyingCoverTop f).toSSetObjEquiv (op ⦋q⦌))
    ((TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate f g))).app _ s)) = _
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨((classifyingCoverTop f).toSSetObjEquiv (op ⦋q⦌) s) t,⟨t,rfl⟩,rfl⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨t,rfl⟩

theorem classifyingCoverCompactCochain_support_finite (q : ℕ)
    (φ : compactlySupportedCochainDegree (classifyingCoverTop f) q)
    (s : classifyingCoverSingular f _⦋q⦌) :
    (Set.ofPred (fun g : G=>simplicialCochainValues _ q φ.val
      (@SMul.smul G _ ((classifyingCoverSingularAction f).action q).toSMul g s) ≠ 0)).Finite := by
  obtain ⟨K,hK,hφ⟩ := φ.property
  let L := singularSimplexRange (classifyingCoverTop f) q s
  have hL : IsCompact L := isCompact_range (((classifyingCoverTop f).toSSetObjEquiv (op ⦋q⦌)) s).continuous
  apply (classifyingCoverTranslate_inter_finite f L K hL hK).subset
  intro g hg
  by_contra h
  apply hg
  apply hφ
  change singularSimplexRange (classifyingCoverTop f) q
    (@SMul.smul G _ ((classifyingCoverSingularAction f).action q).toSMul g s) ⊆ Kᶜ
  rw [classifyingCoverSimplexTranslate_range f q s g]
  rintro _ ⟨x,hx,rfl⟩
  intro he
  exact h ⟨x,hx,he⟩

end Novikov
