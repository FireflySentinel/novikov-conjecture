module

public import Novikov.CapLeibniz
public import Novikov.SingularMayerVietoris

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

theorem freeSingularCap_inside_of_excisive_support (U K : Set X) (p q : ℕ) (φ : (rationalCochainComplex X).X q)
    (hφ : IsRelativeCochain Kᶜ q φ) (c : freeSimplicialChain (TopCat.toSSet.obj X) (p+q))
    (hc : ∀ s ∈ c.support, s ∈ singularInside U (p+q) ∨ s ∈ singularInside Kᶜ (p+q)) :
    freeSingularCap X p q φ c ∈ insideChainDegree U p := by
  rw [←Finsupp.sum_single c]
  unfold Finsupp.sum
  rw [map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [freeSingularCap_single]
  rcases hc s hs with hU | hK
  · refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℚ 1 ?_)
    exact (singularSimplexRestriction_range_subset X 0 p (p+q) (by omega) s).trans hU
  · have he := hφ (simplexRestriction (TopCat.toSSet.obj X) p q (p+q) (by omega) s)
      ((singularSimplexRestriction_range_subset X p q (p+q) (by omega) s).trans hK)
    rw [he,mul_zero,zero_smul]
    exact Submodule.zero_mem _

theorem freeSingularCapAt_inside_of_excisive_support (U K : Set X) (p q r : ℕ) (h : p+q=r) (φ : (rationalCochainComplex X).X q)
    (hφ : IsRelativeCochain Kᶜ q φ) (c : freeSimplicialChain (TopCat.toSSet.obj X) r)
    (hc : ∀ s ∈ c.support, s ∈ singularInside U r ∨ s ∈ singularInside Kᶜ r) :
    freeSingularCapAt X p q r h φ c ∈ insideChainDegree U p := by
  subst r
  exact freeSingularCap_inside_of_excisive_support U K p q φ hφ c hc

def excisiveSupportCover (U V K L : Set X) (i : Bool × Bool) : Set X := (twoOpenCover U Kᶜ i.1) ∩ (twoOpenCover V Lᶜ i.2)

lemma excisiveSupportCover_isOpen (U V K L : Set X) (hU : IsOpen U) (hV : IsOpen V) (hK : IsClosed K) (hL : IsClosed L) (i : Bool × Bool) :
    IsOpen (excisiveSupportCover U V K L i) := by
  rcases i with ⟨i,j⟩
  cases i <;> cases j
  · exact hK.isOpen_compl.inter hL.isOpen_compl
  · exact hK.isOpen_compl.inter hV
  · exact hU.inter hL.isOpen_compl
  · exact hU.inter hV

lemma excisiveSupportCover_covers (U V K L : Set X) (hK : K ⊆ U) (hL : L ⊆ V) :
    (Set.univ : Set X) ⊆ ⋃ i, excisiveSupportCover U V K L i := by
  intro x _
  by_cases hk : x ∈ K <;> by_cases hl : x ∈ L
  · exact Set.mem_iUnion.mpr ⟨(true,true),hK hk,hL hl⟩
  · exact Set.mem_iUnion.mpr ⟨(true,false),hK hk,hl⟩
  · exact Set.mem_iUnion.mpr ⟨(false,true),hk,hL hl⟩
  · exact Set.mem_iUnion.mpr ⟨(false,false),hk,hl⟩

lemma excisiveSupportCover_inside (U V K L : Set X) (n : ℕ) (c : smallSingularSubmodule (excisiveSupportCover U V K L) n) :
    ∀ s ∈ c.1.support, (s ∈ singularInside U n ∨ s ∈ singularInside Kᶜ n) ∧
      (s ∈ singularInside V n ∨ s ∈ singularInside Lᶜ n) := by
  intro s hs
  obtain ⟨⟨i,j⟩,hij⟩ := (mem_smallSingularSubmodule _ _ _).mp c.2 s hs
  have h₁ := hij.trans (show excisiveSupportCover U V K L (i,j) ⊆ twoOpenCover U Kᶜ i from Set.inter_subset_left)
  have h₂ := hij.trans (show excisiveSupportCover U V K L (i,j) ⊆ twoOpenCover V Lᶜ j from Set.inter_subset_right)
  exact ⟨by cases i; exact Or.inr h₁; exact Or.inl h₁,by cases j; exact Or.inr h₂; exact Or.inl h₂⟩

theorem freeSingularCap_inside_inter (U V K L : Set X) (p q : ℕ) (φ : (rationalCochainComplex X).X q)
    (hK : IsRelativeCochain Kᶜ q φ) (hL : IsRelativeCochain Lᶜ q φ) (c : smallSingularSubmodule (excisiveSupportCover U V K L) (p+q)) :
    freeSingularCap X p q φ c.1 ∈ insideChainDegree (U∩V) p := by
  rw [insideChainDegree_inter]
  exact ⟨freeSingularCap_inside_of_excisive_support U K p q φ hK c.1 (fun s hs => (excisiveSupportCover_inside U V K L (p+q) c s hs).1),
    freeSingularCap_inside_of_excisive_support V L p q φ hL c.1 (fun s hs => (excisiveSupportCover_inside U V K L (p+q) c s hs).2)⟩

theorem freeSingularCapAt_inside_inter (U V K L : Set X) (p q r : ℕ) (h : p+q=r) (φ : (rationalCochainComplex X).X q)
    (hK : IsRelativeCochain Kᶜ q φ) (hL : IsRelativeCochain Lᶜ q φ) (c : smallSingularSubmodule (excisiveSupportCover U V K L) r) :
    freeSingularCapAt X p q r h φ c.1 ∈ insideChainDegree (U∩V) p := by
  subst r
  exact freeSingularCap_inside_inter U V K L p q φ hK hL c

end Novikov
