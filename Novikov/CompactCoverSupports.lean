module

public import Novikov.CompactCoverSplit
public import Novikov.CompactSupportExtension

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

def subspaceCompact (U : Set X) (K : Compacts X) (h : (K : Set X) ⊆ U) : Compacts U :=
  ⟨(Subtype.val : U → X) ⁻¹' (K : Set X), by
    rw [Subtype.isCompact_iff,Set.image_preimage_eq_inter_range,Subtype.range_coe,Set.inter_eq_left.mpr h]
    exact K.isCompact⟩

lemma ambientCompact_subspaceCompact (U : Set X) (K : Compacts X) (h : (K : Set X) ⊆ U) : ambientCompact U (subspaceCompact U K h) = K := by
  apply Compacts.ext
  change (Subtype.val : U → X) '' ((Subtype.val : U → X) ⁻¹' (K : Set X)) = (K : Set X)
  rw [Set.image_preimage_eq_inter_range,Subtype.range_coe,Set.inter_eq_left.mpr h]

lemma ambientCompact_le_iff (U : Set X) (K L : Compacts U) : ambientCompact U K ≤ ambientCompact U L ↔ K ≤ L := by
  constructor
  · intro h
    have he := Set.preimage_mono (f := (Subtype.val : U → X)) h
    rw [preimage_ambientCompact,preimage_ambientCompact] at he
    exact he
  · exact ambientCompact_mono U

lemma subspaceCompact_mono (U : Set X) {K L : Compacts X} (h : K ≤ L) (hK : (K : Set X) ⊆ U) (hL : (L : Set X) ⊆ U) :
    subspaceCompact U K hK ≤ subspaceCompact U L hL := by
  change (Subtype.val : U → X) ⁻¹' (K : Set X) ⊆ (Subtype.val : U → X) ⁻¹' (L : Set X)
  exact Set.preimage_mono h

def intersectCompactSupports [T2Space X] (U V : Set X) (K : Compacts U) (L : Compacts V) : Compacts (U∩V : Set X) :=
  subspaceCompact (U∩V) (ambientCompact U K ⊓ ambientCompact V L) (by
    rw [Compacts.coe_inf]
    exact Set.inter_subset_inter (ambientCompact_subset U K) (ambientCompact_subset V L))

lemma intersectCompactSupports_mono [T2Space X] (U V : Set X) :
    Monotone (fun i : Compacts U × Compacts V => intersectCompactSupports U V i.1 i.2) := by
  intro i j h
  exact subspaceCompact_mono _ (inf_le_inf (ambientCompact_mono U h.1) (ambientCompact_mono V h.2)) _ _

lemma intersectCompactSupports_cofinal [T2Space X] (U V : Set X) (J : Compacts (U∩V : Set X)) :
    ∃ i : Compacts U × Compacts V, J ≤ intersectCompactSupports U V i.1 i.2 := by
  let J' := ambientCompact (U∩V : Set X) J
  have hJ := ambientCompact_subset (U∩V : Set X) J
  let K := subspaceCompact U J' (hJ.trans Set.inter_subset_left)
  let L := subspaceCompact V J' (hJ.trans Set.inter_subset_right)
  refine ⟨⟨K,L⟩,(ambientCompact_le_iff (U∩V) _ _).mp ?_⟩
  rw [intersectCompactSupports,ambientCompact_subspaceCompact,ambientCompact_subspaceCompact,ambientCompact_subspaceCompact,inf_idem]

lemma unionCompactSupports_cofinal [T2Space X] (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ) (J : Compacts X) :
    ∃ i : Compacts U × Compacts V, J ≤ ambientCompact U i.1 ⊔ ambientCompact V i.2 := by
  obtain ⟨K,L,hK,hL,hKL⟩ := compact_subset_open_union_split (J : Set X) U V J.isCompact hU hV (by rw [hcov]; exact Set.subset_univ _)
  refine ⟨⟨subspaceCompact U K hK,subspaceCompact V L hL⟩,?_⟩
  rw [ambientCompact_subspaceCompact,ambientCompact_subspaceCompact]
  exact hKL.ge

end Novikov
