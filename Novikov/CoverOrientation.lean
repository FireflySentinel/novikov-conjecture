module

public import Novikov.CoverCompactLift
public import Novikov.CompactSupportCap
public import Novikov.ManifoldPoincareDuality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex TopologicalSpace Topology
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G] {X : TopCat.{u}} (f : X ⟶ classifyingSpace G)

theorem classifyingCover_t2Space [T2Space X] : T2Space (ClassifyingCover f) where
  t2 a b h := by
    let p := classifyingCoverFirst f
    by_cases hp : p a=p b
    · exact (classifyingCover_isCoveringMap f).isSeparatedMap a b hp h
    · obtain ⟨U,V,hU,hV,ha,hb,hd⟩ := t2_separation hp
      exact ⟨p ⁻¹' U,p ⁻¹' V,hU.preimage p.hom.continuous,hV.preimage p.hom.continuous,ha,hb,
        hd.preimage p⟩

@[instance_reducible] def classifyingCover_chartedSpace (d : ℕ) [ChartedSpace (Fin d → ℝ) X] :
    ChartedSpace (Fin d → ℝ) (ClassifyingCover f) where
  atlas := Set.range (fun a =>
    (((classifyingCover_isCoveringMap f).isLocalHomeomorph.localInverseAt a).symm).trans
      (chartAt (Fin d → ℝ) (classifyingCoverFirst f a)))
  chartAt a := (((classifyingCover_isCoveringMap f).isLocalHomeomorph.localInverseAt a).symm).trans
      (chartAt (Fin d → ℝ) (classifyingCoverFirst f a))
  mem_chart_source a := by
    change a∈(((classifyingCover_isCoveringMap f).isLocalHomeomorph.localInverseAt a).symm.trans
      (chartAt (Fin d → ℝ) (classifyingCoverFirst f a))).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨(classifyingCover_isCoveringMap f).isLocalHomeomorph.self_mem_localInverseAt_target,
      by
        change ((classifyingCover_isCoveringMap f).isLocalHomeomorph.localInverseAt a).symm a ∈
          (chartAt (Fin d → ℝ) (classifyingCoverFirst f a)).source
        have he := congrFun ((classifyingCover_isCoveringMap f).isLocalHomeomorph.localInverseAt_symm a) a
        exact he.symm ▸ mem_chart_source _ _⟩
  chart_mem_atlas a := ⟨a,rfl⟩

theorem coverCompactRelativeChainMap_restrict (K L : Set (ClassifyingCover f)) (hK : IsCompact K)
    (hL : IsCompact L) (hKL : K⊆L) :
    coverCompactRelativeChainMap f L hL ≫
      relativePairComplexMap (𝟙 (classifyingCoverTop f)) Lᶜ Kᶜ (Set.compl_subset_compl.mpr hKL) =
      coverCompactRelativeChainMap f K hK := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change freeSimplicialChain (TopCat.toSSet.obj X) n at c
  change relativePairDegreeMap (𝟙 (classifyingCoverTop f)) Lᶜ Kᶜ n
      (coverCompactRelativeLift f L hL n c)=coverCompactRelativeLift f K hK n c
  change relativePairDegreeMap (𝟙 (classifyingCoverTop f)) Lᶜ Kᶜ n
      (relativeSingularProject Lᶜ n (coverCompactLift f L hL n c))=coverCompactRelativeLift f K hK n c
  rw [relativePairDegreeMap_project (𝟙 (classifyingCoverTop f)) Lᶜ Kᶜ (Set.compl_subset_compl.mpr hKL),TopCat.toSSet.map_id,
    freeSimplicialMap_id_apply]
  apply Subtype.ext
  ext s
  rw [basisProjection_apply,coverCompactRelativeLift_val,coverCompactLift_coeff]
  by_cases h : coverSimplexHit f K n s
  · have hh : coverSimplexHit f L n s := h.mono (Set.inter_subset_inter_right _ hKL)
    rw [ite_eq_left h]
    calc
      _ = coverCompactLift f L hL n c s := Finsupp.filter_apply_pos _ _ ((coverSimplexHit_iff f K n s).mp h)
      _ = _ := by rw [coverCompactLift_coeff,ite_eq_left hh]
  · rw [ite_eq_right h]
    apply Finsupp.filter_apply_neg
    exact fun hh=>h ((coverSimplexHit_iff f K n s).mpr hh)

def liftedFreeCompactClass (n : ℕ) (w : (freeSimplicialComplex (TopCat.toSSet.obj X)).homology n)
    (K : Compacts (classifyingCoverTop f)) : homologySupportedIn (classifyingCoverTop f) n K :=
  HomologicalComplex.homologyMap (coverCompactRelativeChainMap f (K:Set (ClassifyingCover f)) K.isCompact) n w

theorem liftedFreeCompactClass_restrict (n : ℕ) (w : (freeSimplicialComplex (TopCat.toSSet.obj X)).homology n)
    (K L : Compacts (classifyingCoverTop f)) (hKL : K≤L) :
    supportedHomologyRestriction n hKL (liftedFreeCompactClass f n w L)=liftedFreeCompactClass f n w K := by
  have h := coverCompactRelativeChainMap_restrict f (K:Set (ClassifyingCover f)) (L:Set (ClassifyingCover f))
    K.isCompact L.isCompact hKL
  have hh := congrArg (fun t => HomologicalComplex.homologyMap t n) h
  rw [HomologicalComplex.homologyMap_comp] at hh
  exact ConcreteCategory.congr_hom hh w

def liftedCompactClass (n : ℕ) (z : rationalHomology X n) (K : Compacts (classifyingCoverTop f)) :
    homologySupportedIn (classifyingCoverTop f) n K :=
  liftedFreeCompactClass f n (HomologicalComplex.homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom n z) K

theorem liftedCompactClass_restrict (n : ℕ) (z : rationalHomology X n)
    (K L : Compacts (classifyingCoverTop f)) (hKL : K≤L) :
    supportedHomologyRestriction n hKL (liftedCompactClass f n z L)=liftedCompactClass f n z K :=
  liftedFreeCompactClass_restrict f n _ K L hKL

def liftedCompactHomologyClasses (n : ℕ) (z : rationalHomology X n) :
    CompactHomologyClasses (classifyingCoverTop f) n where
  value := liftedCompactClass f n z
  compatible K L hKL := liftedCompactClass_restrict f n z K L hKL


def liftedCompactOrientation {n : ℕ} (M : ClosedOrientedManifold.{u} n)
    (f : M.space ⟶ classifyingSpace G) : CompactHomologyClasses (classifyingCoverTop f) n :=
  liftedCompactHomologyClasses f n M.rationalFundamentalClass

end Novikov
