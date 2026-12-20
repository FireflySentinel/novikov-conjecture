module

public import Novikov.CoverCapComplexComparison
public import Novikov.ReverseHomologyComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Representation
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G] {n : ℕ} (M : ClosedOrientedManifold.{u} n)
    (f : M.space ⟶ classifyingSpace G)

set_option backward.isDefEq.respectTransparency false in
theorem coverOrdinaryCapMap_class (p q : ℕ) (h : p+q=n)
    (x : compactlySupportedCohomology (classifyingCoverTop f) p) :
    reverseHomologyMap (compactlySupportedCochainComplex (classifyingCoverTop f))
      (rationalSingularChains (classifyingCoverTop f)) n (coverOrdinaryCapMap M f) p q h x =
      ((-1:ℚ)^(p*q)*capCochainSign p) • compactSupportCap (liftedCompactOrientation M f) q p (by omega) x := by
  obtain ⟨a,rfl⟩ := cochainClass_surjective (compactlySupportedCochainComplex (classifyingCoverTop f)) p x
  let φ : coverCompactCochain f p := capCochainSign p • a.val
  have hφ : compactlySupportedCochainDifferential (classifyingCoverTop f) p φ=0 := by
    have ha := LinearMap.mem_ker.mp a.property
    change (compactlySupportedCochainComplex (classifyingCoverTop f)).d p (p+1) a.val=0 at ha
    rw [compactlySupportedCochainComplex_d] at ha
    change compactlySupportedCochainDifferential (classifyingCoverTop f) p
      (capCochainSign p • (show coverCompactCochain f p from a.val))=0
    rw [map_smul]
    change capCochainSign p • (compactlySupportedCochainDifferential (classifyingCoverTop f) p a.val)=0
    rw [show compactlySupportedCochainDifferential (classifyingCoverTop f) p a.val=0 from ha,smul_zero]
  obtain ⟨z,hz,hclass⟩ := coverCompactCap_class M f p φ hφ q h
  have he : compactCochainCycleData p φ hφ=capCochainSign p • a := by
    apply Subtype.ext
    rfl
  have hcomponent : ((rationalSingularChains (classifyingCoverTop f)).extendXIso
    (negativeChainEmbedding n)
    (show (negativeChainEmbedding n).f q=(p:ℤ) by change (n:ℤ)-q=p; omega)).hom
      ((coverOrdinaryCapMap M f).f (p:ℤ) (((compactlySupportedCochainComplex
        (classifyingCoverTop f)).extendXIso positiveCochainEmbedding
        (show positiveCochainEmbedding.f p=(p:ℤ) by simp [positiveCochainEmbedding,ComplexShape.embeddingUpIntGE])).inv a.val))=z.val := by
    rw [coverOrdinaryCapMap_component M f p q h]
    dsimp only [positiveCochainEmbedding,negativeChainEmbedding]
    simp only [ConcreteCategory.comp_apply]
    have hleft := ConcreteCategory.congr_hom
      (((compactlySupportedCochainComplex (classifyingCoverTop f)).extendXIso
        (ComplexShape.embeddingUpIntGE 0)
        (show (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) by simp [ComplexShape.embeddingUpIntGE])).inv_hom_id) a.val
    have hright := ConcreteCategory.congr_hom
      (((rationalSingularChains (classifyingCoverTop f)).extendXIso
        (ComplexShape.embeddingUpIntLE n)
        (show (ComplexShape.embeddingUpIntLE n).f q=(p:ℤ) by change (n:ℤ)-q=p; omega)).inv_hom_id)
        (freeToSimpChain (classifyingCoverSingular f) q (groupRingCap
          (classifyingCoverSingularFreeOrbit f) p q n h (coverCompactCochainTransfer f p φ) M.fundamentalFreeCycle))
    simp only [ConcreteCategory.comp_apply,ConcreteCategory.id_apply] at hleft hright
    rw [hleft]
    have hs := coverCompactSignedIso_inv_apply f p (show coverCompactCochain f p from a.val)
    rw [hs]
    change _ = z.val
    exact hright.trans hz.symm
  have heval := reverseHomologyMap_on_cycles (compactlySupportedCochainComplex (classifyingCoverTop f))
    (rationalSingularChains (classifyingCoverTop f)) n (coverOrdinaryCapMap M f) p q h a z hcomponent
  rw [heval]
  change rationalHomologyClass (classifyingCoverTop f) q z = _
  rw [hclass,he,map_smul,map_smul,smul_smul]

theorem coverOrdinaryCapMap_quasiIso {G : Type} [Group G] {n : ℕ}
    (M : ClosedOrientedManifold n) (f : M.space ⟶ classifyingSpace G) :
    QuasiIso (coverOrdinaryCapMap M f) := by
  let X := classifyingCoverTop f
  have hdual := liftedCompactOrientation_duality M f
  apply reverseHomologyMap_quasiIso
  · intro p q h
    rw [ConcreteCategory.isIso_iff_bijective]
    let r : ℚ := (-1)^(p*q)*capCochainSign p
    have hr : r*r=1 := by
      dsimp [r]
      rw [mul_mul_mul_comm,capCochainSign_mul_self,←mul_pow]
      norm_num
    have hb : Function.Bijective (fun t : rationalHomology X q=> r • t) := by
      have hret (t : rationalHomology X q) : r • (r • t)=t := by rw [smul_smul,hr,one_smul]
      exact ⟨fun a b hab=>by simpa only [hret] using congrArg (fun t : rationalHomology X q =>r • t) hab,
        fun b=>⟨r • b,hret b⟩⟩
    have hfun : (fun x => reverseHomologyMap (compactlySupportedCochainComplex X)
        (rationalSingularChains X) n (coverOrdinaryCapMap M f) p q h x) =
        (fun t : rationalHomology X q=>r • t) ∘ compactSupportCap (liftedCompactOrientation M f) q p (by omega) := by
      funext x
      exact coverOrdinaryCapMap_class M f p q h x
    change Function.Bijective (fun x => reverseHomologyMap (compactlySupportedCochainComplex X)
      (rationalSingularChains X) n (coverOrdinaryCapMap M f) p q h x)
    rw [hfun]
    exact hb.comp (hdual.1 q p (by omega))
  · intro p hp
    exact ModuleCat.isZero_iff_subsingleton.mpr (hdual.2.2 p hp)
  · intro q hq
    exact ModuleCat.isZero_iff_subsingleton.mpr (hdual.2.1 q hq)

theorem coverCompactCapComplexMap_quasiIso {G : Type} [Group G] {n : ℕ}
    (M : ClosedOrientedManifold n) (f : M.space ⟶ classifyingSpace G) :
    QuasiIso (coverCompactCapComplexMap M f) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (forgetCoverRep (G:=G))]
  have h := coverOrdinaryCapMap_quasiIso M f
  unfold coverOrdinaryCapMap at h
  have hh := (quasiIso_iff_comp_left (coverCompactSourceIso M f).inv
    (((forgetCoverRep (G:=G)).mapHomologicalComplex (.up ℤ)).map (coverCompactCapComplexMap M f) ≫
      (coverSingularTargetIso M f).hom)).mp h
  exact (quasiIso_iff_comp_right _ (coverSingularTargetIso M f).hom).mp hh

theorem coverFundamentalFiniteDomination {G : Type} [Group G] {n : ℕ}
    (M : ClosedOrientedManifold n) (f : M.space ⟶ classifyingSpace G) :
    ∃ g : groupRingCapTarget (classifyingCoverSingularAction f) n ⟶
      groupRingCapFiniteTarget (classifyingCoverSingularFreeOrbit f) n M.fundamentalFreeCycle,
      Nonempty (Homotopy (g ≫ groupRingCapFiniteInclusion (classifyingCoverSingularFreeOrbit f) n
        M.fundamentalFreeCycle) (𝟙 _)) := by
  let P := classifyingCoverSingularFreeOrbit f
  let _ := groupRingCapTarget_isKProjective P n
  obtain ⟨g,⟨hg⟩⟩ := quasiIso_has_homotopy_section (coverCompactCapComplexMap M f)
    (coverCompactCapComplexMap_quasiIso M f)
  refine ⟨g ≫ extendMap (coverCompactCochainTransferComplex f) (ComplexShape.embeddingUpIntGE 0) ≫
    groupRingCapFiniteMap P n M.fundamentalFreeCycle (by intro k h; subst n; exact M.fundamentalFreeCycle_cycle k rfl),⟨?_⟩⟩
  simp only [Category.assoc]
  rw [← groupRingCapComplexMap_factor]
  exact hg

end Novikov
