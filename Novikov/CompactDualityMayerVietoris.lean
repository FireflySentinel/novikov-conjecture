module

public import Novikov.CompactDualityGluing
public import Novikov.CompactMVNested

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex TopologicalSpace
open scoped Classical Topology

namespace Novikov

universe u

variable {X : TopCat.{u}} [T2Space X]

abbrev mvHomologyFst (U V : Set X) (n : ℕ) :
    (rationalHomology (TopCat.of U) n ⊞ rationalHomology (TopCat.of V) n : ModuleCat.{u} ℚ) ⟶ rationalHomology (TopCat.of U) n := biprod.fst
abbrev mvHomologySnd (U V : Set X) (n : ℕ) :
    (rationalHomology (TopCat.of U) n ⊞ rationalHomology (TopCat.of V) n : ModuleCat.{u} ℚ) ⟶ rationalHomology (TopCat.of V) n := biprod.snd
abbrev mvHomologyInl (U V : Set X) (n : ℕ) : rationalHomology (TopCat.of U) n ⟶
    (rationalHomology (TopCat.of U) n ⊞ rationalHomology (TopCat.of V) n : ModuleCat.{u} ℚ) := biprod.inl
abbrev mvHomologyInr (U V : Set X) (n : ℕ) : rationalHomology (TopCat.of V) n ⟶
    (rationalHomology (TopCat.of U) n ⊞ rationalHomology (TopCat.of V) n : ModuleCat.{u} ℚ) := biprod.inr

set_option backward.isDefEq.respectTransparency false in
lemma capPair_fst {d : ℕ} (z : CompactHomologyClasses X d) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (p q : ℕ) (h : p+q=d) (a : compactlySupportedCohomology (TopCat.of U) q × compactlySupportedCohomology (TopCat.of V) q) :
    (mvHomologyFst U V p) (capPair U V hU hV z p q h a) = compactSupportCap (z.restrict U hU) p q h a.1 := by
  change (mvHomologyFst U V p) ((ModuleCat.biprodIsoProd _ _).inv ((compactSupportCap (z.restrict U hU) p q h a.1),
    (compactSupportCap (z.restrict V hV) p q h a.2))) = _
  rw [←CategoryTheory.comp_apply,ModuleCat.biprodIsoProd_inv_comp_fst]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma capPair_snd {d : ℕ} (z : CompactHomologyClasses X d) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (p q : ℕ) (h : p+q=d) (a : compactlySupportedCohomology (TopCat.of U) q × compactlySupportedCohomology (TopCat.of V) q) :
    (mvHomologySnd U V p) (capPair U V hU hV z p q h a) = compactSupportCap (z.restrict V hV) p q h a.2 := by
  change (mvHomologySnd U V p) ((ModuleCat.biprodIsoProd _ _).inv ((compactSupportCap (z.restrict U hU) p q h a.1),
    (compactSupportCap (z.restrict V hV) p q h a.2))) = _
  rw [←CategoryTheory.comp_apply,ModuleCat.biprodIsoProd_inv_comp_snd]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma mvHomologyPair_ext (U V : Set X) (n : ℕ) (a b : (rationalHomology (TopCat.of U) n ⊞ rationalHomology (TopCat.of V) n : ModuleCat.{u} ℚ))
    (h₁ : (mvHomologyFst U V n) a = (mvHomologyFst U V n) b) (h₂ : (mvHomologySnd U V n) a = (mvHomologySnd U V n) b) : a=b := by
  have he := ConcreteCategory.congr_hom (biprod.total (X := rationalHomology (TopCat.of U) n) (Y := rationalHomology (TopCat.of V) n)) a
  have hf := ConcreteCategory.congr_hom (biprod.total (X := rationalHomology (TopCat.of U) n) (Y := rationalHomology (TopCat.of V) n)) b
  change (mvHomologyInl U V n) ((mvHomologyFst U V n) a) + (mvHomologyInr U V n) ((mvHomologySnd U V n) a) = a at he
  change (mvHomologyInl U V n) ((mvHomologyFst U V n) b) + (mvHomologyInr U V n) ((mvHomologySnd U V n) b) = b at hf
  exact he.symm.trans ((congrArg₂ (· + ·) (congrArg (mvHomologyInl U V n) h₁) (congrArg (mvHomologyInr U V n) h₂)).trans hf)

set_option backward.isDefEq.respectTransparency false in
theorem compactCapMayerVietorisFirst {d : ℕ} (z : CompactHomologyClasses X d) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (p q : ℕ) (h : p+q=d) (a : compactlySupportedCohomology (TopCat.of (U∩V : Set X)) q) :
    mayerVietorisFirst U V p (compactSupportCap (z.restrict (U∩V) (hU.inter hV)) p q h a) =
      capPair U V hU hV z p q h (compactCohomologyMVFirst U V hU hV q a) := by
  obtain ⟨J,b,rfl⟩ := compactSupportClassOf_surjective (U∩V) (hU.inter hV) q a
  apply mvHomologyPair_ext U V p
  · rw [←CategoryTheory.comp_apply,mayerVietorisFirst_fst,capPair_fst,compactCohomologyMVFirst_on_nested]
    change rationalHomologyMap (singularSubspaceInclusion Set.inter_subset_left) p
      (compactSupportCap (X := TopCat.of (U∩V : Set X)) (z.restrict (U∩V) (hU.inter hV)) p q h (compactSupportClassOf (U∩V) (hU.inter hV) J q b)) = _
    exact nestedCompactCap_natural z U (U∩V) hU (hU.inter hV) Set.inter_subset_left p q h J b
  · rw [←CategoryTheory.comp_apply,mayerVietorisFirst_snd,capPair_snd,compactCohomologyMVFirst_on_nested]
    change -(rationalHomologyMap (singularSubspaceInclusion Set.inter_subset_right) p
      (compactSupportCap (X := TopCat.of (U∩V : Set X)) (z.restrict (U∩V) (hU.inter hV)) p q h (compactSupportClassOf (U∩V) (hU.inter hV) J q b))) = _
    rw [map_neg]
    exact congrArg (-·) (nestedCompactCap_natural z V (U∩V) hV (hU.inter hV) Set.inter_subset_right p q h J b)

set_option backward.isDefEq.respectTransparency false in
theorem compactCapMayerVietorisSecond {d : ℕ} (z : CompactHomologyClasses X d) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U∪V = Set.univ) (p q : ℕ) (h : p+q=d)
    (a : compactlySupportedCohomology (TopCat.of U) q × compactlySupportedCohomology (TopCat.of V) q) :
    mayerVietorisSecond U V hU hV hcov p (capPair U V hU hV z p q h a) =
      compactSupportCap z p q h (compactCohomologyMVSecond U V hU hV hcov q a) := by
  let b := capPair U V hU hV z p q h a
  have he := ConcreteCategory.congr_hom (biprod.total (X := rationalHomology (TopCat.of U) p) (Y := rationalHomology (TopCat.of V) p)) b
  change (mvHomologyInl U V p) ((mvHomologyFst U V p) b) + (mvHomologyInr U V p) ((mvHomologySnd U V p) b) = b at he
  change mayerVietorisSecond U V hU hV hcov p b = _
  rw [←he,map_add]
  have hl := ConcreteCategory.congr_hom (mayerVietorisSecond_inl U V hU hV hcov p) ((mvHomologyFst U V p) b)
  have hr := ConcreteCategory.congr_hom (mayerVietorisSecond_inr U V hU hV hcov p) ((mvHomologySnd U V p) b)
  change mayerVietorisSecond U V hU hV hcov p ((mvHomologyInl U V p) ((mvHomologyFst U V p) b)) = _ at hl
  change mayerVietorisSecond U V hU hV hcov p ((mvHomologyInr U V p) ((mvHomologySnd U V p) b)) = _ at hr
  rw [hl,hr]
  change rationalHomologyMap (singularSubspaceIncl U) p ((mvHomologyFst U V p) b) + rationalHomologyMap (singularSubspaceIncl V) p ((mvHomologySnd U V p) b) = _
  dsimp only [b]
  rw [capPair_fst,capPair_snd,compactSupportCap_open_natural,compactSupportCap_open_natural,compactCohomologyMVSecond_extension,map_add]

theorem compactDualityGluing {d : ℕ} (z : CompactHomologyClasses X d) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U∪V = Set.univ) (hU' : CompactDuality (z.restrict U hU)) (hV' : CompactDuality (z.restrict V hV))
    (hW' : CompactDuality (z.restrict (U∩V) (hU.inter hV))) : CompactDuality z :=
  compactDualityGluing_of_squares U V hU hV hcov z hU' hV' hW'
    (fun p q h a => compactCapMayerVietorisFirst z U V hU hV p q h a)
    (fun p q h a => compactCapMayerVietorisSecond z U V hU hV hcov p q h a)

end Novikov
