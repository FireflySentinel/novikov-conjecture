module

public import Novikov.CapExcisiveSupport
public import Novikov.CompactlySupportedCohomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

def cochainSupportedPart (K : Set X) (q : ℕ) (φ : (rationalCochainComplex X).X q) : (rationalCochainComplex X).X q :=
  simplicialCochainOfValues (TopCat.toSSet.obj X) q (fun s =>
    if s ∈ singularInside Kᶜ q then 0 else simplicialCochainValues (TopCat.toSSet.obj X) q φ s)

lemma cochainSupportedPart_relative (K : Set X) (q : ℕ) (φ : (rationalCochainComplex X).X q) :
    IsRelativeCochain Kᶜ q (cochainSupportedPart K q φ) := by
  intro s hs
  simp only [cochainSupportedPart,simplicialCochainValues_ofValues,ite_eq_left hs]

set_option backward.isDefEq.respectTransparency false in
lemma cochainSupportedPart_sub_relative (K L : Set X) (q : ℕ) (φ : (rationalCochainComplex X).X q)
    (hφ : IsRelativeCochain ((K∪L)ᶜ) q φ) : IsRelativeCochain Lᶜ q (φ - cochainSupportedPart K q φ) := by
  intro s hs
  change simplicialCochainValues (TopCat.toSSet.obj X) q φ s - simplicialCochainValues (TopCat.toSSet.obj X) q (cochainSupportedPart K q φ) s = 0
  rw [cochainSupportedPart,simplicialCochainValues_ofValues]
  by_cases hK : s ∈ singularInside Kᶜ q
  · rw [ite_eq_left hK,sub_zero]
    apply hφ s
    rw [Set.compl_union,singularInside_inter]
    exact ⟨hK,hs⟩
  · rw [ite_eq_right hK,sub_self]

set_option backward.isDefEq.respectTransparency false in
lemma freeSingularCapAt_add_cochain (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (φ η : (rationalCochainComplex X).X q) (z : freeSimplicialChain (TopCat.toSSet.obj X) r) :
    freeSingularCapAt X p q r h (φ+η) z = freeSingularCapAt X p q r h φ z + freeSingularCapAt X p q r h η z := by
  subst r
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero,add_zero]
  | add a b ha hb => simp only [map_add,ha,hb,add_add_add_comm]
  | single s a =>
    change freeSingularCap X p q (φ+η) (Finsupp.single s a) = freeSingularCap X p q φ (Finsupp.single s a) + freeSingularCap X p q η (Finsupp.single s a)
    rw [freeSingularCap_single,freeSingularCap_single,freeSingularCap_single]
    change (a * (_ + _)) • _ = (a * _) • _ + (a * _) • _
    rw [mul_add,add_smul]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem capMayerVietorisChain_split_relative (U V K L : Set X) (p q : ℕ) (φ : rationalCocycle X q) (hφ : IsRelativeCochain (K∪L)ᶜ q φ.1)
    (z : smallSingularSubmodule (excisiveSupportCover U V K L) (p+q+1))
    (hz : freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z.1 ∈ insideChainDegree (Kᶜ∩Lᶜ) (p+q)) :
    let φU := cochainSupportedPart K q φ.1
    let φV := (show (rationalCochainComplex X).X q from φ.1) - φU
    let zU := freeSingularCapAt X (p+1) q (p+q+1) (by omega) φU z.1
    let zV := freeSingularCapAt X (p+1) q (p+q+1) (by omega) φV z.1
    let e := freeSingularCapAt X p (q+1) (p+q+1) (by omega) ((rationalCochainComplex X).d q (q+1) φU) z.1
    zU ∈ insideChainDegree U (p+1) ∧ zV ∈ insideChainDegree V (p+1) ∧ e ∈ insideChainDegree (U∩V) p ∧
      zU + zV = freeSingularCapAt X (p+1) q (p+q+1) (by omega) φ.1 z.1 ∧
      freeSimplicialBoundary (TopCat.toSSet.obj X) p zU = -((-1 : ℚ)^p • e) := by
  let φU := cochainSupportedPart K q φ.1
  let φV := (show (rationalCochainComplex X).X q from φ.1) - φU
  have hφU : IsRelativeCochain Kᶜ q φU := cochainSupportedPart_relative K q φ.1
  have hφV : IsRelativeCochain Lᶜ q φV := cochainSupportedPart_sub_relative K L q φ.1 hφ
  have hsum : φU + φV = φ.1 := by
    let ψ : (rationalCochainComplex X).X q := φ.1
    change φU + (ψ-φU) = ψ
    rw [add_comm φU,sub_add_cancel]
  have hdU : IsRelativeCochain Kᶜ (q+1) ((rationalCochainComplex X).d q (q+1) φU) := relativeCochain_coboundary _ _ _ hφU
  have hdV : IsRelativeCochain Lᶜ (q+1) ((rationalCochainComplex X).d q (q+1) φU) := by
    have he := congrArg ((rationalCochainComplex X).d q (q+1)) hsum
    rw [map_add,show (rationalCochainComplex X).d q (q+1) φ.1 = 0 from LinearMap.mem_ker.mp φ.2] at he
    rw [eq_neg_of_add_eq_zero_left he]
    rw [←neg_one_smul ℚ ((rationalCochainComplex X).d q (q+1) φV)]
    exact relativeCochain_smul _ _ _ _ (relativeCochain_coboundary _ _ _ hφV)
  have hUV : p+1+q = p+q+1 := by omega
  have hδ : p+(q+1) = p+q+1 := by omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact freeSingularCapAt_inside_of_excisive_support U K (p+1) q _ hUV φU hφU z.1 (fun s hs => (excisiveSupportCover_inside _ _ _ _ _ z s hs).1)
  · exact freeSingularCapAt_inside_of_excisive_support V L (p+1) q _ hUV φV hφV z.1 (fun s hs => (excisiveSupportCover_inside _ _ _ _ _ z s hs).2)
  · exact freeSingularCapAt_inside_inter U V K L p (q+1) _ hδ _ hdU hdV z
  · rw [←freeSingularCapAt_add_cochain,hsum]
  · have he := freeSingularCap_leibniz X p q φU z.1
    have hzK : freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z.1 ∈ insideChainDegree Kᶜ (p+q) := by
      rw [insideChainDegree_inter] at hz
      exact hz.1
    have hz' := freeSingularCap_zero_on_inside Kᶜ p q φU hφU _ hzK
    change freeSingularCapAt X p q (p+q) rfl φU (freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z.1) = 0 at hz'
    rw [hz'] at he
    exact eq_neg_of_add_eq_zero_left he.symm

set_option backward.isDefEq.respectTransparency false in
theorem capMayerVietorisChain_split (U V K L : Set X) (p q : ℕ) (φ : rationalCocycle X q) (hφ : IsRelativeCochain (K∪L)ᶜ q φ.1)
    (z : smallSingularSubmodule (excisiveSupportCover U V K L) (p+q+1)) (hz : freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z.1 = 0) :
    let φU := cochainSupportedPart K q φ.1
    let φV := (show (rationalCochainComplex X).X q from φ.1) - φU
    let zU := freeSingularCapAt X (p+1) q (p+q+1) (by omega) φU z.1
    let zV := freeSingularCapAt X (p+1) q (p+q+1) (by omega) φV z.1
    let e := freeSingularCapAt X p (q+1) (p+q+1) (by omega) ((rationalCochainComplex X).d q (q+1) φU) z.1
    zU ∈ insideChainDegree U (p+1) ∧ zV ∈ insideChainDegree V (p+1) ∧ e ∈ insideChainDegree (U∩V) p ∧
      zU + zV = freeSingularCapAt X (p+1) q (p+q+1) (by omega) φ.1 z.1 ∧
      freeSimplicialBoundary (TopCat.toSSet.obj X) p zU = -((-1 : ℚ)^p • e) :=
  capMayerVietorisChain_split_relative U V K L p q φ hφ z (by rw [hz]; exact Submodule.zero_mem _)

end Novikov
