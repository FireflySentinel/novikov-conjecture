module

public import Novikov.ManifoldPoincareDuality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

lemma empty_rationalHomology (Y : TopCat.{u}) [IsEmpty Y] (n : ℕ) : Subsingleton (rationalHomology Y n) := by
  let := empty_freeSingularHomology Y n
  exact (freeSingularHomologyIso Y n).toLinearEquiv.symm.injective.subsingleton

set_option backward.isDefEq.respectTransparency false in
theorem disjointCover_mayerVietorisIso (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hc : U∪V = Set.univ) (hd : Disjoint U V) (n : ℕ) :
    IsIso (mayerVietorisSecond U V hU hV hc n) := by
  let : IsEmpty (↥(U∩V)) := ⟨fun p => Set.disjoint_left.mp hd p.2.1 p.2.2⟩
  have he (n : ℕ) : IsZero (rationalHomology (TopCat.of (U∩V : Set X)) n) := ModuleCat.isZero_iff_subsingleton.mpr (empty_rationalHomology _ n)
  have hmono : Mono (mayerVietorisSecond U V hU hV hc n) := by
    have h := mayerVietorisHomologyExactSecond U V hU hV hc n
    exact h.mono_g ((he n).eq_of_src _ _)
  have hepi : Epi (mayerVietorisSecond U V hU hV hc n) := by
    cases n with
    | zero => exact mayerVietorisSecond_zero_epi U V hU hV hc
    | succ n =>
      have h := mayerVietorisHomologyExactThird U V hU hV hc n
      exact h.epi_f ((he n).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

set_option backward.isDefEq.respectTransparency false in
def disjointCoverHomologyEquiv (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hc : U∪V = Set.univ) (hd : Disjoint U V) (n : ℕ) :
    (rationalHomology (TopCat.of U) n × rationalHomology (TopCat.of V) n) ≃ₗ[ℚ] rationalHomology X n := by
  have := disjointCover_mayerVietorisIso U V hU hV hc hd n
  exact ((ModuleCat.biprodIsoProd _ _).symm ≪≫ asIso (mayerVietorisSecond U V hU hV hc n)).toLinearEquiv

set_option backward.isDefEq.respectTransparency false in
theorem disjointCoverHomologyEquiv_apply (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hc : U∪V = Set.univ) (hd : Disjoint U V)
    (n : ℕ) (a : rationalHomology (TopCat.of U) n) (b : rationalHomology (TopCat.of V) n) :
    disjointCoverHomologyEquiv U V hU hV hc hd n (a,b) = rationalHomologyMap (singularSubspaceIncl U) n a + rationalHomologyMap (singularSubspaceIncl V) n b := by
  let e := ModuleCat.biprodIsoProd (rationalHomology (TopCat.of U) n) (rationalHomology (TopCat.of V) n)
  let s := e.inv (a,b)
  let fst : rationalHomology (TopCat.of U) n ⊞ rationalHomology (TopCat.of V) n ⟶ rationalHomology (TopCat.of U) n := biprod.fst
  let snd : rationalHomology (TopCat.of U) n ⊞ rationalHomology (TopCat.of V) n ⟶ rationalHomology (TopCat.of V) n := biprod.snd
  let inl : rationalHomology (TopCat.of U) n ⟶ rationalHomology (TopCat.of U) n ⊞ rationalHomology (TopCat.of V) n := biprod.inl
  let inr : rationalHomology (TopCat.of V) n ⟶ rationalHomology (TopCat.of U) n ⊞ rationalHomology (TopCat.of V) n := biprod.inr
  have h₁ : fst s = a := by
    change fst (e.inv (a,b)) = a
    rw [←CategoryTheory.comp_apply]
    unfold e fst
    rw [ModuleCat.biprodIsoProd_inv_comp_fst]
    rfl
  have h₂ : snd s = b := by
    change snd (e.inv (a,b)) = b
    rw [←CategoryTheory.comp_apply]
    unfold e snd
    rw [ModuleCat.biprodIsoProd_inv_comp_snd]
    rfl
  have h : inl a + inr b = s := by
    have he := ConcreteCategory.congr_hom (biprod.total (X := rationalHomology (TopCat.of U) n) (Y := rationalHomology (TopCat.of V) n)) s
    change inl (fst s) + inr (snd s) = s at he
    rw [h₁,h₂] at he
    exact he
  change mayerVietorisSecond U V hU hV hc n s = _
  rw [←h,map_add]
  exact congrArg₂ (·+·) (ConcreteCategory.congr_hom (mayerVietorisSecond_inl U V hU hV hc n) a) (ConcreteCategory.congr_hom (mayerVietorisSecond_inr U V hU hV hc n) b)

set_option backward.isDefEq.respectTransparency false in
def disjointCoverCohomologyEquiv (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hc : U∪V = Set.univ) (hd : Disjoint U V) (n : ℕ) :
    rationalCohomology X n ≃ₗ[ℚ] (rationalCohomology (TopCat.of U) n × rationalCohomology (TopCat.of V) n) :=
  (disjointCoverHomologyEquiv U V hU hV hc hd n).dualMap.trans (Module.dualProdDualEquivDual ℚ (rationalHomology (TopCat.of U) n) (rationalHomology (TopCat.of V) n)).symm

set_option backward.isDefEq.respectTransparency false in
theorem disjointCoverCohomologyEquiv_apply (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hc : U∪V = Set.univ) (hd : Disjoint U V) (n : ℕ) (a : rationalCohomology X n) :
    disjointCoverCohomologyEquiv U V hU hV hc hd n a = (rationalCohomologyMap (singularSubspaceIncl U) n a,rationalCohomologyMap (singularSubspaceIncl V) n a) := by
  let e := Module.dualProdDualEquivDual ℚ (rationalHomology (TopCat.of U) n) (rationalHomology (TopCat.of V) n)
  apply e.injective
  change e (e.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  rintro ⟨x,y⟩
  change a ((disjointCoverHomologyEquiv U V hU hV hc hd n) (x,y)) = a (rationalHomologyMap (singularSubspaceIncl U) n x) + a (rationalHomologyMap (singularSubspaceIncl V) n y)
  rw [disjointCoverHomologyEquiv_apply U V hU hV hc hd n x y,map_add]

end Novikov
