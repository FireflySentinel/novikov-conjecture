module

public import Novikov.CompactMayerVietorisInclusions

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex TopologicalSpace
open scoped Classical Topology

namespace Novikov

universe u

variable {X : TopCat.{u}} [T2Space X]

def ambientRelativeClassIso {K L : Compacts X} (h : K = L) (n : ℕ) :
    relativeCohomology ((K : Set X)ᶜ) n ≅ relativeCohomology ((L : Set X)ᶜ) n :=
  eqToIso (congrArg (fun K' : Compacts X => relativeCohomology ((K' : Set X)ᶜ) n) h)

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma ambientRelativeClassIso_trans {K L J : Compacts X} (h : K = L) (h' : L = J) (n : ℕ)
    (a : relativeCohomology ((K : Set X)ᶜ) n) :
    (ambientRelativeClassIso h' n).hom ((ambientRelativeClassIso h n).hom a) = (ambientRelativeClassIso (h.trans h') n).hom a := by
  subst L
  subst J
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [T2Space X] in
lemma relativeSupportCochainMap_eq {K L : Compacts X} (h : K = L) (hle : K ≤ L) (n : ℕ) :
    HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) (K : Set X) (L : Set X) hle) n =
      (ambientRelativeClassIso h n).hom := by
  subst L
  simp [ambientRelativeClassIso,relativeSupportCochainMap,relativePairComplexMap_id,dualRationalChainMap_id]

def compactSupportClassOf (U : Set X) (hU : IsOpen U) (K : Compacts U) (n : ℕ)
    (a : relativeCohomology ((ambientCompact U K : Set X)ᶜ) n) : compactlySupportedCohomology (TopCat.of U) n :=
  compactRelativeCohomologyMap (X := TopCat.of U) (K : Set U) K.isCompact n ((openCompactCohomologyIso U hU K n).hom a)

set_option backward.isDefEq.respectTransparency false in
lemma compactSupportClassOf_congr (U : Set X) (hU : IsOpen U) {K J : Compacts U} (h : K = J) (n : ℕ)
    (a : relativeCohomology ((ambientCompact U K : Set X)ᶜ) n) :
    compactSupportClassOf U hU J n ((ambientRelativeClassIso (congrArg (ambientCompact U) h) n).hom a) =
      compactSupportClassOf U hU K n a := by
  subst J
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem compactSupportClassOf_surjective (U : Set X) (hU : IsOpen U) (n : ℕ)
    (a : compactlySupportedCohomology (TopCat.of U) n) :
    ∃ (K : Compacts U) (b : relativeCohomology ((ambientCompact U K : Set X)ᶜ) n), compactSupportClassOf U hU K n b = a := by
  obtain ⟨L,hL,x,rfl⟩ := compactlySupportedCohomology_relative_surjective (TopCat.of U) n a
  let K : Compacts U := ⟨L,hL⟩
  obtain ⟨b,hb⟩ := (openCompactCohomologyIso U hU K n).toLinearEquiv.surjective x
  change (openCompactCohomologyIso U hU K n).hom b = x at hb
  exact ⟨K,b,congrArg _ hb⟩

set_option backward.isDefEq.respectTransparency false in
theorem compactCohomologyMVFirst_on_nested (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (n : ℕ) (J : Compacts (U∩V : Set X)) (a : relativeCohomology ((ambientCompact (U∩V : Set X) J : Set X)ᶜ) n) :
    let W := U∩V
    let K := nestedCompact U W Set.inter_subset_left J
    let L := nestedCompact V W Set.inter_subset_right J
    let eK := ambientRelativeClassIso (ambientCompact_nestedCompact U W Set.inter_subset_left J).symm n
    let eL := ambientRelativeClassIso (ambientCompact_nestedCompact V W Set.inter_subset_right J).symm n
    compactCohomologyMVFirst U V hU hV n (compactSupportClassOf W (hU.inter hV) J n a) =
      (compactSupportClassOf U hU K n (eK.hom a),-compactSupportClassOf V hV L n (eL.hom a)) := by
  let W := U∩V
  let K := nestedCompact U W Set.inter_subset_left J
  let L := nestedCompact V W Set.inter_subset_right J
  let i : coverCompacts U V := ⟨K,L⟩
  let S := ambientCompact W J
  let A := coverAmbientLeft U V i
  let B := coverAmbientRight U V i
  let T := intersectCompactSupports U V i.1 i.2
  have eK : A = S := ambientCompact_nestedCompact U W Set.inter_subset_left J
  have eL : B = S := ambientCompact_nestedCompact V W Set.inter_subset_right J
  have eAB : A⊓B=S := by rw [eK,eL,inf_idem]
  have eT : ambientCompact W T = S := (congrFun (coverAmbientMeet_eq U V) i).symm.trans eAB
  have eTJ : T = J := le_antisymm ((ambientCompact_le_iff W T J).mp eT.le) ((ambientCompact_le_iff W J T).mp eT.ge)
  let b := (ambientRelativeClassIso eAB.symm n).hom a
  have hb := compactCohomologyMVFirst_on_relative U V hU hV n i b
  change compactCohomologyMVFirst U V hU hV n
    (compactSupportClassOf W (hU.inter hV) T n ((ambientRelativeClassIso (congrFun (coverAmbientMeet_eq U V) i) n).hom b)) =
      (compactSupportClassOf U hU K n (HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) ((A⊓B : Compacts X) : Set X) (A : Set X) inf_le_left) n b),
        -compactSupportClassOf V hV L n (HomologicalComplex.homologyMap (relativeSupportCochainMap (X := X) ((A⊓B : Compacts X) : Set X) (B : Set X) inf_le_right) n b)) at hb
  rw [relativeSupportCochainMap_eq (eAB.trans eK.symm) inf_le_left n,relativeSupportCochainMap_eq (eAB.trans eL.symm) inf_le_right n] at hb
  dsimp only [b] at hb
  rw [ambientRelativeClassIso_trans,ambientRelativeClassIso_trans,ambientRelativeClassIso_trans] at hb
  have hT := compactSupportClassOf_congr W (hU.inter hV) eTJ.symm n a
  change compactCohomologyMVFirst U V hU hV n
    (compactSupportClassOf W (hU.inter hV) T n
      ((ambientRelativeClassIso (congrArg (ambientCompact W) eTJ.symm) n).hom a)) =
      (compactSupportClassOf U hU K n ((ambientRelativeClassIso (ambientCompact_nestedCompact U W Set.inter_subset_left J).symm n).hom a),
        -compactSupportClassOf V hV L n ((ambientRelativeClassIso (ambientCompact_nestedCompact V W Set.inter_subset_right J).symm n).hom a)) at hb
  rw [hT] at hb
  exact hb

end Novikov
