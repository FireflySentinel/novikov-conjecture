module

public import Novikov.RationalScalarLComparison
public import Novikov.ZeroDifferentialDegreeThree
public import Novikov.ZeroDifferentialDegreeTwo

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits
open scoped Classical TensorProduct

namespace Novikov

open AdditiveAdjoint

set_option backward.isDefEq.respectTransparency false in
private theorem rationalProjectiveL_strictRepresentative {n : ℤ}
    (p : rationalMatrixAdjoint.SymmetricPoincareComplex n) :
    ∃ r : rationalMatrixAdjoint.SymmetricPoincareComplex n,
      rationalMatrixAdjoint.symmetricLClass p=rationalMatrixAdjoint.symmetricLClass r ∧
      (∀ i j, r.chain.d i j=0) ∧
      gradedTranspose rationalMatrixAdjoint r.chain n r.structureData.leading=r.structureData.leading ∧
      ∀ j, r.structureData.higher j=0 := by
  let d := rationalMatrixAdjoint
  let q := d.strictifyPoincareComplex rationalMatrixUniqueHalf p
  have hh := d.strictifyPoincareComplex_higher rationalMatrixUniqueHalf p
  have hT : gradedTranspose d q.chain n q.structureData.leading=q.structureData.leading :=
    d.strictifyPoincareComplex_transpose rationalMatrixUniqueHalf p
  have he : symmetricLClass d p=symmetricLClass d q := d.strictifyPoincareComplex_class rationalMatrixUniqueHalf p
  let H := semisimpleProjectiveDifferentialSplittings q.chain
  have hB : boundedProjectiveChain H.homologyChain := by
    obtain ⟨l,r,h⟩ := q.bounded
    exact ⟨l,r,fun i hi => H.homologyChain_component_isZero i (h i hi)⟩
  let e := H.homologyChainEquiv
  let r := pushPoincareComplex d q e hB
  refine ⟨r,he.trans (symmetricLClass_equivalent d q r (pushPoincareComplex_equivalent d q e hB)),fun _ _ => rfl,?_,?_⟩
  · change gradedTranspose d H.homologyChain n (pushPairing d e.hom n q.structureData.leading) =
      pushPairing d e.hom n q.structureData.leading
    exact (pushPairing_transpose d e.hom n q.structureData.leading).trans (congrArg (pushPairing d e.hom n) hT)
  · intro j
    change pushPairing d e.hom _ (q.structureData.higher j) = 0
    rw [hh,map_zero]

theorem rationalProjectiveL_one_class_zero (p : (singleObjAdjointData ℚ).matrixAdjointData.SymmetricPoincareComplex 1) :
    (singleObjAdjointData ℚ).matrixAdjointData.symmetricLClass p=0 := by
  obtain ⟨r,he,hd,hT,hh⟩ := rationalProjectiveL_strictRepresentative p
  exact he.trans (zeroDifferentialOddLClass_zero rationalMatrixAdjoint r hd hT hh)

theorem rationalProjectiveL_one_subsingleton : Subsingleton (RingProjectiveL ℚ 1) := by
  let d := (singleObjAdjointData ℚ).matrixAdjointData
  have h : AddMonoidHom.id (RingProjectiveL ℚ 1) = 0 :=
    symmetricLClass_hom_ext d (fun p => rationalProjectiveL_one_class_zero p)
  exact ⟨fun x y => (DFunLike.congr_fun h x).trans (DFunLike.congr_fun h y).symm⟩

theorem rationalProjectiveL_three_class_zero (p : (singleObjAdjointData ℚ).matrixAdjointData.SymmetricPoincareComplex 3) :
    (singleObjAdjointData ℚ).matrixAdjointData.symmetricLClass p=0 := by
  obtain ⟨r,he,hd,hT,hh⟩ := rationalProjectiveL_strictRepresentative p
  exact he.trans (zeroDifferentialDegreeThreeLClass_zero rationalMatrixAdjoint r hd hT hh)

theorem rationalProjectiveL_three_subsingleton : Subsingleton (RingProjectiveL ℚ 3) := by
  let d := (singleObjAdjointData ℚ).matrixAdjointData
  have h : AddMonoidHom.id (RingProjectiveL ℚ 3) = 0 :=
    symmetricLClass_hom_ext d (fun p => rationalProjectiveL_three_class_zero p)
  exact ⟨fun x y => (DFunLike.congr_fun h x).trans (DFunLike.congr_fun h y).symm⟩


theorem rationalProjectiveL_four_subsingleton_iff (j k : ℤ) :
    Subsingleton (RingProjectiveL ℚ j) ↔ Subsingleton (RingProjectiveL ℚ (j+4*k)) := by
  have step (a : ℤ) : Subsingleton (RingProjectiveL ℚ (j+4*a)) ↔
      Subsingleton (RingProjectiveL ℚ (j+4*(a+1))) := by
    rw [show j+4*(a+1)=j+4*a+4 by omega]
    exact (projectiveRingLPeriodicity ℚ (j+4*a)).toEquiv.subsingleton_congr
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => exact ih.trans (step _)
  | pred k ih =>
    have ht := step (-(k:ℤ)-1)
    rw [sub_add_cancel] at ht
    exact ih.trans ht.symm

theorem rationalProjectiveL_odd_subsingleton (n : ℤ) (hn : Odd n) : Subsingleton (RingProjectiveL ℚ n) := by
  by_cases h : n % 4 = 1
  · rw [show n=1+4*(n/4) by omega]
    exact (rationalProjectiveL_four_subsingleton_iff 1 (n/4)).mp rationalProjectiveL_one_subsingleton
  · obtain ⟨k,hk⟩ := hn
    rw [show n=3+4*(n/4) by omega]
    exact (rationalProjectiveL_four_subsingleton_iff 3 (n/4)).mp rationalProjectiveL_three_subsingleton

theorem rationalProjectiveL_two_class_zero (p : (singleObjAdjointData ℚ).matrixAdjointData.SymmetricPoincareComplex 2) :
    (singleObjAdjointData ℚ).matrixAdjointData.symmetricLClass p=0 := by
  obtain ⟨r,he,hd,hT,hh⟩ := rationalProjectiveL_strictRepresentative p
  exact he.trans (zeroDifferentialRationalDegreeTwo_class_zero r hd hT hh)

theorem rationalProjectiveL_two_subsingleton : Subsingleton (RingProjectiveL ℚ 2) := by
  let d := (singleObjAdjointData ℚ).matrixAdjointData
  have h : AddMonoidHom.id (RingProjectiveL ℚ 2) = 0 :=
    symmetricLClass_hom_ext d (fun p => rationalProjectiveL_two_class_zero p)
  exact ⟨fun x y => (DFunLike.congr_fun h x).trans (DFunLike.congr_fun h y).symm⟩


theorem rationalProjectiveL_not_four_subsingleton (n : ℤ) (h : ¬ (4 : ℤ) ∣ n) :
    Subsingleton (RingProjectiveL ℚ n) := by
  have hn : n % 4 ≠ 0 := fun e => h (Int.dvd_iff_emod_eq_zero.mpr e)
  by_cases h' : n % 4=2
  · rw [show n=2+4*(n/4) by omega]
    exact (rationalProjectiveL_four_subsingleton_iff 2 (n/4)).mp rationalProjectiveL_two_subsingleton
  · exact rationalProjectiveL_odd_subsingleton n ⟨n/2,by omega⟩

theorem rationalRationalProjectiveL_not_four_subsingleton (n : ℤ) (h : ¬ (4 : ℤ) ∣ n) :
    Subsingleton (rationalProjectiveRingL ℚ n) := by
  let : Subsingleton (RingProjectiveL ℚ n) := rationalProjectiveL_not_four_subsingleton n h
  exact inferInstanceAs (Subsingleton (ℚ ⊗[ℤ] RingProjectiveL ℚ n))

theorem rationalScalarComplexificationL_injective (n : ℤ) :
    Function.Injective (rationalScalarComplexificationL n) := by
  by_cases h : (4:ℤ) ∣ n
  · obtain ⟨k,rfl⟩ := h
    exact rationalScalarComplexificationL_divisible_four_injective k
  · let : Subsingleton (rationalProjectiveRingL ℚ n) := rationalRationalProjectiveL_not_four_subsingleton n h
    exact fun _ _ _ => Subsingleton.elim _ _

end Novikov
