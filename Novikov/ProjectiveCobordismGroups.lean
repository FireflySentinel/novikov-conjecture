module

public import Novikov.ProjectiveEdgeFromPair
public import Novikov.ProjectiveAdVertexIdentity
public import Novikov.ProjectiveCobordismAlgebra
public import Novikov.ProjectiveCobordismExplicitZero
public import Novikov.ProjectiveLComplexPeriodicity
public import Novikov.LZeroCancellation
public import Novikov.LOneCancellation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical Simplicial ZeroObject

namespace Novikov.AdditiveAdjoint

variable {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

def geometricNull {n : ℤ} (P : SymmetricPoincareComplex d n) : Prop :=
  nullCobordant d (n := n+1) (cast (congrArg (SymmetricPoincareComplex d) (by omega : n=n+1-1)) P)

omit [HasZeroObject (Karoubi C)] in
theorem geometricNull_cast {n m : ℤ} (h : n=m) (P : SymmetricPoincareComplex d n) :
    geometricNull d (cast (congrArg (SymmetricPoincareComplex d) h) P) ↔ geometricNull d P := by
  subst m
  rfl

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem castPoincareComplex_equivalent {n m : ℤ} (h : n=m)
    {P Q : SymmetricPoincareComplex d n} (he : P.equivalent d Q) :
    (cast (congrArg (SymmetricPoincareComplex d) h) P).equivalent d
      (cast (congrArg (SymmetricPoincareComplex d) h) Q) := by
  subst m
  exact he

omit [HasZeroObject (Karoubi C)] in
theorem geometricNull_of_equivalent {n : ℤ} {P Q : SymmetricPoincareComplex d n}
    (he : P.equivalent d Q) (hQ : geometricNull d Q) : geometricNull d P :=
  nullCobordant_of_equivalent d _ _ (castPoincareComplex_equivalent d (by omega) he) hQ

omit [HasZeroObject (Karoubi C)] in
theorem geometricNull_of_exactIsomorphism {n : ℤ} {P Q : SymmetricPoincareComplex d n}
    (e : Q.chain ≅ P.chain)
    (he : pushSymmetricStructure d e.hom Q.structureData=P.structureData)
    (hQ : geometricNull d Q) : geometricNull d P := by
  apply geometricNull_of_equivalent d (Q:=Q) _ hQ
  refine ⟨HomotopyEquiv.ofIso e.symm,?_⟩
  change structureHomotopic d (pushSymmetricStructure d e.inv P.structureData) Q.structureData
  rw [← he,← pushSymmetricStructure_comp,e.hom_inv_id,pushSymmetricStructure_id_of_quasi]
  exact structureHomotopic_refl d _

theorem geometricNull_degreeZero (H : ProjectiveHomUniqueHalf (C:=C))
    (P : SymmetricPoincareComplex d 0) (h : symmetricLClass d P=0) :
    geometricNull d P := by
  let Q := StrictZeroComplex.strictify d H P
  have hQ : symmetricLClass d Q.complex=0 := by rw [StrictZeroComplex.strictify_class,h]
  have hN := StrictZeroComplex.actual_nullCobordant_of_symmetricLClass_zero d H Q hQ
  have hEq : P.equivalent d Q.complex := strictifyPoincareComplex_equivalent d H P
  apply geometricNull_of_equivalent d hEq
  exact hN

theorem geometricNull_degreeOne (H : ProjectiveHomUniqueHalf (C:=C))
    (P : SymmetricPoincareComplex d 1) (h : symmetricLClass d P=0) :
    geometricNull d P := by
  let Q := StrictOddComplex.strictify d H P
  have hQ : symmetricLClass d Q.complex=0 := by rw [StrictOddComplex.strictify_class,h]
  have hN := StrictOddComplex.actual_nullCobordant_of_symmetricLClass_zero d H Q hQ
  have hEq : P.equivalent d Q.complex := strictifyPoincareComplex_equivalent d H P
  apply geometricNull_of_equivalent d hEq
  exact hN

omit [HasZeroObject (Karoubi C)] in
theorem geometricNull_evenShiftTo {n m : ℤ} (P : SymmetricPoincareComplex d n)
    (k : ℤ) (hk : Even k) (hm : m=n+2*k) (h : geometricNull d P) :
    geometricNull d (evenShiftPoincareTo d P k hk hm) := by
  subst m
  exact evenShiftPoincare_nullCobordant d P k hk h

omit [HasZeroObject (Karoubi C)] in
theorem geometricNull_oddShiftTo (J : ProjectiveImaginary d) {n m : ℤ}
    (P : SymmetricPoincareComplex d n) (k : ℤ) (hk : Odd k) (hm : m=n+2*k) (h : geometricNull d P) :
    geometricNull d (oddShiftPoincareTo d J P k hk hm) := by
  subst m
  exact oddShiftPoincare_nullCobordant d J P k hk h

omit [HasZeroObject (Karoubi C)] in
theorem geometricNull_of_evenShiftTo {n m : ℤ} (P : SymmetricPoincareComplex d n)
    (k : ℤ) (hk : Even k) (hm : m=n+2*k)
    (h : geometricNull d (evenShiftPoincareTo d P k hk hm)) : geometricNull d P := by
  subst m
  let Q := evenShiftPoincare d P k hk
  let R := evenShiftPoincareTo d Q (-k) (Even.neg hk) (by omega : n=n+2*k+2*(-k))
  have hR : geometricNull d R := geometricNull_evenShiftTo d Q (-k) (Even.neg hk) (by omega) h
  let e : R.chain ≅ P.chain := eqToIso (evenShiftChainCancelEq P.chain k)
  apply geometricNull_of_exactIsomorphism d e _ hR
  exact evenShiftStructure_cancel d P.structureData k hk

omit [HasZeroObject (Karoubi C)] in
theorem geometricNull_of_oddShiftTo (J : ProjectiveImaginary d) {n m : ℤ}
    (P : SymmetricPoincareComplex d n) (k : ℤ) (hk : Odd k) (hm : m=n+2*k)
    (h : geometricNull d (oddShiftPoincareTo d J P k hk hm)) : geometricNull d P := by
  subst m
  let Q := oddShiftPoincare d J P k hk
  let R := oddShiftPoincareTo d J Q (-k) (Odd.neg hk) (by omega : n=n+2*k+2*(-k))
  have hR : geometricNull d R := geometricNull_oddShiftTo d J Q (-k) (Odd.neg hk) (by omega) h
  let e : R.chain ≅ P.chain := eqToIso (evenShiftChainCancelEq P.chain k)
  apply geometricNull_of_exactIsomorphism d e _ hR
  exact oddShiftStructure_cancel d J P.structureData k hk

omit [HasZeroObject (Karoubi C)] in
theorem castProjectiveSymmetricL_zero {n m : ℤ} (h : n=m) :
    cast (congrArg (ProjectiveSymmetricL d) h) 0=0 := by
  subst m
  rfl

theorem geometricNull_of_symmetricLClass_zero (H : ProjectiveHomUniqueHalf (C:=C))
    (J : ProjectiveImaginary d) {n : ℤ} (P : SymmetricPoincareComplex d n)
    (h : symmetricLClass d P=0) : geometricNull d P := by
  let k : ℤ := -(n/2)
  let m : ℤ := n%2
  have hm : m=n+2*k := by dsimp [m,k]; omega
  have hm' : m=0 ∨ m=1 := by dsimp [m]; omega
  have aux (Q : SymmetricPoincareComplex d m) (hQ : symmetricLClass d Q=0) :
      geometricNull d Q := by
    rcases hm' with h0 | h1
    · let Q' := cast (congrArg (SymmetricPoincareComplex d) h0) Q
      have hQ' : symmetricLClass d Q'=0 := by
        have h' := congrArg (cast (congrArg (ProjectiveSymmetricL d) h0)) hQ
        rw [castProjectiveSymmetricL_class d h0 Q,castProjectiveSymmetricL_zero d h0] at h'
        exact h'
      exact (geometricNull_cast d h0 Q).mp (geometricNull_degreeZero d H Q' hQ')
    · let Q' := cast (congrArg (SymmetricPoincareComplex d) h1) Q
      have hQ' : symmetricLClass d Q'=0 := by
        have h' := congrArg (cast (congrArg (ProjectiveSymmetricL d) h1)) hQ
        rw [castProjectiveSymmetricL_class d h1 Q,castProjectiveSymmetricL_zero d h1] at h'
        exact h'
      exact (geometricNull_cast d h1 Q).mp (geometricNull_degreeOne d H Q' hQ')
  rcases Int.even_or_odd k with hk | hk
  · let Q := evenShiftPoincareTo d P k hk hm
    have hQ : symmetricLClass d Q=0 := by
      have he := congrArg (evenShiftLMapTo d n m k hk hm) h
      rw [evenShiftLMapTo_class,map_zero] at he
      exact he
    exact geometricNull_of_evenShiftTo d P k hk hm (aux Q hQ)
  · let Q := oddShiftPoincareTo d J P k hk hm
    have hQ : symmetricLClass d Q=0 := by
      have he := congrArg (oddShiftLMapTo d J n m k hk hm) h
      rw [oddShiftLMapTo_class,map_zero] at he
      exact he
    exact geometricNull_of_oddShiftTo d J P k hk hm (aux Q hQ)

def EdgePairData.ofGeometricNull {k : ℤ}
    (P Q : SymmetricPoincareComplex d (1-k-1))
    (h : geometricNull d (orthogonalPoincareComplex d P (negativeSymmetricComplex d Q))) :
    EdgePairData d P Q := by
  let B := orthogonalPoincareComplex d P (negativeSymmetricComplex d Q)
  let R := Classical.choose h
  have hR := Classical.choose_spec h
  let hdeg : (1-k-1)+1=1-k := by omega
  let T := cast (congrArg (SymmetricPoincarePair d) hdeg) R
  have hT : T.boundary d=B := by
    change (cast (congrArg (SymmetricPoincarePair d) hdeg) R).boundary d=B
    rw [cast_symmetricPair_boundary d R hdeg,hR,cast_cast]
    rfl
  let hSplit := symmetricPoincarePair_splitMono d T
  let U := Classical.choose hSplit
  have hU := Classical.choose_spec hSplit
  have hboundary : U.boundary d = B := hU.1.trans hT
  have hchain : U.boundaryChain=binaryChain P.chain Q.chain :=
    congrArg SymmetricPoincareComplex.chain hboundary
  have hpair : HEq U.relativeStructure.boundaryStructure
      (orthogonalSymmetricStructure d P.structureData (negativeSymmetricStructure d Q.structureData)) :=
    dependentValue_heq (fun X : SymmetricPoincareComplex d (1-k-1) => X.structureData) hboundary
  exact EdgePairData.ofPoincarePair d P Q U hchain hpair hU.2


theorem projectiveAdPath_of_class_eq (H : ProjectiveHomUniqueHalf (C:=C))
    (J : ProjectiveImaginary d) {k : ℤ} (A B : ProjectiveAd d k ⦋0⦌ₛ)
    (h : projectiveAdVertexClass d k A=projectiveAdVertexClass d k B) :
    projectiveAdPathRelation d k A B := by
  let hdeg : -k=1-k-1 := by omega
  let P := cast (congrArg (SymmetricPoincareComplex d) hdeg) (projectiveAdVertexComplex d k A)
  let Q := cast (congrArg (SymmetricPoincareComplex d) hdeg) (projectiveAdVertexComplex d k B)
  have he : symmetricLClass d P=symmetricLClass d Q := by
    change symmetricLClass d (projectiveAdVertexComplex d k A)=symmetricLClass d (projectiveAdVertexComplex d k B) at h
    exact (castProjectiveSymmetricL_class d hdeg _).symm.trans
      ((congrArg (cast (congrArg (ProjectiveSymmetricL d) hdeg)) h).trans (castProjectiveSymmetricL_class d hdeg _))
  have hn : symmetricLClass d (orthogonalPoincareComplex d P (negativeSymmetricComplex d Q))=0 := by
    rw [orthogonalPoincareComplex_class,negativeSymmetricComplex_class,he,add_neg_cancel]
  let R := EdgePairData.ofGeometricNull d P Q (geometricNull_of_symmetricLClass_zero d H J _ hn)
  refine ⟨projectiveAdOfEdgePair d P Q R,?_,?_⟩
  · change (projectiveAdRestriction d (edgeVertex 0) (projectiveAdOfEdgePair d P Q R)).val = A.val
    rw [projectiveAdOfEdgePair_vertex_zero]
    unfold P
    rw [cast_cast]
    exact congrArg Subtype.val (projectiveAdOfVertexComplex_left_inv d k A)
  · change (projectiveAdRestriction d (edgeVertex 1) (projectiveAdOfEdgePair d P Q R)).val = B.val
    rw [projectiveAdOfEdgePair_vertex_one]
    unfold Q
    rw [cast_cast]
    exact congrArg Subtype.val (projectiveAdOfVertexComplex_left_inv d k B)

theorem projectiveAdPath_iff_class_eq (H : ProjectiveHomUniqueHalf (C:=C))
    (J : ProjectiveImaginary d) {k : ℤ} (A B : ProjectiveAd d k ⦋0⦌ₛ) :
    projectiveAdPathRelation d k A B ↔ projectiveAdVertexClass d k A=projectiveAdVertexClass d k B := by
  refine ⟨?_,projectiveAdPath_of_class_eq d H J A B⟩
  rintro ⟨E,hA,hB⟩
  have hA' : projectiveAdRestriction d (edgeVertex 0) E=A := Subtype.ext hA
  have hB' : projectiveAdRestriction d (edgeVertex 1) E=B := Subtype.ext hB
  rw [← hA',← hB']
  exact projectiveAdVertexClass_edge d E

theorem projectiveCobordismPiZeroToL_injective (H : ProjectiveHomUniqueHalf (C:=C))
    (J : ProjectiveImaginary d) (k : ℤ) :
    Function.Injective (projectiveCobordismPiZeroToL d k) := by
  intro x y
  induction x using Quot.ind with
  | mk A =>
    induction y using Quot.ind with
    | mk B =>
      intro h
      exact Quot.sound (projectiveAdPath_of_class_eq d H J A B h)

omit [HasZeroObject (Karoubi C)] in
theorem symmetricLClass_of_isZeroChain {n : ℤ} (P : SymmetricPoincareComplex d n)
    (hZ : IsZero P.chain) : symmetricLClass d P=0 := by
  let X := P.chain
  let f : X ⟶ X := 0
  let s := zeroRelativeSymmetricStructure d f (n+1)
  have hz (i : ℤ) : IsZero (X.X i) := (HomologicalComplex.eval _ _ i).map_isZero hZ
  let T := relativePoincarePairOfNondegenerate d s P.bounded P.bounded
    (zeroRelativeSymmetricNondegenerate d f (n+1) hz hz)
  let Q := cast (congrArg (SymmetricPoincareComplex d) (by omega : (n+1)-1=n)) (T.boundary d)
  have hQ : symmetricLClass d Q=0 := symmetricLClass_regraded_boundary_zero d T
  have he : Q.chain=P.chain :=
    castPoincareComplex_chain d (show (n+1)-1=n by omega) (T.boundary d)
  have hp :
      HEq (quasiOfSymmetric d Q.structureData) (quasiOfSymmetric d P.structureData) := by
    have hq := quasiSymmetric_of_zero_chain d (he.symm ▸ hZ) n (quasiOfSymmetric d Q.structureData)
    have hp := quasiSymmetric_of_zero_chain d hZ n (quasiOfSymmetric d P.structureData)
    rw [hq,hp]
    exact quasiSymmetricZero_heq d he rfl
  exact (symmetricLClass_of_same_pairing d Q P he hp).symm.trans hQ

theorem projectiveCobordismPiZeroToL_zeroAt (k : ℤ) (z : ProjectiveChain (C:=C)) (hz : IsZero z) :
    projectiveCobordismPiZeroToL d k (Quot.mk _ (zeroProjectiveAdAt d z hz k ⦋0⦌ₛ)) = 0 := by
  change symmetricLClass d (projectiveAdVertexComplex d k (zeroProjectiveAdAt d z hz k ⦋0⦌ₛ)) = 0
  apply symmetricLClass_of_isZeroChain
  rw [projectiveAdVertexComplex_chain]
  exact hz

def projectiveCobordismPiZeroEquiv (H : ProjectiveHomUniqueHalf (C:=C))
    (J : ProjectiveImaginary d) (k : ℤ) :
    projectiveCobordismPiZero d k ≃ ProjectiveSymmetricL d (-k) :=
  Equiv.ofBijective (projectiveCobordismPiZeroToL d k)
    ⟨projectiveCobordismPiZeroToL_injective d H J k,projectiveCobordismPiZeroToL_surj d k⟩

end Novikov.AdditiveAdjoint
