module

public import Novikov.SurgeryGluingPairComparison
public import Novikov.SurgeryRelativeComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {W Y A : ProjectiveChain (C:=C)} (f : gluingBoundary W Y ⟶ A)
  (s : RelativeSymmetricStructure d f 1) (p : SymmetricStructure d W 0) (r : SymmetricStructure d Y 0)
  (H : ProjectiveHomUniqueHalf (C:=C))
  (hs : gradedTranspose d A 1 s.leading=s.leading)
  (hb : s.boundaryStructure.leading=gluingBoundaryPairing d p.leading r.leading)
  (hp : gradedTranspose d W 0 p.leading=p.leading)
  (hr : gradedTranspose d Y 0 r.leading=r.leading)

set_option backward.isDefEq.respectTransparency false in
theorem gluedLefschetz_comparison :
    gluedLefschetz d f s p r H hs hb hp hr≫gluedToOldCofiber f =
      gluingOldLefschetzOnCone d f s - gluingNullCorrection d f s p r hb H := by
  apply HomologicalComplex.Hom.ext
  funext i
  let F := (gluedLefschetz d f s p r H hs hb hp hr).f i≫(gluedToOldCofiber f).f i
  let B := (gluingOldLefschetzOnCone d f s).f i
  let n := (gluingNullCorrection d f s p r hb H).f i
  change F=B-n
  apply (H _ _).injective
  change F+F=(B-n)+(B-n)
  have h : (B-n)+(B-n)=B+B-(n+n) := by abel
  rw [h]
  let j := i-1
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  apply ext_to_X f i j hij
  · rw [sub_comp]
    exact gluedLefschetz_fst_double d f s p r H hs hb hp hr i j hij
  · rw [sub_comp]
    exact gluedLefschetz_snd_double d f s p r H hs hb hp hr i

set_option backward.isDefEq.respectTransparency false in
theorem gluedLefschetz_equiv
    (e : HomotopyEquiv (projectiveDualChain d 1 A) (homotopyCofiber f))
    (he : e.hom=relativeStructureChainMap d s)
    (hY : HomologicalComplex.homotopyEquivalences _ _ (r.chainMap d)) :
    HomologicalComplex.homotopyEquivalences _ _ (gluedLefschetz d f s p r H hs hb hp hr) := by
  have heq : gluedLefschetz d f s p r H hs hb hp hr=gluedLefschetzLift d f s p r hb H := by
    have h := gluedLefschetz_comparison d f s p r H hs hb hp hr
    rw [← (gluedCofiberSplitting f).liftOfNullHomotopy_comp (gluingMidpointSection f H)
      (gluingMidpointSection_projection f H) (gluingQuotientNullHomotopy d f s p r hb)] at h
    apply HomologicalComplex.Hom.ext
    funext i
    have h' := congrArg (fun m => HomologicalComplex.Hom.f m i) h
    have hret := (gluedCofiberSplitting f).inclusion_retract i
    have h₀ := congrArg (fun m => m≫(gluedCofiberSplitting f).retract i) h'
    change (((gluedLefschetz d f s p r H hs hb hp hr).f i)≫(gluedToOldCofiber f).f i)≫
       (gluedCofiberSplitting f).retract i =
       ((gluedLefschetzLift d f s p r hb H).f i≫(gluedToOldCofiber f).f i)≫
       (gluedCofiberSplitting f).retract i at h₀
    rw [Category.assoc,Category.assoc,hret,Category.comp_id,Category.comp_id] at h₀
    exact h₀
  rw [heq]
  exact gluedLefschetzLift_equiv d f s p r hb H e he hY

theorem gluedInterior_bounded (hY : boundedProjectiveChain Y) (hA : boundedProjectiveChain A) :
    boundedProjectiveChain (gluedInterior f) := by
  obtain ⟨l,r,hlr⟩ := hY
  obtain ⟨l',r',hlr'⟩ := hA
  refine ⟨min (l+1) l',max (r+1) r',?_⟩
  intro i hi
  apply isZero_X (gluingArrow f) i
  · apply hlr' i
    rcases hi with hi|hi
    · exact Or.inl (lt_of_lt_of_le hi (min_le_right _ _))
    · exact Or.inr (lt_of_le_of_lt (le_max_right _ _) hi)
  · intro j hj
    have hj' : j+1=i := hj
    apply hlr j
    rcases hi with hi|hi
    · have h := lt_of_lt_of_le hi (min_le_left (l+1) l')
      exact Or.inl (by omega)
    · have h := lt_of_le_of_lt (le_max_left (r+1) r') hi
      exact Or.inr (by omega)

section Pair

variable (P Q : SymmetricPoincareComplex d 0) {A' : ProjectiveChain (C:=C)}
  (f' : gluingBoundary P.chain Q.chain ⟶ A')
  (s' : RelativeSymmetricStructure d f' 1)
  (H' : ProjectiveHomUniqueHalf (C:=C))
  (hs' : gradedTranspose d A' 1 s'.leading=s'.leading)
  (hb' : s'.boundaryStructure.leading=gluingBoundaryPairing d P.structureData.leading Q.structureData.leading)
  (hp' : gradedTranspose d P.chain 0 P.structureData.leading=P.structureData.leading)
  (hr' : gradedTranspose d Q.chain 0 Q.structureData.leading=Q.structureData.leading)
  (hp0 : ∀ k, P.structureData.higher k=0)
  (e : HomotopyEquiv (projectiveDualChain d 1 A') (homotopyCofiber f'))
  (he : e.hom=relativeStructureChainMap d s') (hA : boundedProjectiveChain A')

set_option backward.isDefEq.respectTransparency false in
def gluedPoincarePair : SymmetricPoincarePair d 1 := by
  let S := gluedRelativeStructure d f' H' s' P.structureData Q.structureData hs' hb' hp' hr'
  have hB : S.boundaryStructure = P.structureData :=
    symmetric_structure_eq_strict d P.structureData hp' hp0
  let r : RelativeSymmetricStructure d (gluedBoundaryInclusion f') 1 :=
    { boundaryStructure := P.structureData
      leading := S.leading
      higher := S.higher
      leadingBoundary := by simpa only [← hB] using S.leadingBoundary
      firstBoundary i := by simpa only [← hB] using S.firstBoundary i
      higherBoundary k i := by simpa only [← hB] using S.higherBoundary k i }
  have hY : HomologicalComplex.homotopyEquivalences _ _ (Q.structureData.chainMap d) :=
    ⟨⟨Q.structureData.chainMap d,Q.homotopyInverse,Q.formInv,Q.invForm⟩,rfl⟩
  let h := gluedLefschetz_equiv d f' s' P.structureData Q.structureData H' hs' hb' hp' hr' e he hY
  let E := Classical.choose h
  let eE := Classical.choose_spec h
  exact {
    boundaryChain := P.chain
    chain := gluedInterior f'
    boundaryBounded := P.bounded
    bounded := gluedInterior_bounded f' Q.bounded hA
    inclusion := gluedBoundaryInclusion f'
    relativeStructure := r
    boundaryInverse := P.homotopyInverse
    boundaryFormInv := P.formInv
    boundaryInvForm := P.invForm
    relativeForm := gluedLefschetz d f' s' P.structureData Q.structureData H' hs' hb' hp' hr'
    relativeFormula _ := rfl
    relativeInverse := E.inv
    relativeFormInv := by rw [← eE]; exact E.homotopyHomInvId
    relativeInvForm := by rw [← eE]; exact E.homotopyInvHomId }

@[simp]
theorem gluedPoincarePair_boundary :
    (gluedPoincarePair d P Q f' s' H' hs' hb' hp' hr' hp0 e he hA).boundary d=P := rfl

end Pair

end Novikov.AdditiveAdjoint
