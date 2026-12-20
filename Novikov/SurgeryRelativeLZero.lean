module

public import Novikov.SurgeryRelativeDefectIso
public import Novikov.SurgeryRelativeStrict
public import Novikov.LZeroInteriorCompression

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped ZeroObject Matrix

namespace Novikov.AdditiveAdjoint

universe u v

section Surgery

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (p : SymmetricPoincarePair d 1)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {t : ℤ} (ht : 1 < t) (hTop : ∀ j, t < j → IsZero (p.chain.X j))
  (hX : ∀ j : ℤ, j ≠ 0 → IsZero (p.boundaryChain.X j))
  (hs : gradedTranspose d p.chain 1 p.relativeStructure.leading=p.relativeStructure.leading)
  (hb : gradedTranspose d p.boundaryChain 0 p.relativeStructure.boundaryStructure.leading=
    p.relativeStructure.boundaryStructure.leading)
  (hh : ∀ k, p.relativeStructure.boundaryStructure.higher k=0)

include hh in
set_option backward.isDefEq.respectTransparency false in
theorem relativeSurgeryNewLefschetz_equivalence :
    HomologicalComplex.homotopyEquivalences _ _ (relativeSurgeryNewLefschetz d p ht hTop hX hs hb) := by
  let old := relativeSurgeryDefectOldSplitting d p ht hTop hX hs hb hh
  let new := relativeSurgeryDefectNewSplitting d p ht hTop hX hs hb
  let low := relativeSurgeryLowSplitting d p ht hTop hX hs hb
  let e := relativeSurgeryOldDefectEquiv d p ht hTop hX
  have : IsIso (e.hom≫old.left≫new.right) := relativeSurgeryHighMap_isIso d p ht hTop hX hs hb hh
  have : IsIso (low.left≫new.left≫old.right) := relativeSurgeryLowMap_isIso d p ht hTop hX hs hb hh
  have h := splitChainCancellation old new e low.left
  have hc := Classical.choice ((chainCone_contractible_iff low.left).mpr h)
  let q := Classical.choose (coneSplitMonoQuotientMap_equiv low)
  exact (chainCone_contractible_iff _).mp ⟨homotopyContractibleOfEquiv q.symm hc⟩

set_option backward.isDefEq.respectTransparency false in
def relativeSurgeryPoincarePair : SymmetricPoincarePair d 1 := by
  let q := relativeSurgeryStructure d p ht hTop hX hs hb
  have eB : q.boundaryStructure=p.relativeStructure.boundaryStructure :=
    symmetric_structure_eq_strict d _ hb hh
  let r : RelativeSymmetricStructure d (relativeSurgeryInclusion d p ht hTop hX) 1 :=
    { boundaryStructure := p.relativeStructure.boundaryStructure
      leading := q.leading
      higher := q.higher
      leadingBoundary := by simpa only [← eB] using q.leadingBoundary
      firstBoundary i := by simpa only [← eB] using q.firstBoundary i
      higherBoundary k i := by simpa only [← eB] using q.higherBoundary k i }
  let h := relativeSurgeryNewLefschetz_equivalence d p ht hTop hX hs hb hh
  let e := Classical.choose h
  have he := Classical.choose_spec h
  exact
    { boundaryChain := p.boundaryChain
      chain := relativeSurgeryInterior d p ht hTop hX
      boundaryBounded := p.boundaryBounded
      bounded := relativeSurgeryInterior_bounded d p ht hTop hX
      inclusion := relativeSurgeryInclusion d p ht hTop hX
      relativeStructure := r
      boundaryInverse := p.boundaryInverse
      boundaryFormInv := p.boundaryFormInv
      boundaryInvForm := p.boundaryInvForm
      relativeForm := relativeSurgeryNewLefschetz d p ht hTop hX hs hb
      relativeFormula := fun _ => rfl
      relativeInverse := e.inv
      relativeFormInv := by rw [← he]; exact e.homotopyHomInvId
      relativeInvForm := by rw [← he]; exact e.homotopyInvHomId }

@[simp]
theorem relativeSurgeryPoincarePair_boundary :
    (relativeSurgeryPoincarePair d p ht hTop hX hs hb hh).boundary d=p.boundary d := rfl

end Surgery

section Descend

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (H : ProjectiveHomUniqueHalf (C:=C))

include H in
theorem relativePoincarePair_compress_above_one (n : ℕ) (p : SymmetricPoincarePair d 1)
    (hY : ∀ j : ℤ, (n:ℤ)+1 < j → IsZero (p.chain.X j))
    (hX : ∀ j : ℤ, j ≠ 0 → IsZero (p.boundaryChain.X j))
    (hb : gradedTranspose d p.boundaryChain 0 p.relativeStructure.boundaryStructure.leading=
      p.relativeStructure.boundaryStructure.leading)
    (hh : ∀ k, p.relativeStructure.boundaryStructure.higher k=0) :
    ∃ q : SymmetricPoincarePair d 1, q.boundary d=p.boundary d ∧
      ∀ i : ℤ, 1 < i → IsZero (q.chain.X i) := by
  induction n generalizing p with
  | zero => exact ⟨p,rfl,fun i hi => hY i (by omega)⟩
  | succ n ih =>
    let s := strictRelativePoincarePair d H p hb hh
    let t : ℤ := (n:ℤ)+2
    have ht : 1 < t := by dsimp [t]; omega
    have hTop (i : ℤ) (hi : t < i) : IsZero (s.chain.X i) := hY i (by dsimp [t] at hi; omega)
    have hs : gradedTranspose d s.chain 1 s.relativeStructure.leading=s.relativeStructure.leading :=
      averagedRelativeLeading_transpose d H p.relativeStructure
    let r := relativeSurgeryPoincarePair d s ht hTop hX hs hb hh
    have hr := relativeSurgeryPoincarePair_boundary d s ht hTop hX hs hb hh
    have hrY (i : ℤ) (hi : (n:ℤ)+1 < i) : IsZero (r.chain.X i) :=
      relativeSurgeryInterior_isZero d s ht hTop hX (show t ≤ i by dsimp [t]; omega)
    obtain ⟨q,hq,hqY⟩ := ih r hrY hX hb hh
    exact ⟨q,hq.trans (hr.trans (strictRelativePoincarePair_boundary d H p hb hh)),hqY⟩

end Descend

section WittZero

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]

set_option backward.isDefEq.respectTransparency false in
theorem witt_zero_of_actual_nullCobordism {ι : Type} [Fintype ι] (a : HermitianFormData R ι)
    (h : nullCobordant (singleObjAdjointData R).matrixAdjointData (n:=1) (hermitianPoincareComplex a)) :
    Witt.ofData a=0 := by
  let d := (singleObjAdjointData R).matrixAdjointData
  obtain ⟨p,hp⟩ := h
  have hX : p.boundaryChain=zeroDegreeChain (hermitianProjective a) :=
    congrArg (fun x : d.SymmetricPoincareComplex 0 => x.chain) hp
  have hb : gradedTranspose d p.boundaryChain 0 p.relativeStructure.boundaryStructure.leading =
      p.relativeStructure.boundaryStructure.leading := by
    change gradedTranspose d (p.boundary d).chain 0 (p.boundary d).structureData.leading =
      (p.boundary d).structureData.leading
    rw [hp]
    apply degreeZeroPairing_transpose d
    apply Karoubi.hom_ext
    change matrixAsMorphism a.inverseᴴ = matrixAsMorphism a.inverse
    rw [a.inverse_selfAdjoint]
  have hh (k : ℕ) : p.relativeStructure.boundaryStructure.higher k=0 := by
    change (p.boundary d).structureData.higher k=0
    rw [hp]
    rfl
  obtain ⟨l,r,hr⟩ := p.bounded
  let n := r.toNat
  have hY (j : ℤ) (hj : (n:ℤ)+1 < j) : IsZero (p.chain.X j) := by
    have hle : r ≤ (n:ℤ) := by dsimp [n]; omega
    exact hr j (Or.inr (by omega))
  obtain ⟨q,hq,hqY⟩ := relativePoincarePair_compress_above_one d (middleRealUniqueHalf (R:=R))
    n p hY (by
      intro j hj
      rw [hX]
      exact zeroDegreeChain_isZero (hermitianProjective a) hj) hb hh
  exact witt_zero_of_pair_above_one a q (hq.trans hp) hqY

end WittZero

end Novikov.AdditiveAdjoint
