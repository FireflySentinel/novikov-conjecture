module

public import Novikov.LBoundarySum
public import Novikov.SurgeryOrthogonalDegree
public import Novikov.SurgeryRelativeStrict
public import Novikov.SurgeryDualSplit
public import Novikov.SurgerySplitCancellation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov

universe u v

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] (d : AdditiveAdjoint C) {n : ℤ}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def relativePairBinarySumStructureDegree {X X' Y Y' : ProjectiveChain (C := C)} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (s : RelativeSymmetricStructure d f n) (t : RelativeSymmetricStructure d g n)
    (hs : gradedTranspose d X (n-1) s.boundaryStructure.leading=s.boundaryStructure.leading)
    (ht : gradedTranspose d X' (n-1) t.boundaryStructure.leading=t.boundaryStructure.leading)
    (hs' : gradedTranspose d Y n s.leading=s.leading)
    (ht' : gradedTranspose d Y' n t.leading=t.leading) : RelativeSymmetricStructure d (binaryChainMap f g) n :=
  relativeSymmetricPairingStructure d
    (pushPairing d (binaryChainInl X X') (n-1) s.boundaryStructure.leading +
      pushPairing d (binaryChainInr X X') (n-1) t.boundaryStructure.leading)
    (by
      have hs0 : pairingBoundary d X (n-1) s.boundaryStructure.leading=0 := s.boundaryStructure.leadingCycle
      have ht0 : pairingBoundary d X' (n-1) t.boundaryStructure.leading=0 := t.boundaryStructure.leadingCycle
      rw [map_add,pushPairing_boundary,pushPairing_boundary,hs0,ht0,map_zero,map_zero,add_zero])
    (by
      rw [map_add,pushPairing_transpose,pushPairing_transpose,hs,ht])
    (pushPairing d (binaryChainInl Y Y') n s.leading + pushPairing d (binaryChainInr Y Y') n t.leading)
    (by
      have hs0 : pairingBoundary d Y n s.leading=pushPairing d f (n-1) s.boundaryStructure.leading := s.leadingBoundary
      have ht0 : pairingBoundary d Y' n t.leading=pushPairing d g (n-1) t.boundaryStructure.leading := t.leadingBoundary
      rw [map_add,pushPairing_boundary,pushPairing_boundary,hs0,ht0,map_add]
      change pushPairing d (binaryChainInl Y Y') (n-1) (pushPairing d f (n-1) s.boundaryStructure.leading) +
        pushPairing d (binaryChainInr Y Y') (n-1) (pushPairing d g (n-1) t.boundaryStructure.leading) = _
      rw [← pushPairing_comp,← pushPairing_comp,← pushPairing_comp,← pushPairing_comp,
        binaryChainMap_inl,binaryChainMap_inr])
    (by rw [map_add,pushPairing_transpose,pushPairing_transpose,hs',ht'])

set_option backward.isDefEq.respectTransparency false in
theorem relativePairBinarySumStructure_mapDegree {X X' Y Y' : ProjectiveChain (C := C)} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (s : RelativeSymmetricStructure d f n) (t : RelativeSymmetricStructure d g n)
    (hs : gradedTranspose d X (n-1) s.boundaryStructure.leading=s.boundaryStructure.leading)
    (ht : gradedTranspose d X' (n-1) t.boundaryStructure.leading=t.boundaryStructure.leading)
    (hs' : gradedTranspose d Y n s.leading=s.leading)
    (ht' : gradedTranspose d Y' n t.leading=t.leading) :
    relativeStructureChainMap d (relativePairBinarySumStructureDegree d s t hs ht hs' ht') =
      (projectiveDualChainMap d n (binaryChainInl Y Y') ≫ relativeStructureChainMap d s ≫ binaryChainConeInl f g) +
      (projectiveDualChainMap d n (binaryChainInr Y Y') ≫ relativeStructureChainMap d t ≫ binaryChainConeInr f g) := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  let a := n-i
  let z := binaryChainMap f g
  let ix := binaryChainInl X X'
  let iy := binaryChainInl Y Y'
  let jx := binaryChainInr X X'
  let jy := binaryChainInr Y Y'
  let l := binaryChainConeInl f g
  let r := binaryChainConeInr f g
  let h : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  let P : GradingIndex (n-1) := ⟨(a,j),by dsimp [a,j]; omega⟩
  let Q : GradingIndex n := ⟨(a,i),by dsimp [a]; omega⟩
  let A := projectiveAdjoint d (z.f a)
  let A₁ := projectiveAdjoint d (iy.f a)
  let A₂ := projectiveAdjoint d (jy.f a)
  let M := projectiveDualObj d ((binaryChain Y Y').X a) ⟶ HomologicalComplex.homotopyCofiber.X z i
  let B₁ : M := A₁ ≫ s.relativeComponent d i ≫ l.f i
  let B₂ : M := A₂ ≫ t.relativeComponent d i ≫ r.f i
  change (orientationSign (a+1) • (A ≫ ((projectiveAdjoint d (ix.f a) ≫ s.boundaryStructure.leading P ≫ ix.f j) +
      (projectiveAdjoint d (jx.f a) ≫ t.boundaryStructure.leading P ≫ jx.f j)))) ≫ inlX z j i h +
    ((A₁ ≫ s.leading Q ≫ iy.f i) + (A₂ ≫ t.leading Q ≫ jy.f i)) ≫ inrX z i = B₁+B₂
  have hl : A ≫ projectiveAdjoint d (ix.f a) = A₁ ≫ projectiveAdjoint d (f.f a) := by
    rw [← projectiveAdjoint_comp,← projectiveAdjoint_comp]
    exact congrArg (projectiveAdjoint d) (congrArg (fun z => HomologicalComplex.Hom.f z a) (binaryChainMap_inl f g))
  have hr : A ≫ projectiveAdjoint d (jx.f a) = A₂ ≫ projectiveAdjoint d (g.f a) := by
    rw [← projectiveAdjoint_comp,← projectiveAdjoint_comp]
    exact congrArg (projectiveAdjoint d) (congrArg (fun z => HomologicalComplex.Hom.f z a) (binaryChainMap_inr f g))
  have hli : inlX f j i h ≫ l.f i = ix.f j ≫ inlX z j i h :=
    chainConeMap_inl _ _ _ h
  have hri : inlX g j i h ≫ r.f i = jx.f j ≫ inlX z j i h :=
    chainConeMap_inl _ _ _ h
  have hlo : inrX f i ≫ l.f i = iy.f i ≫ inrX z i := chainConeMap_inr _ _ _ i
  have hro : inrX g i ≫ r.f i = jy.f i ≫ inrX z i := chainConeMap_inr _ _ _ i
  change _ = A₁ ≫ ((orientationSign (a+1) • (projectiveAdjoint d (f.f a) ≫ s.boundaryStructure.leading P)) ≫
      inlX f j i h + s.leading Q ≫ inrX f i) ≫ l.f i +
    (A₂ ≫ ((orientationSign (a+1) • (projectiveAdjoint d (g.f a) ≫ t.boundaryStructure.leading P)) ≫
      inlX g j i h + t.leading Q ≫ inrX g i) ≫ r.f i)
  simp only [add_comp,Category.assoc,comp_add,smul_add,zsmul_comp,comp_zsmul,hli,hri,hlo,hro]
  rw [← Category.assoc A (projectiveAdjoint d (ix.f a)),hl,
    ← Category.assoc A (projectiveAdjoint d (jx.f a)),hr]
  simp only [Category.assoc]
  abel

set_option backward.isDefEq.respectTransparency false in
def strictRelativePairBinarySumDegree (p q : SymmetricPoincarePair d n)
    (hp : gradedTranspose d p.boundaryChain (n-1) p.relativeStructure.boundaryStructure.leading =
      p.relativeStructure.boundaryStructure.leading)
    (hq : gradedTranspose d q.boundaryChain (n-1) q.relativeStructure.boundaryStructure.leading =
      q.relativeStructure.boundaryStructure.leading)
    (hp₀ : ∀ j, p.relativeStructure.boundaryStructure.higher j=0)
    (hq₀ : ∀ j, q.relativeStructure.boundaryStructure.higher j=0)
    (hp' : gradedTranspose d p.chain n p.relativeStructure.leading=p.relativeStructure.leading)
    (hq' : gradedTranspose d q.chain n q.relativeStructure.leading=q.relativeStructure.leading) :
    SymmetricPoincarePair d n := by
  let f := p.inclusion
  let g := q.inclusion
  let Y := p.chain
  let Z := q.chain
  let s := relativePairBinarySumStructureDegree d p.relativeStructure q.relativeStructure hp hq hp' hq'
  let α := relativeStructureChainMap d s
  let ep : HomotopyEquiv (projectiveDualChain d n Y) (HomologicalComplex.homotopyCofiber f) :=
    ⟨p.relativeForm,p.relativeInverse,p.relativeFormInv,p.relativeInvForm⟩
  let eq : HomotopyEquiv (projectiveDualChain d n Z) (HomologicalComplex.homotopyCofiber g) :=
    ⟨q.relativeForm,q.relativeInverse,q.relativeFormInv,q.relativeInvForm⟩
  have hep : ep.hom=relativeStructureChainMap d p.relativeStructure := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact p.relativeFormula i
  have heq : eq.hom=relativeStructureChainMap d q.relativeStructure := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact q.relativeFormula i
  have hleft : eq.hom ≫ binaryChainConeInr f g = projectiveDualChainMap d n (binaryChainSnd Y Z) ≫ α := by
    have hP : projectiveDualChainMap d n (binaryChainSnd Y Z) ≫ projectiveDualChainMap d n (binaryChainInl Y Z)=0 := by
      rw [← projectiveDualChainMap_comp,binaryChainInl_snd,projectiveDualChainMap_zero]
    have hQ : projectiveDualChainMap d n (binaryChainSnd Y Z) ≫ projectiveDualChainMap d n (binaryChainInr Y Z)=𝟙 _ := by
      rw [← projectiveDualChainMap_comp,binaryChainInr_snd,projectiveDualChainMap_id]
    change _ = projectiveDualChainMap d n (binaryChainSnd Y Z) ≫ relativeStructureChainMap d s
    rw [relativePairBinarySumStructure_mapDegree,comp_add,heq,← Category.assoc (projectiveDualChainMap d n (binaryChainSnd Y Z)),
      ← Category.assoc (projectiveDualChainMap d n (binaryChainSnd Y Z)),hP,hQ,zero_comp,zero_add,Category.id_comp]
  have hright : α ≫ binaryChainConeFst f g = projectiveDualChainMap d n (binaryChainInl Y Z) ≫ ep.hom := by
    change relativeStructureChainMap d s ≫ binaryChainConeFst f g = _
    rw [relativePairBinarySumStructure_mapDegree,add_comp,hep]
    change (projectiveDualChainMap d n (binaryChainInl Y Z) ≫ relativeStructureChainMap d p.relativeStructure ≫
      binaryChainConeInl f g) ≫ binaryChainConeFst f g +
      (projectiveDualChainMap d n (binaryChainInr Y Z) ≫ relativeStructureChainMap d q.relativeStructure ≫
        binaryChainConeInr f g) ≫ binaryChainConeFst f g = _
    simp only [Category.assoc,binaryChainConeInl_fst,binaryChainConeInr_fst,comp_zero,add_zero]
    exact congrArg (projectiveDualChainMap d n (binaryChainInl Y Z) ≫ ·) (Category.comp_id _)
  let w := splitMiddleHomotopyEquiv (dualDegreewiseSplit d (binaryFirstSplitting Y Z) n)
    (binaryChainConeSplitting f g) eq α ep hleft hright
  have hB : s.boundaryStructure = orthogonalSymmetricStructure d p.relativeStructure.boundaryStructure
      q.relativeStructure.boundaryStructure := by
    apply symmetricStructure_eq_of_components d
    · rfl
    · intro j
      exact (orthogonalSymmetricStructure_higher d _ _ hp₀ hq₀ j).symm
  let e₁ : HomotopyEquiv (projectiveDualChain d (n-1) p.boundaryChain) p.boundaryChain :=
    ⟨p.relativeStructure.boundaryStructure.chainMap d,p.boundaryInverse,p.boundaryFormInv,p.boundaryInvForm⟩
  let e₂ : HomotopyEquiv (projectiveDualChain d (n-1) q.boundaryChain) q.boundaryChain :=
    ⟨q.relativeStructure.boundaryStructure.chainMap d,q.boundaryInverse,q.boundaryFormInv,q.boundaryInvForm⟩
  let b := orthogonalSymmetricStructure_equiv d p.relativeStructure.boundaryStructure q.relativeStructure.boundaryStructure
    e₁ e₂ rfl rfl
  have hb : b.hom = s.boundaryStructure.chainMap d :=
    congrArg (fun z : SymmetricStructure d _ (n-1) => z.chainMap d) hB.symm
  let b' := b.copy (Homotopy.ofEq hb)
  exact {
    boundaryChain := binaryChain p.boundaryChain q.boundaryChain
    chain := binaryChain Y Z
    boundaryBounded := binaryProjectiveChain_bounded p.boundaryBounded q.boundaryBounded
    bounded := binaryProjectiveChain_bounded p.bounded q.bounded
    inclusion := binaryChainMap f g
    relativeStructure := s
    boundaryInverse := b'.inv
    boundaryFormInv := b'.homotopyHomInvId
    boundaryInvForm := b'.homotopyInvHomId
    relativeForm := w.hom
    relativeFormula _ := rfl
    relativeInverse := w.inv
    relativeFormInv := w.homotopyHomInvId
    relativeInvForm := w.homotopyInvHomId }

set_option backward.isDefEq.respectTransparency false in
theorem strictRelativePairBinarySum_boundary_structureDegree (p q : SymmetricPoincarePair d n)
    (hp : gradedTranspose d p.boundaryChain (n-1) p.relativeStructure.boundaryStructure.leading =
      p.relativeStructure.boundaryStructure.leading)
    (hq : gradedTranspose d q.boundaryChain (n-1) q.relativeStructure.boundaryStructure.leading =
      q.relativeStructure.boundaryStructure.leading)
    (hp₀ : ∀ j, p.relativeStructure.boundaryStructure.higher j=0)
    (hq₀ : ∀ j, q.relativeStructure.boundaryStructure.higher j=0)
    (hp' : gradedTranspose d p.chain n p.relativeStructure.leading=p.relativeStructure.leading)
    (hq' : gradedTranspose d q.chain n q.relativeStructure.leading=q.relativeStructure.leading) :
    (strictRelativePairBinarySumDegree d p q hp hq hp₀ hq₀ hp' hq').relativeStructure.boundaryStructure =
      orthogonalSymmetricStructure d p.relativeStructure.boundaryStructure q.relativeStructure.boundaryStructure := by
  apply symmetricStructure_eq_of_components d
  · rfl
  · intro j
    exact (orthogonalSymmetricStructure_higher d _ _ hp₀ hq₀ j).symm

end AdditiveAdjoint

end Novikov
