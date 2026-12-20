module

public import Novikov.SurgeryOrthogonal
public import Novikov.SurgeryRelativeStrict
public import Novikov.SurgeryDualSplit
public import Novikov.SurgerySplitCancellation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov

universe u v

section Chain

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def binaryChainMap {X X' Y Y' : ChainComplex V ℤ} (f : X ⟶ Y) (g : X' ⟶ Y') :
    binaryChain X X' ⟶ binaryChain Y Y' :=
  binaryChainDesc (f≫binaryChainInl Y Y') (g≫binaryChainInr Y Y')

@[reassoc, simp]
theorem binaryChainMap_inl {X X' Y Y' : ChainComplex V ℤ} (f : X ⟶ Y) (g : X' ⟶ Y') :
    binaryChainInl X X' ≫ binaryChainMap f g = f≫binaryChainInl Y Y' :=
  binaryChainInl_desc _ _

@[reassoc, simp]
theorem binaryChainMap_inr {X X' Y Y' : ChainComplex V ℤ} (f : X ⟶ Y) (g : X' ⟶ Y') :
    binaryChainInr X X' ≫ binaryChainMap f g = g≫binaryChainInr Y Y' :=
  binaryChainInr_desc _ _

@[reassoc, simp]
theorem binaryChainMap_fst {X X' Y Y' : ChainComplex V ℤ} (f : X ⟶ Y) (g : X' ⟶ Y') :
    binaryChainMap f g ≫ binaryChainFst Y Y' = binaryChainFst X X'≫f := by
  simp only [binaryChainMap,binaryChainDesc,add_comp,Category.assoc,binaryChainInl_fst,binaryChainInr_fst,
    comp_zero,add_zero,Category.comp_id]

@[reassoc, simp]
theorem binaryChainMap_snd {X X' Y Y' : ChainComplex V ℤ} (f : X ⟶ Y) (g : X' ⟶ Y') :
    binaryChainMap f g ≫ binaryChainSnd Y Y' = binaryChainSnd X X'≫g := by
  simp only [binaryChainMap,binaryChainDesc,add_comp,Category.assoc,binaryChainInl_snd,binaryChainInr_snd,
    comp_zero,zero_add,Category.comp_id]

theorem binaryChainMap_id (X Y : ChainComplex V ℤ) : binaryChainMap (𝟙 X) (𝟙 Y)=𝟙 _ := by
  unfold binaryChainMap binaryChainDesc
  rw [Category.id_comp,Category.id_comp,binaryChain_total]

theorem binaryChainMap_comp {X X' Y Y' Z Z' : ChainComplex V ℤ}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z) (g' : Y' ⟶ Z') :
    binaryChainMap f f' ≫ binaryChainMap g g' = binaryChainMap (f≫g) (f'≫g') := by
  change (binaryChainFst X X' ≫ f ≫ binaryChainInl Y Y' + binaryChainSnd X X' ≫ f' ≫ binaryChainInr Y Y') ≫
    binaryChainMap g g' = _
  simp only [add_comp,Category.assoc,binaryChainMap_inl,binaryChainMap_inr]
  simp only [binaryChainMap,binaryChainDesc,Category.assoc]

def binaryChainMapHomotopy {X X' Y Y' : ChainComplex V ℤ} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (h : Homotopy f g) (h' : Homotopy f' g') : Homotopy (binaryChainMap f f') (binaryChainMap g g') := by
  unfold binaryChainMap binaryChainDesc
  simpa only [Category.assoc] using (((h.compLeft (binaryChainFst X X')).compRight (binaryChainInl Y Y')).add
    ((h'.compLeft (binaryChainSnd X X')).compRight (binaryChainInr Y Y')))

def binaryChainMapHomotopyEquiv {X X' Y Y' : ChainComplex V ℤ} (e : HomotopyEquiv X Y) (e' : HomotopyEquiv X' Y') :
    HomotopyEquiv (binaryChain X X') (binaryChain Y Y') where
  hom := binaryChainMap e.hom e'.hom
  inv := binaryChainMap e.inv e'.inv
  homotopyHomInvId := by
    rw [binaryChainMap_comp,← binaryChainMap_id X X']
    exact binaryChainMapHomotopy e.homotopyHomInvId e'.homotopyHomInvId
  homotopyInvHomId := by
    rw [binaryChainMap_comp,← binaryChainMap_id Y Y']
    exact binaryChainMapHomotopy e.homotopyInvHomId e'.homotopyInvHomId

def binaryChainConeInr {X X' Y Y' : ChainComplex V ℤ} (f : X ⟶ Y) (g : X' ⟶ Y') :
    HomologicalComplex.homotopyCofiber g ⟶ HomologicalComplex.homotopyCofiber (binaryChainMap f g) :=
  chainConeMap (binaryChainInr X X') (binaryChainInr Y Y') (binaryChainMap_inr f g).symm

def binaryChainConeInl {X X' Y Y' : ChainComplex V ℤ} (f : X ⟶ Y) (g : X' ⟶ Y') :
    HomologicalComplex.homotopyCofiber f ⟶ HomologicalComplex.homotopyCofiber (binaryChainMap f g) :=
  chainConeMap (binaryChainInl X X') (binaryChainInl Y Y') (binaryChainMap_inl f g).symm

def binaryChainConeFst {X X' Y Y' : ChainComplex V ℤ} (f : X ⟶ Y) (g : X' ⟶ Y') :
    HomologicalComplex.homotopyCofiber (binaryChainMap f g) ⟶ HomologicalComplex.homotopyCofiber f :=
  chainConeMap (binaryChainFst X X') (binaryChainFst Y Y') (binaryChainMap_fst f g)

def binaryChainConeSplitting {X X' Y Y' : ChainComplex V ℤ} (f : X ⟶ Y) (g : X' ⟶ Y') :
    DegreewiseSplit (binaryChainConeInr f g) (binaryChainConeFst f g) :=
  coneDegreewiseSplit (binarySecondSplitting X X') (binarySecondSplitting Y Y')
    (binaryChainMap_inr f g).symm (binaryChainMap_fst f g)

set_option backward.isDefEq.respectTransparency false in
@[simp, reassoc]
theorem binaryChainConeInl_fst {X X' Y Y' : ChainComplex V ℤ} (f : X ⟶ Y) (g : X' ⟶ Y') :
    binaryChainConeInl f g ≫ binaryChainConeFst f g = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  change (binaryChainConeInl f g).f i ≫ (binaryChainConeFst f g).f i = 𝟙 _
  have hp : (binaryChainInl X X').f j ≫ (binaryChainFst X X').f j = 𝟙 _ := biprod.inl_fst
  have hq : (binaryChainInl Y Y').f i ≫ (binaryChainFst Y Y').f i = 𝟙 _ := biprod.inl_fst
  apply ext_from_X f j i hij
  · unfold binaryChainConeInl binaryChainConeFst
    rw [chainConeMap_inl_assoc,chainConeMap_inl,← Category.assoc ((binaryChainInl X X').f j),
      hp,Category.id_comp]
    exact (Category.comp_id _).symm
  · unfold binaryChainConeInl binaryChainConeFst
    rw [chainConeMap_inr_assoc,chainConeMap_inr,← Category.assoc ((binaryChainInl Y Y').f i),
      hq,Category.id_comp]
    exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
@[simp, reassoc]
theorem binaryChainConeInr_fst {X X' Y Y' : ChainComplex V ℤ} (f : X ⟶ Y) (g : X' ⟶ Y') :
    binaryChainConeInr f g ≫ binaryChainConeFst f g = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact (binaryChainConeSplitting f g).inclusion_projection i

end Chain

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def relativePairBinarySumStructure {X X' Y Y' : ProjectiveChain (C := C)} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (s : RelativeSymmetricStructure d f 1) (t : RelativeSymmetricStructure d g 1)
    (hs : gradedTranspose d X 0 s.boundaryStructure.leading=s.boundaryStructure.leading)
    (ht : gradedTranspose d X' 0 t.boundaryStructure.leading=t.boundaryStructure.leading)
    (hs' : gradedTranspose d Y 1 s.leading=s.leading)
    (ht' : gradedTranspose d Y' 1 t.leading=t.leading) : RelativeSymmetricStructure d (binaryChainMap f g) 1 :=
  relativeSymmetricPairingStructure d
    (pushPairing d (binaryChainInl X X') 0 s.boundaryStructure.leading +
      pushPairing d (binaryChainInr X X') 0 t.boundaryStructure.leading)
    (by
      change pairingBoundary d _ 0 _ = 0
      have hs0 : pairingBoundary d X 0 s.boundaryStructure.leading=0 := s.boundaryStructure.leadingCycle
      have ht0 : pairingBoundary d X' 0 t.boundaryStructure.leading=0 := t.boundaryStructure.leadingCycle
      rw [map_add,pushPairing_boundary,pushPairing_boundary,hs0,ht0,map_zero,map_zero,add_zero])
    (by
      change gradedTranspose d _ 0 _ = _
      rw [map_add,pushPairing_transpose,pushPairing_transpose,hs,ht])
    (pushPairing d (binaryChainInl Y Y') 1 s.leading + pushPairing d (binaryChainInr Y Y') 1 t.leading)
    (by
      change pairingBoundary d _ 1 _ = pushPairing d (binaryChainMap f g) 0 _
      have hs0 : pairingBoundary d Y 1 s.leading=pushPairing d f 0 s.boundaryStructure.leading := s.leadingBoundary
      have ht0 : pairingBoundary d Y' 1 t.leading=pushPairing d g 0 t.boundaryStructure.leading := t.leadingBoundary
      rw [map_add,pushPairing_boundary,pushPairing_boundary,hs0,ht0,map_add]
      change pushPairing d (binaryChainInl Y Y') 0 (pushPairing d f 0 s.boundaryStructure.leading) +
        pushPairing d (binaryChainInr Y Y') 0 (pushPairing d g 0 t.boundaryStructure.leading) = _
      rw [← pushPairing_comp,← pushPairing_comp,← pushPairing_comp,← pushPairing_comp,
        binaryChainMap_inl,binaryChainMap_inr])
    (by rw [map_add,pushPairing_transpose,pushPairing_transpose,hs',ht'])

set_option backward.isDefEq.respectTransparency false in
theorem relativePairBinarySumStructure_map {X X' Y Y' : ProjectiveChain (C := C)} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (s : RelativeSymmetricStructure d f 1) (t : RelativeSymmetricStructure d g 1)
    (hs : gradedTranspose d X 0 s.boundaryStructure.leading=s.boundaryStructure.leading)
    (ht : gradedTranspose d X' 0 t.boundaryStructure.leading=t.boundaryStructure.leading)
    (hs' : gradedTranspose d Y 1 s.leading=s.leading)
    (ht' : gradedTranspose d Y' 1 t.leading=t.leading) :
    relativeStructureChainMap d (relativePairBinarySumStructure d s t hs ht hs' ht') =
      (projectiveDualChainMap d 1 (binaryChainInl Y Y') ≫ relativeStructureChainMap d s ≫ binaryChainConeInl f g) +
      (projectiveDualChainMap d 1 (binaryChainInr Y Y') ≫ relativeStructureChainMap d t ≫ binaryChainConeInr f g) := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  let a := 1-i
  let z := binaryChainMap f g
  let ix := binaryChainInl X X'
  let iy := binaryChainInl Y Y'
  let jx := binaryChainInr X X'
  let jy := binaryChainInr Y Y'
  let l := binaryChainConeInl f g
  let r := binaryChainConeInr f g
  let h : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  let P : GradingIndex 0 := ⟨(a,j),by dsimp [a,j]; omega⟩
  let Q : GradingIndex 1 := ⟨(a,i),by dsimp [a]; omega⟩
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
def strictRelativePairBinarySum (p q : SymmetricPoincarePair d 1)
    (hp : gradedTranspose d p.boundaryChain 0 p.relativeStructure.boundaryStructure.leading =
      p.relativeStructure.boundaryStructure.leading)
    (hq : gradedTranspose d q.boundaryChain 0 q.relativeStructure.boundaryStructure.leading =
      q.relativeStructure.boundaryStructure.leading)
    (hp₀ : ∀ j, p.relativeStructure.boundaryStructure.higher j=0)
    (hq₀ : ∀ j, q.relativeStructure.boundaryStructure.higher j=0)
    (hp' : gradedTranspose d p.chain 1 p.relativeStructure.leading=p.relativeStructure.leading)
    (hq' : gradedTranspose d q.chain 1 q.relativeStructure.leading=q.relativeStructure.leading) :
    SymmetricPoincarePair d 1 := by
  let f := p.inclusion
  let g := q.inclusion
  let Y := p.chain
  let Z := q.chain
  let s := relativePairBinarySumStructure d p.relativeStructure q.relativeStructure hp hq hp' hq'
  let α := relativeStructureChainMap d s
  let ep : HomotopyEquiv (projectiveDualChain d 1 Y) (HomologicalComplex.homotopyCofiber f) :=
    ⟨p.relativeForm,p.relativeInverse,p.relativeFormInv,p.relativeInvForm⟩
  let eq : HomotopyEquiv (projectiveDualChain d 1 Z) (HomologicalComplex.homotopyCofiber g) :=
    ⟨q.relativeForm,q.relativeInverse,q.relativeFormInv,q.relativeInvForm⟩
  have hep : ep.hom=relativeStructureChainMap d p.relativeStructure := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact p.relativeFormula i
  have heq : eq.hom=relativeStructureChainMap d q.relativeStructure := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact q.relativeFormula i
  have hleft : eq.hom ≫ binaryChainConeInr f g = projectiveDualChainMap d 1 (binaryChainSnd Y Z) ≫ α := by
    have hP : projectiveDualChainMap d 1 (binaryChainSnd Y Z) ≫ projectiveDualChainMap d 1 (binaryChainInl Y Z)=0 := by
      rw [← projectiveDualChainMap_comp,binaryChainInl_snd,projectiveDualChainMap_zero]
    have hQ : projectiveDualChainMap d 1 (binaryChainSnd Y Z) ≫ projectiveDualChainMap d 1 (binaryChainInr Y Z)=𝟙 _ := by
      rw [← projectiveDualChainMap_comp,binaryChainInr_snd,projectiveDualChainMap_id]
    change _ = projectiveDualChainMap d 1 (binaryChainSnd Y Z) ≫ relativeStructureChainMap d s
    rw [relativePairBinarySumStructure_map,comp_add,heq,← Category.assoc (projectiveDualChainMap d 1 (binaryChainSnd Y Z)),
      ← Category.assoc (projectiveDualChainMap d 1 (binaryChainSnd Y Z)),hP,hQ,zero_comp,zero_add,Category.id_comp]
  have hright : α ≫ binaryChainConeFst f g = projectiveDualChainMap d 1 (binaryChainInl Y Z) ≫ ep.hom := by
    change relativeStructureChainMap d s ≫ binaryChainConeFst f g = _
    rw [relativePairBinarySumStructure_map,add_comp,hep]
    change (projectiveDualChainMap d 1 (binaryChainInl Y Z) ≫ relativeStructureChainMap d p.relativeStructure ≫
      binaryChainConeInl f g) ≫ binaryChainConeFst f g +
      (projectiveDualChainMap d 1 (binaryChainInr Y Z) ≫ relativeStructureChainMap d q.relativeStructure ≫
        binaryChainConeInr f g) ≫ binaryChainConeFst f g = _
    simp only [Category.assoc,binaryChainConeInl_fst,binaryChainConeInr_fst,comp_zero,add_zero]
    exact congrArg (projectiveDualChainMap d 1 (binaryChainInl Y Z) ≫ ·) (Category.comp_id _)
  let w := splitMiddleHomotopyEquiv (dualDegreewiseSplit d (binaryFirstSplitting Y Z) 1)
    (binaryChainConeSplitting f g) eq α ep hleft hright
  have hB : s.boundaryStructure = zeroOrthogonalStructure d p.relativeStructure.boundaryStructure
      q.relativeStructure.boundaryStructure := by
    apply symmetricStructure_eq_of_components d
    · rfl
    · intro j
      exact (zeroOrthogonalStructure_higher d _ _ hp₀ hq₀ j).symm
  let e₁ : HomotopyEquiv (projectiveDualChain d 0 p.boundaryChain) p.boundaryChain :=
    ⟨p.relativeStructure.boundaryStructure.chainMap d,p.boundaryInverse,p.boundaryFormInv,p.boundaryInvForm⟩
  let e₂ : HomotopyEquiv (projectiveDualChain d 0 q.boundaryChain) q.boundaryChain :=
    ⟨q.relativeStructure.boundaryStructure.chainMap d,q.boundaryInverse,q.boundaryFormInv,q.boundaryInvForm⟩
  let b := zeroOrthogonalStructure_equiv d p.relativeStructure.boundaryStructure q.relativeStructure.boundaryStructure
    e₁ e₂ rfl rfl
  have hb : b.hom = s.boundaryStructure.chainMap d :=
    congrArg (fun z : SymmetricStructure d _ 0 => z.chainMap d) hB.symm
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
theorem strictRelativePairBinarySum_boundary_structure (p q : SymmetricPoincarePair d 1)
    (hp : gradedTranspose d p.boundaryChain 0 p.relativeStructure.boundaryStructure.leading =
      p.relativeStructure.boundaryStructure.leading)
    (hq : gradedTranspose d q.boundaryChain 0 q.relativeStructure.boundaryStructure.leading =
      q.relativeStructure.boundaryStructure.leading)
    (hp₀ : ∀ j, p.relativeStructure.boundaryStructure.higher j=0)
    (hq₀ : ∀ j, q.relativeStructure.boundaryStructure.higher j=0)
    (hp' : gradedTranspose d p.chain 1 p.relativeStructure.leading=p.relativeStructure.leading)
    (hq' : gradedTranspose d q.chain 1 q.relativeStructure.leading=q.relativeStructure.leading) :
    (strictRelativePairBinarySum d p q hp hq hp₀ hq₀ hp' hq').relativeStructure.boundaryStructure =
      zeroOrthogonalStructure d p.relativeStructure.boundaryStructure q.relativeStructure.boundaryStructure := by
  apply symmetricStructure_eq_of_components d
  · rfl
  · intro j
    exact (zeroOrthogonalStructure_higher d _ _ hp₀ hq₀ j).symm

end AdditiveAdjoint

end Novikov
