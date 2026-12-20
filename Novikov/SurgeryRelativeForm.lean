module

public import Novikov.SurgeryRelativeRetract
public import Novikov.SurgeryTopPairing
public import Novikov.SurgeryForm

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (p : SymmetricPoincarePair d 1)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {t : ℤ} (ht : 1 < t) (hTop : ∀ j, t < j → IsZero (p.chain.X j))
  (hX : ∀ j : ℤ, j ≠ 0 → IsZero (p.boundaryChain.X j))

set_option backward.isDefEq.respectTransparency false in
theorem relativeTopInteriorMap_f (j : ℤ) :
    (relativeTopInteriorMap d p ht hTop hX).f j =
      projectiveAdjoint d ((chainTopProjection p.chain t hTop).f (1-j)) ≫
        p.relativeStructure.leading ⟨(1-j,j),by dsimp; omega⟩ := by
  change (projectiveAdjoint d ((chainTopProjection p.chain t hTop).f (1-j)) ≫
    p.relativeForm.f j) ≫ sndX p.inclusion j = _
  rw [Category.assoc,p.relativeFormula,relativeComponent_snd]

def relativeSurgerySeed (j : ℤ) (g : (chainConcentrated (p.chain.X t) t).X (1-j) ⟶ p.chain.X (1-j)) :
    projectiveDualObj d ((relativeSurgeryCompareChain d p ht hTop hX).X (1-j)) ⟶
      (relativeSurgeryCompareChain d p ht hTop hX).X (j+1) :=
  let a := relativeTopInteriorMap d p ht hTop hX
  orientationSign (1-j) • (projectiveAdjoint d (inrX a (1-j)) ≫
    projectiveAdjoint d g ≫ inlX a j (j+1) rfl)

set_option backward.isDefEq.respectTransparency false in
theorem relativeSurgerySeed_d (j : ℤ) (g : (chainConcentrated (p.chain.X t) t).X (1-j) ⟶ p.chain.X (1-j))
    (hg : (chainTopProjection p.chain t hTop).f (1-j) ≫ g = 𝟙 _) :
    let a := relativeTopInteriorMap d p ht hTop hX
    orientationSign (1-j) • (relativeSurgerySeed d p ht hTop hX j g ≫ (homotopyCofiber a).d (j+1) j) =
      pushPairing d (inr a) 1 p.relativeStructure.leading ⟨(1-j,j),by dsimp; omega⟩ := by
  let a := relativeTopInteriorMap d p ht hTop hX
  let l : (relativeTopDual d p t).X j ⟶ (homotopyCofiber a).X (j+1) := inlX a j (j+1) rfl
  let k := j-1
  have hjk : (ComplexShape.down ℤ).Rel j k := by change j-1+1=j; omega
  have hr : l ≫ (homotopyCofiber a).d (j+1) j = a.f j ≫ inrX a j := by
    change inlX a j (j+1) rfl ≫ HomologicalComplex.homotopyCofiber.d a (j+1) j = _
    rw [inlX_d a (j+1) j k rfl hjk,dualAllDifferentialsZero d (fun _ _ => rfl),
      zero_comp,neg_zero,zero_add]
  change orientationSign (1-j) • ((orientationSign (1-j) •
    (projectiveAdjoint d (inrX a (1-j)) ≫ projectiveAdjoint d g ≫ l)) ≫
      (homotopyCofiber a).d (j+1) j) =
      projectiveAdjoint d (inrX a (1-j)) ≫ p.relativeStructure.leading ⟨(1-j,j),by dsimp; omega⟩ ≫ inrX a j
  rw [zsmul_comp,smul_smul,orientationSign_sq,one_smul,Category.assoc,Category.assoc,hr]
  have hga : projectiveAdjoint d g ≫ a.f j =
      p.relativeStructure.leading ⟨(1-j,j),by dsimp; omega⟩ := by
    change projectiveAdjoint d g ≫ (relativeTopInteriorMap d p ht hTop hX).f j = _
    rw [relativeTopInteriorMap_f d p ht hTop hX j, ← Category.assoc,
      ← projectiveAdjoint_comp,hg,projectiveAdjoint_id,Category.id_comp]
  rw [← Category.assoc (projectiveAdjoint d g), hga]

def relativeSurgeryCorrection :
    GradedPairing d (relativeSurgeryCompareChain d p ht hTop hX) 2 :=
  symmetrizePairing d (sparsePairing d _ (show 1-(1-t)+(1-t+1)=2 by omega)
    (relativeSurgerySeed d p ht hTop hX (1-t)
      (chainTopSection p.chain (show 1-(1-t)=t by omega))))

abbrev pairingBoundaryTwo (Y : ProjectiveChain (C:=C)) :
    GradedPairing d Y 2 →+ GradedPairing d Y 1 := pairingBoundary d Y 2

def relativeSurgeryCorrectedPairing :
    GradedPairing d (relativeSurgeryCompareChain d p ht hTop hX) 1 :=
  pushPairing d (inr (relativeTopInteriorMap d p ht hTop hX)) 1 p.relativeStructure.leading -
    pairingBoundaryTwo d _ (relativeSurgeryCorrection d p ht hTop hX)

set_option backward.isDefEq.respectTransparency false in
theorem relativeSurgeryCorrectedPairing_support
    (hs : gradedTranspose d p.chain 1 p.relativeStructure.leading=p.relativeStructure.leading)
    (q : GradingIndex 1) (hq : q.val.1=t ∨ q.val.2=t) :
    relativeSurgeryCorrectedPairing d p ht hTop hX q=0 := by
  let a := relativeTopInteriorMap d p ht hTop hX
  let g := chainTopSection p.chain (show 1-(1-t)=t by omega)
  let b := pushPairing d (inr a) 1 p.relativeStructure.leading
  have hg : (chainTopProjection p.chain t hTop).f (1-(1-t)) ≫ g = 𝟙 _ :=
    chainTopProjection_section p.chain hTop _
  have hb : gradedTranspose d (homotopyCofiber a) 1 b=b := by
    dsimp only [b]
    rw [pushPairing_transpose,hs]
  have hf := (relativeSurgerySeed_d d p ht hTop hX (1-t) g hg).symm
  have htop := topPairingCorrection_support d
    (n:=2) (t:=1-(1-t)) (j:=1-t) (k:=1-t+1)
    (by omega) rfl (by omega) b hb (relativeSurgerySeed d p ht hTop hX (1-t) g) hf q
  exact htop (by rwa [show 1-(1-t)=t by omega])

def relativeSurgeryPairing :
    GradedPairing d (relativeSurgeryInterior d p ht hTop hX) 1 :=
  gradedPullPairing d (relativeSurgeryGradedRetract d p ht hTop hX) 1
    (relativeSurgeryCorrectedPairing d p ht hTop hX)

theorem relativeSurgeryPairing_push
    (hs : gradedTranspose d p.chain 1 p.relativeStructure.leading=p.relativeStructure.leading) :
    pushPairing d (relativeSurgeryCompare d p ht hTop hX) 1 (relativeSurgeryPairing d p ht hTop hX) =
      relativeSurgeryCorrectedPairing d p ht hTop hX :=
  relativeSurgeryPairing_restrict d p ht hTop hX 1 _
    (relativeSurgeryCorrectedPairing_support d p ht hTop hX hs)

theorem relativeSurgeryCorrectedPairing_symmetric
    (hs : gradedTranspose d p.chain 1 p.relativeStructure.leading=p.relativeStructure.leading) :
    gradedTranspose d _ 1 (relativeSurgeryCorrectedPairing d p ht hTop hX) =
      relativeSurgeryCorrectedPairing d p ht hTop hX := by
  unfold relativeSurgeryCorrectedPairing relativeSurgeryCorrection
  apply correctedPairing_symmetric d (n:=2)
  change gradedTranspose d _ 1 (pushPairing d _ 1 p.relativeStructure.leading) = _
  rw [pushPairing_transpose,hs]

theorem relativeSurgeryPairing_symmetric
    (hs : gradedTranspose d p.chain 1 p.relativeStructure.leading=p.relativeStructure.leading) :
    gradedTranspose d _ 1 (relativeSurgeryPairing d p ht hTop hX) = relativeSurgeryPairing d p ht hTop hX :=
  gradedPullPairing_symmetric d (relativeSurgeryCompare d p ht hTop hX) _
    (relativeSurgeryCompare_retract d p ht hTop hX) 1 _
    (relativeSurgeryPairing_push d p ht hTop hX hs)
    (relativeSurgeryCorrectedPairing_symmetric d p ht hTop hX hs)

theorem relativeSurgeryCorrectedPairing_boundary :
    pairingBoundary d _ 1 (relativeSurgeryCorrectedPairing d p ht hTop hX) =
      pushPairing d (p.inclusion≫inr (relativeTopInteriorMap d p ht hTop hX))
        0 p.relativeStructure.boundaryStructure.leading := by
  unfold relativeSurgeryCorrectedPairing pairingBoundaryTwo
  have hz : pairingBoundary d _ 1 (pairingBoundary d _ 2 (relativeSurgeryCorrection d p ht hTop hX)) = 0 :=
    pairingBoundary_sq d _ 2 _
  rw [map_sub,hz,sub_zero,pushPairing_boundary d _ 1,
    p.relativeStructure.leadingBoundary,pushPairing_comp]
  rfl

theorem relativeSurgeryPairing_boundary
    (hs : gradedTranspose d p.chain 1 p.relativeStructure.leading=p.relativeStructure.leading) :
    pairingBoundary d _ 1 (relativeSurgeryPairing d p ht hTop hX) =
      pushPairing d (relativeSurgeryInclusion d p ht hTop hX) 0 p.relativeStructure.boundaryStructure.leading := by
  let h := relativeSurgeryCompare d p ht hTop hX
  apply pushPairing_injective_of_gradedRetract d h _
    (relativeSurgeryCompare_retract d p ht hTop hX) 0
  change pushPairing d h (1-1) (pairingBoundary d _ 1 (relativeSurgeryPairing d p ht hTop hX)) = _
  rw [← pushPairing_boundary d h 1,relativeSurgeryPairing_push d p ht hTop hX hs,
    ← pushPairing_comp,relativeSurgeryInclusion_compare,relativeSurgeryCorrectedPairing_boundary]

def relativeSurgeryStructure
    (hs : gradedTranspose d p.chain 1 p.relativeStructure.leading=p.relativeStructure.leading)
    (hb : gradedTranspose d p.boundaryChain 0 p.relativeStructure.boundaryStructure.leading=
      p.relativeStructure.boundaryStructure.leading) :
    RelativeSymmetricStructure d (relativeSurgeryInclusion d p ht hTop hX) 1 :=
  relativeSymmetricPairingStructure d _ p.relativeStructure.boundaryStructure.leadingCycle hb
    (relativeSurgeryPairing d p ht hTop hX) (relativeSurgeryPairing_boundary d p ht hTop hX hs)
    (relativeSurgeryPairing_symmetric d p ht hTop hX hs)

end Novikov.AdditiveAdjoint
