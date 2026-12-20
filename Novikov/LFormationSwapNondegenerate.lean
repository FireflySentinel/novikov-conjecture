module

public import Novikov.LFormationSwapCone

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def formationSwapConeProjectionEquiv {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    HomotopyEquiv (homotopyCofiber (formationSwapBoundaryMap d f b)) (degreeShiftUp (zeroDegreeChain Q)) := by
  let e := coneSplitEpiKernelEquiv (formationSwapDegreewiseSplit d f b)
  let L := formationSwapConeProjection d f b
  let h : Homotopy ((e.inv≫e.hom)≫L) (𝟙 _≫L) := e.homotopyInvHomId.compRight L
  have h₁ : (e.inv≫e.hom)≫L=e.inv := by
    rw [Category.assoc,formationSwapConeProjection_inverse d f b,Category.comp_id]
  have h₂ : 𝟙 _≫L=L := Category.id_comp _
  let h' : Homotopy e.inv L := (Homotopy.ofEq h₁.symm).trans (h.trans (Homotopy.ofEq h₂))
  exact e.symm.copy h'

theorem formationSwapConeProjectionEquiv_hom {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    (formationSwapConeProjectionEquiv d f b).hom=formationSwapConeProjection d f b := rfl

set_option backward.isDefEq.respectTransparency false in
def formationConcentratedDualIso (Q : Karoubi C) :
    projectiveDualChain d 2 (chainConcentrated (projectiveDualObj d Q) 1) ≅ degreeShiftUp (zeroDegreeChain Q) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => if h : i=1 then
      eqToIso (by subst i; change projectiveDualObj d (projectiveDualObj d Q)=Q; exact projectiveDualObj_dual d Q)
      else (projectiveDualObj_isZero d (chainConcentrated_isZero (projectiveDualObj d Q)
        (show 2-i≠1 by omega))).iso (zeroDegreeChain_isZero Q (show i-1≠0 by omega)))
    (by
      intro i j _
      have hz : ∀ i j, (projectiveDualChain d 2 (chainConcentrated (projectiveDualObj d Q) 1)).d i j=0 :=
        dualAllDifferentialsZero d (fun _ _ => rfl) 2
      rw [hz]
      change _≫(- (0 : _ ⟶ _))=0≫_
      rw [neg_zero,comp_zero,zero_comp])

theorem formationConcentratedDualIso_one (Q : Karoubi C) :
    (formationConcentratedDualIso d Q).hom.f 1=eqToHom (projectiveDualObj_dual d Q) := rfl

set_option backward.isDefEq.respectTransparency false in
def formationSwapRelativeEquivalence {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (hi : formationInclusion d f b≫formationProjection d f b=0)
    (hi' : formationInclusion d b (formationSwappedPairing d f)≫
      formationProjection d b (formationSwappedPairing d f)=0)
    (s : Q ⟶ P⊞projectiveDualObj d P) (k : (P⊞projectiveDualObj d P)⟶projectiveDualObj d Q)
    (hs : s≫formationSwapRow d f b=𝟙 _) (hk : formationSwapColumn d f b≫k=𝟙 _)
    (hI : formationSwapColumn d f b≫formationSwapRow d f b=0)
    (hsk : formationSwapRow d f b≫s+k≫formationSwapColumn d f b=𝟙 _) :
    HomotopyEquiv (projectiveDualChain d 2 (formationSwapMiddle d f b))
      (homotopyCofiber (formationSwapBoundaryMap d f b)) := by
  let Y := formationSwapMiddle d f b
  let g := formationSwapBoundaryMap d f b
  let R := relativeStructureChainMap d (formationSwapRelativeStructure d f b hi hi')
  let L := formationSwapConeProjectionEquiv d f b
  have hs' : s≫Y.d 1 0=𝟙 _ := by change s≫(formationChain (formationSwapRow d f b)).d 1 0=_; rw [formationChain_d]; exact hs
  have hI' : formationSwapColumn d f b≫Y.d 1 0=0 := by
    change formationSwapColumn d f b≫(formationChain (formationSwapRow d f b)).d 1 0=0
    rw [formationChain_d]; exact hI
  let s₁ : Y.X 0 ⟶ Y.X 1 := s
  let k₁ : Y.X 1 ⟶ projectiveDualObj d Q := k
  let i₁ : projectiveDualObj d Q ⟶ Y.X 1 := formationSwapColumn d f b
  have hsk' : Y.d 1 0≫s₁+k₁≫i₁=𝟙 _ := by
    have hh : Y.d 1 0=formationSwapRow d f b := formationChain_d _
    rw [hh]
    exact hsk
  let e := twoTermSplitHomotopyEquiv (X := Y) (projectiveDualObj d Q) (formationSwapMiddle_support d f b)
    s k (formationSwapColumn d f b) hs' hk hI' hsk'
  let u := (projectiveDualChainHomotopyEquiv d 2 e).symm.trans (HomotopyEquiv.ofIso (formationConcentratedDualIso d Q))
  have hu : u.hom=R≫L.hom := by
    rw [formationSwapConeProjectionEquiv_hom]
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases h : i=1
    · subst i
      change projectiveAdjoint d (e.inv.f (2-1))≫(formationConcentratedDualIso d Q).hom.f 1 =
        R.f 1≫(formationSwapConeProjection d f b).f 1
      have h₀ : e.inv.f (2-1)=formationSwapColumn d f b :=
        twoTermSplitInclusion_one (projectiveDualObj d Q) (formationSwapMiddle_support d f b) (formationSwapColumn d f b) hI'
      have hp : (formationSwapConeProjection d f b).f 1=formationSwapConeProjectionOne d f b := by
        dsimp only [formationSwapConeProjection]
        rw [dite_eq_left (show (1 : ℤ)=1 from rfl)]
        change 𝟙 _≫formationSwapConeProjectionOne d f b≫𝟙 Q=_
        rw [Category.id_comp,Category.comp_id]
      rw [h₀,formationConcentratedDualIso_one,hp]
      exact (formationSwapRelativeProjection_component d f b hi hi').symm
    exact (zeroDegreeChain_isZero Q (show i-1≠0 by omega)).eq_of_tgt _ _
  let H := u.trans L.symm
  have h : Homotopy H.hom R := by
    change Homotopy (u.hom≫L.inv) R
    rw [hu]
    exact (Homotopy.ofEq (Category.assoc _ _ _)).trans (L.homotopyHomInvId.compLeftId R)
  exact H.copy h

end Novikov.AdditiveAdjoint
