module

public import Novikov.SurgeryTruncation
public import Novikov.SurgeryRelativePush

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (p : SymmetricPoincarePair d 1)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

abbrev relativeTopDual (t : ℤ) : ProjectiveChain (C:=C) :=
  projectiveDualChain d 1 (chainConcentrated (p.chain.X t) t)

theorem relativeTopDual_isZero (t : ℤ) {i : ℤ} (h : i≠1-t) :
    IsZero ((relativeTopDual d p t).X i) :=
  projectiveDualObj_isZero d (chainConcentrated_isZero (p.chain.X t) (show 1-i≠t by omega))

def relativeTopConeMap (t : ℤ) (hTop : ∀ j, t < j → IsZero (p.chain.X j)) :
    relativeTopDual d p t ⟶ homotopyCofiber p.inclusion :=
  projectiveDualChainMap d 1 (chainTopProjection p.chain t hTop)≫p.relativeForm

set_option backward.isDefEq.respectTransparency false in
def relativeTopInteriorMap {t : ℤ} (ht : 1 < t)
    (hTop : ∀ j, t < j → IsZero (p.chain.X j))
    (hX : ∀ j : ℤ, j≠0 → IsZero (p.boundaryChain.X j)) :
    relativeTopDual d p t ⟶ p.chain where
  f j := (relativeTopConeMap d p t hTop).f j≫sndX p.inclusion j
  comm' i j hij := by
    let K := homotopyCofiber p.inclusion
    let F := relativeTopConeMap d p t hTop
    let A := relativeTopDual d p t
    have hzero : F.f i≫fstX p.inclusion i j hij=0 := by
      by_cases hj : j=0
      · have hij' : j+1=i := hij
        exact (relativeTopDual_isZero d p t (show i≠1-t by omega)).eq_of_src _ _
      · exact (hX j hj).eq_of_tgt _ _
    have H := congrArg (fun z : A.X i ⟶ K.X j => z≫sndX p.inclusion j) (F.comm' i j hij)
    change (F.f i≫K.d i j)≫sndX p.inclusion j=(A.d i j≫F.f j)≫sndX p.inclusion j at H
    rw [Category.assoc,Category.assoc] at H
    have hd : K.d i j≫sndX p.inclusion j=
        fstX p.inclusion i j hij≫p.inclusion.f j+sndX p.inclusion i≫p.chain.d i j :=
      d_sndX p.inclusion i j hij
    rw [hd,comp_add,← Category.assoc (F.f i) (fstX p.inclusion i j hij) (p.inclusion.f j),
      hzero,zero_comp,zero_add] at H
    exact (Category.assoc _ _ _).trans H

def relativeTopTruncationMap {t : ℤ} (ht : 1 < t)
    (hTop : ∀ j, t < j → IsZero (p.chain.X j))
    (hX : ∀ j : ℤ, j≠0 → IsZero (p.boundaryChain.X j)) :
    relativeTopDual d p t ⟶ complexTruncation p.chain t :=
  complexTruncationLift t (relativeTopInteriorMap d p ht hTop hX) fun i hi=>
    (relativeTopDual_isZero d p t (show i≠1-t by omega)).eq_of_src _ _

theorem relativeTopTruncationMap_comp {t : ℤ} (ht : 1 < t)
    (hTop : ∀ j, t < j → IsZero (p.chain.X j))
    (hX : ∀ j : ℤ, j≠0 → IsZero (p.boundaryChain.X j)) :
    relativeTopTruncationMap d p ht hTop hX≫complexTruncationInclusion p.chain t =
      relativeTopInteriorMap d p ht hTop hX :=
  complexTruncationLift_inclusion _ _ _

abbrev relativeSurgeryInterior {t : ℤ} (ht : 1 < t)
    (hTop : ∀ j, t < j → IsZero (p.chain.X j))
    (hX : ∀ j : ℤ, j≠0 → IsZero (p.boundaryChain.X j)) : ProjectiveChain (C:=C) :=
  homotopyCofiber (relativeTopTruncationMap d p ht hTop hX)

def relativeSurgeryInclusion {t : ℤ} (ht : 1 < t)
    (hTop : ∀ j, t < j → IsZero (p.chain.X j))
    (hX : ∀ j : ℤ, j≠0 → IsZero (p.boundaryChain.X j)) :
    p.boundaryChain ⟶ relativeSurgeryInterior d p ht hTop hX :=
  complexTruncationLift t p.inclusion (fun i hi => (hX i (by omega)).eq_of_src _ _)≫
    inr (relativeTopTruncationMap d p ht hTop hX)

theorem relativeSurgeryInterior_isZero {t : ℤ} (ht : 1 < t)
    (hTop : ∀ j, t < j → IsZero (p.chain.X j))
    (hX : ∀ j : ℤ, j≠0 → IsZero (p.boundaryChain.X j)) {i : ℤ} (hi : t ≤ i) :
    IsZero ((relativeSurgeryInterior d p ht hTop hX).X i) := by
  apply isZero_X (relativeTopTruncationMap d p ht hTop hX) i
  · exact complexTruncationObj_isZero _ hi
  · intro j hj
    have hj' : j+1=i := hj
    exact relativeTopDual_isZero d p t (by omega)

theorem relativeSurgeryInterior_bounded {t : ℤ} (ht : 1 < t)
    (hTop : ∀ j, t < j → IsZero (p.chain.X j))
    (hX : ∀ j : ℤ, j≠0 → IsZero (p.boundaryChain.X j)) :
    boundedProjectiveChain (relativeSurgeryInterior d p ht hTop hX) := by
  obtain ⟨l,r,hr⟩ := p.bounded
  refine ⟨min l (2-t),t-1,?_⟩
  intro i hi
  rcases hi with hi|hi
  · apply isZero_X (relativeTopTruncationMap d p ht hTop hX) i
    · have hil : i < l := lt_of_lt_of_le hi (min_le_left _ _)
      have hit : i < t := by have := lt_of_lt_of_le hi (min_le_right l (2-t)); omega
      change IsZero (if i < t then p.chain.X i else 0)
      rw [ite_eq_left hit]
      exact hr i (Or.inl hil)
    · intro j hj
      have hj' : j+1=i := hj
      have hm := lt_of_lt_of_le hi (min_le_right l (2-t))
      exact relativeTopDual_isZero d p t (by omega)
  · exact relativeSurgeryInterior_isZero d p ht hTop hX (show t ≤ i by omega)

end Novikov.AdditiveAdjoint
