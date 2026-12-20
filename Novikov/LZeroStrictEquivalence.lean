module

public import Novikov.LZeroStrictComplex
public import Novikov.LBoundaryHomotopy
public import Novikov.SurgeryPairingHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint.StrictZeroComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

def LeadingEquivalent (p q : StrictZeroComplex d) : Prop :=
  ∃ e : HomotopyEquiv p.complex.chain q.complex.chain,
    ∃ η : GradedPairing d q.complex.chain 1, pairingBoundary d q.complex.chain 1 η =
      q.complex.structureData.leading - pushPairing d e.hom 0 p.complex.structureData.leading

set_option backward.isDefEq.respectTransparency false in
theorem leadingEquivalent_of_equivalent {p q : StrictZeroComplex d} (h : p.complex.equivalent d q.complex) :
    LeadingEquivalent d p q := by
  obtain ⟨e,η,_,h₀,_,_⟩ := h
  exact ⟨e,η,funext h₀⟩

set_option backward.isDefEq.respectTransparency false in
theorem LeadingEquivalent.equivalent (H : ProjectiveHomUniqueHalf (C := C)) {p q : StrictZeroComplex d}
    (h : LeadingEquivalent d p q) : p.complex.equivalent d q.complex := by
  obtain ⟨e,η,hη⟩ := h
  let s := pushSymmetricStructure d e.hom p.complex.structureData
  have hs : gradedTranspose d q.complex.chain 0 s.leading=s.leading := by
    change gradedTranspose d _ 0 (pushPairing d e.hom 0 p.complex.structureData.leading) = _
    rw [pushPairing_transpose,p.transpose]
    rfl
  obtain ⟨ζ,hζ,hζ'⟩ := averageBoundaryChainHomotopy d H s q.complex.structureData hs q.transpose η hη
  refine ⟨e,ζ,fun _ => 0,fun j => congrFun hζ j,?_,?_⟩
  · intro j
    have hs0 : s.higher 0=0 := by
      change pushPairing d e.hom _ (p.complex.structureData.higher 0)=0
      rw [p.higher_zero,map_zero]
    change pairingBoundary d q.complex.chain 2 0 _ = q.complex.structureData.higher 0 j - s.higher 0 j -
      (ζ j - gradedTranspose d q.complex.chain 1 ζ j)
    rw [map_zero,q.higher_zero,hs0,hζ']
    let z : projectiveDualObj d (q.complex.chain.X j.val.1) ⟶ q.complex.chain.X j.val.2 := 0
    change z = z-z-(ζ j-ζ j)
    simp only [z,sub_self]
  · intro k j
    have hs0 : s.higher (k+1)=0 := by
      change pushPairing d e.hom _ (p.complex.structureData.higher (k+1))=0
      rw [p.higher_zero,map_zero]
    change pairingBoundary d q.complex.chain (0+(k+3:ℕ)) 0 ⟨j.val,by have hj:=j.property; omega⟩ =
      q.complex.structureData.higher (k+1) j - s.higher (k+1) j -
        ((0 : GradedPairing d q.complex.chain (0+(k+2:ℕ))) j +
         orientationSign ((k+2:ℕ):ℤ) • gradedTranspose d q.complex.chain (0+(k+2:ℕ)) 0 j)
    rw [map_zero,q.higher_zero,hs0,map_zero]
    change (0 : projectiveDualObj d (q.complex.chain.X j.val.1) ⟶ q.complex.chain.X j.val.2) =
      0-0-(0+orientationSign ((k+2:ℕ):ℤ) • (0 : _ ⟶ _))
    simp only [smul_zero,add_zero,sub_zero]

theorem LeadingEquivalent.refl (p : StrictZeroComplex d) : LeadingEquivalent d p p := by
  refine ⟨HomotopyEquiv.refl p.complex.chain,0,?_⟩
  change pairingBoundary d p.complex.chain 1 0 = p.complex.structureData.leading -
    pushPairing d (𝟙 p.complex.chain) 0 p.complex.structureData.leading
  rw [map_zero,pushPairing_id]
  exact (sub_self p.complex.structureData.leading).symm

set_option backward.isDefEq.respectTransparency false in
theorem LeadingEquivalent.trans {p q r : StrictZeroComplex d}
    (u : LeadingEquivalent d p q) (v : LeadingEquivalent d q r) : LeadingEquivalent d p r := by
  obtain ⟨f,η,hη⟩ := u
  obtain ⟨g,ζ,hζ⟩ := v
  refine ⟨f.trans g,ζ + pushPairing d g.hom 1 η,?_⟩
  change pairingBoundary d r.complex.chain 1 _ = r.complex.structureData.leading -
    pushPairing d (f.hom≫g.hom) 0 p.complex.structureData.leading
  rw [map_add,hζ,pushPairing_boundary]
  change _ + pushPairing d g.hom 0 (pairingBoundary d q.complex.chain 1 η) = _
  rw [hη,map_sub,pushPairing_comp]
  abel

set_option backward.isDefEq.respectTransparency false in
theorem LeadingEquivalent.symm {p q : StrictZeroComplex d} (u : LeadingEquivalent d p q) :
    LeadingEquivalent d q p := by
  obtain ⟨e,η,hη⟩ := u
  let f := e.hom
  let g := e.inv
  let ψ := p.complex.structureData
  let ζ : GradedPairing d p.complex.chain 1 := pushPairingDifference d 0 ψ.leading ψ.leadingCycle e.homotopyHomInvId
  have hζ : pairingBoundary d p.complex.chain 1 ζ =
      pushPairing d (f≫g) 0 ψ.leading - pushPairing d (𝟙 _) 0 ψ.leading :=
    pushPairingDifference_boundary d 0 ψ.leading ψ.leadingCycle e.homotopyHomInvId
  refine ⟨e.symm,-(ζ+pushPairing d g 1 η),?_⟩
  change pairingBoundary d p.complex.chain 1 _ = ψ.leading - pushPairing d g 0 q.complex.structureData.leading
  rw [map_neg,map_add,hζ,pushPairing_boundary]
  change -(_ + pushPairing d g 0 (pairingBoundary d q.complex.chain 1 η)) = _
  rw [hη,map_sub,pushPairing_comp,pushPairing_id]
  abel

theorem pushPairing_half {X Y : ProjectiveChain (C := C)} (H : ProjectiveHomUniqueHalf (C := C))
    (f : X ⟶ Y) (n : ℤ) (p : GradedPairing d X n) :
    pushPairing d f n (halfPairing d H X n p) = halfPairing d H Y n (pushPairing d f n p) :=
  halfAddEquiv_natural (pushPairing d f n) _ _ p

set_option backward.isDefEq.respectTransparency false in
theorem strictify_leadingEquivalent_of_equivalent (H : ProjectiveHomUniqueHalf (C := C))
    {p q : SymmetricPoincareComplex d 0} (h : p.equivalent d q) :
    LeadingEquivalent d (strictify d H p) (strictify d H q) := by
  obtain ⟨e,η,_,h₀,_,_⟩ := h
  let X := p.chain
  let Y := q.chain
  let s := p.structureData.leading
  let t := q.structureData.leading
  let η₁ : GradedPairing d Y 1 := η
  refine ⟨e,halfPairing d H Y 1 (η₁+gradedTranspose d Y 1 η₁),?_⟩
  have hη : pairingBoundary d Y 1 η₁ = t-pushPairing d e.hom 0 s := funext h₀
  change pairingBoundary d Y 1 _ =
    halfPairing d H Y 0 (t+gradedTranspose d Y 0 t) -
      pushPairing d e.hom 0 (halfPairing d H X 0 (s+gradedTranspose d X 0 s))
  rw [pairingBoundary_half,map_add,pairingBoundary_transpose,hη,map_sub]
  change halfPairing d H Y 0 (t-pushPairing d e.hom 0 s +
    (gradedTranspose d Y 0 t-gradedTranspose d Y 0 (pushPairing d e.hom 0 s))) = _
  rw [pushPairing_transpose,pushPairing_half,map_add,← map_sub]
  rw [← map_add]
  apply congrArg (halfPairing d H Y 0)
  rw [map_add]
  abel

end Novikov.AdditiveAdjoint.StrictZeroComplex
