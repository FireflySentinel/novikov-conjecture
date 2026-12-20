module

public import Novikov.SurgeryRelativePush
public import Novikov.SurgeryPairing

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def changeRelativeLeadingHomotopy {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y} {n : ℤ}
    (s q : RelativeSymmetricStructure d f n) (hb : s.boundaryStructure=q.boundaryStructure)
    (η : GradedPairing d Y (n+1))
    (hη : ∀ r : GradingIndex n,
      pairingBoundary d Y (n+1) η ⟨r.val,by have := r.property; omega⟩=q.leading r-s.leading r) :
    Homotopy (relativeStructureChainMap d q) (relativeStructureChainMap d s) := by
  let ω := q.leading-s.leading
  have hω : pairingBoundary d Y n ω=0 := by
    change pairingBoundary d Y n (q.leading-s.leading)=0
    rw [map_sub,q.leadingBoundary,s.leadingBoundary,hb,sub_self]
  let H₀ := pairingChainMapHomotopy d Y n 0 ω (map_zero _) hω η
    (fun r => (hη r).trans (sub_zero (ω r)).symm)
  let H₁ := ((H₀.compRight (inr f)).add (Homotopy.ofEq (rfl :
    relativeStructureChainMap d s=relativeStructureChainMap d s)))
  have hsum : pairingChainMap d Y n ω hω≫inr f+relativeStructureChainMap d s=relativeStructureChainMap d q := by
    apply HomologicalComplex.Hom.ext
    funext i
    let I : GradingIndex n := ⟨(n-i,i),by dsimp; omega⟩
    let F := fun a : SymmetricStructure d X (n-1) =>
      (orientationSign (n-i+1) • (projectiveAdjoint d (f.f (n-i))≫
        a.leading ⟨(n-i,i-1),by dsimp; omega⟩))≫inlX f (i-1) i (by change i-1+1=i; omega)
    change ((q.leading I-s.leading I)≫inrX f i)+(F s.boundaryStructure+s.leading I≫inrX f i)=
      F q.boundaryStructure+q.leading I≫inrX f i
    rw [hb,sub_comp]
    abel
  have hzero : pairingChainMap d Y n 0 (map_zero _) = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    rfl
  exact (Homotopy.ofEq hsum.symm).trans <| H₁.trans <| Homotopy.ofEq (by rw [hzero,zero_comp,zero_add])

set_option backward.isDefEq.respectTransparency false in
theorem changeRelativeLeadingHomotopy_hom {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y} {n : ℤ}
    (s q : RelativeSymmetricStructure d f n) (hb : s.boundaryStructure=q.boundaryStructure)
    (η : GradedPairing d Y (n+1)) (hη) (i j : ℤ) :
    (changeRelativeLeadingHomotopy d s q hb η hη).hom i j =
      pairingHomotopyComponent d Y n η i j≫inrX f j := by
  simp only [changeRelativeLeadingHomotopy,Homotopy.trans,Homotopy.ofEq,Homotopy.add,
    Homotopy.compRight,pairingChainMapHomotopy,inr_f,zero_add,add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem relativeStructureChainMap_push_eq {X Y Z : ProjectiveChain (C:=C)}
    {f : X ⟶ Y} {g : X ⟶ Z} {n : ℤ} (b : Y ⟶ Z) (h : f≫b=g)
    (s : RelativeSymmetricStructure d f n) (q : RelativeSymmetricStructure d g n)
    (hb : s.boundaryStructure.leading=q.boundaryStructure.leading)
    (hp : pushPairing d b n s.leading=q.leading) :
    projectiveDualChainMap d n b≫relativeStructureChainMap d s≫
      chainConeMap (𝟙 X) b (h.trans (Category.id_comp g).symm) = relativeStructureChainMap d q := by
  subst g
  apply HomologicalComplex.Hom.ext
  funext i
  change (projectiveDualChainMap d n b).f i≫s.relativeComponent d i≫(pushRelativeConeRight f b).f i =
    q.relativeComponent d i
  rw [← pushRelativeRight_component d b s i]
  unfold RelativeSymmetricStructure.relativeComponent
  change (orientationSign (n-i+1) • (projectiveAdjoint d ((f≫b).f (n-i))≫
    s.boundaryStructure.leading ⟨(n-i,i-1),by dsimp; omega⟩))≫
      inlX (f≫b) (i-1) i _ + (pushPairing d b n s.leading) ⟨(n-i,i),by dsimp; omega⟩≫
      inrX (f≫b) i = _
  rw [hb,hp]

end Novikov.AdditiveAdjoint
