module

public import Novikov.SurgeryDualShift
public import Novikov.SurgeryConeSplit

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def coneShiftProjection {X Y : ChainComplex V ℤ} (f : X ⟶ Y) :
    HomologicalComplex.homotopyCofiber f ⟶ degreeShiftUp X where
  f i := fstX f i (i-1) (by change i-1+1=i; omega)
  comm' i j h := by
    have hh : j=i-1 := by have h' : j+1=i := h; omega
    obtain rfl := hh
    let k := i-1-1
    have hjk : (ComplexShape.down ℤ).Rel (i-1) k := by change (i-1)-1+1=i-1; omega
    change fstX f i (i-1) h ≫ (-X.d (i-1) k) =
      HomologicalComplex.homotopyCofiber.d f i (i-1) ≫ fstX f (i-1) k hjk
    rw [d_fstX f i (i-1) k h hjk,comp_neg]

set_option backward.isDefEq.respectTransparency false in
def coneShiftSplitting {X Y : ChainComplex V ℤ} (f : X ⟶ Y) :
    DegreewiseSplit (inr f) (coneShiftProjection f) where
  retract := sndX f
  sectionHom i := inlX f (i-1) i (by change i-1+1=i; omega)
  inclusion_retract := inrX_sndX f
  section_projection i := inlX_fstX f (i-1) i _
  inclusion_projection i := inrX_fstX f i (i-1) _
  section_retract i := inlX_sndX f (i-1) i _
  split_identity i := by
    let j := i-1
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    change sndX f i ≫ inrX f i + fstX f i j hij ≫ inlX f j i hij = 𝟙 _
    apply ext_from_X f j i hij
    · simp only [comp_add,inlX_sndX_assoc,inlX_fstX_assoc,zero_comp,zero_add]
      exact (Category.comp_id _).symm
    · simp only [comp_add,inrX_sndX_assoc,inrX_fstX_assoc,zero_comp,add_zero]
      exact (Category.comp_id _).symm

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

set_option backward.isDefEq.respectTransparency false in
def dualDegreewiseSplit {X E Y : ProjectiveChain (C := C)} {f : X ⟶ E} {g : E ⟶ Y}
    (s : DegreewiseSplit f g) (n : ℤ) :
    DegreewiseSplit (projectiveDualChainMap d n g) (projectiveDualChainMap d n f) where
  retract i := projectiveAdjoint d (s.sectionHom (n-i))
  sectionHom i := projectiveAdjoint d (s.retract (n-i))
  inclusion_retract i := by
    change projectiveAdjoint d (g.f (n-i)) ≫ projectiveAdjoint d (s.sectionHom (n-i)) = 𝟙 _
    rw [← projectiveAdjoint_comp,s.section_projection,projectiveAdjoint_id]
  section_projection i := by
    change projectiveAdjoint d (s.retract (n-i)) ≫ projectiveAdjoint d (f.f (n-i)) = 𝟙 _
    rw [← projectiveAdjoint_comp,s.inclusion_retract,projectiveAdjoint_id]
  inclusion_projection i := by
    change projectiveAdjoint d (g.f (n-i)) ≫ projectiveAdjoint d (f.f (n-i)) = 0
    rw [← projectiveAdjoint_comp,s.inclusion_projection,projectiveAdjoint_zero]
  section_retract i := by
    change projectiveAdjoint d (s.retract (n-i)) ≫ projectiveAdjoint d (s.sectionHom (n-i)) = 0
    rw [← projectiveAdjoint_comp,s.section_retract,projectiveAdjoint_zero]
  split_identity i := by
    change projectiveAdjoint d (s.sectionHom (n-i)) ≫ projectiveAdjoint d (g.f (n-i)) +
      projectiveAdjoint d (f.f (n-i)) ≫ projectiveAdjoint d (s.retract (n-i)) = 𝟙 _
    rw [← projectiveAdjoint_comp,← projectiveAdjoint_comp,← projectiveAdjoint_add,add_comm,
      s.split_identity,projectiveAdjoint_id]

end AdditiveAdjoint

end Novikov
