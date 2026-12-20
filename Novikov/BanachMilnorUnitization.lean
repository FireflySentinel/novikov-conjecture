module

public import Novikov.BanachMilnor
public import Novikov.KKSplitWitt

@[expose] public section

noncomputable section

namespace Novikov.Banach

section Unitization

variable {E F : Type*}
    [NonUnitalRing E] [StarRing E] [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E]
    [NonUnitalRing F] [StarRing F] [Module ℂ F] [IsScalarTower ℂ F F] [SMulCommClass ℂ F F] [StarModule ℂ F]

abbrev unitizedKernelPullback (f : E →⋆ₙₐ[ℂ] F) :=
  milnorPullback (Unitization.starMap f) (StarAlgHom.ofId ℂ (Unitization ℂ F))

theorem unitizedKernelPullback_coordinates (f : E →⋆ₙₐ[ℂ] F) (x : unitizedKernelPullback f) :
    x.val.1.fst=x.val.2 ∧ f x.val.1.snd=0 := by
  have h : unitizationStarMap f x.val.1=algebraMap ℂ (Unitization ℂ F) x.val.2 := x.property
  constructor
  · have hfst := congrArg (fun z : Unitization ℂ F => z.fst) h
    rw [LTheory.SplitWitt.unitizationMap_fst,Unitization.algebraMap_eq_inl] at hfst
    exact hfst
  · have hsnd := congrArg (fun z : Unitization ℂ F => z.snd) h
    rw [LTheory.SplitWitt.unitizationMap_snd,Unitization.algebraMap_eq_inl] at hsnd
    exact hsnd

def milnorKernelUnitizationEquiv (f : E →⋆ₙₐ[ℂ] F) :
    Unitization ℂ (LTheory.nonUnitalKernel f) ≃⋆ₐ[ℂ] unitizedKernelPullback f where
  toFun x := ⟨(⟨x.fst,x.snd.val⟩,x.fst),by
    change unitizationStarMap f ⟨x.fst,x.snd.val⟩=algebraMap ℂ (Unitization ℂ F) x.fst
    apply Unitization.ext
    · rw [LTheory.SplitWitt.unitizationMap_fst,Unitization.algebraMap_eq_inl]
      rfl
    · rw [LTheory.SplitWitt.unitizationMap_snd,Unitization.algebraMap_eq_inl]
      exact x.snd.property⟩
  invFun x := ⟨x.val.1.fst,⟨x.val.1.snd,(unitizedKernelPullback_coordinates f x).2⟩⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl (unitizedKernelPullback_coordinates f x).1)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

theorem milnorKernelUnitizationEquiv_first (f : E →⋆ₙₐ[ℂ] F) :
    (milnorLeft (Unitization.starMap f) (StarAlgHom.ofId ℂ (Unitization ℂ F))).comp
      (milnorKernelUnitizationEquiv f).toStarAlgHom=Unitization.starMap (LTheory.nonUnitalKernelInclusion f) := by
  apply StarAlgHom.ext
  intro x
  apply Unitization.ext
  · change x.fst=(unitizationStarMap (LTheory.nonUnitalKernelInclusion f) x).fst
    rw [LTheory.SplitWitt.unitizationMap_fst]
  · change x.snd.val=(unitizationStarMap (LTheory.nonUnitalKernelInclusion f) x).snd
    rw [LTheory.SplitWitt.unitizationMap_snd]
    rfl

end Unitization

end Novikov.Banach
