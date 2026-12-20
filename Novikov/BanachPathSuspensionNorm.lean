module

public import Novikov.BanachPathSuspensionC0
public import Novikov.SuspensionProduct

@[expose] public section

noncomputable section

open scoped Classical ZeroAtInfty

namespace Novikov.Banach

open Novikov.BottIndex Novikov.Cut

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]

theorem pathSuspensionCircleEquiv_norm (a : PathSuspension A) : ‖pathSuspensionCircleEquiv a‖=‖a‖ := by
  change ‖pathSuspensionLiftCircle a‖=‖a.val‖
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro z
    obtain ⟨t,rfl⟩ := intervalToCircle_surjective z
    rw [pathSuspensionLiftCircle_apply]
    exact ContinuousMap.norm_coe_le_norm _ _
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    rw [← pathSuspensionLiftCircle_apply a t]
    exact ContinuousMap.norm_coe_le_norm _ _

theorem basedCircleOnePointEquiv_norm (a : BasedCircle (A:=A)) : ‖basedCircleOnePointEquiv a‖=‖a‖ := by
  change ‖(basedCircleOnePointEquiv a).val‖=‖a.val‖
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro z
    change ‖a.val (realLoopCompactification z)‖≤‖a.val‖
    exact ContinuousMap.norm_coe_le_norm _ _
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro z
    rw [← realLoopCompactification.apply_symm_apply z]
    exact ContinuousMap.norm_coe_le_norm (basedCircleOnePointEquiv a).val _

theorem pathSuspensionC0Equiv_norm (a : PathSuspension A) : ‖pathSuspensionC0Equiv a‖=‖a‖ := by
  simp only [pathSuspensionC0Equiv,StarAlgEquiv.trans_apply,onePointVanishingEquivC0_norm,
    basedCircleOnePointEquiv_norm,pathSuspensionCircleEquiv_norm]

theorem pathSuspensionC0Equiv_isometry : Isometry (pathSuspensionC0Equiv (A:=A)) :=
  AddMonoidHomClass.isometry_of_norm _ pathSuspensionC0Equiv_norm

theorem pathSuspensionC0Equiv_symm_isometry : Isometry (pathSuspensionC0Equiv (A:=A)).symm := by
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  simpa only [StarAlgEquiv.apply_symm_apply] using (pathSuspensionC0Equiv_norm ((pathSuspensionC0Equiv (A:=A)).symm a)).symm

end Novikov.Banach
