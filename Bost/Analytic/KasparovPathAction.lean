module

public import Bost.Analytic.KasparovPathOperators
public import Novikov.CrossedProduct.Involution
public import Bost.Analytic.CovariantRepresentation

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.Analytic

section CoefficientAction

variable {𝕜 J G B : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [TopologicalSpace J] [CompactSpace J] (β : IsometricAction 𝕜 G B)

def sectionActionOn (g : G) (f : C(J, B)) : C(J, B) :=
  ⟨fun t => β g (f t), (β.continuous g).comp f.continuous⟩

def sectionAction : IsometricAction 𝕜 G C(J, B) where
  toMonoidHom :=
    { toFun := fun g =>
        { toFun := sectionActionOn β g
          invFun := sectionActionOn β g⁻¹
          left_inv f := ContinuousMap.ext fun t => by
            change β g⁻¹ (β g (f t)) = f t
            rw [← β.mul_apply, inv_mul_cancel, β.one_apply]
          right_inv f := ContinuousMap.ext fun t => by
            change β g (β g⁻¹ (f t)) = f t
            rw [← β.mul_apply, mul_inv_cancel, β.one_apply]
          map_mul' f h := ContinuousMap.ext fun t => map_mul (β g) (f t) (h t)
          map_add' f h := ContinuousMap.ext fun t => map_add (β g) (f t) (h t) }
      map_one' := RingEquiv.ext fun f => ContinuousMap.ext fun t => β.one_apply (f t)
      map_mul' g h := RingEquiv.ext fun f => ContinuousMap.ext fun t => β.mul_apply g h (f t) }
  norm_toMonoidHom g f := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t =>
        (β.norm_apply g (f t)).trans_le (f.norm_coe_le_norm t)
    · exact (ContinuousMap.norm_le _ (norm_nonneg (sectionActionOn β g f))).mpr fun t =>
        (β.norm_apply g (f t)).symm.trans_le ((sectionActionOn β g f).norm_coe_le_norm t)
  smul_toMonoidHom g r f := ContinuousMap.ext fun t => β.map_smul g r (f t)

@[simp] theorem sectionAction_apply (g : G) (f : C(J, B)) (t : J) :
    sectionAction β g f t = β g (f t) := rfl

instance [StarRing B] [CStarRing B] [β.PreservesStar] : (sectionAction (J := J) β).PreservesStar where
  map_star g f := ContinuousMap.ext fun t => IsometricAction.PreservesStar.map_star g (f t)

end CoefficientAction

namespace EquivariantHilbertModule

variable {J G B : Type*} [Group G] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [TopologicalSpace J] [CompactSpace J] {β : IsometricAction ℂ G B} (E : EquivariantHilbertModule β)

def sectionVectorAction (g : G) (x : C(J, E.hilbert.V)) : C(J, E.hilbert.V) :=
  ⟨fun t => E.act g (x t), (E.act g).continuous.comp x.continuous⟩

abbrev sectionEquivariantModule [StarOrderedRing C(J, B)] : EquivariantHilbertModule (sectionAction (J := J) β) where
  hilbert := E.hilbert.sectionHilbertModule
  act g :=
    { toLinearEquiv :=
        { toFun := E.sectionVectorAction g
          invFun := E.sectionVectorAction g⁻¹
          left_inv x := ContinuousMap.ext fun t => by
            change E.act g⁻¹ (E.act g (x t)) = x t
            rw [← E.act_mul, inv_mul_cancel, E.act_one]
          right_inv x := ContinuousMap.ext fun t => E.act_inv g (x t)
          map_add' x y := ContinuousMap.ext fun t => map_add (E.act g) (x t) (y t)
          map_smul' r x := ContinuousMap.ext fun t => map_smul (E.act g) r (x t) }
      norm_map' x := by
        change ‖E.sectionVectorAction g x‖ = ‖x‖
        apply le_antisymm
        · exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun t =>
            ((E.act g).norm_map (x t)).trans_le (x.norm_coe_le_norm t)
        · exact (ContinuousMap.norm_le _ (norm_nonneg (E.sectionVectorAction g x))).mpr fun t =>
            ((E.act g).norm_map (x t)).symm.trans_le ((E.sectionVectorAction g x).norm_coe_le_norm t) }
  act_one x := ContinuousMap.ext fun t => E.act_one (x t)
  act_mul g h x := ContinuousMap.ext fun t => E.act_mul g h (x t)
  act_right g x b := ContinuousMap.ext fun t => E.act_right g (x t) (b t)
  act_inner g x y := ContinuousMap.ext fun t => E.act_inner g (x t) (y t)

@[simp] theorem sectionEquivariantModule_act_apply [StarOrderedRing C(J, B)]
    (g : G) (x : C(J, E.hilbert.V)) (t : J) :
    (E.sectionEquivariantModule (J := J)).act g x t = E.act g (x t) := rfl

theorem sectionEquivariantModule_translate_apply [StarOrderedRing C(J, B)]
    (g : G) (F : C(J, E.hilbert.V →L[ℂ] E.hilbert.V)) (x : C(J, E.hilbert.V)) (t : J) :
    (E.sectionEquivariantModule (J := J)).translateMap g (E.hilbert.sectionOperator F) x t =
      E.translateMap g (F t) (x t) := rfl

end EquivariantHilbertModule
end Bost.Analytic
