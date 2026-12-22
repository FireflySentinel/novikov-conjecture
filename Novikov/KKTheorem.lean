module

public import Novikov.KKOddSuspension
public import Novikov.LFormationSuspensionUnitization

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Bost Bost.KK Bost.Criterion Bost.MeyerNest

namespace Novikov.KK

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def projectiveOneLiftIso : toKK ⋙ oddLift (G := G) ≅ projectiveF 1 :=
  projectiveOneLiftComparison
    (fun X => (reducedOddSuspensionEquiv (representative X)).symm)
    (fun {X Y} f x => by
      let hf : Continuous (crossedMap f) :=
        CrossedProduct.continuous_coefficientLinearMap (EquivHom.toHom f).toNonUnitalAlgHom
          (EquivHom.norm_le f)
      apply (reducedOddSuspensionEquiv (representative Y)).injective
      rw [AddEquiv.apply_symm_apply, reducedOddSuspensionEquiv_natural (crossedMap f) hf,
        AddEquiv.apply_symm_apply])

def projectiveLiftComparison (j : ℤ) :
    toKK ⋙ projectiveLift (G := G) j ≅ projectiveF j := by
  by_cases h : j % 2 = 0
  · rw [projectiveLift, ite_eq_left h]
    exact projectiveEvenLiftComparison (j/2) ≪≫
      eqToIso (congrArg (projectiveF (G := G)) (by omega))
  · rw [projectiveLift, ite_eq_right h]
    exact projectiveOneLiftIso ≪≫ projectiveFComplexPeriodicityIterate 1 (j/2) ≪≫
      eqToIso (congrArg (projectiveF (G := G)) (by omega))

end Novikov.KK

namespace Novikov

theorem kk (G : Type) [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G] (j : ℤ) :
    ∃ F : Obj.{0} ℂ G ⥤ AddCommGrpCat.{1},
      F.Additive ∧ Nonempty (toKK ⋙ F ≅ KK.projectiveF j) ∧
      (∀ {t : Bost.MeyerNest.Stable.CTri (KKCone.S : Obj.{0} ℂ G ⥤ _)}, KKCone.coneClass.mem t →
        Function.Exact (F.map t.u) (F.map t.v) ∧
        Function.Exact (F.map t.v) (F.map t.w) ∧
        Function.Exact (F.map (KKCone.S.map t.w)) (F.map t.u)) ∧
      (∀ (ι : Type) [Countable ι], PreservesColimitsOfShape (Discrete ι) F) := by
  refine ⟨KK.projectiveLift (G := G) j, inferInstance, ⟨KK.projectiveLiftComparison j⟩, ?_, ?_⟩
  · intro t ht
    exact KK.projectiveLift_coneExact j ht
  · intro ι _
    infer_instance

end Novikov
