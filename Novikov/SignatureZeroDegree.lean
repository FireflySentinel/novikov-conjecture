module

public import Novikov.HirzebruchClass
public import Novikov.SmoothHirzebruchClass

@[expose] public section

noncomputable section

open CategoryTheory

namespace Novikov

open PontryaginDef

theorem rationalFundamentalClass_of_orientationPreserving {d : ℕ}
    (M M' : ClosedOrientedManifold.{0} d) (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (hψ : OrientationPreserving M M' ψ) :
    rationalHomologyMap (TopCat.ofHom ψ.toFun) d M'.rationalFundamentalClass =
      M.rationalFundamentalClass := by
  refine (ConcreteCategory.congr_hom
    (integralToRationalHomology_natural (TopCat.ofHom ψ.toFun) d) M'.fundamentalClass).trans ?_
  exact congrArg (integralToRationalHomology M.space d) hψ

theorem novikov_zero_degree (G : Type) [Group G] (d : ℕ)
    (M M' : ClosedOrientedManifold.{0} d)
    (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (hψ : OrientationPreserving M M' ψ)
    (f : M.space ⟶ classifyingSpace G)
    (x : rationalCohomology (classifyingSpace G) d) :
    (∃! L, IsSmoothHirzebruchLClass M 0 L) ∧
    (∃! L', IsSmoothHirzebruchLClass M' 0 L') ∧
    ∀ L L', IsSmoothHirzebruchLClass M 0 L → IsSmoothHirzebruchLClass M' 0 L' →
      cupCharacteristicNumber M' (TopCat.ofHom ψ.toFun ≫ f) d 0 (by omega) x L' =
        cupCharacteristicNumber M f d 0 (by omega) x L := by
  refine ⟨isSmoothHirzebruchLClass_existsUnique_of_pontryagin M 0 (fun j => j.elim0),
    isSmoothHirzebruchLClass_existsUnique_of_pontryagin M' 0 (fun j => j.elim0), ?_⟩
  rintro L L' ⟨p, _, rfl⟩ ⟨p', _, rfl⟩
  rw [hirzebruchClassFromPontryagin_zero, hirzebruchClassFromPontryagin_zero]
  unfold cupCharacteristicNumber
  rw [rationalCupProduct_unit_right, rationalCupProduct_unit_right]
  change x (rationalHomologyMap (TopCat.ofHom ψ.toFun ≫ f) d M'.rationalFundamentalClass) =
    x (rationalHomologyMap f d M.rationalFundamentalClass)
  rw [rationalHomologyMap_comp, LinearMap.comp_apply,
    rationalFundamentalClass_of_orientationPreserving M M' ψ hψ]

end Novikov
