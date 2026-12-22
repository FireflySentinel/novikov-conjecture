module

public import Novikov.TopologicalBordism.SmoothSignature
public import Novikov.ProjectiveBinaryDegree
public import Novikov.SingularCrossProductAlgebra
public import Novikov.HomotopySphere.EvenSurgery.Closing.Form

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts ClosedOrientedManifold.hausdorff
  ClosedOrientedManifold.compact ClosedOrientedManifold.secondCountable

theorem cohomology_eq_zero_above {d p : ℕ} (M : ClosedOrientedManifold.{0} d) (hp : d < p)
    (a : rationalCohomology M.space p) : a = 0 := by
  have : Subsingleton (rationalHomology M.space p) := by
    let := M.compactPoincareDuality.2.1 p hp
    infer_instance
  exact LinearMap.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero]

theorem smoothLClass_top_eq_signature {m : ℕ} (hm : 0 < m)
    (N : ClosedOrientedManifold.{0} (4 * m)) (hN : IsSmoothAtlas N) [Nonempty N.space]
    (L : rationalCohomology N.space (4 * m)) (hL : IsSmoothHirzebruchLClass N m L) :
    L N.rationalFundamentalClass = (ordinarySignature N : ℚ) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  exact (smooth_ordinarySignature_eq_hirzebruchNumber_of_pos j N hN L hL).symm

theorem cup_productFundamentalClass_ne_zero {d d₁ r : ℕ} (h : d₁ + r = d) (h' : r + d₁ = d)
    (N : ClosedOrientedManifold.{0} d₁) (T : ClosedOrientedManifold.{0} r)
    (P : ClosedOrientedManifold.{0} d) [PathConnectedSpace P.space] [PathConnectedSpace T.space]
    (e : P.space ≃ₜ topologicalProduct N.space T.space)
    (α : rationalCohomology N.space d₁) (hα : α N.rationalFundamentalClass ≠ 0)
    (x : rationalCohomology T.space r) (hx : x ≠ 0) :
    rationalCupProduct P.space r d₁ d h'
      (rationalCohomologyMap (TopCat.ofHom (e : C(P.space, topologicalProduct N.space T.space)) ≫
        topologicalProductSnd N.space T.space) r x)
      (rationalCohomologyMap (TopCat.ofHom (e : C(P.space, topologicalProduct N.space T.space)) ≫
        topologicalProductFst N.space T.space) d₁ α)
      P.rationalFundamentalClass ≠ 0 := by
  let E : P.space ⟶ topologicalProduct N.space T.space :=
    TopCat.ofHom (e : C(P.space, topologicalProduct N.space T.space))
  have top := Novikov.HomotopySphere.EvenSurgery.Closing.finrank_rationalHomology_top T
  have hxT : x T.rationalFundamentalClass ≠ 0 := by
    intro h0
    obtain ⟨t⟩ : Nonempty T.space := PathConnectedSpace.nonempty
    refine hx (LinearMap.ext fun z => ?_)
    rw [manifoldFundamentalClass_multiple_local T t top z, map_smul, h0, smul_zero,
      LinearMap.zero_apply]
  let c := rationalHomologyCrossProductAt N.space T.space d₁ r d h
    N.rationalFundamentalClass T.rationalFundamentalClass
  have hc : rationalCrossProductAt N.space T.space d₁ r d h α x c ≠ 0 := by
    rw [rationalCrossProduct_pairingAt]
    exact mul_ne_zero hα hxT
  let c' := rationalHomologyMap (TopCat.ofHom
    (e.symm : C(topologicalProduct N.space T.space, P.space))) d c
  have back : rationalHomologyMap E d c' = c := by
    change (rationalHomologyMap E d) ((rationalHomologyMap (TopCat.ofHom
      (e.symm : C(topologicalProduct N.space T.space, P.space))) d) c) = c
    rw [← LinearMap.comp_apply, ← rationalHomologyMap_comp,
      show TopCat.ofHom (e.symm : C(topologicalProduct N.space T.space, P.space)) ≫ E = 𝟙 _ from by
        apply ConcreteCategory.hom_ext
        intro y
        exact e.apply_symm_apply y,
      rationalHomologyMap_id, LinearMap.id_apply]
  have hc' : c' ≠ 0 := by
    intro h0
    rw [h0, map_zero] at back
    exact hc (by rw [← back, map_zero])
  have topP := Novikov.HomotopySphere.EvenSurgery.Closing.finrank_rationalHomology_top P
  obtain ⟨y⟩ : Nonempty P.space := PathConnectedSpace.nonempty
  have mult := manifoldFundamentalClass_multiple_local P y topP c'
  intro h0
  have comm := rationalCupProduct_gradedComm P.space r d₁ d h'
    (rationalCohomologyMap (E ≫ topologicalProductSnd N.space T.space) r x)
    (rationalCohomologyMap (E ≫ topologicalProductFst N.space T.space) d₁ α)
  have pull : rationalCupProduct P.space d₁ r d h
      (rationalCohomologyMap (E ≫ topologicalProductFst N.space T.space) d₁ α)
      (rationalCohomologyMap (E ≫ topologicalProductSnd N.space T.space) r x) =
        rationalCohomologyMap E d (rationalCrossProductAt N.space T.space d₁ r d h α x) := by
    have comp (s : ℕ) {Z : TopCat.{0}} (g : topologicalProduct N.space T.space ⟶ Z)
        (a : rationalCohomology Z s) :
        rationalCohomologyMap (E ≫ g) s a = rationalCohomologyMap E s (rationalCohomologyMap g s a) :=
      LinearMap.ext fun v => congrArg a (LinearMap.congr_fun (rationalHomologyMap_comp E g s) v)
    rw [comp, comp]
    exact (rationalCupProduct_pullback E d₁ r d h _ _).symm
  have value : rationalCupProduct P.space d₁ r d h
      (rationalCohomologyMap (E ≫ topologicalProductFst N.space T.space) d₁ α)
      (rationalCohomologyMap (E ≫ topologicalProductSnd N.space T.space) r x) c' ≠ 0 := by
    rw [pull]
    change rationalCrossProductAt N.space T.space d₁ r d h α x (rationalHomologyMap E d c') ≠ 0
    rw [back]
    exact hc
  refine value ?_
  rw [mult, map_smul]
  refine smul_eq_zero_of_right _ ?_
  change (rationalCupProduct P.space r d₁ d h'
    (rationalCohomologyMap (E ≫ topologicalProductSnd N.space T.space) r x)
    (rationalCohomologyMap (E ≫ topologicalProductFst N.space T.space) d₁ α))
      P.rationalFundamentalClass = 0 at h0
  rw [comm, LinearMap.smul_apply] at h0
  exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))

end Novikov.WallSurgery.Tori
