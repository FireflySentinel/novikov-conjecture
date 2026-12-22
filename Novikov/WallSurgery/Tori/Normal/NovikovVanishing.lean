module

public import Novikov.WallSurgery.Tori.Normal.ClassifyingRetract
public import Novikov.WallSurgery.Tori.Normal.NovikovSlices

@[expose] public section

noncomputable section

open CategoryTheory Set Function
open Novikov.PontryaginDef

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

theorem eq_zero_of_tangentPullback {k n : ℕ} (M : ClosedOrientedManifold.{0} (k + n))
    (hM : PontryaginDef.IsSmoothAtlas M)
    (h : ContinuousMap.HomotopyEquiv M.space (sphereProductOriented k n).space)
    (ho : OrientationPreserving (sphereProductOriented k n) M h)
    (α : ∀ j : ℕ, rationalCohomology (TopCat.of (SphereProduct k n)) (4*(j+1)))
    (c : ∀ j : ℕ, LinearStableCochain (4*(j+1))) (hc : ∀ j, IsLinearStableCocycle (c j))
    (hn : ∀ j, LinearNormalizedPontryagin j (c j))
    (hT : ∀ j, IsSmoothTangentPullback M (4*(j+1)-1) (c j)
      (rationalCohomologyMap (TopCat.ofHom h.toFun) (4*(j+1)) (α j)))
    (h0 : ∀ j, rationalCohomologyMap (TopCat.ofHom (southSlice k n)) (4*(j+1)) (α j) = 0) :
    ∀ j, α j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let p : ∀ l : Fin (j+1),
        rationalCohomology (TopCat.of (SphereProduct k n)) (4*(l.val+1)) := fun l => α l.val
    have hβ : hirzebruchClassFromPontryagin (TopCat.of (SphereProduct k n)) (j+1) (j+1) p = 0 := by
      by_cases hd : 4*(j+1) ≤ k+n
      swap
      · exact eq_zero_of_dim_lt (sphereProductOriented k n) (by omega) _
      refine eq_zero_of_slices k n (4*(j+1)) (k+n - 4*(j+1)) (by omega) _ ?_ fun z => ?_
      · have e : (fun i : Fin (j+1) =>
            rationalCohomologyMap (TopCat.ofHom (southSlice k n)) (4*(i.val+1)) (p i)) =
              fun _ => 0 := funext fun i => h0 i.val
        rw [hirzebruchClassFromPontryagin_pullback (TopCat.ofHom (southSlice k n)), e]
        exact hirzebruch_zero _ _ j
      let β : rationalCohomology (sphereProductOriented k n).space (4*(j+1)) :=
        hirzebruchClassFromPontryagin (sphereProductOriented k n).space (j+1) (j+1) p
      let hm : M.space ⟶ (sphereProductOriented k n).space := TopCat.ofHom h.toFun
      let f : (sphereProductOriented k n).space ⟶ classifyingSpace (FreeAbelian n) :=
        TopCat.ofHom ((torusClassifying n).comp
          (⟨Prod.fst, continuous_fst⟩ : C(SphereProduct k n, Torus n)))
      let x : rationalCohomology (classifyingSpace (FreeAbelian n)) (k+n - 4*(j+1)) :=
        rationalCohomologyMap (TopCat.ofHom (classifyingRetraction n)) _ z
      have hL0 : IsSmoothHirzebruchLClass (sphereProductOriented k n) (j+1) 0 :=
        ⟨fun _ => 0, fun l =>
          isSmoothRationalPontryagin_sphereProduct k n l.val (c l.val) (hc _) (hn _),
          (hirzebruch_zero (TopCat.of (SphereProduct k n)) (j+1) j).symm⟩
      have hL' : IsSmoothHirzebruchLClass M (j+1) (rationalCohomologyMap hm (4*(j+1)) β) :=
        ⟨fun l => rationalCohomologyMap hm _ (α l.val),
          fun l => ⟨c l.val, hc _, hn _, hT l.val⟩,
          hirzebruchClassFromPontryagin_pullback hm (j+1) (j+1) p⟩
      have N := (smoothNovikov (FreeAbelian n) (k+n) (sphereProductOriented k n) M
        (isSmoothAtlas_sphereProductOriented k n) hM h ho f (j+1) hd x).2.2 0 _ hL0 hL'
      change rationalCupProduct M.space (k+n - 4*(j+1)) (4*(j+1)) (k+n) (by omega)
          (rationalCohomologyMap (hm ≫ f) _ x) (rationalCohomologyMap hm _ β)
          M.rationalFundamentalClass =
        rationalCupProduct (sphereProductOriented k n).space (k+n - 4*(j+1)) (4*(j+1)) (k+n)
          (by omega) (rationalCohomologyMap f _ x) 0
          (sphereProductOriented k n).rationalFundamentalClass at N
      have N₀ : rationalCupProduct M.space (k+n - 4*(j+1)) (4*(j+1)) (k+n) (by omega)
          (rationalCohomologyMap hm _ (rationalCohomologyMap f _ x))
          (rationalCohomologyMap hm _ β) M.rationalFundamentalClass = 0 := by
        rw [← cohomologyMap_comp]
        refine N.trans ?_
        rw [cup_zero_right]
        rfl
      rw [← rationalCupProduct_pullback] at N₀
      have key : rationalCupProduct (sphereProductOriented k n).space (k+n - 4*(j+1)) (4*(j+1))
          (k+n) (by omega) (rationalCohomologyMap f _ x) β
          (sphereProductOriented k n).rationalFundamentalClass = 0 := by
        rw [← ClosedOrientedManifold.orientationPreserving_rational
          (sphereProductOriented k n) M h ho]
        exact N₀
      have hx : rationalCohomologyMap f (k+n - 4*(j+1)) x =
          rationalCohomologyMap (topologicalProductFst (TopCat.of (Torus n))
            (TopCat.of (HandleSphere (k+1)))) (k+n - 4*(j+1)) z := by
        let tc : TopCat.of (Torus n) ⟶ classifyingSpace (FreeAbelian n) :=
          TopCat.ofHom (torusClassifying n)
        have hz : rationalCohomologyMap tc (k+n - 4*(j+1)) x = z := by
          refine (cohomologyMap_comp tc (TopCat.ofHom (classifyingRetraction n)) _ z).symm.trans ?_
          refine (Novikov.HomotopySphere.rationalCohomologyMap_homotopic (classifyingRetraction_comp_homotopic n) _ z).trans ?_
          exact cohomologyMap_id _ _ z
        exact (cohomologyMap_comp (topologicalProductFst (TopCat.of (Torus n))
          (TopCat.of (HandleSphere (k+1)))) tc _ x).trans (congrArg _ hz)
      rw [hx] at key
      exact key
    have H := hirzebruchClasses_determinePontryagin (TopCat.of (SphereProduct k n)) (j+1) p
      (fun _ => 0) (fun l => by
        by_cases hl : l.val = j
        · rw [hl]
          exact hβ.trans (hirzebruch_zero _ _ j).symm
        · exact hirzebruch_congr_low _ _ _ _ _ fun i hi => ih i.val (by omega))
      ⟨j, Nat.lt_succ_self j⟩
    exact H

end Novikov.WallSurgery.Tori
