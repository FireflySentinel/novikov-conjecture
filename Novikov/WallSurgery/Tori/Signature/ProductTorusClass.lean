module

public import Novikov.WallSurgery.Tori.Signature.Invariant
public import Novikov.WallSurgery.Tori.Normal.TorusManifold
public import Novikov.HomotopySphere.EvenSurgery.Closing.Form
public import Novikov.SingularCrossProductAlgebra
public import Novikov.ContractibleHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Function Topology Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

def circleProduct (X : TopCat.{0}) : (p : ℕ) → (Fin p → C(X, AddCircle (1 : ℝ))) →
    rationalCohomology X p
  | 0, _ => rationalCohomologyUnit X
  | p + 1, f => rationalCupProduct X 1 p (p + 1) (Nat.add_comm 1 p)
      (rationalCohomologyMap (Y := TopCat.of (AddCircle (1 : ℝ))) (TopCat.ofHom (f 0)) 1
        circleClass) (circleProduct X p (f ∘ Fin.succ))

theorem torusClass_eq_circleProduct {n : ℕ} (l : List (Fin n)) :
    torusClass l = circleProduct (TopCat.of (Torus n)) l.length
      (fun j => (torusCoordinate n (l.get j)).hom) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change rationalCupProduct _ 1 l.length _ _ _ (torusClass l) = _
    rw [ih]
    rfl

theorem circleProduct_pullback {X Y : TopCat.{0}} (g : X ⟶ Y) (p : ℕ)
    (f : Fin p → C(Y, AddCircle (1 : ℝ))) :
    rationalCohomologyMap g p (circleProduct Y p f) =
      circleProduct X p (fun j => (f j).comp g.hom) := by
  induction p with
  | zero => exact rationalCohomologyUnit_pullback g
  | succ p ih =>
    refine (rationalCupProduct_pullback _ _ _ _ _ _ _).trans ?_
    refine congrArg₂ (rationalCupProduct X 1 p (p + 1) (Nat.add_comm 1 p)) ?_ (ih (f ∘ Fin.succ))
    exact LinearMap.ext fun v => (congrArg circleClass (LinearMap.congr_fun
      (rationalHomologyMap_comp g (TopCat.ofHom (f 0)) 1) v)).symm

theorem rationalCohomologyMap_const_one {X : TopCat.{0}} (c : AddCircle (1 : ℝ))
    (a : rationalCohomology (TopCat.of (AddCircle (1 : ℝ))) 1) :
    rationalCohomologyMap (X := X) (Y := TopCat.of (AddCircle (1 : ℝ)))
      (TopCat.ofHom (ContinuousMap.const X c)) 1 a = 0 := by
  let u : X ⟶ TopCat.of PUnit.{1} := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let v : TopCat.of PUnit.{1} ⟶ TopCat.of (AddCircle (1 : ℝ)) :=
    TopCat.ofHom (ContinuousMap.const PUnit c)
  have zero : Subsingleton (rationalHomology (TopCat.of PUnit.{1}) 1) :=
    ModuleCat.isZero_iff_subsingleton.mp (contractibleHomologySuccIsZero _ 0)
  refine LinearMap.ext fun z => ?_
  change a (rationalHomologyMap (u ≫ v) 1 z) = 0
  rw [rationalHomologyMap_comp, LinearMap.comp_apply,
    Subsingleton.elim (rationalHomologyMap u 1 z) 0, map_zero, map_zero]

theorem circleProduct_eq_zero_of_const (X : TopCat.{0}) (p : ℕ)
    (f : Fin p → C(X, AddCircle (1 : ℝ))) (j : Fin p) (c : AddCircle (1 : ℝ))
    (h : f j = ContinuousMap.const X c) : circleProduct X p f = 0 := by
  induction p with
  | zero => exact j.elim0
  | succ p ih =>
    change rationalCupProduct X 1 p (p + 1) _ _ (circleProduct X p (f ∘ Fin.succ)) = 0
    cases j using Fin.cases with
    | zero =>
      rw [h, rationalCohomologyMap_const_one]
      exact LinearMap.congr_fun (map_zero (rationalCupBilinear X 1 p (p + 1) (Nat.add_comm 1 p))) _
    | succ j =>
      rw [ih (f ∘ Fin.succ) j h]
      exact map_zero (rationalCupBilinear X 1 p (p + 1) (Nat.add_comm 1 p) _)

theorem circleClass_ne_zero : circleClass ≠ 0 := by
  have : PathConnectedSpace (Torus 1) := inferInstance
  have : PathConnectedSpace (torusManifold 1).space := this
  have top := Novikov.HomotopySphere.EvenSurgery.Closing.finrank_rationalHomology_top (torusManifold 1)
  let e : TopCat.of (Torus 1) ≃ₜ TopCat.of (AddCircle (1 : ℝ)) :=
    Homeomorph.funUnique (Fin 1) (AddCircle (1 : ℝ))
  have r : finrank ℚ (rationalHomology (TopCat.of (AddCircle (1 : ℝ))) 1) = 1 :=
    (rationalHomologyEquivOfHomotopy e.toHomotopyEquiv 1).finrank_eq.symm.trans top
  have : ∃ x : rationalCohomology (TopCat.of (AddCircle (1 : ℝ))) 1, x ≠ 0 := by
    have : Nontrivial (rationalHomology (TopCat.of (AddCircle (1 : ℝ))) 1) :=
      nontrivial_of_finrank_eq_succ r
    obtain ⟨z, hz⟩ := exists_ne (0 : rationalHomology (TopCat.of (AddCircle (1 : ℝ))) 1)
    obtain ⟨x, hx⟩ : ∃ x : Module.Dual ℚ (rationalHomology (TopCat.of (AddCircle (1 : ℝ))) 1),
        x z ≠ 0 := by
      by_contra h
      push Not at h
      exact hz ((Module.forall_dual_apply_eq_zero_iff ℚ z).mp h)
    exact ⟨x, fun e => hx (by rw [e, LinearMap.zero_apply])⟩
  exact Classical.epsilon_spec this

theorem circleProduct_coordinates_ne_zero (p : ℕ) :
    circleProduct (TopCat.of (Torus p)) p
      (fun j => (torusCoordinate p j).hom) ≠ 0 := by
  induction p with
  | zero =>
    intro h
    have u : rationalCohomologyUnit pointSpace = 0 := by
      have k := congrArg (rationalCohomologyMap (X := pointSpace) (Y := TopCat.of (Torus 0))
        (TopCat.ofHom (ContinuousMap.const pointSpace (0 : Torus 0))) 0) h
      rw [map_zero] at k
      exact (rationalCohomologyUnit_pullback _).symm.trans k
    have one := rationalCohomologyUnit_pointRationalClass
    rw [u, LinearMap.zero_apply] at one
    exact zero_ne_one one
  | succ p ih =>
    intro h
    let A := TopCat.of (AddCircle (1 : ℝ))
    let B := TopCat.of (Torus p)
    let g : topologicalProduct A B ⟶ TopCat.of (Torus (p + 1)) :=
      TopCat.ofHom ⟨fun x => Fin.cons (α := fun _ => AddCircle (1 : ℝ)) x.1 x.2,
        Continuous.finCons continuous_fst continuous_snd⟩
    have k := congrArg (rationalCohomologyMap g (p + 1)) h
    rw [map_zero, circleProduct_pullback] at k
    have e : circleProduct (topologicalProduct A B) (p + 1)
        (fun j => ((torusCoordinate (p + 1) j).hom).comp g.hom) =
          rationalCrossProductAt A B 1 p (p + 1) (Nat.add_comm 1 p) circleClass
            (circleProduct B p (fun j => (torusCoordinate p j).hom)) := by
      unfold rationalCrossProductAt
      rw [circleProduct_pullback]
      rfl
    rw [e] at k
    obtain ⟨a, ha⟩ : ∃ a, circleClass a ≠ 0 := by
      by_contra hc
      push Not at hc
      exact circleClass_ne_zero (LinearMap.ext hc)
    obtain ⟨b, hb⟩ : ∃ b, circleProduct B p (fun j => (torusCoordinate p j).hom) b ≠ 0 := by
      by_contra hc
      push Not at hc
      exact ih (LinearMap.ext hc)
    have pair := rationalCrossProduct_pairingAt A B 1 p (p + 1) (Nat.add_comm 1 p) circleClass
      (circleProduct B p (fun j => (torusCoordinate p j).hom)) a b
    rw [k, LinearMap.zero_apply] at pair
    exact mul_ne_zero ha hb pair.symm

end Novikov.WallSurgery.Tori
