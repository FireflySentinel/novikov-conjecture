module

public import Novikov.WallSurgery.Tori.Normal.DoubleMain
public import Novikov.WallSurgery.Tori.Normal.GammaExtension
public import Novikov.WallSurgery.Tori.Normal.NovikovVanishing
public import Novikov.LinearClassifying
public import Novikov.SerreClass.Element.PlaneClass

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix Novikov.PontryaginDef
open scoped Manifold ContDiff unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n r m K : ℕ} {y : StructureRep k n}

theorem frameClass_const_eq_zero {X : Type} [TopologicalSpace X] {q d j : ℕ} (hj : 0 < j)
    (P : Matrix (Fin q) (Fin q) ℝ) (hs : Pᵀ = P) (hi : P * P = P) (ht : P.trace = d)
    {c : LinearStableCochain j} {a : rationalCohomology (TopCat.of X) j}
    (ha : IsFrameClass (d := d) (fun _ : X => P) c a) : a = 0 := by
  have hp : IsProjField d (fun _ : PUnit.{1} => P) :=
    ⟨continuous_const, fun _ => hs, fun _ => hi, fun _ => ht⟩
  obtain ⟨b, hb⟩ := exists_isFrameClass (c := c) hp
  have h := hb.comp (ContinuousMap.const X PUnit.unit)
  rw [IsFrameClass.unique ha h]
  exact Novikov.Serre.cohomologyMap_const PUnit.unit j hj b

theorem south_mem_outerSet (t : Torus n) : southSlice k n t ∈ outerSet k n := by
  change stereoSphere true 0 (Fin.last k) < 15 / 113
  unfold stereoSphere
  rw [ite_eq_left rfl, southFlip_last, map_zero, stereoUp_last, norm_zero]
  norm_num

namespace NormalFraming

variable (Fr : NormalFraming y r m K)

theorem exists_vanishing (k0 : 0 < k) (χ : Disc k ≃ₜ (Fin k → unitInterval))
    (hχ : ∀ u : Disc k, ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 ↔ χ u ∈ Cube.boundary (Fin k))
    (f : C(Torus n, Ω^ (Fin k) (NormalGrass m K) Fr.P₀))
    (F : C(y.manifold, NormalGrass m K)) (hF : ∀ x, F x = f (y.map x).2 (χ (y.map x).1))
    (H : ContinuousMap.HomotopicRel Fr.P F
      {x | ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ = 1}) :
    ∃ Φ : C(Torus n × Torus k, NormalGrass m K), (∀ t u, Φ (t, cubeTorus k u) = f t u) ∧
      ∀ (j : ℕ) (c : LinearStableCochain (4*(j+1))), IsLinearStableCocycle c →
        LinearNormalizedPontryagin j c → ∀ a,
          IsFrameClass (d := n + k + r) (fun w => 1 - (Φ w).1) c a → a = 0 := by
  obtain ⟨Γ, G, Φ, κ, hΓ, hG, ⟨Hr⟩, hΦ, ⟨Hκ⟩⟩ :=
    exists_gammaExtension y Fr.P Fr.P₀ Fr.collar_P χ hχ f F hF H
  refine ⟨Φ, hΦ, fun j c hc hn a ha => ?_⟩
  have proj : IsProjField (k + n + r) (fun z => 1 - (Γ z).1) :=
    ⟨continuous_const.sub (continuous_subtype_val.comp Γ.continuous),
      fun z => (Fr.complement_spec (Γ z)).1, fun z => (Fr.complement_spec (Γ z)).2.1,
      fun z => (Fr.complement_spec (Γ z)).2.2⟩
  choose e₀ he₀ hn₀ using fun i => exists_linearNormalizedPontryagin i
  set e := Function.update e₀ j c with he
  have ec : e j = c := Function.update_self _ _ _
  have hec : ∀ i, IsLinearStableCocycle (e i) := fun i => by
    rcases eq_or_ne i j with rfl | h
    · rw [ec]
      exact hc
    · rw [show e i = e₀ i from Function.update_of_ne h _ _]
      exact he₀ i
  have hen : ∀ i, LinearNormalizedPontryagin i (e i) := fun i => by
    rcases eq_or_ne i j with rfl | h
    · rw [ec]
      exact hn
    · rw [show e i = e₀ i from Function.update_of_ne h _ _]
      exact hn₀ i
  choose α hα using fun i => exists_isFrameClass (c := e i) proj
  obtain ⟨M, hM, h, ho, tp⟩ := Fr.exists_closedManifold k0 Γ hΓ G hG Hr
  have T : ∀ i, IsSmoothTangentPullback M (4*(i+1)-1) (e i)
      (rationalCohomologyMap (TopCat.ofHom h.toFun) (4*(i+1)) (α i)) := fun i =>
    tp (4*(i+1)-1) (e i) (hec i) (α i) (hα i)
  have h0 : ∀ i, rationalCohomologyMap (TopCat.ofHom (southSlice k n)) (4*(i+1)) (α i) = 0 := by
    intro i
    have s : (fun z => 1 - (Γ z).1) ∘ southSlice k n = fun _ => 1 - Fr.P₀.1 := by
      funext t
      change 1 - (Γ (southSlice k n t)).1 = _
      rw [hΓ _ (south_mem_outerSet t)]
    have p := (hα i).comp (southSlice k n)
    rw [s] at p
    exact frameClass_const_eq_zero (by omega) _ (Fr.complement_spec Fr.P₀).1
      (Fr.complement_spec Fr.P₀).2.1 (Fr.complement_spec Fr.P₀).2.2 p
  have zero := eq_zero_of_tangentPullback M hM h ho α e hec hen T h0 j
  have at_j := hα j
  rw [zero, ec] at at_j
  have p := at_j.comp κ
  rw [map_zero] at p
  have hp : IsProjField (k + n + r) (fun q : unitInterval × (Torus n × Torus k) =>
      1 - (Hκ q).1) :=
    ⟨continuous_const.sub (continuous_subtype_val.comp Hκ.continuous),
      fun q => (Fr.complement_spec (Hκ q)).1, fun q => (Fr.complement_spec (Hκ q)).2.1,
      fun q => (Fr.complement_spec (Hκ q)).2.2⟩
  have p0 : IsFrameClass (d := k + n + r) (fun x => 1 - (Hκ (0, x)).1) c 0 := by
    have s : (fun x => 1 - (Hκ (0, x)).1) = (fun z => 1 - (Γ z).1) ∘ κ :=
      funext fun x => by
        rw [show Hκ (0, x) = Γ (κ x) from Hκ.apply_zero x]
        rfl
    rw [s]
    exact p
  have p1 : IsFrameClass (d := k + n + r) (fun x => 1 - (Hκ (1, x)).1) c a := by
    have s : (fun x => 1 - (Hκ (1, x)).1) = fun w => 1 - (Φ w).1 :=
      funext fun x => by rw [show Hκ (1, x) = Φ x from Hκ.apply_one x]
    rw [s, Nat.add_comm k n]
    exact ha
  exact (IsFrameClass.homotopy hp p0 p1).symm

end NormalFraming

end Novikov.WallSurgery.Tori
