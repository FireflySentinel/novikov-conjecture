module

public import Novikov.WallSurgery.Tori.Normal.NovikovSlice

@[expose] public section

noncomputable section

open CategoryTheory Set Function Module
open Novikov.PontryaginDef
open scoped TensorProduct

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

def sphereCoords (k : ℕ) : C(HandleSphere (k+1), puncturedSpace (Fin (k+1) → ℝ)) :=
  ⟨fun x => ⟨fun i => x.1 i, fun h => by
      have h0 : x.1 = 0 := PiLp.ext fun i => congrFun h i
      have h1 := mem_sphere_zero_iff_norm.1 x.2
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1⟩,
    (continuous_pi fun i => (PiLp.continuous_apply 2 (fun _ : Fin (k+1) => ℝ) i).comp
      continuous_subtype_val).subtype_mk _⟩

def sphereNormalize (k : ℕ) : C(puncturedSpace (Fin (k+1) → ℝ), HandleSphere (k+1)) :=
  ⟨fun y => ⟨‖WithLp.toLp 2 y.1‖⁻¹ • WithLp.toLp 2 y.1,
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm fun h =>
        y.2 (congrArg WithLp.ofLp h))⟩, by
    have h : Continuous fun y : puncturedSpace (Fin (k+1) → ℝ) =>
        (WithLp.toLp 2 y.1 : EuclideanSpace ℝ (Fin (k+1))) :=
      (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
    exact ((h.norm.inv₀ fun y => norm_ne_zero_iff.2 fun e =>
      y.2 (congrArg WithLp.ofLp e)).smul h).subtype_mk _⟩

def sphereToPunctured (k : ℕ) :
    ContinuousMap.HomotopyEquiv (HandleSphere (k+1)) (puncturedSpace (Fin (k+1) → ℝ)) where
  toFun := sphereCoords k
  invFun := sphereNormalize k
  left_inv := by
    have e : (sphereNormalize k).comp (sphereCoords k) = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun x => Subtype.ext ?_
      change ‖x.1‖⁻¹ • x.1 = x.1
      rw [mem_sphere_zero_iff_norm.1 x.2, inv_one, one_smul]
    rw [e]
  right_inv := by
    have hpos (t : unitInterval) (y : puncturedSpace (Fin (k+1) → ℝ)) :
        (t : ℝ) + (1 - (t : ℝ)) * ‖WithLp.toLp 2 y.1‖⁻¹ ≠ 0 := by
      have h : 0 < ‖WithLp.toLp 2 y.1‖⁻¹ :=
        inv_pos.2 (norm_pos_iff.2 fun e => y.2 (congrArg WithLp.ofLp e))
      rcases eq_or_lt_of_le t.2.1 with h0 | h0
      · rw [← h0, zero_add, sub_zero, one_mul]
        exact h.ne'
      · exact (add_pos_of_pos_of_nonneg h0 (mul_nonneg (sub_nonneg.2 t.2.2) h.le)).ne'
    have hc : Continuous fun z : unitInterval × puncturedSpace (Fin (k+1) → ℝ) =>
        ‖WithLp.toLp 2 z.2.1‖⁻¹ := by
      have h : Continuous fun z : unitInterval × puncturedSpace (Fin (k+1) → ℝ) =>
          (WithLp.toLp 2 z.2.1 : EuclideanSpace ℝ (Fin (k+1))) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.comp continuous_snd)
      exact h.norm.inv₀ fun z => norm_ne_zero_iff.2 fun e => z.2.2 (congrArg WithLp.ofLp e)
    refine ⟨{ toFun := fun z => ⟨((z.1 : ℝ) + (1 - (z.1 : ℝ)) * ‖WithLp.toLp 2 z.2.1‖⁻¹) • z.2.1,
                smul_ne_zero (hpos z.1 z.2) z.2.2⟩
              continuous_toFun := by
                have ht : Continuous fun z : unitInterval × puncturedSpace (Fin (k+1) → ℝ) =>
                    (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
                exact ((ht.add ((continuous_const.sub ht).mul hc)).smul
                  (continuous_subtype_val.comp continuous_snd)).subtype_mk _
              map_zero_left := fun y => Subtype.ext ?_
              map_one_left := fun y => Subtype.ext ?_ }⟩
    · refine funext fun i => ?_
      change (((0 : unitInterval) : ℝ) + (1 - ((0 : unitInterval) : ℝ)) *
        ‖WithLp.toLp 2 y.1‖⁻¹) * y.1 i = ‖WithLp.toLp 2 y.1‖⁻¹ * y.1 i
      rw [Set.Icc.coe_zero, zero_add, sub_zero, one_mul]
    · refine funext fun i => ?_
      change (((1 : unitInterval) : ℝ) + (1 - ((1 : unitInterval) : ℝ)) *
        ‖WithLp.toLp 2 y.1‖⁻¹) * y.1 i = y.1 i
      rw [Set.Icc.coe_one, sub_self, zero_mul, add_zero, one_mul]

def sphereProductPointEquiv (k j : ℕ) :
    rationalHomology (TopCat.of (SphereProduct k 0)) j ≃ₗ[ℚ]
      rationalHomology (TopCat.of (HandleSphere (k+1))) j :=
  rationalHomologyEquivOfHomotopy (X := TopCat.of (SphereProduct k 0))
    (Y := TopCat.of (HandleSphere (k+1)))
    (Homeomorph.uniqueProd (Torus 0) (HandleSphere (k+1))).toHomotopyEquiv j

theorem finiteDimensional_sphere_homology (k j : ℕ) :
    FiniteDimensional ℚ (rationalHomology (TopCat.of (HandleSphere (k+1))) j) := by
  have : FiniteDimensional ℚ (rationalHomology (TopCat.of (SphereProduct k 0)) j) :=
    (sphereProductOriented k 0).rationalHomology_finiteDimensional j
  exact Module.Finite.equiv (sphereProductPointEquiv k j)

theorem exists_sphereGenerator (m : ℕ) :
    ∃ v : rationalCohomology (TopCat.of (HandleSphere (m+1+1))) (m+1),
      (∀ w : rationalCohomology (TopCat.of (HandleSphere (m+1+1))) 0,
        ∃ c : ℚ, w = c • rationalCohomologyUnit _) ∧
      (∀ w : rationalCohomology (TopCat.of (HandleSphere (m+1+1))) (m+1), ∃ d : ℚ, w = d • v) ∧
      ∀ j, j ≠ 0 → j ≠ m+1 → ∀ w : rationalCohomology (TopCat.of (HandleSphere (m+1+1))) j,
        w = 0 := by
  have htop : finrank ℚ (rationalHomology (TopCat.of (HandleSphere (m+1+1))) (m+1)) = 1 := by
    have e := (rationalHomologyEquivOfHomotopy (X := TopCat.of (HandleSphere (m+1+1)))
      (Y := puncturedEuclideanSpace (m+2)) (sphereToPunctured (m+1)) (m+1)).trans
        (puncturedEuclideanTopHomologyEquiv m)
    rw [e.finrank_eq, finrank_self]
  have := finiteDimensional_sphere_homology (m+1) (m+1)
  have := finiteDimensional_sphere_homology (m+1) 0
  have htopc : finrank ℚ (rationalCohomology (TopCat.of (HandleSphere (m+1+1))) (m+1)) = 1 :=
    Subspace.dual_finrank_eq.trans htop
  have hzero : finrank ℚ (rationalCohomology (TopCat.of (HandleSphere (m+1+1))) 0) = 1 := by
    refine Subspace.dual_finrank_eq.trans ?_
    have : FiniteDimensional ℚ (rationalHomology (TopCat.of (SphereProduct (m+1) 0)) (m+1)) :=
      (sphereProductOriented (m+1) 0).rationalHomology_finiteDimensional (m+1)
    have : FiniteDimensional ℚ (rationalHomology (TopCat.of (SphereProduct (m+1) 0)) 0) :=
      (sphereProductOriented (m+1) 0).rationalHomology_finiteDimensional 0
    have hPD : finrank ℚ (rationalCohomology (TopCat.of (SphereProduct (m+1) 0)) 0) =
        finrank ℚ (Module.Dual ℚ
          (rationalCohomology (TopCat.of (SphereProduct (m+1) 0)) (m+1))) :=
      (rationalManifoldPairingEquiv (sphereProductOriented (m+1) 0) 0 (m+1) (by omega)).finrank_eq
    rw [← (sphereProductPointEquiv (m+1) 0).finrank_eq,
      ← Subspace.dual_finrank_eq (K := ℚ)
        (V := rationalHomology (TopCat.of (SphereProduct (m+1) 0)) 0)]
    refine hPD.trans ?_
    have : FiniteDimensional ℚ (rationalCohomology (TopCat.of (SphereProduct (m+1) 0)) (m+1)) :=
      inferInstanceAs (FiniteDimensional ℚ (Module.Dual ℚ
        (rationalHomology (TopCat.of (SphereProduct (m+1) 0)) (m+1))))
    refine Subspace.dual_finrank_eq.trans ?_
    refine Subspace.dual_finrank_eq.trans ?_
    rw [(sphereProductPointEquiv (m+1) (m+1)).finrank_eq, htop]
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 htopc
  have hunit : rationalCohomologyUnit (TopCat.of (HandleSphere (m+1+1))) ≠ 0 := by
    intro h
    refine hv0 ?_
    have e := rationalCupProduct_unit_right (TopCat.of (HandleSphere (m+1+1))) (m+1) v
    rw [h, cup_zero_right] at e
    exact e.symm
  refine ⟨v, fun w => ?_, fun w => ?_, fun j hj0 hj w => ?_⟩
  · obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hzero hunit w
    exact ⟨c, hc.symm⟩
  · obtain ⟨d, hd⟩ := hv w
    exact ⟨d, hd.symm⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
    have : Subsingleton (rationalHomology (TopCat.of (HandleSphere (m+1+1))) (i+1)) := by
      have := ModuleCat.subsingleton_of_isZero (puncturedEuclideanHomologyOffTop (m+1) i hj)
      exact (rationalHomologyEquivOfHomotopy (X := TopCat.of (HandleSphere (m+1+1)))
        (Y := puncturedEuclideanSpace (m+2)) (sphereToPunctured (m+1)) (i+1)).toEquiv.subsingleton
    exact LinearMap.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero]

end Novikov.WallSurgery.Tori
