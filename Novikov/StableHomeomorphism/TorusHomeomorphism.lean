module

public import Novikov.StableHomeomorphism.Bounded
public import Novikov.StableHomeomorphism.Torus
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

noncomputable section

open Set Filter Topology Matrix

namespace Novikov

theorem continuous_torusProjection (n : ℕ) : Continuous (torusProjection n) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

theorem surjective_torusProjection (n : ℕ) : Function.Surjective (torusProjection n) := by
  intro x
  choose y hy using fun i => QuotientAddGroup.mk_surjective (x i)
  exact ⟨y, funext hy⟩

theorem exists_int_of_torusProjection_eq {n : ℕ} {x y : Fin n → ℝ}
    (h : torusProjection n x = torusProjection n y) (i : Fin n) : ∃ k : ℤ, x i - y i = k := by
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
    (show ((x i - y i : ℝ) : UnitAddCircle) = 0 by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr (congrFun h i))
  exact ⟨k, by rw [← hk, zsmul_eq_mul, mul_one]⟩

theorem torusProjection_add_intCast {n : ℕ} (x : Fin n → ℝ) (m : Fin n → ℤ) :
    torusProjection n (x + fun i => (m i : ℝ)) = torusProjection n x := by
  funext i
  have h : (((m i : ℝ)) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m i, by rw [zsmul_eq_mul, mul_one]⟩
  change ((x i + m i : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [AddCircle.coe_add, h, add_zero]

theorem sub_eq_sub_of_torusProjection_eq {n : ℕ} {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {f g : X → Fin n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, torusProjection n (f x) = torusProjection n (g x)) (x y : X) :
    f x - g x = f y - g y := by
  funext i
  exact eq_of_integer_valued (f := fun z => f z i - g z i)
    (((continuous_apply i).comp hf).sub ((continuous_apply i).comp hg))
    (fun z => exists_int_of_torusProjection_eq (h z) i) x y

theorem exists_torusProjection_lift {n : ℕ} (f : C(Fin n → ℝ, UnitAddTorus (Fin n)))
    (x₀ y₀ : Fin n → ℝ) (h₀ : torusProjection n y₀ = f x₀) :
    ∃ F : C(Fin n → ℝ, Fin n → ℝ), F x₀ = y₀ ∧ ∀ x, torusProjection n (F x) = f x := by
  have h : ∀ i, ∃ F : C(Fin n → ℝ, ℝ), F x₀ = y₀ i ∧
      ((↑) : ℝ → UnitAddCircle) ∘ F = fun x => f x i := by
    intro i
    exact ((AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
      ⟨fun x => f x i, (continuous_apply i).comp f.continuous⟩ x₀ (y₀ i)
      (congrFun h₀ i)).exists
  choose F hF0 hF using h
  exact ⟨ContinuousMap.pi F, funext hF0, fun x => funext fun i => congrFun (hF i) x⟩

theorem exists_homeomorph_torusProjection_lift {n : ℕ}
    (h : UnitAddTorus (Fin n) ≃ₜ UnitAddTorus (Fin n)) :
    ∃ H : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), ∀ x, torusProjection n (H x) = h (torusProjection n x) := by
  obtain ⟨a, ha⟩ := surjective_torusProjection n (h (torusProjection n 0))
  obtain ⟨F, hF0, hF⟩ := exists_torusProjection_lift
    ⟨h ∘ torusProjection n, h.continuous.comp (continuous_torusProjection n)⟩ 0 a ha
  obtain ⟨G, hG0, hG⟩ := exists_torusProjection_lift
    ⟨h.symm ∘ torusProjection n, h.symm.continuous.comp (continuous_torusProjection n)⟩ a 0
    (by
      change torusProjection n 0 = h.symm (torusProjection n a)
      rw [ha, h.symm_apply_apply])
  change ∀ x, torusProjection n (F x) = h (torusProjection n x) at hF
  change ∀ x, torusProjection n (G x) = h.symm (torusProjection n x) at hG
  have hGF : ∀ x, G (F x) = x := by
    intro x
    have h1 := sub_eq_sub_of_torusProjection_eq (f := fun x => G (F x)) (g := fun x => x)
      (G.continuous.comp F.continuous) continuous_id
      (fun x => by rw [hG, hF, h.symm_apply_apply]) x 0
    rw [hF0, hG0, sub_self] at h1
    exact sub_eq_zero.mp h1
  have hFG : ∀ x, F (G x) = x := by
    intro x
    have h1 := sub_eq_sub_of_torusProjection_eq (f := fun x => F (G x)) (g := fun x => x)
      (F.continuous.comp G.continuous) continuous_id
      (fun x => by rw [hF, hG, h.apply_symm_apply]) x a
    rw [hG0, hF0, sub_self] at h1
    exact sub_eq_zero.mp h1
  exact ⟨{ toFun := F, invFun := G, left_inv := hGF, right_inv := hFG,
           continuous_toFun := F.continuous, continuous_invFun := G.continuous }, hF⟩

theorem exists_matrix_of_torusProjection_lift {n : ℕ}
    {h : UnitAddTorus (Fin n) → UnitAddTorus (Fin n)} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hH : Continuous H) (hl : ∀ x, torusProjection n (H x) = h (torusProjection n x)) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, ∀ (x : Fin n → ℝ) (m : Fin n → ℤ),
      H (x + fun i => (m i : ℝ)) = H x + fun i => ((A *ᵥ m) i : ℝ) := by
  have hstep : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ),
      H (x + fun i => (m i : ℝ)) - H x = H (0 + fun i => (m i : ℝ)) - H 0 := by
    intro x m
    exact sub_eq_sub_of_torusProjection_eq
      (f := fun x => H (x + fun i => (m i : ℝ))) (g := H)
      (hH.comp (continuous_id.add continuous_const)) hH
      (fun x => by rw [hl, hl, torusProjection_add_intCast]) x 0
  have hint : ∀ (m : Fin n → ℤ) (i : Fin n),
      ∃ k : ℤ, (H (0 + fun i => (m i : ℝ)) - H 0) i = k := by
    intro m i
    exact exists_int_of_torusProjection_eq
      (by rw [hl, hl, torusProjection_add_intCast]) i
  choose φ hφ using hint
  have hφ' : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ),
      H (x + fun i => (m i : ℝ)) = H x + fun i => (φ m i : ℝ) := by
    intro x m
    have h1 : (fun i => (φ m i : ℝ)) = H (x + fun i => (m i : ℝ)) - H x := by
      rw [hstep x m]
      exact funext fun i => (hφ m i).symm
    rw [h1]
    abel
  have hadd : ∀ m m' : Fin n → ℤ, φ (m + m') = φ m + φ m' := by
    intro m m'
    have h1 : H (0 + fun i => ((m + m') i : ℝ)) =
        H 0 + (fun i => (φ m i : ℝ)) + fun i => (φ m' i : ℝ) := by
      have h2 : (0 + fun i => ((m + m') i : ℝ)) =
          (0 + fun i => (m i : ℝ)) + fun i => (m' i : ℝ) := by
        funext i
        simp
      rw [h2, hφ', hφ']
    rw [hφ'] at h1
    funext i
    have h3 := congrFun h1 i
    simp only [Pi.add_apply] at h3 ⊢
    exact_mod_cast (show (φ (m + m') i : ℝ) = φ m i + φ m' i by linarith)
  let Φ : (Fin n → ℤ) →+ (Fin n → ℤ) := AddMonoidHom.mk' φ hadd
  refine ⟨LinearMap.toMatrix' Φ.toIntLinearMap, fun x m => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact hφ' x m

theorem exists_stableOrReflected_torusProjection_lift {n : ℕ} [NeZero n]
    (h : UnitAddTorus (Fin n) ≃ₜ UnitAddTorus (Fin n)) :
    ∃ H ∈ stableOrReflectedHomeomorphs n,
      ∀ x, torusProjection n (H x) = h (torusProjection n x) := by
  obtain ⟨H, hH⟩ := exists_homeomorph_torusProjection_lift h
  refine ⟨H, ?_, hH⟩
  have hH' : ∀ x, torusProjection n (H.symm x) = h.symm (torusProjection n x) := by
    intro x
    apply h.injective
    rw [← hH, H.apply_symm_apply, h.apply_symm_apply]
  obtain ⟨A, hA⟩ := exists_matrix_of_torusProjection_lift (h := h) H.continuous hH
  obtain ⟨B, hB⟩ := exists_matrix_of_torusProjection_lift (h := h.symm) H.symm.continuous hH'
  have hBA : B * A = 1 := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    set m : Fin n → ℤ := Pi.single j 1 with hm
    have h1 := hB (H 0) (A *ᵥ m)
    rw [← hA, H.symm_apply_apply, H.symm_apply_apply, zero_add] at h1
    funext i
    rw [one_mulVec, ← mulVec_mulVec]
    have h2 := congrFun h1 i
    rw [Pi.add_apply, Pi.zero_apply, zero_add] at h2
    exact_mod_cast h2.symm
  set M : Matrix (Fin n) (Fin n) ℝ := A.map (Int.castRingHom ℝ) with hM
  have hMdet : M.det ≠ 0 := by
    have h1 : (B.map (Int.castRingHom ℝ)) * M = 1 := by
      rw [hM, ← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.det_ne_zero_of_left_inverse h1
  obtain ⟨g, hg, hgM⟩ := exists_mem_stableOrReflected_mulVec M hMdet
  set F : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := H.trans g.symm with hF
  have hcast : ∀ m : Fin n → ℤ, M *ᵥ (fun i => (m i : ℝ)) = fun i => ((A *ᵥ m) i : ℝ) := by
    intro m
    funext i
    exact ((Int.castRingHom ℝ).map_mulVec A m i).symm
  have hper : ∀ (x : Fin n → ℝ) (m : Fin n → ℤ),
      F (x + fun i => (m i : ℝ)) = F x + fun i => (m i : ℝ) := by
    intro x m
    change g.symm (H (x + fun i => (m i : ℝ))) = g.symm (H x) + fun i => (m i : ℝ)
    rw [g.symm_apply_eq, hgM, mulVec_add, ← hgM, g.apply_symm_apply, hcast, hA]
  have hbdd : ∃ C, ∀ x, ‖F x - x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun x => F x - x) (F.continuous.sub continuous_id).continuousOn
    refine ⟨C, fun x => ?_⟩
    set y : Fin n → ℝ := fun i => Int.fract (x i) with hy
    have hx : x = y + fun i => ((⌊x i⌋ : ℤ) : ℝ) :=
      funext fun i => (Int.fract_add_floor (x i)).symm
    have h1 : F x - x = F y - y := by
      conv_lhs => rw [hx]
      rw [hper]
      abel
    rw [h1]
    exact hC y ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  obtain ⟨C, hC⟩ := hbdd
  have hFs : IsStableHomeomorph F := isStableHomeomorph_of_bounded F hC
  have hHF : H = g * F :=
    Homeomorph.ext fun x => (g.apply_symm_apply (H x)).symm
  rw [hHF]
  exact mul_mem hg
    ((le_sup_left : stableHomeomorphs (Fin n → ℝ) ≤ stableOrReflectedHomeomorphs n) hFs)

end Novikov
