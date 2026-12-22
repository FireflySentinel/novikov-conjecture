module

public import Novikov.WallSurgery.Odd.FingerFlatFiber

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover deckAction)
open Novikov.LefschetzDuality (translate)
open scoped RealInnerProductSpace Classical

namespace Novikov.WallSurgery.Odd

universe u v

section Setting

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z} {f H : ι → FramedTube U P.map k}
  {i j : ι} {a : π} {ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
  {m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)} {r σ κ : ℝ}
  {x1 z1 : EuclideanSpace ℝ (Fin k)} {e' : EuclideanSpace ℝ (Fin k)}

variable {ε : ℤˣ} {c : ℝ} (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e')

include D

theorem flat_fiber_shift (c0 : 0 < c) (B : C(S, S))
    (start : ∀ u, ℓ (flatShift σ x1 c u, flatTime c u) ≠ 0)
    (mid : ∀ u, ℓ (σ • ballSquash (c • initCoords k u.1), flatTime c u) ≠ 0)
    (q0 q1 : C(S, S × F₁))
    (h0 : ∀ u, q0 u = (B u, ℓ (flatShift σ x1 c u, flatTime c u)))
    (h1 : ∀ u, q1 u = (B u, ℓ (σ • ballSquash (c • initCoords k u.1), flatTime c u))) :
    fiberClass H i a D.straight q0 (fun u => by rw [h0]; exact start u) =
      fiberClass H i a D.straight q1 (fun u => by rw [h1]; exact mid u) := by
  have cB : Continuous fun p : unitInterval × S =>
      σ • ballSquash (c • initCoords k p.2.1) :=
    (continuous_ballSquash_init.comp (continuous_const.prodMk continuous_snd)).const_smul σ
  have cF : Continuous fun p : unitInterval × S => fingerTime (3 + c * lastCoord k p.2.1) :=
    continuous_fingerTime_last.comp (continuous_const.prodMk continuous_snd)
  have cT : Continuous fun p : unitInterval × S => flatTime c p.2 :=
    continuous_flatTime.comp (continuous_const.prodMk continuous_snd)
  have cX : Continuous fun p : unitInterval × S => σ • ballSquash (c • initCoords k p.2.1) +
      ((1 - (p.1 : ℝ)) * (1 - fingerTime (3 + c * lastCoord k p.2.1) / 3)) • x1 :=
    cB.add (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_const.sub (cF.div_const 3))).smul continuous_const)
  refine fiberClass_homotopy D.straight q0 q1 _ _ ⟨fun p => (B p.2,
    ℓ (σ • ballSquash (c • initCoords k p.2.1) +
      ((1 - (p.1 : ℝ)) * (1 - fingerTime (3 + c * lastCoord k p.2.1) / 3)) • x1,
      flatTime c p.2)),
    (B.continuous.comp continuous_snd).prodMk (ℓ.continuous.comp (cX.prodMk cT))⟩
    (fun u => ?_) (fun u => ?_) fun p => ?_
  · rw [h0]
    refine Prod.ext rfl (congrArg (fun y => ℓ (y, flatTime c u)) ?_)
    change σ • ballSquash (c • initCoords k u.1) +
      ((1 - ((0 : unitInterval) : ℝ)) * (1 - fingerTime (3 + c * lastCoord k u.1) / 3)) • x1 =
      flatShift σ x1 c u
    rw [Set.Icc.coe_zero, sub_zero, one_mul]
    rfl
  · rw [h1]
    refine Prod.ext rfl (congrArg (fun y => ℓ (y, flatTime c u)) ?_)
    change σ • ballSquash (c • initCoords k u.1) +
      ((1 - ((1 : unitInterval) : ℝ)) * (1 - fingerTime (3 + c * lastCoord k u.1) / 3)) • x1 =
      σ • ballSquash (c • initCoords k u.1)
    rw [Set.Icc.coe_one, sub_self, zero_mul, zero_smul, add_zero]
  · refine apply_ne_zero_of_coordinates ℓ _ fun e1 e2 =>
      flatSquash_ne D.offset.σpos c0 p.2 ?_ e2
    have h3 : fingerTime (3 + c * lastCoord k p.2.1) = 3 := sub_eq_zero.1 e2
    change σ • ballSquash (c • initCoords k p.2.1) +
      ((1 - (p.1 : ℝ)) * (1 - fingerTime (3 + c * lastCoord k p.2.1) / 3)) • x1 = 0 at e1
    rwa [h3, div_self three_ne_zero, sub_self, mul_zero, zero_smul, add_zero] at e1

theorem flat_fiber_scale (c0 : 0 < c) (B : C(S, S))
    (mid : ∀ u, ℓ (σ • ballSquash (c • initCoords k u.1), flatTime c u) ≠ 0)
    (fin : ∀ u : S, ℓ (fingerLam κ • initCoords k u.1, fingerLam κ * lastCoord k u.1) ≠ 0)
    (q1 q2 : C(S, S × F₁))
    (h1 : ∀ u, q1 u = (B u, ℓ (σ • ballSquash (c • initCoords k u.1), flatTime c u)))
    (h2 : ∀ u, q2 u = (B u, ℓ (fingerLam κ • initCoords k u.1, fingerLam κ * lastCoord k u.1))) :
    fiberClass H i a D.straight q1 (fun u => by rw [h1]; exact mid u) =
      fiberClass H i a D.straight q2 (fun u => by rw [h2]; exact fin u) := by
  have lam0 := fingerLam_pos D
  have cB : Continuous fun p : unitInterval × S =>
      σ • ballSquash (c • initCoords k p.2.1) :=
    (continuous_ballSquash_init.comp (continuous_const.prodMk continuous_snd)).const_smul σ
  have cT : Continuous fun p : unitInterval × S => flatTime c p.2 :=
    continuous_flatTime.comp (continuous_const.prodMk continuous_snd)
  have cs : Continuous fun p : unitInterval × S => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have cx : Continuous fun p : unitInterval × S => initCoords k p.2.1 :=
    (initCoords k).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have cy : Continuous fun p : unitInterval × S => lastCoord k p.2.1 :=
    (lastCoord k).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have cX : Continuous fun p : unitInterval × S =>
      (1 - (p.1 : ℝ)) • (σ • ballSquash (c • initCoords k p.2.1)) +
        (p.1 : ℝ) • (fingerLam κ • initCoords k p.2.1) :=
    ((continuous_const.sub cs).smul cB).add (cs.smul (cx.const_smul (fingerLam κ)))
  have cY : Continuous fun p : unitInterval × S =>
      (1 - (p.1 : ℝ)) * flatTime c p.2 + p.1 * (fingerLam κ * lastCoord k p.2.1) :=
    ((continuous_const.sub cs).mul cT).add (cs.mul (continuous_const.mul cy))
  refine fiberClass_homotopy D.straight q1 q2 _ _ ⟨fun p => (B p.2,
    ℓ ((1 - (p.1 : ℝ)) • (σ • ballSquash (c • initCoords k p.2.1)) +
        (p.1 : ℝ) • (fingerLam κ • initCoords k p.2.1),
      (1 - (p.1 : ℝ)) * flatTime c p.2 + p.1 * (fingerLam κ * lastCoord k p.2.1))),
    (B.continuous.comp continuous_snd).prodMk (ℓ.continuous.comp (cX.prodMk cY))⟩
    (fun u => ?_) (fun u => ?_) fun p => ?_
  · rw [h1]
    refine Prod.ext rfl (congrArg ℓ (Prod.ext ?_ ?_))
    · change (1 - ((0 : unitInterval) : ℝ)) • (σ • ballSquash (c • initCoords k u.1)) +
        ((0 : unitInterval) : ℝ) • (fingerLam κ • initCoords k u.1) =
        σ • ballSquash (c • initCoords k u.1)
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    · change (1 - ((0 : unitInterval) : ℝ)) * flatTime c u +
        ((0 : unitInterval) : ℝ) * (fingerLam κ * lastCoord k u.1) = flatTime c u
      rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
  · rw [h2]
    refine Prod.ext rfl (congrArg ℓ (Prod.ext ?_ ?_))
    · change (1 - ((1 : unitInterval) : ℝ)) • (σ • ballSquash (c • initCoords k u.1)) +
        ((1 : unitInterval) : ℝ) • (fingerLam κ • initCoords k u.1) =
        fingerLam κ • initCoords k u.1
      rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    · change (1 - ((1 : unitInterval) : ℝ)) * flatTime c u +
        ((1 : unitInterval) : ℝ) * (fingerLam κ * lastCoord k u.1) =
        fingerLam κ * lastCoord k u.1
      rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  · have t0 : (0 : ℝ) ≤ p.1 := p.1.2.1
    have t1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.2 p.1.2.2
    obtain ⟨b, hb, eb⟩ := exists_squash_coefficient (k := k) D.offset.σpos c0 p.2
    have coef : 0 < (1 - (p.1 : ℝ)) * b + p.1 * fingerLam κ := by
      rcases eq_or_lt_of_le t0 with h | h
      · rw [← h, sub_zero, one_mul, zero_mul, add_zero]
        exact hb
      · exact add_pos_of_nonneg_of_pos (mul_nonneg t1 hb.le) (mul_pos h lam0)
    refine apply_ne_zero_of_coordinates ℓ _ fun e1 e2 => ?_
    change (1 - (p.1 : ℝ)) • (σ • ballSquash (c • initCoords k p.2.1)) +
      (p.1 : ℝ) • (fingerLam κ • initCoords k p.2.1) = 0 at e1
    rw [eb, smul_smul, smul_smul, ← add_smul] at e1
    have x0 := (smul_eq_zero.1 e1).resolve_left coef.ne'
    change (1 - (p.1 : ℝ)) * flatTime c p.2 + p.1 * (fingerLam κ * lastCoord k p.2.1) = 0 at e2
    have mono := flatTime_sign (k := k) c0 p.2
    refine initCoords_lastCoord_ne p.2 x0 ?_
    rcases lt_trichotomy (lastCoord k p.2.1) 0 with h | h | h
    · have h3 := mono.2 h
      have h4 := mul_neg_of_pos_of_neg lam0 h
      rcases eq_or_lt_of_le t0 with ht | ht
      · rw [← ht, sub_zero, one_mul, zero_mul, add_zero] at e2
        linarith
      · have := mul_neg_of_pos_of_neg ht h4
        have := mul_nonpos_of_nonneg_of_nonpos t1 h3.le
        linarith
    · exact h
    · have h3 := mono.1 h
      have h4 := mul_pos lam0 h
      rcases eq_or_lt_of_le t0 with ht | ht
      · rw [← ht, sub_zero, one_mul, zero_mul, add_zero] at e2
        linarith
      · have := mul_pos ht h4
        have := mul_nonneg t1 h3.le
        linarith

theorem flat_fiber_base (hk : 2 ≤ k) (B : C(S, F₂))
    (fin : ∀ u : S, ℓ (fingerLam κ • initCoords k u.1, fingerLam κ * lastCoord k u.1) ≠ 0)
    (q2 q4 : C(S, S × F₁))
    (h2 : ∀ u, q2 u = (capSphere' false (B u),
      ℓ (fingerLam κ • initCoords k u.1, fingerLam κ * lastCoord k u.1)))
    (h4 : ∀ u, q4 u = (basePoint k,
      ℓ (fingerLam κ • initCoords k u.1, fingerLam κ * lastCoord k u.1))) :
    fiberClass H i a D.straight q2 (fun u => by rw [h2]; exact fin u) =
      fiberClass H i a D.straight q4 (fun u => by rw [h4]; exact fin u) := by
  have cap : Continuous (capSphere' false : F₂ → S) := (contMDiff_capSphere' false).continuous
  have cx : Continuous fun u : S => initCoords k u.1 :=
    (initCoords k).continuous.comp continuous_subtype_val
  have cy : Continuous fun u : S => lastCoord k u.1 :=
    (lastCoord k).continuous.comp continuous_subtype_val
  have cL1 : Continuous fun u : S => fingerLam κ • initCoords k u.1 := by fun_prop
  have cL2 : Continuous fun u : S => fingerLam κ * lastCoord k u.1 := continuous_const.mul cy
  have cL : Continuous fun u : S =>
      ℓ (fingerLam κ • initCoords k u.1, fingerLam κ * lastCoord k u.1) :=
    ℓ.continuous.comp (cL1.prodMk cL2)
  let q3 : C(S, S × F₁) := ⟨fun u => (capSphere' false 0,
    ℓ (fingerLam κ • initCoords k u.1, fingerLam κ * lastCoord k u.1)),
    continuous_const.prodMk cL⟩
  have s3 : fiberClass H i a D.straight q2 (fun u => by rw [h2]; exact fin u) =
      fiberClass H i a D.straight q3 fin := by
    have cZ : Continuous fun p : unitInterval × S => (1 - (p.1 : ℝ)) • B p.2 :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (B.continuous.comp continuous_snd)
    refine fiberClass_homotopy D.straight q2 q3 _ _ ⟨fun p =>
      (capSphere' false ((1 - (p.1 : ℝ)) • B p.2),
        ℓ (fingerLam κ • initCoords k p.2.1, fingerLam κ * lastCoord k p.2.1)),
      (cap.comp cZ).prodMk (cL.comp continuous_snd)⟩ (fun u => ?_) (fun u => ?_) fun p => fin p.2
    · rw [h2]
      refine Prod.ext (congrArg (capSphere' false) ?_) rfl
      change (1 - ((0 : unitInterval) : ℝ)) • B u = B u
      rw [Set.Icc.coe_zero, sub_zero, one_smul]
    · refine Prod.ext (congrArg (capSphere' false) ?_) rfl
      change (1 - ((1 : unitInterval) : ℝ)) • B u = 0
      rw [Set.Icc.coe_one, sub_self, zero_smul]
  have : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (show 1 < k + 1 by omega)) 0 zero_le_one)
  let γ := PathConnectedSpace.somePath (capSphere' false (0 : F₂)) (basePoint k)
  refine s3.trans (fiberClass_homotopy D.straight q3 q4 _ _ ⟨fun p => (γ p.1,
    ℓ (fingerLam κ • initCoords k p.2.1, fingerLam κ * lastCoord k p.2.1)),
    (γ.continuous.comp continuous_fst).prodMk (cL.comp continuous_snd)⟩
    (fun u => Prod.ext γ.source rfl) (fun u => ?_) fun p => fin p.2)
  rw [h4]
  exact Prod.ext γ.target rfl

theorem flat_fiber_meridian (τ : F₁ ≃ₗᵢ[ℝ] F₁)
    (hτℓ : ∀ x u, ℓ (x, u) = τ (coordinateInclusion k (k + 1) x + u • pole k))
    (hτ : (sphereImage (sphereIso τ) : Homology ℤ S k) = (ε : ℤ) • Even.sphereClass k)
    (fin : ∀ u : S, ℓ (fingerLam κ • initCoords k u.1, fingerLam κ * lastCoord k u.1) ≠ 0)
    (q4 : C(S, S × F₁))
    (h4 : ∀ u, q4 u = (basePoint k,
      ℓ (fingerLam κ • initCoords k u.1, fingerLam κ * lastCoord k u.1)))
    (hm : ∀ s, (((translate π a⁻¹ : C(Cover U P.map, Cover U P.map)).comp
      (meridianSheet H κ i)) s).1.1 ∈ (coreUnion H)ᶜ) :
    fiberClass H i a D.straight q4 (fun u => by rw [h4]; exact fin u) =
      (ε : ℤ) • sphereImage (coverAvoid (coreUnion H)
        ((translate π a⁻¹ : C(Cover U P.map, Cover U P.map)).comp (meridianSheet H κ i)) hm) := by
  set g := coverAvoid (coreUnion H)
    ((translate π a⁻¹ : C(Cover U P.map, Cover U P.map)).comp (meridianSheet H κ i)) hm with hg
  have h1 : (sphereImage (g.comp (sphereIso τ)) :
      Homology ℤ (Cover U (offMap P.map (coreUnion H))) k) = (ε : ℤ) • sphereImage g := by
    rw [sphereImage_comp, hτ, map_zsmul]
    rfl
  rw [← h1]
  refine congrArg (fun q : C(S, Cover U (offMap P.map (coreUnion H))) =>
    (sphereImage q : Homology ℤ (Cover U (offMap P.map (coreUnion H))) k))
    (ContinuousMap.ext fun u => coverForget_injective' (coreUnion H) _ _ ?_)
  change a⁻¹ • H i (q4 u) = a⁻¹ • H i (basePoint k, capRadial κ 1 (τ u.1))
  have hu : ‖τ u.1‖ = 1 := (τ.norm_map _).trans (mem_sphere_zero_iff_norm.1 u.2)
  have h2 : ℓ (initCoords k u.1, lastCoord k u.1) = τ u.1 := by
    rw [hτℓ, coordinateInclusion_initCoords_add]
  have h3 : ℓ (fingerLam κ • initCoords k u.1, fingerLam κ * lastCoord k u.1) =
      capRadial κ 1 (τ u.1) := by
    rw [capRadial_one_unit κ hu, ← h2]
    exact map_smul ℓ (fingerLam κ) (initCoords k u.1, lastCoord k u.1)
  rw [h4, h3]

end Setting

end Novikov.WallSurgery.Odd
