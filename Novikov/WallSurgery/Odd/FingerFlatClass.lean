module

public import Novikov.WallSurgery.Odd.FingerFlatHomotopy
public import Novikov.WallSurgery.Odd.FingerFlatFar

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

theorem flat_fiber_class (hk : 2 ≤ k) (hF : IsFingerFrame ℓ m ε) (c0 : 0 < c)
    (hc : ∀ u : S, ‖ℓ (flatShift σ x1 c u, flatTime c u)‖ < r)
    (w : C(S, Cover U P.map))
    (hw0 : ∀ u, w u = sheetX f i a ℓ σ x1 z1
      (c • initCoords k u.1, 3 + c * lastCoord k u.1, (20 : ℝ) • e'))
    (hw : ∀ s, (w s).1.1 ∈ (coreUnion H)ᶜ)
    (hm : ∀ s, (((translate π a⁻¹ : C(Cover U P.map, Cover U P.map)).comp
      (meridianSheet H κ i)) s).1.1 ∈ (coreUnion H)ᶜ) :
    (sphereImage (coverAvoid (coreUnion H) w hw) :
        Homology ℤ (Cover U (offMap P.map (coreUnion H))) k) =
      (ε : ℤ) • sphereImage (coverAvoid (coreUnion H)
        ((translate π a⁻¹ : C(Cover U P.map, Cover U P.map)).comp (meridianSheet H κ i)) hm) := by
  obtain ⟨τ, hτℓ, hτ⟩ := hF.iso
  have hσ := D.offset.σpos
  have cx : Continuous fun u : S => initCoords k u.1 :=
    (initCoords k).continuous.comp continuous_subtype_val
  have cy : Continuous fun u : S => lastCoord k u.1 :=
    (lastCoord k).continuous.comp continuous_subtype_val
  have cZ : Continuous fun u : S => σ • ballSquash ((20 : ℝ) • e') +
      (fingerTime (3 + c * lastCoord k u.1) / 3) • z1 :=
    continuous_const.add (((continuous_fingerTime_last.comp
      (continuous_const.prodMk continuous_id)).div_const 3).smul continuous_const)
  let Z : C(S, F₂) := ⟨_, cZ⟩
  have hZ (u : S) : ‖Z u‖ ≤ 1 := norm_farPoint_le hσ D.offset.z1lt _ _
  have cap : Continuous (capSphere' false : F₂ → S) := (contMDiff_capSphere' false).continuous
  let B : C(S, S) := ⟨fun u => capSphere' false (Z u), cap.comp Z.continuous⟩
  have mid (u : S) : ℓ (σ • ballSquash (c • initCoords k u.1), flatTime c u) ≠ 0 :=
    apply_ne_zero_of_coordinates ℓ _ (flatSquash_ne hσ c0 u)
  have start (u : S) : ℓ (flatShift σ x1 c u, flatTime c u) ≠ 0 := by
    refine apply_ne_zero_of_coordinates ℓ _ fun h1 h2 => flatSquash_ne hσ c0 u ?_ h2
    have h3 : fingerTime (3 + c * lastCoord k u.1) = 3 := sub_eq_zero.1 h2
    change σ • ballSquash (c • initCoords k u.1) +
      (1 - fingerTime (3 + c * lastCoord k u.1) / 3) • x1 = 0 at h1
    rwa [h3, div_self three_ne_zero, sub_self, zero_smul, add_zero] at h1
  have lam0 := fingerLam_pos D
  have fin (u : S) : ℓ (fingerLam κ • initCoords k u.1, fingerLam κ * lastCoord k u.1) ≠ 0 :=
    apply_ne_zero_of_coordinates ℓ _ fun h1 h2 =>
      initCoords_lastCoord_ne u ((smul_eq_zero.1 h1).resolve_left lam0.ne')
        ((mul_eq_zero.1 h2).resolve_left lam0.ne')
  have cN0 : Continuous fun u : S => ℓ (flatShift σ x1 c u, flatTime c u) :=
    ℓ.continuous.comp (((continuous_flatShift σ x1).comp
      (continuous_const.prodMk continuous_id)).prodMk
      (continuous_flatTime.comp (continuous_const.prodMk continuous_id)))
  have cN1 : Continuous fun u : S => ℓ (σ • ballSquash (c • initCoords k u.1), flatTime c u) :=
    ℓ.continuous.comp (((continuous_ballSquash_init.comp
      (continuous_const.prodMk continuous_id)).const_smul σ).prodMk
      (continuous_flatTime.comp (continuous_const.prodMk continuous_id)))
  have cL1 : Continuous fun u : S => fingerLam κ • initCoords k u.1 := by fun_prop
  have cN2 : Continuous fun u : S =>
      ℓ (fingerLam κ • initCoords k u.1, fingerLam κ * lastCoord k u.1) :=
    ℓ.continuous.comp (cL1.prodMk (continuous_const.mul cy))
  let q0 : C(S, S × F₁) := ⟨fun u => (B u, ℓ (flatShift σ x1 c u, flatTime c u)),
    B.continuous.prodMk cN0⟩
  let q1 : C(S, S × F₁) := ⟨fun u => (B u, ℓ (σ • ballSquash (c • initCoords k u.1),
    flatTime c u)), B.continuous.prodMk cN1⟩
  let q2 : C(S, S × F₁) := ⟨fun u => (B u,
    ℓ (fingerLam κ • initCoords k u.1, fingerLam κ * lastCoord k u.1)), B.continuous.prodMk cN2⟩
  let q4 : C(S, S × F₁) := ⟨fun u => (basePoint k,
    ℓ (fingerLam κ • initCoords k u.1, fingerLam κ * lastCoord k u.1)),
    continuous_const.prodMk cN2⟩
  have hwq : (sphereImage (coverAvoid (coreUnion H) w hw) :
      Homology ℤ (Cover U (offMap P.map (coreUnion H))) k) =
      fiberClass H i a D.straight q0 start := by
    refine congrArg (fun q : C(S, Cover U (offMap P.map (coreUnion H))) =>
      (sphereImage q : Homology ℤ (Cover U (offMap P.map (coreUnion H))) k))
      (ContinuousMap.ext fun u => coverForget_injective' (coreUnion H) _ _ ?_)
    change w u = a⁻¹ • H i (B u, ℓ (flatShift σ x1 c u, flatTime c u))
    have h1 : H i (B u, ℓ (flatShift σ x1 c u, flatTime c u)) =
        f i (B u, ℓ (flatShift σ x1 c u, flatTime c u)) :=
      D.germ.near (Z u) _ (hZ u) (hc u)
    rw [h1, hw0]
    exact sheetX_scaled u e'
  have s1 := flat_fiber_shift D c0 B start mid q0 q1 (fun _ => rfl) (fun _ => rfl)
  have s2 := flat_fiber_scale D c0 B mid fin q1 q2 (fun _ => rfl) (fun _ => rfl)
  have s3 := flat_fiber_base D hk Z fin q2 q4 (fun _ => rfl) (fun _ => rfl)
  have s4 := flat_fiber_meridian D τ hτℓ hτ fin q4 (fun _ => rfl) hm
  exact hwq.trans ((s1.trans (s2.trans s3)).trans s4)

end Setting

end Novikov.WallSurgery.Odd
