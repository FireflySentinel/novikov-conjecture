module

public import Novikov.SmoothCobordism.Slide.InverseSphere
public import Novikov.SmoothCobordism.Whitney.Statements

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney SmoothCobordism.Slide SmoothCobordism.Slide.Inverse

universe u

section Disc

variable (q : ℕ)

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

local notation "ℙ" => Fin (q + 2) → ℝ

def shrinkPi (ε : ℝ) : C(ℙ, ℙ) :=
  ⟨fun v => (ε / Real.sqrt (1 + ‖v‖ ^ 2)) • v, by
    refine Continuous.smul (continuous_const.div (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_norm.pow 2))) fun v => ?_) continuous_id
    exact (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))).ne'⟩

theorem shrinkPi_ne_zero {ε : ℝ} (hε : 0 < ε) {v : ℙ} (hv : v ≠ 0) : shrinkPi q ε v ≠ 0 :=
  smul_ne_zero (div_pos hε (Real.sqrt_pos.2 (by positivity))).ne' hv

theorem norm_shrinkPi_le {ε : ℝ} (hε : 0 ≤ ε) (v : ℙ) : ‖shrinkPi q ε v‖ ≤ ε := by
  have h : 0 < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  change ‖(ε / Real.sqrt (1 + ‖v‖ ^ 2)) • v‖ ≤ ε
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hε h.le), div_mul_eq_mul_div, div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖v‖])) hε

variable {Y : Type u} [TopologicalSpace Y] (W : Set Y)

open Classical in
def discClass (d : ℙ → Y) : Relative.Homology ℤ W (q + 2) :=
  if h : Continuous d ∧ MapsTo d ({0}ᶜ : Set ℙ) W then
    (Relative.inducedMap ℤ ({0}ᶜ : Set ℙ) W ⟨d, h.1⟩ h.2).homologyMap (q + 2)
      (localStandardClass (q + 2))
  else 0

theorem discClass_eq (d : C(ℙ, Y)) (h : MapsTo d ({0}ᶜ : Set ℙ) W) :
    discClass q W d = (Relative.inducedMap ℤ ({0}ᶜ : Set ℙ) W d h).homologyMap (q + 2)
      (localStandardClass (q + 2)) :=
  dite_eq_left (show Continuous d ∧ MapsTo d ({0}ᶜ : Set ℙ) W from ⟨d.continuous, h⟩)

theorem discClass_eq_of_homotopy (D : C(I × ℙ, Y)) (hD : ∀ (t : I) (v : ℙ), v ≠ 0 → D (t, v) ∈ W)
    {d₀ d₁ : ℙ → Y} (h₀ : ∀ v, D (0, v) = d₀ v) (h₁ : ∀ v, D (1, v) = d₁ v) :
    discClass q W d₀ = discClass q W d₁ := by
  let U : Set (I × ℙ) := {p | p.2 ≠ 0}
  let i (t : I) : C(ℙ, I × ℙ) := ⟨fun v => (t, v), continuous_const.prodMk continuous_id⟩
  have hi (t : I) : MapsTo (i t) ({0}ᶜ : Set ℙ) U := fun _ hv => hv
  have hDU : MapsTo D U W := fun p hp => hD p.1 p.2 hp
  have key (t : I) (d : ℙ → Y) (hd : ∀ v, D (t, v) = d v) : discClass q W d =
      (Relative.inducedMap ℤ U W D hDU).homologyMap (q + 2)
        ((Relative.inducedMap ℤ ({0}ᶜ : Set ℙ) U (i t) (hi t)).homologyMap (q + 2)
          (localStandardClass (q + 2))) := by
    obtain rfl : d = D.comp (i t) := funext fun v => (hd v).symm
    rw [discClass_eq q W (D.comp (i t)) (hDU.comp (hi t)),
      WallSurgery.Odd.relativeMap_comp ({0}ᶜ : Set ℙ) U W (i t) D (hi t) hDU]
  rw [key 0 d₀ h₀, key 1 d₁ h₁]
  refine congrArg _ (relative_homologyMap_eq_of_homotopy (f := i 0) (g := i 1)
    { toFun := fun p => (p.1, p.2)
      continuous_toFun := continuous_id
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl } ({0}ᶜ : Set ℙ) U (hi 0) (hi 1) (fun _ _ hv => hv) (q + 2) _)

theorem discClass_comp (d : C(ℙ, Y)) (h : MapsTo d ({0}ᶜ : Set ℙ) W) (r : C(ℙ, ℙ))
    (hr : PunctureMap r) : discClass q W (d ∘ r) = localDegree r hr • discClass q W d := by
  have hr' : MapsTo r ({0}ᶜ : Set ℙ) ({0}ᶜ : Set ℙ) := hr
  rw [show d ∘ r = d.comp r from rfl, discClass_eq q W (d.comp r) (h.comp hr'),
    discClass_eq q W d h,
    ← WallSurgery.Odd.relativeMap_comp ({0}ᶜ : Set ℙ) ({0}ᶜ : Set ℙ) W r d hr' h]
  have e := punctureHomologyMap_eq_localDegree_smul r hr (localStandardClass (q + 2))
  change (Relative.inducedMap ℤ ({0}ᶜ : Set ℙ) ({0}ᶜ : Set ℙ) r hr').homologyMap (q + 2)
    (localStandardClass (q + 2)) = localDegree r hr • localStandardClass (q + 2) at e
  rw [e, map_zsmul]

end Disc

end Novikov.HomotopySphere.EvenSurgery
