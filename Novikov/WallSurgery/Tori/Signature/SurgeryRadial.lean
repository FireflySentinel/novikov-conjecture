module

public import Novikov.WallSurgery.Tori.Signature.SurgeryChains

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

attribute [local instance] ClosedOrientedManifold.charts

open PontryaginDef

variable {d r q : ℕ}

def radialStretch (s : ℝ) (w : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  (s + (1 - s) * max 1 (2 / ‖w‖)) • w

theorem radialStretch_of_two_le (s : ℝ) {w : EuclideanSpace ℝ (Fin q)} (hw : 2 ≤ ‖w‖) :
    radialStretch s w = w := by
  have h : 2 / ‖w‖ ≤ 1 := (div_le_one (by linarith)).mpr hw
  rw [radialStretch, max_eq_left h, mul_one, add_sub_cancel, one_smul]

theorem radialStretch_zero {w : EuclideanSpace ℝ (Fin q)} (h₀ : 0 < ‖w‖) (hw : ‖w‖ ≤ 2) :
    radialStretch 0 w = (2 / ‖w‖) • w := by
  have h : 1 ≤ 2 / ‖w‖ := (one_le_div h₀).mpr hw
  rw [radialStretch, max_eq_right h, sub_zero, one_mul, zero_add]

theorem radialStretch_one (w : EuclideanSpace ℝ (Fin q)) : radialStretch 1 w = w := by
  rw [radialStretch, sub_self, zero_mul, add_zero, one_smul]

theorem norm_radialStretch_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) {w : EuclideanSpace ℝ (Fin q)}
    (h₀ : 0 < ‖w‖) (hw : ‖w‖ ≤ 2) : ‖radialStretch s w‖ ≤ 2 := by
  have h : 1 ≤ 2 / ‖w‖ := (one_le_div h₀).mpr hw
  have hn : 0 ≤ s + (1 - s) * (2 / ‖w‖) :=
    add_nonneg hs (mul_nonneg (by linarith) (by positivity))
  rw [radialStretch, max_eq_right h, norm_smul, Real.norm_of_nonneg hn, add_mul, mul_assoc,
    div_mul_cancel₀ _ h₀.ne']
  have := mul_le_mul_of_nonneg_left hw hs
  linarith

theorem exists_radialHomotopy {M : Type} [TopologicalSpace M] [T2Space M]
    (j : C(Torus r × EuclideanSpace ℝ (Fin q), M)) (hj : IsOpenEmbedding j) :
    ∃ (ρ : C(↥((j '' (univ ×ˢ closedBall 0 1))ᶜ), M))
      (H : ContinuousMap.Homotopy ρ ⟨Subtype.val, continuous_subtype_val⟩),
      (∀ (s : unitInterval) (u : ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ)) t w, u.1 = j (t, w) →
          H (s, u) = j (t, radialStretch (s : ℝ) w)) ∧
        ∀ u : ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ), u.1 ∉ range j → ρ u = u.1 := by
  classical
  let φ := hj.toOpenPartialHomeomorph j
  have left (z) : φ.symm (j z) = z := hj.toOpenPartialHomeomorph_left_inv j
  have target : φ.target = range j := by simp [φ]
  have norm (u : ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ)) (z) (h : u.1 = j z) : 1 < ‖z.2‖ := by
    by_contra hz
    exact u.2 ⟨z, ⟨mem_univ _, mem_closedBall_zero_iff.mpr (not_lt.mp hz)⟩, h.symm⟩
  let G : unitInterval × ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ) → M := fun x =>
    if x.2.1 ∈ range j then j ((φ.symm x.2.1).1, radialStretch (x.1 : ℝ) (φ.symm x.2.1).2) else x.2.1
  have hG (s : unitInterval) (u : ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ)) (z) (h : u.1 = j z) :
      G (s, u) = j (z.1, radialStretch (s : ℝ) z.2) := by
    have hu : u.1 ∈ range j := ⟨z, h.symm⟩
    change (if u.1 ∈ range j then _ else _) = _
    rw [ite_eq_left hu, h, left]
  have hc : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x.2.1 ∈ range j
    · let O : Set (unitInterval × ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ)) := {y | y.2.1 ∈ range j}
      have hO : IsOpen O :=
        hj.isOpen_range.preimage (continuous_subtype_val.comp continuous_snd)
      refine ContinuousOn.continuousAt (s := O) ?_ (hO.mem_nhds hx)
      have hφ : ContinuousOn (fun y : unitInterval × ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ) =>
          φ.symm y.2.1) O :=
        φ.continuousOn_symm.comp (continuous_subtype_val.comp continuous_snd).continuousOn
          fun y hy => by
            rw [target]
            exact hy
      have hw : ∀ y ∈ O, 0 < ‖(φ.symm y.2.1).2‖ := fun y hy => by
        obtain ⟨z, hz⟩ := hy
        rw [← hz, left]
        exact zero_lt_one.trans (norm y.2 z hz.symm)
      have hs : ContinuousOn (fun y : unitInterval × ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ) =>
          (y.1 : ℝ)) O := (continuous_subtype_val.comp continuous_fst).continuousOn
      have hr : ContinuousOn (fun y : unitInterval × ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ) =>
          radialStretch (y.1 : ℝ) (φ.symm y.2.1).2) O := by
        refine ContinuousOn.smul (hs.add ((continuousOn_const.sub hs).mul ?_)) hφ.snd
        exact continuousOn_const.sup (continuousOn_const.div hφ.snd.norm fun y hy => (hw y hy).ne')
      refine (j.continuous.comp_continuousOn (hφ.fst.prodMk hr)).congr fun y hy => ?_
      change (if y.2.1 ∈ range j then _ else _) = _
      exact ite_eq_left hy
    · let O : Set (unitInterval × ↥((j '' (univ ×ˢ closedBall 0 1))ᶜ)) :=
        {y | y.2.1 ∉ j '' (univ ×ˢ closedBall 0 2)}
      have hO : IsOpen O :=
        ((isCompact_univ.prod (isCompact_closedBall _ _)).image j.continuous).isClosed.isOpen_compl.preimage
          (continuous_subtype_val.comp continuous_snd)
      have hxO : x ∈ O := fun ⟨z, _, hz⟩ => hx ⟨z, hz⟩
      refine ContinuousOn.continuousAt (s := O) ?_ (hO.mem_nhds hxO)
      refine (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun y hy => ?_
      by_cases h : y.2.1 ∈ range j
      · obtain ⟨z, hz⟩ := h
        have h2 : 2 ≤ ‖z.2‖ := by
          by_contra h2
          exact hy ⟨z, ⟨mem_univ _, mem_closedBall_zero_iff.mpr (not_le.mp h2).le⟩, hz⟩
        rw [hG y.1 y.2 z hz.symm, radialStretch_of_two_le _ h2]
        exact hz
      · change (if y.2.1 ∈ range j then _ else _) = _
        exact ite_eq_right h
  let ρ : C(↥((j '' (univ ×ˢ closedBall 0 1))ᶜ), M) :=
    ⟨fun u => G (0, u), hc.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨ρ,
    { toFun := G
      continuous_toFun := hc
      map_zero_left := fun _ => rfl
      map_one_left := fun u => ?_ }, fun s u t w h => hG s u (t, w) h, fun u hu => ite_eq_right hu⟩
  change G (1, u) = u.1
  by_cases h : u.1 ∈ range j
  · obtain ⟨z, hz⟩ := h
    rw [hG 1 u z hz.symm]
    change j (z.1, radialStretch 1 z.2) = u.1
    rw [radialStretch_one]
    exact hz
  · exact ite_eq_right h

end Novikov.WallSurgery.Tori
