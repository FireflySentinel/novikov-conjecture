module

public import Novikov.WallSurgery.Immersion.Smale.Step

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n : ℕ}

theorem isSerreFibration_boundaryMap_of_lt (hkn : k < n) :
    Novikov.Serre.IsSerreFibration (boundaryMap k n) := by
  intro m g H h0
  obtain ⟨u, hu, hu1, hu0⟩ := exists_normal_along hkn H g fun p => (h0 p).symm
  obtain ⟨δ, hδ, hstep⟩ := exists_covering_step H hu hu1 hu0
  have key : ∀ i : ℕ, ∃ G : C(Cube m × I, DiskImm k n), (∀ p, G (p, 0) = g p) ∧
      ∀ p (v : I), (v : ℝ) ≤ i * δ → boundaryMap k n (G (p, v)) = H (p, v) := by
    intro i
    induction i with
    | zero =>
      refine ⟨g.comp ContinuousMap.fst, fun p => rfl, fun p v hv => ?_⟩
      rw [Nat.cast_zero, zero_mul] at hv
      have hv0 : v = 0 := Subtype.ext (le_antisymm hv v.2.1)
      rw [hv0]
      exact (h0 p).symm
    | succ i ih =>
      obtain ⟨G, hG0, hG⟩ := ih
      set v₀ : I := projIcc 0 1 zero_le_one (i * δ) with hv₀
      have hiδ : 0 ≤ (i : ℝ) * δ := by positivity
      have hv₀v : (v₀ : ℝ) = min 1 (i * δ) := by
        rw [hv₀, coe_projIcc, max_eq_right (le_min zero_le_one hiδ)]
      let g₁ : C(Cube m, DiskImm k n) := G.comp ⟨fun p => (p, v₀), by fun_prop⟩
      obtain ⟨G', hG'0, hG'⟩ := hstep v₀ g₁ fun p =>
        hG p v₀ (hv₀v.trans_le (min_le_right _ _))
      have hcont : Continuous fun z : Cube m × I => if z.2 ≤ v₀ then G z else G' z := by
        refine Continuous.if_le G.continuous G'.continuous continuous_snd continuous_const
          fun z hz => ?_
        obtain ⟨p, v⟩ := z
        change v = v₀ at hz
        rw [hz, hG'0 p v₀ le_rfl]
        rfl
      refine ⟨⟨_, hcont⟩, fun p => ?_, fun p v hv => ?_⟩
      · change (if (0 : I) ≤ v₀ then G (p, 0) else G' (p, 0)) = g p
        rw [ite_eq_left (show (0 : I) ≤ v₀ from v₀.2.1), hG0]
      change boundaryMap k n (if v ≤ v₀ then G (p, v) else G' (p, v)) = H (p, v)
      split_ifs with h
      · have h' : (v : ℝ) ≤ v₀ := h
        exact hG p v (h'.trans (hv₀v.trans_le (min_le_right _ _)))
      have h' : (v₀ : ℝ) < v := not_le.1 h
      have he : (v₀ : ℝ) = i * δ := by
        rw [hv₀v]
        refine min_eq_right (le_of_not_gt fun h1 => ?_)
        rw [hv₀v, min_eq_left h1.le] at h'
        exact absurd v.2.2 (not_le.2 h')
      refine hG' p v h'.le ?_
      rw [he]
      push_cast at hv
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNδ : 1 ≤ (N : ℝ) * δ := ((div_lt_iff₀ hδ).1 hN).le
  obtain ⟨G, hG0, hG⟩ := key N
  exact ⟨G, fun z => hG z.1 z.2 (z.2.2.2.trans hNδ), hG0⟩

end Novikov.WallSurgery.Smale
