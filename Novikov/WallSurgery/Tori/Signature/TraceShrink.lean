module

public import Novikov.WallSurgery.Tori.Signature.TraceSide

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori.SurgeryTrace

open SmoothCobordism (closedModel)
open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts instHausdorffSheet instCompactSheet
  instSecondCountableSheet

def shrinkFactor (ρ : ℝ) : ℝ := min 1 (max 1 (2 * ρ - 4) / max 1 ρ)

theorem continuous_shrinkFactor : Continuous shrinkFactor :=
  continuous_const.min ((continuous_const.max ((continuous_const.mul continuous_id).sub
    continuous_const)).div (continuous_const.max continuous_id) fun _ =>
      (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')

theorem shrinkFactor_of_four_le {ρ : ℝ} (h : 4 ≤ ρ) : shrinkFactor ρ = 1 := by
  rw [shrinkFactor, max_eq_right (show (1 : ℝ) ≤ 2 * ρ - 4 by linarith),
    max_eq_right (show (1 : ℝ) ≤ ρ by linarith), min_eq_left]
  rw [one_le_div (by linarith)]
  linarith

theorem shrinkFactor_mul {ρ : ℝ} (h : 1 ≤ ρ) (h' : ρ ≤ 5 / 2) : shrinkFactor ρ * ρ = 1 := by
  have p : 0 < ρ := lt_of_lt_of_le one_pos h
  rw [shrinkFactor, max_eq_left (show 2 * ρ - 4 ≤ 1 by linarith), max_eq_right h,
    min_eq_right ((div_le_one p).2 h), one_div_mul_cancel p.ne']

theorem shrinkFactor_nonneg (ρ : ℝ) : 0 ≤ shrinkFactor ρ :=
  le_min zero_le_one (div_nonneg (le_trans zero_le_one (le_max_left _ _))
    (le_trans zero_le_one (le_max_left _ _)))

theorem shrinkFactor_mul_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ 5 / 2) : shrinkFactor ρ * ρ ≤ 1 := by
  rcases le_or_gt 1 ρ with h1 | h1
  · exact (shrinkFactor_mul h1 h).le
  · have : shrinkFactor ρ ≤ 1 := min_le_left _ _
    exact (mul_le_mul this h1.le h0 zero_le_one).trans_eq (one_mul 1)

theorem exists_shrink {r q : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    (j : C(Torus r × EuclideanSpace ℝ (Fin q), M)) (hj : IsOpenEmbedding j) :
    ∃ H : C(I × M, M), (∀ (θ : I) z, H (θ, j z) =
        j (z.1, ((1 - (θ : ℝ)) + θ * shrinkFactor ‖z.2‖) • z.2)) ∧
      ∀ (θ : I) x, x ∉ range j → H (θ, x) = x := by
  classical
  let φ := hj.toOpenPartialHomeomorph j
  have left (z) : φ.symm (j z) = z := hj.toOpenPartialHomeomorph_left_inv j
  have target : φ.target = range j := by simp [φ]
  let move (θ : I) (z : Torus r × EuclideanSpace ℝ (Fin q)) : Torus r × EuclideanSpace ℝ (Fin q) :=
    (z.1, ((1 - (θ : ℝ)) + θ * shrinkFactor ‖z.2‖) • z.2)
  have mc : Continuous fun p : I × (Torus r × EuclideanSpace ℝ (Fin q)) => move p.1 p.2 := by
    have θc : Continuous fun p : I × (Torus r × EuclideanSpace ℝ (Fin q)) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact (continuous_fst.comp continuous_snd).prodMk
      (((continuous_const.sub θc).add (θc.mul (continuous_shrinkFactor.comp
        (continuous_snd.comp continuous_snd).norm))).smul (continuous_snd.comp continuous_snd))
  let G : I × M → M := fun p => if p.2 ∈ range j then j (move p.1 (φ.symm p.2)) else p.2
  have inside (θ : I) (z) : G (θ, j z) = j (move θ z) := by
    change (if j z ∈ range j then _ else _) = _
    rw [ite_eq_left (mem_range_self z), left]
  have outside (θ : I) (x) (hx : x ∉ range j) : G (θ, x) = x := ite_eq_right hx
  have hc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2 ∈ range j
    · set O : Set (I × M) := {v | v.2 ∈ range j} with hO
      have Oo : IsOpen O := hj.isOpen_range.preimage continuous_snd
      refine ContinuousOn.continuousAt (s := O) ?_ (Oo.mem_nhds hp)
      have inverse : ContinuousOn (fun v : I × M => φ.symm v.2) O :=
        φ.continuousOn_symm.comp continuous_snd.continuousOn fun v hv => by
          rw [target]
          exact hv
      have moved : ContinuousOn (fun v : I × M => j (move v.1 (φ.symm v.2))) O :=
        (j.continuous.comp mc).comp_continuousOn (continuousOn_fst.prodMk inverse)
      exact moved.congr fun v hv => ite_eq_left hv
    · set O : Set (I × M) := {v | v.2 ∉ j '' (univ ×ˢ closedBall 0 4)} with hO
      have Oo : IsOpen O := ((isCompact_univ.prod (isCompact_closedBall _ _)).image
        j.continuous).isClosed.isOpen_compl.preimage continuous_snd
      have mem : p ∈ O := fun ⟨z, _, e⟩ => hp ⟨z, e⟩
      refine ContinuousOn.continuousAt (s := O) ?_ (Oo.mem_nhds mem)
      refine continuous_snd.continuousOn.congr fun v hv => ?_
      by_cases h : v.2 ∈ range j
      · obtain ⟨z, e⟩ := h
        have far : 4 ≤ ‖z.2‖ := by
          by_contra hn
          exact hv ⟨z, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_le.1 hn).le⟩, e⟩
        have same : move v.1 z = z := by
          refine Prod.ext rfl ?_
          change ((1 - (v.1 : ℝ)) + v.1 * shrinkFactor ‖z.2‖) • z.2 = z.2
          rw [shrinkFactor_of_four_le far, mul_one, sub_add_cancel, one_smul]
        calc G v = G (v.1, j z) := by rw [e]
          _ = v.2 := by rw [inside, same, e]
      · exact outside _ _ h
  exact ⟨⟨G, hc⟩, inside, outside⟩

namespace Trace

variable {m r q : ℕ} (T : Trace m r q)

theorem continuous_boxPieces {S : Type} [TopologicalSpace S] (b : Bool) {ρ₀ ρ₁ : ℝ}
    (h : ρ₀ < ρ₁)
    (F : (Torus r × EuclideanSpace ℝ (Fin q)) × I → S) (G : (T.sheet b).space × I → S)
    (hF : ContinuousOn F {p | 1 < ‖p.1.2‖ ∧ ‖p.1.2‖ < ρ₁}) (hG : Continuous G)
    (agree : ∀ z (θ : I), ρ₀ < ‖z.2‖ → ‖z.2‖ < ρ₁ → F (z, θ) = G (T.box b z, θ)) :
    ∃ P : boxComplement (T.sheet b) (T.box b) × I → S, Continuous P ∧
      (∀ (u : boxComplement (T.sheet b) (T.box b)) z (θ : I), u.1 = T.box b z → ‖z.2‖ < ρ₁ →
        P (u, θ) = F (z, θ)) ∧
      ∀ (u : boxComplement (T.sheet b) (T.box b)) (θ : I),
        u.1 ∉ T.box b '' (univ ×ˢ closedBall 0 ρ₀) → P (u, θ) = G (u.1, θ) := by
  classical
  set P : boxComplement (T.sheet b) (T.box b) × I → S := fun p =>
    if p.1.1 ∈ openBox (T.sheet b) (T.box b) ρ₁ then F (invFun (T.box b) p.1.1, p.2)
    else G (p.1.1, p.2) with hP
  have inv (z) : invFun (T.box b) (T.box b z) = z := leftInverse_invFun (T.box_open b).injective z
  have first (u : boxComplement (T.sheet b) (T.box b)) (z) (θ : I) (e : u.1 = T.box b z)
      (hz : ‖z.2‖ < ρ₁) : P (u, θ) = F (z, θ) := by
    change ite _ _ _ = _
    rw [ite_eq_left (show u.1 ∈ openBox (T.sheet b) (T.box b) ρ₁ from
      e ▸ T.box_mem_openBox.2 hz)]
    change F (invFun (T.box b) u.1, θ) = _
    rw [e, inv]
  have second (u : boxComplement (T.sheet b) (T.box b)) (θ : I)
      (hu : u.1 ∉ T.box b '' (univ ×ˢ closedBall 0 ρ₀)) : P (u, θ) = G (u.1, θ) := by
    by_cases hm : u.1 ∈ openBox (T.sheet b) (T.box b) ρ₁
    swap
    · exact ite_eq_right hm
    obtain ⟨z, ⟨-, hz⟩, e⟩ := hm
    rw [mem_ball_zero_iff] at hz
    have far : ρ₀ < ‖z.2‖ := by
      by_contra hn
      exact hu ⟨z, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hn)⟩, e⟩
    rw [first u z θ e.symm hz, agree z θ far hz, e]
  refine ⟨P, ?_, first, second⟩
  refine continuous_iff_continuousAt.2 fun p => ?_
  have position : Continuous fun v : boxComplement (T.sheet b) (T.box b) × I => v.1.1 :=
    continuous_subtype_val.comp continuous_fst
  by_cases hp : p.1.1 ∈ openBox (T.sheet b) (T.box b) ρ₁
  swap
  · have closed : IsClosed (T.box b '' (univ ×ˢ closedBall 0 ρ₀)) :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image (T.box b).continuous).isClosed
    have out : p.1.1 ∉ T.box b '' (univ ×ˢ closedBall 0 ρ₀) := by
      rintro ⟨z, ⟨-, hz⟩, e⟩
      exact hp ⟨z, ⟨mem_univ _, mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 hz).trans_lt h)⟩, e⟩
    refine (hG.comp (position.prodMk continuous_snd)).continuousAt.congr ?_
    filter_upwards [(closed.isOpen_compl.preimage position).mem_nhds out] with v hv
    exact (second v.1 v.2 hv).symm
  set O : Set (boxComplement (T.sheet b) (T.box b) × I) :=
    {v | v.1.1 ∈ openBox (T.sheet b) (T.box b) ρ₁} with hO
  have Oo : IsOpen O :=
    ((T.box_open b).isOpenMap _ (isOpen_univ.prod isOpen_ball)).preimage position
  refine ContinuousOn.continuousAt (s := O) ?_ (Oo.mem_nhds hp)
  have facts (v) (hv : v ∈ O) : T.box b (invFun (T.box b) v.1.1) = v.1.1 ∧
      1 < ‖(invFun (T.box b) v.1.1).2‖ ∧ ‖(invFun (T.box b) v.1.1).2‖ < ρ₁ := by
    obtain ⟨w, ⟨-, hw⟩, e⟩ := hv
    rw [← e, inv]
    exact ⟨rfl, T.mem_boxComplement.1 (e.symm ▸ v.1.2), mem_ball_zero_iff.1 hw⟩
  have zc : ContinuousOn (fun v : boxComplement (T.sheet b) (T.box b) × I =>
      invFun (T.box b) v.1.1) O := by
    have h : ContinuousOn (invFun (T.box b)) (range (T.box b)) := by
      set φ := (T.box_open b).toOpenPartialHomeomorph (T.box b) with hφ
      refine (φ.continuousOn_symm.mono (by simp [φ])).congr fun x hx => ?_
      obtain ⟨y, rfl⟩ := hx
      rw [inv]
      exact ((T.box_open b).toOpenPartialHomeomorph_left_inv (T.box b)).symm
    exact h.comp position.continuousOn fun v hv => ⟨_, (facts v hv).1⟩
  have joined : ContinuousOn (fun v : boxComplement (T.sheet b) (T.box b) × I =>
      F (invFun (T.box b) v.1.1, v.2)) O :=
    hF.comp (zc.prodMk continuousOn_snd) fun v hv => (facts v hv).2
  exact joined.congr fun v hv => ite_eq_left hv

theorem norm_smul_div {w : EuclideanSpace ℝ (Fin q)} (hw : 0 < ‖w‖) {R : ℝ} (hR : 0 ≤ R) :
    ‖(R / ‖w‖) • w‖ = R := by
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hw.le), div_mul_cancel₀ _ hw.ne']

theorem smul_inversion {w : EuclideanSpace ℝ (Fin q)} (hw : 0 < ‖w‖) (R : ℝ) :
    (R / ‖(2 / ‖w‖ ^ 2) • w‖) • ((2 / ‖w‖ ^ 2) • w) = (R / ‖w‖) • w := by
  rw [norm_inversion hw, smul_smul]
  congr 1
  field_simp

theorem pt_glue {b c : Bool} (z : Torus r × EuclideanSpace ℝ (Fin q)) (hz : ‖z.2‖ ≤ 1) :
    T.pt b (T.box b z) 1 = T.pt c (T.box c z) 1 := by
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  by_cases h : c = b
  · rw [h]
  exact (T.pt_eq_other h one one).2 ⟨rfl, rfl, z, hz, rfl, rfl⟩

theorem neckCoordinate_sq_le_one {ρ : ℝ} (h₁ : 1 < ρ) (h₂ : ρ < 2) : neckCoordinate ρ ^ 2 ≤ 1 := by
  have pos : 0 < ρ := lt_trans one_pos h₁
  have up := neckCoordinate_lt_one pos h₂
  have low := neckCoordinate_lt_one (ρ := 2 / ρ) (div_pos two_pos pos)
    (by rw [div_lt_iff₀ pos]; linarith)
  rw [neckCoordinate_two_div] at low
  nlinarith

end Trace

end Novikov.WallSurgery.Tori.SurgeryTrace
