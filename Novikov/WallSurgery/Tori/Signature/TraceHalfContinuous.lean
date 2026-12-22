module

public import Novikov.WallSurgery.Tori.Signature.TraceHalf

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori.SurgeryTrace

open SmoothCobordism (closedModel)
open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts instHausdorffSheet instCompactSheet
  instSecondCountableSheet

namespace Trace

variable {m r q : ℕ} (T : Trace m r q)

theorem continuous_half (b : Bool) :
    Continuous fun p : boxComplement (T.sheet b) (T.box b) × I => T.half b p.1.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have position : Continuous fun v : boxComplement (T.sheet b) (T.box b) × I => v.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have level : Continuous fun v : boxComplement (T.sheet b) (T.box b) × I => (v.2 : ℝ) / 2 :=
    (continuous_subtype_val.comp continuous_snd).div_const 2
  by_cases hp : p.1.1 ∈ openBox (T.sheet b) (T.box b) 2
  swap
  · have closed : IsClosed (T.box b '' (univ ×ˢ closedBall 0 (8 / 5))) :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image (T.box b).continuous).isClosed
    have out : p.1.1 ∉ T.box b '' (univ ×ˢ closedBall 0 (8 / 5)) := by
      rintro ⟨z, ⟨-, hz⟩, e⟩
      refine hp ⟨z, ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, e⟩
      exact (mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)
    have low : Continuous fun v : boxComplement (T.sheet b) (T.box b) × I =>
        T.pt b v.1.1 (1 - (v.2 : ℝ) / 2) :=
      (T.continuous_pt b).comp (position.prodMk (continuous_const.sub level))
    refine low.continuousAt.congr ?_
    filter_upwards [(closed.isOpen_compl.preimage position).mem_nhds out] with v hv
    exact (T.half_far hv _).symm
  set O : Set (boxComplement (T.sheet b) (T.box b) × I) :=
    {v | v.1.1 ∈ openBox (T.sheet b) (T.box b) 2} with hO
  have Oo : IsOpen O :=
    ((T.box_open b).isOpenMap _ (isOpen_univ.prod isOpen_ball)).preimage position
  refine ContinuousOn.continuousAt (s := O) ?_ (Oo.mem_nhds hp)
  set z : boxComplement (T.sheet b) (T.box b) × I → Torus r × EuclideanSpace ℝ (Fin q) :=
    fun v => invFun (T.box b) v.1.1 with hz
  have facts (v) (hv : v ∈ O) : T.box b (z v) = v.1.1 ∧ 1 < ‖(z v).2‖ ∧ ‖(z v).2‖ < 2 := by
    obtain ⟨w, ⟨-, hw⟩, e⟩ := hv
    have ez : z v = w := by
      change invFun (T.box b) v.1.1 = w
      rw [← e, leftInverse_invFun (T.box_open b).injective w]
    rw [ez]
    exact ⟨e, T.mem_boxComplement.1 (e.symm ▸ v.1.2), mem_ball_zero_iff.1 hw⟩
  have zc : ContinuousOn z O := by
    have h : ContinuousOn (invFun (T.box b)) (range (T.box b)) := by
      set φ := (T.box_open b).toOpenPartialHomeomorph (T.box b) with hφ
      refine (φ.continuousOn_symm.mono (by simp [φ])).congr fun x hx => ?_
      obtain ⟨y, rfl⟩ := hx
      rw [leftInverse_invFun (T.box_open b).injective y]
      exact ((T.box_open b).toOpenPartialHomeomorph_left_inv (T.box b)).symm
    exact h.comp position.continuousOn fun v hv => ⟨_, (facts v hv).1⟩
  have zw : ContinuousOn (fun v => (z v).2) O := continuous_snd.comp_continuousOn zc
  have positive (v) (hv : v ∈ O) : 0 < ‖(z v).2‖ := zero_lt_one.trans (facts v hv).2.1
  have a : ContinuousOn (fun v => neckCoordinate ‖(z v).2‖) O := fun v hv =>
    (contDiffAt_neckCoordinate (positive v hv).ne').continuousAt.comp_continuousWithinAt
      (f := fun v => ‖(z v).2‖) (zw v hv).norm
  have branch (c : Bool) : ContinuousOn (fun v => T.neckPoint c (z v).1 (z v).2
      |neckCoordinate ‖(z v).2‖| ((v.2 : ℝ) / 2)) O :=
    T.continuousOn_neckPoint c (continuous_fst.comp_continuousOn zc) zw a.abs level.continuousOn
      positive
  have joined : ContinuousOn (fun v => if 0 ≤ neckCoordinate ‖(z v).2‖ then
      T.neckPoint b (z v).1 (z v).2 |neckCoordinate ‖(z v).2‖| ((v.2 : ℝ) / 2)
      else T.neckPoint (!b) (z v).1 (z v).2 |neckCoordinate ‖(z v).2‖| ((v.2 : ℝ) / 2)) O := by
    rw [continuousOn_iff_continuous_domRestrict] at a ⊢
    have b₁ := (branch b).domRestrict
    have b₂ := (branch (!b)).domRestrict
    refine Continuous.if_le b₁ b₂ continuous_const a fun v hv => ?_
    change (0 : ℝ) = neckCoordinate ‖(z v.1).2‖ at hv
    rw [← hv, abs_zero]
    exact T.neckPoint_zero _ _ _ (positive v.1 v.2) (div_nonneg v.1.2.2.1 zero_le_two)
      (by linarith [v.1.2.2.2])
  refine joined.congr fun v hv => ?_
  have h := facts v hv
  change T.half b v.1.1 v.2 = _
  conv_lhs => rw [← h.1]
  rw [T.half_box h.2.2]
  exact apply_ite (fun c => T.neckPoint c (z v).1 (z v).2 |neckCoordinate ‖(z v).2‖|
    ((v.2 : ℝ) / 2)) _ _ _

end Trace

end Novikov.WallSurgery.Tori.SurgeryTrace
