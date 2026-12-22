module

public import Novikov.WallSurgery.Odd.StablyBasedTraceLocal
public import Novikov.WallSurgery.Odd.StablyBasedTraceRetraction

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  SurgeryTube Surgery HandleSphere AttachingTube HandleAttachment handlePoint openUnitBall
  handleCollar rimPoint)
open Novikov.HomotopySphere.OddSurgery.Parity (HandleCell cellMap cellMap_low cellMap_high
  lowHomeomorph highHomeomorph lowCells highCells isOpenEmbedding_cellMap
  range_old_union_range_cellMap oldEquiv)

universe u

def discCos {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : ℝ := (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)

def discScale {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : ℝ := 2 / (1 + ‖z‖ ^ 2)

def collarWeight (t : ℝ) : ℝ := 2 * (1 - t) / (2 * t - 1)

theorem discCos_nonneg {m : ℕ} {z : EuclideanSpace ℝ (Fin m)} (hz : ‖z‖ ≤ 1) : 0 ≤ discCos z :=
  div_nonneg (by nlinarith [norm_nonneg z]) (by positivity)

theorem discScale_pos {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) : 0 < discScale z :=
  div_pos two_pos (by positivity)

theorem discCos_sq_add {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    discCos z ^ 2 + (discScale z * ‖z‖) ^ 2 = 1 := by
  have h : (1 + ‖z‖ ^ 2) ≠ 0 := by positivity
  unfold discCos discScale
  field_simp
  ring

theorem coe_collarTime (r : ℝ) (hr : 0 ≤ r) : (collarTime r hr : ℝ) = 1 - r / (2 * (1 + r)) := rfl

theorem half_lt_collarTime (r : ℝ) (hr : 0 ≤ r) : 1 / 2 < (collarTime r hr : ℝ) := by
  rw [coe_collarTime]
  have h : r / (2 * (1 + r)) < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith

theorem collarWeight_collarTime (r : ℝ) (hr : 0 ≤ r) : collarWeight (collarTime r hr) = r := by
  have h : (1 + r) ≠ 0 := by linarith
  have h' : 2 * (1 - r / (2 * (1 + r))) - 1 ≠ 0 := by
    have e : 2 * (1 - r / (2 * (1 + r))) - 1 = 1 / (1 + r) := by
      field_simp
      ring
    rw [e]
    exact one_div_ne_zero h
  rw [coe_collarTime, collarWeight, div_eq_iff h']
  field_simp
  ring

theorem collarWeight_nonneg {t : ℝ} (h : 1 / 2 < t) (h' : t ≤ 1) : 0 ≤ collarWeight t :=
  div_nonneg (by linarith) (by linarith)

theorem collarTime_collarWeight {t : ℝ} (h : 1 / 2 < t) (h' : t ≤ 1) :
    (collarTime (collarWeight t) (collarWeight_nonneg h h') : ℝ) = t := by
  have h₁ : 2 * t - 1 ≠ 0 := by linarith
  have h₂ : (1 : ℝ) + collarWeight t ≠ 0 := by
    have := collarWeight_nonneg h h'
    linarith
  rw [coe_collarTime]
  have e : 1 + collarWeight t = 1 / (2 * t - 1) := by
    unfold collarWeight
    field_simp
    ring
  rw [e]
  unfold collarWeight
  field_simp
  ring

theorem collarWeight_le {t t' : ℝ} (h : 1 / 2 < t) (h' : t ≤ t') :
    collarWeight t' ≤ collarWeight t := by
  unfold collarWeight
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

section Upper

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B : CompactManifold.{u} (closedModel (2 * k))} {T : SurgeryTube V (k + 1) k}
  {s : Surgery T V'} {c : RelativeCobordism V V' B} (τ : SurgeryTrace T s c)

local notation "F" => EuclideanSpace ℝ (Fin (k + 1))

def traceCell : BallCell k → c.total := cellMap (q := k + 1) (m := k) τ.handle

theorem isOpenEmbedding_traceCell : IsOpenEmbedding (traceCell τ) :=
  isOpenEmbedding_cellMap (q := k + 1) (m := k) τ.handle

theorem isOpenEmbedding_traceOld : IsOpenEmbedding τ.handle.old :=
  τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding

theorem mem_traceComplement (v : V) (t : unitInterval) (h : v ∉ T.core ∨ (t : ℝ) < 1) :
    ((v, t) : V × unitInterval) ∈ τ.tube.complement := by
  rcases h with h | h
  · rintro ⟨a, ha⟩
    change τ.tube.toFun (a, SmoothCobordism.halfSpaceOrigin (k + 1 + 1)) =
      ((v, t) : V × unitInterval) at ha
    rw [τ.tube_apply] at ha
    exact h ⟨a, congrArg (fun z : V × unitInterval => z.1) ha⟩
  · exact τ.mem_complement v t h

def cellSphere (x : F) (hx : x ≠ 0) : HandleSphere (k + 1) :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩

theorem cellDepth_nonneg (p : BallCell k) : 0 ≤ ‖p.1.1‖ * discCos p.2.1 :=
  mul_nonneg (norm_nonneg _) (discCos_nonneg (mem_closedBall_zero_iff.1 p.2.2))

def cellPosition (p : BallCell k) (hx : p.1.1 ≠ 0) : V × unitInterval :=
  (T.toFun (cellSphere p.1.1 hx, (‖p.1.1‖ * discScale p.2.1) • p.2.1),
    collarTime (‖p.1.1‖ * discCos p.2.1) (cellDepth_nonneg p))

theorem tube_handlePoint (a : HandleSphere (k + 1)) (r : ℝ) (hr : 0 ≤ r) (z : F)
    (hz : ‖z‖ ≤ 1) (h : 0 ≤ r * discCos z) :
    τ.tube.toFun (a, handlePoint r hr z hz) =
      ((T.toFun (a, (r * discScale z) • z), collarTime (r * discCos z) h) :
        V × unitInterval) := by
  refine (τ.tube_apply a _).trans (Prod.ext (congrArg (fun w => T.toFun (a, w)) ?_) rfl)
  ext i
  change r * (2 * z i / (1 + ‖z‖ ^ 2)) = (r * (2 / (1 + ‖z‖ ^ 2))) * z i
  ring

theorem cellPosition_notMem_core (p : BallCell k) (hx : p.1.1 ≠ 0) :
    (cellPosition (T := T) p hx).1 ∉ T.core ∨ ((cellPosition (T := T) p hx).2 : ℝ) < 1 := by
  have hz := mem_closedBall_zero_iff.1 p.2.2
  have hr : 0 < ‖p.1.1‖ := norm_pos_iff.2 hx
  rcases hz.lt_or_eq with h | h
  · refine Or.inr ?_
    have hc : 0 < discCos p.2.1 := by
      have : ‖p.2.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg p.2.1]
      exact div_pos (by linarith) (by positivity)
    have hw : 0 < ‖p.1.1‖ * discCos p.2.1 := mul_pos hr hc
    change 1 - ‖p.1.1‖ * discCos p.2.1 / (2 * (1 + ‖p.1.1‖ * discCos p.2.1)) < 1
    have : 0 < ‖p.1.1‖ * discCos p.2.1 / (2 * (1 + ‖p.1.1‖ * discCos p.2.1)) :=
      div_pos hw (by linarith)
    linarith
  · refine Or.inl ?_
    rintro ⟨a, ha⟩
    have e := congrArg Prod.snd (T.isSmoothOpenEmbedding.isOpenEmbedding.injective ha)
    have h0 : (‖p.1.1‖ * discScale p.2.1) • p.2.1 = 0 := e.symm
    have hz0 : p.2.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)
    exact (smul_ne_zero (mul_pos hr (discScale_pos _)).ne' hz0) h0

theorem exists_traceOld_eq_traceCell (p : BallCell k) (hx : p.1.1 ≠ 0) :
    ∃ a : τ.tube.complement, (a.1 : V × unitInterval) = cellPosition (T := T) p hx ∧
      τ.handle.old a = traceCell τ p := by
  have hz : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
  refine ⟨⟨cellPosition (T := T) p hx,
    mem_traceComplement τ _ _ (cellPosition_notMem_core p hx)⟩, rfl, ?_⟩
  have hs : p.1.1 = ‖p.1.1‖ • (cellSphere p.1.1 hx : F) := by
    change p.1.1 = ‖p.1.1‖ • (‖p.1.1‖⁻¹ • p.1.1)
    rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]
  have key : ∀ (w : F) (hw : ‖w‖ ≤ 1), w = p.2.1 →
      (cellPosition (T := T) p hx : V × unitInterval) =
        τ.tube.toFun (cellSphere p.1.1 hx, handlePoint ‖p.1.1‖ (norm_nonneg _) w hw) := by
    rintro w hw rfl
    exact (tube_handlePoint τ _ _ _ _ _ (cellDepth_nonneg p)).symm
  by_cases hp : ‖p.2.1‖ < 1
  · refine Eq.trans ?_ (cellMap_low (q := k + 1) (m := k) τ.handle ⟨p, hp⟩).symm
    refine (τ.handle.old_eq_disc _ _ _).2 ⟨hx, cellSphere p.1.1 hx, hs, ?_⟩
    exact key _ _ rfl
  · have hp' : 1 / 2 < ‖p.2.1‖ := lt_of_lt_of_le (by norm_num) (not_lt.1 hp)
    refine Eq.trans ?_ (cellMap_high (q := k + 1) (m := k) τ.handle ⟨p, hp'⟩).symm
    refine (τ.handle.old_eq_rim _ _ _).2 ⟨hx, cellSphere p.1.1 hx, hs, ?_⟩
    have e := (highHomeomorph (k + 1) (k + 1)).symm_apply_apply ⟨p, hp'⟩
    exact key _ _ (congrArg (fun q : highCells (k + 1) (k + 1) => q.1.2.1) e)

theorem traceOld_eq_traceCell_iff (p : BallCell k) (a : τ.tube.complement)
    (e : τ.handle.old a = traceCell τ p) :
    ∃ hx : p.1.1 ≠ 0, (a.1 : V × unitInterval) = cellPosition (T := T) p hx := by
  have hx : p.1.1 ≠ 0 := (cellMap_eq_old (q := k + 1) (m := k) τ.handle p a e.symm
    (mem_closedBall_zero_iff.1 p.2.2)).1
  obtain ⟨a', ha', e'⟩ := exists_traceOld_eq_traceCell τ p hx
  obtain rfl := (isOpenEmbedding_traceOld τ).injective (e.trans e'.symm)
  exact ⟨hx, ha'⟩

theorem traceOld_mem_range_traceCell (a : τ.tube.complement) (v : HandleSphere (k + 1)) (w : F)
    (hv : (a.1 : V × unitInterval).1 = T.toFun (v, w))
    (ht : 1 / 2 < ((a.1 : V × unitInterval).2 : ℝ))
    (hr : collarWeight (a.1 : V × unitInterval).2 ^ 2 + ‖w‖ ^ 2 < 1) :
    τ.handle.old a ∈ range (traceCell τ) := by
  set t : ℝ := ((a.1 : V × unitInterval).2 : ℝ) with htdef
  have ht1 : t ≤ 1 := (a.1 : V × unitInterval).2.2.2
  set d := collarWeight t with hddef
  have hd : 0 ≤ d := collarWeight_nonneg ht ht1
  set r := Real.sqrt (d ^ 2 + ‖w‖ ^ 2) with hrdef
  have hr2 : r ^ 2 = d ^ 2 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrpos : 0 < r := by
    refine lt_of_le_of_ne hr0 fun h => ?_
    have h0 : d ^ 2 + ‖w‖ ^ 2 = 0 := by rw [← hr2, ← h]; ring
    have hd0 : d = 0 := by nlinarith [sq_nonneg ‖w‖]
    have hw0 : w = 0 := norm_eq_zero.1 (by nlinarith [sq_nonneg d, norm_nonneg w])
    have ht' : t = 1 := by
      rw [hddef, collarWeight, div_eq_zero_iff] at hd0
      rcases hd0 with h | h <;> linarith
    have hmem : (a.1 : V × unitInterval).1 ∉ T.core ∨ t < 1 := by
      refine Or.inl fun _ => ?_
      refine a.2 ⟨v, ?_⟩
      change τ.tube.toFun (v, SmoothCobordism.halfSpaceOrigin (k + 1 + 1)) = a.1
      rw [τ.tube_apply]
      refine Prod.ext ?_ (Subtype.ext ?_)
      · change T.toFun (v, 0) = (a.1 : V × unitInterval).1
        rw [hv, hw0]
      · change 1 - (0 : ℝ) / (2 * (1 + 0)) = t
        rw [zero_div, sub_zero, ht']
    rcases hmem with h | h
    · refine h ⟨v, ?_⟩
      change T.toFun (v, 0) = (a.1 : V × unitInterval).1
      rw [hv, hw0]
    · exact h.ne ht'
  have hsum : 0 < r + d := by linarith
  have hr1 : r < 1 := by
    by_contra h
    nlinarith
  have hx : ‖r • (v : F)‖ = r := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one, Real.norm_of_nonneg hr0]
  have hz : ‖(r + d)⁻¹ • w‖ = (r + d)⁻¹ * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsum.le)]
  have hwle : ‖w‖ ≤ r + d := by
    have : ‖w‖ ≤ r := by
      rw [hrdef]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg d])
    linarith
  have hz1 : ‖(r + d)⁻¹ • w‖ ≤ 1 := by
    rw [hz, inv_mul_le_iff₀ hsum, mul_one]
    exact hwle
  let p : BallCell k := (⟨r • (v : F), mem_ball_zero_iff.2 (hx.symm ▸ hr1)⟩,
    ⟨(r + d)⁻¹ • w, mem_closedBall_zero_iff.2 hz1⟩)
  have hp : p.1.1 ≠ 0 := norm_ne_zero_iff.1 (hx.symm ▸ hrpos.ne')
  have hz2 : 1 + ‖(r + d)⁻¹ • w‖ ^ 2 = 2 * r / (r + d) := by
    rw [hz]
    field_simp
    linear_combination -hr2
  have hcos : discCos ((r + d)⁻¹ • w) = d / r := by
    unfold discCos
    rw [hz2, show 1 - ‖(r + d)⁻¹ • w‖ ^ 2 = 2 - 2 * r / (r + d) by rw [← hz2]; ring]
    field_simp
    ring
  have hscale : discScale ((r + d)⁻¹ • w) = (r + d) / r := by
    unfold discScale
    rw [hz2]
    field_simp
  have hpos : cellPosition (T := T) p hp = a.1 := by
    have hsph : cellSphere p.1.1 hp = v := by
      refine Subtype.ext ?_
      change ‖r • (v : F)‖⁻¹ • (r • (v : F)) = v
      rw [hx, inv_smul_smul₀ hrpos.ne']
    have h₁ : (‖p.1.1‖ * discScale p.2.1) • p.2.1 = w := by
      change (‖r • (v : F)‖ * discScale ((r + d)⁻¹ • w)) • ((r + d)⁻¹ • w) = w
      rw [hx, hscale, smul_smul, mul_div_cancel₀ _ hrpos.ne', mul_inv_cancel₀ hsum.ne', one_smul]
    have h₂ : ‖p.1.1‖ * discCos p.2.1 = d := by
      change ‖r • (v : F)‖ * discCos ((r + d)⁻¹ • w) = d
      rw [hx, hcos, mul_div_cancel₀ _ hrpos.ne']
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change T.toFun (cellSphere p.1.1 hp, (‖p.1.1‖ * discScale p.2.1) • p.2.1) = _
      rw [hsph, h₁, hv]
    · change 1 - ‖p.1.1‖ * discCos p.2.1 / (2 * (1 + ‖p.1.1‖ * discCos p.2.1)) = t
      rw [h₂, ← coe_collarTime d hd]
      exact collarTime_collarWeight ht ht1
  obtain ⟨a', ha', e'⟩ := exists_traceOld_eq_traceCell τ p hp
  obtain rfl : a' = a := Subtype.ext (ha'.trans hpos)
  exact ⟨p, e'.symm⟩

theorem traceCell_sphere (x : openUnitBall (k + 1)) (y : HandleSphere (k + 1)) :
    traceCell τ (x, ⟨y.1, sphere_subset_closedBall y.2⟩) = c.upper (s.new (x, y)) := by
  have hy : ‖(y : F)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  let p : BallCell k := (x, ⟨y.1, sphere_subset_closedBall y.2⟩)
  have hp : 1 / 2 < ‖p.2.1‖ := by
    change 1 / 2 < ‖(y : F)‖
    rw [hy]
    norm_num
  refine (cellMap_high (q := k + 1) (m := k) τ.handle ⟨p, hp⟩).trans ?_
  refine Eq.trans ?_ (τ.upper_new x y).symm
  refine congrArg τ.handle.rim (Prod.ext rfl (Subtype.ext (Prod.ext (Subtype.ext ?_)
    (Subtype.ext ?_))))
  · change ‖(y : F)‖⁻¹ • (y : F) = y
    rw [hy, inv_one, one_smul]
  · change 1 - ‖(y : F)‖ = 0
    rw [hy, sub_self]

end Upper

end Novikov.WallSurgery.Odd
