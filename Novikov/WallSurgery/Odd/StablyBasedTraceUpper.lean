module

public import Novikov.WallSurgery.Odd.StablyBasedTraceBasis
public import Novikov.WallSurgery.Odd.StablyBasedTraceUpperCell

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  SurgeryTube Surgery HandleSphere openUnitBall)
open Novikov.HomotopySphere.OddSurgery.Parity (range_old_union_range_cellMap)

universe u

theorem exists_glue_two {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (S₁ S₂ : Set X)
    (h₁ : IsOpen S₁) (h₂ : IsOpen S₂) (hc : ∀ x, x ∈ S₁ ∨ x ∈ S₂) (f₁ : C(S₁, Y))
    (f₂ : C(S₂, Y)) (agree : ∀ x (a : x ∈ S₁) (b : x ∈ S₂), f₁ ⟨x, a⟩ = f₂ ⟨x, b⟩) :
    ∃ f : C(X, Y), (∀ x (a : x ∈ S₁), f x = f₁ ⟨x, a⟩) ∧ ∀ x (b : x ∈ S₂), f x = f₂ ⟨x, b⟩ := by
  classical
  let f : X → Y := fun x =>
    if a : x ∈ S₁ then f₁ ⟨x, a⟩ else f₂ ⟨x, (hc x).resolve_left a⟩
  have e₁ : ∀ x (a : x ∈ S₁), f x = f₁ ⟨x, a⟩ := fun x a => dite_eq_left a
  have e₂ : ∀ x (b : x ∈ S₂), f x = f₂ ⟨x, b⟩ := by
    intro x b
    by_cases a : x ∈ S₁
    · exact (e₁ x a).trans (agree x a b)
    · exact dite_eq_right a
  have c₁ : ContinuousOn f S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact f₁.continuous.congr fun x => (e₁ x.1 x.2).symm
  have c₂ : ContinuousOn f S₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact f₂.continuous.congr fun x => (e₂ x.1 x.2).symm
  have hu : S₁ ∪ S₂ = univ := eq_univ_of_forall hc
  exact ⟨⟨f, continuousOn_univ.1 (hu ▸ c₁.union_of_isOpen c₂ h₁ h₂)⟩, e₁, e₂⟩

def riseTime (l t : unitInterval) : unitInterval :=
  ⟨t + l * (1 - t), by
    have h₁ := l.2.1
    have h₂ := l.2.2
    have h₃ := t.2.1
    have h₄ := t.2.2
    constructor <;> nlinarith⟩

def liftTime (a t : unitInterval) : unitInterval :=
  ⟨t + a * max (0 : ℝ) (7 / 8 - (t : ℝ)), by
    have h₁ := a.2.1
    have h₂ := a.2.2
    have h₃ := t.2.1
    have h₄ := t.2.2
    have h₅ : 0 ≤ max (0 : ℝ) (7 / 8 - t) := le_max_left _ _
    have h₆ : max (0 : ℝ) (7 / 8 - t) ≤ 1 - t := max_le (by linarith) (by linarith)
    have h₇ := mul_le_of_le_one_left h₅ h₂
    exact ⟨add_nonneg h₃ (mul_nonneg h₁ h₅), by linarith⟩⟩

theorem le_liftTime (a t : unitInterval) : (t : ℝ) ≤ liftTime a t :=
  le_add_of_nonneg_right (mul_nonneg a.2.1 (le_max_left _ _))

theorem liftTime_of_le (a t : unitInterval) (h : 7 / 8 ≤ (t : ℝ)) : liftTime a t = t := by
  refine Subtype.ext ?_
  change (t : ℝ) + a * max (0 : ℝ) (7 / 8 - (t : ℝ)) = t
  rw [max_eq_left (by linarith), mul_zero, add_zero]

theorem liftTime_lt_one (a t : unitInterval) (h : (t : ℝ) < 1) : (liftTime a t : ℝ) < 1 := by
  have h₅ : 0 ≤ max (0 : ℝ) (7 / 8 - t) := le_max_left _ _
  have h₆ : max (0 : ℝ) (7 / 8 - t) < 1 - t := max_lt (by linarith) (by linarith)
  have h₇ := mul_le_of_le_one_left h₅ a.2.2
  change (t : ℝ) + a * max (0 : ℝ) (7 / 8 - (t : ℝ)) < 1
  linarith

section Rise

variable {k : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (k + 1))

def riseCos (l : unitInterval) (p : BallCell k) : ℝ :=
  (1 - l) * discCos p.2.1 / (1 + l * (‖p.1.1‖ * discCos p.2.1))

def riseSin (p : BallCell k) : ℝ := discScale p.2.1 * ‖p.2.1‖

def riseNorm (l : unitInterval) (p : BallCell k) : ℝ := Real.sqrt (riseCos l p ^ 2 + riseSin p ^ 2)

theorem riseSin_pos (p : BallCell k) (hp : p.2.1 ≠ 0) : 0 < riseSin p :=
  mul_pos (discScale_pos _) (norm_pos_iff.2 hp)

theorem riseDenom_pos (l : unitInterval) (p : BallCell k) :
    0 < 1 + (l : ℝ) * (‖p.1.1‖ * discCos p.2.1) :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg l.2.1 (cellDepth_nonneg p))

theorem riseCos_nonneg (l : unitInterval) (p : BallCell k) : 0 ≤ riseCos l p :=
  div_nonneg (mul_nonneg (sub_nonneg.2 l.2.2)
    (discCos_nonneg (mem_closedBall_zero_iff.1 p.2.2))) (riseDenom_pos l p).le

theorem riseCos_le (l : unitInterval) (p : BallCell k) : riseCos l p ≤ discCos p.2.1 := by
  have hc := discCos_nonneg (mem_closedBall_zero_iff.1 p.2.2)
  rw [riseCos, div_le_iff₀ (riseDenom_pos l p)]
  have h₁ := mul_nonneg l.2.1 hc
  have h₂ := mul_nonneg hc (mul_nonneg l.2.1 (cellDepth_nonneg p))
  nlinarith

theorem riseNorm_sq (l : unitInterval) (p : BallCell k) :
    riseNorm l p ^ 2 = riseCos l p ^ 2 + riseSin p ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem riseSin_le_riseNorm (l : unitInterval) (p : BallCell k) : riseSin p ≤ riseNorm l p :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

theorem riseNorm_pos (l : unitInterval) (p : BallCell k) (hp : p.2.1 ≠ 0) : 0 < riseNorm l p :=
  (riseSin_pos p hp).trans_le (riseSin_le_riseNorm l p)

theorem riseNorm_le_one (l : unitInterval) (p : BallCell k) : riseNorm l p ≤ 1 := by
  refine Real.sqrt_le_one.2 ?_
  have h : riseCos l p ^ 2 ≤ discCos p.2.1 ^ 2 := by
    have h₁ := riseCos_nonneg l p
    have h₂ := riseCos_le l p
    nlinarith
  have e := discCos_sq_add p.2.1
  unfold riseSin
  linarith

theorem riseSum_pos (l : unitInterval) (p : BallCell k) (hp : p.2.1 ≠ 0) :
    0 < riseNorm l p + riseCos l p :=
  add_pos_of_pos_of_nonneg (riseNorm_pos l p hp) (riseCos_nonneg l p)

def riseRadius (l : unitInterval) (p : BallCell k) : ℝ :=
  riseSin p / (riseNorm l p + riseCos l p)

theorem norm_riseVector (l : unitInterval) (p : BallCell k) (hp : p.2.1 ≠ 0) :
    ‖riseRadius l p • (‖p.2.1‖⁻¹ • p.2.1)‖ = riseRadius l p := by
  have h : 0 ≤ riseRadius l p := div_nonneg (riseSin_pos p hp).le (riseSum_pos l p hp).le
  rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp),
    mul_one, Real.norm_of_nonneg h]

theorem norm_risePoint (l : unitInterval) (p : BallCell k) :
    ‖riseNorm l p • p.1.1‖ = riseNorm l p * ‖p.1.1‖ := by
  rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ riseNorm l p from Real.sqrt_nonneg _)]

def cellRise (l : unitInterval) (p : BallCell k) (hp : p.2.1 ≠ 0) : BallCell k :=
  (⟨riseNorm l p • p.1.1, by
      rw [mem_ball_zero_iff, norm_risePoint]
      exact (mul_le_of_le_one_left (norm_nonneg _) (riseNorm_le_one l p)).trans_lt
        (mem_ball_zero_iff.1 p.1.2)⟩,
    ⟨riseRadius l p • (‖p.2.1‖⁻¹ • p.2.1), by
      rw [mem_closedBall_zero_iff, norm_riseVector l p hp]
      exact (div_le_one (riseSum_pos l p hp)).2
        ((riseSin_le_riseNorm l p).trans (le_add_of_nonneg_right (riseCos_nonneg l p)))⟩)

theorem cellRise_ne_zero (l : unitInterval) (p : BallCell k) (hp : p.2.1 ≠ 0) :
    (cellRise l p hp).2.1 ≠ 0 := by
  refine norm_ne_zero_iff.1 ?_
  change ‖riseRadius l p • (‖p.2.1‖⁻¹ • p.2.1)‖ ≠ 0
  rw [norm_riseVector l p hp]
  exact (div_pos (riseSin_pos p hp) (riseSum_pos l p hp)).ne'

theorem cellRise_eq_self (l : unitInterval) (p : BallCell k) (hp : p.2.1 ≠ 0)
    (hc : riseCos l p = discCos p.2.1) (hr : riseSin p / (1 + discCos p.2.1) = ‖p.2.1‖) :
    cellRise l p hp = p := by
  have hn : riseNorm l p = 1 := by
    have e : riseCos l p ^ 2 + riseSin p ^ 2 = 1 := by
      rw [hc]
      exact discCos_sq_add p.2.1
    rw [riseNorm, e, Real.sqrt_one]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change riseNorm l p • p.1.1 = p.1.1
    rw [hn, one_smul]
  · change riseRadius l p • (‖p.2.1‖⁻¹ • p.2.1) = p.2.1
    rw [riseRadius, hn, hc, hr, smul_inv_smul₀ (norm_ne_zero_iff.2 hp)]

theorem sin_div_one_add_cos (p : BallCell k) :
    riseSin p / (1 + discCos p.2.1) = ‖p.2.1‖ := by
  have h : (1 + ‖p.2.1‖ ^ 2) ≠ 0 := by positivity
  have e : 1 + discCos p.2.1 = discScale p.2.1 := by
    unfold discCos discScale
    field_simp
    ring
  rw [e, riseSin, mul_div_cancel_left₀ _ (discScale_pos _).ne']

theorem cellRise_zero (p : BallCell k) (hp : p.2.1 ≠ 0) : cellRise 0 p hp = p := by
  refine cellRise_eq_self 0 p hp ?_ (sin_div_one_add_cos p)
  change (1 - (0 : ℝ)) * discCos p.2.1 / (1 + (0 : ℝ) * (‖p.1.1‖ * discCos p.2.1)) = _
  rw [sub_zero, one_mul, zero_mul, add_zero, div_one]

theorem cellRise_of_norm_eq_one (l : unitInterval) (p : BallCell k) (hp : p.2.1 ≠ 0)
    (h : ‖p.2.1‖ = 1) : cellRise l p hp = p := by
  have hc : discCos p.2.1 = 0 := by
    unfold discCos
    rw [h, one_pow, sub_self, zero_div]
  refine cellRise_eq_self l p hp ?_ (sin_div_one_add_cos p)
  rw [riseCos, hc, mul_zero, zero_div]

theorem norm_cellRise_one (p : BallCell k) (hp : p.2.1 ≠ 0) : ‖(cellRise 1 p hp).2.1‖ = 1 := by
  change ‖riseRadius 1 p • (‖p.2.1‖⁻¹ • p.2.1)‖ = 1
  rw [norm_riseVector 1 p hp]
  have hc : riseCos 1 p = 0 := by
    change (1 - (1 : ℝ)) * discCos p.2.1 / _ = 0
    rw [sub_self, zero_mul, zero_div]
  have hn : riseNorm 1 p = riseSin p := by
    rw [riseNorm, hc, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (riseSin_pos p hp).le]
  rw [riseRadius, hc, hn, add_zero, div_self (riseSin_pos p hp).ne']

theorem discCos_riseVector (l : unitInterval) (p : BallCell k) (hp : p.2.1 ≠ 0) :
    discCos (cellRise l p hp).2.1 = riseCos l p / riseNorm l p ∧
      discScale (cellRise l p hp).2.1 = (riseNorm l p + riseCos l p) / riseNorm l p := by
  have hN := riseNorm_pos l p hp
  have hS := riseSum_pos l p hp
  have hsq := riseNorm_sq l p
  have hv : ‖(cellRise l p hp).2.1‖ = riseSin p / (riseNorm l p + riseCos l p) :=
    norm_riseVector l p hp
  have h₁ : 1 + ‖(cellRise l p hp).2.1‖ ^ 2 =
      2 * riseNorm l p / (riseNorm l p + riseCos l p) := by
    rw [hv]
    field_simp
    linear_combination -hsq
  have h₂ : 1 - ‖(cellRise l p hp).2.1‖ ^ 2 =
      2 * riseCos l p / (riseNorm l p + riseCos l p) := by
    rw [show 1 - ‖(cellRise l p hp).2.1‖ ^ 2 = 2 - (1 + ‖(cellRise l p hp).2.1‖ ^ 2) by ring, h₁]
    field_simp
    ring
  constructor
  · unfold discCos
    rw [h₁, h₂]
    field_simp
  · unfold discScale
    rw [h₁]
    field_simp

end Rise

section Upper

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B : CompactManifold.{u} (closedModel (2 * k))} {T : SurgeryTube V (k + 1) k}
  {s : Surgery T V'} {c : RelativeCobordism V V' B} (τ : SurgeryTrace T s c)

local notation "F" => EuclideanSpace ℝ (Fin (k + 1))

theorem rise_collar_identity (l w : ℝ) (hl : 0 ≤ l) (hw : 0 ≤ w) :
    1 - (1 - l) * w / (1 + l * w) / (2 * (1 + (1 - l) * w / (1 + l * w))) =
      (1 - w / (2 * (1 + w))) + l * (1 - (1 - w / (2 * (1 + w)))) := by
  have h₁ : 1 + l * w ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hl hw)).ne'
  have h₂ : 1 + w ≠ 0 := (add_pos_of_pos_of_nonneg one_pos hw).ne'
  have h₃ : 1 + (1 - l) * w / (1 + l * w) = (1 + w) / (1 + l * w) := by
    field_simp
    ring
  rw [h₃]
  field_simp
  ring

theorem cellPosition_cellRise (l : unitInterval) (p : BallCell k) (hp : p.2.1 ≠ 0)
    (hx : p.1.1 ≠ 0) (hx' : (cellRise l p hp).1.1 ≠ 0) :
    cellPosition (T := T) (cellRise l p hp) hx' =
      ((cellPosition (T := T) p hx).1, riseTime l (cellPosition (T := T) p hx).2) := by
  have hN := riseNorm_pos l p hp
  have hS := riseSum_pos l p hp
  obtain ⟨hcos, hscale⟩ := discCos_riseVector l p hp
  have hnorm : ‖(cellRise l p hp).1.1‖ = riseNorm l p * ‖p.1.1‖ := norm_risePoint l p
  have hsph : cellSphere (cellRise l p hp).1.1 hx' = cellSphere p.1.1 hx := by
    refine Subtype.ext ?_
    change ‖(cellRise l p hp).1.1‖⁻¹ • (riseNorm l p • p.1.1) = ‖p.1.1‖⁻¹ • p.1.1
    rw [hnorm, smul_smul, mul_inv, mul_comm (riseNorm l p)⁻¹, mul_assoc, inv_mul_cancel₀ hN.ne',
      mul_one]
  have hw : (‖(cellRise l p hp).1.1‖ * discScale (cellRise l p hp).2.1) • (cellRise l p hp).2.1 =
      (‖p.1.1‖ * discScale p.2.1) • p.2.1 := by
    change (‖(cellRise l p hp).1.1‖ * discScale (cellRise l p hp).2.1) •
      (riseRadius l p • (‖p.2.1‖⁻¹ • p.2.1)) = _
    rw [hnorm, hscale, smul_smul, smul_smul]
    refine congrArg (· • p.2.1) ?_
    have hn := norm_ne_zero_iff.2 hp
    rw [riseRadius, riseSin]
    field_simp
  have hd : ‖(cellRise l p hp).1.1‖ * discCos (cellRise l p hp).2.1 =
      ‖p.1.1‖ * riseCos l p := by
    rw [hnorm, hcos]
    field_simp
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change T.toFun (cellSphere (cellRise l p hp).1.1 hx', _) = T.toFun (cellSphere p.1.1 hx, _)
    rw [hsph, hw]
  · change 1 - ‖(cellRise l p hp).1.1‖ * discCos (cellRise l p hp).2.1 /
        (2 * (1 + ‖(cellRise l p hp).1.1‖ * discCos (cellRise l p hp).2.1)) =
      (1 - ‖p.1.1‖ * discCos p.2.1 / (2 * (1 + ‖p.1.1‖ * discCos p.2.1))) +
        l * (1 - (1 - ‖p.1.1‖ * discCos p.2.1 / (2 * (1 + ‖p.1.1‖ * discCos p.2.1))))
    have h₃ : ‖p.1.1‖ * riseCos l p =
        (1 - l) * (‖p.1.1‖ * discCos p.2.1) / (1 + l * (‖p.1.1‖ * discCos p.2.1)) := by
      rw [riseCos]
      ring
    rw [hd, h₃]
    exact rise_collar_identity l _ l.2.1 (cellDepth_nonneg p)

def upperOpen : Set c.total :=
  τ.handle.old '' {a | (a.1 : V × unitInterval).1 ∉ T.core} ∪ traceCell τ '' {p | p.2.1 ≠ 0}

def lowerOpen : Set c.total :=
  range (traceCell τ) ∪
    τ.handle.old '' {a | (a.1 : V × unitInterval).1 ∈ T.toFun '' (univ ×ˢ ball 0 (1 / 4))}

theorem isOpen_coreFree :
    IsOpen {a : τ.tube.complement | (a.1 : V × unitInterval).1 ∉ T.core} := by
  have h : IsClosed T.core := by
    have hc : Continuous T.toFun := T.isSmoothOpenEmbedding.isOpenEmbedding.continuous
    exact (isCompact_range (hc.comp (continuous_id.prodMk continuous_const))).isClosed
  exact h.isOpen_compl.preimage (continuous_fst.comp
    (continuous_subtype_val : Continuous fun a : τ.tube.complement => (a.1 : V × unitInterval)))

theorem isOpen_nonzeroCell : IsOpen {p : BallCell k | p.2.1 ≠ 0} :=
  isOpen_compl_singleton.preimage (continuous_subtype_val.comp continuous_snd)

theorem isOpen_upperOpen : IsOpen (upperOpen τ) :=
  ((isOpenEmbedding_traceOld τ).isOpenMap _ (isOpen_coreFree τ)).union
    ((isOpenEmbedding_traceCell τ).isOpenMap _ isOpen_nonzeroCell)

theorem isOpen_lowerOpen : IsOpen (lowerOpen τ) := by
  refine (isOpenEmbedding_traceCell τ).isOpen_range.union
    ((isOpenEmbedding_traceOld τ).isOpenMap _ ?_)
  have h : IsOpen (T.toFun '' (univ ×ˢ ball 0 (1 / 4))) :=
    T.isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  exact h.preimage (continuous_fst.comp
    (continuous_subtype_val : Continuous fun a : τ.tube.complement => (a.1 : V × unitInterval)))

theorem lowerOpen_union_upperOpen : lowerOpen τ ∪ upperOpen τ = univ := by
  refine eq_univ_of_forall fun y => ?_
  have hy : y ∈ range τ.handle.old ∪ range (traceCell τ) := by
    have h := range_old_union_range_cellMap (q := k + 1) (m := k) τ.handle
    exact h.symm ▸ mem_univ y
  rcases hy with ⟨a, rfl⟩ | h
  · by_cases hv : (a.1 : V × unitInterval).1 ∈ T.core
    · obtain ⟨v, hv⟩ := hv
      exact Or.inl (Or.inr ⟨a, ⟨(v, 0), ⟨mem_univ _, mem_ball_self (by norm_num)⟩, hv⟩, rfl⟩)
    · exact Or.inr (Or.inl ⟨a, hv, rfl⟩)
  · exact Or.inl (Or.inl h)

theorem preimage_upperOpen : traceCell τ ⁻¹' upperOpen τ = ballCellUpper k := by
  ext p
  constructor
  · rintro (⟨a, ha, e⟩ | ⟨q, hq, e⟩)
    · obtain ⟨hx, hpos⟩ := traceOld_eq_traceCell_iff τ p a e
      intro h
      refine ha ⟨cellSphere p.1.1 hx, ?_⟩
      rw [hpos]
      change T.toFun (_, 0) = T.toFun (_, (‖p.1.1‖ * discScale p.2.1) • p.2.1)
      rw [h, smul_zero]
    · obtain rfl := (isOpenEmbedding_traceCell τ).injective e
      exact hq
  · exact fun h => Or.inr ⟨p, h, rfl⟩

theorem range_upper_subset : range c.upper ⊆ upperOpen τ := by
  rintro _ ⟨v', rfl⟩
  have hv : v' ∈ range s.old ∪ range s.new := s.covers.symm ▸ mem_univ v'
  rcases hv with ⟨b, rfl⟩ | ⟨⟨x, y⟩, rfl⟩
  · have h : ((b.1, 1) : V × unitInterval) ∈ τ.tube.complement :=
      mem_traceComplement τ _ _ (Or.inl b.2)
    exact Or.inl ⟨⟨(b.1, 1), h⟩, b.2, (τ.upper_old b h).symm⟩
  · refine Or.inr ⟨(x, ⟨y.1, sphere_subset_closedBall y.2⟩), ?_, traceCell_sphere τ x y⟩
    exact ne_zero_of_mem_unit_sphere y

theorem exists_upperRetraction :
    ∃ R : C(unitInterval × upperOpen τ, upperOpen τ), (∀ y, R (0, y) = y) ∧
      (∀ y, (R (1, y)).1 ∈ range c.upper) ∧ ∀ l y, y.1 ∈ range c.upper → R (l, y) = y := by
  let So : Set τ.tube.complement := {a | (a.1 : V × unitInterval).1 ∉ T.core}
  let Sc : Set (BallCell k) := {p | p.2.1 ≠ 0}
  have ho := isOpenEmbedding_traceOld τ
  have hc := isOpenEmbedding_traceCell τ
  let eo := ho.isEmbedding.toHomeomorph
  let ec := hc.isEmbedding.toHomeomorph
  let W₁ : Set (unitInterval × upperOpen τ) := {w | w.2.1 ∈ τ.handle.old '' So}
  let W₂ : Set (unitInterval × upperOpen τ) := {w | w.2.1 ∈ traceCell τ '' Sc}
  have hsnd : Continuous fun w : unitInterval × upperOpen τ => w.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have h₁ : IsOpen W₁ := (ho.isOpenMap _ (isOpen_coreFree τ)).preimage hsnd
  have h₂ : IsOpen W₂ := (hc.isOpenMap _ isOpen_nonzeroCell).preimage hsnd
  have r₁ : ∀ w : W₁, w.1.2.1 ∈ range τ.handle.old := fun w => image_subset_range _ _ w.2
  have r₂ : ∀ w : W₂, w.1.2.1 ∈ range (traceCell τ) := fun w => image_subset_range _ _ w.2
  let a₁ : W₁ → τ.tube.complement := fun w => eo.symm ⟨w.1.2.1, r₁ w⟩
  let p₂ : W₂ → BallCell k := fun w => ec.symm ⟨w.1.2.1, r₂ w⟩
  have ea : ∀ w, τ.handle.old (a₁ w) = w.1.2.1 := fun w =>
    congrArg Subtype.val (eo.apply_symm_apply ⟨w.1.2.1, r₁ w⟩)
  have ep : ∀ w, traceCell τ (p₂ w) = w.1.2.1 := fun w =>
    congrArg Subtype.val (ec.apply_symm_apply ⟨w.1.2.1, r₂ w⟩)
  have ma : ∀ w, a₁ w ∈ So := by
    intro w
    obtain ⟨a, ha, e⟩ := w.2
    exact (ho.injective ((ea w).trans e.symm)) ▸ ha
  have mp : ∀ w, (p₂ w).2.1 ≠ 0 := by
    intro w
    obtain ⟨p, hp, e⟩ := w.2
    have h : p₂ w = p := hc.injective ((ep w).trans e.symm)
    rw [h]
    exact hp
  have ca : Continuous a₁ := eo.symm.continuous.comp
    ((hsnd.comp continuous_subtype_val).subtype_mk _)
  have cp : Continuous p₂ := ec.symm.continuous.comp
    ((hsnd.comp continuous_subtype_val).subtype_mk _)
  let Ro : W₁ → τ.tube.complement := fun w =>
    ⟨(((a₁ w).1 : V × unitInterval).1, riseTime w.1.1 ((a₁ w).1 : V × unitInterval).2),
      mem_traceComplement τ _ _ (Or.inl (ma w))⟩
  let Rc : W₂ → BallCell k := fun w => cellRise w.1.1 (p₂ w) (mp w)
  have cRo : Continuous Ro := by
    have hv : Continuous fun w : W₁ => ((a₁ w).1 : V × unitInterval) :=
      (continuous_subtype_val : Continuous fun a : τ.tube.complement =>
        (a.1 : V × unitInterval)).comp ca
    have hl : Continuous fun w : W₁ => (w.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have ht : Continuous fun w : W₁ => (((a₁ w).1 : V × unitInterval).2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp hv)
    refine Continuous.subtype_mk ((continuous_fst.comp hv).prodMk
      (Continuous.subtype_mk ?_ _)) _
    exact ht.add (hl.mul (continuous_const.sub ht))
  have cRc : Continuous Rc := by
    have hl : Continuous fun w : W₂ => (w.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hx : Continuous fun w : W₂ => (p₂ w).1.1 :=
      continuous_subtype_val.comp (continuous_fst.comp cp)
    have hz : Continuous fun w : W₂ => (p₂ w).2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp cp)
    have hsq : Continuous fun w : W₂ => 1 + ‖(p₂ w).2.1‖ ^ 2 := continuous_const.add (hz.norm.pow 2)
    have hpos : ∀ w : W₂, 1 + ‖(p₂ w).2.1‖ ^ 2 ≠ 0 := fun w => by positivity
    have hcos : Continuous fun w : W₂ => discCos (p₂ w).2.1 :=
      (continuous_const.sub (hz.norm.pow 2)).div hsq hpos
    have hrc : Continuous fun w : W₂ => riseCos w.1.1 (p₂ w) :=
      ((continuous_const.sub hl).mul hcos).div
        (continuous_const.add (hl.mul (hx.norm.mul hcos))) fun w => (riseDenom_pos _ _).ne'
    have hsin : Continuous fun w : W₂ => riseSin (p₂ w) :=
      (continuous_const.div hsq hpos).mul hz.norm
    have hn : Continuous fun w : W₂ => riseNorm w.1.1 (p₂ w) :=
      Real.continuous_sqrt.comp ((hrc.pow 2).add (hsin.pow 2))
    have hrad : Continuous fun w : W₂ => riseRadius w.1.1 (p₂ w) :=
      hsin.div (hn.add hrc) fun w => (riseSum_pos _ _ (mp w)).ne'
    exact (Continuous.subtype_mk (hn.smul hx) _).prodMk
      (Continuous.subtype_mk (hrad.smul ((hz.norm.inv₀ fun w =>
        norm_ne_zero_iff.2 (mp w)).smul hz)) _)
  have hcover : ∀ w : unitInterval × upperOpen τ, w ∈ W₁ ∨ w ∈ W₂ := fun w => w.2.2
  have agree : ∀ w (a : w ∈ W₁) (b : w ∈ W₂),
      τ.handle.old (Ro ⟨w, a⟩) = traceCell τ (Rc ⟨w, b⟩) := by
    intro w a b
    have e : τ.handle.old (a₁ ⟨w, a⟩) = traceCell τ (p₂ ⟨w, b⟩) :=
      (ea ⟨w, a⟩).trans (ep ⟨w, b⟩).symm
    obtain ⟨hx, hpos⟩ := traceOld_eq_traceCell_iff τ _ _ e
    have hx' : (Rc ⟨w, b⟩).1.1 ≠ 0 := smul_ne_zero (riseNorm_pos _ _ (mp _)).ne' hx
    obtain ⟨a', ha', e'⟩ := exists_traceOld_eq_traceCell τ (Rc ⟨w, b⟩) hx'
    have h : a' = Ro ⟨w, a⟩ := by
      refine Subtype.ext (ha'.trans ((cellPosition_cellRise w.1 _ (mp _) hx hx').trans ?_))
      rw [← hpos]
    rw [← h]
    exact e'
  obtain ⟨R, R₁, R₂⟩ := exists_glue_two W₁ W₂ h₁ h₂ hcover
    ⟨fun w => τ.handle.old (Ro w), ho.continuous.comp cRo⟩
    ⟨fun w => traceCell τ (Rc w), hc.continuous.comp cRc⟩ agree
  have mem : ∀ w, R w ∈ upperOpen τ := by
    intro w
    rcases hcover w with h | h
    · rw [R₁ w h]
      exact Or.inl ⟨Ro ⟨w, h⟩, ma ⟨w, h⟩, rfl⟩
    · rw [R₂ w h]
      exact Or.inr ⟨Rc ⟨w, h⟩, cellRise_ne_zero _ _ (mp ⟨w, h⟩), rfl⟩
  refine ⟨⟨fun w => ⟨R w, mem w⟩, R.continuous.subtype_mk _⟩, fun y => ?_, fun y => ?_,
    fun l y hy => ?_⟩
  · refine Subtype.ext ?_
    change R (0, y) = y.1
    rcases hcover (0, y) with h | h
    · rw [R₁ _ h]
      refine Eq.trans (congrArg τ.handle.old (Subtype.ext ?_)) (ea ⟨_, h⟩)
      refine Prod.ext rfl (Subtype.ext ?_)
      change (((a₁ ⟨_, h⟩).1 : V × unitInterval).2 : ℝ) + (0 : ℝ) * _ = _
      rw [zero_mul, add_zero]
    · rw [R₂ _ h]
      exact (congrArg (traceCell τ) (cellRise_zero _ (mp ⟨_, h⟩))).trans (ep ⟨_, h⟩)
  · change R (1, y) ∈ range c.upper
    rcases hcover (1, y) with h | h
    · rw [R₁ _ h]
      have hv : (((a₁ ⟨_, h⟩).1 : V × unitInterval).1) ∈ T.complement := ma ⟨_, h⟩
      have hm : (((((a₁ ⟨_, h⟩).1 : V × unitInterval).1), 1) : V × unitInterval) ∈
          τ.tube.complement := mem_traceComplement τ _ _ (Or.inl hv)
      refine ⟨s.old ⟨_, hv⟩, (τ.upper_old ⟨_, hv⟩ hm).trans
        (congrArg τ.handle.old (Subtype.ext (Prod.ext rfl (Subtype.ext ?_))))⟩
      change (1 : ℝ) = (((a₁ ⟨_, h⟩).1 : V × unitInterval).2 : ℝ) +
        (1 : ℝ) * (1 - (((a₁ ⟨_, h⟩).1 : V × unitInterval).2 : ℝ))
      rw [one_mul, add_sub_cancel]
    · rw [R₂ _ h]
      let q := cellRise (1 : unitInterval) (p₂ ⟨_, h⟩) (mp ⟨_, h⟩)
      have hq : ‖q.2.1‖ = 1 := norm_cellRise_one _ (mp ⟨_, h⟩)
      exact ⟨s.new (q.1, ⟨q.2.1, mem_sphere_zero_iff_norm.2 hq⟩),
        (traceCell_sphere τ q.1 ⟨q.2.1, mem_sphere_zero_iff_norm.2 hq⟩).symm⟩
  · refine Subtype.ext ?_
    change R (l, y) = y.1
    obtain ⟨v', hv'⟩ := hy
    have hv : v' ∈ range s.old ∪ range s.new := s.covers.symm ▸ mem_univ v'
    rcases hv with ⟨b, rfl⟩ | ⟨⟨x, z⟩, rfl⟩
    · have hm : ((b.1, 1) : V × unitInterval) ∈ τ.tube.complement :=
        mem_traceComplement τ _ _ (Or.inl b.2)
      have hy' : y.1 = τ.handle.old ⟨(b.1, 1), hm⟩ := hv'.symm.trans (τ.upper_old b hm)
      have h : (l, y) ∈ W₁ := ⟨⟨(b.1, 1), hm⟩, b.2, hy'.symm⟩
      rw [R₁ _ h]
      have ha : a₁ ⟨_, h⟩ = ⟨(b.1, 1), hm⟩ := ho.injective ((ea _).trans hy')
      refine Eq.trans (congrArg τ.handle.old (Subtype.ext ?_)) (ea ⟨_, h⟩)
      refine Prod.ext rfl (Subtype.ext ?_)
      change (((a₁ ⟨_, h⟩).1 : V × unitInterval).2 : ℝ) +
        (l : ℝ) * (1 - (((a₁ ⟨_, h⟩).1 : V × unitInterval).2 : ℝ)) = _
      rw [ha]
      change (1 : ℝ) + (l : ℝ) * (1 - 1) = 1
      rw [sub_self, mul_zero, add_zero]
    · let q : BallCell k := (x, ⟨z.1, sphere_subset_closedBall z.2⟩)
      have hy' : y.1 = traceCell τ q := hv'.symm.trans (traceCell_sphere τ x z).symm
      have h : (l, y) ∈ W₂ := ⟨q, ne_zero_of_mem_unit_sphere z, hy'.symm⟩
      rw [R₂ _ h]
      have hp : p₂ ⟨_, h⟩ = q := hc.injective ((ep _).trans hy')
      have hn : ‖(p₂ ⟨_, h⟩).2.1‖ = 1 := by
        rw [hp]
        exact mem_sphere_zero_iff_norm.1 z.2
      exact (congrArg (traceCell τ) (cellRise_of_norm_eq_one _ _ (mp ⟨_, h⟩) hn)).trans
        (ep ⟨_, h⟩)

theorem exists_tubeBump (T : SurgeryTube V (k + 1) k) :
    ∃ φ : C(V, unitInterval), ∀ (v : HandleSphere (k + 1)) (w : F), ‖w‖ ≤ 1 / 4 →
      φ (T.toFun (v, w)) = 1 := by
  have hT := T.isSmoothOpenEmbedding.isOpenEmbedding
  let e := hT.isEmbedding.toHomeomorph
  let K : Set V := T.toFun '' (univ ×ˢ closedBall 0 (1 / 2))
  have hK : IsClosed K :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hT.continuous).isClosed
  let ρ : ℝ → unitInterval := fun r => Set.projIcc 0 1 zero_le_one (2 - 4 * r)
  have hρ : Continuous ρ := continuous_projIcc.comp
    (continuous_const.sub (continuous_const.mul continuous_id))
  have zero : ∀ r : ℝ, 1 / 2 ≤ r → ρ r = 0 := fun r hr =>
    Set.projIcc_of_le_left zero_le_one (by linarith)
  obtain ⟨φ, h₁, -⟩ := exists_glue_two (range T.toFun) Kᶜ hT.isOpen_range hK.isOpen_compl
    (fun x => by
      by_cases h : x ∈ K
      · exact Or.inl (image_subset_range _ _ h)
      · exact Or.inr h)
    ⟨fun x => ρ ‖(e.symm x).2‖, hρ.comp (continuous_snd.comp e.symm.continuous).norm⟩
    (ContinuousMap.const _ 0) (by
      intro x a b
      refine zero _ (le_of_lt (not_le.1 fun h => b ?_))
      refine ⟨e.symm ⟨x, a⟩, ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, a⟩))
  refine ⟨φ, fun v w hw => ?_⟩
  rw [h₁ _ (mem_range_self (v, w))]
  have h : e.symm ⟨T.toFun (v, w), mem_range_self _⟩ = (v, w) := e.symm_apply_apply (v, w)
  change ρ ‖(e.symm ⟨T.toFun (v, w), _⟩).2‖ = 1
  rw [h]
  exact Set.projIcc_of_right_le zero_le_one (by change (1 : ℝ) ≤ 2 - 4 * ‖w‖; linarith)

theorem time_lt_one_of_mem_core (a : τ.tube.complement)
    (h : (a.1 : V × unitInterval).1 ∈ T.core) : ((a.1 : V × unitInterval).2 : ℝ) < 1 := by
  obtain ⟨v, hv⟩ := h
  refine lt_of_le_of_ne (a.1 : V × unitInterval).2.2.2 fun ht => a.2 ⟨v, ?_⟩
  change τ.tube.toFun (v, SmoothCobordism.halfSpaceOrigin (k + 1 + 1)) = a.1
  rw [τ.tube_apply]
  refine Prod.ext hv (Subtype.ext ?_)
  change 1 - (0 : ℝ) / (2 * (1 + 0)) = ((a.1 : V × unitInterval).2 : ℝ)
  rw [zero_div, sub_zero, ht]

theorem traceOld_lift_mem_range (p : BallCell k) (a a' : τ.tube.complement)
    (e : τ.handle.old a = traceCell τ p)
    (hv : (a'.1 : V × unitInterval).1 = (a.1 : V × unitInterval).1)
    (ht : ((a.1 : V × unitInterval).2 : ℝ) ≤ (a'.1 : V × unitInterval).2) :
    τ.handle.old a' ∈ range (traceCell τ) := by
  obtain ⟨hx, hpos⟩ := traceOld_eq_traceCell_iff τ p a e
  have hh : 1 / 2 < ((a.1 : V × unitInterval).2 : ℝ) := by
    rw [hpos]
    exact half_lt_collarTime _ (cellDepth_nonneg p)
  have hw : collarWeight (a.1 : V × unitInterval).2 = ‖p.1.1‖ * discCos p.2.1 := by
    rw [hpos]
    exact collarWeight_collarTime _ (cellDepth_nonneg p)
  have hz := mem_closedBall_zero_iff.1 p.2.2
  refine traceOld_mem_range_traceCell τ a' (cellSphere p.1.1 hx)
    ((‖p.1.1‖ * discScale p.2.1) • p.2.1) (hv.trans (by rw [hpos]; rfl)) (hh.trans_le ht) ?_
  have hle := collarWeight_le hh ht
  have h0 := collarWeight_nonneg (hh.trans_le ht) (a'.1 : V × unitInterval).2.2.2
  rw [hw] at hle
  have hn : ‖(‖p.1.1‖ * discScale p.2.1) • p.2.1‖ = ‖p.1.1‖ * (discScale p.2.1 * ‖p.2.1‖) := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (discScale_pos _).le),
      mul_assoc]
  have hsum : (‖p.1.1‖ * discCos p.2.1) ^ 2 +
      (‖p.1.1‖ * (discScale p.2.1 * ‖p.2.1‖)) ^ 2 = ‖p.1.1‖ ^ 2 := by
    linear_combination ‖p.1.1‖ ^ 2 * discCos_sq_add p.2.1
  have hsq : ‖p.1.1‖ ^ 2 < 1 := by
    have := mem_ball_zero_iff.1 p.1.2
    nlinarith [norm_nonneg p.1.1]
  have h2 := pow_le_pow_left₀ h0 hle 2
  rw [hn]
  linarith

theorem exists_lowerDeformation :
    ∃ D : C(unitInterval × lowerOpen τ, lowerOpen τ), (∀ y, D (0, y) = y) ∧
      (∀ y, (D (1, y)).1 ∈ range (traceCell τ)) ∧
      (∀ l y, y.1 ∈ range (traceCell τ) → (D (l, y)).1 ∈ range (traceCell τ)) ∧
      ∀ l y, y.1 ∈ upperOpen τ → (D (l, y)).1 ∈ upperOpen τ := by
  obtain ⟨φ, hφ⟩ := exists_tubeBump T
  have ho := isOpenEmbedding_traceOld τ
  have hc := isOpenEmbedding_traceCell τ
  let eo := ho.isEmbedding.toHomeomorph
  let Sc : Set (BallCell k) := {p | ‖p.1.1‖ < 1 / 8}
  let W₁ : Set (unitInterval × lowerOpen τ) := {w | w.2.1 ∈ range τ.handle.old}
  let W₂ : Set (unitInterval × lowerOpen τ) := {w | w.2.1 ∈ traceCell τ '' Sc}
  have hsnd : Continuous fun w : unitInterval × lowerOpen τ => w.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have h₁ : IsOpen W₁ := ho.isOpen_range.preimage hsnd
  have h₂ : IsOpen W₂ := (hc.isOpenMap _ (isOpen_lt
    (continuous_subtype_val.comp continuous_fst).norm continuous_const)).preimage hsnd
  let a₁ : W₁ → τ.tube.complement := fun w => eo.symm ⟨w.1.2.1, w.2⟩
  have ea : ∀ w, τ.handle.old (a₁ w) = w.1.2.1 := fun w =>
    congrArg Subtype.val (eo.apply_symm_apply ⟨w.1.2.1, w.2⟩)
  have ca : Continuous a₁ := eo.symm.continuous.comp
    ((hsnd.comp continuous_subtype_val).subtype_mk _)
  have cv : Continuous fun w : W₁ => ((a₁ w).1 : V × unitInterval) :=
    (continuous_subtype_val : Continuous fun a : τ.tube.complement =>
      (a.1 : V × unitInterval)).comp ca
  let amount : W₁ → unitInterval := fun w =>
    ⟨(w.1.1 : ℝ) * (φ ((a₁ w).1 : V × unitInterval).1 : ℝ),
      mul_nonneg w.1.1.2.1 (φ _).2.1,
      (mul_le_mul w.1.1.2.2 (φ _).2.2 (φ _).2.1 zero_le_one).trans (mul_one 1).le⟩
  have mD : ∀ w : W₁, ((((a₁ w).1 : V × unitInterval).1,
      liftTime (amount w) ((a₁ w).1 : V × unitInterval).2) : V × unitInterval) ∈
        τ.tube.complement := by
    intro w
    refine mem_traceComplement τ _ _ ?_
    by_cases h : ((a₁ w).1 : V × unitInterval).1 ∈ T.core
    · exact Or.inr (liftTime_lt_one _ _ (time_lt_one_of_mem_core τ _ h))
    · exact Or.inl h
  let Do : W₁ → τ.tube.complement := fun w => ⟨_, mD w⟩
  have cDo : Continuous Do := by
    have hl : Continuous fun w : W₁ => (w.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have ht : Continuous fun w : W₁ => (((a₁ w).1 : V × unitInterval).2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp cv)
    have hamount : Continuous fun w : W₁ => (amount w : ℝ) :=
      hl.mul (continuous_subtype_val.comp (φ.continuous.comp (continuous_fst.comp cv)))
    refine Continuous.subtype_mk ((continuous_fst.comp cv).prodMk
      (Continuous.subtype_mk ?_ _)) _
    exact ht.add (hamount.mul (continuous_const.max (continuous_const.sub ht)))
  have hcover : ∀ w : unitInterval × lowerOpen τ, w ∈ W₁ ∨ w ∈ W₂ := by
    intro w
    have hy : w.2.1 ∈ range τ.handle.old ∪ range (traceCell τ) := by
      have h := range_old_union_range_cellMap (q := k + 1) (m := k) τ.handle
      exact h.symm ▸ mem_univ w.2.1
    rcases hy with h | ⟨p, hp⟩
    · exact Or.inl h
    · by_cases hx : p.1.1 = 0
      · refine Or.inr ⟨p, ?_, hp⟩
        change ‖p.1.1‖ < 1 / 8
        rw [hx, norm_zero]
        norm_num
      · obtain ⟨a, -, e⟩ := exists_traceOld_eq_traceCell τ p hx
        exact Or.inl ⟨a, e.trans hp⟩
  have same : ∀ w (a : w ∈ W₁), w ∈ W₂ → Do ⟨w, a⟩ = a₁ ⟨w, a⟩ := by
    intro w a b
    obtain ⟨p, hp, e⟩ := b
    obtain ⟨hx, hpos⟩ := traceOld_eq_traceCell_iff τ p (a₁ ⟨w, a⟩) ((ea ⟨w, a⟩).trans e.symm)
    have ht : 7 / 8 ≤ (((a₁ ⟨w, a⟩).1 : V × unitInterval).2 : ℝ) := by
      rw [hpos]
      change 7 / 8 ≤ 1 - ‖p.1.1‖ * discCos p.2.1 / (2 * (1 + ‖p.1.1‖ * discCos p.2.1))
      have h0 := cellDepth_nonneg p
      have hcos : discCos p.2.1 ≤ 1 := by
        unfold discCos
        rw [div_le_one (by positivity)]
        linarith [sq_nonneg ‖p.2.1‖]
      have h1 : ‖p.1.1‖ * discCos p.2.1 ≤ 1 / 8 :=
        (mul_le_of_le_one_right (norm_nonneg _) hcos).trans (le_of_lt hp)
      have h2 : ‖p.1.1‖ * discCos p.2.1 / (2 * (1 + ‖p.1.1‖ * discCos p.2.1)) ≤ 1 / 8 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    exact Subtype.ext (Prod.ext rfl (liftTime_of_le _ _ ht))
  have agree : ∀ w (a : w ∈ W₁) (b : w ∈ W₂), τ.handle.old (Do ⟨w, a⟩) = w.2.1 := by
    intro w a b
    rw [same w a b]
    exact ea _
  obtain ⟨D, D₁, D₂⟩ := exists_glue_two W₁ W₂ h₁ h₂ hcover
    ⟨fun w => τ.handle.old (Do w), ho.continuous.comp cDo⟩
    ⟨fun w => w.1.2.1, hsnd.comp continuous_subtype_val⟩ agree
  have cell : ∀ w : unitInterval × lowerOpen τ, w.2.1 ∈ range (traceCell τ) →
      D w ∈ range (traceCell τ) := by
    intro w hw
    rcases hcover w with h | h
    · obtain ⟨p, hp⟩ := hw
      rw [D₁ w h]
      exact traceOld_lift_mem_range τ p (a₁ ⟨w, h⟩) _ ((ea _).trans hp.symm) rfl
        (le_liftTime _ _)
    · rw [D₂ w h]
      exact hw
  have mem : ∀ w, D w ∈ lowerOpen τ := by
    intro w
    rcases w.2.2 with h | ⟨a, ha, e⟩
    · exact Or.inl (cell w h)
    · have hw : w ∈ W₁ := ⟨a, e⟩
      rw [D₁ w hw]
      have h : a₁ ⟨w, hw⟩ = a := ho.injective ((ea _).trans e.symm)
      refine Or.inr ⟨Do ⟨w, hw⟩, ?_, rfl⟩
      change ((a₁ ⟨w, hw⟩).1 : V × unitInterval).1 ∈ T.toFun '' (univ ×ˢ ball 0 (1 / 4))
      rw [h]
      exact ha
  refine ⟨⟨fun w => ⟨D w, mem w⟩, D.continuous.subtype_mk _⟩, fun y => ?_, fun y => ?_,
    fun l y hy => cell (l, y) hy, fun l y hy => ?_⟩
  · refine Subtype.ext ?_
    change D (0, y) = y.1
    rcases hcover (0, y) with h | h
    · rw [D₁ _ h]
      refine Eq.trans (congrArg τ.handle.old (Subtype.ext ?_)) (ea ⟨_, h⟩)
      refine Prod.ext rfl (Subtype.ext ?_)
      change (((a₁ ⟨_, h⟩).1 : V × unitInterval).2 : ℝ) +
        (0 : ℝ) * (φ ((a₁ ⟨_, h⟩).1 : V × unitInterval).1 : ℝ) * _ = _
      rw [zero_mul, zero_mul, add_zero]
    · exact D₂ _ h
  · change D (1, y) ∈ range (traceCell τ)
    rcases y.2 with h | ⟨a, ha, e⟩
    · exact cell (1, y) h
    rcases hcover (1, y) with h | h
    swap
    · rw [D₂ _ h]
      exact image_subset_range _ _ h
    rw [D₁ _ h]
    have haa : a₁ ⟨_, h⟩ = a := ho.injective ((ea _).trans e.symm)
    obtain ⟨⟨v, w⟩, ⟨-, hw⟩, hvw⟩ := ha
    have hw' : ‖w‖ < 1 / 4 := mem_ball_zero_iff.1 hw
    have hv : ((a₁ ⟨_, h⟩).1 : V × unitInterval).1 = T.toFun (v, w) := by
      rw [haa, hvw]
    have hone : amount ⟨_, h⟩ = 1 := by
      refine Subtype.ext ?_
      change (1 : ℝ) * (φ ((a₁ ⟨_, h⟩).1 : V × unitInterval).1 : ℝ) = 1
      rw [hv, hφ v w hw'.le, Set.Icc.coe_one, one_mul]
    have htime : 7 / 8 ≤ (liftTime (amount ⟨_, h⟩) ((a₁ ⟨_, h⟩).1 : V × unitInterval).2 : ℝ) := by
      rw [hone]
      change 7 / 8 ≤ (((a₁ ⟨_, h⟩).1 : V × unitInterval).2 : ℝ) +
        1 * max 0 (7 / 8 - (((a₁ ⟨_, h⟩).1 : V × unitInterval).2 : ℝ))
      rw [one_mul]
      linarith [le_max_right (0 : ℝ) (7 / 8 - (((a₁ ⟨_, h⟩).1 : V × unitInterval).2 : ℝ))]
    refine traceOld_mem_range_traceCell τ (Do ⟨_, h⟩) v w hv
      (lt_of_lt_of_le (by norm_num) htime) ?_
    have hle := collarWeight_le (by norm_num : (1 / 2 : ℝ) < 7 / 8) htime
    have h0 := collarWeight_nonneg (lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 7 / 8) htime)
      (liftTime (amount ⟨_, h⟩) ((a₁ ⟨_, h⟩).1 : V × unitInterval).2).2.2
    have h3 : collarWeight (7 / 8) = 1 / 3 := by
      unfold collarWeight
      norm_num
    rw [h3] at hle
    have h4 := pow_le_pow_left₀ h0 hle 2
    have h5 := pow_le_pow_left₀ (norm_nonneg w) hw'.le 2
    change collarWeight (liftTime (amount ⟨_, h⟩) _) ^ 2 + ‖w‖ ^ 2 < 1
    norm_num at h4 h5
    linarith
  · change D (l, y) ∈ upperOpen τ
    rcases hcover (l, y) with h | h
    swap
    · rw [D₂ _ h]
      exact hy
    rw [D₁ _ h]
    refine Or.inl ⟨Do ⟨_, h⟩, ?_, rfl⟩
    change ((a₁ ⟨_, h⟩).1 : V × unitInterval).1 ∉ T.core
    rcases hy with ⟨a, ha, e⟩ | ⟨p, hp, e⟩
    · have haa : a₁ ⟨_, h⟩ = a := ho.injective ((ea _).trans e.symm)
      rw [haa]
      exact ha
    · obtain ⟨hx, hpos⟩ := traceOld_eq_traceCell_iff τ p (a₁ ⟨_, h⟩) ((ea _).trans e.symm)
      rw [hpos]
      rintro ⟨v, hv⟩
      have h' := congrArg Prod.snd (T.isSmoothOpenEmbedding.isOpenEmbedding.injective hv)
      exact (smul_ne_zero (mul_pos (norm_pos_iff.2 hx) (discScale_pos _)).ne' hp) h'.symm

include τ in
theorem exists_sheetEquiv_upper {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E]
    [ContinuousConstSMul Γ E] (p : C(E, c.total)) (hp : IsQuotientCoveringMap p Γ)
    (hm : ∀ g : Γ, MapsTo (deckMap (E := E) g) (p ⁻¹' range c.upper) (p ⁻¹' range c.upper))
    (n : ℕ) :
    ∃ Θ : (Γ →₀ Relative.Homology ℤ (ballCellUpper k) n) ≃ₗ[ℤ]
        Relative.Homology ℤ (p ⁻¹' range c.upper) n,
      ∀ (g : Γ) z, Θ (Finsupp.single g z) =
        (Relative.inducedMap ℤ (p ⁻¹' range c.upper) (p ⁻¹' range c.upper) (deckMap g)
          (hm g)).homologyMap n (Θ (Finsupp.single 1 z)) := by
  have : LocallyPathConnectedSpace (ball (0 : F) 1) := isOpen_ball.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (closedBall (0 : F) 1) :=
    (convex_closedBall (0 : F) 1).locallyPathConnectedSpace
  obtain ⟨D, D0, D1, Dj, DU⟩ := exists_lowerDeformation τ
  obtain ⟨R, R0, R1, RA⟩ := exists_upperRetraction τ
  have h := exists_sheetEquiv p hp
    (⟨traceCell τ, (isOpenEmbedding_traceCell τ).continuous⟩ : C(BallCell k, c.total))
    (isOpenEmbedding_traceCell τ) (upperOpen τ) (lowerOpen τ) (isOpen_upperOpen τ)
    (isOpen_lowerOpen τ) (lowerOpen_union_upperOpen τ) subset_union_left D D0 D1 Dj DU
    (range c.upper) (range_upper_subset τ) R R0 R1 RA hm n
  rw [show (⟨traceCell τ, (isOpenEmbedding_traceCell τ).continuous⟩ : C(BallCell k, c.total)) ⁻¹'
    upperOpen τ = ballCellUpper k from preimage_upperOpen τ] at h
  exact h

include τ in
theorem exists_basis_relativeHomology_upper_of_trace {E Γ : Type u} [TopologicalSpace E] [Group Γ]
    [MulAction Γ E] [ContinuousConstSMul Γ E] (p : C(E, c.total)) (hp : IsQuotientCoveringMap p Γ)
    (hm : ∀ g : Γ, MapsTo (⟨fun e => g • e, continuous_const_smul g⟩ : C(E, E))
      (p ⁻¹' range c.upper) (p ⁻¹' range c.upper)) :
    ∃ y : Relative.Homology ℤ (p ⁻¹' range c.upper) (k + 1),
      Bijective (Finsupp.linearCombination ℤ fun g : Γ =>
        (Relative.inducedMap ℤ _ _ ⟨fun e => g • e, continuous_const_smul g⟩ (hm g)).homologyMap
          (k + 1) y) := by
  obtain ⟨Θ, hΘ⟩ := exists_sheetEquiv_upper τ p hp hm (k + 1)
  let e : ℤ ≃ₗ[ℤ] Relative.Homology ℤ (ballCellUpper k) (k + 1) :=
    (modelHomologyEquiv k).symm.trans
      ((LinearEquiv.ofBijective _ (quasiIso_modelToBall k (k + 1))).trans
        (LinearEquiv.ofBijective _ (quasiIso_upperCellMap k (k + 1))))
  exact exists_basis_of_local e Θ
    (fun g => (Relative.inducedMap ℤ (p ⁻¹' range c.upper) (p ⁻¹' range c.upper) (deckMap g)
      (hm g)).homologyMap (k + 1)) hΘ

end Upper

end Novikov.WallSurgery.Odd
