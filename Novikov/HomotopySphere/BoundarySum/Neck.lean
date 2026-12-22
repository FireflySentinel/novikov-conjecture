module

public import Novikov.HomotopySphere.BoundarySum.Cover
public import Novikov.HomotopySphere.BoundaryGluing

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (openUnitBall)

variable {n : ℕ}

def neckPoint {M : Type*} (d : openUnitBall n → M) (z : halfBall n) : M × EuclideanHalfSpace 1 :=
  (d (halfTail z), halfLine (z.1.1 0) (z.1.2 0 rfl))

theorem exists_halfRadius_eq_half (n : ℕ) : ∃ z : halfBall n, halfRadius z = 1 / 2 := by
  have h : euclideanNorm (Pi.single 0 (1 / 2) : Fin (n + 1) → ℝ) = 1 / 2 := by
    rw [euclideanNorm, PiLp.toLp_single, PiLp.norm_single]
    norm_num
  refine ⟨⟨⟨Pi.single 0 (1 / 2), fun i hi => ?_⟩,
    show euclideanNorm (Pi.single 0 (1 / 2) : Fin (n + 1) → ℝ) < 1 by rw [h]; norm_num⟩, h⟩
  obtain rfl : i = 0 := Fin.ext hi
  rw [Pi.single_eq_same]
  norm_num

theorem ne_halfCenter_of_halfRadius_pos {z : halfBall n} (h : 0 < halfRadius z) :
    z ≠ halfCenter n :=
  fun e => h.ne' (halfRadius_eq_zero.2 e)

theorem contractibleSpace_halfBall_radii (n : ℕ) {S : Set ℝ} (hS : Convex ℝ S)
    (hS01 : S ⊆ Ioo 0 1) (hS2 : (1 / 2 : ℝ) ∈ S) :
    ContractibleSpace {z : halfBall n // halfRadius z ∈ S} := by
  set e₀ : Fin (n + 1) → ℝ := Pi.single 0 1 with he₀
  have hr (z : {z : halfBall n // halfRadius z ∈ S}) : 0 < halfRadius z.1 := (hS01 z.2).1
  let u : I × {z : halfBall n // halfRadius z ∈ S} → Fin (n + 1) → ℝ := fun p =>
    (1 - (p.1 : ℝ)) • (halfRadius p.2.1)⁻¹ • p.2.1.1.1 + (p.1 : ℝ) • e₀
  let ρ : I × {z : halfBall n // halfRadius z ∈ S} → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * halfRadius p.2.1 + (p.1 : ℝ) / 2
  have hu0 (p) : u p 0 = (1 - (p.1 : ℝ)) * ((halfRadius p.2.1)⁻¹ * p.2.1.1.1 0) + (p.1 : ℝ) := by
    change (1 - (p.1 : ℝ)) * ((halfRadius p.2.1)⁻¹ * p.2.1.1.1 0) + (p.1 : ℝ) * e₀ 0 = _
    rw [he₀, Pi.single_eq_same, mul_one]
  have hu0' (p) : 0 ≤ u p 0 := by
    rw [hu0]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 p.1.2.2)
      (mul_nonneg (inv_nonneg.2 (hr p.2).le) (p.2.1.1.2 0 rfl))) p.1.2.1
  have hune (p) : u p ≠ 0 := fun h => by
    have h0 := hu0 p
    rw [h, Pi.zero_apply] at h0
    have h1 : 0 ≤ (1 - (p.1 : ℝ)) * ((halfRadius p.2.1)⁻¹ * p.2.1.1.1 0) :=
      mul_nonneg (sub_nonneg.2 p.1.2.2)
        (mul_nonneg (inv_nonneg.2 (hr p.2).le) (p.2.1.1.2 0 rfl))
    have hs : (p.1 : ℝ) = 0 := le_antisymm (by linarith) p.1.2.1
    have h2 : (halfRadius p.2.1)⁻¹ • p.2.1.1.1 = 0 := by
      have : u p = (halfRadius p.2.1)⁻¹ • p.2.1.1.1 := by
        simp only [u, hs, sub_zero, one_smul, zero_smul, add_zero]
      rw [← this, h]
    have h3 := congrArg euclideanNorm h2
    rw [euclideanNorm_smul, abs_of_pos (inv_pos.2 (hr p.2)), euclideanNorm_eq_zero.2 rfl] at h3
    change (halfRadius p.2.1)⁻¹ * halfRadius p.2.1 = 0 at h3
    rw [inv_mul_cancel₀ (hr p.2).ne'] at h3
    exact one_ne_zero h3
  have huN (p) : 0 < euclideanNorm (u p) :=
    (euclideanNorm_nonneg _).lt_of_ne' fun h => hune p (euclideanNorm_eq_zero.1 h)
  have hρS (p) : ρ p ∈ S := by
    have h := hS p.2.2 hS2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 (p.1 : ℝ))
    rw [smul_eq_mul, smul_eq_mul, mul_one_div] at h
    exact h
  have hρ0 (p) : 0 < ρ p := (hS01 (hρS p)).1
  have hρ1 (p) : ρ p < 1 := (hS01 (hρS p)).2
  have hN (p) : euclideanNorm ((ρ p / euclideanNorm (u p)) • u p) = ρ p := by
    rw [euclideanNorm_smul, abs_of_nonneg (div_nonneg (hρ0 p).le (huN p).le),
      div_mul_cancel₀ _ (huN p).ne']
  let H : I × {z : halfBall n // halfRadius z ∈ S} → {z : halfBall n // halfRadius z ∈ S} :=
    fun p => ⟨⟨⟨(ρ p / euclideanNorm (u p)) • u p, fun i hi => by
        obtain rfl : i = 0 := Fin.ext hi
        exact mul_nonneg (div_nonneg (hρ0 p).le (huN p).le) (hu0' p)⟩,
      show euclideanNorm _ < 1 by rw [hN]; exact hρ1 p⟩, by
        change euclideanNorm ((ρ p / euclideanNorm (u p)) • u p) ∈ S
        rw [hN]
        exact hρS p⟩
  have hs : Continuous fun p : I × {z : halfBall n // halfRadius z ∈ S} => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hR : Continuous fun p : I × {z : halfBall n // halfRadius z ∈ S} => halfRadius p.2.1 :=
    continuous_halfRadius.comp (continuous_subtype_val.comp continuous_snd)
  have hv : Continuous fun p : I × {z : halfBall n // halfRadius z ∈ S} => p.2.1.1.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))
  have huc : Continuous u :=
    ((continuous_const.sub hs).smul ((hR.inv₀ fun p => (hr p.2).ne').smul hv)).add
      (hs.smul continuous_const)
  have hρc : Continuous ρ := ((continuous_const.sub hs).mul hR).add (hs.div_const 2)
  have hnc : Continuous fun p => euclideanNorm (u p) := ((PiLp.continuous_toLp 2 _).comp huc).norm
  have hHc : Continuous H :=
    Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
      ((hρc.div hnc fun p => (huN p).ne').smul huc) _) _) _
  obtain ⟨c, hc⟩ := exists_halfRadius_eq_half n
  have hcS : halfRadius c ∈ S := hc ▸ hS2
  let z₁ : {z : halfBall n // halfRadius z ∈ S} := H (1, ⟨c, hcS⟩)
  refine (contractible_iff_id_nullhomotopic _).2 ⟨z₁, ⟨{ toFun := H
                                                         continuous_toFun := hHc
                                                         map_zero_left := fun z => ?_
                                                         map_one_left := fun z => ?_ }⟩⟩
  · refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    change (ρ (0, z) / euclideanNorm (u (0, z))) • u (0, z) = z.1.1.1
    have h1 : u (0, z) = (halfRadius z.1)⁻¹ • z.1.1.1 := by
      simp [u]
    have h2 : euclideanNorm (u (0, z)) = 1 := by
      rw [h1, euclideanNorm_smul, abs_of_pos (inv_pos.2 (hr z))]
      exact inv_mul_cancel₀ (hr z).ne'
    have h3 : ρ (0, z) = halfRadius z.1 := by
      simp [ρ]
    rw [h2, h3, div_one, h1, smul_smul, mul_inv_cancel₀ (hr z).ne', one_smul]
  · refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    have h1 (w : {z : halfBall n // halfRadius z ∈ S}) : u (1, w) = e₀ := by
      simp [u]
    have h2 (w : {z : halfBall n // halfRadius z ∈ S}) : ρ (1, w) = 1 / 2 := by
      simp [ρ]
    change (ρ (1, z) / euclideanNorm (u (1, z))) • u (1, z) =
      (ρ (1, ⟨c, hcS⟩) / euclideanNorm (u (1, ⟨c, hcS⟩))) • u (1, ⟨c, hcS⟩)
    rw [h1, h1, h2, h2]

def collarModel {M : Type*} (p : M) : Set (M × EuclideanHalfSpace 1) :=
  {q | q.2.1 0 < 1 ∧ q ≠ (p, halfLine 0 le_rfl)}

theorem halfLine_half_mem {M : Type*} (p y : M) :
    (y, halfLine (1 / 2) (by norm_num)) ∈ collarModel p := by
  refine ⟨show (1 / 2 : ℝ) < 1 by norm_num, fun h => ?_⟩
  have h' := congrArg (fun q : M × EuclideanHalfSpace 1 => q.2.1 0) h
  change (1 / 2 : ℝ) = 0 at h'
  norm_num at h'

def collarSection {M : Type*} [TopologicalSpace M] (p : M) : C(M, collarModel p) :=
  ⟨fun y => ⟨(y, halfLine (1 / 2) (by norm_num)), halfLine_half_mem p y⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

def collarProjection {M : Type*} [TopologicalSpace M] (p : M) : C(collarModel p, M) :=
  ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩

theorem collarSection_comp_collarProjection_homotopic {M : Type*} [TopologicalSpace M] (p : M) :
    ((collarSection p).comp (collarProjection p)).Homotopic
      (ContinuousMap.id (collarModel p)) := by
  let t : I × collarModel p → ℝ := fun a => (1 - (a.1 : ℝ)) * (1 / 2) + (a.1 : ℝ) * a.2.1.2.1 0
  have ht0 (a) : 0 ≤ t a :=
    add_nonneg (mul_nonneg (sub_nonneg.2 a.1.2.2) (by norm_num)) (mul_nonneg a.1.2.1 a.2.1.2.2)
  have ht1 (a) : t a < 1 := by
    have h1 : a.2.1.2.1 0 < 1 := a.2.2.1
    have h2 := a.1.2.1
    have h3 := a.1.2.2
    change (1 - (a.1 : ℝ)) * (1 / 2) + (a.1 : ℝ) * a.2.1.2.1 0 < 1
    rcases h2.lt_or_eq with h | h
    · have h4 := mul_lt_mul_of_pos_left h1 h
      linarith
    · rw [← h]
      norm_num
  have hne (a) : (a.2.1.1, halfLine (t a) (ht0 a)) ≠ (p, halfLine 0 le_rfl) := fun h => by
    have h1 : a.2.1.1 = p := congrArg Prod.fst h
    have h2 := congrArg (fun q : M × EuclideanHalfSpace 1 => q.2.1 0) h
    change t a = 0 at h2
    have h3 : (1 - (a.1 : ℝ)) * (1 / 2) = 0 ∧ (a.1 : ℝ) * a.2.1.2.1 0 = 0 :=
      (add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.2 a.1.2.2) (by norm_num))
        (mul_nonneg a.1.2.1 a.2.1.2.2)).1 h2
    have hs : (a.1 : ℝ) = 1 := by linarith [h3.1]
    have h4 : a.2.1.2.1 0 = 0 := by
      have h := h3.2
      rwa [hs, one_mul] at h
    refine a.2.2.2 (Prod.ext h1 (Subtype.ext ?_))
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h4
  refine ⟨{ toFun := fun a => ⟨(a.2.1.1, halfLine (t a) (ht0 a)), ht1 a, hne a⟩
            continuous_toFun := ?_
            map_zero_left := fun q => ?_
            map_one_left := fun q => ?_ }⟩
  · have htc : Continuous t := by
      have hs : Continuous fun a : I × collarModel p => (a.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have hc : Continuous fun a : I × collarModel p => a.2.1.2.1 0 :=
        contMDiff_halfLineCoordinate.continuous.comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
      exact ((continuous_const.sub hs).mul continuous_const).add (hs.mul hc)
    refine Continuous.subtype_mk ?_ _
    refine (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk ?_
    refine Continuous.subtype_mk ?_ _
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => htc)
  · refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change (1 - ((0 : I) : ℝ)) * (1 / 2) + ((0 : I) : ℝ) * q.1.2.1 0 = 1 / 2
    simp
  · refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change (1 - ((1 : I) : ℝ)) * (1 / 2) + ((1 : I) : ℝ) * q.1.2.1 0 = q.1.2.1 0
    simp

theorem neckPoint_mem {M : Type*} {d : openUnitBall n → M} (hd : Injective d) {z : halfBall n}
    (hz : z ≠ halfCenter n) : neckPoint d z ∈ collarModel (d (ballCenter n)) := by
  refine ⟨(apply_zero_le_euclideanNorm z.1.1).trans_lt z.2, fun h => hz ?_⟩
  have h1 : halfTail z = ballCenter n := hd (congrArg Prod.fst h)
  have h2 := congrArg (fun q : M × EuclideanHalfSpace 1 => q.2.1 0) h
  change z.1.1 0 = 0 at h2
  have h3 : Fin.tail z.1.1 = 0 := by
    have h := congrArg (fun w : openUnitBall n => WithLp.ofLp w.1) h1
    exact h
  refine Subtype.ext (Subtype.ext ?_)
  change z.1.1 = 0
  rw [← Fin.cons_self_tail z.1.1, h2, h3]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem isEmbedding_neckPoint {M : Type*} [TopologicalSpace M] {d : openUnitBall n → M}
    (hd : IsEmbedding d) : IsEmbedding (neckPoint d) := by
  let a : halfBall n → openUnitBall n × NNReal := fun z =>
    (halfTail z, ⟨z.1.1 0, z.1.2 0 rfl⟩)
  have hv : Continuous fun z : halfBall n => z.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have ha : Continuous a := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_apply i.succ).comp hv)
    · exact (continuous_apply 0).comp hv
  let b : openUnitBall n × NNReal → Fin (n + 1) → ℝ := fun p =>
    Fin.cons (p.2 : ℝ) (WithLp.ofLp p.1.1)
  have hb : Continuous b := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact NNReal.continuous_coe.comp continuous_snd
    · exact (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_fst)
  have hba : b ∘ a = fun z : halfBall n => z.1.1 := funext fun z => Fin.cons_self_tail z.1.1
  have hae : IsEmbedding a := IsEmbedding.of_comp ha hb
    (hba ▸ IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  exact (hd.prodMap halfLineHomeomorph.isEmbedding).comp hae

theorem isCompact_openUnitBall_le {r : ℝ} (hr : r < 1) :
    IsCompact {w : openUnitBall n | ‖w.1‖ ≤ r} := by
  refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
  have e : Subtype.val '' {w : openUnitBall n | ‖w.1‖ ≤ r} =
      closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    ext x
    rw [mem_closedBall_zero_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · exact fun hx => ⟨⟨x, mem_ball_zero_iff.2 (lt_of_le_of_lt hx hr)⟩, hx, rfl⟩
  rw [e]
  exact isCompact_closedBall _ _

def collarScale (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (max (1 - √(t ^ 2 + ‖w‖ ^ 2)) 0 / √(t ^ 2 + ‖w‖ ^ 2)) • w

theorem norm_collarScale_le (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖collarScale t w‖ ≤ max (1 - ‖w‖) 0 := by
  set R := √(t ^ 2 + ‖w‖ ^ 2) with hR
  have hwR : ‖w‖ ≤ R := by
    rw [hR]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg t))
  have hm : 0 ≤ max (1 - R) 0 := le_max_right _ _
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  change ‖(max (1 - R) 0 / R) • w‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hm hR0), div_mul_eq_mul_div]
  refine (div_le_of_le_mul₀ hR0 hm (mul_le_mul_of_nonneg_left hwR hm)).trans ?_
  exact max_le_max (by linarith) le_rfl

theorem norm_collarScale_lt_one (t : ℝ) (w : EuclideanSpace ℝ (Fin n)) : ‖collarScale t w‖ < 1 := by
  by_cases hw : w = 0
  · simp [collarScale, hw]
  · refine (norm_collarScale_le t w).trans_lt (max_lt ?_ one_pos)
    have := norm_pos_iff.2 hw
    linarith

open Classical in
def neckRetract {M : Type*} (d : openUnitBall n → M) (y : M) (t : ℝ) : openUnitBall n :=
  have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  if y ∈ range d then
    ⟨collarScale t (invFun d y).1, mem_ball_zero_iff.2 (norm_collarScale_lt_one _ _)⟩
  else ballCenter n

theorem neckRetract_apply {M : Type*} {d : openUnitBall n → M} (hd : Injective d)
    (w : openUnitBall n) (t : ℝ) : (neckRetract d (d w) t).1 = collarScale t w.1 := by
  have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  rw [neckRetract, ite_eq_left (mem_range_self w)]
  change collarScale t (invFun d (d w)).1 = _
  rw [leftInverse_invFun hd w]

theorem continuous_neckRetract {M : Type*} [TopologicalSpace M] [T2Space M]
    {d : openUnitBall n → M} (hd : IsOpenEmbedding d) :
    Continuous fun q : collarModel (d (ballCenter n)) => neckRetract d q.1.1 (q.1.2.1 0) := by
  have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  have hy : Continuous fun q : collarModel (d (ballCenter n)) => q.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have ht : Continuous fun q : collarModel (d (ballCenter n)) => q.1.2.1 0 :=
    contMDiff_halfLineCoordinate.continuous.comp (continuous_snd.comp continuous_subtype_val)
  refine continuous_iff_continuousAt.2 fun q => ?_
  refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
  by_cases hq : q.1.1 ∈ range d
  · obtain ⟨w, hw⟩ := hq
    set e := hd.toOpenPartialHomeomorph d with he
    have hinv : ContinuousAt (invFun d) q.1.1 := by
      have h₁ : ContinuousAt e.symm (d w) := e.continuousAt_symm (by
        rw [he, IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact mem_range_self w)
      rw [← hw]
      refine h₁.congr_of_eventuallyEq ?_
      filter_upwards [hd.isOpen_range.mem_nhds (mem_range_self w)] with y hy
      obtain ⟨v, rfl⟩ := hy
      rw [leftInverse_invFun hd.injective v, hd.toOpenPartialHomeomorph_left_inv d]
    have hv : ContinuousAt (fun q : collarModel (d (ballCenter n)) => (invFun d q.1.1).1) q :=
      continuous_subtype_val.continuousAt.comp (hinv.comp (f := fun q :
        collarModel (d (ballCenter n)) => q.1.1) hy.continuousAt)
    have hR : ContinuousAt (fun q : collarModel (d (ballCenter n)) =>
        √(q.1.2.1 0 ^ 2 + ‖(invFun d q.1.1).1‖ ^ 2)) q :=
      ((ht.continuousAt.pow 2).add (hv.norm.pow 2)).sqrt
    have hR0 : √(q.1.2.1 0 ^ 2 + ‖(invFun d q.1.1).1‖ ^ 2) ≠ 0 := by
      intro h
      have h' := (Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _))).1 h
      have h₁ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h'
      have h₂ : q.1.2.1 0 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h₁.1
      have h₃ : ‖(invFun d q.1.1).1‖ = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h₁.2
      rw [← hw, leftInverse_invFun hd.injective w, norm_eq_zero] at h₃
      have h₄ : w = ballCenter n := Subtype.ext h₃
      refine q.2.2 (Prod.ext (by rw [← hw, h₄]) (Subtype.ext ?_))
      ext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact h₂
    have h₅ : ContinuousAt (fun q : collarModel (d (ballCenter n)) =>
        collarScale (q.1.2.1 0) (invFun d q.1.1).1) q :=
      (((continuousAt_const.sub hR).max continuousAt_const).div hR hR0).smul hv
    refine h₅.congr_of_eventuallyEq ?_
    filter_upwards [hy.continuousAt.preimage_mem_nhds
      (hd.isOpen_range.mem_nhds (show q.1.1 ∈ range d from ⟨w, hw⟩))] with r hr
    obtain ⟨v, hv : d v = r.1.1⟩ := hr
    change (neckRetract d r.1.1 (r.1.2.1 0)).1 = collarScale _ (invFun d r.1.1).1
    rw [← hv, neckRetract_apply hd.injective, leftInverse_invFun hd.injective v]
  · have h0 : (neckRetract d q.1.1 (q.1.2.1 0)).1 = 0 := by
      rw [neckRetract, ite_eq_right hq]
      rfl
    change Tendsto _ (𝓝 q) (𝓝 (neckRetract d q.1.1 (q.1.2.1 0)).1)
    rw [h0, Metric.tendsto_nhds]
    intro ε hε
    set δ := min ε (1 / 2) with hδ
    have hδ0 : 0 < δ := lt_min hε (by norm_num)
    have hK : IsCompact (d '' {w | ‖w.1‖ ≤ 1 - δ}) :=
      (isCompact_openUnitBall_le (by linarith)).image hd.continuous
    have hqK : q.1.1 ∉ d '' {w | ‖w.1‖ ≤ 1 - δ} := fun h => hq (image_subset_range d _ h)
    filter_upwards [hy.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hqK)]
      with r hr
    rw [dist_zero_right]
    change ‖(neckRetract d r.1.1 (r.1.2.1 0)).1‖ < ε
    refine lt_of_lt_of_le ?_ (min_le_left ε (1 / 2))
    by_cases hrd : r.1.1 ∈ range d
    · obtain ⟨v, hv : d v = r.1.1⟩ := hrd
      have hv' : 1 - δ < ‖v.1‖ := not_le.1 fun h => hr ⟨v, h, hv⟩
      rw [← hv, neckRetract_apply hd.injective]
      refine lt_of_le_of_lt (norm_collarScale_le _ _) (max_lt ?_ hδ0)
      linarith
    · rw [neckRetract, ite_eq_right hrd]
      change ‖(0 : EuclideanSpace ℝ (Fin n))‖ < δ
      rwa [norm_zero]

theorem neckRetract_neckPoint {M : Type*} {d : openUnitBall n → M} (hd : Injective d)
    {z : halfBall n} (hz : z ≠ halfCenter n) :
    neckRetract d (neckPoint d (halfFlip z)).1 ((neckPoint d (halfFlip z)).2.1 0) =
      halfTail z := by
  refine Subtype.ext ?_
  change (neckRetract d (d (halfTail (halfFlip z))) ((halfFlip z).1.1 0)).1 = _
  rw [neckRetract_apply hd]
  have hr0 := halfRadius_pos hz
  have hr1 := halfRadius_lt_one z
  have h1r : (1 : ℝ) - halfRadius z ≠ 0 := (sub_pos.2 hr1).ne'
  have hR : √((halfFlip z).1.1 0 ^ 2 + ‖(halfTail (halfFlip z)).1‖ ^ 2) = 1 - halfRadius z := by
    have h := euclideanNorm_sq_eq (halfFlip z).1.1
    change halfRadius (halfFlip z) ^ 2 =
      (halfFlip z).1.1 0 ^ 2 + ‖(halfTail (halfFlip z)).1‖ ^ 2 at h
    rw [← h, halfRadius_halfFlip hz, Real.sqrt_sq (sub_nonneg.2 hr1.le)]
  have htail : (halfTail (halfFlip z)).1 =
      ((1 - halfRadius z) / halfRadius z) • (halfTail z).1 := by
    change WithLp.toLp 2 (Fin.tail (halfFlip z).1.1) = _
    rw [coe_halfFlip hz]
    rfl
  rw [collarScale, hR, sub_sub_cancel, max_eq_left hr0.le, htail, smul_smul]
  have e : halfRadius z / (1 - halfRadius z) * ((1 - halfRadius z) / halfRadius z) = 1 := by
    field_simp
  rw [e, one_smul]

structure NeckCover {M₁ M₂ : Type u} (d₁ : openUnitBall n → M₁) (d₂ : openUnitBall n → M₂)
    [TopologicalSpace M₁] [TopologicalSpace M₂] (X : Type u) [TopologicalSpace X] where
  e₁ : collarModel (d₁ (ballCenter n)) → X
  e₂ : collarModel (d₂ (ballCenter n)) → X
  isOpenEmbedding₁ : IsOpenEmbedding e₁
  isOpenEmbedding₂ : IsOpenEmbedding e₂
  union : range e₁ ∪ range e₂ = univ
  eq_iff : ∀ p q, e₁ p = e₂ q ↔ ∃ z : halfBall n, z ≠ halfCenter n ∧ p.1 = neckPoint d₁ z ∧
    q.1 = neckPoint d₂ (halfFlip z)

namespace NeckCover

variable {M₁ M₂ X : Type u} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace X]
  {d₁ : openUnitBall n → M₁} {d₂ : openUnitBall n → M₂} (C : NeckCover d₁ d₂ X)

def symm : NeckCover d₂ d₁ X where
  e₁ := C.e₂
  e₂ := C.e₁
  isOpenEmbedding₁ := C.isOpenEmbedding₂
  isOpenEmbedding₂ := C.isOpenEmbedding₁
  union := (union_comm _ _).trans C.union
  eq_iff q p := by
    rw [eq_comm, C.eq_iff]
    constructor
    · rintro ⟨z, hz, hp, hq⟩
      exact ⟨halfFlip z, halfFlip_ne_center hz, hq, by rwa [halfFlip_halfFlip hz]⟩
    · rintro ⟨z, hz, hq, hp⟩
      exact ⟨halfFlip z, halfFlip_ne_center hz, hp, by rwa [halfFlip_halfFlip hz]⟩

theorem contractibleSpace_inter (hd₁ : IsEmbedding d₁) (hd₂ : Injective d₂) :
    ContractibleSpace (range C.e₁ ∩ range C.e₂ : Set X) := by
  have : ContractibleSpace {z : halfBall n | halfRadius z ∈ Ioo (0 : ℝ) 1} :=
    contractibleSpace_halfBall_radii n (convex_Ioo (0 : ℝ) 1) Subset.rfl
      ⟨by norm_num, by norm_num⟩
  have e : {z : halfBall n | z ≠ halfCenter n} =
      {z : halfBall n | halfRadius z ∈ Ioo (0 : ℝ) 1} := by
    ext z
    exact ⟨fun h => ⟨halfRadius_pos h, halfRadius_lt_one z⟩,
      fun h => ne_halfCenter_of_halfRadius_pos h.1⟩
  have : ContractibleSpace {z : halfBall n // z ≠ halfCenter n} :=
    (Homeomorph.setCongr e).contractibleSpace
  let f : {z : halfBall n // z ≠ halfCenter n} → X := fun z =>
    C.e₁ ⟨neckPoint d₁ z.1, neckPoint_mem hd₁.injective z.2⟩
  have hf : IsEmbedding f := C.isOpenEmbedding₁.isEmbedding.comp
    (((isEmbedding_neckPoint hd₁).comp IsEmbedding.subtypeVal).codRestrict _ _)
  have hr : range f = range C.e₁ ∩ range C.e₂ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      refine ⟨mem_range_self _, ⟨neckPoint d₂ (halfFlip z.1),
        neckPoint_mem hd₂ (halfFlip_ne_center z.2)⟩, ?_⟩
      exact ((C.eq_iff _ _).2 ⟨z.1, z.2, rfl, rfl⟩).symm
    · rintro x ⟨⟨p, rfl⟩, q, hq⟩
      obtain ⟨z, hz, hp, -⟩ := (C.eq_iff p q).1 hq.symm
      exact ⟨⟨z, hz⟩, congrArg C.e₁ (Subtype.ext hp.symm)⟩
  exact (hf.toHomeomorph.trans (Homeomorph.setCongr hr)).symm.contractibleSpace

open Classical in
def retractionFun (x : X) : M₁ :=
  have : Nonempty (collarModel (d₁ (ballCenter n))) :=
    ⟨⟨_, halfLine_half_mem (d₁ (ballCenter n)) (d₁ (ballCenter n))⟩⟩
  have : Nonempty (collarModel (d₂ (ballCenter n))) :=
    ⟨⟨_, halfLine_half_mem (d₂ (ballCenter n)) (d₂ (ballCenter n))⟩⟩
  if x ∈ range C.e₁ then (invFun C.e₁ x).1.1
  else d₁ (neckRetract d₂ (invFun C.e₂ x).1.1 ((invFun C.e₂ x).1.2.1 0))

theorem retractionFun_e₁ (p : collarModel (d₁ (ballCenter n))) :
    C.retractionFun (C.e₁ p) = p.1.1 := by
  have : Nonempty (collarModel (d₁ (ballCenter n))) := ⟨p⟩
  rw [retractionFun, ite_eq_left (mem_range_self p)]
  rw [leftInverse_invFun C.isOpenEmbedding₁.injective p]

theorem retractionFun_e₂ (hd₂ : Injective d₂) (q : collarModel (d₂ (ballCenter n))) :
    C.retractionFun (C.e₂ q) = d₁ (neckRetract d₂ q.1.1 (q.1.2.1 0)) := by
  have : Nonempty (collarModel (d₂ (ballCenter n))) := ⟨q⟩
  by_cases h : C.e₂ q ∈ range C.e₁
  · obtain ⟨p, hp⟩ := h
    obtain ⟨z, hz, hpz, hqz⟩ := (C.eq_iff p q).1 hp
    rw [← hp, C.retractionFun_e₁, hpz, hqz, neckRetract_neckPoint hd₂ hz]
    rfl
  · rw [retractionFun, ite_eq_right h, leftInverse_invFun C.isOpenEmbedding₂.injective q]

theorem continuous_retractionFun [T2Space M₂] (hd₁ : Continuous d₁) (hd₂ : IsOpenEmbedding d₂) :
    Continuous C.retractionFun := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hx : x ∈ range C.e₁ ∪ range C.e₂ := by rw [C.union]; exact mem_univ x
  rcases hx with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · refine C.isOpenEmbedding₁.continuousAt_iff.1 ?_
    have e : C.retractionFun ∘ C.e₁ = fun p => p.1.1 := funext C.retractionFun_e₁
    rw [e]
    exact (continuous_fst.comp continuous_subtype_val).continuousAt
  · refine C.isOpenEmbedding₂.continuousAt_iff.1 ?_
    have e : C.retractionFun ∘ C.e₂ = fun q => d₁ (neckRetract d₂ q.1.1 (q.1.2.1 0)) :=
      funext (C.retractionFun_e₂ hd₂.injective)
    rw [e]
    exact (hd₁.comp (continuous_neckRetract hd₂)).continuousAt

def retraction [T2Space M₂] (hd₁ : Continuous d₁) (hd₂ : IsOpenEmbedding d₂) : C(X, M₁) :=
  ⟨C.retractionFun, C.continuous_retractionFun hd₁ hd₂⟩

def sect : C(M₁, X) :=
  (⟨C.e₁, C.isOpenEmbedding₁.continuous⟩ : C(collarModel (d₁ (ballCenter n)), X)).comp
    (collarSection (d₁ (ballCenter n)))

theorem retraction_comp_sect [T2Space M₂] (hd₁ : Continuous d₁) (hd₂ : IsOpenEmbedding d₂) :
    (C.retraction hd₁ hd₂).comp C.sect = ContinuousMap.id M₁ :=
  ContinuousMap.ext fun _ => C.retractionFun_e₁ _

include C in
theorem pathConnectedSpace [PathConnectedSpace M₁] [PathConnectedSpace M₂] (hd₁ : Injective d₁)
    (hd₂ : Injective d₂) : PathConnectedSpace X := by
  have model {M : Type u} [TopologicalSpace M] [PathConnectedSpace M] (p : M) :
      PathConnectedSpace (collarModel p) := by
    have join (a : collarModel p) : Joined (collarSection p a.1.1) a := by
      obtain ⟨H⟩ := collarSection_comp_collarProjection_homotopic p
      exact ⟨{ toFun := fun s => H (s, a)
               continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
               source' := H.apply_zero a
               target' := H.apply_one a }⟩
    refine ⟨⟨collarSection p p⟩, fun a b => ?_⟩
    exact ((join a).symm.trans
      ((PathConnectedSpace.joined a.1.1 b.1.1).map (collarSection p).continuous)).trans (join b)
  have := model (d₁ (ballCenter n))
  have := model (d₂ (ballCenter n))
  obtain ⟨z, hr⟩ := exists_halfRadius_eq_half n
  have hz : z ≠ halfCenter n := ne_halfCenter_of_halfRadius_pos (by rw [hr]; norm_num)
  have h₁ : IsPathConnected (range C.e₁) := by
    rw [← image_univ]
    exact isPathConnected_univ.image C.isOpenEmbedding₁.continuous
  have h₂ : IsPathConnected (range C.e₂) := by
    rw [← image_univ]
    exact isPathConnected_univ.image C.isOpenEmbedding₂.continuous
  rw [pathConnectedSpace_iff_univ, ← C.union]
  refine h₁.union h₂ ⟨C.e₁ ⟨neckPoint d₁ z, neckPoint_mem hd₁ hz⟩, mem_range_self _,
    ⟨neckPoint d₂ (halfFlip z), neckPoint_mem hd₂ (halfFlip_ne_center hz)⟩, ?_⟩
  exact ((C.eq_iff _ _).2 ⟨z, hz, rfl, rfl⟩).symm

theorem map_eq_sect (b : C(M₁, X))
    (hb : ∀ x, ∃ q : collarModel (d₁ (ballCenter n)), q.1.1 = x ∧ b x = C.e₁ q) (k : ℕ) :
    Homology.map ℤ b k = Homology.map ℤ C.sect k := by
  choose q hq hbq using hb
  have he := C.isOpenEmbedding₁.isEmbedding
  have hqc : Continuous q := by
    refine he.continuous_iff.2 ?_
    have e : C.e₁ ∘ q = b := funext fun x => (hbq x).symm
    rw [e]
    exact b.continuous
  let Q : C(M₁, collarModel (d₁ (ballCenter n))) := ⟨q, hqc⟩
  let e₁ : C(collarModel (d₁ (ballCenter n)), X) := ⟨C.e₁, he.continuous⟩
  have h₁ : b = e₁.comp Q := ContinuousMap.ext hbq
  have h₂ : (collarProjection (d₁ (ballCenter n))).comp Q = ContinuousMap.id M₁ :=
    ContinuousMap.ext hq
  have h₃ : (collarSection (d₁ (ballCenter n))).Homotopic Q := by
    have h := (collarSection_comp_collarProjection_homotopic (d₁ (ballCenter n))).comp
      (ContinuousMap.Homotopic.refl Q)
    rw [ContinuousMap.comp_assoc, h₂, ContinuousMap.comp_id, ContinuousMap.id_comp] at h
    exact h
  rw [h₁, Homology.map_comp, ← Homology.map_eq_of_homotopic ℤ h₃, ← Homology.map_comp]
  rfl

theorem exists_eq_add_sect (hd₁ : IsEmbedding d₁) (hd₂ : Injective d₂) (m : ℕ)
    (x : Homology ℤ X (m + 1)) : ∃ (a : Homology ℤ M₁ (m + 1)) (b : Homology ℤ M₂ (m + 1)),
      x = Homology.map ℤ C.sect (m + 1) a + Homology.map ℤ C.symm.sect (m + 1) b := by
  have := C.contractibleSpace_inter hd₁ hd₂
  obtain ⟨⟨u, v⟩, huv⟩ := (bijective_homology_of_cover C.isOpenEmbedding₁.isOpen_range
    C.isOpenEmbedding₂.isOpen_range C.union m).2 x
  have key {M : Type u} [TopologicalSpace M] (p : M) (e : collarModel p → X) (he : IsEmbedding e)
      (w : Homology ℤ (range e) (m + 1)) : ∃ a : Homology ℤ M (m + 1),
      Homology.map ℤ (Chains.inclusion (range e)) (m + 1) w =
        Homology.map ℤ ((⟨e, he.continuous⟩ : C(collarModel p, X)).comp (collarSection p))
          (m + 1) a := by
    let h := he.toHomeomorph
    set w' := Homology.map ℤ (h.symm : C(range e, collarModel p)) (m + 1) w with hw'
    have hw : w = Homology.map ℤ (h : C(collarModel p, range e)) (m + 1) w' := by
      have e₁ : (h : C(collarModel p, range e)).comp (h.symm : C(range e, collarModel p)) =
          ContinuousMap.id _ := ContinuousMap.ext h.apply_symm_apply
      rw [hw', ← LinearMap.comp_apply, ← Homology.map_comp, e₁, Homology.map_id,
        LinearMap.id_apply]
    have hs : w' = Homology.map ℤ (collarSection p) (m + 1)
        (Homology.map ℤ (collarProjection p) (m + 1) w') := by
      rw [← LinearMap.comp_apply, ← Homology.map_comp, Homology.map_eq_of_homotopic ℤ
        (collarSection_comp_collarProjection_homotopic p), Homology.map_id, LinearMap.id_apply]
    refine ⟨Homology.map ℤ (collarProjection p) (m + 1) w', ?_⟩
    conv_lhs => rw [hw, hs]
    rw [← LinearMap.comp_apply, ← Homology.map_comp, ← LinearMap.comp_apply, ← Homology.map_comp]
    rfl
  obtain ⟨a, ha⟩ := key (d₁ (ballCenter n)) C.e₁ C.isOpenEmbedding₁.isEmbedding u
  obtain ⟨b, hb⟩ := key (d₂ (ballCenter n)) C.e₂ C.isOpenEmbedding₂.isEmbedding v
  exact ⟨a, b, huv.symm.trans (congrArg₂ (· + ·) ha hb)⟩

theorem eq_add_sect_retraction [T2Space M₁] [T2Space M₂] (hd₁ : IsOpenEmbedding d₁)
    (hd₂ : IsOpenEmbedding d₂) (m : ℕ) (x : Homology ℤ X (m + 1)) :
    x = Homology.map ℤ C.sect (m + 1)
        (Homology.map ℤ (C.retraction hd₁.continuous hd₂) (m + 1) x) +
      Homology.map ℤ C.symm.sect (m + 1)
        (Homology.map ℤ (C.symm.retraction hd₂.continuous hd₁) (m + 1) x) := by
  have : ContractibleSpace (openUnitBall n) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have cross {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space N]
      {d : openUnitBall n → M} {d' : openUnitBall n → N} (D : NeckCover d d' X)
      (hd : Continuous d) (hd' : IsOpenEmbedding d') (b : Homology ℤ N (m + 1)) :
      Homology.map ℤ (D.retraction hd hd') (m + 1)
        (Homology.map ℤ D.symm.sect (m + 1) b) = 0 := by
    let τ : C(N, openUnitBall n) := ⟨fun y => neckRetract d' y (1 / 2),
      (continuous_neckRetract hd').comp (collarSection (d' (ballCenter n))).continuous⟩
    have e : (D.retraction hd hd').comp D.symm.sect = (⟨d, hd⟩ : C(openUnitBall n, M)).comp τ :=
      ContinuousMap.ext fun y => D.retractionFun_e₂ hd'.injective _
    have hτ : Homology.map ℤ τ (m + 1) b = 0 :=
      have := Chains.subsingleton_of_contractible ℤ (X := openUnitBall n) m
      Subsingleton.elim _ _
    rw [← LinearMap.comp_apply, ← Homology.map_comp, e, Homology.map_comp, LinearMap.comp_apply,
      hτ, map_zero]
  have self {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space N]
      {d : openUnitBall n → M} {d' : openUnitBall n → N} (D : NeckCover d d' X)
      (hd : Continuous d) (hd' : IsOpenEmbedding d') (a : Homology ℤ M (m + 1)) :
      Homology.map ℤ (D.retraction hd hd') (m + 1) (Homology.map ℤ D.sect (m + 1) a) = a := by
    rw [← LinearMap.comp_apply, ← Homology.map_comp, D.retraction_comp_sect, Homology.map_id,
      LinearMap.id_apply]
  obtain ⟨a, b, hab⟩ := C.exists_eq_add_sect hd₁.isEmbedding hd₂.injective m x
  have ha : Homology.map ℤ (C.retraction hd₁.continuous hd₂) (m + 1) x = a := by
    rw [hab, map_add, self C, cross C, add_zero]
  have hb : Homology.map ℤ (C.symm.retraction hd₂.continuous hd₁) (m + 1) x = b := by
    rw [hab, map_add, self C.symm]
    have h := cross C.symm hd₂.continuous hd₁ a
    change Homology.map ℤ (C.symm.retraction hd₂.continuous hd₁) (m + 1)
      (Homology.map ℤ C.sect (m + 1) a) = 0 at h
    rw [h, zero_add]
  rw [ha, hb]
  exact hab

end NeckCover

end Novikov.HomotopySphere
