module

public import Novikov.WallSurgery.Tori.Cobordism
public import Novikov.WallSurgery.Tori.DegreeData
public import Novikov.WallSurgery.Tori.BoundaryPieces
public import Novikov.WallSurgery.Tori.Cover

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff NNReal

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.Wall (OddLGroup)
open _root_.Novikov.WallSurgery.Normal (NormalMap)
open _root_.Novikov.WallSurgery.Even (DegreeOneData IsFramingOrientation)

variable {k n : ℕ} {y y' : StructureRep k n}

private theorem continuous_capHemisphere : Continuous (hemisphere (k := k)) := by
  have e : ∀ (v : EuclideanSpace ℝ (Fin k)) (i : Fin k),
      Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖ * v i =
        Real.pi / 2 * Real.sinc (Real.pi / 2 * ‖v‖) * v i := by
    intro v i
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have h' : Real.pi / 2 * ‖v‖ ≠ 0 := mul_ne_zero (by positivity) h
      rw [Real.sinc_of_ne_zero h']
      field_simp
  unfold hemisphere
  simp only [e]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m => ?_)
  induction m using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    fun_prop
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul
      continuous_norm))).mul (PiLp.continuous_apply 2 _ i)

private theorem norm_capHemisphere (v : EuclideanSpace ℝ (Fin k)) : ‖hemisphere v‖ = 1 := by
  unfold hemisphere
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs, mul_pow,
    ← Finset.mul_sum]
  have s : ∑ i, v i ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [s]
  rcases eq_or_ne ‖v‖ 0 with h | h
  · rw [h]
    simp
  · rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h)]
    exact Real.sin_sq_add_cos_sq _

private theorem capHemisphere_last (v : EuclideanSpace ℝ (Fin k)) :
    hemisphere v (Fin.last k) = Real.cos (Real.pi / 2 * ‖v‖) := by
  unfold hemisphere
  rw [PiLp.toLp_apply, Fin.snoc_last]

private theorem capHemisphere_castSucc (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    hemisphere v i.castSucc = Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖ * v i := by
  unfold hemisphere
  rw [PiLp.toLp_apply, Fin.snoc_castSucc]

private theorem exists_capHemisphere (w : EuclideanSpace ℝ (Fin (k + 1))) (hw : ‖w‖ = 1)
    (h0 : 0 ≤ w (Fin.last k)) : ∃ d : Disc k, hemisphere (d : EuclideanSpace ℝ (Fin k)) = w := by
  set p : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i => w i.castSucc with hp
  have sq : ‖p‖ ^ 2 + w (Fin.last k) ^ 2 = 1 := by
    have h : ‖w‖ ^ 2 = ∑ i : Fin (k + 1), w i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    have h' : ‖p‖ ^ 2 = ∑ i : Fin k, w i.castSucc ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [h', ← Fin.sum_univ_castSucc (fun i => w i ^ 2), ← h, hw, one_pow]
  have h1 : w (Fin.last k) ≤ 1 := by nlinarith [sq_nonneg ‖p‖]
  set θ : ℝ := Real.arccos (w (Fin.last k)) with hθ
  have θ0 : 0 ≤ θ := Real.arccos_nonneg _
  have θ2 : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 h0
  have cθ : Real.cos θ = w (Fin.last k) := Real.cos_arccos (by linarith) h1
  have sθ : Real.sin θ = ‖p‖ := by
    rw [hθ, Real.sin_arccos, show 1 - w (Fin.last k) ^ 2 = ‖p‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg _)]
  have hπ := Real.pi_pos
  set d : EuclideanSpace ℝ (Fin k) := (θ / (Real.pi / 2) / ‖p‖) • p with hd
  have dn : ‖p‖ ≠ 0 → ‖d‖ = θ / (Real.pi / 2) := fun h => by
    rw [hd, norm_smul, Real.norm_of_nonneg (div_nonneg (div_nonneg θ0 (by positivity))
      (norm_nonneg _)), div_mul_cancel₀ _ h]
  have flat : ‖p‖ = 0 → θ = 0 ∧ d = 0 ∧ p = 0 := fun h => by
    have pz : p = 0 := norm_eq_zero.1 h
    refine ⟨?_, by rw [hd, pz, smul_zero], pz⟩
    have s0 : Real.sin θ = Real.sin 0 := by rw [sθ, h, Real.sin_zero]
    exact Real.injOn_sin ⟨by linarith, θ2⟩ ⟨by linarith, by linarith⟩ s0
  have dle : ‖d‖ ≤ 1 := by
    rcases eq_or_ne ‖p‖ 0 with h | h
    · rw [(flat h).2.1, norm_zero]
      exact zero_le_one
    · rw [dn h, div_le_one (by positivity)]
      exact θ2
  have angle : Real.pi / 2 * ‖d‖ = θ := by
    rcases eq_or_ne ‖p‖ 0 with h | h
    · rw [(flat h).2.1, norm_zero, mul_zero, (flat h).1]
    · rw [dn h, mul_div_cancel₀ _ (by positivity)]
  refine ⟨⟨d, mem_closedBall_zero_iff.2 dle⟩, PiLp.ext fun i => ?_⟩
  induction i using Fin.lastCases with
  | last =>
    change hemisphere d (Fin.last k) = w (Fin.last k)
    rw [capHemisphere_last, angle, cθ]
  | cast i =>
    change hemisphere d i.castSucc = w i.castSucc
    rw [capHemisphere_castSucc, angle]
    have wp : w i.castSucc = p i := rfl
    rcases eq_or_ne ‖p‖ 0 with h | h
    · rw [(flat h).2.1, wp, (flat h).2.2]
      change _ * (0 : ℝ) = 0
      rw [mul_zero]
    · have di : d i = θ / (Real.pi / 2) / ‖p‖ * p i := rfl
      have θne : θ ≠ 0 := fun h' => h (by rw [← sθ, h', Real.sin_zero])
      rw [dn h, di, sθ, wp]
      field_simp

def boundaryCap (k n : ℕ) (ε : ℝ) : Set (targetBoundary (k + 1) n : Set (Target (k + 1) n)) :=
  {z | 0 ≤ ε * (z.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)}

theorem isClosed_boundaryCap (ε : ℝ) : IsClosed (boundaryCap k n ε) :=
  isClosed_le continuous_const (continuous_const.mul ((PiLp.continuous_apply 2 _ _).comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))))

theorem exists_boundaryCap_collar (ε : ℝ) (hε : ε * ε = 1) :
    ∃ κ : ↥(boundaryCap k n (-1) ∩ boundaryCap k n 1) × ℝ≥0 → boundaryCap k n ε,
      IsOpenEmbedding κ ∧ (∀ a, (κ (a, 0)).1 = a.1) ∧ ∀ p,
        |((κ p).1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < Real.sin (Real.pi / 8) := by
  set E := ↥(boundaryCap k n (-1) ∩ boundaryCap k n 1) with hE
  set l : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single (Fin.last k) 1 with hl
  have vec : ∀ z : (targetBoundary (k + 1) n : Set (Target (k + 1) n)),
      ‖(z.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := fun z => z.2
  have l1 : ‖l‖ = 1 := by
    rw [hl, PiLp.norm_single, norm_one]
  have ll : l (Fin.last k) = 1 := by
    rw [hl]
    exact ite_eq_left rfl
  have inl : ∀ v : EuclideanSpace ℝ (Fin (k + 1)), inner ℝ v l = v (Fin.last k) := fun v => by
    rw [hl, EuclideanSpace.inner_single_right, one_mul]
    rfl
  have zero : ∀ a : E, (a.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = 0 := fun a => by
    have h₁ : 0 ≤ -1 * (a.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) := a.2.1
    have h₂ : 0 ≤ 1 * (a.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) := a.2.2
    linarith
  set c : ℝ := Real.pi / 8 with hc
  have c0 : 0 < c := by positivity
  have cp : c ≤ Real.pi / 2 := by
    rw [hc]
    linarith [Real.pi_pos]
  set θ : ℝ≥0 → ℝ := fun r => c * r / (1 + r) with hθ
  have den : ∀ r : ℝ≥0, (0 : ℝ) < 1 + r := fun r => by positivity
  have θ0 : ∀ r, 0 ≤ θ r := fun r => div_nonneg (mul_nonneg c0.le r.2) (den r).le
  have θc : ∀ r, θ r < c := fun r => by
    rw [hθ]
    change c * r / (1 + r) < c
    rw [div_lt_iff₀ (den r)]
    nlinarith [r.2]
  have θcont : Continuous θ :=
    (continuous_const.mul NNReal.continuous_coe).div
      (continuous_const.add NNReal.continuous_coe) fun r => (den r).ne'
  have sinlt : ∀ r, Real.sin (θ r) < Real.sin c := fun r =>
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [θ0 r, Real.pi_pos]) cp (θc r)
  have sin0 : ∀ r, 0 ≤ Real.sin (θ r) := fun r =>
    Real.sin_nonneg_of_nonneg_of_le_pi (θ0 r) (by linarith [θc r, Real.pi_pos])
  let w : E → ℝ≥0 → EuclideanSpace ℝ (Fin (k + 1)) := fun a r =>
    Real.cos (θ r) • (a.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) + (ε * Real.sin (θ r)) • l
  have wn : ∀ a r, ‖w a r‖ = 1 := fun a r => by
    have h : ‖w a r‖ ^ 2 = 1 := by
      change ‖Real.cos (θ r) • (a.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) +
        (ε * Real.sin (θ r)) • l‖ ^ 2 = 1
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inl, zero, norm_smul, norm_smul,
        vec, l1, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      simp only [mul_zero, add_zero]
      rw [mul_pow, sq ε, hε, one_mul, Real.cos_sq_add_sin_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])
  have wl : ∀ a r, w a r (Fin.last k) = ε * Real.sin (θ r) := fun a r => by
    change Real.cos (θ r) * (a.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) +
      ε * Real.sin (θ r) * l (Fin.last k) = _
    rw [zero, ll, mul_zero, zero_add, mul_one]
  let pt : E → ℝ≥0 → (targetBoundary (k + 1) n : Set (Target (k + 1) n)) := fun a r =>
    ⟨(⟨w a r, mem_closedBall_zero_iff.2 (wn a r).le⟩, a.1.1.2), wn a r⟩
  have ptc : ∀ a r, pt a r ∈ boundaryCap k n ε := fun a r => by
    change 0 ≤ ε * w a r (Fin.last k)
    rw [wl, ← mul_assoc, hε, one_mul]
    exact sin0 r
  let κ : E × ℝ≥0 → boundaryCap k n ε := fun p => ⟨pt p.1 p.2, ptc p.1 p.2⟩
  let V : Set (boundaryCap k n ε) :=
    {z | ε * (z.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) < Real.sin c}
  have coordc : Continuous fun z : boundaryCap k n ε =>
      (z.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) :=
    (PiLp.continuous_apply 2 _ _).comp (continuous_subtype_val.comp (continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val)))
  have Vo : IsOpen V := isOpen_lt (continuous_const.mul coordc) continuous_const
  have κV : ∀ p, κ p ∈ V := fun p => by
    change ε * w p.1 p.2 (Fin.last k) < Real.sin c
    rw [wl, ← mul_assoc, hε, one_mul]
    exact sinlt p.2
  set s : V → ℝ := fun z => ε * (z.1.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) with hs
  have sc : Continuous s := continuous_const.mul (coordc.comp continuous_subtype_val)
  have s0 : ∀ z : V, 0 ≤ s z := fun z => z.1.2
  have sl : ∀ z : V, s z < Real.sin c := fun z => z.2
  have s1 : ∀ z : V, s z ≤ 1 := fun z => (sl z).le.trans (Real.sin_le_one c)
  set φ : V → ℝ := fun z => Real.arcsin (s z) with hφ
  have φc : Continuous φ := Real.continuous_arcsin.comp sc
  have φ0 : ∀ z, 0 ≤ φ z := fun z => Real.arcsin_nonneg.2 (s0 z)
  have φl : ∀ z, φ z < c := fun z =>
    (Real.arcsin_lt_iff_lt_sin ⟨by linarith [s0 z], s1 z⟩
      ⟨by linarith [c0, Real.pi_pos], cp⟩).2 (sl z)
  have sinφ : ∀ z, Real.sin (φ z) = s z := fun z =>
    Real.sin_arcsin (by linarith [s0 z]) (s1 z)
  have cosφ : ∀ z, 0 < Real.cos (φ z) := fun z =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [φ0 z, Real.pi_pos], by linarith [φl z]⟩
  let ρ : V → ℝ≥0 := fun z => Real.toNNReal (φ z / (c - φ z))
  have ρc : Continuous ρ := continuous_real_toNNReal.comp
    (φc.div (continuous_const.sub φc) fun z => (sub_pos.2 (φl z)).ne')
  let v : V → EuclideanSpace ℝ (Fin (k + 1)) := fun z =>
    (Real.cos (φ z))⁻¹ • ((z.1.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) -
      ((z.1.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) • l)
  have vc : Continuous v := by
    have base : Continuous fun z : V => (z.1.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val)))
    exact ((Real.continuous_cos.comp φc).inv₀ fun z => (cosφ z).ne').smul
      (base.sub ((coordc.comp continuous_subtype_val).smul continuous_const))
  have vl : ∀ z, v z (Fin.last k) = 0 := fun z => by
    change (Real.cos (φ z))⁻¹ * ((z.1.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) -
      (z.1.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) * l (Fin.last k)) = 0
    rw [ll, mul_one, sub_self, mul_zero]
  have lastz : ∀ z : V, (z.1.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = ε * s z :=
    fun z => by rw [hs, ← mul_assoc, hε, one_mul]
  have vn : ∀ z, ‖v z‖ = 1 := fun z => by
    set x : EuclideanSpace ℝ (Fin (k + 1)) := (z.1.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) with hx
    have xn : ‖x‖ = 1 := vec _
    have h : ‖x - (x (Fin.last k)) • l‖ ^ 2 = Real.cos (φ z) ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, inl, norm_smul, l1, mul_one, Real.norm_eq_abs,
        sq_abs, xn, Real.cos_sq', sinφ, hx, lastz]
      have e : (ε * s z) ^ 2 = s z ^ 2 := by rw [mul_pow, sq ε, hε, one_mul]
      linear_combination (-1 : ℝ) * e
    have h' : ‖x - (x (Fin.last k)) • l‖ = Real.cos (φ z) :=
      (sq_eq_sq₀ (norm_nonneg _) (cosφ z).le).1 h
    change ‖(Real.cos (φ z))⁻¹ • (x - (x (Fin.last k)) • l)‖ = 1
    rw [norm_smul, h', Real.norm_of_nonneg (inv_nonneg.2 (cosφ z).le),
      inv_mul_cancel₀ (cosφ z).ne']
  let base : V → E := fun z =>
    ⟨⟨(⟨v z, mem_closedBall_zero_iff.2 (vn z).le⟩, z.1.1.1.2), vn z⟩, by
      refine ⟨?_, ?_⟩
      · change 0 ≤ -1 * v z (Fin.last k)
        rw [vl, mul_zero]
      · change 0 ≤ 1 * v z (Fin.last k)
        rw [vl, mul_zero]⟩
  have basec : Continuous base := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (vc.subtype_mk _).prodMk (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val)))
  have κc : Continuous κ := by
    have val : Continuous fun p : E × ℝ≥0 =>
        (p.1.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst)))
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (Continuous.subtype_mk ?_ _).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst)))
    exact ((Real.continuous_cos.comp (θcont.comp continuous_snd)).smul val).add
      ((continuous_const.mul (Real.continuous_sin.comp (θcont.comp continuous_snd))).smul
        continuous_const)
  have θφ : ∀ z, θ (ρ z) = φ z := fun z => by
    have d : 0 < c - φ z := sub_pos.2 (φl z)
    have r : ((ρ z : ℝ≥0) : ℝ) = φ z / (c - φ z) :=
      Real.coe_toNNReal _ (div_nonneg (φ0 z) d.le)
    change c * (ρ z : ℝ) / (1 + (ρ z : ℝ)) = φ z
    rw [r]
    have c0' : c ≠ 0 := c0.ne'
    have d' := d.ne'
    have e : 1 + φ z / (c - φ z) = c / (c - φ z) := by
      field_simp
      ring
    rw [e]
    field_simp
  let h : E × ℝ≥0 ≃ₜ V :=
    { toFun := fun p => ⟨κ p, κV p⟩
      invFun := fun z => (base z, ρ z)
      left_inv := fun p => by
        set z : V := ⟨κ p, κV p⟩ with hz
        have sz : s z = Real.sin (θ p.2) := by
          change ε * w p.1 p.2 (Fin.last k) = _
          rw [wl, ← mul_assoc, hε, one_mul]
        have φz : φ z = θ p.2 := by
          change Real.arcsin (s z) = θ p.2
          rw [sz, Real.arcsin_sin (by linarith [θ0 p.2, Real.pi_pos]) (by linarith [θc p.2])]
        refine Prod.ext (Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) rfl))) ?_
        · change (Real.cos (φ z))⁻¹ • (w p.1 p.2 - (w p.1 p.2 (Fin.last k)) • l) =
            (p.1.1.1.1 : EuclideanSpace ℝ (Fin (k + 1)))
          rw [wl, φz]
          change (Real.cos (θ p.2))⁻¹ • (Real.cos (θ p.2) •
            (p.1.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) + (ε * Real.sin (θ p.2)) • l -
              (ε * Real.sin (θ p.2)) • l) = _
          rw [add_sub_cancel_right, inv_smul_smul₀]
          exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [θ0 p.2, Real.pi_pos],
            by linarith [θc p.2]⟩).ne'
        · refine NNReal.eq ?_
          have d : 0 < c - θ p.2 := sub_pos.2 (θc p.2)
          change (Real.toNNReal (φ z / (c - φ z)) : ℝ) = p.2
          rw [Real.coe_toNNReal _ (div_nonneg (φ0 z) (by rw [φz]; exact d.le)), φz,
            div_eq_iff d.ne']
          change c * (p.2 : ℝ) / (1 + p.2) = p.2 * (c - c * p.2 / (1 + p.2))
          have := (den p.2).ne'
          field_simp
          ring
      right_inv := fun z => by
        refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)))
        change Real.cos (θ (ρ z)) • v z + (ε * Real.sin (θ (ρ z))) • l =
          (z.1.1.1.1 : EuclideanSpace ℝ (Fin (k + 1)))
        rw [θφ, sinφ, ← lastz]
        change Real.cos (φ z) • (Real.cos (φ z))⁻¹ • ((z.1.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) -
          ((z.1.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) • l) + _ = _
        rw [smul_inv_smul₀ (cosφ z).ne', sub_add_cancel]
      continuous_toFun := κc.subtype_mk _
      continuous_invFun := basec.prodMk ρc }
  refine ⟨κ, Vo.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding, fun a => ?_, fun p => ?_⟩
  · refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    change Real.cos (θ 0) • (a.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) +
      (ε * Real.sin (θ 0)) • l = a.1.1.1
    have t0 : θ 0 = 0 := by
      change c * ((0 : ℝ≥0) : ℝ) / (1 + ((0 : ℝ≥0) : ℝ)) = 0
      rw [NNReal.coe_zero, mul_zero, zero_div]
    rw [t0, Real.cos_zero, Real.sin_zero, mul_zero, zero_smul, one_smul, add_zero]
  · change |w p.1 p.2 (Fin.last k)| < Real.sin c
    have e : |ε| = 1 := by
      rcases mul_self_eq_one_iff.1 hε with h | h
      · rw [h, abs_one]
      · rw [h, abs_neg, abs_one]
    rw [wl, abs_mul, e, one_mul, abs_of_nonneg (sin0 _)]
    exact sinlt _

theorem exists_face_homotopyEquiv {M : Type} [TopologicalSpace M] [T2Space M]
    (i : y.manifold → M) (hi : Continuous i) (hii : Injective i) (B : Set M)
    (F : C(B, (targetBoundary (k + 1) n : Set (Target (k + 1) n)))) (ε : ℝ)
    (hiB : ∀ q, i q ∈ B)
    (hr : ∀ x : B, x ∈ F ⁻¹' boundaryCap k n ε → ∃ q, i q = x.1)
    (ρ : Target k n → boundaryCap k n ε) (ρc : Continuous ρ) (ρb : Bijective ρ)
    (hF : ∀ q, F ⟨i q, hiB q⟩ = (ρ (y.map q)).1) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(F ⁻¹' boundaryCap k n ε) (boundaryCap k n ε),
      ∀ x, (e x).1 = F x.1 := by
  have : CompactSpace y.manifold := inferInstance
  let j : y.manifold → ↥(F ⁻¹' boundaryCap k n ε) := fun q =>
    ⟨⟨i q, hiB q⟩, by
      change F ⟨i q, hiB q⟩ ∈ boundaryCap k n ε
      rw [hF]
      exact (ρ (y.map q)).2⟩
  have jc : Continuous j := (hi.subtype_mk _).subtype_mk _
  have jb : Bijective j := by
    refine ⟨fun a b h => hii (congrArg (fun x : ↥(F ⁻¹' boundaryCap k n ε) => x.1.1) h),
      fun x => ?_⟩
    obtain ⟨q, hq⟩ := hr x.1 x.2
    exact ⟨q, Subtype.ext (Subtype.ext hq)⟩
  let hj : y.manifold ≃ₜ ↥(F ⁻¹' boundaryCap k n ε) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j jb) jc
  let hρ : Target k n ≃ₜ boundaryCap k n ε :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ρ ρb) ρc
  obtain ⟨g, hg⟩ := y.isHomotopyEquiv
  refine ⟨hj.symm.toHomotopyEquiv.trans (g.trans hρ.toHomotopyEquiv), fun x => ?_⟩
  obtain ⟨q, rfl⟩ := hj.surjective x
  change (ρ (g.toFun (hj.symm (hj q)))).1 = F (j q).1
  rw [hj.symm_apply_apply, hg]
  exact (hF q).symm

theorem Cobordism.exists_boundaryEquiv (c : Cobordism y y') :
    ∃ g : ContinuousMap.HomotopyEquiv
        ((manifoldModel (k + 1 + n)).boundary c.data.2.manifold)
        (targetBoundary (k + 1) n : Set (Target (k + 1) n)),
      ∀ x, (g.toFun x).1 = c.data.2.map x.1 := by
  let M := c.data.2.manifold
  let f : C(M, Target (k + 1) n) := c.data.2.map
  let J := manifoldModel (k + 1 + n)
  let Ab := J.boundary M
  have hAc : IsClosed Ab := J.isClosed_boundary (M := M) (n := ∞) (by simp)
  have : CompactSpace Ab := isCompact_iff_compactSpace.1 hAc.isCompact
  have : CompactSpace (targetBoundary (k + 1) n : Set (Target (k + 1) n)) :=
    isCompact_iff_compactSpace.1 (targetBoundary (k + 1) n).closed.isCompact
  let F : C(Ab, (targetBoundary (k + 1) n : Set (Target (k + 1) n))) :=
    ⟨fun x => ⟨f x.1, c.data.2.norm_map x.1 x.2⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  set W : Set (targetBoundary (k + 1) n : Set (Target (k + 1) n)) :=
    {z | |(z.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < Real.sin (Real.pi / 8)} with hW
  have onB : ∀ a : collarDomain (k + 1) n (equatorBand k), (a.1.2.2 : ℝ) = 0 →
      c.data.2.collar.toFun a ∈ Ab := fun a ha => by
    have hb := mem_boundary_collarDomain_of_eq_zero a ha
    rw [← c.data.2.collar.isLocalDiffeomorph.preimage_boundary (by simp)] at hb
    exact hb
  have inW : ∀ x : Ab, F x ∈ W → ∃ a, c.data.2.collar.toFun a = x.1 := by
    intro x hx
    have h₁ : x.1 ∈ range c.data.2.collar.toFun := by
      rw [c.data.2.collar.range_toFun]
      change f x.1 ∈ collarImage (k + 1) n (equatorBand k)
      set v : EuclideanSpace ℝ (Fin (k + 1)) := (f x.1).1.1 with hv
      have vn : ‖v‖ = 1 := c.data.2.norm_map x.1 x.2
      refine ⟨⟨v, mem_sphere_zero_iff_norm.2 vn⟩, hx, 1, by norm_num, ?_⟩
      rw [one_smul]
    exact h₁
  have hbij : BijOn F (F ⁻¹' W) W := by
    refine ⟨mapsTo_preimage _ _, fun a ha b hb h => ?_, fun z hz => ?_⟩
    · obtain ⟨p, hp⟩ := inW a ha
      obtain ⟨q, hq⟩ := inW b hb
      have e : (collarPoint p.1 : Target (k + 1) n) = collarPoint q.1 := by
        rw [← c.data.2.collar.map_toFun, ← c.data.2.collar.map_toFun, hp, hq]
        exact congrArg Subtype.val h
      refine Subtype.ext ?_
      rw [← hp, ← hq]
      exact (c.data.2.collar.eq_iff p q).2 ((collarPoint_eq_iff _ _).1 e)
    · have t : ∃ t : Fin n → ℝ, torusMk t = z.1.2 :=
        ⟨fun i => (QuotientAddGroup.mk_surjective (z.1.2 i)).choose,
          funext fun i => (QuotientAddGroup.mk_surjective (z.1.2 i)).choose_spec⟩
      obtain ⟨t, ht⟩ := t
      set v : EuclideanSpace ℝ (Fin (k + 1)) := z.1.1.1 with hv
      have vn : ‖v‖ = 1 := z.2
      let u : SmoothCobordism.HandleSphere (k + 1) := ⟨v, mem_sphere_zero_iff_norm.2 vn⟩
      let a : collarDomain (k + 1) n (equatorBand k) :=
        ⟨(u, t, 0), hz, by
          change ((0 : unitInterval) : ℝ) < 1
          norm_num⟩
      have a0 : (a.1.2.2 : ℝ) = 0 := rfl
      have e : F ⟨_, onB a a0⟩ = z := by
        refine Subtype.ext ?_
        change f (c.data.2.collar.toFun a) = z.1
        rw [c.data.2.collar.map_toFun]
        refine Prod.ext (Subtype.ext ?_) ht
        change (1 - ((0 : unitInterval) : ℝ) / 2) • v = v
        rw [Set.Icc.coe_zero, zero_div, sub_zero, one_smul]
      refine ⟨⟨_, onB a a0⟩, ?_, e⟩
      change F ⟨_, onB a a0⟩ ∈ W
      rw [e]
      exact hz
  have cover : boundaryCap k n (-1) ∪ boundaryCap k n 1 = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases le_total ((z.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) 0 with h | h
    · exact Or.inl (show (0 : ℝ) ≤ -1 * _ by linarith)
    · exact Or.inr (show (0 : ℝ) ≤ 1 * _ by linarith)
  obtain ⟨κ₁, o₁, z₁, w₁⟩ := exists_boundaryCap_collar (k := k) (n := n) (-1) (by norm_num)
  obtain ⟨κ₂, o₂, z₂, w₂⟩ := exists_boundaryCap_collar (k := k) (n := n) 1 (by norm_num)
  let R : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) := fun w =>
    WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => w i.castSucc) (-w (Fin.last k)))
  have Rn : ∀ w, ‖R w‖ = ‖w‖ := fun w => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    refine congrArg Real.sqrt ?_
    have h₁ : ∀ i : Fin k, R w i.castSucc = w i.castSucc := fun i => by
      change Fin.snoc (α := fun _ => ℝ) (fun i => w i.castSucc) (-w (Fin.last k)) i.castSucc = _
      rw [Fin.snoc_castSucc]
    have h₂ : R w (Fin.last k) = -w (Fin.last k) := by
      change Fin.snoc (α := fun _ => ℝ) (fun i => w i.castSucc) (-w (Fin.last k)) (Fin.last k) = _
      rw [Fin.snoc_last]
    simp only [h₁, h₂, norm_neg]
  have Rl : ∀ w, R w (Fin.last k) = -w (Fin.last k) := fun w => by
    change Fin.snoc (α := fun _ => ℝ) (fun i => w i.castSucc) (-w (Fin.last k)) (Fin.last k) = _
    rw [Fin.snoc_last]
  have RR : ∀ w, R (R w) = w := fun w => by
    refine PiLp.ext fun i => ?_
    induction i using Fin.lastCases with
    | last => rw [Rl, Rl, neg_neg]
    | cast i =>
      change Fin.snoc (α := fun _ => ℝ) (fun i => R w i.castSucc) (-R w (Fin.last k)) i.castSucc = _
      rw [Fin.snoc_castSucc]
      change Fin.snoc (α := fun _ => ℝ) (fun i => w i.castSucc) (-w (Fin.last k)) i.castSucc = _
      rw [Fin.snoc_castSucc]
  have Rc : Continuous R := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact (PiLp.continuous_apply 2 _ _).neg
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact PiLp.continuous_apply 2 _ _
  have Rh : ∀ v : EuclideanSpace ℝ (Fin k), reflectedHemisphere v = R (hemisphere v) := by
    intro v
    refine PiLp.ext fun i => ?_
    induction i using Fin.lastCases with
    | last =>
      rw [Rl, capHemisphere_last]
      simp only [reflectedHemisphere, PiLp.toLp_apply, Fin.snoc_last]
    | cast i =>
      have h : R (hemisphere v) i.castSucc = hemisphere v i.castSucc := by
        change Fin.snoc (α := fun _ => ℝ) (fun i => hemisphere v i.castSucc)
          (-hemisphere v (Fin.last k)) i.castSucc = _
        rw [Fin.snoc_castSucc]
      rw [h, capHemisphere_castSucc]
      simp only [reflectedHemisphere, PiLp.toLp_apply, Fin.snoc_castSucc]
  have one : ∀ d : Disc k, 0 ≤ hemisphere (d : EuclideanSpace ℝ (Fin k)) (Fin.last k) :=
    fun d => by
      rw [capHemisphere_last]
      have h := norm_coe_disc_le d
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · have := mul_nonneg (div_nonneg Real.pi_pos.le zero_le_two)
          (norm_nonneg (d : EuclideanSpace ℝ (Fin k)))
        linarith [Real.pi_pos]
      · exact mul_le_of_le_one_right (by positivity) h
  have dc : Continuous fun z : Target k n => (z.1 : EuclideanSpace ℝ (Fin k)) :=
    continuous_subtype_val.comp continuous_fst
  have piece : ∀ (ε : ℝ) (S : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
      (h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + 1))), Continuous h →
      (∀ v, h v = S (hemisphere v)) → (∀ w, ‖S w‖ = ‖w‖) → (∀ w, S (S w) = w) →
      (∀ w, ε * S w (Fin.last k) = w (Fin.last k)) →
      ∃ ρ : Target k n → boundaryCap k n ε, Continuous ρ ∧ Bijective ρ ∧
        ∀ z, ((ρ z).1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) =
          h (z.1 : EuclideanSpace ℝ (Fin k)) ∧ (ρ z).1.1.2 = z.2 := by
    intro ε S h hc hS Sn SS Sl
    have hn : ∀ v, ‖h v‖ = 1 := fun v => by rw [hS, Sn, norm_capHemisphere]
    let ρ : Target k n → boundaryCap k n ε := fun z =>
      ⟨⟨(⟨h z.1, mem_closedBall_zero_iff.2 (hn _).le⟩, z.2), hn _⟩, by
        change 0 ≤ ε * h z.1 (Fin.last k)
        rw [hS, Sl]
        exact one z.1⟩
    refine ⟨ρ, ?_, ⟨fun a b e => ?_, fun w => ?_⟩, fun z => ⟨rfl, rfl⟩⟩
    · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact ((hc.comp dc).subtype_mk _).prodMk continuous_snd
    · have e₁ : h a.1 = h b.1 := congrArg
        (fun w : boundaryCap k n ε => (w.1.1.1 : EuclideanSpace ℝ (Fin (k + 1)))) e
      have e₂ : a.2 = b.2 := congrArg (fun w : boundaryCap k n ε => w.1.1.2) e
      refine Prod.ext (Subtype.ext ?_) e₂
      rw [hS, hS] at e₁
      have e₃ := congrArg S e₁
      rw [SS, SS] at e₃
      exact hemisphere_injOn (norm_coe_disc_le a.1) (norm_coe_disc_le b.1) e₃
    · set x : EuclideanSpace ℝ (Fin (k + 1)) := (w.1.1.1 : EuclideanSpace ℝ (Fin (k + 1))) with hx
      have xn : ‖x‖ = 1 := w.1.2
      have pos : 0 ≤ S x (Fin.last k) := by
        have h₁ := Sl (S x)
        rw [SS] at h₁
        rw [← h₁]
        exact w.2
      obtain ⟨d, hd⟩ := exists_capHemisphere (S x) (by rw [Sn, xn]) pos
      refine ⟨(d, w.1.1.2), Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) rfl))⟩
      change h d = x
      rw [hS, hd, SS]
  obtain ⟨ρ₁, c₁, b₁, v₁⟩ := piece (-1) R reflectedHemisphere
    (by
      rw [show (reflectedHemisphere : EuclideanSpace ℝ (Fin k) → _) = R ∘ hemisphere from
        funext Rh]
      exact Rc.comp continuous_capHemisphere) Rh Rn RR (fun w => by rw [Rl, neg_one_mul, neg_neg])
  obtain ⟨ρ₂, c₂, b₂, v₂⟩ := piece 1 id hemisphere continuous_capHemisphere (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) fun w => one_mul _
  obtain ⟨i, hi, hir, hiv⟩ := c.lower
  obtain ⟨i', hi', hir', hiv'⟩ := c.upper
  have iB : ∀ q, i q ∈ Ab := fun q => (hir ▸ mem_range_self q : i q ∈ lowerFace c.data.2).1
  have iB' : ∀ q, i' q ∈ Ab := fun q => (hir' ▸ mem_range_self q : i' q ∈ upperFace c.data.2).1
  have e₁ := exists_face_homotopyEquiv (y := y) i hi.isEmbedding.continuous
    hi.isEmbedding.injective Ab F (-1) iB
    (fun x hx => by
      have h₁ : x.1 ∈ lowerFace c.data.2 := by
        refine ⟨x.2, c.data.2.norm_map x.1 x.2, ?_⟩
        have h₂ : (0 : ℝ) ≤ -1 * ((f x.1).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) := hx
        change ((f x.1).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ≤ 0
        linarith
      rw [← hir] at h₁
      exact h₁)
    ρ₁ c₁ b₁ fun q => by
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · change ((f (i q)).1 : EuclideanSpace ℝ (Fin (k + 1))) = _
        rw [(v₁ _).1]
        exact (hiv q).1
      · change (f (i q)).2 = _
        rw [(v₁ _).2]
        exact (hiv q).2
  have e₂ := exists_face_homotopyEquiv (y := y') i' hi'.isEmbedding.continuous
    hi'.isEmbedding.injective Ab F 1 iB'
    (fun x hx => by
      have h₁ : x.1 ∈ upperFace c.data.2 := by
        refine ⟨x.2, c.data.2.norm_map x.1 x.2, ?_⟩
        have h₂ : (0 : ℝ) ≤ 1 * ((f x.1).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) := hx
        change 0 ≤ ((f x.1).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)
        linarith
      rw [← hir'] at h₁
      exact h₁)
    ρ₂ c₂ b₂ fun q => by
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · change ((f (i' q)).1 : EuclideanSpace ℝ (Fin (k + 1))) = _
        rw [(v₂ _).1]
        exact (hiv' q).1
      · change (f (i' q)).2 = _
        rw [(v₂ _).2]
        exact (hiv' q).2
  obtain ⟨e₁, he₁⟩ := e₁
  obtain ⟨e₂, he₂⟩ := e₂
  obtain ⟨g, hg⟩ := exists_homotopyEquiv_of_two_pieces F (boundaryCap k n (-1))
    (boundaryCap k n 1) W (isClosed_boundaryCap _) (isClosed_boundaryCap _) cover hbij κ₁ o₁ z₁ w₁
    κ₂ o₂ z₂ w₂ e₁ he₁ e₂ he₂
  exact ⟨g, fun x => congrArg Subtype.val (hg x)⟩

theorem Cobordism.exists_degreeOneData (h5 : 5 ≤ k + n) (c : Cobordism y y') {j : ℕ}
    (h : k + 1 + n = 2 * j + 1) :
    ∃ e : DegreeOneData (manifoldModel (2 * j + 1)) (1 : FreeAbelian n →* ℤˣ)
        (targetCover (k + 1) n) (targetBoundary (k + 1) n : Set (Target (k + 1) n))
        (h ▸ c.normalMap : NormalMap.{0} c.data.1.bundle (2 * j + 1)).map (2 * j)
        (ContinuousLinearEquiv.refl ℝ (Fin (2 * j + 1) → ℝ)) (targetChain (k + 1) n (2 * j)),
      IsFramingOrientation (targetCover (k + 1) n)
        (h ▸ c.normalMap : NormalMap.{0} c.data.1.bundle (2 * j + 1)).framing e.orientation := by
  have key : ∀ (m : ℕ) (hm : k + 1 + n = m),
      ∃ g : ContinuousMap.HomotopyEquiv
          ((manifoldModel m).boundary
            (hm ▸ c.normalMap : NormalMap.{0} c.data.1.bundle m).manifold)
          (targetBoundary (k + 1) n : Set (Target (k + 1) n)),
        ∀ x, (g.toFun x).1 =
          (hm ▸ c.normalMap : NormalMap.{0} c.data.1.bundle m).map x.1 := by
    intro m hm
    subst hm
    exact c.exists_boundaryEquiv
  obtain ⟨g, hg⟩ := key (2 * j + 1) h
  exact exists_degreeOneData_of_boundaryEquiv (N := 2 * j) h (by omega) _ _ _ _ _ g hg

end Novikov.WallSurgery.Tori
