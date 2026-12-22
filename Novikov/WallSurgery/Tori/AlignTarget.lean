module

public import Novikov.WallSurgery.Tori.AlignFace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ}

def alignRegion (k n : ℕ) : Set (Target (k + 1) n) :=
  {z | 3 / 4 ≤ ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ ∧
    -(Real.sin (Real.pi / 16)) * ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ ≤
      (z.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ∧
    (z.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ≤
      Real.sin (Real.pi / 8) * ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖}

theorem isClosed_alignRegion : IsClosed (alignRegion k n) := by
  have hv : Continuous fun z : Target (k + 1) n => (z.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
    continuous_subtype_val.comp continuous_fst
  have hl : Continuous fun z : Target (k + 1) n =>
      (z.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) :=
    (PiLp.continuous_apply 2 _ (Fin.last k)).comp hv
  exact (isClosed_le continuous_const hv.norm).inter
    ((isClosed_le (continuous_const.mul hv.norm) hl).inter
      (isClosed_le hl (continuous_const.mul hv.norm)))

theorem sin_pi_div_eight_le : Real.sin (Real.pi / 8) ≤ 1 / 2 := by
  refine (Real.sin_le (by positivity)).trans ?_
  linarith [Real.pi_lt_four]

theorem sin_pi_div_sixteen_nonneg : 0 ≤ Real.sin (Real.pi / 16) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])

theorem sin_pi_div_sixteen_le_eight : Real.sin (Real.pi / 16) ≤ Real.sin (Real.pi / 8) :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])

theorem sin_pi_div_sixteen_eq_cos : Real.sin (Real.pi / 16) = Real.cos (7 * Real.pi / 16) := by
  rw [← Real.cos_pi_div_two_sub]
  congr 1
  ring

theorem abs_last_le_of_mem_alignRegion {z : Target (k + 1) n} (hz : z ∈ alignRegion k n) :
    |(z.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| ≤
      Real.sin (Real.pi / 8) * ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ := by
  rw [abs_le]
  refine ⟨le_trans ?_ hz.2.1, hz.2.2⟩
  rw [neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right sin_pi_div_sixteen_le_eight (norm_nonneg _))

theorem half_le_norm_initCoords {z : Target (k + 1) n} (hz : z ∈ alignRegion k n) :
    1 / 2 ≤ ‖initCoords (z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ := by
  have h₁ := abs_last_le_of_mem_alignRegion hz
  have h₂ := hz.1
  have hsq := norm_sq_eq_init_add_last (z.1 : EuclideanSpace ℝ (Fin (k + 1)))
  have h₃ : |(z.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| ≤
      1 / 2 * ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ :=
    h₁.trans (mul_le_mul_of_nonneg_right sin_pi_div_eight_le (norm_nonneg _))
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  rw [sq_abs, mul_pow] at h₄
  nlinarith [norm_nonneg (initCoords (z.1 : EuclideanSpace ℝ (Fin (k + 1))))]

theorem continuous_reflectedHemisphere :
    Continuous (reflectedHemisphere (k := k)) :=
  (contDiff_hemiBall (k := k) (-1)).continuous.congr fun v =>
    (reflectedHemisphere_eq_hemiBall v).symm

theorem norm_reflectedHemisphere (v : EuclideanSpace ℝ (Fin k)) : ‖reflectedHemisphere v‖ = 1 := by
  rw [reflectedHemisphere_eq_hemiBall]
  exact norm_hemiBall (by norm_num) v

def lowerEmbed (k n : ℕ) : C(Target k n, Target (k + 1) n) :=
  ⟨fun z => (discPoint (reflectedHemisphere (z.1 : EuclideanSpace ℝ (Fin k))), z.2),
    (continuous_discPoint.comp (continuous_reflectedHemisphere.comp
      (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd⟩

theorem lowerEmbed_fst (z : Target k n) :
    ((lowerEmbed k n z).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      reflectedHemisphere (z.1 : EuclideanSpace ℝ (Fin k)) :=
  discPoint_of_le (norm_reflectedHemisphere _).le

theorem mem_alignRegion_of_mem_collar {ξ : Coefficient (k + 1) n (equatorBand k)} (x : NormalRep ξ)
    {p : x.manifold} (hp : p ∈ closure (x.collar.toFun ''
      {b | (b.1.2.2 : ℝ) ≤ 1 / 2 ∧
        (-1 : ℝ) * (b.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ≤
          Real.sin (Real.pi / 16)})) : x.map p ∈ alignRegion k n := by
  refine closure_minimal (t := x.map ⁻¹' alignRegion k n) ?_
    (isClosed_alignRegion.preimage x.map.continuous) hp
  rintro _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
  change x.map (x.collar.toFun b) ∈ alignRegion k n
  rw [x.collar.map_toFun]
  have hd0 : (0 : ℝ) ≤ b.1.2.2 := b.1.2.2.2.1
  have hn : ‖((collarPoint b.1 : Target (k + 1) n).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ =
      1 - (b.1.2.2 : ℝ) / 2 := norm_collarPoint b.1
  have hl : ((collarPoint b.1 : Target (k + 1) n).1 : EuclideanSpace ℝ (Fin (k + 1)))
      (Fin.last k) = (1 - (b.1.2.2 : ℝ) / 2) *
        (b.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) := rfl
  have hband : |(b.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| <
      Real.sin (Real.pi / 8) := b.2.1
  have hR : (0 : ℝ) ≤ 1 - (b.1.2.2 : ℝ) / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hn]
    linarith
  · rw [hn, hl, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hR
  · rw [hn, hl, mul_comm (Real.sin _)]
    exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_abs_lt hband)) hR

theorem seven_eighths_le_of_mem_alignRegion {z : Target (k + 1) n} {v : EuclideanSpace ℝ (Fin k)}
    (hz : (z.1 : EuclideanSpace ℝ (Fin (k + 1))) = reflectedHemisphere v)
    (h : z ∈ alignRegion k n) : 7 / 8 ≤ ‖v‖ := by
  have h₁ := h.2.1
  rw [hz, norm_reflectedHemisphere, mul_one, reflectedHemisphere_eq_hemiBall, hemiBall_last,
    hemiCos_sq, neg_one_mul, neg_le_neg_iff, sin_pi_div_sixteen_eq_cos] at h₁
  have hπ := Real.pi_pos
  by_contra hcon
  have h₂ : Real.pi / 2 * ‖v‖ < 7 * Real.pi / 16 := by nlinarith [not_le.1 hcon]
  have h₃ := Real.cos_lt_cos_of_nonneg_of_le_pi (x := Real.pi / 2 * ‖v‖) (y := 7 * Real.pi / 16)
    (by positivity) (by linarith) h₂
  linarith

theorem exists_alignData (y : StructureRep k n) (f : C(y.manifold, Target (k + 1) n))
    (hf : ∀ q, ((f q).1 : EuclideanSpace ℝ (Fin (k + 1))) =
        reflectedHemisphere ((y.map q).1 : EuclideanSpace ℝ (Fin k)) ∧ (f q).2 = (y.map q).2) :
    ∃ (g : C(Target (k + 1) n, y.manifold))
      (_ : ContinuousMap.Homotopy (ContinuousMap.id _) (f.comp g))
      (K : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id _))
      (m : C(alignRegion k n, y.manifold))
      (ρ : C(unitInterval × alignRegion k n, alignRegion k n)),
      (∀ z, ρ (0, z) = z) ∧ (∀ z, (ρ (1, z) : Target (k + 1) n) = f (m z)) ∧
      (∀ z, 7 / 8 ≤ ‖((y.map (m z)).1 : EuclideanSpace ℝ (Fin k))‖) ∧
      (∀ q, 7 / 8 ≤ ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ → f q ∈ alignRegion k n) ∧
      (∀ z ∈ alignRegion k n, 7 / 8 ≤ ‖((y.map (g z)).1 : EuclideanSpace ℝ (Fin k))‖) ∧
      ∀ s q, 7 / 8 ≤ ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ →
        7 / 8 ≤ ‖((y.map (K (s, q))).1 : EuclideanSpace ℝ (Fin k))‖ := by
  obtain ⟨g, hfg, -, ⟨K₁, hK₁⟩, hhg⟩ := exists_rel_homotopyInverse y
  have hfr : ∀ q, f q = lowerEmbed k n (y.map q) := fun q =>
    Prod.ext (Subtype.ext ((hf q).1.trans (lowerEmbed_fst _).symm)) (hf q).2
  set χ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin k) := fun v =>
    (max ‖initCoords v‖ (1 / 2))⁻¹ • initCoords v with hχ
  have hM : ∀ v : EuclideanSpace ℝ (Fin (k + 1)), 0 < max ‖initCoords v‖ (1 / 2) := fun v =>
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hχc : Continuous χ :=
    ((initCoords.continuous.norm.max continuous_const).inv₀ fun v => (hM v).ne').smul
      initCoords.continuous
  have hχn : ∀ v, ‖χ v‖ ≤ 1 := fun v => by
    change ‖(max ‖initCoords v‖ (1 / 2))⁻¹ • initCoords v‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hM v).le), inv_mul_le_iff₀ (hM v), mul_one]
    exact le_max_left _ _
  have hχ1 : ∀ v, 1 / 2 ≤ ‖initCoords v‖ → ‖χ v‖ = 1 := fun v hv => by
    change ‖(max ‖initCoords v‖ (1 / 2))⁻¹ • initCoords v‖ = 1
    rw [max_eq_left hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact (lt_of_lt_of_le (by norm_num) hv).ne'
  set Q : C(Target (k + 1) n, Target k n) :=
    ⟨fun z => (discPoint (χ (z.1 : EuclideanSpace ℝ (Fin (k + 1)))), z.2),
      (continuous_discPoint.comp (hχc.comp (continuous_subtype_val.comp continuous_fst))).prodMk
        continuous_snd⟩ with hQ
  have hQ1 : ∀ z, ((Q z).1 : EuclideanSpace ℝ (Fin k)) =
      χ (z.1 : EuclideanSpace ℝ (Fin (k + 1))) := fun z => discPoint_of_le (hχn _)
  set R := lowerEmbed k n with hR
  have hmu : ∀ z : Target k n, ∃ a : ℝ, 1 ≤ a ∧
      ((Q (R z)).1 : EuclideanSpace ℝ (Fin k)) = a • (z.1 : EuclideanSpace ℝ (Fin k)) := by
    intro z
    set v : EuclideanSpace ℝ (Fin k) := (z.1 : EuclideanSpace ℝ (Fin k)) with hv
    rcases eq_or_ne v 0 with h0 | h0
    · refine ⟨1, le_rfl, ?_⟩
      rw [hQ1, lowerEmbed_fst, ← hv, h0, one_smul]
      have hi : initCoords (reflectedHemisphere (0 : EuclideanSpace ℝ (Fin k))) = 0 := by
        rw [reflectedHemisphere_eq_hemiBall, initCoords_hemiBall, smul_zero]
      change (max ‖initCoords (reflectedHemisphere (0 : EuclideanSpace ℝ (Fin k)))‖ (1 / 2))⁻¹ •
        initCoords (reflectedHemisphere (0 : EuclideanSpace ℝ (Fin k))) = 0
      rw [hi, smul_zero]
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 h0
    have hv1 : ‖v‖ ≤ 1 := norm_coe_disc_le z.1
    set s := hemiSin (‖v‖ ^ 2) with hs
    have hsv : s * ‖v‖ = Real.sin (Real.pi / 2 * ‖v‖) := hemiSin_sq_mul _
    have hj : ‖v‖ ≤ s * ‖v‖ := by
      rw [hsv]
      have h := Real.mul_le_sin (x := Real.pi / 2 * ‖v‖) (by positivity)
        (mul_le_of_le_one_right (by positivity) hv1)
      have e : 2 / Real.pi * (Real.pi / 2 * ‖v‖) = ‖v‖ := by field_simp
      rwa [e] at h
    have hs1 : 1 ≤ s := le_of_mul_le_mul_right (by rw [one_mul]; exact hj) hv0
    have hi : initCoords (reflectedHemisphere v) = s • v := by
      rw [reflectedHemisphere_eq_hemiBall, initCoords_hemiBall]
    have hn : ‖s • v‖ = s * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have hm : 0 < max (s * ‖v‖) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    refine ⟨(max (s * ‖v‖) (1 / 2))⁻¹ * s, ?_, ?_⟩
    · rw [inv_mul_eq_div, le_div_iff₀ hm, one_mul]
      refine max_le ?_ (by linarith)
      exact mul_le_of_le_one_right (by linarith) hv1
    · rw [hQ1, lowerEmbed_fst, ← hv]
      change (max ‖initCoords (reflectedHemisphere v)‖ (1 / 2))⁻¹ •
        initCoords (reflectedHemisphere v) = _
      rw [hi, hn, smul_smul]
  have hconv : ∀ (a b : EuclideanSpace ℝ (Fin k)) (s : unitInterval), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖(1 - (s : ℝ)) • a + (s : ℝ) • b‖ ≤ 1 := by
    intro a b s ha hb
    have h := convex_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1
      (mem_closedBall_zero_iff.2 ha) (mem_closedBall_zero_iff.2 hb)
      (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 (s : ℝ))
    exact mem_closedBall_zero_iff.1 h
  set L : unitInterval × Target k n → Target k n := fun p =>
    (discPoint ((1 - (p.1 : ℝ)) • ((Q (R p.2)).1 : EuclideanSpace ℝ (Fin k)) +
      (p.1 : ℝ) • (p.2.1 : EuclideanSpace ℝ (Fin k))), p.2.2) with hL
  have hL1 : ∀ p, ((L p).1 : EuclideanSpace ℝ (Fin k)) =
      (1 - (p.1 : ℝ)) • ((Q (R p.2)).1 : EuclideanSpace ℝ (Fin k)) +
        (p.1 : ℝ) • (p.2.1 : EuclideanSpace ℝ (Fin k)) := fun p =>
    discPoint_of_le (hconv _ _ _ (norm_coe_disc_le _) (norm_coe_disc_le _))
  have hLc : Continuous L := by
    have h₁ : Continuous fun p : unitInterval × Target k n => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous fun p : unitInterval × Target k n =>
        ((Q (R p.2)).1 : EuclideanSpace ℝ (Fin k)) :=
      continuous_subtype_val.comp (continuous_fst.comp
        (Q.continuous.comp (R.continuous.comp continuous_snd)))
    have h₃ : Continuous fun p : unitInterval × Target k n =>
        (p.2.1 : EuclideanSpace ℝ (Fin k)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    exact (continuous_discPoint.comp (((continuous_const.sub h₁).smul h₂).add
      (h₁.smul h₃))).prodMk (continuous_snd.comp continuous_snd)
  have hLn : ∀ p, ‖(p.2.1 : EuclideanSpace ℝ (Fin k))‖ ≤
      ‖((L p).1 : EuclideanSpace ℝ (Fin k))‖ := by
    intro p
    obtain ⟨a, ha, e⟩ := hmu p.2
    have h₁ := p.1.2.1
    have h₂ := p.1.2.2
    have h₃ : 1 ≤ (1 - (p.1 : ℝ)) * a + (p.1 : ℝ) := by nlinarith
    rw [hL1, e, smul_smul, ← add_smul, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact le_mul_of_one_le_left (norm_nonneg _) h₃
  set G₁ : ContinuousMap.Homotopy ((g.comp Q).comp f) (g.comp y.map) :=
    { toContinuousMap := ⟨fun p => g (L (p.1, y.map p.2)), g.continuous.comp
        (hLc.comp (continuous_fst.prodMk (y.map.continuous.comp continuous_snd)))⟩
      map_zero_left := fun q => by
        change g (L (0, y.map q)) = g (Q (f q))
        rw [hfr]
        refine congrArg g (Prod.ext (Subtype.ext ?_) rfl)
        rw [hL1]
        change (1 - (0 : ℝ)) • _ + (0 : ℝ) • _ = _
        rw [sub_zero, one_smul, zero_smul, add_zero]
      map_one_left := fun q => by
        change g (L (1, y.map q)) = g (y.map q)
        refine congrArg g (Prod.ext (Subtype.ext ?_) rfl)
        rw [hL1]
        change (1 - (1 : ℝ)) • _ + (1 : ℝ) • _ = _
        rw [sub_self, zero_smul, one_smul, zero_add] } with hG₁
  have hG₁n : ∀ s q, 7 / 8 ≤ ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ →
      7 / 8 ≤ ‖((y.map (G₁ (s, q))).1 : EuclideanSpace ℝ (Fin k))‖ := by
    intro s q hq
    have h₁ : 7 / 8 ≤ ‖((L (s, y.map q)).1 : EuclideanSpace ℝ (Fin k))‖ :=
      hq.trans (hLn (s, y.map q))
    change 7 / 8 ≤ ‖((y.map (g (L (s, y.map q)))).1 : EuclideanSpace ℝ (Fin k))‖
    rw [hfg _ (le_trans (by norm_num) h₁)]
    exact h₁
  set K := G₁.trans K₁ with hK
  have hKn : ∀ s q, 7 / 8 ≤ ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ →
      7 / 8 ≤ ‖((y.map (K (s, q))).1 : EuclideanSpace ℝ (Fin k))‖ := by
    intro s q hq
    rw [hK, ContinuousMap.Homotopy.trans_apply]
    split_ifs with h
    · exact hG₁n _ q hq
    · rw [hK₁ _ q (le_trans (by norm_num) hq)]
      exact hq
  set J : ContinuousMap.Homotopy (ContinuousMap.id _) (R.comp Q) :=
    { toContinuousMap := ⟨fun p => (discPoint ((1 - (p.1 : ℝ)) •
          (p.2.1 : EuclideanSpace ℝ (Fin (k + 1))) + (p.1 : ℝ) •
            ((R (Q p.2)).1 : EuclideanSpace ℝ (Fin (k + 1)))), p.2.2), by
        have h₁ : Continuous fun p : unitInterval × Target (k + 1) n => (p.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        have h₂ : Continuous fun p : unitInterval × Target (k + 1) n =>
            (p.2.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
        have h₃ : Continuous fun p : unitInterval × Target (k + 1) n =>
            ((R (Q p.2)).1 : EuclideanSpace ℝ (Fin (k + 1))) :=
          continuous_subtype_val.comp (continuous_fst.comp
            (R.continuous.comp (Q.continuous.comp continuous_snd)))
        exact (continuous_discPoint.comp (((continuous_const.sub h₁).smul h₂).add
          (h₁.smul h₃))).prodMk (continuous_snd.comp continuous_snd)⟩
      map_zero_left := fun z => by
        refine Prod.ext (Subtype.ext ?_) rfl
        change ((discPoint _ : Disc (k + 1)) : EuclideanSpace ℝ (Fin (k + 1))) = z.1
        have e : (1 - ((0 : unitInterval) : ℝ)) • (z.1 : EuclideanSpace ℝ (Fin (k + 1))) +
            ((0 : unitInterval) : ℝ) • ((R (Q z)).1 : EuclideanSpace ℝ (Fin (k + 1))) = z.1 := by
          simp
        rw [e, discPoint_of_le (norm_coe_disc_le _)]
      map_one_left := fun z => by
        refine Prod.ext (Subtype.ext ?_) rfl
        change ((discPoint _ : Disc (k + 1)) : EuclideanSpace ℝ (Fin (k + 1))) = (R (Q z)).1
        have e : (1 - ((1 : unitInterval) : ℝ)) • (z.1 : EuclideanSpace ℝ (Fin (k + 1))) +
            ((1 : unitInterval) : ℝ) • ((R (Q z)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
              (R (Q z)).1 := by
          simp
        rw [e, discPoint_of_le (norm_coe_disc_le _)] }
  have hH : (ContinuousMap.id _).Homotopic (f.comp (g.comp Q)) := by
    have e : f.comp (g.comp Q) = R.comp ((y.map.comp g).comp Q) :=
      ContinuousMap.ext fun z => hfr _
    rw [e]
    have h₁ : (R.comp ((y.map.comp g).comp Q)).Homotopic (R.comp Q) :=
      (ContinuousMap.Homotopic.refl R).comp (hhg.comp (ContinuousMap.Homotopic.refl Q))
    exact (show (ContinuousMap.id _).Homotopic (R.comp Q) from ⟨J⟩).trans h₁.symm
  obtain ⟨H⟩ := hH
  have hW0 : ∀ z : alignRegion k n,
      0 < ‖((z : Target (k + 1) n).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ := fun z =>
    lt_of_lt_of_le (by norm_num) z.2.1
  have hI0 : ∀ z : alignRegion k n,
      0 < ‖initCoords ((z : Target (k + 1) n).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ := fun z =>
    lt_of_lt_of_le (by norm_num) (half_le_norm_initCoords z.2)
  set V : alignRegion k n → EuclideanSpace ℝ (Fin (k + 1)) := fun z =>
    (z : Target (k + 1) n).1 with hV
  have hVc : Continuous V :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  set lam : alignRegion k n → ℝ := fun z => V z (Fin.last k) / ‖V z‖ with hlam
  have hlc : Continuous lam :=
    ((PiLp.continuous_apply 2 _ (Fin.last k)).comp hVc).div hVc.norm fun z => (hW0 z).ne'
  have hlam1 : ∀ z, -(Real.sin (Real.pi / 16)) ≤ lam z := fun z => by
    rw [hlam]
    exact (le_div_iff₀ (hW0 z)).2 z.2.2.1
  have hlam2 : ∀ z, lam z ≤ Real.sin (Real.pi / 8) := fun z => by
    rw [hlam]
    exact (div_le_iff₀ (hW0 z)).2 z.2.2.2
  set ls : unitInterval × alignRegion k n → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * lam p.2 + (p.1 : ℝ) * min (lam p.2) 0 with hls
  set Rs : unitInterval × alignRegion k n → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * ‖V p.2‖ + (p.1 : ℝ) with hRs
  have hlsb : ∀ p, -(Real.sin (Real.pi / 16)) ≤ ls p ∧ ls p ≤ Real.sin (Real.pi / 8) := by
    intro p
    have h₁ := p.1.2.1
    have h₂ := p.1.2.2
    have h16 := sin_pi_div_sixteen_nonneg
    have h8 := h16.trans sin_pi_div_sixteen_le_eight
    have m1 : -(Real.sin (Real.pi / 16)) ≤ min (lam p.2) 0 := le_min (hlam1 _) (by linarith)
    have m2 : min (lam p.2) 0 ≤ Real.sin (Real.pi / 8) := (min_le_right _ _).trans h8
    have a1 := mul_le_mul_of_nonneg_left (hlam1 p.2) (sub_nonneg.2 h₂)
    have a2 := mul_le_mul_of_nonneg_left (hlam2 p.2) (sub_nonneg.2 h₂)
    have b1 := mul_le_mul_of_nonneg_left m1 h₁
    have b2 := mul_le_mul_of_nonneg_left m2 h₁
    rw [hls]
    dsimp only
    constructor <;> nlinarith
  have hRsb : ∀ p, 3 / 4 ≤ Rs p ∧ Rs p ≤ 1 := by
    intro p
    have h₁ := p.1.2.1
    have h₂ := p.1.2.2
    have h₃ : 3 / 4 ≤ ‖V p.2‖ := p.2.2.1
    have h₄ : ‖V p.2‖ ≤ 1 := norm_coe_disc_le _
    rw [hRs]
    dsimp only
    constructor <;> nlinarith
  have hsq : ∀ p, 0 ≤ 1 - ls p ^ 2 := by
    intro p
    have h := hlsb p
    have h8 := sin_pi_div_eight_le
    have h16 := sin_pi_div_sixteen_le_eight
    nlinarith
  set vec : unitInterval × alignRegion k n → EuclideanSpace ℝ (Fin (k + 1)) := fun p =>
    WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
      (fun i => Real.sqrt (1 - ls p ^ 2) / ‖initCoords (V p.2)‖ * V p.2 i.castSucc) (ls p))
    with hvec
  have hvlast : ∀ p, vec p (Fin.last k) = ls p := fun p => by
    change Fin.snoc (α := fun _ => ℝ)
      (fun i => Real.sqrt (1 - ls p ^ 2) / ‖initCoords (V p.2)‖ * V p.2 i.castSucc) (ls p)
        (Fin.last k) = _
    rw [Fin.snoc_last]
  have hvinit : ∀ p, initCoords (vec p) =
      (Real.sqrt (1 - ls p ^ 2) / ‖initCoords (V p.2)‖) • initCoords (V p.2) := fun p =>
    PiLp.ext fun i => by
      rw [initCoords_apply]
      change Fin.snoc (α := fun _ => ℝ)
        (fun i => Real.sqrt (1 - ls p ^ 2) / ‖initCoords (V p.2)‖ * V p.2 i.castSucc) (ls p)
          i.castSucc = _
      rw [Fin.snoc_castSucc]
      rfl
  have hvn : ∀ p, ‖vec p‖ = 1 := by
    intro p
    have h : ‖vec p‖ ^ 2 = 1 := by
      rw [norm_sq_eq_init_add_last, hvinit, hvlast, norm_smul, norm_div, norm_norm,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_mul_cancel₀ _ (hI0 p.2).ne',
        Real.sq_sqrt (hsq p), sub_add_cancel]
    exact (sq_eq_one_iff.1 h).resolve_right fun e => by
      have := norm_nonneg (vec p)
      linarith
  have hlsc : Continuous ls := by
    have h₁ : Continuous fun p : unitInterval × alignRegion k n => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous fun p : unitInterval × alignRegion k n => lam p.2 :=
      hlc.comp continuous_snd
    exact ((continuous_const.sub h₁).mul h₂).add (h₁.mul (h₂.min continuous_const))
  have hRsc : Continuous Rs := by
    have h₁ : Continuous fun p : unitInterval × alignRegion k n => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h₁).mul (hVc.norm.comp continuous_snd)).add h₁
  have hvecc : Continuous vec := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact hlsc
    · simp only [Fin.snoc_castSucc]
      exact ((continuous_const.sub (hlsc.pow 2)).sqrt.div
        ((initCoords.continuous.comp (hVc.comp continuous_snd)).norm) fun p =>
          (hI0 p.2).ne').mul
        ((PiLp.continuous_apply 2 _ j.castSucc).comp (hVc.comp continuous_snd))
  have hρn : ∀ p, ‖Rs p • vec p‖ = Rs p := fun p => by
    rw [norm_smul, hvn, mul_one, Real.norm_of_nonneg (le_trans (by norm_num) (hRsb p).1)]
  have hρ1 : ∀ p, ((discPoint (Rs p • vec p) : Disc (k + 1)) :
      EuclideanSpace ℝ (Fin (k + 1))) = Rs p • vec p := fun p =>
    discPoint_of_le ((hρn p).trans_le (hRsb p).2)
  have hρW : ∀ p, ((discPoint (Rs p • vec p), (p.2 : Target (k + 1) n).2) : Target (k + 1) n) ∈
      alignRegion k n := by
    intro p
    have hR0 : 0 ≤ Rs p := le_trans (by norm_num) (hRsb p).1
    have hl : (Rs p • vec p) (Fin.last k) = Rs p * ls p := by
      rw [PiLp.smul_apply, hvlast, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hρ1, hρn]
      exact (hRsb p).1
    · rw [hρ1, hρn, hl, mul_comm (Rs p)]
      exact mul_le_mul_of_nonneg_right (hlsb p).1 hR0
    · rw [hρ1, hρn, hl, mul_comm (Rs p)]
      exact mul_le_mul_of_nonneg_right (hlsb p).2 hR0
  set ρ : C(unitInterval × alignRegion k n, alignRegion k n) :=
    ⟨fun p => ⟨(discPoint (Rs p • vec p), (p.2 : Target (k + 1) n).2), hρW p⟩,
      ((continuous_discPoint.comp (hRsc.smul hvecc)).prodMk (continuous_snd.comp
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩ with hρ
  have hρ0 : ∀ z, ρ (0, z) = z := by
    intro z
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    change ((discPoint (Rs (0, z) • vec (0, z)) : Disc (k + 1)) :
      EuclideanSpace ℝ (Fin (k + 1))) = V z
    have hls0 : ls (0, z) = lam z := by
      rw [hls]
      dsimp only
      rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    have hRs0 : Rs (0, z) = ‖V z‖ := by
      rw [hRs]
      dsimp only
      rw [Icc.coe_zero, sub_zero, one_mul, add_zero]
    have hlv : lam z * ‖V z‖ = V z (Fin.last k) := div_mul_cancel₀ _ (hW0 z).ne'
    have hin : ‖V z‖ * Real.sqrt (1 - lam z ^ 2) = ‖initCoords (V z)‖ := by
      have h₁ := norm_sq_eq_init_add_last (V z)
      have h₂ := hsq (0, z)
      rw [hls0] at h₂
      have h₃ : (‖V z‖ * Real.sqrt (1 - lam z ^ 2)) ^ 2 = ‖initCoords (V z)‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h₂, mul_sub, mul_one, ← mul_pow, mul_comm ‖V z‖, hlv]
        linarith
      exact (pow_left_inj₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
        two_ne_zero).1 h₃
    rw [hρ1, hRs0]
    refine eq_of_initCoords_eq ?_ ?_
    · rw [map_smul, hvinit, hls0, smul_smul, ← mul_div_assoc, hin, div_self (hI0 z).ne', one_smul]
    · rw [PiLp.smul_apply, hvlast, hls0, smul_eq_mul, mul_comm, hlv]
  set ang : alignRegion k n → ℝ := fun z => 2 / Real.pi * Real.arccos (-(min (lam z) 0)) with hang
  have hπ := Real.pi_pos
  have hangb : ∀ z, 7 / 8 ≤ ang z ∧ ang z ≤ 1 := by
    intro z
    have h₁ : 0 ≤ -(min (lam z) 0) := neg_nonneg.2 (min_le_right _ _)
    have h₂ : -(min (lam z) 0) ≤ Real.sin (Real.pi / 16) :=
      neg_le.1 (le_min (hlam1 z) (neg_nonpos.2 sin_pi_div_sixteen_nonneg))
    have h₃ : Real.arccos (-(min (lam z) 0)) ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 h₁
    have h₄ : 7 * Real.pi / 16 ≤ Real.arccos (-(min (lam z) 0)) := by
      have h₅ : Real.arccos (Real.cos (7 * Real.pi / 16)) = 7 * Real.pi / 16 :=
        Real.arccos_cos (by positivity) (by linarith)
      rw [← h₅, ← sin_pi_div_sixteen_eq_cos]
      exact Real.arccos_le_arccos h₂
    have e : ang z = 2 * Real.arccos (-(min (lam z) 0)) / Real.pi := by
      rw [hang]
      ring
    rw [e, le_div_iff₀ hπ, div_le_one hπ]
    constructor <;> linarith
  set vm : alignRegion k n → EuclideanSpace ℝ (Fin k) := fun z =>
    (ang z / ‖initCoords (V z)‖) • initCoords (V z) with hvm
  have hvmn : ∀ z, ‖vm z‖ = ang z := fun z => by
    have h0 : 0 ≤ ang z := le_trans (by norm_num) (hangb z).1
    rw [hvm]
    dsimp only
    rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg h0, div_mul_cancel₀ _ (hI0 z).ne']
  have hangc : Continuous ang :=
    continuous_const.mul (Real.continuous_arccos.comp (hlc.min continuous_const).neg)
  have hvmc : Continuous vm :=
    (hangc.div (initCoords.continuous.comp hVc).norm fun z => (hI0 z).ne').smul
      (initCoords.continuous.comp hVc)
  set base : alignRegion k n → Target k n := fun z =>
    (discPoint (vm z), (z : Target (k + 1) n).2) with hbase
  have hbc : Continuous base :=
    (continuous_discPoint.comp hvmc).prodMk (continuous_snd.comp continuous_subtype_val)
  have hb1 : ∀ z, ((base z).1 : EuclideanSpace ℝ (Fin k)) = vm z := fun z =>
    discPoint_of_le ((hvmn z).trans_le (hangb z).2)
  set m : C(alignRegion k n, y.manifold) := ⟨fun z => g (base z), g.continuous.comp hbc⟩ with hm
  have hmap : ∀ z, y.map (m z) = base z := fun z =>
    hfg _ (by
      rw [hb1, hvmn]
      exact le_trans (by norm_num) (hangb z).1)
  have hρf : ∀ z, (ρ (1, z) : Target (k + 1) n) = f (m z) := by
    intro z
    rw [hfr, hmap]
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((discPoint (Rs (1, z) • vec (1, z)) : Disc (k + 1)) :
      EuclideanSpace ℝ (Fin (k + 1))) = (R (base z)).1
    have hls1 : ls (1, z) = min (lam z) 0 := by
      rw [hls]
      dsimp only
      rw [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
    have hRs1 : Rs (1, z) = 1 := by
      rw [hRs]
      dsimp only
      rw [Icc.coe_one, sub_self, zero_mul, zero_add]
    have h₁ : -1 ≤ -(min (lam z) 0) := le_trans (by norm_num) (neg_nonneg.2 (min_le_right _ _))
    have h₂ : -(min (lam z) 0) ≤ 1 :=
      (neg_le.1 (le_min (hlam1 z) (neg_nonpos.2 sin_pi_div_sixteen_nonneg))).trans
        (Real.sin_le_one _)
    have hangle : Real.pi / 2 * ang z = Real.arccos (-(min (lam z) 0)) := by
      rw [hang]
      dsimp only
      rw [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp, one_mul]
    rw [hρ1, hRs1, one_smul, lowerEmbed_fst, hb1, reflectedHemisphere_eq_hemiBall]
    refine eq_of_initCoords_eq ?_ ?_
    · rw [hvinit, initCoords_hemiBall, hls1]
      have h0 : 0 < ang z := lt_of_lt_of_le (by norm_num) (hangb z).1
      have hs : hemiSin (‖vm z‖ ^ 2) * ang z = Real.sqrt (1 - min (lam z) 0 ^ 2) := by
        rw [hvmn, hemiSin_sq_mul, hangle, Real.sin_arccos, neg_sq]
      change (Real.sqrt (1 - min (lam z) 0 ^ 2) / ‖initCoords (V z)‖) • initCoords (V z) =
        hemiSin (‖vm z‖ ^ 2) • (ang z / ‖initCoords (V z)‖) • initCoords (V z)
      rw [smul_smul, ← mul_div_assoc, hs]
    · rw [hvlast, hls1, hemiBall_last, hvmn, hemiCos_sq, hangle, Real.cos_arccos h₁ h₂]
      ring
  have hfY : ∀ q, 7 / 8 ≤ ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ → f q ∈ alignRegion k n := by
    intro q hq
    have h1 : ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := norm_coe_disc_le _
    have hn : ‖((f q).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := by
      rw [(hf q).1, norm_reflectedHemisphere]
    have hl : ((f q).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) =
        -Real.cos (Real.pi / 2 * ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖) := by
      rw [(hf q).1, reflectedHemisphere_eq_hemiBall, hemiBall_last, hemiCos_sq, neg_one_mul]
    have h7 : 7 * Real.pi / 16 ≤
        Real.pi / 2 * ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ := by nlinarith
    have h2 : Real.pi / 2 * ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ ≤ Real.pi / 2 :=
      mul_le_of_le_one_right (by positivity) h1
    have hc1 : Real.cos (Real.pi / 2 * ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖) ≤
        Real.sin (Real.pi / 16) := by
      rw [sin_pi_div_sixteen_eq_cos]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) h7
    have hc0 : 0 ≤ Real.cos (Real.pi / 2 * ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [show (0 : ℝ) ≤ Real.pi / 2 *
        ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ by positivity], h2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hn]
      norm_num
    · rw [hn, hl, mul_one]
      exact neg_le_neg hc1
    · rw [hn, hl, mul_one]
      have := sin_pi_div_sixteen_nonneg.trans sin_pi_div_sixteen_le_eight
      linarith
  have hgA : ∀ z ∈ alignRegion k n,
      7 / 8 ≤ ‖((y.map (g (Q z))).1 : EuclideanSpace ℝ (Fin k))‖ := by
    intro z hz
    have h₁ : ‖((Q z).1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by
      rw [hQ1]
      exact hχ1 _ (half_le_norm_initCoords hz)
    rw [hfg _ (by rw [h₁]; norm_num), h₁]
    norm_num
  refine ⟨g.comp Q, H, K, m, ρ, hρ0, hρf, fun z => ?_, hfY, hgA, hKn⟩
  rw [hmap, hb1, hvmn]
  exact (hangb z).1

end Novikov.WallSurgery.Tori
