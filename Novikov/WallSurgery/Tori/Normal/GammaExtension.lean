module

public import Novikov.WallSurgery.Tori.Normal.Double
public import Novikov.WallSurgery.Tori.Normal.Cells
public import Novikov.WallSurgery.Tori.Normal.Grass

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval Topology.Homotopy

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n : ℕ}

theorem norm_inv_max_smul_le (v : EuclideanSpace ℝ (Fin k)) {a : ℝ} (ha : 0 < max ‖v‖ a) :
    ‖(max ‖v‖ a)⁻¹ • v‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_le_one₀ ha]
  exact le_max_left _ _

def outerContraction (a : ℝ) (ha : 0 < a) (v : EuclideanSpace ℝ (Fin k)) : Disc k :=
  ⟨(max ‖v‖ a)⁻¹ • v, mem_closedBall_zero_iff.2
    (norm_inv_max_smul_le v (lt_max_of_lt_right ha))⟩

theorem norm_outerContraction {a : ℝ} (ha : 0 < a) {v : EuclideanSpace ℝ (Fin k)}
    (h : a ≤ ‖v‖) : ‖(outerContraction a ha v).1‖ = 1 := by
  change ‖(max ‖v‖ a)⁻¹ • v‖ = 1
  rw [max_eq_left h, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ha.trans_le h).ne']

def capRadius (w : Disc k) : ℝ := max ‖w.1‖ (3 / 4 * Real.sqrt (1 - ‖w.1‖ ^ 2))

theorem capRadius_pos (w : Disc k) : 0 < capRadius w := by
  rcases eq_or_lt_of_le (norm_nonneg w.1) with h | h
  · refine lt_max_of_lt_right ?_
    rw [← h]
    norm_num
  · exact lt_max_of_lt_left h

def radialCapMap (w : Disc k) : Disc k :=
  ⟨(capRadius w)⁻¹ • w.1, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (capRadius_pos w).le,
      inv_mul_le_one₀ (capRadius_pos w)]
    exact le_max_left _ _⟩

theorem continuous_capMap : Continuous (radialCapMap (k := k)) := by
  have h : Continuous fun w : Disc k => ‖w.1‖ := continuous_norm.comp continuous_subtype_val
  have hr : Continuous (capRadius (k := k)) :=
    h.max (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (h.pow 2))))
  exact Continuous.subtype_mk ((hr.inv₀ fun w => (capRadius_pos w).ne').smul
    continuous_subtype_val) _

theorem capMap_of_norm_eq_one (w : Disc k) (h : ‖w.1‖ = 1) : radialCapMap w = w := by
  have e : capRadius w = 1 := by
    unfold capRadius
    rw [h]
    norm_num
  exact Subtype.ext (by
    change (capRadius w)⁻¹ • w.1 = w.1
    rw [e, inv_one, one_smul])

def capSpherePoint (w : Disc k) : HandleSphere (k + 1) :=
  ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
    (fun i => 2 * Real.sqrt (1 - ‖w.1‖ ^ 2) * w.1 i) (1 - 2 * ‖w.1‖ ^ 2)), by
    have h1 : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    have h2 : 0 ≤ 1 - ‖w.1‖ ^ 2 := by nlinarith [norm_nonneg w.1]
    rw [mem_sphere_zero_iff_norm]
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
    rw [norm_sq_succ]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_pow]
    rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt h2]
    ring⟩

theorem capSpherePoint_castSucc (w : Disc k) (i : Fin k) :
    (capSpherePoint w).1 i.castSucc = 2 * Real.sqrt (1 - ‖w.1‖ ^ 2) * w.1 i := by
  unfold capSpherePoint
  rw [PiLp.toLp_apply, Fin.snoc_castSucc]

theorem capSpherePoint_last (w : Disc k) :
    (capSpherePoint w).1 (Fin.last k) = 1 - 2 * ‖w.1‖ ^ 2 := by
  unfold capSpherePoint
  rw [PiLp.toLp_apply, Fin.snoc_last]

theorem continuous_capSpherePoint : Continuous (capSpherePoint (k := k)) := by
  have h : Continuous fun w : Disc k => ‖w.1‖ := continuous_norm.comp continuous_subtype_val
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => ?_)) _
  induction j using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact continuous_const.sub (continuous_const.mul (h.pow 2))
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (h.pow 2)))).mul
      ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)

def upperCoord (s : HandleSphere (k + 1)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => s.1 i.castSucc / (1 + max (s.1 (Fin.last k)) 0)

theorem continuous_sphereLast :
    Continuous fun s : HandleSphere (k + 1) => s.1 (Fin.last k) :=
  (PiLp.continuous_apply 2 _ (Fin.last k)).comp continuous_subtype_val

theorem continuous_upperCoord : Continuous (upperCoord (k := k)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Continuous.div ((PiLp.continuous_apply 2 _ i.castSucc).comp continuous_subtype_val)
    (continuous_const.add (continuous_sphereLast.max continuous_const)) fun s => ?_
  have : (0 : ℝ) ≤ max (s.1 (Fin.last k)) 0 := le_max_right _ _
  positivity

theorem norm_sq_upperCoord (s : HandleSphere (k + 1)) (h : 0 ≤ s.1 (Fin.last k)) :
    ‖upperCoord s‖ ^ 2 = (1 - s.1 (Fin.last k)) / (1 + s.1 (Fin.last k)) := by
  have sum : ∑ i : Fin k, s.1 i.castSucc ^ 2 = 1 - s.1 (Fin.last k) ^ 2 := by
    have e := norm_sq_succ s.1
    rw [mem_sphere_zero_iff_norm.1 s.2, one_pow] at e
    linarith
  rw [EuclideanSpace.real_norm_sq_eq]
  have e (i : Fin k) : upperCoord s i ^ 2 =
      s.1 i.castSucc ^ 2 / (1 + s.1 (Fin.last k)) ^ 2 := by
    change (s.1 i.castSucc / (1 + max (s.1 (Fin.last k)) 0)) ^ 2 = _
    rw [max_eq_left h, div_pow]
  simp only [e]
  rw [← Finset.sum_div, sum]
  have : 1 + s.1 (Fin.last k) ≠ 0 := by positivity
  field_simp
  ring

theorem upperCoord_stereoSpherePoint (v : EuclideanSpace ℝ (Fin k)) (h : ‖v‖ ≤ 1) :
    upperCoord (stereoSpherePoint false v) = v := by
  have hl : 0 ≤ (stereoSpherePoint false v).1 (Fin.last k) := by
    change 0 ≤ stereoUp v (Fin.last k)
    rw [stereoUp_last]
    exact div_nonneg (by nlinarith [norm_nonneg v]) (by positivity)
  have e : stereoCoord false (stereoSphere false v) = v := stereoCoord_stereoSphere false v
  refine Eq.trans ?_ e
  refine PiLp.ext fun i => ?_
  change (stereoSpherePoint false v).1 i.castSucc /
      (1 + max ((stereoSpherePoint false v).1 (Fin.last k)) 0) =
    stereoSphere false v i.castSucc / (1 + 1 * stereoSphere false v (Fin.last k))
  rw [max_eq_left hl, one_mul]
  rfl

theorem outerContraction_upperCoord_capSpherePoint (w : Disc k)
    (h : 0 ≤ 1 - 2 * ‖w.1‖ ^ 2) :
    outerContraction (3 / 4) (by norm_num) (upperCoord (capSpherePoint w)) = radialCapMap w := by
  have h2 : 0 < 1 - ‖w.1‖ ^ 2 := by nlinarith [sq_nonneg ‖w.1‖]
  set q := Real.sqrt (1 - ‖w.1‖ ^ 2) with hq
  have q0 : 0 < q := Real.sqrt_pos.2 h2
  have qq : q ^ 2 = 1 - ‖w.1‖ ^ 2 := Real.sq_sqrt h2.le
  have eu : upperCoord (capSpherePoint w) = q⁻¹ • w.1 := by
    refine PiLp.ext fun i => ?_
    change (capSpherePoint w).1 i.castSucc /
      (1 + max ((capSpherePoint w).1 (Fin.last k)) 0) = q⁻¹ * w.1 i
    rw [capSpherePoint_castSucc, capSpherePoint_last, max_eq_left h, ← hq,
      show 1 + (1 - 2 * ‖w.1‖ ^ 2) = 2 * q ^ 2 by rw [qq]; ring]
    field_simp
  have en : ‖q⁻¹ • w.1‖ = q⁻¹ * ‖w.1‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg q0.le]
  have em : max ‖q⁻¹ • w.1‖ (3 / 4) = q⁻¹ * capRadius w := by
    rw [en, capRadius, ← hq, mul_max_of_nonneg _ _ (inv_nonneg.2 q0.le)]
    congr 1
    field_simp
  refine Subtype.ext ?_
  change (max ‖upperCoord (capSpherePoint w)‖ (3 / 4))⁻¹ • upperCoord (capSpherePoint w) =
    (capRadius w)⁻¹ • w.1
  rw [eu, em, smul_smul, mul_inv, inv_inv]
  congr 1
  field_simp

theorem exists_gammaExtension {k n m K : ℕ} (y : StructureRep k n)
    (P : C(y.manifold, NormalGrass m K)) (P₀ : NormalGrass m K)
    (hP₀ : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) < 1 / 2 → P (y.collar.toFun a) = P₀)
    (χ : Disc k ≃ₜ (Fin k → unitInterval))
    (hχ : ∀ u : Disc k, ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 ↔ χ u ∈ Cube.boundary (Fin k))
    (f : C(Torus n, Ω^ (Fin k) (NormalGrass m K) P₀))
    (F : C(y.manifold, NormalGrass m K)) (hF : ∀ x, F x = f (y.map x).2 (χ (y.map x).1))
    (H : ContinuousMap.HomotopicRel P F
      {x | ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ = 1}) :
    ∃ (Γ : C(SphereProduct k n, NormalGrass m K)) (G : C(y.manifold, NormalGrass m K))
      (Φ : C(Torus n × Torus k, NormalGrass m K))
      (κ : C(Torus n × Torus k, SphereProduct k n)),
      (∀ z ∈ outerSet k n, Γ z = P₀) ∧ (∀ x, G x = Γ (doubleMap (y.map x))) ∧
      ContinuousMap.HomotopicRel P G {x | 7 / 8 ≤ ‖discVec y x‖} ∧
      (∀ t u, Φ (t, cubeTorus k u) = f t u) ∧ ContinuousMap.Homotopic (Γ.comp κ) Φ := by
  classical
  let val (t : Torus n) (w : Disc k) : NormalGrass m K := f t (χ w)
  have cval {Z : Type} [TopologicalSpace Z] {t : Z → Torus n} {w : Z → Disc k}
      (ht : Continuous t) (hw : Continuous w) : Continuous fun z => val (t z) (w z) :=
    (continuous_subtype_val.comp (f.continuous.comp ht)).eval (χ.continuous.comp hw)
  have bval (t : Torus n) (w : Disc k) (h : ‖w.1‖ = 1) : val t w = P₀ :=
    (f t).2 _ ((hχ w).1 h)
  have q0 : (0 : ℝ) < 3 / 4 := by norm_num
  have cm {Z : Type} [TopologicalSpace Z] {v : Z → EuclideanSpace ℝ (Fin k)} {a : Z → ℝ}
      (hv : Continuous v) (ha : Continuous a) (pos : ∀ z, 0 < max ‖v z‖ (a z))
      (w : Z → Disc k) (hw : ∀ z, (w z).1 = (max ‖v z‖ (a z))⁻¹ • v z) : Continuous w := by
    refine IsInducing.subtypeVal.continuous_iff.2 ?_
    have e : Subtype.val ∘ w = fun z => (max ‖v z‖ (a z))⁻¹ • v z := funext hw
    rw [e]
    exact ((hv.norm.max ha).inv₀ fun z => (pos z).ne').smul hv
  have cup : Continuous fun s : HandleSphere (k + 1) =>
      outerContraction (3 / 4) q0 (upperCoord s) :=
    cm (a := fun _ => 3 / 4) continuous_upperCoord continuous_const
      (fun _ => lt_max_of_lt_right q0) _ fun _ => rfl
  have north (t : Torus n) (s : HandleSphere (k + 1)) (h : s.1 (Fin.last k) = 0) :
      val t (outerContraction (3 / 4) q0 (upperCoord s)) = P₀ := by
    have n2 : ‖upperCoord s‖ ^ 2 = 1 := by
      rw [norm_sq_upperCoord s h.ge, h]
      norm_num
    have n1 : ‖upperCoord s‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp n2
    exact bval _ _ (norm_outerContraction q0 (by rw [n1]; norm_num))
  let Γ : C(SphereProduct k n, NormalGrass m K) :=
    ⟨fun z => if 0 ≤ z.2.1 (Fin.last k) then
      val z.1 (outerContraction (3 / 4) q0 (upperCoord z.2)) else P₀,
      continuous_if_le continuous_const (continuous_sphereLast.comp continuous_snd)
        (cval continuous_fst (cup.comp continuous_snd)).continuousOn continuousOn_const
        fun z hz => north z.1 z.2 hz.symm⟩
  have Γout (z) (hz : z ∈ outerSet k n) : Γ z = P₀ := by
    have hz' : z.2.1 (Fin.last k) < 15 / 113 := hz
    change (if 0 ≤ z.2.1 (Fin.last k) then _ else P₀) = P₀
    split_ifs with h
    · have n2 := norm_sq_upperCoord z.2 h
      have big : (7 / 8 : ℝ) ^ 2 ≤ ‖upperCoord z.2‖ ^ 2 := by
        rw [n2, le_div_iff₀ (by linarith)]
        linarith
      have n78 : (7 / 8 : ℝ) ≤ ‖upperCoord z.2‖ :=
        (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1 big
      exact bval _ _ (norm_outerContraction q0 (le_trans (by norm_num) n78))
    · rfl
  let G : C(y.manifold, NormalGrass m K) :=
    Γ.comp ⟨fun x => doubleMap (y.map x), continuous_doubleMap.comp y.map.continuous⟩
  have Gval (x) : G x = val (y.map x).2 (outerContraction (3 / 4) q0 (discVec y x)) := by
    have hl : 0 ≤ (stereoSpherePoint false (y.map x).1.1).1 (Fin.last k) := by
      change 0 ≤ stereoUp (discVec y x) (Fin.last k)
      rw [stereoUp_last]
      exact div_nonneg (by nlinarith [norm_nonneg (discVec y x), norm_discVec_le y x])
        (by positivity)
    change (if 0 ≤ (stereoSpherePoint false (y.map x).1.1).1 (Fin.last k) then
      val (y.map x).2 (outerContraction (3 / 4) q0
        (upperCoord (stereoSpherePoint false (y.map x).1.1))) else P₀) = _
    rw [ite_eq_left hl, upperCoord_stereoSpherePoint (y.map x).1.1 (norm_discVec_le y x)]
    rfl
  have Gfar (x) (h : 3 / 4 ≤ ‖discVec y x‖) : G x = P₀ := by
    rw [Gval]
    exact bval _ _ (norm_outerContraction q0 h)
  have FG : ContinuousMap.HomotopicRel F G {x | ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ = 1} := by
    have pos (p : I × y.manifold) : 0 < max ‖discVec y p.2‖ (1 - (p.1 : ℝ) / 4) := by
      refine lt_max_of_lt_right ?_
      linarith [p.1.2.2]
    let w (p : I × y.manifold) : Disc k := ⟨(max ‖discVec y p.2‖ (1 - (p.1 : ℝ) / 4))⁻¹ •
      discVec y p.2, mem_closedBall_zero_iff.2 (norm_inv_max_smul_le _ (pos p))⟩
    have cw : Continuous w :=
      cm (v := fun p : I × y.manifold => discVec y p.2) (a := fun p => 1 - (p.1 : ℝ) / 4)
        ((continuous_discVec y).comp continuous_snd)
        (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const _))
        pos w fun _ => rfl
    have ct : Continuous fun p : I × y.manifold => (y.map p.2).2 :=
      continuous_snd.comp (y.map.continuous.comp continuous_snd)
    have w0 (x) : w (0, x) = (y.map x).1 := by
      refine Subtype.ext ?_
      change (max ‖discVec y x‖ (1 - ((0 : I) : ℝ) / 4))⁻¹ • discVec y x = discVec y x
      rw [Set.Icc.coe_zero, zero_div, sub_zero, max_eq_right (norm_discVec_le y x), inv_one,
        one_smul]
    have w1 (x) : w (1, x) = outerContraction (3 / 4) q0 (discVec y x) := by
      refine Subtype.ext ?_
      change (max ‖discVec y x‖ (1 - ((1 : I) : ℝ) / 4))⁻¹ • discVec y x =
        (max ‖discVec y x‖ (3 / 4))⁻¹ • discVec y x
      rw [Set.Icc.coe_one, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
    refine ⟨⟨⟨⟨fun p => val (y.map p.2).2 (w p), cval ct cw⟩, fun x => ?_, fun x => ?_⟩,
      fun τ x hx => ?_⟩⟩
    · change val (y.map x).2 (w (0, x)) = F x
      rw [w0, hF]
    · change val (y.map x).2 (w (1, x)) = G x
      rw [w1, Gval]
    · have h1 : ‖discVec y x‖ = 1 := hx
      have e : w (τ, x) = (y.map x).1 := by
        refine Subtype.ext ?_
        change (max ‖discVec y x‖ (1 - (τ : ℝ) / 4))⁻¹ • discVec y x = discVec y x
        rw [h1, max_eq_left (by linarith [τ.2.1]), inv_one, one_smul]
      change val (y.map x).2 (w (τ, x)) = F x
      rw [e, hF]
  have PG := H.trans FG
  let ρ (s : unitInterval) : unitInterval :=
    ⟨max 0 (min (s : ℝ) (2 * s - 1 / 2)), le_max_left _ _,
      max_le zero_le_one ((min_le_left _ _).trans s.2.2)⟩
  have ρle (s : unitInterval) : (ρ s : ℝ) ≤ s := max_le s.2.1 (min_le_left _ _)
  have cρ : Continuous ρ :=
    Continuous.subtype_mk (continuous_const.max (continuous_subtype_val.min
      ((continuous_const.mul continuous_subtype_val).sub continuous_const))) _
  let md (a : collarDomain k n ⊤) : collarDomain k n ⊤ :=
    ⟨(a.1.1, a.1.2.1, ρ a.1.2.2), a.2.1, (ρle _).trans_lt a.2.2⟩
  have cmd : Continuous md :=
    Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (cρ.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) _
  have nc (a : collarDomain k n ⊤) :
      ‖discVec y (y.collar.toFun a)‖ = 1 - (a.1.2.2 : ℝ) / 2 := by
    unfold discVec
    rw [y.collar.map_toFun, norm_collarPoint]
  have nhalf (a : collarDomain k n ⊤) : 1 / 2 < ‖discVec y (y.collar.toFun a)‖ := by
    rw [nc]
    have : (a.1.2.2 : ℝ) < 1 := a.2.2
    linarith
  have mdwd (a b : collarDomain k n ⊤) (h : y.collar.toFun a = y.collar.toFun b) :
      y.collar.toFun (md a) = y.collar.toFun (md b) := by
    obtain ⟨h1, h2, h3⟩ := (y.collar.eq_iff a b).1 h
    exact (y.collar.eq_iff _ _).2 ⟨h1, h2, congrArg ρ h3⟩
  let push (x : y.manifold) : y.manifold :=
    if h : 1 / 2 < ‖discVec y x‖ then
      y.collar.toFun (md (Classical.choose (exists_collar_eq y (q := x) h)))
    else x
  have pc (a : collarDomain k n ⊤) : push (y.collar.toFun a) = y.collar.toFun (md a) := by
    have e : push (y.collar.toFun a) = y.collar.toFun (md (Classical.choose
        (exists_collar_eq y (q := y.collar.toFun a) (nhalf a)))) := dite_eq_left (nhalf a)
    rw [e]
    exact mdwd _ _ (Classical.choose_spec (exists_collar_eq y (q := y.collar.toFun a) (nhalf a)))
  have pid (x) (h : ‖discVec y x‖ ≤ 3 / 4) : push x = x := by
    by_cases hx : 1 / 2 < ‖discVec y x‖
    · obtain ⟨a, rfl⟩ := exists_collar_eq y (q := x) hx
      rw [pc]
      rw [nc] at h
      have hs : (1 / 2 : ℝ) ≤ a.1.2.2 := by linarith
      have e : ρ a.1.2.2 = a.1.2.2 := by
        refine Subtype.ext ?_
        change max 0 (min (a.1.2.2 : ℝ) (2 * a.1.2.2 - 1 / 2)) = a.1.2.2
        rw [min_eq_left (by linarith), max_eq_right a.1.2.2.2.1]
      exact congrArg y.collar.toFun (Subtype.ext (Prod.ext rfl (Prod.ext rfl e)))
    · exact dite_eq_right hx
  have far (x) (h : 3 / 4 < ‖discVec y x‖) : ∃ a : collarDomain k n ⊤,
      y.collar.toFun a = x ∧ (a.1.2.2 : ℝ) < 1 / 2 := by
    obtain ⟨a, rfl⟩ := exists_collar_eq y (q := x) (lt_trans (by norm_num) h)
    rw [nc] at h
    exact ⟨a, rfl, by linarith⟩
  have Ppush (x) : P (push x) = P x := by
    by_cases h : ‖discVec y x‖ ≤ 3 / 4
    · rw [pid x h]
    · obtain ⟨a, rfl, ha⟩ := far x (not_le.1 h)
      rw [pc, hP₀ a ha, hP₀ (md a) ((ρle _).trans_lt ha)]
  have Gpush (x) : G (push x) = G x := by
    by_cases h : ‖discVec y x‖ ≤ 3 / 4
    · rw [pid x h]
    · obtain ⟨a, rfl, ha⟩ := far x (not_le.1 h)
      rw [pc, Gfar _ (not_le.1 h).le, Gfar]
      rw [nc]
      have : ((md a).1.2.2 : ℝ) < 1 / 2 := (ρle _).trans_lt ha
      linarith
  have cpush : Continuous push := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases h : ‖discVec y x‖ < 3 / 4
    · refine continuousAt_id.congr ?_
      filter_upwards [(isOpen_lt (continuous_discVec y).norm continuous_const).mem_nhds h]
        with x' hx'
      exact (pid x' (le_of_lt hx')).symm
    · obtain ⟨c, g, -, hg, hr⟩ := exists_eventually_collar y x
        (lt_of_lt_of_le (by norm_num) (not_lt.1 h))
      have cc : Continuous y.collar.toFun := y.collar.isLocalDiffeomorph.contMDiff.continuous
      refine ((cc.comp cmd).continuousAt.comp hg.continuousAt).congr ?_
      filter_upwards [hr] with x' hx'
      change y.collar.toFun (md (g x')) = push x'
      rw [← pc, hx']
  have PGrel : ContinuousMap.HomotopicRel P G {x | 7 / 8 ≤ ‖discVec y x‖} := by
    obtain ⟨C⟩ := PG
    refine ⟨⟨⟨⟨fun p => C (p.1, push p.2),
      C.continuous.comp (continuous_fst.prodMk (cpush.comp continuous_snd))⟩,
      fun x => ?_, fun x => ?_⟩, fun τ x hx => ?_⟩⟩
    · exact (C.apply_zero _).trans (Ppush x)
    · exact (C.apply_one _).trans (Gpush x)
    · have hx' : 7 / 8 ≤ ‖discVec y x‖ := hx
      have h1 : ‖discVec y (push x)‖ = 1 := by
        obtain ⟨a, rfl, -⟩ := far x (lt_of_lt_of_le (by norm_num) hx')
        rw [nc] at hx'
        have e : ((md a).1.2.2 : ℝ) = 0 := by
          change max 0 (min (a.1.2.2 : ℝ) (2 * a.1.2.2 - 1 / 2)) = 0
          exact max_eq_left ((min_le_right _ _).trans (by linarith))
        rw [pc, nc, e]
        norm_num
      exact (C.eq_fst τ (x := push x) h1).trans (Ppush x)
  obtain ⟨Φ, hΦ, -⟩ := exists_torus_descent (Y := Torus n) (X := NormalGrass m K) (s := k)
    (x := P₀) ⟨fun p => f p.1 p.2,
      (continuous_subtype_val.comp (f.continuous.comp continuous_fst)).eval continuous_snd⟩
    fun t u hu => (f t).2 u hu
  have north1 (u : Fin k → I) (hu : u ∈ Cube.boundary (Fin k)) : ‖(χ.symm u).1‖ = 1 :=
    (hχ _).2 (by rwa [χ.apply_symm_apply])
  let south : HandleSphere (k + 1) :=
    ⟨-EuclideanSpace.single (Fin.last k) 1, by simp⟩
  have capb (w : Disc k) (h : ‖w.1‖ = 1) : capSpherePoint w = south := by
    refine Subtype.ext (PiLp.ext fun j => ?_)
    induction j using Fin.lastCases with
    | last =>
      rw [capSpherePoint_last, h]
      change (1 : ℝ) - 2 * 1 ^ 2 = -(EuclideanSpace.single (Fin.last k) (1 : ℝ)) (Fin.last k)
      simp
      norm_num
    | cast i =>
      rw [capSpherePoint_castSucc, h]
      change 2 * Real.sqrt (1 - 1 ^ 2) * w.1 i =
        -(EuclideanSpace.single (Fin.last k) (1 : ℝ)) i.castSucc
      simp [Fin.castSucc_ne_last]
  obtain ⟨c, hc, -⟩ := exists_torus_descent (Y := PUnit.{1}) (X := HandleSphere (k + 1)) (s := k)
    (x := south) ⟨fun p => capSpherePoint (χ.symm p.2),
      continuous_capSpherePoint.comp (χ.symm.continuous.comp continuous_snd)⟩
    fun _ u hu => capb _ (north1 u hu)
  let κ : C(Torus n × Torus k, SphereProduct k n) :=
    ⟨fun p => (p.1, c (PUnit.unit, p.2)),
      continuous_fst.prodMk (c.continuous.comp (continuous_const.prodMk continuous_snd))⟩
  have Γcap (t : Torus n) (w : Disc k) : Γ (t, capSpherePoint w) = val t (radialCapMap w) := by
    change (if 0 ≤ (capSpherePoint w).1 (Fin.last k) then
      val t (outerContraction (3 / 4) q0 (upperCoord (capSpherePoint w))) else P₀) = _
    rw [capSpherePoint_last]
    split_ifs with h
    · rw [outerContraction_upperCoord_capSpherePoint w h]
    · refine (bval _ _ ?_).symm
      have h1 : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
      have hr : 1 / 2 < ‖w.1‖ ^ 2 := by linarith [not_le.1 h]
      have pos : 0 < ‖w.1‖ := by nlinarith [norm_nonneg w.1]
      have hs : Real.sqrt (1 - ‖w.1‖ ^ 2) ≤ ‖w.1‖ :=
        (Real.sqrt_le_left pos.le).2 (by linarith)
      have e : capRadius w = ‖w.1‖ := by
        refine max_eq_left ?_
        linarith [Real.sqrt_nonneg (1 - ‖w.1‖ ^ 2)]
      change ‖(capRadius w)⁻¹ • w.1‖ = 1
      rw [e, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ pos.ne']
  have blend (τ : I) (w : Disc k) :
      (1 - (τ : ℝ)) • (radialCapMap w).1 + (τ : ℝ) • w.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 :=
    convex_closedBall _ _ (radialCapMap w).2 w.2 (sub_nonneg.2 τ.2.2) τ.2.1 (sub_add_cancel _ _)
  let β (p : (I × Torus n) × (Fin k → I)) : Disc k := ⟨_, blend p.1.1 (χ.symm p.2)⟩
  have cβ : Continuous β := by
    have h1 : Continuous fun p : (I × Torus n) × (Fin k → I) => χ.symm p.2 :=
      χ.symm.continuous.comp continuous_snd
    have h2 : Continuous fun p : (I × Torus n) × (Fin k → I) => (p.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    exact Continuous.subtype_mk (((continuous_const.sub h2).smul
      (continuous_subtype_val.comp (continuous_capMap.comp h1))).add
      (h2.smul (continuous_subtype_val.comp h1))) _
  obtain ⟨E, hE, -⟩ := exists_torus_descent (Y := I × Torus n) (X := NormalGrass m K) (s := k)
    (x := P₀) ⟨fun p => val p.1.2 (β p), cval (continuous_snd.comp continuous_fst) cβ⟩
    fun p u hu => by
      refine bval _ _ ?_
      have h1 := north1 u hu
      have e : β (p, u) = χ.symm u := by
        refine Subtype.ext ?_
        change (1 - (p.1 : ℝ)) • (radialCapMap (χ.symm u)).1 + (p.1 : ℝ) • (χ.symm u).1 = _
        rw [capMap_of_norm_eq_one _ h1, ← add_smul, sub_add_cancel, one_smul]
      rw [e]
      exact h1
  refine ⟨Γ, G, Φ, κ, Γout, fun _ => rfl, PGrel, fun t u => hΦ t u, ⟨⟨⟨fun p => E ((p.1, p.2.1), p.2.2),
    E.continuous.comp ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))⟩, fun p => ?_, fun p => ?_⟩⟩⟩
  · obtain ⟨t, z⟩ := p
    obtain ⟨u, rfl⟩ := cubeTorus_surjective k z
    change E ((0, t), cubeTorus k u) = Γ (t, c (PUnit.unit, cubeTorus k u))
    rw [hE, hc]
    change val t (β ((0, t), u)) = Γ (t, capSpherePoint (χ.symm u))
    rw [Γcap]
    refine congrArg (val t) (Subtype.ext ?_)
    change (1 - ((0 : I) : ℝ)) • (radialCapMap (χ.symm u)).1 + ((0 : I) : ℝ) • (χ.symm u).1 = _
    simp
  · obtain ⟨t, z⟩ := p
    obtain ⟨u, rfl⟩ := cubeTorus_surjective k z
    change E ((1, t), cubeTorus k u) = Φ (t, cubeTorus k u)
    rw [hE, hΦ]
    change val t (β ((1, t), u)) = f t u
    have e : β ((1, t), u) = χ.symm u := by
      refine Subtype.ext ?_
      change (1 - ((1 : I) : ℝ)) • (radialCapMap (χ.symm u)).1 + ((1 : I) : ℝ) • (χ.symm u).1 = _
      simp
    rw [e]
    change f t (χ (χ.symm u)) = f t u
    rw [χ.apply_symm_apply]

end Novikov.WallSurgery.Tori
