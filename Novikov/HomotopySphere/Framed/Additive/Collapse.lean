module

public import Novikov.HomotopySphere.Framed.Orientation
public import Novikov.HomotopySphere.Framed.SumLemma.Main

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel)
open Framed Framed.SumLemma

variable {n : ℕ}

def chartDisc {X : Type*} [TopologicalSpace X] (φ : OpenPartialHomeomorph X (Fin n → ℝ))
    (u : Fin n → ℝ) (R : ℝ) : Set X :=
  φ.symm '' {w | radialWeight (R⁻¹ • (w - u)) ≤ 1}

theorem isCompact_weightBall (u : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    IsCompact {w : Fin n → ℝ | radialWeight (R⁻¹ • (w - u)) ≤ 1} := by
  refine (isCompact_closedBall u R).of_isClosed_subset
    (isClosed_le (continuous_radialWeight.comp
      ((continuous_id.sub continuous_const).const_smul R⁻¹)) continuous_const) fun w hw => ?_
  rw [mem_closedBall, dist_eq_norm]
  by_contra h
  have h1 : 1 < ‖R⁻¹ • (w - u)‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, lt_inv_mul_iff₀ hR, mul_one]
    exact not_le.mp h
  have h2 : ∀ v : Fin n → ℝ, radialWeight v ≤ 1 → ‖v‖ ≤ 1 := fun v hv => by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have h3 : v i ^ 2 ≤ radialWeight v :=
      Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (by rw [one_pow]; exact h3.trans hv) zero_le_one
  exact (h2 _ hw).not_gt h1

theorem isCompact_chartDisc {X : Type*} [TopologicalSpace X]
    (φ : OpenPartialHomeomorph X (Fin n → ℝ)) (u : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    (h : {w | radialWeight (R⁻¹ • (w - u)) ≤ 1} ⊆ φ.target) : IsCompact (chartDisc φ u R) :=
  (isCompact_weightBall u hR).image_of_continuousOn (φ.continuousOn_symm.mono h)

open Classical in
def discCollapse {X : Type*} [TopologicalSpace X] (φ : OpenPartialHomeomorph X (Fin n → ℝ))
    (u : Fin n → ℝ) (R : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : X) : Target n :=
  if x ∈ chartDisc φ u R then radial (f (φ x)) else OnePoint.infty

theorem continuous_discFamily {X T : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace T]
    (φ : OpenPartialHomeomorph X (Fin n → ℝ)) (u : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    (h : {w | radialWeight (R⁻¹ • (w - u)) ≤ 1} ⊆ φ.target) (G : T × (Fin n → ℝ) → (Fin n → ℝ))
    (hG : ContinuousOn G (univ ×ˢ {w | radialWeight (R⁻¹ • (w - u)) ≤ 1}))
    (hb : ∀ t w, radialWeight (R⁻¹ • (w - u)) = 1 → 1 ≤ radialWeight (G (t, w))) :
    Continuous fun p : T × X => discCollapse φ u R (fun w => G (p.1, w)) p.2 := by
  classical
  have hK := isCompact_chartDisc φ u hR h
  have hmem : ∀ x ∈ chartDisc φ u R, x ∈ φ.source ∧ radialWeight (R⁻¹ • (φ x - u)) ≤ 1 := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨φ.map_target (h hw), ?_⟩
    rw [φ.right_inv (h hw)]
    exact hw
  have hc : ContinuousOn (fun p : T × X => G (p.1, φ p.2)) (univ ×ˢ chartDisc φ u R) := by
    refine hG.comp (continuousOn_fst.prodMk (φ.continuousOn.comp continuousOn_snd
      fun p hp => (hmem _ hp.2).1)) fun p hp => ⟨mem_univ _, (hmem _ hp.2).2⟩
  have key := Datum.continuous_clamp (k := n) (X := T × X) (K := univ ×ˢ chartDisc φ u R)
    (isClosed_univ.prod hK.isClosed) hc fun p hp hi => by
      obtain ⟨hs, hw⟩ := hmem _ hp.2
      refine hb p.1 _ (le_antisymm hw (le_of_not_gt fun hlt => hi ?_))
      rw [interior_prod_eq, interior_univ]
      refine ⟨mem_univ _, ?_⟩
      have ho : IsOpen (φ.source ∩ φ ⁻¹' {w | radialWeight (R⁻¹ • (w - u)) < 1}) :=
        φ.isOpen_inter_preimage (isOpen_lt (continuous_radialWeight.comp
          ((continuous_id.sub continuous_const).const_smul R⁻¹)) continuous_const)
      refine interior_maximal ?_ ho ⟨hs, hlt⟩
      intro y hy
      exact ⟨φ y, show radialWeight (R⁻¹ • (φ y - u)) ≤ 1 from le_of_lt hy.2, φ.left_inv hy.1⟩
  refine key.congr fun p => ?_
  simp [discCollapse, mem_prod]

theorem continuous_discCollapse {X : Type*} [TopologicalSpace X] [T2Space X]
    (φ : OpenPartialHomeomorph X (Fin n → ℝ)) (u : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    (h : {w | radialWeight (R⁻¹ • (w - u)) ≤ 1} ⊆ φ.target) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hf : ContinuousOn f {w | radialWeight (R⁻¹ • (w - u)) ≤ 1})
    (hb : ∀ w, radialWeight (R⁻¹ • (w - u)) = 1 → 1 ≤ radialWeight (f w)) :
    Continuous (discCollapse φ u R f) := by
  have key := continuous_discFamily (T := Unit) φ u hR h (fun p => f p.2)
    (hf.comp continuousOn_snd fun p hp => hp.2) fun _ w hw => hb w hw
  exact key.comp (Continuous.prodMk (continuous_const (y := ())) continuous_id)

def discMap {X : Type*} [TopologicalSpace X] [T2Space X]
    (φ : OpenPartialHomeomorph X (Fin n → ℝ)) (u : Fin n → ℝ) (R : ℝ) (hR : 0 < R)
    (h : {w | radialWeight (R⁻¹ • (w - u)) ≤ 1} ⊆ φ.target) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hf : ContinuousOn f {w | radialWeight (R⁻¹ • (w - u)) ≤ 1})
    (hb : ∀ w, radialWeight (R⁻¹ • (w - u)) = 1 → 1 ≤ radialWeight (f w)) : C(X, Target n) :=
  ⟨discCollapse φ u R f, continuous_discCollapse φ u hR h f hf hb⟩

theorem homotopic_discMap {X : Type*} [TopologicalSpace X] [T2Space X]
    (φ : OpenPartialHomeomorph X (Fin n → ℝ)) (u : Fin n → ℝ) (R : ℝ) (hR : 0 < R)
    (h : {w | radialWeight (R⁻¹ • (w - u)) ≤ 1} ⊆ φ.target)
    (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (hG : ContinuousOn G (univ ×ˢ {w | radialWeight (R⁻¹ • (w - u)) ≤ 1}))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, radialWeight (R⁻¹ • (w - u)) = 1 → 1 ≤ radialWeight (G (t, w)))
    (f₀ f₁ : (Fin n → ℝ) → (Fin n → ℝ)) (e₀ : ∀ w, f₀ w = G (0, w)) (e₁ : ∀ w, f₁ w = G (1, w))
    (hf₀ hf₁ hb₀ hb₁) :
    (discMap φ u R hR h f₀ hf₀ hb₀).Homotopic (discMap φ u R hR h f₁ hf₁ hb₁) := by
  have key := continuous_discFamily (T := I) φ u hR h (fun p => G ((p.1 : ℝ), p.2))
    (hG.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp => ⟨mem_univ _, hp.2⟩) fun t w hw => hb t t.2 w hw
  refine ⟨⟨⟨_, key⟩, fun x => ?_, fun x => ?_⟩⟩
  · change discCollapse φ u R (fun w => G (((0 : I) : ℝ), w)) x = discCollapse φ u R f₀ x
    rw [show (fun w => G (((0 : I) : ℝ), w)) = f₀ from funext fun w => (e₀ w).symm]
  · change discCollapse φ u R (fun w => G (((1 : I) : ℝ), w)) x = discCollapse φ u R f₁ x
    rw [show (fun w => G (((1 : I) : ℝ), w)) = f₁ from funext fun w => (e₁ w).symm]

structure Disc (X : Type*) [TopologicalSpace X] (n : ℕ) where
  chart : OpenPartialHomeomorph X (Fin n → ℝ)
  center : X
  radius : ℝ
  radius_pos : 0 < radius
  center_mem : center ∈ chart.source
  subset : {w | radialWeight (radius⁻¹ • (w - chart center)) ≤ 1} ⊆ chart.target

namespace Disc

variable {X : Type*} [TopologicalSpace X] [T2Space X] (D : Disc X n)

def coordinate (w : Fin n → ℝ) : Fin n → ℝ := D.radius⁻¹ • (w - D.chart D.center)

omit [T2Space X] in
theorem continuous_coordinate : Continuous D.coordinate := by
  unfold coordinate
  fun_prop

def collapse : C(X, Target n) :=
  discMap D.chart (D.chart D.center) D.radius D.radius_pos D.subset D.coordinate
    D.continuous_coordinate.continuousOn fun _ hw => hw.ge

def interior : Set X := {x | x ∈ D.chart.source ∧ radialWeight (D.coordinate (D.chart x)) < 1}

omit [T2Space X] in
theorem isOpen_interior : IsOpen D.interior :=
  D.chart.isOpen_inter_preimage
    (isOpen_lt (continuous_radialWeight.comp D.continuous_coordinate) continuous_const)

theorem collapse_of_mem {x : X} (hx : x ∈ D.chart.source) :
    D.collapse x = radial (D.coordinate (D.chart x)) := by
  classical
  change discCollapse D.chart _ D.radius D.coordinate x = _
  unfold discCollapse
  split_ifs with h
  · rfl
  refine (radial_of_le (le_of_not_gt fun c => h ?_)).symm
  exact ⟨D.chart x, c.le, D.chart.left_inv hx⟩

theorem collapse_of_notMem {x : X} (hx : x ∉ D.interior) : D.collapse x = OnePoint.infty := by
  classical
  by_cases h : x ∈ D.chart.source
  · rw [D.collapse_of_mem h]
    exact radial_of_le (not_lt.mp fun c => hx ⟨h, c⟩)
  change discCollapse D.chart _ D.radius D.coordinate x = _
  refine ite_eq_right ?_
  rintro ⟨w, hw, rfl⟩
  exact h (D.chart.map_target (D.subset hw))

end Disc

theorem discCollapse_coordinate {X : Type*} [TopologicalSpace X] [T2Space X] (D : Disc X n)
    (u : Fin n → ℝ) (R : ℝ) (h : {w | radialWeight (R⁻¹ • (w - u)) ≤ 1} ⊆ D.chart.target)
    (hsub : ∀ w, radialWeight (D.coordinate w) < 1 → radialWeight (R⁻¹ • (w - u)) ≤ 1) (x : X) :
    discCollapse D.chart u R D.coordinate x = D.collapse x := by
  classical
  unfold discCollapse
  split_ifs with hx
  · obtain ⟨w, hw, rfl⟩ := hx
    rw [D.collapse_of_mem (D.chart.map_target (h hw)), D.chart.right_inv (h hw)]
  by_cases hs : x ∈ D.chart.source
  · rw [D.collapse_of_mem hs]
    refine (radial_of_le (le_of_not_gt fun c => hx ?_)).symm
    exact ⟨D.chart x, hsub _ c, D.chart.left_inv hs⟩
  exact (D.collapse_of_notMem fun c => hs c.1).symm

def euclideanNorm (v : Fin n → ℝ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖

theorem radialWeight_eq_sq (v : Fin n → ℝ) : radialWeight v = euclideanNorm v ^ 2 := by
  rw [euclideanNorm, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

theorem euclideanNorm_nonneg (v : Fin n → ℝ) : 0 ≤ euclideanNorm v := norm_nonneg _

theorem euclideanNorm_smul (c : ℝ) (v : Fin n → ℝ) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  rw [euclideanNorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  rfl

theorem euclideanNorm_add_le (a b : Fin n → ℝ) :
    euclideanNorm (a + b) ≤ euclideanNorm a + euclideanNorm b := norm_add_le _ _

theorem euclideanNorm_eq_zero {v : Fin n → ℝ} : euclideanNorm v = 0 ↔ v = 0 := by
  rw [euclideanNorm, norm_eq_zero, WithLp.toLp_eq_zero]

theorem continuous_euclideanNorm : Continuous (euclideanNorm (n := n)) :=
  continuous_norm.comp (PiLp.continuous_toLp 2 _)

theorem weight_le_one_iff {r : ℝ} (hr : 0 < r) (v : Fin n → ℝ) :
    radialWeight (r⁻¹ • v) ≤ 1 ↔ euclideanNorm v ≤ r := by
  rw [radialWeight_eq_sq, euclideanNorm_smul, abs_of_pos (inv_pos.mpr hr),
    sq_le_one_iff₀ (mul_nonneg (inv_nonneg.mpr hr.le) (euclideanNorm_nonneg _)),
    inv_mul_le_iff₀ hr, mul_one]

theorem weight_lt_one_iff {r : ℝ} (hr : 0 < r) (v : Fin n → ℝ) :
    radialWeight (r⁻¹ • v) < 1 ↔ euclideanNorm v < r := by
  rw [radialWeight_eq_sq, euclideanNorm_smul, abs_of_pos (inv_pos.mpr hr),
    sq_lt_one_iff₀ (mul_nonneg (inv_nonneg.mpr hr.le) (euclideanNorm_nonneg _)),
    inv_mul_lt_iff₀ hr, mul_one]

theorem one_le_weight_iff {r : ℝ} (hr : 0 < r) (v : Fin n → ℝ) :
    1 ≤ radialWeight (r⁻¹ • v) ↔ r ≤ euclideanNorm v := by
  rw [← not_lt, weight_lt_one_iff hr, not_lt]

theorem weight_eq_one_iff {r : ℝ} (hr : 0 < r) (v : Fin n → ℝ) :
    radialWeight (r⁻¹ • v) = 1 ↔ euclideanNorm v = r := by
  rw [le_antisymm_iff, weight_le_one_iff hr, one_le_weight_iff hr, ← le_antisymm_iff]

namespace Disc

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
theorem mem_target_of_norm_le (D : Disc X n) {w : Fin n → ℝ}
    (h : euclideanNorm (w - D.chart D.center) ≤ D.radius) : w ∈ D.chart.target :=
  D.subset ((weight_le_one_iff D.radius_pos _).mpr h)

def shrink (D : Disc X n) (s : ℝ) (hs : 0 < s) (h : s ≤ D.radius) : Disc X n where
  chart := D.chart
  center := D.center
  radius := s
  radius_pos := hs
  center_mem := D.center_mem
  subset _ hw := D.mem_target_of_norm_le (((weight_le_one_iff hs _).mp hw).trans h)

def recenter (D : Disc X n) (q : X) (hq : q ∈ D.chart.source) (s : ℝ) (hs : 0 < s)
    (h : euclideanNorm (D.chart q - D.chart D.center) + s ≤ D.radius) : Disc X n where
  chart := D.chart
  center := q
  radius := s
  radius_pos := hs
  center_mem := hq
  subset w hw := by
    refine D.mem_target_of_norm_le ?_
    have h1 := (weight_le_one_iff hs _).mp hw
    have e : w - D.chart D.center = (w - D.chart q) + (D.chart q - D.chart D.center) := by abel
    rw [e]
    exact (euclideanNorm_add_le _ _).trans (by linarith)

theorem homotopic_of_family (D : Disc X n) (E E' : C(X, Target n))
    (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (hG : ContinuousOn G (univ ×ˢ {w | radialWeight (D.radius⁻¹ • (w - D.chart D.center)) ≤ 1}))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, euclideanNorm (w - D.chart D.center) = D.radius →
      1 ≤ radialWeight (G (t, w)))
    (h₀ : ∀ x, E x = discCollapse D.chart (D.chart D.center) D.radius (fun w => G (0, w)) x)
    (h₁ : ∀ x, E' x = discCollapse D.chart (D.chart D.center) D.radius (fun w => G (1, w)) x) :
    E.Homotopic E' := by
  have hc : ∀ t : ℝ, ContinuousOn (fun w => G (t, w))
      {w | radialWeight (D.radius⁻¹ • (w - D.chart D.center)) ≤ 1} := fun t =>
    hG.comp (continuousOn_const.prodMk continuousOn_id) fun w hw => ⟨mem_univ _, hw⟩
  have hb' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w,
      radialWeight (D.radius⁻¹ • (w - D.chart D.center)) = 1 → 1 ≤ radialWeight (G (t, w)) :=
    fun t ht w hw => hb t ht w ((weight_eq_one_iff D.radius_pos _).mp hw)
  have key := homotopic_discMap D.chart (D.chart D.center) D.radius D.radius_pos D.subset G hG hb'
    (fun w => G (0, w)) (fun w => G (1, w)) (fun _ => rfl) (fun _ => rfl) (hc 0) (hc 1)
    (hb' 0 (by simp)) (hb' 1 (by simp))
  have e₀ : E = discMap D.chart (D.chart D.center) D.radius D.radius_pos D.subset
      (fun w => G (0, w)) (hc 0) (hb' 0 (by simp)) := ContinuousMap.ext h₀
  have e₁ : E' = discMap D.chart (D.chart D.center) D.radius D.radius_pos D.subset
      (fun w => G (1, w)) (hc 1) (hb' 1 (by simp)) := ContinuousMap.ext h₁
  rw [e₀, e₁]
  exact key

theorem collapse_eq_discCollapse (D : Disc X n) (s : ℝ) (hs : 0 < s) (h : s ≤ D.radius) (x : X) :
    (D.shrink s hs h).collapse x =
      discCollapse D.chart (D.chart D.center) D.radius (D.shrink s hs h).coordinate x := by
  refine (discCollapse_coordinate (D.shrink s hs h) (D.chart D.center) D.radius D.subset
    (fun w hw => ?_) x).symm
  refine (weight_le_one_iff D.radius_pos _).mpr ?_
  exact (((weight_lt_one_iff hs _).mp hw).le.trans h)

theorem homotopic_shrink (D : Disc X n) (s : ℝ) (hs : 0 < s) (h : s ≤ D.radius) :
    (D.shrink s hs h).collapse.Homotopic D.collapse := by
  set r : ℝ → ℝ := fun t => (1 - clampUnit t) * s + clampUnit t * D.radius with hr
  have hrpos : ∀ t, 0 < r t ∧ r t ≤ D.radius := fun t => by
    have c := clampUnit_mem t
    have h1 := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr c.2)
    have h2 := mul_le_mul_of_nonneg_left h c.1
    constructor
    · rcases c.1.eq_or_lt with e | e
      · simp only [hr, ← e, sub_zero, one_mul, zero_mul, add_zero]
        exact hs
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr c.2) hs.le)
          (mul_pos e D.radius_pos)
    · simp only [hr]
      linarith
  have hrc : Continuous r :=
    ((continuous_const.sub continuous_clampUnit).mul continuous_const).add
      (continuous_clampUnit.mul continuous_const)
  refine D.homotopic_of_family _ _ (fun p => (r p.1)⁻¹ • (p.2 - D.chart D.center))
    (((hrc.comp continuous_fst).inv₀ fun p => (hrpos p.1).1.ne').smul
      (continuous_snd.sub continuous_const)).continuousOn
    (fun t _ w hw => (one_le_weight_iff (hrpos t).1 _).mpr (hw ▸ (hrpos t).2))
    (fun x => ?_) fun x => ?_
  · have e : r 0 = s := by simp [hr, clampUnit_zero]
    simp only [e]
    exact D.collapse_eq_discCollapse s hs h x
  · have e : r 1 = D.radius := by simp [hr, clampUnit_one]
    simp only [e]
    exact (discCollapse_coordinate D _ _ D.subset (fun w hw => le_of_lt hw) x).symm

theorem homotopic_recenter (D : Disc X n) (q : X) (hq : q ∈ D.chart.source)
    (hd : euclideanNorm (D.chart q - D.chart D.center) ≤ D.radius / 4) :
    (D.recenter q hq (D.radius / 4) (by have := D.radius_pos; linarith)
      (by have := D.radius_pos; linarith)).collapse.Homotopic D.collapse := by
  have hR := D.radius_pos
  set s := D.radius / 4 with hs
  have hs0 : 0 < s := by linarith
  have hsR : s ≤ D.radius := by linarith
  refine ContinuousMap.Homotopic.trans ?_ (D.homotopic_shrink s hs0 hsR)
  set u₀ := D.chart D.center with hu₀
  set u₁ := D.chart q with hu₁
  set c : ℝ → (Fin n → ℝ) := fun t => u₁ + clampUnit t • (u₀ - u₁) with hc
  have hcn : ∀ t, euclideanNorm (c t - u₀) ≤ s := fun t => by
    have m := clampUnit_mem t
    have e : c t - u₀ = (1 - clampUnit t) • (u₁ - u₀) := by
      simp only [hc]
      module
    rw [e, euclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr m.2)]
    exact (mul_le_of_le_one_left (euclideanNorm_nonneg _) (by linarith [m.1])).trans hd
  have hsph : ∀ t w, euclideanNorm (w - u₀) = D.radius → s ≤ euclideanNorm (w - c t) := by
    intro t w hw
    have h1 := euclideanNorm_add_le (w - c t) (c t - u₀)
    rw [sub_add_sub_cancel, hw] at h1
    linarith [hcn t]
  have hcc : Continuous c :=
    continuous_const.add (continuous_clampUnit.smul continuous_const)
  refine D.homotopic_of_family _ _ (fun p => s⁻¹ • (p.2 - c p.1))
    ((continuous_snd.sub (hcc.comp continuous_fst)).const_smul s⁻¹).continuousOn
    (fun t _ w hw => (one_le_weight_iff hs0 _).mpr (hsph t w hw)) (fun x => ?_) fun x => ?_
  · have e : c 0 = u₁ := by simp [hc, clampUnit_zero]
    simp only [e]
    refine (discCollapse_coordinate (D.recenter q hq s hs0 (by linarith)) u₀ D.radius D.subset
      (fun w hw => ?_) x).symm
    have h1 := (weight_lt_one_iff hs0 _).mp hw
    refine (weight_le_one_iff hR _).mpr ?_
    change euclideanNorm (w - u₁) < s at h1
    have h2 := euclideanNorm_add_le (w - u₁) (u₁ - u₀)
    rw [sub_add_sub_cancel] at h2
    linarith
  · have e : c 1 = u₀ := by
      simp only [hc, clampUnit_one, one_smul]
      abel
    simp only [e]
    exact D.collapse_eq_discCollapse s hs0 hsR x

end Disc

theorem radial_injOn {a b : Fin n → ℝ} (ha : radialWeight a < 1) (hb : radialWeight b < 1)
    (h : radial a = radial b) : a = b := by
  rw [radial_of_lt ha, radial_of_lt hb] at h
  have h' := OnePoint.coe_injective h
  have ha' : 0 < 1 - radialWeight a := sub_pos.mpr ha
  have hb' : 0 < 1 - radialWeight b := sub_pos.mpr hb
  have key : ∀ v : Fin n → ℝ, radialWeight v < 1 →
      euclideanNorm ((1 - radialWeight v)⁻¹ • v) =
        euclideanNorm v / (1 - euclideanNorm v ^ 2) := fun v hv => by
    rw [euclideanNorm_smul, abs_of_pos (inv_pos.mpr (sub_pos.mpr hv)), radialWeight_eq_sq,
      div_eq_inv_mul]
  have hn := congrArg euclideanNorm h'
  rw [key a ha, key b hb] at hn
  rw [radialWeight_eq_sq] at ha hb
  have na := euclideanNorm_nonneg a
  have nb := euclideanNorm_nonneg b
  have e : euclideanNorm a = euclideanNorm b := by
    rw [div_eq_div_iff (by linarith) (by linarith)] at hn
    have h1 : (euclideanNorm a - euclideanNorm b) *
        (1 + euclideanNorm a * euclideanNorm b) = 0 := by linear_combination hn
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact sub_eq_zero.mp h2
    · have := mul_nonneg na nb
      linarith
  have ew : radialWeight a = radialWeight b := by
    rw [radialWeight_eq_sq, radialWeight_eq_sq, e]
  rw [ew] at h'
  exact smul_right_injective _ (inv_ne_zero hb'.ne') h'

theorem exists_radial_eq (v : Fin n → ℝ) : ∃ a : Fin n → ℝ, radialWeight a < 1 ∧
    radial a = (v : Target n) := by
  have hq : 0 ≤ radialWeight v := radialWeight_nonneg' v
  rcases hq.eq_or_lt with h | h
  · have hv : v = 0 := euclideanNorm_eq_zero.mp (by
      rw [radialWeight_eq_sq] at h
      exact pow_eq_zero_iff two_ne_zero |>.mp h.symm)
    have h0 : radialWeight (0 : Fin n → ℝ) = 0 := by simp [radialWeight]
    refine ⟨0, by rw [h0]; exact one_pos, ?_⟩
    rw [radial_of_lt (by rw [h0]; exact one_pos), hv, smul_zero]
  set q := radialWeight v with hqd
  set s := √(1 + 4 * q) with hs
  have hs2 : s ^ 2 = 1 + 4 * q := Real.sq_sqrt (by linarith)
  have hs1 : 1 < s := by
    rw [hs, Real.lt_sqrt zero_le_one]
    linarith
  set c := (s - 1) / (2 * q) with hc
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  have hcq : q * c ^ 2 + c - 1 = 0 := by
    rw [hc]
    field_simp
    linear_combination hs2
  have hw : radialWeight (c • v) = c ^ 2 * q := radialWeight_smul c v
  have h1 : 1 - radialWeight (c • v) = c := by
    rw [hw]
    linear_combination -hcq
  have hlt : radialWeight (c • v) < 1 := by linarith
  refine ⟨c • v, hlt, ?_⟩
  rw [radial_of_lt hlt, h1, inv_smul_smul₀ hc0.ne']

namespace Disc

variable {X : Type*} [TopologicalSpace X] [T2Space X] (D : Disc X n)

theorem eq_or_notMem_of_collapse_eq {y z : X} (h : D.collapse y = D.collapse z) :
    y = z ∨ y ∉ D.interior ∧ z ∉ D.interior := by
  have inner : ∀ x ∈ D.interior, ∃ a : Fin n → ℝ, radialWeight a < 1 ∧
      a = D.coordinate (D.chart x) ∧ D.collapse x = radial a := fun x hx =>
    ⟨_, hx.2, rfl, D.collapse_of_mem hx.1⟩
  have ne : ∀ x ∈ D.interior, D.collapse x ≠ OnePoint.infty := fun x hx => by
    obtain ⟨a, ha, -, h⟩ := inner x hx
    rw [h, radial_of_lt ha]
    exact OnePoint.coe_ne_infty _
  by_cases hy : y ∈ D.interior
  · by_cases hz : z ∈ D.interior
    · obtain ⟨a, ha, ea, h1⟩ := inner y hy
      obtain ⟨b, hb, eb, h2⟩ := inner z hz
      have hab := radial_injOn ha hb (h1.symm.trans (h.trans h2))
      rw [ea, eb] at hab
      have h3 : D.chart y = D.chart z :=
        sub_left_injective (smul_right_injective (Fin n → ℝ) (inv_ne_zero D.radius_pos.ne') hab)
      exact Or.inl (D.chart.injOn hy.1 hz.1 h3)
    · exact absurd (h.trans (D.collapse_of_notMem hz)) (ne y hy)
  · by_cases hz : z ∈ D.interior
    · exact absurd (h.symm.trans (D.collapse_of_notMem hy)) (ne z hz)
    · exact Or.inr ⟨hy, hz⟩

theorem surjective_collapse {x₀ : X} (hx₀ : x₀ ∉ D.interior) : Surjective D.collapse := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact ⟨x₀, D.collapse_of_notMem hx₀⟩
  | coe v =>
    obtain ⟨a, ha, h⟩ := exists_radial_eq v
    have hr := D.radius_pos
    set w := D.chart D.center + D.radius • a with hw
    have hwa : D.coordinate w = a := by
      change D.radius⁻¹ • (w - D.chart D.center) = a
      rw [hw, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
    have hwt : w ∈ D.chart.target := D.subset (show radialWeight (D.coordinate w) ≤ 1 by
      rw [hwa]
      exact ha.le)
    refine ⟨D.chart.symm w, ?_⟩
    rw [D.collapse_of_mem (D.chart.map_target hwt), D.chart.right_inv hwt, hwa, h]

theorem exists_lift [CompactSpace X] {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) (y : Y)
    (h : ∀ x ∉ D.interior, f x = y) {x₀ : X} (hx₀ : x₀ ∉ D.interior) :
    ∃ g : C(Target n, Y), (∀ x, g (D.collapse x) = f x) ∧ g OnePoint.infty = y := by
  have q : IsQuotientMap D.collapse :=
    IsQuotientMap.of_surjective_continuous (D.surjective_collapse hx₀) D.collapse.continuous
  have hf : FactorsThrough f D.collapse := fun a b hab => by
    rcases D.eq_or_notMem_of_collapse_eq hab with e | e
    · rw [e]
    · exact (h a e.1).trans (h b e.2).symm
  have hl : ∀ x, q.lift f hf (D.collapse x) = f x := fun x =>
    DFunLike.congr_fun (q.lift_comp f hf) x
  refine ⟨q.lift f hf, hl, ?_⟩
  rw [← D.collapse_of_notMem hx₀, hl, h x₀ hx₀]

end Disc

structure PositiveDisc (M : OrientedHomotopySphere.{u} n) extends Disc M.space n where
  mem_atlas : chart ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space
  positive : IsPositiveChart M chart

namespace PositiveDisc

variable {M : OrientedHomotopySphere.{u} n}

theorem smoothPair (D : PositiveDisc M) :
    SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) D.chart :=
  ⟨contMDiffOn_of_mem_maximalAtlas D.mem_atlas, contMDiffOn_symm_of_mem_maximalAtlas D.mem_atlas⟩

def shrink (D : PositiveDisc M) (s : ℝ) (hs : 0 < s) (h : s ≤ D.radius) : PositiveDisc M :=
  ⟨D.toDisc.shrink s hs h, D.mem_atlas, D.positive⟩

def recenter (D : PositiveDisc M) (q : M.space) (hq : q ∈ D.chart.source) (s : ℝ) (hs : 0 < s)
    (h : euclideanNorm (D.chart q - D.chart D.center) + s ≤ D.radius) : PositiveDisc M :=
  ⟨D.toDisc.recenter q hq s hs h, D.mem_atlas, D.positive⟩

theorem exists_at (hn : 1 ≤ n) (x : M.space) : ∃ D : PositiveDisc M, D.center = x := by
  obtain ⟨φ, hφ, hx, -, hp⟩ := exists_isPositiveChart hn M x
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp φ.open_target (φ x) (φ.map_source hx)
  have hsub : ∀ w, euclideanNorm (w - φ x) ≤ ε / 2 → w ∈ φ.target := fun w hw => by
    refine hb (mem_ball_iff_norm.mpr (lt_of_le_of_lt ?_ (half_lt_self hε)))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    exact (PiLp.norm_apply_le (WithLp.toLp 2 (w - φ x)) i).trans hw
  exact ⟨⟨⟨φ, x, ε / 2, by positivity, hx,
    fun w hw => hsub w ((weight_le_one_iff (by positivity) _).mp hw)⟩, hφ, hp⟩, rfl⟩

theorem homotopic_of_center_eq (D₁ D₂ : PositiveDisc M) (he : D₁.center = D₂.center) :
    D₂.collapse.Homotopic D₁.collapse := by
  set χ := D₁.chart with hχ
  set ψ := D₂.chart with hψ
  set p := D₁.center with hp
  set u₀ := χ p with hu₀
  have hpχ : p ∈ χ.source := D₁.center_mem
  have hpψ : p ∈ ψ.source := he ▸ D₂.center_mem
  set τ := χ.symm.trans ψ with hτ
  have hτp : u₀ ∈ τ.source := ⟨χ.map_source hpχ, by
    change χ.symm u₀ ∈ ψ.source
    rwa [χ.left_inv hpχ]⟩
  have hτv : τ u₀ = ψ p := by
    change ψ (χ.symm (χ p)) = ψ p
    rw [χ.left_inv hpχ]
  set A := fderiv ℝ τ u₀ with hA
  have hAdet : 0 < A.det :=
    det_pos_of_isPositiveChart D₁.positive D₂.positive p hpχ hpψ
      (det_transition_ne_zero D₁.smoothPair D₂.smoothPair hpχ hpψ)
  obtain ⟨γ, hγ, hγ0, hγ1, hγd⟩ := exists_linearPath A hAdet
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v,
      m * euclideanNorm v ≤ euclideanNorm (γ t v) := by
    set S := Icc (0 : ℝ) 1 ×ˢ {v : Fin n → ℝ | euclideanNorm v = 1} with hS
    have hSc : IsCompact S := by
      refine isCompact_Icc.prod ((isCompact_weightBall (0 : Fin n → ℝ) one_pos).of_isClosed_subset
        (isClosed_eq continuous_euclideanNorm continuous_const) fun v hv => ?_)
      change radialWeight ((1 : ℝ)⁻¹ • (v - 0)) ≤ 1
      rw [sub_zero, weight_le_one_iff one_pos]
      exact le_of_eq hv
    have hcont : Continuous fun q : ℝ × (Fin n → ℝ) => euclideanNorm (γ q.1 q.2) :=
      continuous_euclideanNorm.comp ((hγ.comp continuous_fst).clm_apply continuous_snd)
    have hinj : ∀ t, Injective (γ t) := fun t => by
      have h : IsUnit (LinearMap.det (γ t : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) :=
        isUnit_iff_ne_zero.mpr (hγd t)
      exact ((Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr h)).injective
    have hunit : ∀ v : Fin n → ℝ, v ≠ 0 → euclideanNorm ((euclideanNorm v)⁻¹ • v) = 1 := by
      intro v hv
      have h0 : euclideanNorm v ≠ 0 := fun h => hv (euclideanNorm_eq_zero.mp h)
      rw [euclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr (euclideanNorm_nonneg _)),
        inv_mul_cancel₀ h0]
    rcases S.eq_empty_or_nonempty with hE | hE
    · refine ⟨1, one_pos, fun t ht v => ?_⟩
      by_cases hv : v = 0
      · subst hv
        rw [map_zero]
        simp [euclideanNorm]
      exact absurd (show (t, (euclideanNorm v)⁻¹ • v) ∈ S from ⟨ht, hunit v hv⟩)
        (hE ▸ notMem_empty _)
    obtain ⟨⟨t₀, v₀⟩, h₀, hmin⟩ := hSc.exists_isMinOn hE hcont.continuousOn
    have hm0 : 0 < euclideanNorm (γ t₀ v₀) := by
      refine lt_of_le_of_ne (euclideanNorm_nonneg _) fun h => ?_
      have h1 : γ t₀ v₀ = 0 := euclideanNorm_eq_zero.mp h.symm
      have h2 : v₀ = 0 := hinj t₀ (h1.trans (map_zero _).symm)
      have h3 : euclideanNorm v₀ = 1 := h₀.2
      rw [h2] at h3
      simp [euclideanNorm] at h3
    refine ⟨_, hm0, fun t ht v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      rw [map_zero]
      simp [euclideanNorm]
    have h0 : 0 < euclideanNorm v :=
      lt_of_le_of_ne (euclideanNorm_nonneg _) fun h => hv (euclideanNorm_eq_zero.mp h.symm)
    have h1 : euclideanNorm (γ t₀ v₀) ≤ euclideanNorm (γ t ((euclideanNorm v)⁻¹ • v)) :=
      hmin (a := (t, (euclideanNorm v)⁻¹ • v)) ⟨ht, hunit v hv⟩
    rw [map_smul, euclideanNorm_smul, abs_of_pos (inv_pos.mpr h0), le_inv_mul_iff₀ h0] at h1
    rwa [mul_comm]
  have hmA : ∀ v, m * euclideanNorm v ≤ euclideanNorm (A v) := fun v => by
    have h := hmle 1 (by simp) v
    rwa [hγ1] at h
  obtain ⟨R, hR, hR1, hR2⟩ : ∃ R > 0, R ≤ D₁.radius ∧ ∀ w, euclideanNorm (w - u₀) ≤ R →
      w ∈ τ.source ∧ euclideanNorm (τ w - ψ p - A (w - u₀)) ≤ m / 2 * euclideanNorm (w - u₀) := by
    have hd : HasFDerivAt τ A u₀ :=
      ((contDiffOn_transition D₁.smoothPair D₂.smoothPair).contDiffAt
        (τ.open_source.mem_nhds hτp) |>.differentiableAt (by simp)).hasFDerivAt
    set c : ℝ := m / (2 * (Real.sqrt n + 1)) with hc
    have hc0 : 0 < c := div_pos hm (by positivity)
    have h1 := hd.isLittleO.def hc0
    have h2 : ∀ᶠ w in 𝓝 u₀, w ∈ τ.source := τ.open_source.mem_nhds hτp
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
    refine ⟨min D₁.radius (δ / 2), lt_min D₁.radius_pos (half_pos hδ), min_le_left _ _,
      fun w hw => ?_⟩
    have hsup : ‖w - u₀‖ ≤ euclideanNorm (w - u₀) :=
      (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg _)).mpr fun i =>
        PiLp.norm_apply_le (WithLp.toLp 2 (w - u₀)) i
    have hd' : dist w u₀ < δ := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (hsup.trans (hw.trans (min_le_right _ _))) (half_lt_self hδ)
    obtain ⟨h3, h4⟩ := hball hd'
    refine ⟨h4, ?_⟩
    rw [← hτv]
    have h5 : ∀ v : Fin n → ℝ, euclideanNorm v ≤ Real.sqrt n * ‖v‖ := fun v => by
      rw [euclideanNorm, EuclideanSpace.norm_eq]
      have h6 : ∑ i, ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) i‖ ^ 2 ≤ n * ‖v‖ ^ 2 := by
        refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
          (norm_le_pi_norm v i) 2).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (Real.sqrt_le_sqrt h6).trans_eq ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    refine (h5 _).trans ?_
    refine (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left hsup hc0.le))
      (Real.sqrt_nonneg _)).trans ?_
    have h7 : Real.sqrt n * c ≤ m / 2 := by
      rw [hc, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    calc Real.sqrt n * (c * euclideanNorm (w - u₀))
        = Real.sqrt n * c * euclideanNorm (w - u₀) := by ring
      _ ≤ m / 2 * euclideanNorm (w - u₀) :=
          mul_le_mul_of_nonneg_right h7 (euclideanNorm_nonneg _)
  obtain ⟨s, hs, hs1, hs2, hs3⟩ : ∃ s > 0, s ≤ D₂.radius ∧ s ≤ m / 2 * R ∧
      ∀ w, euclideanNorm (w - ψ p) ≤ s → w ∈ ψ.target ∧ ψ.symm w ∈ χ.source ∧
        euclideanNorm (χ (ψ.symm w) - u₀) ≤ R := by
    have h1 : ∀ᶠ w in 𝓝 (ψ p), w ∈ ψ.target ∧ ψ.symm w ∈ χ.source ∧
        euclideanNorm (χ (ψ.symm w) - u₀) < R := by
      have c1 : ContinuousAt ψ.symm (ψ p) := ψ.continuousAt_symm (ψ.map_source hpψ)
      have c2 : ContinuousAt (fun w => χ (ψ.symm w)) (ψ p) := by
        refine ContinuousAt.comp (g := χ) ?_ c1
        rw [ψ.left_inv hpψ]
        exact χ.continuousAt hpχ
      have e1 : ∀ᶠ w in 𝓝 (ψ p), ψ.symm w ∈ χ.source := by
        refine c1.preimage_mem_nhds (χ.open_source.mem_nhds ?_)
        rwa [ψ.left_inv hpψ]
      have e2 : ∀ᶠ w in 𝓝 (ψ p), euclideanNorm (χ (ψ.symm w) - u₀) < R := by
        have c3 : ContinuousAt (fun w => euclideanNorm (χ (ψ.symm w) - u₀)) (ψ p) :=
          continuous_euclideanNorm.continuousAt.comp (c2.sub continuousAt_const)
        refine c3.preimage_mem_nhds (isOpen_Iio.mem_nhds ?_)
        change euclideanNorm (χ (ψ.symm (ψ p)) - u₀) < R
        rw [ψ.left_inv hpψ, ← hu₀, sub_self]
        simpa [euclideanNorm] using hR
      filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hpψ), e1, e2] with w a b c
      exact ⟨a, b, c⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h1
    refine ⟨min (min D₂.radius (m / 2 * R)) (δ / 2),
      lt_min (lt_min D₂.radius_pos (by positivity)) (half_pos hδ),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      fun w hw => ?_⟩
    have hsup : dist w (ψ p) < δ := by
      rw [dist_eq_norm]
      refine lt_of_le_of_lt ?_ (half_lt_self hδ)
      refine le_trans ?_ (hw.trans (min_le_right _ _))
      exact (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg _)).mpr fun i =>
        PiLp.norm_apply_le (WithLp.toLp 2 (w - ψ p)) i
    obtain ⟨a, b, c⟩ := hball hsup
    exact ⟨a, b, c.le⟩
  refine (D₂.toDisc.homotopic_shrink s hs hs1).symm.trans ?_
  set ε := min (min s (m * R)) R with hε
  have hε0 : 0 < ε := lt_min (lt_min hs (mul_pos hm hR)) hR
  have hε1 : ε ≤ D₁.radius := (min_le_right _ _).trans hR1
  have hεR : ε ≤ R := min_le_right _ _
  have hεs : ε ≤ s := (min_le_left _ _).trans (min_le_left _ _)
  have hεm : ε ≤ m * R := (min_le_left _ _).trans (min_le_right _ _)
  refine ContinuousMap.Homotopic.trans ?_ (D₁.toDisc.homotopic_shrink ε hε0 hε1)
  set B := D₁.toDisc.shrink R hR hR1 with hB
  have hBt : {w | radialWeight (R⁻¹ • (w - u₀)) ≤ 1} ⊆ τ.source := fun w hw =>
    (hR2 w ((weight_le_one_iff hR _).mp hw)).1
  set f : (Fin n → ℝ) → (Fin n → ℝ) := fun w => s⁻¹ • (τ w - ψ p) with hf
  set g : (Fin n → ℝ) → (Fin n → ℝ) := fun w => s⁻¹ • A (w - u₀) with hg
  have hfc : ContinuousOn f {w | radialWeight (R⁻¹ • (w - u₀)) ≤ 1} :=
    ((τ.continuousOn.mono hBt).sub continuousOn_const).const_smul s⁻¹
  have hgc : Continuous g := (A.continuous.comp (continuous_id.sub continuous_const)).const_smul s⁻¹
  have hgb : ∀ w, euclideanNorm (w - u₀) = R → 1 ≤ radialWeight (g w) := fun w hw => by
    refine (one_le_weight_iff hs _).mpr (hs2.trans ?_)
    have h1 := hmA (w - u₀)
    rw [hw] at h1
    have h2 := mul_le_mul_of_nonneg_right (half_le_self hm.le) hR.le
    linarith
  set Eg : C(M.space, Target n) := discMap χ u₀ R hR B.subset g hgc.continuousOn
    (fun w hw => hgb w ((weight_eq_one_iff hR _).mp hw)) with hEg
  have step1 : (D₂.toDisc.shrink s hs hs1).collapse.Homotopic Eg := by
    refine B.homotopic_of_family _ _
      (fun q => (1 - clampUnit q.1) • f q.2 + clampUnit q.1 • g q.2) ?_ (fun t _ w hw => ?_)
      (fun x => ?_) fun x => ?_
    · have c := continuous_clampUnit
      exact ((continuous_const.sub (c.comp continuous_fst)).continuousOn.smul
          (hfc.comp continuousOn_snd fun q hq => hq.2)).add
        ((c.comp continuous_fst).continuousOn.smul (hgc.comp continuous_snd).continuousOn)
    · have mem := clampUnit_mem t
      set θ := clampUnit t with hθ
      change euclideanNorm (w - u₀) = R at hw
      obtain ⟨-, herr⟩ := hR2 w hw.le
      set e := τ w - ψ p - A (w - u₀) with he
      have e1 : (1 - θ) • f w + θ • g w = s⁻¹ • (A (w - u₀) + (1 - θ) • e) := by
        simp only [hf, hg, he]
        module
      change 1 ≤ radialWeight ((1 - θ) • f w + θ • g w)
      rw [e1]
      refine (one_le_weight_iff hs _).mpr (hs2.trans ?_)
      have h1 := hmA (w - u₀)
      rw [hw] at h1 herr
      have h2 : euclideanNorm ((1 - θ) • e) ≤ m / 2 * R := by
        rw [euclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr mem.2)]
        exact (mul_le_of_le_one_left (euclideanNorm_nonneg _) (by linarith [mem.1])).trans herr
      have h3 := euclideanNorm_add_le (A (w - u₀) + (1 - θ) • e) (-((1 - θ) • e))
      rw [add_neg_cancel_right] at h3
      have h4 : euclideanNorm (-((1 - θ) • e)) = euclideanNorm ((1 - θ) • e) := by
        rw [← neg_one_smul ℝ, euclideanNorm_smul, abs_neg, abs_one, one_mul]
      linarith
    · have e : (fun w => (1 - clampUnit 0) • f w + clampUnit 0 • g w) = f := by
        funext w
        rw [clampUnit_zero, sub_zero, one_smul, zero_smul, add_zero]
      simp only [e]
      classical
      change (D₂.toDisc.shrink s hs hs1).collapse x = discCollapse χ u₀ R f x
      unfold discCollapse
      split_ifs with hx
      · obtain ⟨w, hw, rfl⟩ := hx
        have hwτ := hBt hw
        have hxψ : χ.symm w ∈ ψ.source := hwτ.2
        rw [(D₂.toDisc.shrink s hs hs1).collapse_of_mem hxψ]
        change radial (s⁻¹ • (ψ (χ.symm w) - ψ D₂.center)) = radial (f (χ (χ.symm w)))
        rw [χ.right_inv hwτ.1, ← he]
        rfl
      · refine (D₂.toDisc.shrink s hs hs1).collapse_of_notMem fun ⟨h1, h2⟩ => hx ?_
        have h3 := (weight_lt_one_iff hs _).mp h2
        change euclideanNorm (ψ x - ψ D₂.center) < s at h3
        rw [← he] at h3
        obtain ⟨-, a, b⟩ := hs3 (ψ x) h3.le
        rw [ψ.left_inv h1] at a b
        exact ⟨χ x, (weight_le_one_iff hR _).mpr b, χ.left_inv a⟩
    · have e : (fun w => (1 - clampUnit 1) • f w + clampUnit 1 • g w) = g := by
        funext w
        rw [clampUnit_one, sub_self, zero_smul, one_smul, zero_add]
      simp only [e]
      rfl
  refine step1.trans ?_
  have hlin : Eg.Homotopic (D₁.toDisc.shrink ε hε0 hε1).collapse := by
    set r : ℝ → ℝ := fun t => (1 - clampUnit t) * s + clampUnit t * ε with hr
    have hrpos : ∀ t, 0 < r t ∧ r t ≤ s := fun t => by
      have c := clampUnit_mem t
      have h1 := mul_le_mul_of_nonneg_left hεs c.1
      constructor
      · rcases c.1.eq_or_lt with e | e
        · simp only [hr, ← e, sub_zero, one_mul, zero_mul, add_zero]
          exact hs
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr c.2) hs.le) (mul_pos e hε0)
      · simp only [hr]
        linarith
    have hrc : Continuous r :=
      ((continuous_const.sub continuous_clampUnit).mul continuous_const).add
        (continuous_clampUnit.mul continuous_const)
    set Eh : C(M.space, Target n) := discMap χ u₀ R hR B.subset (fun w => ε⁻¹ • A (w - u₀))
      ((A.continuous.comp (continuous_id.sub continuous_const)).const_smul ε⁻¹).continuousOn
      (fun w hw => by
        refine (one_le_weight_iff hε0 _).mpr (hεm.trans ?_)
        have h1 := hmA (w - u₀)
        rwa [(weight_eq_one_iff hR _).mp hw] at h1) with hEh
    have a : Eg.Homotopic Eh := by
      refine B.homotopic_of_family _ _ (fun q => (r q.1)⁻¹ • A (q.2 - u₀))
        ((((hrc.comp continuous_fst).inv₀ fun q => (hrpos q.1).1.ne').smul
          (A.continuous.comp (continuous_snd.sub continuous_const)))).continuousOn
        (fun t _ w hw => ?_) (fun x => ?_) fun x => ?_
      · change euclideanNorm (w - u₀) = R at hw
        refine (one_le_weight_iff (hrpos t).1 _).mpr ((hrpos t).2.trans (hs2.trans ?_))
        have h1 := hmA (w - u₀)
        rw [hw] at h1
        have h2 := mul_le_mul_of_nonneg_right (half_le_self hm.le) hR.le
        linarith
      · have e : r 0 = s := by simp [hr, clampUnit_zero]
        simp only [e]
        rfl
      · have e : r 1 = ε := by simp [hr, clampUnit_one]
        simp only [e]
        rfl
    refine a.trans ?_
    refine B.homotopic_of_family _ _ (fun q => ε⁻¹ • γ (1 - clampUnit q.1) (q.2 - u₀)) ?_
      (fun t _ w hw => ?_) (fun x => ?_) fun x => ?_
    · exact (((hγ.comp (continuous_const.sub (continuous_clampUnit.comp continuous_fst))).clm_apply
        (continuous_snd.sub continuous_const)).const_smul ε⁻¹).continuousOn
    · change euclideanNorm (w - u₀) = R at hw
      refine (one_le_weight_iff hε0 _).mpr (hεm.trans ?_)
      have c := clampUnit_mem t
      have h1 := hmle (1 - clampUnit t) ⟨sub_nonneg.mpr c.2, by linarith [c.1]⟩ (w - u₀)
      rwa [hw] at h1
    · have e : γ (1 - clampUnit 0) = A := by rw [clampUnit_zero, sub_zero, hγ1]
      simp only [e]
      rfl
    · have e : ∀ v, γ (1 - clampUnit 1) v = v := fun v => by
        rw [clampUnit_one, sub_self, hγ0]
        rfl
      simp only [e]
      change (D₁.toDisc.shrink ε hε0 hε1).collapse x =
        discCollapse χ u₀ R (D₁.toDisc.shrink ε hε0 hε1).coordinate x
      refine (discCollapse_coordinate (D₁.toDisc.shrink ε hε0 hε1) u₀ R B.subset
        (fun w hw => ?_) x).symm
      refine (weight_le_one_iff hR _).mpr ?_
      have h1 : euclideanNorm (w - u₀) < ε := (weight_lt_one_iff hε0 _).mp hw
      linarith
  exact hlin

theorem homotopic_collapse (hn : 1 ≤ n) (D₁ D₂ : PositiveDisc M) :
    D₁.collapse.Homotopic D₂.collapse := by
  have := connectedSpace_space (M := M) hn
  have key : ∀ x : M.space, ∀ᶠ q in 𝓝 x, ∀ E E' : PositiveDisc M, E.center = q → E'.center = x →
      E.collapse.Homotopic E'.collapse := by
    intro x
    obtain ⟨D, rfl⟩ := exists_at hn x
    have hR := D.radius_pos
    have h1 : ∀ᶠ q in 𝓝 D.center, q ∈ D.chart.source ∧
        euclideanNorm (D.chart q - D.chart D.center) < D.radius / 4 := by
      refine Filter.Eventually.and (D.chart.open_source.mem_nhds D.center_mem) ?_
      have c : ContinuousAt (fun q => euclideanNorm (D.chart q - D.chart D.center)) D.center :=
        continuous_euclideanNorm.continuousAt.comp
          ((D.chart.continuousAt D.center_mem).sub continuousAt_const)
      refine c.preimage_mem_nhds (isOpen_Iio.mem_nhds ?_)
      change euclideanNorm (D.chart D.center - D.chart D.center) < D.radius / 4
      rw [sub_self, euclideanNorm_eq_zero.2 rfl]
      linarith
    filter_upwards [h1] with q hq E E' hE hE'
    set F := D.recenter q hq.1 (D.radius / 4) (by linarith) (by linarith [hq.2]) with hF
    have a : E.collapse.Homotopic F.collapse := homotopic_of_center_eq F E hE.symm
    have b : F.collapse.Homotopic D.collapse := D.toDisc.homotopic_recenter q hq.1 hq.2.le
    exact (a.trans b).trans (homotopic_of_center_eq E' D hE')
  set S : Set M.space := {x | ∀ E : PositiveDisc M, E.center = x → E.collapse.Homotopic D₁.collapse}
    with hS
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨E', hE'⟩ := exists_at hn x
    filter_upwards [key x] with q hq E hE
    exact (hq E E' hE hE').trans (hx E' hE')
  have hSc : IsClosed S := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
    filter_upwards [key x] with q hq hqS
    refine hx fun E' hE' => ?_
    obtain ⟨E, hE⟩ := exists_at hn q
    exact (hq E E' hE hE').symm.trans (hqS E hE)
  have hne : S.Nonempty := ⟨D₁.center, fun E hE => homotopic_of_center_eq D₁ E hE.symm⟩
  have hu : S = univ := IsClopen.eq_univ ⟨hSc, hSo⟩ hne
  have h2 : D₂.center ∈ S := hu ▸ mem_univ _
  exact (h2 D₂ rfl).symm

end PositiveDisc

end Novikov.HomotopySphere
