module

public import Novikov.SerreClass.Cube
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.ContinuousMap.Interval

@[expose] public section

noncomputable section

open Set Filter Topology

namespace Novikov.Serre

universe u v

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

def IsSerreFibration (p : C(E, B)) : Prop :=
  ∀ (n : ℕ) (g : C(Fin n → unitInterval, E)) (H : C((Fin n → unitInterval) × unitInterval, B)),
    (∀ x, H (x, 0) = p (g x)) →
      ∃ G : C((Fin n → unitInterval) × unitInterval, E),
        (∀ z, p (G z) = H z) ∧ ∀ x, G (x, 0) = g x

def segment (a b : unitInterval) (s : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * a + s * b, by
    have ha := a.2
    have hb := b.2
    have hs := s.2
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ha.1) (mul_nonneg hs.1 hb.1)
    · nlinarith [mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hs.2),
        mul_le_mul_of_nonneg_left hb.2 hs.1]⟩

theorem continuous_segment :
    Continuous fun z : unitInterval × unitInterval × unitInterval => segment z.1 z.2.1 z.2.2 := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem segment_zero (a b : unitInterval) : segment a b 0 = a :=
  Subtype.ext (by simp [segment])

theorem segment_one (a b : unitInterval) : segment a b 1 = b :=
  Subtype.ext (by simp [segment])

theorem segment_self (a s : unitInterval) : segment a a s = a :=
  Subtype.ext (by simp only [segment]; ring)

theorem dist_segment_le (a b c s : unitInterval) : dist (segment a b s) c ≤ max (dist a c) (dist b c) := by
  have hs := s.2
  change |(1 - (s : ℝ)) * a + s * b - c| ≤ max |(a : ℝ) - c| |(b : ℝ) - c|
  have e : (1 - (s : ℝ)) * a + s * b - c = (1 - (s : ℝ)) * ((a : ℝ) - c) + s * ((b : ℝ) - c) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
  calc _ ≤ (1 - (s : ℝ)) * max |(a : ℝ) - c| |(b : ℝ) - c| +
        s * max |(a : ℝ) - c| |(b : ℝ) - c| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hs.2))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1)
    _ = _ := by ring

theorem IsSerreFibration.lift_of_retraction {p : C(E, B)} (hp : IsSerreFibration p) {n : ℕ}
    {J : Set (Fin n → unitInterval)} (hJ : IsClosed J)
    (ρ : C(Fin n → unitInterval, Fin n → unitInterval)) (hρ : ∀ x, ρ x ∈ J)
    (hfix : ∀ x ∈ J, ρ x = x)
    (f : C(Fin n → unitInterval, B)) (g : (Fin n → unitInterval) → E) (hg : ContinuousOn g J)
    (hfg : ∀ x ∈ J, p (g x) = f x) :
    ∃ h : C(Fin n → unitInterval, E), (∀ x, p (h x) = f x) ∧ ∀ x ∈ J, h x = g x := by
  have hne : J.Nonempty := ⟨_, hρ 0⟩
  let d : (Fin n → unitInterval) → ℝ := fun x => min (Metric.infDist x J) 1
  have dc : Continuous d := (Metric.continuous_infDist_pt J).min continuous_const
  have d0 : ∀ x, d x = 0 ↔ x ∈ J := by
    intro x
    rw [hJ.mem_iff_infDist_zero hne]
    constructor
    · intro h
      rcases min_choice (Metric.infDist x J) 1 with e | e
      · exact e.symm.trans h
      · exact absurd (e.symm.trans h) one_ne_zero
    · intro h
      simp [d, h]
  have dn : ∀ x, 0 ≤ d x := fun x => le_min Metric.infDist_nonneg zero_le_one
  have d1 : ∀ x, d x ≤ 1 := fun x => min_le_right _ _
  let s : (Fin n → unitInterval) × unitInterval → unitInterval := fun z =>
    projIcc 0 1 zero_le_one ((z.2 : ℝ) / d z.1)
  let r : (Fin n → unitInterval) × unitInterval → (Fin n → unitInterval) := fun z i =>
    segment (ρ z.1 i) (z.1 i) (s z)
  have rJ : ∀ z, z.1 ∈ J → r z = z.1 := by
    intro z hz
    funext i
    simp only [r, hfix _ hz, segment_self]
  have rc : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z.1 ∈ J
    · rw [ContinuousAt, rJ z hz, tendsto_pi_nhds]
      intro i
      rw [tendsto_iff_dist_tendsto_zero]
      have h1 : Tendsto (fun w : (Fin n → unitInterval) × unitInterval => ρ w.1 i) (𝓝 z)
          (𝓝 (z.1 i)) := by
        have h := ((continuous_apply i).comp (ρ.continuous.comp continuous_fst)).tendsto z
        simpa only [Function.comp_def, hfix _ hz] using h
      have h2 : Tendsto (fun w : (Fin n → unitInterval) × unitInterval => w.1 i) (𝓝 z)
          (𝓝 (z.1 i)) := ((continuous_apply i).comp continuous_fst).tendsto z
      have h3 := (tendsto_iff_dist_tendsto_zero.mp h1).max (tendsto_iff_dist_tendsto_zero.mp h2)
      rw [max_self] at h3
      exact squeeze_zero (fun _ => dist_nonneg) (fun w => dist_segment_le _ _ _ _) h3
    · have hd : d z.1 ≠ 0 := fun h => hz ((d0 _).mp h)
      have sc : ContinuousAt s z := by
        refine continuous_projIcc.continuousAt.comp ?_
        exact (continuous_subtype_val.comp continuous_snd).continuousAt.div
          (dc.comp continuous_fst).continuousAt hd
      refine continuousAt_pi.mpr fun i => ?_
      exact continuous_segment.continuousAt.comp
        ((((continuous_apply i).comp (ρ.continuous.comp continuous_fst)).continuousAt).prodMk
          ((((continuous_apply i).comp continuous_fst).continuousAt).prodMk sc))
  let H : C((Fin n → unitInterval) × unitInterval, B) := f.comp ⟨r, rc⟩
  have gc : Continuous fun x => g (ρ x) := hg.comp_continuous ρ.continuous hρ
  have h0 : ∀ x, H (x, 0) = p (g (ρ x)) := by
    intro x
    rw [hfg _ (hρ x)]
    refine congrArg f (funext fun i => ?_)
    have e : s (x, 0) = 0 := by
      simp [s, projIcc_left]
    change segment (ρ x i) (x i) (s (x, 0)) = ρ x i
    rw [e, segment_zero]
  obtain ⟨G, G1, G2⟩ := hp n ⟨_, gc⟩ H h0
  let j : C(Fin n → unitInterval, (Fin n → unitInterval) × unitInterval) :=
    ⟨fun x => (x, ⟨d x, dn x, d1 x⟩), continuous_id.prodMk (dc.subtype_mk _)⟩
  refine ⟨G.comp j, fun x => ?_, fun x hx => ?_⟩
  · change p (G (j x)) = f x
    rw [G1]
    refine congrArg f (funext fun i => ?_)
    by_cases hx : x ∈ J
    · exact congrFun (rJ (j x) hx) i
    · have hd : d x ≠ 0 := fun h => hx ((d0 _).mp h)
      have e : s (j x) = 1 := by
        change projIcc (0 : ℝ) 1 zero_le_one (d x / d x) = 1
        rw [div_self hd]
        exact projIcc_right _
      change segment (ρ x i) (x i) (s (j x)) = x i
      rw [e, segment_one]
  · change G (j x) = g x
    have e : j x = (x, 0) := Prod.ext rfl (Subtype.ext ((d0 _).mpr hx))
    rw [e, G2]
    change g (ρ x) = g x
    rw [hfix x hx]

theorem IsSerreFibration.lift_of_retraction_homeomorph {p : C(E, B)} (hp : IsSerreFibration p)
    {X : Type*} [TopologicalSpace X] {n : ℕ} (e : X ≃ₜ (Fin n → unitInterval))
    {J : Set X} (hJ : IsClosed J) (ρ : C(X, X)) (hρ : ∀ x, ρ x ∈ J) (hfix : ∀ x ∈ J, ρ x = x)
    (f : C(X, B)) (g : X → E) (hg : ContinuousOn g J) (hfg : ∀ x ∈ J, p (g x) = f x) :
    ∃ h : C(X, E), (∀ x, p (h x) = f x) ∧ ∀ x ∈ J, h x = g x := by
  have hJ' : IsClosed (e.symm ⁻¹' J) := hJ.preimage e.symm.continuous
  have hg' : ContinuousOn (fun y => g (e.symm y)) (e.symm ⁻¹' J) :=
    hg.comp e.symm.continuous.continuousOn fun _ hy => hy
  obtain ⟨h, h1, h2⟩ := hp.lift_of_retraction hJ'
    ((ContinuousMap.mk e e.continuous).comp (ρ.comp ⟨e.symm, e.symm.continuous⟩))
    (fun y => show e.symm (e _) ∈ J by rw [e.symm_apply_apply]; exact hρ _)
    (fun y hy => by
      change e (ρ (e.symm y)) = y
      rw [hfix _ hy, e.apply_symm_apply])
    (f.comp ⟨e.symm, e.symm.continuous⟩) (fun y => g (e.symm y)) hg' (fun y hy => hfg _ hy)
  refine ⟨h.comp ⟨e, e.continuous⟩, fun x => ?_, fun x hx => ?_⟩
  · change p (h (e x)) = f x
    rw [h1]
    exact congrArg f (e.symm_apply_apply x)
  · change h (e x) = g x
    rw [h2 _ (show e.symm (e x) ∈ J by rwa [e.symm_apply_apply])]
    exact congrArg g (e.symm_apply_apply x)

theorem continuous_mul_div_of_le {X : Type*} [TopologicalSpace X] {a r r' : X → ℝ}
    (ha : Continuous a) (hr : Continuous r) (hr' : Continuous r') (a0 : ∀ x, 0 ≤ a x)
    (ar : ∀ x, a x ≤ r x) (r0 : ∀ x, 0 ≤ r' x) (rr : ∀ x, r' x ≤ r x) :
    Continuous fun x => a x * (r' x / r x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : r x = 0
  · have ax : a x = 0 := le_antisymm (h ▸ ar x) (a0 x)
    have z : a x * (r' x / r x) = 0 := by rw [ax, zero_mul]
    rw [ContinuousAt, z]
    refine squeeze_zero (fun y => mul_nonneg (a0 y) (div_nonneg (r0 y) ((a0 y).trans (ar y))))
      (fun y => ?_) (ax ▸ ha.tendsto x)
    exact mul_le_of_le_one_right (a0 y) (div_le_one_of_le₀ (rr y) ((a0 y).trans (ar y)))
  · exact ha.continuousAt.mul (hr'.continuousAt.div hr.continuousAt h)

def appendHomeomorph (p q : ℕ) :
    (Fin p → unitInterval) × (Fin q → unitInterval) ≃ₜ (Fin (p + q) → unitInterval) where
  toEquiv := Fin.appendEquiv p q
  continuous_toFun := by
    refine continuous_pi fun k => ?_
    change Continuous fun z : (Fin p → unitInterval) × (Fin q → unitInterval) => Fin.append z.1 z.2 k
    induction k using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact (continuous_apply i).comp continuous_fst
    | right i =>
      simp only [Fin.append_right]
      exact (continuous_apply i).comp continuous_snd
  continuous_invFun := by
    change Continuous fun x : Fin (p + q) → unitInterval =>
      (fun i => x (Fin.castAdd q i), fun j => x (Fin.natAdd p j))
    exact (continuous_pi fun _ => continuous_apply _).prodMk
      (continuous_pi fun _ => continuous_apply _)

def boxSet (p q : ℕ) : Set ((Fin p → unitInterval) × (Fin q → unitInterval)) :=
  {z | z.1 = 0 ∨ ∃ j, z.2 j = 0 ∨ z.2 j = 1}

theorem isClosed_boxSet (p q : ℕ) : IsClosed (boxSet p q) := by
  have e : boxSet p q = {z | z.1 = 0} ∪ ⋃ j, ({z | z.2 j = 0} ∪ {z | z.2 j = 1}) := by
    ext z
    simp [boxSet, mem_iUnion]
  rw [e]
  refine (isClosed_eq continuous_fst continuous_const).union
    (isClosed_iUnion_of_finite fun j => ?_)
  exact (isClosed_eq ((continuous_apply j).comp continuous_snd) continuous_const).union
    (isClosed_eq ((continuous_apply j).comp continuous_snd) continuous_const)

theorem exists_boxRetraction (p q : ℕ) :
    ∃ ρ : C((Fin p → unitInterval) × (Fin q → unitInterval),
        (Fin p → unitInterval) × (Fin q → unitInterval)),
      (∀ z, ρ z ∈ boxSet p q) ∧ ∀ z ∈ boxSet p q, ρ z = z := by
  let a : (Fin p → unitInterval) × (Fin q → unitInterval) → (Fin p → ℝ) := fun z i => z.1 i
  let w : (Fin p → unitInterval) × (Fin q → unitInterval) → (Fin q → ℝ) :=
    fun z j => 2 * (z.2 j : ℝ) - 1
  have ac : Continuous a := continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  have wc : Continuous w := continuous_pi fun j =>
    (continuous_const.mul (continuous_subtype_val.comp
      ((continuous_apply j).comp continuous_snd))).sub continuous_const
  let α := fun z => ‖a z‖
  let m := fun z => max ‖w z‖ (1 - α z / 2)
  let α' := fun z => 2 - (2 - α z) / m z
  have ale : ∀ z i, a z i ≤ α z := fun z i =>
    (le_abs_self _).trans (norm_le_pi_norm (a z) i)
  have a0 : ∀ z i, 0 ≤ a z i := fun z i => (z.1 i).2.1
  have α0 : ∀ z, 0 ≤ α z := fun z => norm_nonneg _
  have α1 : ∀ z, α z ≤ 1 := fun z =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Real.norm_of_nonneg (a0 z i)]
      exact (z.1 i).2.2
  have β1 : ∀ z, ‖w z‖ ≤ 1 := fun z =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by
      rw [Real.norm_eq_abs, abs_le]
      have := (z.2 j).2
      constructor <;> simp only [w] <;> linarith [this.1, this.2]
  have mpos : ∀ z, 0 < m z := fun z =>
    lt_of_lt_of_le (by linarith [α1 z]) (le_max_right _ _)
  have m1 : ∀ z, m z ≤ 1 := fun z => max_le (β1 z) (by linarith [α0 z])
  have α'0 : ∀ z, 0 ≤ α' z := by
    intro z
    have h : (2 - α z) / m z ≤ 2 := by
      rw [div_le_iff₀ (mpos z)]
      have := le_max_right ‖w z‖ (1 - α z / 2)
      change 1 - α z / 2 ≤ m z at this
      linarith
    change 0 ≤ 2 - (2 - α z) / m z
    linarith
  have α'α : ∀ z, α' z ≤ α z := by
    intro z
    have h : 2 - α z ≤ (2 - α z) / m z := by
      rw [le_div_iff₀ (mpos z)]
      exact mul_le_of_le_one_right (by linarith [α1 z]) (m1 z)
    change 2 - (2 - α z) / m z ≤ α z
    linarith
  have αc : Continuous α := ac.norm
  have mc : Continuous m := wc.norm.max (continuous_const.sub (αc.div_const 2))
  have α'c : Continuous α' :=
    continuous_const.sub ((continuous_const.sub αc).div mc fun z => (mpos z).ne')
  have wm : ∀ z j, |w z j / m z| ≤ 1 := by
    intro z j
    rw [abs_div, abs_of_pos (mpos z), div_le_one (mpos z)]
    exact (norm_le_pi_norm (w z) j).trans (le_max_left _ _)
  have newa : ∀ z i, a z i * (α' z / α z) ∈ Icc (0 : ℝ) 1 := by
    intro z i
    refine ⟨mul_nonneg (a0 z i) (div_nonneg (α'0 z) (α0 z)), ?_⟩
    exact (mul_le_of_le_one_right (a0 z i) (div_le_one_of_le₀ (α'α z) (α0 z))).trans (z.1 i).2.2
  have neww : ∀ z j, (w z j / m z + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    intro z j
    have := abs_le.mp (wm z j)
    constructor <;> linarith [this.1, this.2]
  let ρ1 : (Fin p → unitInterval) × (Fin q → unitInterval) → (Fin p → unitInterval) :=
    fun z i => ⟨a z i * (α' z / α z), newa z i⟩
  let ρ2 : (Fin p → unitInterval) × (Fin q → unitInterval) → (Fin q → unitInterval) :=
    fun z j => ⟨(w z j / m z + 1) / 2, neww z j⟩
  have c1 : Continuous ρ1 := continuous_pi fun i => Continuous.subtype_mk
    (continuous_mul_div_of_le ((continuous_apply i).comp ac) αc α'c (fun z => a0 z i)
      (fun z => ale z i) α'0 α'α) _
  have c2 : Continuous ρ2 := continuous_pi fun j => Continuous.subtype_mk
    (((((continuous_apply j).comp wc).div mc fun z => (mpos z).ne').add
      continuous_const).div_const 2) _
  refine ⟨⟨fun z => (ρ1 z, ρ2 z), c1.prodMk c2⟩, fun z => ?_, fun z hz => ?_⟩
  · change ρ1 z = 0 ∨ ∃ j, ρ2 z j = 0 ∨ ρ2 z j = 1
    by_cases h : ‖w z‖ ≤ 1 - α z / 2
    · left
      have em : m z = 1 - α z / 2 := max_eq_right h
      have e : α' z = 0 := by
        have : (2 - α z) / m z = 2 := by
          rw [div_eq_iff (mpos z).ne', em]
          ring
        change 2 - (2 - α z) / m z = 0
        rw [this, sub_self]
      funext i
      refine Subtype.ext ?_
      change a z i * (α' z / α z) = 0
      rw [e, zero_div, mul_zero]
    · right
      have h' := not_le.mp h
      have em : m z = ‖w z‖ := max_eq_left h'.le
      have : Nonempty (Fin q) := by
        by_contra hq
        rw [not_nonempty_iff] at hq
        have : w z = 0 := Subsingleton.elim _ _
        rw [this, norm_zero] at h'
        linarith [α1 z]
      obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖w z j‖)
        Finset.univ_nonempty
      have hn : ‖w z‖ = ‖w z j‖ :=
        le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k =>
          hj k (Finset.mem_univ _)) (norm_le_pi_norm _ _)
      have habs : |w z j / m z| = 1 := by
        rw [abs_div, abs_of_pos (mpos z), ← Real.norm_eq_abs, ← hn, ← em, div_self (mpos z).ne']
      refine ⟨j, ?_⟩
      rcases (abs_eq zero_le_one).mp habs with e | e
      · right
        refine Subtype.ext ?_
        change (w z j / m z + 1) / 2 = 1
        rw [e]
        norm_num
      · left
        refine Subtype.ext ?_
        change (w z j / m z + 1) / 2 = 0
        rw [e]
        norm_num
  · have key : m z = 1 := by
      rcases hz with h | ⟨j, hj⟩
      · have : α z = 0 := by
          have : a z = 0 := funext fun i => by simp [a, h]
          simp [α, this]
        exact le_antisymm (m1 z) (le_max_of_le_right (by rw [this]; norm_num))
      · have : ‖w z j‖ = 1 := by
          rcases hj with e | e <;> simp [w, e]; norm_num
        exact le_antisymm (m1 z) (le_max_of_le_left (this ▸ norm_le_pi_norm (w z) j))
    have eα : α' z = α z := by
      change 2 - (2 - α z) / m z = α z
      rw [key, div_one]
      ring
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun j => Subtype.ext ?_)
    · change a z i * (α' z / α z) = a z i
      rw [eα]
      by_cases h : α z = 0
      · have : a z i = 0 := le_antisymm (h ▸ ale z i) (a0 z i)
        rw [this, zero_mul]
      · rw [div_self h, mul_one]
    · change (w z j / m z + 1) / 2 = (z.2 j : ℝ)
      rw [key, div_one]
      simp only [w]
      ring

theorem IsSerreFibration.lift_box {P : C(E, B)} (hP : IsSerreFibration P) (p q : ℕ)
    (f : C((Fin p → unitInterval) × (Fin q → unitInterval), B))
    (g : (Fin p → unitInterval) × (Fin q → unitInterval) → E) (hg : ContinuousOn g (boxSet p q))
    (hfg : ∀ z ∈ boxSet p q, P (g z) = f z) :
    ∃ h : C((Fin p → unitInterval) × (Fin q → unitInterval), E),
      (∀ z, P (h z) = f z) ∧ ∀ z ∈ boxSet p q, h z = g z := by
  obtain ⟨ρ, h1, h2⟩ := exists_boxRetraction p q
  exact hP.lift_of_retraction_homeomorph (appendHomeomorph p q) (isClosed_boxSet p q) ρ h1 h2 f g
    hg hfg

def vertexSet (p : ℕ) : Set ((Fin p → unitInterval) × (Fin 1 → unitInterval)) :=
  {z | z.2 0 = 0 ∨ ∀ i, z.1 i = 0 ∨ z.1 i = 1}

theorem isClosed_vertexSet (p : ℕ) : IsClosed (vertexSet p) := by
  have e : vertexSet p = {z | z.2 0 = 0} ∪ ⋂ i, ({z | z.1 i = 0} ∪ {z | z.1 i = 1}) := by
    ext z
    simp [vertexSet, mem_iInter]
  rw [e]
  refine (isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const).union
    (isClosed_iInter fun i => ?_)
  exact (isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const).union
    (isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const)

theorem exists_vertexRetraction (p : ℕ) :
    ∃ ρ : C((Fin p → unitInterval) × (Fin 1 → unitInterval),
        (Fin p → unitInterval) × (Fin 1 → unitInterval)),
      (∀ z, ρ z ∈ vertexSet p) ∧ ∀ z ∈ vertexSet p, ρ z = z := by
  let x : (Fin p → unitInterval) × (Fin 1 → unitInterval) → Fin p → ℝ := fun z i => z.1 i
  let t : (Fin p → unitInterval) × (Fin 1 → unitInterval) → ℝ := fun z => z.2 0
  let δ : (Fin p → unitInterval) × (Fin 1 → unitInterval) → Fin p → ℝ :=
    fun z i => min (x z i) (1 - x z i)
  have xc : ∀ i, Continuous fun z => x z i := fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  have tc : Continuous t := continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)
  have δc : ∀ i, Continuous fun z => δ z i := fun i =>
    (xc i).min (continuous_const.sub (xc i))
  let r := fun z => ‖δ z‖
  have rc : Continuous r := (continuous_pi δc).norm
  have x0 : ∀ z i, 0 ≤ x z i := fun z i => (z.1 i).2.1
  have x1 : ∀ z i, x z i ≤ 1 := fun z i => (z.1 i).2.2
  have δ0 : ∀ z i, 0 ≤ δ z i := fun z i => le_min (x0 z i) (sub_nonneg.mpr (x1 z i))
  have δr : ∀ z i, δ z i ≤ r z := fun z i => (le_abs_self _).trans (norm_le_pi_norm (δ z) i)
  have t0 : ∀ z, 0 ≤ t z := fun z => (z.2 0).2.1
  have t1 : ∀ z, t z ≤ 1 := fun z => (z.2 0).2.2
  have r0 : ∀ z, 0 ≤ r z := fun z => norm_nonneg _
  let r' := fun z => max 0 (r z - t z * max 0 (1 / 3 - r z))
  have r'c : Continuous r' :=
    continuous_const.max (rc.sub (tc.mul (continuous_const.max (continuous_const.sub rc))))
  have r'0 : ∀ z, 0 ≤ r' z := fun z => le_max_left _ _
  have r'r : ∀ z, r' z ≤ r z := fun z =>
    max_le (r0 z) (sub_le_self _ (mul_nonneg (t0 z) (le_max_left _ _)))
  let e := fun z i => δ z i - δ z i * (r' z / r z)
  have ec : ∀ i, Continuous fun z => e z i := fun i =>
    (δc i).sub (continuous_mul_div_of_le (δc i) rc r'c (fun z => δ0 z i) (fun z => δr z i) r'0 r'r)
  have e0 : ∀ z i, 0 ≤ e z i := fun z i => sub_nonneg.mpr
    (mul_le_of_le_one_right (δ0 z i) (div_le_one_of_le₀ (r'r z) (r0 z)))
  have eδ : ∀ z i, e z i ≤ δ z i := fun z i =>
    sub_le_self _ (mul_nonneg (δ0 z i) (div_nonneg (r'0 z) (r0 z)))
  let y := fun z i => if x z i ≤ 1 / 2 then x z i - e z i else x z i + e z i
  have half : ∀ z i, x z i = 1 / 2 → e z i = 0 := by
    intro z i h
    have hδ : δ z i = 1 / 2 := by
      change min (x z i) (1 - x z i) = 1 / 2
      rw [h]
      norm_num
    have hr : 1 / 2 ≤ r z := hδ ▸ δr z i
    have : r' z = r z := by
      change max 0 (r z - t z * max 0 (1 / 3 - r z)) = r z
      rw [max_eq_left (by linarith : (1 : ℝ) / 3 - r z ≤ 0), mul_zero, sub_zero,
        max_eq_right (r0 z)]
    change δ z i - δ z i * (r' z / r z) = 0
    rw [this, div_self (by linarith : r z ≠ 0), mul_one, sub_self]
  have yc : ∀ i, Continuous fun z => y z i := fun i =>
    Continuous.if_le ((xc i).sub (ec i)) ((xc i).add (ec i)) (xc i) continuous_const
      fun z h => by rw [half z i h, sub_zero, add_zero]
  have yI : ∀ z i, y z i ∈ Icc (0 : ℝ) 1 := by
    intro z i
    have h1 := e0 z i
    have h2 : e z i ≤ x z i := (eδ z i).trans (min_le_left _ _)
    have h3 : e z i ≤ 1 - x z i := (eδ z i).trans (min_le_right _ _)
    simp only [y]
    split_ifs <;> constructor <;> linarith [x0 z i, x1 z i]
  let s := fun z => max 0 (t z * (1 - 3 * r z) - 3 * r z)
  have sc : Continuous s := continuous_const.max
    ((tc.mul (continuous_const.sub (continuous_const.mul rc))).sub (continuous_const.mul rc))
  have sI : ∀ z, s z ∈ Icc (0 : ℝ) 1 := by
    intro z
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    nlinarith [t0 z, t1 z, r0 z, mul_nonneg (t0 z) (r0 z)]
  refine ⟨⟨fun z => (fun i => ⟨y z i, yI z i⟩, fun _ => ⟨s z, sI z⟩),
    (continuous_pi fun i => (yc i).subtype_mk _).prodMk
      (continuous_pi fun _ => sc.subtype_mk _)⟩, fun z => ?_, fun z hz => ?_⟩
  · change (⟨s z, sI z⟩ : unitInterval) = 0 ∨
      ∀ i, (⟨y z i, yI z i⟩ : unitInterval) = 0 ∨ (⟨y z i, yI z i⟩ : unitInterval) = 1
    by_cases h : s z = 0
    · exact Or.inl (Subtype.ext h)
    · right
      have hs : 0 < t z * (1 - 3 * r z) - 3 * r z := by
        by_contra hc
        exact h (max_eq_left (not_lt.mp hc))
      have hr3 : r z < 1 / 3 := by
        by_contra hc
        have hc := not_lt.mp hc
        nlinarith [mul_nonneg (t0 z) (by linarith : (0 : ℝ) ≤ 3 * r z - 1)]
      have hr' : r' z = 0 := by
        change max 0 (r z - t z * max 0 (1 / 3 - r z)) = 0
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 / 3 - r z)]
        refine max_eq_left ?_
        nlinarith [mul_nonneg (t0 z) (r0 z), r0 z]
      intro i
      have he : e z i = δ z i := by
        change δ z i - δ z i * (r' z / r z) = δ z i
        rw [hr', zero_div, mul_zero, sub_zero]
      by_cases hx : x z i ≤ 1 / 2
      · left
        refine Subtype.ext ?_
        change (if x z i ≤ 1 / 2 then x z i - e z i else x z i + e z i) = 0
        rw [ite_eq_left hx, he]
        change x z i - min (x z i) (1 - x z i) = 0
        rw [min_eq_left (by linarith), sub_self]
      · right
        refine Subtype.ext ?_
        change (if x z i ≤ 1 / 2 then x z i - e z i else x z i + e z i) = 1
        rw [ite_eq_right hx, he]
        change x z i + min (x z i) (1 - x z i) = 1
        rw [min_eq_right (by linarith [not_le.mp hx])]
        ring
  · have key : (∀ i, e z i = 0) ∧ s z = t z := by
      rcases hz with h | h
      · have ht : t z = 0 := by
          change ((z.2 0 : unitInterval) : ℝ) = 0
          rw [h]
          rfl
        have hr' : r' z = r z := by
          change max 0 (r z - t z * max 0 (1 / 3 - r z)) = r z
          rw [ht, zero_mul, sub_zero, max_eq_right (r0 z)]
        refine ⟨fun i => ?_, ?_⟩
        · change δ z i - δ z i * (r' z / r z) = 0
          rw [hr']
          by_cases h0 : r z = 0
          · have : δ z i = 0 := le_antisymm (h0 ▸ δr z i) (δ0 z i)
            rw [this, zero_mul, sub_zero]
          · rw [div_self h0, mul_one, sub_self]
        · change max 0 (t z * (1 - 3 * r z) - 3 * r z) = t z
          rw [ht, zero_mul, zero_sub]
          exact max_eq_left (by linarith [r0 z])
      · have hδ : ∀ i, δ z i = 0 := by
          intro i
          change min (x z i) (1 - x z i) = 0
          rcases h i with e | e <;> simp [x, e]
        have hr : r z = 0 := by
          have : δ z = 0 := funext hδ
          simp [r, this]
        refine ⟨fun i => ?_, ?_⟩
        · change δ z i - δ z i * (r' z / r z) = 0
          rw [hδ i, zero_mul, sub_zero]
        · change max 0 (t z * (1 - 3 * r z) - 3 * r z) = t z
          simp [hr, t0 z]
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun j => Subtype.ext ?_)
    · change (if x z i ≤ 1 / 2 then x z i - e z i else x z i + e z i) = x z i
      rw [key.1 i, sub_zero, add_zero, ite_self]
    · change s z = ((z.2 j : unitInterval) : ℝ)
      rw [key.2, Subsingleton.elim j 0]

theorem IsSerreFibration.lift_vertex {P : C(E, B)} (hP : IsSerreFibration P) (p : ℕ)
    (f : C((Fin p → unitInterval) × (Fin 1 → unitInterval), B))
    (g : (Fin p → unitInterval) × (Fin 1 → unitInterval) → E) (hg : ContinuousOn g (vertexSet p))
    (hfg : ∀ z ∈ vertexSet p, P (g z) = f z) :
    ∃ h : C((Fin p → unitInterval) × (Fin 1 → unitInterval), E),
      (∀ z, P (h z) = f z) ∧ ∀ z ∈ vertexSet p, h z = g z := by
  obtain ⟨ρ, h1, h2⟩ := exists_vertexRetraction p
  exact hP.lift_of_retraction_homeomorph (appendHomeomorph p 1) (isClosed_vertexSet p) ρ h1 h2 f g
    hg hfg

end Novikov.Serre
