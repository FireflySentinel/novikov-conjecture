module

public import Novikov.WallSurgery.Tori.CobordismGlueSmooth
public import Novikov.WallSurgery.Tori.CobordismNormal

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold closedModel)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal
  (ProjectionBundle StableFraming appendStab liftTo contMDiffAt_liftTo ModelEmbedding Recharted
    toRecharted ofRecharted injective_mfderiv_of_eventually contMDiffAt_interval)

variable {k n : ℕ} (y : StructureRep k n)

def faceDepth (x : y.manifold) : ℝ :=
  min 1 (2 * (1 - ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖))

theorem continuous_faceDepth : Continuous (faceDepth y) :=
  continuous_const.min (continuous_const.mul (continuous_const.sub
    (continuous_norm.comp (continuous_subtype_val.comp
      (continuous_fst.comp y.map.continuous)))))

theorem faceDepth_nonneg (x : y.manifold) : 0 ≤ faceDepth y x := by
  have h := mem_closedBall_zero_iff.1 (y.map x).1.2
  exact le_min zero_le_one (by linarith)

theorem faceDepth_le_one (x : y.manifold) : faceDepth y x ≤ 1 := min_le_left _ _

theorem faceDepth_collar (a : collarDomain k n ⊤) :
    faceDepth y (y.collar.toFun a) = a.1.2.2 := by
  have h : (a.1.2.2 : ℝ) < 1 := a.2.2
  rw [faceDepth, y.collar.map_toFun, norm_collarPoint,
    show 2 * (1 - (1 - (a.1.2.2 : ℝ) / 2)) = a.1.2.2 by ring, min_eq_right h.le]

theorem mem_range_of_faceDepth_lt {x : y.manifold} (hx : faceDepth y x < 1) :
    x ∈ range y.collar.toFun := by
  have h : 1 / 2 < ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ := by
    rcases min_lt_iff.1 hx with h | h
    · exact absurd h (lt_irrefl 1)
    · linarith
  obtain ⟨a, ha⟩ := exists_collarPoint_eq h
  rw [y.collar.range_toFun]
  have h1 : (a.1.2.2 : ℝ) < 1 := a.2.2
  have h0 : (0 : ℝ) ≤ a.1.2.2 := a.1.2.2.2.1
  change y.map x ∈ collarImage k n ⊤
  rw [← ha]
  exact ⟨a.1.1, trivial, 1 - (a.1.2.2 : ℝ) / 2, ⟨by linarith, by linarith⟩, rfl⟩

theorem exists_collar_of_faceDepth_lt {x : y.manifold} (hx : faceDepth y x < 1) :
    ∃ a : collarDomain k n ⊤, y.collar.toFun a = x ∧ (a.1.2.2 : ℝ) = faceDepth y x := by
  obtain ⟨a, rfl⟩ := mem_range_of_faceDepth_lt y hx
  exact ⟨a, rfl, (faceDepth_collar y a).symm⟩

theorem contMDiffAt_faceDepth {x : y.manifold} (hx : faceDepth y x < 1) :
    ContMDiffAt (manifoldModel (k + n)) 𝓘(ℝ) ∞ (faceDepth y) x := by
  obtain ⟨a, rfl⟩ := mem_range_of_faceDepth_lt y hx
  have h := y.collar.isLocalDiffeomorph a
  have h0 : ContMDiff (collarModel k n) 𝓘(ℝ) ∞
      (fun b : collarDomain k n ⊤ => (b.1.2.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp
      (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_subtype_val))
  refine (h0.contMDiffAt.comp _ h.contMDiffAt_localInverse).congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse_eventuallyEq_right] with z hz
  change y.collar.toFun (h.localInverse z) = z at hz
  conv_lhs => rw [← hz]
  exact faceDepth_collar y _

theorem faceDepth_eq_zero_iff (x : y.manifold) :
    faceDepth y x = 0 ↔ x ∈ (manifoldModel (k + n)).boundary y.manifold := by
  constructor
  · intro h0
    obtain ⟨a, rfl, ha⟩ := exists_collar_of_faceDepth_lt y (h0.trans_lt one_pos)
    rw [h0] at ha
    have h1 := (y.collar.isLocalDiffeomorph a).isInteriorPoint_iff (by simp)
    have h2 := (isLocalDiffeomorphAt_opensVal (I := collarModel k n)
      (collarDomain k n ⊤) a).isInteriorPoint_iff (by simp)
    change (manifoldModel (k + n)).IsBoundaryPoint (y.collar.toFun a)
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, ← h1, h2,
      ← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
    change a.1 ∈ (collarModel k n).boundary _
    rw [ModelWithCorners.boundary_prod, ModelWithCorners.boundary_prod, boundary_Icc]
    exact Or.inl ⟨mem_univ _, Or.inl ⟨mem_univ _, Or.inl (Subtype.ext ha)⟩⟩
  · intro h
    rw [faceDepth, y.norm_map x h, sub_self, mul_zero, min_eq_right zero_le_one]

def faceWeight (d : ℝ) : ℝ := d + Real.smoothTransition (4 * d - 2) * (1 - d)

theorem contDiff_faceWeight : ContDiff ℝ ∞ faceWeight :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_const.sub contDiff_id))

theorem faceWeight_of_le {d : ℝ} (h : d ≤ 1 / 2) : faceWeight d = d := by
  rw [faceWeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

theorem faceWeight_of_ge {d : ℝ} (h : 3 / 4 ≤ d) : faceWeight d = 1 := by
  rw [faceWeight, Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]

theorem le_faceWeight {d : ℝ} (h : d ≤ 1) : d ≤ faceWeight d :=
  le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 h))

theorem faceWeight_le_one {d : ℝ} (h : d ≤ 1) : faceWeight d ≤ 1 := by
  have h1 := mul_le_of_le_one_left (sub_nonneg.2 h) (Real.smoothTransition.le_one (4 * d - 2))
  rw [faceWeight]
  linarith

def faceHeight (x : y.manifold) : ℝ := faceWeight (faceDepth y x)

theorem continuous_faceHeight : Continuous (faceHeight y) :=
  contDiff_faceWeight.continuous.comp (continuous_faceDepth y)

theorem faceHeight_nonneg (x : y.manifold) : 0 ≤ faceHeight y x :=
  (faceDepth_nonneg y x).trans (le_faceWeight (faceDepth_le_one y x))

theorem faceHeight_le_one (x : y.manifold) : faceHeight y x ≤ 1 :=
  faceWeight_le_one (faceDepth_le_one y x)

theorem faceHeight_eq_zero_iff (x : y.manifold) :
    faceHeight y x = 0 ↔ x ∈ (manifoldModel (k + n)).boundary y.manifold := by
  rw [← faceDepth_eq_zero_iff]
  constructor
  · intro h
    exact le_antisymm (h ▸ le_faceWeight (faceDepth_le_one y x)) (faceDepth_nonneg y x)
  · intro h
    rw [faceHeight, h, faceWeight_of_le (by norm_num)]

theorem contMDiff_faceHeight :
    ContMDiff (manifoldModel (k + n)) 𝓘(ℝ) ∞ (faceHeight y) := by
  intro x
  by_cases h : faceDepth y x < 1
  · exact contDiff_faceWeight.contMDiff.contMDiffAt.comp x (contMDiffAt_faceDepth y h)
  · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have h1 : 3 / 4 < faceDepth y x := lt_of_lt_of_le (by norm_num) (not_lt.1 h)
    filter_upwards [(continuous_faceDepth y).continuousAt.eventually (lt_mem_nhds h1)] with z hz
    exact faceWeight_of_ge hz.le

def faceStretch (d : ℝ) : ℝ := d ^ 2 + Real.smoothTransition ((8 * d - 4) / 3) * (d - d ^ 2)

theorem contDiff_faceStretch : ContDiff ℝ ∞ faceStretch :=
  (contDiff_id.pow 2).add ((Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 3)).mul
      (contDiff_id.sub (contDiff_id.pow 2)))

theorem faceStretch_of_le {d : ℝ} (h : d ≤ 1 / 2) : faceStretch d = d ^ 2 := by
  rw [faceStretch, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

theorem faceStretch_of_ge {d : ℝ} (h : 7 / 8 ≤ d) : faceStretch d = d := by
  rw [faceStretch, Real.smoothTransition.one_of_one_le (by linarith), one_mul,
    add_sub_cancel]

theorem strictMonoOn_faceStretch : StrictMonoOn faceStretch (Icc 0 1) := by
  intro a ha b hb hab
  have hm : Real.smoothTransition ((8 * a - 4) / 3) ≤
      Real.smoothTransition ((8 * b - 4) / 3) := Real.smoothTransition.monotone (by linarith)
  set p := Real.smoothTransition ((8 * a - 4) / 3) with hp
  set q := Real.smoothTransition ((8 * b - 4) / 3) with hq
  have p0 : 0 ≤ p := Real.smoothTransition.nonneg _
  have q1 : q ≤ 1 := Real.smoothTransition.le_one _
  have key : faceStretch b - faceStretch a =
      (1 - q) * (b ^ 2 - a ^ 2) + q * (b - a) + (q - p) * (a - a ^ 2) := by
    rw [faceStretch, faceStretch, ← hp, ← hq]
    ring
  have h1 : 0 < b ^ 2 - a ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hab ha.1 two_ne_zero)
  have h2 : 0 ≤ a - a ^ 2 := by nlinarith [ha.1, ha.2]
  have h3 : 0 < (1 - q) * (b ^ 2 - a ^ 2) + q * (b - a) := by
    rcases q1.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) h1)
        (mul_nonneg (p0.trans hm) (sub_nonneg.2 hab.le))
    · rw [h, sub_self, zero_mul, zero_add, one_mul]
      exact sub_pos.2 hab
  have h4 := mul_nonneg (sub_nonneg.2 hm) h2
  linarith

theorem faceStretch_zero : faceStretch 0 = 0 := by
  rw [faceStretch_of_le (by norm_num), zero_pow two_ne_zero]

theorem faceStretch_one : faceStretch 1 = 1 := faceStretch_of_ge (by norm_num)

theorem faceStretch_nonneg {d : ℝ} (h : d ∈ Icc (0 : ℝ) 1) : 0 ≤ faceStretch d :=
  faceStretch_zero ▸ strictMonoOn_faceStretch.monotoneOn (left_mem_Icc.2 zero_le_one) h h.1

theorem faceStretch_lt_one {d : ℝ} (h : d ∈ Icc (0 : ℝ) 1) (h1 : d < 1) : faceStretch d < 1 :=
  faceStretch_one ▸ strictMonoOn_faceStretch h (right_mem_Icc.2 zero_le_one) h1

theorem sq_le_faceStretch {d : ℝ} (h : d ∈ Icc (0 : ℝ) 1) : d ^ 2 ≤ faceStretch d := by
  refine le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) ?_)
  nlinarith [h.1, h.2]

def faceRoot (d : ℝ) : ℝ :=
  if d < 1 / 4 then d else Real.sqrt (faceWeight (faceStretch d))

theorem faceRoot_of_le {d : ℝ} (h0 : 0 ≤ d) (h : d ≤ 1 / 2) : faceRoot d = d := by
  unfold faceRoot
  split_ifs
  · rfl
  have h1 : d ^ 2 ≤ 1 / 2 := by nlinarith
  rw [faceStretch_of_le h, faceWeight_of_le h1, Real.sqrt_sq h0]

theorem faceRoot_of_ge {d : ℝ} (h : 7 / 8 ≤ d) : faceRoot d = 1 := by
  rw [faceRoot, ite_eq_right (by linarith), faceStretch_of_ge h,
    faceWeight_of_ge (le_trans (by norm_num) h), Real.sqrt_one]

theorem faceRoot_sq {d : ℝ} (h : d ∈ Icc (0 : ℝ) 1) :
    faceRoot d ^ 2 = faceWeight (faceStretch d) := by
  unfold faceRoot
  split_ifs with h1
  · have h2 : d ^ 2 ≤ 1 / 2 := by nlinarith [h.1]
    rw [faceStretch_of_le (by linarith), faceWeight_of_le h2]
  · have h0 := faceStretch_nonneg h
    have h2 : faceStretch d ≤ 1 := faceStretch_one ▸
      strictMonoOn_faceStretch.monotoneOn h (right_mem_Icc.2 zero_le_one) h.2
    exact Real.sq_sqrt (h0.trans (le_faceWeight h2))

theorem faceRoot_nonneg {d : ℝ} (h : 0 ≤ d) : 0 ≤ faceRoot d := by
  unfold faceRoot
  split_ifs
  exacts [h, Real.sqrt_nonneg _]

theorem contDiffAt_faceRoot {d : ℝ} (h : d ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ faceRoot d := by
  by_cases h1 : d < 3 / 8
  · have e : faceRoot =ᶠ[𝓝 d] id := by
      filter_upwards [Ioo_mem_nhds (show -1 / 8 < d by linarith [h.1]) h1] with z hz
      rcases lt_or_ge z (1 / 4) with h2 | h2
      · exact ite_eq_left h2
      · exact faceRoot_of_le (by linarith) (by linarith [hz.2])
    exact contDiffAt_id.congr_of_eventuallyEq e
  · have h2 : 1 / 4 < d := lt_of_lt_of_le (by norm_num) (not_lt.1 h1)
    have e : faceRoot =ᶠ[𝓝 d] fun z => Real.sqrt (faceWeight (faceStretch z)) := by
      filter_upwards [Ioi_mem_nhds h2] with z hz
      exact ite_eq_right (not_lt.2 (le_of_lt hz))
    have h3 : 0 < faceStretch d := lt_of_lt_of_le (pow_pos (by linarith) 2) (sq_le_faceStretch h)
    have h4 : faceStretch d ≤ 1 := faceStretch_one ▸
      strictMonoOn_faceStretch.monotoneOn h (right_mem_Icc.2 zero_le_one) h.2
    exact ((contDiff_faceWeight.comp contDiff_faceStretch).contDiffAt.sqrt
      (h3.trans_le (le_faceWeight h4)).ne').congr_of_eventuallyEq e

def faceReparam (a : collarDomain k n ⊤) : collarDomain k n ⊤ :=
  ⟨(a.1.1, a.1.2.1, ⟨faceStretch a.1.2.2, faceStretch_nonneg a.1.2.2.2,
    (faceStretch_lt_one a.1.2.2.2 a.2.2).le⟩), trivial,
    faceStretch_lt_one a.1.2.2.2 a.2.2⟩

theorem contMDiff_faceReparam :
    ContMDiff (collarModel k n) (collarModel k n) ∞ (faceReparam (k := k) (n := n)) := by
  intro a
  refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
  have h0 : ContMDiff (collarModel k n) (collarModel k n) ∞
      (Subtype.val : collarDomain k n ⊤ → _) := contMDiff_subtype_val
  have h1 : ContMDiff (collarModel k n) 𝓘(ℝ) ∞
      (fun b : collarDomain k n ⊤ => faceStretch b.1.2.2) :=
    contDiff_faceStretch.contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp (contMDiff_snd.comp h0)))
  have h2 : ContMDiffAt (collarModel k n) (𝓡∂ 1) ∞ (fun b => (faceReparam b).1.2.2) a :=
    contMDiffAt_interval h1.contMDiffAt
  exact (contMDiff_fst.comp h0).contMDiffAt.prodMk
    ((contMDiff_fst.comp (contMDiff_snd.comp h0)).contMDiffAt.prodMk h2)

open scoped Classical in
def faceShift (x : y.manifold) : y.manifold :=
  if h : x ∈ range y.collar.toFun then y.collar.toFun (faceReparam h.choose) else x

theorem faceShift_collar (a : collarDomain k n ⊤) :
    faceShift y (y.collar.toFun a) = y.collar.toFun (faceReparam a) := by
  have h : y.collar.toFun a ∈ range y.collar.toFun := mem_range_self a
  rw [faceShift, dite_eq_left h]
  obtain ⟨h1, h2, h3⟩ := (y.collar.eq_iff _ _).1 h.choose_spec
  refine (y.collar.eq_iff _ _).2 ⟨h1, h2, Subtype.ext ?_⟩
  change faceStretch _ = faceStretch _
  rw [h3]

theorem faceShift_of_faceDepth {x : y.manifold} (h : 7 / 8 ≤ faceDepth y x) :
    faceShift y x = x := by
  by_cases hx : x ∈ range y.collar.toFun
  swap
  · exact dite_eq_right hx
  obtain ⟨a, rfl⟩ := hx
  rw [faceShift_collar]
  rw [faceDepth_collar] at h
  exact congrArg y.collar.toFun (Subtype.ext (Prod.ext rfl (Prod.ext rfl
    (Subtype.ext (faceStretch_of_ge h)))))

theorem faceDepth_faceShift (x : y.manifold) :
    faceDepth y (faceShift y x) = faceStretch (faceDepth y x) := by
  by_cases hx : x ∈ range y.collar.toFun
  · obtain ⟨a, rfl⟩ := hx
    rw [faceShift_collar, faceDepth_collar, faceDepth_collar]
    rfl
  · have h : faceDepth y x = 1 := le_antisymm (faceDepth_le_one y x)
      (not_lt.1 fun h => hx (mem_range_of_faceDepth_lt y h))
    rw [faceShift_of_faceDepth y (h ▸ by norm_num), h, faceStretch_one]

theorem contMDiff_faceShift :
    ContMDiff (manifoldModel (k + n)) (manifoldModel (k + n)) ∞ (faceShift y) := by
  intro x
  by_cases h : faceDepth y x < 1
  · obtain ⟨a, rfl⟩ := mem_range_of_faceDepth_lt y h
    have ha := y.collar.isLocalDiffeomorph a
    have h1 : ContMDiffAt (manifoldModel (k + n)) (manifoldModel (k + n)) ∞
        (fun z => y.collar.toFun (faceReparam (ha.localInverse z))) (y.collar.toFun a) :=
      (y.collar.isLocalDiffeomorph.contMDiff.comp contMDiff_faceReparam).contMDiffAt.comp _
        ha.contMDiffAt_localInverse
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [ha.localInverse_eventuallyEq_right] with z hz
    change y.collar.toFun (ha.localInverse z) = z at hz
    conv_lhs => rw [← hz]
    exact faceShift_collar y _
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    have h1 : 7 / 8 < faceDepth y x := lt_of_lt_of_le (by norm_num) (not_lt.1 h)
    filter_upwards [(continuous_faceDepth y).continuousAt.eventually (lt_mem_nhds h1)] with z hz
    exact faceShift_of_faceDepth y hz.le

theorem injective_faceShift : Injective (faceShift y) := by
  intro x x' h
  have hd := congrArg (faceDepth y) h
  rw [faceDepth_faceShift, faceDepth_faceShift] at hd
  have hd' : faceDepth y x = faceDepth y x' := strictMonoOn_faceStretch.injOn
    ⟨faceDepth_nonneg y x, faceDepth_le_one y x⟩
    ⟨faceDepth_nonneg y x', faceDepth_le_one y x'⟩ hd
  by_cases hx : faceDepth y x < 1
  · obtain ⟨a, rfl, ha⟩ := exists_collar_of_faceDepth_lt y hx
    obtain ⟨b, rfl, hb⟩ := exists_collar_of_faceDepth_lt y (hd' ▸ hx)
    rw [faceShift_collar, faceShift_collar] at h
    obtain ⟨h1, h2, -⟩ := (y.collar.eq_iff _ _).1 h
    exact (y.collar.eq_iff _ _).2 ⟨h1, h2, Subtype.ext (ha.trans (hd'.trans hb.symm))⟩
  · have h1 : 7 / 8 ≤ faceDepth y x := le_trans (by norm_num) (not_lt.1 hx)
    rwa [faceShift_of_faceDepth y h1, faceShift_of_faceDepth y (hd' ▸ h1)] at h

theorem surjective_faceShift : Surjective (faceShift y) := by
  intro x
  by_cases hx : faceDepth y x < 1
  swap
  · exact ⟨x, faceShift_of_faceDepth y (le_trans (by norm_num) (not_lt.1 hx))⟩
  obtain ⟨a, rfl⟩ := mem_range_of_faceDepth_lt y hx
  have h0 : (a.1.2.2 : ℝ) ∈ Icc (faceStretch 0) (faceStretch 1) := by
    rw [faceStretch_zero, faceStretch_one]
    exact a.1.2.2.2
  obtain ⟨d, hd, he⟩ := intermediate_value_Icc zero_le_one
    contDiff_faceStretch.continuous.continuousOn h0
  have hd1 : d < 1 := lt_of_le_of_ne hd.2 fun h => by
    rw [h, faceStretch_one] at he
    exact absurd a.2.2 (show ¬(a.1.2.2 : ℝ) < 1 from he ▸ lt_irrefl 1)
  refine ⟨y.collar.toFun ⟨(a.1.1, a.1.2.1, ⟨d, hd⟩), trivial, hd1⟩, ?_⟩
  rw [faceShift_collar]
  exact congrArg y.collar.toFun (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext he))))

def faceShiftHomeo : y.manifold ≃ₜ y.manifold :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (faceShift y) ⟨injective_faceShift y, surjective_faceShift y⟩)
    (contMDiff_faceShift y).continuous

def faceRootFn (x : y.manifold) : ℝ := faceRoot (faceDepth y x)

theorem faceRootFn_sq (x : y.manifold) :
    faceRootFn y x ^ 2 = faceHeight y (faceShift y x) := by
  rw [faceRootFn, faceHeight, faceDepth_faceShift,
    faceRoot_sq ⟨faceDepth_nonneg y x, faceDepth_le_one y x⟩]

theorem faceRootFn_nonneg (x : y.manifold) : 0 ≤ faceRootFn y x :=
  faceRoot_nonneg (faceDepth_nonneg y x)

theorem contMDiff_faceRootFn :
    ContMDiff (manifoldModel (k + n)) 𝓘(ℝ) ∞ (faceRootFn y) := by
  intro x
  by_cases h : faceDepth y x < 1
  · exact (contDiffAt_faceRoot ⟨faceDepth_nonneg y x, h.le⟩).contMDiffAt.comp x
      (contMDiffAt_faceDepth y h)
  · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    have h1 : 7 / 8 < faceDepth y x := lt_of_lt_of_le (by norm_num) (not_lt.1 h)
    filter_upwards [(continuous_faceDepth y).continuousAt.eventually (lt_mem_nhds h1)] with z hz
    exact faceRoot_of_ge hz.le

end Novikov.WallSurgery.Tori
