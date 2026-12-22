module

public import Novikov.WallSurgery.Realization.EndCollar
public import Novikov.WallSurgery.Realization.ComposeCobordism
public import Novikov.WallSurgery.Normal.Compose
public import Novikov.SmoothStructure.Handle.CornerGerm

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Realization

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel IsCorner)
open Novikov.SmoothCobordism.MorseExistence
open Novikov.WallSurgery.Normal

universe u

def modulus (a b : ℝ) : ℝ := √(a ^ 2 + b ^ 2)

def rootR (a b : ℝ) : ℝ := √((modulus a b + a) / 2)

def rootT (a b : ℝ) : ℝ := √((modulus a b - a) / 2)

theorem abs_le_modulus (a b : ℝ) : |a| ≤ modulus a b := by
  rw [modulus, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))

theorem modulus_add_nonneg (a b : ℝ) : 0 ≤ modulus a b + a := by
  linarith [abs_le_modulus a b, neg_abs_le a]

theorem modulus_sub_nonneg (a b : ℝ) : 0 ≤ modulus a b - a := by
  linarith [abs_le_modulus a b, le_abs_self a]

theorem sq_modulus (a b : ℝ) : modulus a b ^ 2 = a ^ 2 + b ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem sq_rootR (a b : ℝ) : rootR a b ^ 2 = (modulus a b + a) / 2 :=
  Real.sq_sqrt (div_nonneg (modulus_add_nonneg a b) zero_le_two)

theorem sq_rootT (a b : ℝ) : rootT a b ^ 2 = (modulus a b - a) / 2 :=
  Real.sq_sqrt (div_nonneg (modulus_sub_nonneg a b) zero_le_two)

theorem rootR_nonneg (a b : ℝ) : 0 ≤ rootR a b := Real.sqrt_nonneg _

theorem rootT_nonneg (a b : ℝ) : 0 ≤ rootT a b := Real.sqrt_nonneg _

theorem sq_sub_sq_root (a b : ℝ) : rootR a b ^ 2 - rootT a b ^ 2 = a := by
  rw [sq_rootR, sq_rootT]
  ring

theorem two_mul_root {a b : ℝ} (hb : 0 ≤ b) : 2 * rootR a b * rootT a b = b := by
  have h : (2 * rootR a b * rootT a b) ^ 2 = b ^ 2 := by
    rw [mul_pow, mul_pow, sq_rootR, sq_rootT]
    linear_combination sq_modulus a b
  exact (sq_eq_sq₀ (mul_nonneg (mul_nonneg zero_le_two (rootR_nonneg a b)) (rootT_nonneg a b))
    hb).1 h

theorem modulus_sq_sub (r t : ℝ) : modulus (r ^ 2 - t ^ 2) (2 * r * t) = r ^ 2 + t ^ 2 := by
  have h : (r ^ 2 - t ^ 2) ^ 2 + (2 * r * t) ^ 2 = (r ^ 2 + t ^ 2) ^ 2 := by ring
  rw [modulus, h, Real.sqrt_sq (add_nonneg (sq_nonneg _) (sq_nonneg _))]

theorem rootR_sq_sub {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : rootR (r ^ 2 - t ^ 2) (2 * r * t) = r := by
  rw [rootR, modulus_sq_sub, show (r ^ 2 + t ^ 2 + (r ^ 2 - t ^ 2)) / 2 = r ^ 2 by ring,
    Real.sqrt_sq hr]

theorem rootT_sq_sub {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : rootT (r ^ 2 - t ^ 2) (2 * r * t) = t := by
  rw [rootT, modulus_sq_sub, show (r ^ 2 + t ^ 2 - (r ^ 2 - t ^ 2)) / 2 = t ^ 2 by ring,
    Real.sqrt_sq ht]

theorem continuous_modulus : Continuous fun p : ℝ × ℝ => modulus p.1 p.2 :=
  Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))

theorem continuous_rootR : Continuous fun p : ℝ × ℝ => rootR p.1 p.2 :=
  Real.continuous_sqrt.comp ((continuous_modulus.add continuous_fst).div_const 2)

theorem continuous_rootT : Continuous fun p : ℝ × ℝ => rootT p.1 p.2 :=
  Real.continuous_sqrt.comp ((continuous_modulus.sub continuous_fst).div_const 2)

theorem contDiffWithinAt_root {p : ℝ × ℝ} (hb : 0 ≤ p.2) (hp : p ≠ 0) :
    ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ => (rootR p.1 p.2, rootT p.1 p.2)) {q | 0 ≤ q.2} p := by
  have hm : 0 < modulus p.1 p.2 := by
    refine Real.sqrt_pos.2 (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) fun h => hp ?_)
    have h₁ : p.1 ^ 2 = 0 := by linarith [sq_nonneg p.1, sq_nonneg p.2]
    have h₂ : p.2 ^ 2 = 0 := by linarith [sq_nonneg p.1, sq_nonneg p.2]
    exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h₁) (pow_eq_zero_iff two_ne_zero |>.1 h₂)
  have mc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => modulus p.1 p.2) p :=
    (show ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) p by fun_prop).sqrt
      (Real.sqrt_pos.1 hm).ne'
  have cont : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → 0 < f p → ∀ᶠ q in 𝓝[{q : ℝ × ℝ | 0 ≤ q.2}] p,
      0 < f q := fun hf h => (hf.continuousAt.eventually (lt_mem_nhds h)).filter_mono
    nhdsWithin_le_nhds
  have pos : 0 < modulus p.1 p.2 + p.1 ∨ 0 < modulus p.1 p.2 - p.1 := by
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    linarith
  rcases pos with h | h
  · have s : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => rootR p.1 p.2) p :=
      ((mc.add contDiffAt_fst).div_const 2).sqrt (div_pos h two_pos).ne'
    have s0 : rootR p.1 p.2 ≠ 0 := (Real.sqrt_pos.2 (div_pos h two_pos)).ne'
    have f : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (rootR p.1 p.2, p.2 / (2 * rootR p.1 p.2))) p :=
      s.prodMk (contDiffAt_snd.div (contDiffAt_const.mul s) (mul_ne_zero two_ne_zero s0))
    have e : ∀ q : ℝ × ℝ, 0 ≤ q.2 → 0 < modulus q.1 q.2 + q.1 →
        (rootR q.1 q.2, rootT q.1 q.2) = (rootR q.1 q.2, q.2 / (2 * rootR q.1 q.2)) := by
      intro q hq h
      have s0 : rootR q.1 q.2 ≠ 0 := (Real.sqrt_pos.2 (div_pos h two_pos)).ne'
      refine Prod.ext rfl ((eq_div_iff (mul_ne_zero two_ne_zero s0)).2 ?_)
      change rootT q.1 q.2 * (2 * rootR q.1 q.2) = q.2
      linear_combination two_mul_root (a := q.1) hq
    refine f.contDiffWithinAt.congr_of_eventuallyEq ?_ (e p hb h)
    filter_upwards [self_mem_nhdsWithin, cont (continuous_modulus.add continuous_fst) h] with q hq h
    exact e q hq h
  · have s : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => rootT p.1 p.2) p :=
      ((mc.sub contDiffAt_fst).div_const 2).sqrt (div_pos h two_pos).ne'
    have s0 : rootT p.1 p.2 ≠ 0 := (Real.sqrt_pos.2 (div_pos h two_pos)).ne'
    have f : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.2 / (2 * rootT p.1 p.2), rootT p.1 p.2)) p :=
      (contDiffAt_snd.div (contDiffAt_const.mul s) (mul_ne_zero two_ne_zero s0)).prodMk s
    have e : ∀ q : ℝ × ℝ, 0 ≤ q.2 → 0 < modulus q.1 q.2 - q.1 →
        (rootR q.1 q.2, rootT q.1 q.2) = (q.2 / (2 * rootT q.1 q.2), rootT q.1 q.2) := by
      intro q hq h
      have s0 : rootT q.1 q.2 ≠ 0 := (Real.sqrt_pos.2 (div_pos h two_pos)).ne'
      refine Prod.ext ((eq_div_iff (mul_ne_zero two_ne_zero s0)).2 ?_) rfl
      change rootR q.1 q.2 * (2 * rootT q.1 q.2) = q.2
      linear_combination two_mul_root (a := q.1) hq
    refine f.contDiffWithinAt.congr_of_eventuallyEq ?_ (e p hb h)
    filter_upwards [self_mem_nhdsWithin, cont (continuous_modulus.sub continuous_fst) h] with q hq h
    exact e q hq h

section Rechart

variable {E₀ H₀ E H : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {I : ModelWithCorners ℝ E H}

def Rechart (s : OpenPartialHomeomorph H₀ H) (N : Type u) [TopologicalSpace N]
    [ChartedSpace H₀ N] (_ : ∀ x : N, chartAt H₀ x x ∈ s.source) : Type u := N

variable {s : OpenPartialHomeomorph H₀ H} {N : Type u} [TopologicalSpace N] [ChartedSpace H₀ N]
  {hN : ∀ x : N, chartAt H₀ x x ∈ s.source}

instance : TopologicalSpace (Rechart s N hN) := inferInstanceAs (TopologicalSpace N)

def rechartChart (s : OpenPartialHomeomorph H₀ H) (hN : ∀ x : N, chartAt H₀ x x ∈ s.source)
    (c : OpenPartialHomeomorph N H₀) : OpenPartialHomeomorph (Rechart s N hN) H :=
  (show OpenPartialHomeomorph (Rechart s N hN) H₀ from c).trans s

instance : ChartedSpace H (Rechart s N hN) where
  atlas := rechartChart s hN '' atlas H₀ N
  chartAt x := rechartChart s hN (chartAt H₀ (show N from x))
  mem_chart_source x := ⟨mem_chart_source H₀ (show N from x), hN x⟩
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas H₀ (show N from x))

theorem isManifold_rechart [IsManifold I₀ ∞ N] (hs : ContMDiffOn I₀ I ∞ s s.source)
    (hs' : ContMDiffOn I I₀ ∞ s.symm s.target) : IsManifold I ∞ (Rechart s N hN) := by
  have key : ∀ c ∈ atlas H₀ N, ∀ c' ∈ atlas H₀ N,
      ContMDiffOn I I ∞ ((c.trans s).symm.trans (c'.trans s))
        ((c.trans s).symm.trans (c'.trans s)).source := by
    intro c hc c' hc'
    have h₁ : ContMDiffOn I₀ I₀ ∞ (c.symm.trans c') (c.symm.trans c').source := by
      have ha : ContMDiffOn I₀ I₀ ∞ c' c'.source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
      have hb : ContMDiffOn I₀ I₀ ∞ c.symm c.target :=
        contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
      exact ha.comp (hb.mono fun z hz => hz.1) fun z hz => hz.2
    have h₂ : ContMDiffOn I I₀ ∞ s.symm ((c.trans s).symm.trans (c'.trans s)).source :=
      hs'.mono fun z hz => hz.1.1
    have h₃ := h₁.comp h₂ fun z hz => show s.symm z ∈ (c.symm.trans c').source from
      ⟨hz.1.2, hz.2.1⟩
    exact hs.comp h₃ fun z hz => hz.2.2
  have : HasGroupoid (Rechart s N hN) (contDiffGroupoid ∞ I) := ⟨by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    exact mem_contDiffGroupoid_of_contMDiffOn _ (key c hc c' hc') (key c' hc' c hc)⟩
  exact IsManifold.mk' I ∞ (Rechart s N hN)

def toRechart (x : N) : Rechart s N hN := x

def ofRechart (x : Rechart s N hN) : N := x

theorem contMDiff_toRechart [IsManifold I₀ ∞ N] [IsManifold I ∞ (Rechart s N hN)]
    (hs : ContMDiffOn I₀ I ∞ s s.source) : ContMDiff I₀ I ∞ (toRechart (hN := hN)) := fun x => by
  set c := chartAt H₀ x with hc
  have hx : x ∈ c.source := mem_chart_source H₀ x
  have hsx : c x ∈ s.source := hN x
  have h₁ : ContMDiffAt I₀ I₀ ∞ c x :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)).contMDiffAt
      (c.open_source.mem_nhds hx)
  have h₂ : ContMDiffAt I I ∞ (chartAt H (toRechart (hN := hN) x)).symm (s (c x)) := by
    refine (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (toRechart (hN := hN) x))).contMDiffAt
      ((chartAt H (toRechart (hN := hN) x)).open_target.mem_nhds ?_)
    refine ⟨s.map_source hsx, ?_⟩
    change s.symm (s (c x)) ∈ c.target
    rw [s.left_inv hsx]
    exact c.map_source hx
  have h₃ : ContMDiffAt I₀ I ∞ s (c x) := hs.contMDiffAt (s.open_source.mem_nhds hsx)
  refine (h₂.comp x (h₃.comp x h₁)).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hx,
    (h₁.continuousAt.preimage_mem_nhds (s.open_source.mem_nhds hsx))] with y hy hy'
  change y = c.symm (s.symm (s (c y)))
  rw [s.left_inv hy', c.left_inv hy]

theorem contMDiff_ofRechart [IsManifold I₀ ∞ N] [IsManifold I ∞ (Rechart s N hN)]
    (hs' : ContMDiffOn I I₀ ∞ s.symm s.target) : ContMDiff I I₀ ∞ (ofRechart (hN := hN)) :=
    fun x => by
  set c := chartAt H₀ (ofRechart x) with hc
  have hx : ofRechart x ∈ c.source := mem_chart_source H₀ _
  have hsx : c (ofRechart x) ∈ s.source := hN _
  have h₁ : ContMDiffAt I I ∞ (chartAt H x) x :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)).contMDiffAt
      ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
  have h₂ : ContMDiffAt I I₀ ∞ s.symm (chartAt H x x) :=
    hs'.contMDiffAt (s.open_target.mem_nhds (s.map_source hsx))
  have h₃ : ContMDiffAt I₀ I₀ ∞ c.symm (s.symm (chartAt H x x)) := by
    refine (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := I₀) (n := ∞) (ofRechart x))).contMDiffAt
      (c.open_target.mem_nhds ?_)
    change s.symm (s (c (ofRechart x))) ∈ c.target
    rw [s.left_inv hsx]
    exact c.map_source hx
  refine (h₃.comp x (h₂.comp x h₁)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
  change ofRechart y = c.symm (s.symm (s (c (ofRechart y))))
  exact ((congrArg c.symm (s.left_inv hy.2)).trans (c.left_inv hy.1)).symm

end Rechart

section Square

variable (m : ℕ)

def sqFun (z : ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1)) :
    ManifoldHalfSpace (m + 2) :=
  ⟨Fin.cons (2 * z.1.1 0 * z.2.1 0)
      (Fin.cons (z.1.1 0 ^ 2 - z.2.1 0 ^ 2) (Fin.tail z.1.1)), fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact mul_nonneg (mul_nonneg zero_le_two (z.1.2 0 rfl)) z.2.2⟩

def rootFun (y : ManifoldHalfSpace (m + 2)) :
    ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1) :=
  (⟨Fin.cons (rootR (y.1 1) (y.1 0)) (Fin.tail (Fin.tail y.1)), fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact rootR_nonneg _ _⟩,
    ⟨WithLp.toLp 2 fun _ => rootT (y.1 1) (y.1 0), rootT_nonneg _ _⟩)

theorem continuous_sqFun : Continuous (sqFun m) := by
  have x0 : Continuous fun z : ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1) =>
      z.1.1 0 := (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
  have t0 : Continuous fun z : ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1) =>
      z.2.1 0 := (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
  refine Continuous.subtype_mk (Continuous.finCons (A := fun _ => ℝ)
    ((continuous_const.mul x0).mul t0) (Continuous.finCons (A := fun _ => ℝ)
      ((x0.pow 2).sub (t0.pow 2)) (continuous_pi fun i => ?_))) _
  exact (continuous_apply i.succ).comp (continuous_subtype_val.comp continuous_fst)

theorem continuous_rootFun : Continuous (rootFun m) := by
  have c : ∀ i : Fin (m + 2), Continuous fun y : ManifoldHalfSpace (m + 2) => y.1 i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  refine (Continuous.subtype_mk (Continuous.finCons (A := fun _ => ℝ)
    (continuous_rootR.comp ((c 1).prodMk (c 0))) (continuous_pi fun i => c i.succ.succ)) _).prodMk
    (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
      continuous_rootT.comp ((c 1).prodMk (c 0)))) _)

def sqModel : OpenPartialHomeomorph
    (ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1)) (ManifoldHalfSpace (m + 2)) where
  toFun := sqFun m
  invFun := rootFun m
  source := {z | ¬(z.1.1 0 = 0 ∧ z.2.1 0 = 0)}
  target := {y | ¬(y.1 0 = 0 ∧ y.1 1 = 0)}
  map_source' z hz h := by
    obtain ⟨h₁, h₂⟩ := h
    change 2 * z.1.1 0 * z.2.1 0 = 0 at h₁
    change z.1.1 0 ^ 2 - z.2.1 0 ^ 2 = 0 at h₂
    have r0 : 0 ≤ z.1.1 0 := z.1.2 0 rfl
    have t0 : 0 ≤ z.2.1 0 := z.2.2
    have e : z.1.1 0 = z.2.1 0 := (sq_eq_sq₀ r0 t0).1 (sub_eq_zero.1 h₂)
    rw [e, mul_assoc, ← sq] at h₁
    have h₃ : z.2.1 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 h₁).resolve_left two_ne_zero)
    exact hz ⟨e.trans h₃, h₃⟩
  map_target' y hy h := by
    obtain ⟨h₁, h₂⟩ := h
    change rootR (y.1 1) (y.1 0) = 0 at h₁
    change rootT (y.1 1) (y.1 0) = 0 at h₂
    have b0 : 0 ≤ y.1 0 := y.2 0 rfl
    have ha := sq_sub_sq_root (y.1 1) (y.1 0)
    have hb := two_mul_root (a := y.1 1) b0
    rw [h₁, h₂] at ha hb
    norm_num at ha hb
    exact hy ⟨hb.symm, ha.symm⟩
  left_inv' z _ := by
    have r0 : 0 ≤ z.1.1 0 := z.1.2 0 rfl
    have t0 : 0 ≤ z.2.1 0 := z.2.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change Fin.cons (rootR (z.1.1 0 ^ 2 - z.2.1 0 ^ 2) (2 * z.1.1 0 * z.2.1 0))
        (Fin.tail z.1.1) = z.1.1
      rw [rootR_sq_sub r0, Fin.cons_self_tail]
    · change WithLp.toLp 2 (fun _ => rootT (z.1.1 0 ^ 2 - z.2.1 0 ^ 2) (2 * z.1.1 0 * z.2.1 0)) =
        z.2.1
      rw [rootT_sq_sub t0]
      refine PiLp.ext fun i => ?_
      rw [Subsingleton.elim i 0]
  right_inv' y _ := by
    have b0 : 0 ≤ y.1 0 := y.2 0 rfl
    refine Subtype.ext ?_
    change Fin.cons (2 * rootR (y.1 1) (y.1 0) * rootT (y.1 1) (y.1 0))
      (Fin.cons (rootR (y.1 1) (y.1 0) ^ 2 - rootT (y.1 1) (y.1 0) ^ 2)
        (Fin.tail (Fin.tail y.1))) = y.1
    rw [two_mul_root b0, sq_sub_sq_root, show y.1 1 = Fin.tail y.1 0 from rfl,
      Fin.cons_self_tail, Fin.cons_self_tail]
  open_source := by
    have x0 : Continuous fun z : ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1) =>
        z.1.1 0 := (continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)
    have t0 : Continuous fun z : ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1) =>
        z.2.1 0 := (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
    exact ((isClosed_eq x0 continuous_const).inter (isClosed_eq t0 continuous_const)).isOpen_compl
  open_target := by
    have c : ∀ i : Fin (m + 2), Continuous fun y : ManifoldHalfSpace (m + 2) => y.1 i :=
      fun i => (continuous_apply i).comp continuous_subtype_val
    exact ((isClosed_eq (c 0) continuous_const).inter
      (isClosed_eq (c 1) continuous_const)).isOpen_compl
  continuousOn_toFun := (continuous_sqFun m).continuousOn
  continuousOn_invFun := (continuous_rootFun m).continuousOn

theorem contMDiff_sqFun : ContMDiff (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞ (sqFun m) := by
  intro z
  refine contMDiffAt_of_model (manifoldModel (m + 2)) ?_
  have h : ContDiff ℝ ∞ fun p : Model m => (Fin.cons (2 * p.1 0 * p.2 0)
      (Fin.cons (p.1 0 ^ 2 - p.2 0 ^ 2) (Fin.tail p.1)) : Fin (m + 2) → ℝ) := by
    have x0 : ContDiff ℝ ∞ fun p : Model m => p.1 0 := (contDiff_pi.1 contDiff_id 0).comp contDiff_fst
    have t0 : ContDiff ℝ ∞ fun p : Model m => p.2 0 := (contDiff_euclidean.1 contDiff_id 0).comp
      contDiff_snd
    refine contDiff_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (contDiff_const.mul x0).mul t0
    refine Fin.cases ?_ (fun l => ?_) j
    · exact (x0.pow 2).sub (t0.pow 2)
    exact (contDiff_pi.1 contDiff_id l.succ).comp contDiff_fst
  exact h.contMDiff.contMDiffAt.comp z (cobordismModel (m + 1)).contMDiff.contMDiffAt

theorem contMDiffOn_rootFun : ContMDiffOn (manifoldModel (m + 2)) (cobordismModel (m + 1)) ∞
    (rootFun m) (sqModel m).target := by
  intro y hy
  refine (contMDiffAt_of_model (cobordismModel (m + 1)) ?_).contMDiffWithinAt
  set g : (Fin (m + 2) → ℝ) → Model m := fun v =>
    (Fin.cons (rootR (v 1) (v 0)) (Fin.tail (Fin.tail v)),
      WithLp.toLp 2 fun _ => rootT (v 1) (v 0)) with hg
  set S : Set (Fin (m + 2) → ℝ) := {v | 0 ≤ v 0 ∧ ¬(v 0 = 0 ∧ v 1 = 0)} with hS
  have gS : ContDiffWithinAt ℝ ∞ g S y.1 := by
    have l : ContDiff ℝ ∞ fun v : Fin (m + 2) → ℝ => (v 1, v 0) :=
      (contDiff_pi.1 contDiff_id 1).prodMk (contDiff_pi.1 contDiff_id 0)
    have r := (contDiffWithinAt_root (p := (y.1 1, y.1 0)) (y.2 0 rfl) (fun h => hy
      ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩)).comp y.1 l.contDiffWithinAt
      (show MapsTo (fun v : Fin (m + 2) → ℝ => (v 1, v 0)) S {q | 0 ≤ q.2} from fun v hv => hv.1)
    have r₁ : ContDiffWithinAt ℝ ∞ (fun v : Fin (m + 2) → ℝ => rootR (v 1) (v 0)) S y.1 := r.fst
    have r₂ : ContDiffWithinAt ℝ ∞ (fun v : Fin (m + 2) → ℝ => rootT (v 1) (v 0)) S y.1 := r.snd
    refine (contDiffWithinAt_pi.2 fun i => ?_).prodMk (contDiffWithinAt_euclidean.2 fun _ => r₂)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact r₁
    · exact (contDiff_pi.1 contDiff_id j.succ.succ).contDiffWithinAt
  have hI : ContMDiffAt (manifoldModel (m + 2)) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞
      (fun w : ManifoldHalfSpace (m + 2) => w.1) y := (manifoldModel (m + 2)).contMDiff.contMDiffAt
  have hm : ∀ᶠ w in 𝓝 y, w.1 ∈ S := by
    filter_upwards [(sqModel m).open_target.mem_nhds hy] with w hw
    exact ⟨w.2 0 rfl, hw⟩
  have h := gS.contMDiffWithinAt.comp y (hI.contMDiffWithinAt (s := {w | w.1 ∈ S}))
    (show MapsTo (fun w : ManifoldHalfSpace (m + 2) => w.1) {w | w.1 ∈ S} S from fun w hw => hw)
  exact h.contMDiffAt hm

end Square

theorem dtime_apply (s : Collaring.Time) (w : EuclideanSpace ℝ (Fin 1)) :
    (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ) Collaring.time s w) = w 0 := by
  have h : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) Collaring.time s (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
    refine ⟨Collaring.continuous_time.continuousAt, ?_⟩
    have har : extChartAt (𝓡∂ 1) s s ∈ range (𝓡∂ 1) := by
      rw [extChartAt_coe]
      exact mem_range_self _
    have key : ∀ y ∈ range (𝓡∂ 1),
        writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ) s Collaring.time y = y 0 := fun y hy => by
      have e := (𝓡∂ 1).right_inv hy
      exact congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) e
    change HasFDerivWithinAt (writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ) s Collaring.time)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) s s)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.hasFDerivWithinAt.congr
      key (key _ har)
  rw [h.mfderiv]
  rfl

abbrev cornerDomainModel (m : ℕ) := ((closedModel m).prod (𝓡∂ 1)).prod (𝓡∂ 1)

abbrev halfDomainModel (m : ℕ) := ((closedModel m).prod 𝓘(ℝ)).prod (𝓡∂ 1)

section Domains

variable {N : Type u}

def sqD (c : (N × unitInterval) × unitInterval) : (N × ℝ) × Collaring.Time :=
  ((c.1.1, (c.1.2 : ℝ) ^ 2 - (c.2 : ℝ) ^ 2), Collaring.atTime (2 * (c.1.2 : ℝ) * (c.2 : ℝ)))

def rootC (y : (N × ℝ) × Collaring.Time) : (N × unitInterval) × unitInterval :=
  ((y.1.1, projIcc 0 1 zero_le_one (rootR y.1.2 (Collaring.time y.2))),
    projIcc 0 1 zero_le_one (rootT y.1.2 (Collaring.time y.2)))

def cornerQuad : Set ((N × unitInterval) × unitInterval) :=
  {c | (c.1.2 : ℝ) < 1 ∧ (c.2 : ℝ) < 1}

def halfDisc : Set ((N × ℝ) × Collaring.Time) :=
  {y | rootR y.1.2 (Collaring.time y.2) < 1 ∧ rootT y.1.2 (Collaring.time y.2) < 1}

def originC (n : N) : (N × unitInterval) × unitInterval := ((n, 0), 0)

def originD (n : N) : (N × ℝ) × Collaring.Time := ((n, 0), 0)

theorem time_sqD (c : (N × unitInterval) × unitInterval) :
    Collaring.time (sqD c).2 = 2 * (c.1.2 : ℝ) * (c.2 : ℝ) :=
  Collaring.time_atTime_of_nonneg (mul_nonneg (mul_nonneg zero_le_two c.1.2.2.1) c.2.2.1)

theorem rootR_sqD (c : (N × unitInterval) × unitInterval) :
    rootR (sqD c).1.2 (Collaring.time (sqD c).2) = c.1.2 := by
  rw [time_sqD]
  exact rootR_sq_sub c.1.2.2.1 _

theorem rootT_sqD (c : (N × unitInterval) × unitInterval) :
    rootT (sqD c).1.2 (Collaring.time (sqD c).2) = c.2 := by
  rw [time_sqD]
  exact rootT_sq_sub c.2.2.1 _

theorem rootC_sqD (c : (N × unitInterval) × unitInterval) : rootC (sqD c) = c := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · change projIcc (0 : ℝ) 1 zero_le_one (rootR (sqD c).1.2 (Collaring.time (sqD c).2)) = c.1.2
    rw [rootR_sqD, projIcc_val]
  · change projIcc (0 : ℝ) 1 zero_le_one (rootT (sqD c).1.2 (Collaring.time (sqD c).2)) = c.2
    rw [rootT_sqD, projIcc_val]

theorem sqD_mem {c : (N × unitInterval) × unitInterval} (h : c ∈ cornerQuad) :
    sqD c ∈ halfDisc := by
  change _ < 1 ∧ _ < 1
  rw [rootR_sqD, rootT_sqD]
  exact h

theorem coe_rootC {y : (N × ℝ) × Collaring.Time} (h : y ∈ halfDisc) :
    ((rootC y).1.2 : ℝ) = rootR y.1.2 (Collaring.time y.2) ∧
      ((rootC y).2 : ℝ) = rootT y.1.2 (Collaring.time y.2) :=
  ⟨congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨rootR_nonneg _ _, h.1.le⟩),
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨rootT_nonneg _ _, h.2.le⟩)⟩

theorem rootC_mem {y : (N × ℝ) × Collaring.Time} (h : y ∈ halfDisc) : rootC y ∈ cornerQuad := by
  obtain ⟨h₁, h₂⟩ := coe_rootC h
  exact ⟨h₁ ▸ h.1, h₂ ▸ h.2⟩

theorem sqD_rootC {y : (N × ℝ) × Collaring.Time} (h : y ∈ halfDisc) : sqD (rootC y) = y := by
  obtain ⟨h₁, h₂⟩ := coe_rootC h
  have b0 := Collaring.time_nonneg y.2
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · change ((rootC y).1.2 : ℝ) ^ 2 - ((rootC y).2 : ℝ) ^ 2 = y.1.2
    rw [h₁, h₂, sq_sub_sq_root]
  · change Collaring.atTime (2 * ((rootC y).1.2 : ℝ) * ((rootC y).2 : ℝ)) = y.2
    rw [h₁, h₂, two_mul_root b0, Collaring.atTime_time]

theorem sqD_originC (n : N) : sqD (originC n) = originD n := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · change ((0 : unitInterval) : ℝ) ^ 2 - ((0 : unitInterval) : ℝ) ^ 2 = 0
    rw [sub_self]
  · change Collaring.atTime (2 * ((0 : unitInterval) : ℝ) * ((0 : unitInterval) : ℝ)) = 0
    rw [Set.Icc.coe_zero, mul_zero]
    exact Collaring.atTime_time (0 : Collaring.Time)

theorem originC_mem (n : N) : originC n ∈ cornerQuad :=
  ⟨by change ((0 : unitInterval) : ℝ) < 1; norm_num,
    by change ((0 : unitInterval) : ℝ) < 1; norm_num⟩

theorem originD_mem (n : N) : originD n ∈ halfDisc := sqD_originC n ▸ sqD_mem (originC_mem n)

theorem rootC_originD (n : N) : rootC (originD n) = originC n := by
  rw [← sqD_originC, rootC_sqD]

theorem sqD_ne_originD {c : (N × unitInterval) × unitInterval} (h : ∀ n, c ≠ originC n)
    (n : N) : sqD c ≠ originD n := fun e => h n (by
  rw [← rootC_sqD c, e, rootC_originD])

theorem origin_of_root {y : (N × ℝ) × Collaring.Time} (ha : y.1.2 = 0)
    (hb : Collaring.time y.2 = 0) : y = originD y.1.1 := by
  refine Prod.ext (Prod.ext rfl ha) ?_
  change y.2 = 0
  rw [← Collaring.atTime_time y.2, hb]
  exact Collaring.atTime_time (0 : Collaring.Time)

variable [TopologicalSpace N]

theorem isOpen_cornerQuad : IsOpen (cornerQuad : Set ((N × unitInterval) × unitInterval)) :=
  (isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    continuous_const).inter (isOpen_lt (continuous_subtype_val.comp continuous_snd)
      continuous_const)

theorem continuous_sqD : Continuous (sqD (N := N)) := by
  have r : Continuous fun c : (N × unitInterval) × unitInterval => (c.1.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have t : Continuous fun c : (N × unitInterval) × unitInterval => (c.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_fst.comp continuous_fst).prodMk ((r.pow 2).sub (t.pow 2))).prodMk
    (Collaring.continuous_atTime.comp ((continuous_const.mul r).mul t))

theorem continuous_rootC : Continuous (rootC (N := N)) := by
  have a : Continuous fun y : (N × ℝ) × Collaring.Time => (y.1.2, Collaring.time y.2) :=
    (continuous_snd.comp continuous_fst).prodMk (Collaring.continuous_time.comp continuous_snd)
  exact ((continuous_fst.comp continuous_fst).prodMk
    (continuous_projIcc.comp (continuous_rootR.comp a))).prodMk
      (continuous_projIcc.comp (continuous_rootT.comp a))

theorem isOpen_halfDisc : IsOpen (halfDisc : Set ((N × ℝ) × Collaring.Time)) := by
  have a : Continuous fun y : (N × ℝ) × Collaring.Time => (y.1.2, Collaring.time y.2) :=
    (continuous_snd.comp continuous_fst).prodMk (Collaring.continuous_time.comp continuous_snd)
  exact (isOpen_lt (continuous_rootR.comp a) continuous_const).inter
    (isOpen_lt (continuous_rootT.comp a) continuous_const)

variable {m : ℕ} [ChartedSpace (Fin m → ℝ) N] [IsManifold (closedModel m) ∞ N]

omit [IsManifold (closedModel m) ∞ N] in
theorem contMDiff_sqD :
    ContMDiff (cornerDomainModel m) (halfDomainModel m) ∞ (sqD (N := N)) := by
  have r : ContMDiff (cornerDomainModel m) 𝓘(ℝ) ∞
      fun c : (N × unitInterval) × unitInterval => (c.1.2 : ℝ) :=
    (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp
      (contMDiff_snd.comp contMDiff_fst)
  have t : ContMDiff (cornerDomainModel m) 𝓘(ℝ) ∞
      fun c : (N × unitInterval) × unitInterval => (c.2 : ℝ) :=
    (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp contMDiff_snd
  refine ((contMDiff_fst.comp contMDiff_fst).prodMk ((r.pow 2).sub (t.pow 2))).prodMk ?_
  exact Collaring.contMDiffOn_atTime.comp_contMDiff ((contMDiff_const.mul r).mul t)
    fun c => mul_nonneg (mul_nonneg zero_le_two c.1.2.2.1) c.2.2.1

omit [IsManifold (closedModel m) ∞ N] in
theorem contMDiffAt_rootC {y : (N × ℝ) × Collaring.Time} (h : y ∈ halfDisc)
    (ho : ∀ n, y ≠ originD n) :
    ContMDiffAt (halfDomainModel m) (cornerDomainModel m) ∞ (rootC (N := N)) y := by
  have ne : (y.1.2, Collaring.time y.2) ≠ (0 : ℝ × ℝ) := fun e =>
    ho y.1.1 (origin_of_root (congrArg Prod.fst e) (congrArg Prod.snd e))
  set l : (N × ℝ) × Collaring.Time → ℝ × ℝ := fun y => (y.1.2, Collaring.time y.2) with hl
  have ls : ContMDiff (halfDomainModel m) 𝓘(ℝ, ℝ × ℝ) ∞ l :=
    (contMDiff_snd.comp contMDiff_fst).prodMk_space (Collaring.contMDiff_time.comp contMDiff_snd)
  have rs : ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ => (rootR p.1 p.2, rootT p.1 p.2))
      {q | 0 ≤ q.2} (l y) := contDiffWithinAt_root (Collaring.time_nonneg y.2) ne
  have comp : ContMDiffAt (halfDomainModel m) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun y => (rootR (l y).1 (l y).2, rootT (l y).1 (l y).2)) y := by
    have := rs.contMDiffWithinAt.comp y (ls.contMDiffAt.contMDiffWithinAt (s := univ))
      fun z _ => Collaring.time_nonneg z.2
    exact contMDiffWithinAt_univ.1 this
  have pj : ∀ {f : (N × ℝ) × Collaring.Time → ℝ},
      ContMDiffAt (halfDomainModel m) 𝓘(ℝ) ∞ f y → f y ∈ Ico (0 : ℝ) 1 →
      (∀ᶠ z in 𝓝 y, 0 ≤ f z) →
      ContMDiffAt (halfDomainModel m) (𝓡∂ 1) ∞ (fun z => projIcc (0 : ℝ) 1 zero_le_one (f z)) y := by
    intro f hf h1 h0
    have hm : ∀ᶠ z in 𝓝 y, f z ∈ Icc (0 : ℝ) 1 :=
      (h0.and (hf.continuousAt.eventually (gt_mem_nhds h1.2))).mono fun z hz => ⟨hz.1, hz.2.le⟩
    have hp : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (f y) :=
      (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)) _ ⟨h1.1, h1.2.le⟩
    have := hp.comp y (hf.contMDiffWithinAt (s := {z | f z ∈ Icc (0 : ℝ) 1}))
      fun z hz => hz
    exact this.contMDiffAt hm
  have r1 : ContMDiffAt (halfDomainModel m) 𝓘(ℝ) ∞ (fun y => rootR (l y).1 (l y).2) y :=
    (contDiff_fst.contMDiff.contMDiffAt).comp y comp
  have r2 : ContMDiffAt (halfDomainModel m) 𝓘(ℝ) ∞ (fun y => rootT (l y).1 (l y).2) y :=
    (contDiff_snd.contMDiff.contMDiffAt).comp y comp
  refine (contMDiffAt_fst.comp y contMDiffAt_fst |>.prodMk
    (pj r1 ⟨rootR_nonneg _ _, h.1⟩ (Eventually.of_forall fun _ => rootR_nonneg _ _))).prodMk
    (pj r2 ⟨rootT_nonneg _ _, h.2⟩ (Eventually.of_forall fun _ => rootT_nonneg _ _))

end Domains

theorem exists_partialDiffeomorph_of_localDiffeoAt {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
    [ChartedSpace H' M'] {f : M → M'} {x : M} (h : IsLocalDiffeomorphAt I J ∞ f x) :
    ∃ ψ : PartialDiffeomorph I J M M' ∞, x ∈ ψ.source ∧ EqOn f ψ ψ.source := by
  refine ⟨h.localInverse.symm, h.localInverse_mem_target, fun z hz => ?_⟩
  have h₁ : h.localInverse.symm z ∈ h.localInverse.source := h.localInverse.symm.map_source' hz
  have h₂ : h.localInverse (h.localInverse.symm z) = z := h.localInverse.right_inv' hz
  have h₃ := h.localInverse_right_inv h₁
  rw [h₂] at h₃
  exact h₃

theorem isLocalDiffeomorphAt_congr' {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
    [ChartedSpace H' M'] {f g : M → M'} {x : M} (h : IsLocalDiffeomorphAt I J ∞ f x)
    (he : ∀ᶠ z in 𝓝 x, f z = g z) : IsLocalDiffeomorphAt I J ∞ g x := by
  obtain ⟨ψ, hx, hψ⟩ := exists_partialDiffeomorph_of_localDiffeoAt h
  obtain ⟨U, hU, Uo, xU⟩ := eventually_nhds_iff.1 he
  set r := ψ.toOpenPartialHomeomorph.restrOpen U Uo with hr
  have eq : EqOn g ψ (ψ.source ∩ U) := fun z hz => (hU z hz.2).symm.trans (hψ hz.1)
  let χ : PartialDiffeomorph I J M M' ∞ := {
    toFun := g
    invFun := ψ.invFun
    source := ψ.source ∩ U
    target := r.target
    map_source' := fun z hz => by
      rw [eq hz]
      exact r.map_source hz
    map_target' := fun w hw => r.map_target hw
    left_inv' := fun z hz => by
      rw [eq hz]
      exact ψ.left_inv' hz.1
    right_inv' := fun w hw => by
      have m : ψ.invFun w ∈ ψ.source ∩ U := r.map_target hw
      rw [eq m]
      exact ψ.right_inv' hw.1
    open_source := r.open_source
    open_target := r.open_target
    contMDiffOn_toFun := (ψ.contMDiffOn_toFun.mono fun z hz => hz.1).congr eq
    contMDiffOn_invFun := ψ.contMDiffOn_invFun.mono fun z hz => hz.1 }
  exact χ.isLocalDiffeomorphAt I J ∞ ⟨hx, xU⟩

def modelEmbeddingOfEquiv {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} (φ : DiffStructure.ModelEquiv I J) :
    ModelEmbedding I J where
  toOpenPartialHomeomorph := φ.base.toOpenPartialHomeomorph
  source_eq := rfl
  smooth := fun z => by
    refine contMDiffAt_of_model J ?_
    have e : (fun z => J (φ.base.toOpenPartialHomeomorph z)) = fun z => φ.linear (I z) :=
      funext fun z => φ.comm z
    rw [e]
    exact φ.linear.toContinuousLinearMap.contMDiff.contMDiffAt.comp z I.contMDiff.contMDiffAt
  smooth_symm := fun z _ => by
    refine (contMDiffAt_of_model I ?_).contMDiffWithinAt
    have e : (fun z => I (φ.base.toOpenPartialHomeomorph.symm z)) =
        fun z => φ.linear.symm (J z) := funext fun z => by
      change I (φ.base.symm z) = φ.linear.symm (J z)
      refine φ.linear.injective ?_
      rw [φ.linear.apply_symm_apply, ← φ.comm, φ.base.apply_symm_apply]
    rw [e]
    exact φ.linear.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp z J.contMDiff.contMDiffAt

def cornerDomainEquiv (m : ℕ) :
    DiffStructure.ModelEquiv (cornerDomainModel m) (cobordismModel (m + 1)) where
  base := (HomotopySphere.halfSpaceProdHomeomorph m).prodCongr (Homeomorph.refl (EuclideanHalfSpace 1))
  linear := (HomotopySphere.vectorProdLinearEquiv m).prodCongr
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)))
  comm x := by
    refine Prod.ext ?_ rfl
    refine funext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl

def expEmbedding (m : ℕ) : ModelEmbedding (manifoldModel (m + 2)) (cobordismModel (m + 1)) where
  toFun y := (⟨Fin.init y.1, fun i hi => y.2 i.castSucc hi⟩,
    ⟨WithLp.toLp 2 fun _ => Real.exp (y.1 (Fin.last (m + 1))), (Real.exp_pos _).le⟩)
  invFun z := ⟨Fin.snoc (α := fun _ => ℝ) z.1.1 (Real.log (z.2.1 0)), fun i hi => by
    have e : i = Fin.castSucc 0 := Fin.ext hi
    rw [e, Fin.snoc_castSucc]
    exact z.1.2 0 rfl⟩
  source := univ
  target := {z | 0 < z.2.1 0}
  map_source' y _ := Real.exp_pos _
  map_target' _ _ := mem_univ _
  left_inv' y _ := by
    refine Subtype.ext ?_
    change Fin.snoc (α := fun _ => ℝ) (Fin.init y.1) (Real.log (Real.exp (y.1 (Fin.last (m + 1))))) =
      y.1
    rw [Real.log_exp, Fin.snoc_init_self]
  right_inv' z hz := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (PiLp.ext fun i => ?_))
    · change Fin.init (Fin.snoc (α := fun _ => ℝ) z.1.1 (Real.log (z.2.1 0)) : Fin (m + 2) → ℝ) =
        z.1.1
      exact Fin.init_snoc (α := fun _ => ℝ) _ _
    · change Real.exp ((Fin.snoc (α := fun _ => ℝ) z.1.1 (Real.log (z.2.1 0)) : Fin (m + 2) → ℝ)
        (Fin.last (m + 1))) = z.2.1 i
      rw [Fin.snoc_last, Subsingleton.elim i 0]
      exact Real.exp_log hz
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd))
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.prodMk (Continuous.subtype_mk
      (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_subtype_val) _)
      (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
        Real.continuous_exp.comp ((continuous_apply _).comp continuous_subtype_val))) _))
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have t : Continuous fun z : {z : ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1) |
        0 < z.2.1 0} => z.1.2.1 0 := (PiLp.continuous_apply 2 _ 0).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    refine Continuous.subtype_mk (Continuous.finSnoc (A := fun _ => ℝ) ?_ ?_) _
    · exact continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    · exact t.log fun z => z.2.ne'
  source_eq := rfl
  smooth := fun y => by
    refine contMDiffAt_of_model (cobordismModel (m + 1)) ?_
    have h : ContDiff ℝ ∞ fun v : Fin (m + 2) → ℝ => ((Fin.init v : Fin (m + 1) → ℝ),
        WithLp.toLp 2 fun _ : Fin 1 => Real.exp (v (Fin.last (m + 1)))) :=
      (contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id i.castSucc).prodMk
        (contDiff_euclidean.2 fun _ => Real.contDiff_exp.comp (contDiff_pi.1 contDiff_id _))
    exact h.contMDiff.contMDiffAt.comp y (manifoldModel (m + 2)).contMDiff.contMDiffAt
  smooth_symm := fun z hz => by
    refine (contMDiffAt_of_model (manifoldModel (m + 2)) ?_).contMDiffWithinAt
    have h : ContDiffOn ℝ ∞ (fun p : Model m => (Fin.snoc (α := fun _ => ℝ) p.1
        (Real.log (p.2 0)) : Fin (m + 2) → ℝ)) {p | 0 < p.2 0} := by
      refine contDiffOn_pi.2 fun i => ?_
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact (show ContDiffOn ℝ ∞ (fun p : Model m => p.2 0) {p | 0 < p.2 0} from
          ((contDiff_euclidean.1 contDiff_id 0).comp contDiff_snd).contDiffOn).log
            fun p hp => hp.ne'
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact ((contDiff_pi.1 contDiff_id i).comp contDiff_fst).contDiffOn
    have o : IsOpen {p : Model m | 0 < p.2 0} := isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
    exact ((h.contDiffAt (o.mem_nhds hz)).contMDiffAt).comp z
      (cobordismModel (m + 1)).contMDiff.contMDiffAt

theorem isOpen_image_of_localDiffeoAt {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
    [ChartedSpace H' M'] {f : M → M'} {O : Set M} (hO : IsOpen O)
    (hf : ∀ x ∈ O, IsLocalDiffeomorphAt I J ∞ f x) : IsOpen (f '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ψ, hψ, he⟩ := exists_partialDiffeomorph_of_localDiffeoAt (hf x hx)
  have h := ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (ψ.open_source.inter hO) inter_subset_left
  refine mem_of_superset (h.mem_nhds ⟨x, ⟨hψ, hx⟩, (he hψ).symm⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hz.2, he hz.1⟩

section Straighten

variable {m : ℕ} {N : Type u} [TopologicalSpace N] [CompactSpace N]
  [ChartedSpace (Fin m → ℝ) N] [IsManifold (closedModel m) ∞ N] {X : Type u} [TopologicalSpace X]
  [T2Space X] [ChartedSpace (ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1)) X]
  [IsManifold (cobordismModel (m + 1)) ∞ X]

theorem exists_straightening (κ : (N × unitInterval) × unitInterval → X) (hκc : Continuous κ)
    (hκ : ∀ c ∈ cornerQuad,
      IsLocalDiffeomorphAt (cornerDomainModel m) (cobordismModel (m + 1)) ∞ κ c)
    (hκi : InjOn κ cornerQuad)
    (hcorner : ∀ x : X, IsCorner (n := m + 1) x → ∃ n, κ (originC n) = x) :
    ∃ (_ : ChartedSpace (ManifoldHalfSpace (m + 2)) X) (_ : IsManifold (manifoldModel (m + 2)) ∞ X),
      (∀ x : X, (∀ n, κ (originC n) ≠ x) →
        IsLocalDiffeomorphAt (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞ (id : X → X) x) ∧
      ∀ y ∈ halfDisc, IsLocalDiffeomorphAt (halfDomainModel m) (manifoldModel (m + 2)) ∞
        (fun y => κ (rootC y)) y := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have originClosed : IsClosed (range fun n : N => κ (originC n)) :=
    (isCompact_range (hκc.comp ((continuous_id.prodMk continuous_const).prodMk
      continuous_const))).isClosed
  set A : Opens X := ⟨(range fun n : N => κ (originC n))ᶜ, originClosed.isOpen_compl⟩ with hA
  have nc : ∀ x : A, chartAt (ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1)) x x ∈
      (sqModel m).source := by
    rintro x ⟨h₁, h₂⟩
    have h := Novikov.WallSurgery.Normal.isCorner_of_chart (W := X)
      (e := chartAt (ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1)) x.1)
      (IsManifold.chart_mem_maximalAtlas x.1) (mem_chart_source _ x.1) h₁ h₂
    obtain ⟨n, hx⟩ := hcorner x.1 h
    exact x.2 ⟨n, hx⟩
  set D : Opens ((N × ℝ) × Collaring.Time) := ⟨halfDisc, isOpen_halfDisc⟩ with hD
  set ρ : ModelEmbedding (halfDomainModel m) (manifoldModel (m + 2)) :=
    modelEmbeddingOfEquiv (EndCobordism.cornerEquiv m) with hρ
  have sq : ContMDiffOn (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞ (sqModel m)
      (sqModel m).source := (contMDiff_sqFun m).contMDiffOn
  have sq' : ContMDiffOn (manifoldModel (m + 2)) (cobordismModel (m + 1)) ∞ (sqModel m).symm
      (sqModel m).target := contMDiffOn_rootFun m
  have iA : IsManifold (manifoldModel (m + 2)) ∞ (Rechart (sqModel m) A nc) :=
    isManifold_rechart (I₀ := cobordismModel (m + 1)) sq sq'
  set j : Rechart (sqModel m) A nc → X := fun a => (ofRechart a : A).1 with hj
  set j' : Recharted ρ D → X := fun y => κ (rootC (ofRecharted ρ D y).1) with hj'
  have jo : IsOpenEmbedding j := A.isOpen.isOpenEmbedding_subtypeVal
  have j'o : IsOpenEmbedding j' := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (fun y y' e => ?_) (fun O hO => ?_)
    · exact hκc.comp (continuous_rootC.comp continuous_subtype_val)
    · have h := hκi (rootC_mem (ofRecharted ρ D y).2) (rootC_mem (ofRecharted ρ D y').2) e
      have h' := congrArg sqD h
      rw [sqD_rootC (ofRecharted ρ D y).2, sqD_rootC (ofRecharted ρ D y').2] at h'
      exact Subtype.ext h'
    · have hO' : IsOpen ((Subtype.val : D → (N × ℝ) × Collaring.Time) '' O) :=
        D.isOpen.isOpenMap_subtype_val _ hO
      have e : j' '' O = κ '' (cornerQuad ∩ sqD ⁻¹' (Subtype.val '' (show Set D from O))) := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨rootC y.1, ⟨rootC_mem y.2, ?_⟩, rfl⟩
          change sqD (rootC y.1) ∈ Subtype.val '' (show Set D from O)
          rw [sqD_rootC y.2]
          exact mem_image_of_mem _ hy
        · rintro ⟨c, ⟨-, y, hy, hyc⟩, rfl⟩
          refine ⟨y, hy, ?_⟩
          change κ (rootC y.1) = κ c
          rw [hyc, rootC_sqD]
      rw [e]
      exact isOpen_image_of_localDiffeoAt (isOpen_cornerQuad.inter (hO'.preimage continuous_sqD))
        fun c hc => hκ c hc.1
  have cover : range j ∪ range j' = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A
    · exact Or.inl ⟨(⟨x, hx⟩ : A), rfl⟩
    obtain ⟨n, rfl⟩ := not_not.1 hx
    refine Or.inr ⟨(⟨originD n, originD_mem n⟩ : D), ?_⟩
    change κ (rootC (originD n)) = κ (originC n)
    rw [rootC_originD]
  have vr : ContMDiff (manifoldModel (m + 2)) (cobordismModel (m + 1)) ∞
      (ofRechart : Rechart (sqModel m) A nc → A) := contMDiff_ofRechart (I₀ := cobordismModel (m + 1))
    sq'
  have tr : ContMDiff (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞
      (toRechart : A → Rechart (sqModel m) A nc) := contMDiff_toRechart sq
  have o₁ : SmoothlyOverlaps (manifoldModel (m + 2)) j j' := by
    intro x y e
    set p := rootC (ofRecharted ρ D y).1 with hp
    have pq : p ∈ cornerQuad := rootC_mem (ofRecharted ρ D y).2
    have hl := hκ p pq
    set σ := hl.localInverse with hσ
    have ex : (ofRechart x : A).1 = κ p := e
    have hmem : (ofRechart x : A).1 ∈ σ.source := ex ▸ hl.localInverse_mem_source
    have σx : σ (ofRechart x : A).1 = p := by
      rw [ex]
      exact hl.localInverse_left_inv hl.localInverse_mem_target
    set F : Rechart (sqModel m) A nc → (N × ℝ) × Collaring.Time :=
      fun a => sqD (σ (ofRechart a : A).1) with hF
    have Fx : F x = (ofRecharted ρ D y).1 := by
      change sqD (σ (ofRechart x : A).1) = _
      rw [σx, hp, sqD_rootC (ofRecharted ρ D y).2]
    have FxD : F x ∈ D := Fx ▸ (ofRecharted ρ D y).2
    have Fs : ContMDiffAt (manifoldModel (m + 2)) (halfDomainModel m) ∞ F x := by
      have h₁ : ContMDiffAt (manifoldModel (m + 2)) (cobordismModel (m + 1)) ∞
          (fun a : Rechart (sqModel m) A nc => (ofRechart a : A).1) x :=
        (contMDiff_subtype_val.comp vr).contMDiffAt
      have h₂ : ContMDiffAt (cobordismModel (m + 1)) (cornerDomainModel m) ∞ σ
          (ofRechart x : A).1 :=
        hl.contMDiffOn_localInverse.contMDiffAt (σ.open_source.mem_nhds hmem)
      exact contMDiff_sqD.contMDiffAt.comp x (h₂.comp x h₁)
    set y₀ : D := ofRecharted ρ D y with hy₀
    refine ⟨fun a => toRecharted ρ D (liftTo D y₀ F a), ?_, ?_⟩
    · exact ((contMDiff_toRecharted ρ D).contMDiffAt).comp x (contMDiffAt_liftTo D y₀ Fs FxD)
    · have h₁ : ∀ᶠ a in 𝓝 x, (ofRechart a : A).1 ∈ σ.source :=
        (continuous_subtype_val.comp vr.continuous).continuousAt.preimage_mem_nhds
          (σ.open_source.mem_nhds hmem)
      have h₂ : ∀ᶠ a in 𝓝 x, F a ∈ D := Fs.continuousAt.preimage_mem_nhds (D.isOpen.mem_nhds FxD)
      filter_upwards [h₁, h₂] with a a₁ a₂
      have e : (ofRecharted ρ D (toRecharted ρ D (liftTo D y₀ F a))).1 = F a := by
        change ((if h : F a ∈ D then (⟨F a, h⟩ : D) else y₀ : D) : (N × ℝ) × Collaring.Time) = F a
        rw [dite_eq_left a₂]
      change κ (rootC (ofRecharted ρ D (toRecharted ρ D (liftTo D y₀ F a))).1) = (ofRechart a : A).1
      rw [e]
      change κ (rootC (sqD (σ (ofRechart a : A).1))) = _
      rw [rootC_sqD]
      exact hl.localInverse_right_inv a₁
  have o₂ : SmoothlyOverlaps (manifoldModel (m + 2)) j' j := by
    intro y x e
    have ex : κ (rootC (ofRecharted ρ D y).1) = (ofRechart x : A).1 := e
    have ne : ∀ n, (ofRecharted ρ D y).1 ≠ originD n := fun n h => (ofRechart x : A).2 ⟨n, by
      rw [← ex, h, rootC_originD]⟩
    set F : Recharted ρ D → X := fun y => κ (rootC (ofRecharted ρ D y).1) with hF
    have FxA : F y ∈ A := by
      change κ (rootC (ofRecharted ρ D y).1) ∈ A
      rw [ex]
      exact (ofRechart x : A).2
    have Fs : ContMDiffAt (manifoldModel (m + 2)) (cobordismModel (m + 1)) ∞ F y := by
      have h₁ : ContMDiffAt (manifoldModel (m + 2)) (halfDomainModel m) ∞
          (fun y => (ofRecharted ρ D y).1) y :=
        (contMDiff_subtype_val.comp (contMDiff_ofRecharted ρ D)).contMDiffAt
      have h₂ := contMDiffAt_rootC (m := m) (ofRecharted ρ D y).2 ne
      exact (hκ _ (rootC_mem (ofRecharted ρ D y).2)).contMDiffAt.comp y (h₂.comp y h₁)
    set x₀ : A := ofRechart x with hx₀
    refine ⟨fun a => toRechart (liftTo A x₀ F a), ?_, ?_⟩
    · exact tr.contMDiffAt.comp y (contMDiffAt_liftTo A x₀ Fs FxA)
    · have h : ∀ᶠ a in 𝓝 y, F a ∈ A := Fs.continuousAt.preimage_mem_nhds (A.isOpen.mem_nhds FxA)
      filter_upwards [h] with a ha
      change ((if h : F a ∈ A then (⟨F a, h⟩ : A) else x₀ : A) : X) = F a
      rw [dite_eq_left ha]
  obtain ⟨cs, sm, hl, hr⟩ := exists_isManifold_of_two (I := manifoldModel (m + 2)) jo j'o cover o₁ o₂
  refine ⟨cs, sm, fun x hx => ?_, fun y hy => ?_⟩
  · have xA : x ∈ A := fun ⟨n, h⟩ => hx n h
    have hv := Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_val
      (J := cobordismModel (m + 1)) A ⟨x, xA⟩
    have t : IsLocalDiffeomorphAt (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞
        (toRechart : A → Rechart (sqModel m) A nc) (hv.localInverse x) := by
      let Φ : PartialDiffeomorph (cobordismModel (m + 1)) (manifoldModel (m + 2)) A
          (Rechart (sqModel m) A nc) ∞ := {
        toFun := toRechart
        invFun := ofRechart
        source := univ
        target := univ
        map_source' := fun _ _ => mem_univ _
        map_target' := fun _ _ => mem_univ _
        left_inv' := fun _ _ => rfl
        right_inv' := fun _ _ => rfl
        open_source := isOpen_univ
        open_target := isOpen_univ
        contMDiffOn_toFun := tr.contMDiffOn
        contMDiffOn_invFun := vr.contMDiffOn }
      exact Φ.isLocalDiffeomorphAt _ _ ∞ (mem_univ _)
    have h₁ := IsLocalDiffeomorphAt.comp (hf := hv.localInverse_isLocalDiffeomorphAt) (hg := t)
    have h₂ := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := hl _)
    obtain ⟨ψ, hψ, he⟩ := exists_partialDiffeomorph_of_localDiffeoAt h₂
    have eq : ∀ᶠ z in 𝓝 x, ψ z = z := by
      filter_upwards [ψ.open_source.mem_nhds hψ,
        hv.localInverse.open_source.mem_nhds hv.localInverse_mem_source] with z hz hz'
      rw [← he hz]
      change ((hv.localInverse z : A) : X) = z
      exact hv.localInverse_right_inv hz'
    have h₃ : IsLocalDiffeomorphAt (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞ ψ x :=
      ψ.isLocalDiffeomorphAt _ _ ∞ hψ
    exact isLocalDiffeomorphAt_congr' h₃ eq
  · have hv := Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_val
      (J := halfDomainModel m) D ⟨y, hy⟩
    have t : IsLocalDiffeomorphAt (halfDomainModel m) (manifoldModel (m + 2)) ∞
        (toRecharted ρ D) (hv.localInverse y) := by
      let Φ : PartialDiffeomorph (halfDomainModel m) (manifoldModel (m + 2)) D
          (Recharted ρ D) ∞ := {
        toFun := toRecharted ρ D
        invFun := ofRecharted ρ D
        source := univ
        target := univ
        map_source' := fun _ _ => mem_univ _
        map_target' := fun _ _ => mem_univ _
        left_inv' := fun _ _ => rfl
        right_inv' := fun _ _ => rfl
        open_source := isOpen_univ
        open_target := isOpen_univ
        contMDiffOn_toFun := (contMDiff_toRecharted ρ D).contMDiffOn
        contMDiffOn_invFun := (contMDiff_ofRecharted ρ D).contMDiffOn }
      exact Φ.isLocalDiffeomorphAt _ _ ∞ (mem_univ _)
    have h₁ := IsLocalDiffeomorphAt.comp (hf := hv.localInverse_isLocalDiffeomorphAt) (hg := t)
    have h₂ := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := hr _)
    obtain ⟨ψ, hψ, he⟩ := exists_partialDiffeomorph_of_localDiffeoAt h₂
    have eq : ∀ᶠ z in 𝓝 y, ψ z = κ (rootC z) := by
      filter_upwards [ψ.open_source.mem_nhds hψ,
        hv.localInverse.open_source.mem_nhds hv.localInverse_mem_source] with z hz hz'
      rw [← he hz]
      change κ (rootC ((hv.localInverse z : D) : (N × ℝ) × Collaring.Time)) = κ (rootC z)
      rw [show ((hv.localInverse z : D) : (N × ℝ) × Collaring.Time) = z from
        hv.localInverse_right_inv hz']
    exact isLocalDiffeomorphAt_congr' (ψ.isLocalDiffeomorphAt _ _ ∞ hψ) eq

end Straighten

section Unstraighten

variable {m : ℕ} {N : Type u} [TopologicalSpace N] [CompactSpace N]
  [ChartedSpace (Fin m → ℝ) N] [IsManifold (closedModel m) ∞ N] {X : Type u} [TopologicalSpace X]
  [T2Space X] [ChartedSpace (ManifoldHalfSpace (m + 2)) X] [IsManifold (manifoldModel (m + 2)) ∞ X]

theorem exists_unstraightening (κ : (N × ℝ) × Collaring.Time → X) (hκc : ContinuousOn κ halfDisc)
    (hκ : ∀ y ∈ halfDisc,
      IsLocalDiffeomorphAt (halfDomainModel m) (manifoldModel (m + 2)) ∞ κ y)
    (hκi : InjOn κ halfDisc) (hκo : Continuous fun n : N => κ (originD n)) :
    ∃ (_ : ChartedSpace (ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1)) X)
      (_ : IsManifold (cobordismModel (m + 1)) ∞ X),
      (∀ x : X, (∀ n, κ (originD n) ≠ x) →
        IsLocalDiffeomorphAt (manifoldModel (m + 2)) (cobordismModel (m + 1)) ∞ (id : X → X) x) ∧
      ∀ c ∈ cornerQuad, IsLocalDiffeomorphAt (cornerDomainModel m) (cobordismModel (m + 1)) ∞
        (fun c => κ (sqD c)) c := by
  classical
  have originClosed : IsClosed (range fun n : N => κ (originD n)) := (isCompact_range hκo).isClosed
  set A : Opens X := ⟨(range fun n : N => κ (originD n))ᶜ, originClosed.isOpen_compl⟩ with hA
  set D : Opens ((N × unitInterval) × unitInterval) := ⟨cornerQuad, isOpen_cornerQuad⟩ with hD
  set e := expEmbedding m with he
  set ρ : ModelEmbedding (cornerDomainModel m) (cobordismModel (m + 1)) :=
    modelEmbeddingOfEquiv (cornerDomainEquiv m) with hρ
  set j : Recharted e A → X := fun a => (ofRecharted e A a).1 with hj
  set j' : Recharted ρ D → X := fun c => κ (sqD (ofRecharted ρ D c).1) with hj'
  have jo : IsOpenEmbedding j := A.isOpen.isOpenEmbedding_subtypeVal
  have j'o : IsOpenEmbedding j' := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (fun y y' h => ?_) (fun O hO => ?_)
    · exact hκc.comp_continuous (continuous_sqD.comp continuous_subtype_val)
        fun c => sqD_mem c.2
    · have h' := hκi (sqD_mem (ofRecharted ρ D y).2) (sqD_mem (ofRecharted ρ D y').2) h
      have h'' := congrArg rootC h'
      rw [rootC_sqD, rootC_sqD] at h''
      exact Subtype.ext h''
    · have hO' : IsOpen ((Subtype.val : D → (N × unitInterval) × unitInterval) '' O) :=
        D.isOpen.isOpenMap_subtype_val _ hO
      have e : j' '' O = κ '' (halfDisc ∩ rootC ⁻¹' (Subtype.val '' (show Set D from O))) := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨sqD y.1, ⟨sqD_mem y.2, ?_⟩, rfl⟩
          change rootC (sqD y.1) ∈ Subtype.val '' (show Set D from O)
          rw [rootC_sqD]
          exact mem_image_of_mem _ hy
        · rintro ⟨z, ⟨hz, y, hy, hyc⟩, rfl⟩
          refine ⟨y, hy, ?_⟩
          change κ (sqD y.1) = κ z
          rw [hyc, sqD_rootC hz]
      rw [e]
      exact isOpen_image_of_localDiffeoAt (isOpen_halfDisc.inter (hO'.preimage continuous_rootC))
        fun y hy => hκ y hy.1
  have cover : range j ∪ range j' = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A
    · exact Or.inl ⟨(⟨x, hx⟩ : A), rfl⟩
    obtain ⟨n, rfl⟩ := not_not.1 hx
    refine Or.inr ⟨(⟨originC n, originC_mem n⟩ : D), ?_⟩
    change κ (sqD (originC n)) = κ (originD n)
    rw [sqD_originC]
  have vr : ContMDiff (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞ (ofRecharted e A) :=
    contMDiff_ofRecharted e A
  have tr : ContMDiff (manifoldModel (m + 2)) (cobordismModel (m + 1)) ∞ (toRecharted e A) :=
    contMDiff_toRecharted e A
  have o₁ : SmoothlyOverlaps (cobordismModel (m + 1)) j j' := by
    intro x y h
    set p := sqD (ofRecharted ρ D y).1 with hp
    have pq : p ∈ halfDisc := sqD_mem (ofRecharted ρ D y).2
    have hl := hκ p pq
    set σ := hl.localInverse with hσ
    have ex : (ofRecharted e A x).1 = κ p := h
    have hmem : (ofRecharted e A x).1 ∈ σ.source := ex ▸ hl.localInverse_mem_source
    have σx : σ (ofRecharted e A x).1 = p := by
      rw [ex]
      exact hl.localInverse_left_inv hl.localInverse_mem_target
    have ne : ∀ n, p ≠ originD n := fun n h' => (ofRecharted e A x).2 ⟨n, by rw [ex, h']⟩
    set F : Recharted e A → (N × unitInterval) × unitInterval :=
      fun a => rootC (σ (ofRecharted e A a).1) with hF
    have Fx : F x = (ofRecharted ρ D y).1 := by
      change rootC (σ (ofRecharted e A x).1) = _
      rw [σx, hp, rootC_sqD]
    have FxD : F x ∈ D := Fx ▸ (ofRecharted ρ D y).2
    have Fs : ContMDiffAt (cobordismModel (m + 1)) (cornerDomainModel m) ∞ F x := by
      have h₁ : ContMDiffAt (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞
          (fun a => (ofRecharted e A a).1) x := (contMDiff_subtype_val.comp vr).contMDiffAt
      have h₂ : ContMDiffAt (manifoldModel (m + 2)) (halfDomainModel m) ∞ σ
          (ofRecharted e A x).1 :=
        hl.contMDiffOn_localInverse.contMDiffAt (σ.open_source.mem_nhds hmem)
      have h₃ : ContMDiffAt (halfDomainModel m) (cornerDomainModel m) ∞ rootC
          (σ (ofRecharted e A x).1) := by
        rw [σx]
        exact contMDiffAt_rootC pq ne
      exact h₃.comp x (h₂.comp x h₁)
    set y₀ : D := ofRecharted ρ D y with hy₀
    refine ⟨fun a => toRecharted ρ D (liftTo D y₀ F a), ?_, ?_⟩
    · exact ((contMDiff_toRecharted ρ D).contMDiffAt).comp x (contMDiffAt_liftTo D y₀ Fs FxD)
    · have h₁ : ∀ᶠ a in 𝓝 x, (ofRecharted e A a).1 ∈ σ.source :=
        (continuous_subtype_val.comp vr.continuous).continuousAt.preimage_mem_nhds
          (σ.open_source.mem_nhds hmem)
      have h₂ : ∀ᶠ a in 𝓝 x, F a ∈ D := Fs.continuousAt.preimage_mem_nhds (D.isOpen.mem_nhds FxD)
      have h₃ : ∀ᶠ a in 𝓝 x, σ (ofRecharted e A a).1 ∈ halfDisc := by
        have c : ContinuousAt (fun a => σ (ofRecharted e A a).1) x :=
          (hl.contMDiffOn_localInverse.contMDiffAt
            (σ.open_source.mem_nhds hmem)).continuousAt.comp
            (continuous_subtype_val.comp vr.continuous).continuousAt
        exact c.preimage_mem_nhds (isOpen_halfDisc.mem_nhds (σx ▸ pq))
      filter_upwards [h₁, h₂, h₃] with a a₁ a₂ a₃
      have e' : (ofRecharted ρ D (toRecharted ρ D (liftTo D y₀ F a))).1 = F a := by
        change ((if h : F a ∈ D then (⟨F a, h⟩ : D) else y₀ : D) :
          (N × unitInterval) × unitInterval) = F a
        rw [dite_eq_left a₂]
      change κ (sqD (ofRecharted ρ D (toRecharted ρ D (liftTo D y₀ F a))).1) =
        (ofRecharted e A a).1
      rw [e']
      change κ (sqD (rootC (σ (ofRecharted e A a).1))) = _
      rw [sqD_rootC a₃]
      exact hl.localInverse_right_inv a₁
  have o₂ : SmoothlyOverlaps (cobordismModel (m + 1)) j' j := by
    intro y x h
    have ex : κ (sqD (ofRecharted ρ D y).1) = (ofRecharted e A x).1 := h
    set F : Recharted ρ D → X := fun y => κ (sqD (ofRecharted ρ D y).1) with hF
    have FxA : F y ∈ A := by
      change κ (sqD (ofRecharted ρ D y).1) ∈ A
      rw [ex]
      exact (ofRecharted e A x).2
    have Fs : ContMDiffAt (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞ F y := by
      have h₁ : ContMDiffAt (cobordismModel (m + 1)) (cornerDomainModel m) ∞
          (fun y => (ofRecharted ρ D y).1) y :=
        (contMDiff_subtype_val.comp (contMDiff_ofRecharted ρ D)).contMDiffAt
      exact (hκ _ (sqD_mem (ofRecharted ρ D y).2)).contMDiffAt.comp y
        (contMDiff_sqD.contMDiffAt.comp y h₁)
    set x₀ : A := ofRecharted e A x with hx₀
    refine ⟨fun a => toRecharted e A (liftTo A x₀ F a), ?_, ?_⟩
    · exact tr.contMDiffAt.comp y (contMDiffAt_liftTo A x₀ Fs FxA)
    · have h' : ∀ᶠ a in 𝓝 y, F a ∈ A := Fs.continuousAt.preimage_mem_nhds (A.isOpen.mem_nhds FxA)
      filter_upwards [h'] with a ha
      change ((if h : F a ∈ A then (⟨F a, h⟩ : A) else x₀ : A) : X) = F a
      rw [dite_eq_left ha]
  obtain ⟨cs, sm, hl, hr⟩ := exists_isManifold_of_two (I := cobordismModel (m + 1)) jo j'o cover o₁ o₂
  refine ⟨cs, sm, fun x hx => ?_, fun c hc => ?_⟩
  · have xA : x ∈ A := fun ⟨n, h⟩ => hx n h
    have hv := Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_val
      (J := manifoldModel (m + 2)) A ⟨x, xA⟩
    have t : IsLocalDiffeomorphAt (manifoldModel (m + 2)) (cobordismModel (m + 1)) ∞
        (toRecharted e A) (hv.localInverse x) := by
      let Φ : PartialDiffeomorph (manifoldModel (m + 2)) (cobordismModel (m + 1)) A
          (Recharted e A) ∞ := {
        toFun := toRecharted e A
        invFun := ofRecharted e A
        source := univ
        target := univ
        map_source' := fun _ _ => mem_univ _
        map_target' := fun _ _ => mem_univ _
        left_inv' := fun _ _ => rfl
        right_inv' := fun _ _ => rfl
        open_source := isOpen_univ
        open_target := isOpen_univ
        contMDiffOn_toFun := tr.contMDiffOn
        contMDiffOn_invFun := vr.contMDiffOn }
      exact Φ.isLocalDiffeomorphAt _ _ ∞ (mem_univ _)
    have h₁ := IsLocalDiffeomorphAt.comp (hf := hv.localInverse_isLocalDiffeomorphAt) (hg := t)
    have h₂ := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := hl _)
    obtain ⟨ψ, hψ, he'⟩ := exists_partialDiffeomorph_of_localDiffeoAt h₂
    have eq : ∀ᶠ z in 𝓝 x, ψ z = z := by
      filter_upwards [ψ.open_source.mem_nhds hψ,
        hv.localInverse.open_source.mem_nhds hv.localInverse_mem_source] with z hz hz'
      rw [← he' hz]
      change ((hv.localInverse z : A) : X) = z
      exact hv.localInverse_right_inv hz'
    exact isLocalDiffeomorphAt_congr' (ψ.isLocalDiffeomorphAt _ _ ∞ hψ) eq
  · have hv := Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_val
      (J := cornerDomainModel m) D ⟨c, hc⟩
    have t : IsLocalDiffeomorphAt (cornerDomainModel m) (cobordismModel (m + 1)) ∞
        (toRecharted ρ D) (hv.localInverse c) := by
      let Φ : PartialDiffeomorph (cornerDomainModel m) (cobordismModel (m + 1)) D
          (Recharted ρ D) ∞ := {
        toFun := toRecharted ρ D
        invFun := ofRecharted ρ D
        source := univ
        target := univ
        map_source' := fun _ _ => mem_univ _
        map_target' := fun _ _ => mem_univ _
        left_inv' := fun _ _ => rfl
        right_inv' := fun _ _ => rfl
        open_source := isOpen_univ
        open_target := isOpen_univ
        contMDiffOn_toFun := (contMDiff_toRecharted ρ D).contMDiffOn
        contMDiffOn_invFun := (contMDiff_ofRecharted ρ D).contMDiffOn }
      exact Φ.isLocalDiffeomorphAt _ _ ∞ (mem_univ _)
    have h₁ := IsLocalDiffeomorphAt.comp (hf := hv.localInverse_isLocalDiffeomorphAt) (hg := t)
    have h₂ := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := hr _)
    obtain ⟨ψ, hψ, he'⟩ := exists_partialDiffeomorph_of_localDiffeoAt h₂
    have eq : ∀ᶠ z in 𝓝 c, ψ z = κ (sqD z) := by
      filter_upwards [ψ.open_source.mem_nhds hψ,
        hv.localInverse.open_source.mem_nhds hv.localInverse_mem_source] with z hz hz'
      rw [← he' hz]
      change κ (sqD ((hv.localInverse z : D) : (N × unitInterval) × unitInterval)) = κ (sqD z)
      rw [show ((hv.localInverse z : D) : (N × unitInterval) × unitInterval) = z from
        hv.localInverse_right_inv hz']
    exact isLocalDiffeomorphAt_congr' (ψ.isLocalDiffeomorphAt _ _ ∞ hψ) eq

end Unstraighten

def turnIso (m : ℕ) (p q : ℝ) (h : 0 < p ^ 2 + q ^ 2) :
    (((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      (((Fin m → ℝ) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ((z.1.1, (p * z.1.2 + q * z.2 0) • unitUp),
        (p * z.2 0 - q * z.1.2) • unitUp)
      map_add' := fun z w => by
        refine Prod.ext (Prod.ext rfl ?_) ?_
        · change (p * (z.1.2 + w.1.2) + q * (z.2 0 + w.2 0)) • unitUp =
            (p * z.1.2 + q * z.2 0) • unitUp + (p * w.1.2 + q * w.2 0) • unitUp
          rw [← add_smul]
          congr 1
          ring
        · change (p * (z.2 0 + w.2 0) - q * (z.1.2 + w.1.2)) • unitUp =
            (p * z.2 0 - q * z.1.2) • unitUp + (p * w.2 0 - q * w.1.2) • unitUp
          rw [← add_smul]
          congr 1
          ring
      map_smul' := fun c z => by
        refine Prod.ext (Prod.ext rfl ?_) ?_
        · change (p * (c * z.1.2) + q * (c * z.2 0)) • unitUp =
            c • (p * z.1.2 + q * z.2 0) • unitUp
          rw [smul_smul]
          congr 1
          ring
        · change (p * (c * z.2 0) - q * (c * z.1.2)) • unitUp = c • (p * z.2 0 - q * z.1.2) • unitUp
          rw [smul_smul]
          congr 1
          ring
      invFun := fun w => ((w.1.1, (p * w.1.2 0 - q * w.2 0) / (p ^ 2 + q ^ 2)),
        ((q * w.1.2 0 + p * w.2 0) / (p ^ 2 + q ^ 2)) • unitUp)
      left_inv := fun z => by
        have e : ∀ c : ℝ, (c • unitUp) 0 = c := fun c => by
          change c * unitUp 0 = c
          rw [unitUp_apply, mul_one]
        refine Prod.ext (Prod.ext rfl ?_) ?_
        · change (p * ((p * z.1.2 + q * z.2 0) • unitUp) 0 - q * ((p * z.2 0 - q * z.1.2) • unitUp) 0) /
            (p ^ 2 + q ^ 2) = z.1.2
          rw [e, e, div_eq_iff h.ne']
          ring
        · change ((q * ((p * z.1.2 + q * z.2 0) • unitUp) 0 + p * ((p * z.2 0 - q * z.1.2) • unitUp) 0) /
            (p ^ 2 + q ^ 2)) • unitUp = z.2
          rw [e, e]
          refine Eq.trans ?_ (eq_smul_unitUp z.2).symm
          congr 1
          rw [div_eq_iff h.ne']
          ring
      right_inv := fun w => by
        have e : ∀ c : ℝ, (c • unitUp) 0 = c := fun c => by
          change c * unitUp 0 = c
          rw [unitUp_apply, mul_one]
        refine Prod.ext (Prod.ext rfl ?_) ?_
        · change (p * ((p * w.1.2 0 - q * w.2 0) / (p ^ 2 + q ^ 2)) +
            q * (((q * w.1.2 0 + p * w.2 0) / (p ^ 2 + q ^ 2)) • unitUp) 0) • unitUp = w.1.2
          rw [e]
          refine Eq.trans ?_ (eq_smul_unitUp w.1.2).symm
          congr 1
          rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h.ne']
          ring
        · change (p * (((q * w.1.2 0 + p * w.2 0) / (p ^ 2 + q ^ 2)) • unitUp) 0 -
            q * ((p * w.1.2 0 - q * w.2 0) / (p ^ 2 + q ^ 2))) • unitUp = w.2
          rw [e]
          refine Eq.trans ?_ (eq_smul_unitUp w.2).symm
          congr 1
          rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff h.ne']
          ring }

def turnBlend (r t : ℝ) : ℝ := max 0 (min 1 (8 * √(r ^ 2 + t ^ 2) - 1))

def turnScale (r t : ℝ) : ℝ := (2 * max (r ^ 2 + t ^ 2) (1 / 16))⁻¹

def turnP (r t : ℝ) : ℝ := turnScale r t * ((1 - turnBlend r t) + turnBlend r t * r)

def turnQ (r t : ℝ) : ℝ := turnScale r t * ((1 - turnBlend r t) + turnBlend r t * t)

theorem continuous_turnP : Continuous fun z : ℝ × ℝ => turnP z.1 z.2 := by
  have sq : Continuous fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2 :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have b : Continuous fun z : ℝ × ℝ => turnBlend z.1 z.2 :=
    continuous_const.max (continuous_const.min
      ((continuous_const.mul (Real.continuous_sqrt.comp sq)).sub continuous_const))
  have s : Continuous fun z : ℝ × ℝ => turnScale z.1 z.2 :=
    (continuous_const.mul (sq.max continuous_const)).inv₀ fun z =>
      (mul_pos two_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ (1 / 16 : ℝ)))).ne'
  exact s.mul ((continuous_const.sub b).add (b.mul continuous_fst))

theorem continuous_turnQ : Continuous fun z : ℝ × ℝ => turnQ z.1 z.2 := by
  have sq : Continuous fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2 :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have b : Continuous fun z : ℝ × ℝ => turnBlend z.1 z.2 :=
    continuous_const.max (continuous_const.min
      ((continuous_const.mul (Real.continuous_sqrt.comp sq)).sub continuous_const))
  have s : Continuous fun z : ℝ × ℝ => turnScale z.1 z.2 :=
    (continuous_const.mul (sq.max continuous_const)).inv₀ fun z =>
      (mul_pos two_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ (1 / 16 : ℝ)))).ne'
  exact s.mul ((continuous_const.sub b).add (b.mul continuous_snd))

theorem turn_pos {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : 0 < turnP r t ^ 2 + turnQ r t ^ 2 := by
  have s : 0 < turnScale r t := inv_pos.2
    (mul_pos two_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _)))
  have b₀ : 0 ≤ turnBlend r t := le_max_left _ _
  have b₁ : turnBlend r t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have p₀ : 0 ≤ turnP r t := mul_nonneg s.le (add_nonneg (sub_nonneg.2 b₁) (mul_nonneg b₀ hr))
  have q₀ : 0 ≤ turnQ r t := mul_nonneg s.le (add_nonneg (sub_nonneg.2 b₁) (mul_nonneg b₀ ht))
  by_contra h
  have h₁ : turnP r t = 0 := by
    have := sq_nonneg (turnP r t)
    have := sq_nonneg (turnQ r t)
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have h₂ : turnQ r t = 0 := by
    have := sq_nonneg (turnP r t)
    have := sq_nonneg (turnQ r t)
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have e₁ := (mul_eq_zero.1 h₁).resolve_left s.ne'
  have e₂ := (mul_eq_zero.1 h₂).resolve_left s.ne'
  have p₁ := mul_nonneg b₀ hr
  have p₂ := mul_nonneg b₀ ht
  have hb : turnBlend r t = 1 := by linarith
  rw [hb] at e₁ e₂
  have r0 : r = 0 := by linarith
  have t0 : t = 0 := by linarith
  have : turnBlend r t = 0 := by
    rw [turnBlend, r0, t0]
    norm_num
  rw [this] at hb
  exact zero_ne_one hb

theorem turn_far {r t : ℝ} (h : 1 / 16 ≤ r ^ 2 + t ^ 2) :
    turnP r t = r / (2 * (r ^ 2 + t ^ 2)) ∧ turnQ r t = t / (2 * (r ^ 2 + t ^ 2)) := by
  have hs : 1 / 4 ≤ √(r ^ 2 + t ^ 2) := by
    rw [show (1 / 4 : ℝ) = √(1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h
  have b : turnBlend r t = 1 := by
    rw [turnBlend, min_eq_left (by linarith), max_eq_right zero_le_one]
  have s : turnScale r t = (2 * (r ^ 2 + t ^ 2))⁻¹ := by
    rw [turnScale, max_eq_left h]
  constructor
  · rw [turnP, b, s, sub_self, zero_add, one_mul, inv_mul_eq_div]
  · rw [turnQ, b, s, sub_self, zero_add, one_mul, inv_mul_eq_div]

section Turn

variable {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (Fin m → ℝ) N]
  [IsManifold (closedModel m) ∞ N]

def turnAt (c : (N × unitInterval) × unitInterval) :
    (((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      (((Fin m → ℝ) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) :=
  turnIso m (turnP c.1.2 c.2) (turnQ c.1.2 c.2) (turn_pos c.1.2.2.1 c.2.2.1)

omit [IsManifold (closedModel m) ∞ N] in
theorem mfderiv_radius {c : (N × unitInterval) × unitInterval} (hc : c ∈ cornerQuad)
    (η : ((Fin m → ℝ) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) :
    (show ℝ from mfderiv (cornerDomainModel m) 𝓘(ℝ)
      (fun c : (N × unitInterval) × unitInterval => (c.1.2 : ℝ)) c η) = η.1.2 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) c.1.2 :=
    (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).mdifferentiableAt hn
  have hf : MDifferentiableAt (cornerDomainModel m) (𝓡∂ 1)
      (fun c : (N × unitInterval) × unitInterval => c.1.2) c :=
    (contMDiff_snd.comp contMDiff_fst).mdifferentiableAt (n := ∞) hn
  have h := mfderiv_comp (I' := 𝓡∂ 1) c hv hf
  refine (DFunLike.congr_fun h η).trans ?_
  have h₂ : mfderiv (cornerDomainModel m) (𝓡∂ 1)
      (fun c : (N × unitInterval) × unitInterval => c.1.2) c η = η.1.2 := by
    have h₃ := mfderiv_comp (I := cornerDomainModel m) (I' := (closedModel m).prod (𝓡∂ 1))
      (I'' := 𝓡∂ 1) c (g := Prod.snd) (f := Prod.fst) mdifferentiableAt_snd mdifferentiableAt_fst
    rw [mfderiv_snd, mfderiv_fst] at h₃
    exact DFunLike.congr_fun h₃ η
  change dtau c.1.2 (mfderiv (cornerDomainModel m) (𝓡∂ 1)
    (fun c : (N × unitInterval) × unitInterval => c.1.2) c η) = _
  rw [h₂]
  exact dtau_apply_of_lt _ hc.1 _

omit [IsManifold (closedModel m) ∞ N] in
theorem mfderiv_time {c : (N × unitInterval) × unitInterval} (hc : c ∈ cornerQuad)
    (η : ((Fin m → ℝ) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) :
    (show ℝ from mfderiv (cornerDomainModel m) 𝓘(ℝ)
      (fun c : (N × unitInterval) × unitInterval => (c.2 : ℝ)) c η) = η.2 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) c.2 :=
    (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).mdifferentiableAt hn
  have h := mfderiv_comp (I := cornerDomainModel m) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ)) c
    (f := Prod.snd) hv mdifferentiableAt_snd
  refine (DFunLike.congr_fun h η).trans ?_
  change dtau c.2 (mfderiv (cornerDomainModel m) (𝓡∂ 1) Prod.snd c η) = _
  rw [mfderiv_snd]
  exact dtau_apply_of_lt _ hc.2 _

omit [IsManifold (closedModel m) ∞ N] in
theorem mfderiv_coordinates {c : (N × unitInterval) × unitInterval} (hc : c ∈ cornerQuad)
    (η : ((Fin m → ℝ) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) :
    (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv (cornerDomainModel m) (halfDomainModel m) sqD c η) =
    ((η.1.1, 2 * (c.1.2 : ℝ) * η.1.2 0 - 2 * (c.2 : ℝ) * η.2 0),
      (2 * (c.2 : ℝ) * η.1.2 0 + 2 * (c.1.2 : ℝ) * η.2 0) • unitUp) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have rs : MDifferentiableAt (cornerDomainModel m) 𝓘(ℝ)
      (fun c : (N × unitInterval) × unitInterval => (c.1.2 : ℝ)) c :=
    ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp
      (contMDiff_snd.comp contMDiff_fst)).mdifferentiableAt hn
  have ts : MDifferentiableAt (cornerDomainModel m) 𝓘(ℝ)
      (fun c : (N × unitInterval) × unitInterval => (c.2 : ℝ)) c :=
    ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp
      contMDiff_snd).mdifferentiableAt hn
  have ssm : MDifferentiableAt (cornerDomainModel m) (halfDomainModel m) sqD c :=
    (contMDiff_sqD.mdifferentiableAt hn)
  have n₁ : (show Fin m → ℝ from (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv (cornerDomainModel m) (halfDomainModel m) sqD c η).1.1) = η.1.1 := by
    have g : MDifferentiableAt (halfDomainModel m) (closedModel m)
        (fun y : (N × ℝ) × Collaring.Time => y.1.1) (sqD c) :=
      (contMDiff_fst.comp contMDiff_fst).mdifferentiableAt (n := ∞) hn
    have h := mfderiv_comp (I' := halfDomainModel m) c g ssm
    have h₁ := mfderiv_comp (I := halfDomainModel m) (I' := (closedModel m).prod 𝓘(ℝ))
      (I'' := closedModel m) (sqD c) (g := Prod.fst) (f := Prod.fst) mdifferentiableAt_fst
      mdifferentiableAt_fst
    rw [mfderiv_fst, mfderiv_fst] at h₁
    have h₂ := mfderiv_comp (I := cornerDomainModel m) (I' := (closedModel m).prod (𝓡∂ 1))
      (I'' := closedModel m) c (g := Prod.fst) (f := Prod.fst) mdifferentiableAt_fst
      mdifferentiableAt_fst
    rw [mfderiv_fst, mfderiv_fst] at h₂
    have e : (fun y : (N × ℝ) × Collaring.Time => y.1.1) ∘ sqD =
        fun c : (N × unitInterval) × unitInterval => c.1.1 := rfl
    rw [e] at h
    have k₁ := DFunLike.congr_fun h η
    have k₂ := DFunLike.congr_fun h₂ η
    have k₃ := DFunLike.congr_fun h₁ (mfderiv (cornerDomainModel m) (halfDomainModel m) sqD c η)
    exact k₃.symm.trans (k₁.symm.trans k₂)
  have da : (show ℝ from (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv (cornerDomainModel m) (halfDomainModel m) sqD c η).1.2) =
      2 * (c.1.2 : ℝ) * η.1.2 0 - 2 * (c.2 : ℝ) * η.2 0 := by
    have g : MDifferentiableAt (halfDomainModel m) 𝓘(ℝ)
        (fun y : (N × ℝ) × Collaring.Time => y.1.2) (sqD c) :=
      (contMDiff_snd.comp contMDiff_fst).mdifferentiableAt (n := ∞) hn
    have h := mfderiv_comp (I' := halfDomainModel m) c g ssm
    have h₁ := mfderiv_comp (I := halfDomainModel m) (I' := (closedModel m).prod 𝓘(ℝ))
      (I'' := 𝓘(ℝ)) (sqD c) (g := Prod.snd) (f := Prod.fst) mdifferentiableAt_snd
      mdifferentiableAt_fst
    rw [mfderiv_snd, mfderiv_fst] at h₁
    have h₂ := ((rs.hasMFDerivAt.mul rs.hasMFDerivAt).sub (ts.hasMFDerivAt.mul ts.hasMFDerivAt)).mfderiv
    have e : (fun y : (N × ℝ) × Collaring.Time => y.1.2) ∘ sqD =
        ((fun c : (N × unitInterval) × unitInterval => (c.1.2 : ℝ)) * fun c => (c.1.2 : ℝ)) -
          ((fun c : (N × unitInterval) × unitInterval => (c.2 : ℝ)) * fun c => (c.2 : ℝ)) :=
      funext fun c => by
        change (c.1.2 : ℝ) ^ 2 - (c.2 : ℝ) ^ 2 = (c.1.2 : ℝ) * c.1.2 - (c.2 : ℝ) * c.2
        rw [sq, sq]
    rw [e] at h
    have k₁ := DFunLike.congr_fun (h₂.symm.trans h) η
    have k₃ := DFunLike.congr_fun h₁ (mfderiv (cornerDomainModel m) (halfDomainModel m) sqD c η)
    refine k₃.symm.trans (k₁.symm.trans ?_)
    change ((c.1.2 : ℝ) * (show ℝ from mfderiv (cornerDomainModel m) 𝓘(ℝ)
        (fun c : (N × unitInterval) × unitInterval => (c.1.2 : ℝ)) c η) +
        (c.1.2 : ℝ) * (show ℝ from mfderiv (cornerDomainModel m) 𝓘(ℝ)
        (fun c : (N × unitInterval) × unitInterval => (c.1.2 : ℝ)) c η)) -
      ((c.2 : ℝ) * (show ℝ from mfderiv (cornerDomainModel m) 𝓘(ℝ)
        (fun c : (N × unitInterval) × unitInterval => (c.2 : ℝ)) c η) +
        (c.2 : ℝ) * (show ℝ from mfderiv (cornerDomainModel m) 𝓘(ℝ)
        (fun c : (N × unitInterval) × unitInterval => (c.2 : ℝ)) c η)) = _
    rw [mfderiv_radius hc, mfderiv_time hc]
    ring
  have db : (show EuclideanSpace ℝ (Fin 1) from (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1)
      from mfderiv (cornerDomainModel m) (halfDomainModel m) sqD c η).2) 0 =
      2 * (c.2 : ℝ) * η.1.2 0 + 2 * (c.1.2 : ℝ) * η.2 0 := by
    have g : MDifferentiableAt (halfDomainModel m) 𝓘(ℝ)
        (fun y : (N × ℝ) × Collaring.Time => Collaring.time y.2) (sqD c) :=
      (Collaring.contMDiff_time.comp contMDiff_snd).mdifferentiableAt (n := ∞) hn
    have h := mfderiv_comp (I' := halfDomainModel m) c g ssm
    have h₁ := mfderiv_comp (I := halfDomainModel m) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ)) (sqD c)
      (f := Prod.snd) (Collaring.contMDiff_time.mdifferentiableAt hn) mdifferentiableAt_snd
    rw [mfderiv_snd] at h₁
    have h₂ := (((hasMFDerivAt_const (I := cornerDomainModel m) (I' := 𝓘(ℝ)) (2 : ℝ) c).mul
      rs.hasMFDerivAt).mul ts.hasMFDerivAt).mfderiv
    have e : (fun y : (N × ℝ) × Collaring.Time => Collaring.time y.2) ∘ sqD =
        ((fun _ : (N × unitInterval) × unitInterval => (2 : ℝ)) * fun c => (c.1.2 : ℝ)) *
          fun c => (c.2 : ℝ) := funext fun c => time_sqD c
    rw [e] at h
    have k₁ := DFunLike.congr_fun (h₂.symm.trans h) η
    have k₃ := DFunLike.congr_fun h₁ (mfderiv (cornerDomainModel m) (halfDomainModel m) sqD c η)
    have k₄ := dtime_apply (sqD c).2 (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv (cornerDomainModel m) (halfDomainModel m) sqD c η).2
    refine k₄.symm.trans (k₃.symm.trans (k₁.symm.trans ?_))
    change (2 * (c.1.2 : ℝ)) * (show ℝ from mfderiv (cornerDomainModel m) 𝓘(ℝ)
        (fun c : (N × unitInterval) × unitInterval => (c.2 : ℝ)) c η) +
      (c.2 : ℝ) * (2 * (show ℝ from mfderiv (cornerDomainModel m) 𝓘(ℝ)
        (fun c : (N × unitInterval) × unitInterval => (c.1.2 : ℝ)) c η) +
        (c.1.2 : ℝ) * 0) = _
    rw [mfderiv_radius hc, mfderiv_time hc]
    ring
  refine Prod.ext (Prod.ext n₁ da) ?_
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  refine db.trans ?_
  change _ = (2 * (c.2 : ℝ) * η.1.2 0 + 2 * (c.1.2 : ℝ) * η.2 0) * unitUp 0
  rw [unitUp_apply, mul_one]

omit [IsManifold (closedModel m) ∞ N] in
theorem turnAt_mfderiv_sqD {c : (N × unitInterval) × unitInterval} (hc : c ∈ cornerQuad)
    (h : 1 / 16 ≤ (c.1.2 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2)
    (η : ((Fin m → ℝ) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) :
    turnAt c (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv (cornerDomainModel m) (halfDomainModel m) sqD c η) = η := by
  obtain ⟨p, q⟩ := turn_far h
  have pos : (c.1.2 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2 ≠ 0 := (lt_of_lt_of_le (by norm_num) h).ne'
  rw [mfderiv_coordinates hc]
  have e : ∀ x : ℝ, (x • unitUp) 0 = x := fun x => by
    change x * unitUp 0 = x
    rw [unitUp_apply, mul_one]
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · change (turnP c.1.2 c.2 * (2 * (c.1.2 : ℝ) * η.1.2 0 - 2 * (c.2 : ℝ) * η.2 0) +
      turnQ c.1.2 c.2 * ((2 * (c.2 : ℝ) * η.1.2 0 + 2 * (c.1.2 : ℝ) * η.2 0) • unitUp) 0) •
        unitUp = η.1.2
    rw [e]
    refine Eq.trans ?_ (eq_smul_unitUp η.1.2).symm
    congr 1
    rw [p, q]
    field_simp
    ring
  · change (turnP c.1.2 c.2 * ((2 * (c.2 : ℝ) * η.1.2 0 + 2 * (c.1.2 : ℝ) * η.2 0) • unitUp) 0 -
      turnQ c.1.2 c.2 * (2 * (c.1.2 : ℝ) * η.1.2 0 - 2 * (c.2 : ℝ) * η.2 0)) • unitUp = η.2
    rw [e]
    refine Eq.trans ?_ (eq_smul_unitUp η.2).symm
    congr 1
    rw [p, q]
    field_simp
    ring

end Turn

section Iso

variable {m : ℕ} {N : Type u} [TopologicalSpace N] [CompactSpace N] [ChartedSpace (Fin m → ℝ) N]
  [IsManifold (closedModel m) ∞ N] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1)) X]
  [IsManifold (cobordismModel (m + 1)) ∞ X] [ChartedSpace (ManifoldHalfSpace (m + 2)) X]
  [IsManifold (manifoldModel (m + 2)) ∞ X]

theorem exists_roundingIso (κ : (N × unitInterval) × unitInterval → X) (hκc : Continuous κ)
    (hκ : ∀ c ∈ cornerQuad,
      IsLocalDiffeomorphAt (cornerDomainModel m) (cobordismModel (m + 1)) ∞ κ c)
    (hκs : ∀ y ∈ halfDisc, IsLocalDiffeomorphAt (halfDomainModel m) (manifoldModel (m + 2)) ∞
      (fun y => κ (rootC y)) y)
    (hκi : InjOn κ cornerQuad)
    (hid : ∀ x : X, (∀ n, κ (originC n) ≠ x) →
      IsLocalDiffeomorphAt (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞ (id : X → X) x) :
    ∃ T : X → (Fin (m + 2) → ℝ) ≃L[ℝ] Model m,
      Continuous (fun ξ : TangentBundle (manifoldModel (m + 2)) X =>
        (⟨ξ.proj, T ξ.proj ξ.2⟩ : TangentBundle (cobordismModel (m + 1)) X)) ∧
      Continuous (fun η : TangentBundle (cobordismModel (m + 1)) X =>
        (⟨η.proj, (T η.proj).symm η.2⟩ : TangentBundle (manifoldModel (m + 2)) X)) ∧
      (∀ c ∈ cornerQuad, (c.1.2 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2 < 1 / 4 → ∀ ζ,
        T (κ c) (mfderiv (halfDomainModel m) (manifoldModel (m + 2)) (fun y => κ (rootC y))
            (sqD c) ζ) =
          mfderiv (cornerDomainModel m) (cobordismModel (m + 1)) κ c (turnAt c ζ)) ∧
      ∀ x : X, (∀ c ∈ cornerQuad, (c.1.2 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2 ≤ 1 / 16 → κ c ≠ x) →
        ∀ ξ, T x (mfderiv (cobordismModel (m + 1)) (manifoldModel (m + 2)) (id : X → X) x ξ) =
          ξ := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set κs : (N × ℝ) × Collaring.Time → X := fun y => κ (rootC y) with hκsd
  have κsq : ∀ c : (N × unitInterval) × unitInterval, κs (sqD c) = κ c := fun c => by
    change κ (rootC (sqD c)) = κ c
    rw [rootC_sqD]
  set ρ : (N × unitInterval) × unitInterval → ℝ := fun c => (c.1.2 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2
    with hρ
  have ρc : Continuous ρ :=
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).pow 2).add
      ((continuous_subtype_val.comp continuous_snd).pow 2)
  have small : ∀ c, ρ c < 1 → c ∈ cornerQuad := fun c h => by
    have h₁ := sq_nonneg (c.1.2 : ℝ)
    have h₂ := sq_nonneg (c.2 : ℝ)
    change (c.1.2 : ℝ) ^ 2 + (c.2 : ℝ) ^ 2 < 1 at h
    exact ⟨(sq_lt_one_iff₀ c.1.2.2.1).1 (by linarith), (sq_lt_one_iff₀ c.2.2.1).1 (by linarith)⟩
  let Ls : ∀ c ∈ cornerQuad, (((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      (Fin (m + 2) → ℝ) := fun c hc =>
    (hκs (sqD c) (sqD_mem hc)).mfderivToContinuousLinearEquiv hn
  let Lc : ∀ c ∈ cornerQuad, (((Fin m → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] Model m := fun c hc =>
    (hκ c hc).mfderivToContinuousLinearEquiv hn
  let Li : ∀ x : X, (∀ n, κ (originC n) ≠ x) → Model m ≃L[ℝ] (Fin (m + 2) → ℝ) := fun x hx =>
    (hid x hx).mfderivToContinuousLinearEquiv hn
  have e₀ : Nonempty ((Fin (m + 2) → ℝ) ≃L[ℝ] Model m) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_model, finrank_fin_fun])⟩
  set T : X → (Fin (m + 2) → ℝ) ≃L[ℝ] Model m := fun x =>
    if h : ∃ c, ρ c < 1 / 4 ∧ κ c = x then
      (Ls h.choose (small _ (h.choose_spec.1.trans (by norm_num)))).symm.trans
        ((turnAt h.choose).trans (Lc h.choose (small _ (h.choose_spec.1.trans (by norm_num)))))
    else if h' : ∀ n, κ (originC n) ≠ x then (Li x h').symm else e₀.some with hT
  have T₁ : ∀ c (hc : c ∈ cornerQuad), ρ c < 1 / 4 → T (κ c) =
      (Ls c hc).symm.trans ((turnAt c).trans (Lc c hc)) := by
    intro c hc h
    have hx : ∃ c', ρ c' < 1 / 4 ∧ κ c' = κ c := ⟨c, h, rfl⟩
    have e : hx.choose = c := hκi (small _ (hx.choose_spec.1.trans (by norm_num))) hc
      hx.choose_spec.2
    have key : ∀ c' (hc' : c' ∈ cornerQuad), c' = c →
        (Ls c' hc').symm.trans ((turnAt c').trans (Lc c' hc')) =
          (Ls c hc).symm.trans ((turnAt c).trans (Lc c hc)) := by
      rintro c' hc' rfl
      rfl
    exact (dite_eq_left hx).trans
      (key hx.choose (small _ (hx.choose_spec.1.trans (by norm_num))) e)
  have far : ∀ c (hc : c ∈ cornerQuad), 1 / 16 ≤ ρ c → ∀ (hx : ∀ n, κ (originC n) ≠ κ c)
      (ξ : Model m), Lc c hc (turnAt c ((Ls c hc).symm (Li (κ c) hx ξ))) = ξ := by
    intro c hc h hx ξ
    obtain ⟨η, rfl⟩ := (Lc c hc).surjective ξ
    refine congrArg (Lc c hc) ?_
    have ssm : MDifferentiableAt (cornerDomainModel m) (halfDomainModel m) sqD c :=
      contMDiff_sqD.mdifferentiableAt hn
    have d₁ := mfderiv_comp (I' := cobordismModel (m + 1)) c (g := (id : X → X))
      ((hid _ hx).mdifferentiableAt hn) ((hκ c hc).mdifferentiableAt hn)
    have d₂ := mfderiv_comp (I' := halfDomainModel m) c (g := κs)
      ((hκs (sqD c) (sqD_mem hc)).mdifferentiableAt hn) ssm
    have e : (id : X → X) ∘ κ = κs ∘ sqD := funext fun c => (κsq c).symm
    rw [e] at d₁
    have k := DFunLike.congr_fun (d₁.symm.trans d₂) η
    have k' : Li (κ c) hx (Lc c hc η) = Ls c hc (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1)
        from mfderiv (cornerDomainModel m) (halfDomainModel m) sqD c η) := k
    rw [k', (Ls c hc).symm_apply_apply]
    exact turnAt_mfderiv_sqD hc h η
  set K : Set X := κ '' {c | ρ c ≤ 1 / 16} with hK
  have Kc : IsClosed K := ((isClosed_le ρc continuous_const).isCompact.image hκc).isClosed
  have off : ∀ x ∉ K, ∀ n, κ (originC n) ≠ x := fun x hx n h => hx ⟨originC n, by
    change ((0 : unitInterval) : ℝ) ^ 2 + ((0 : unitInterval) : ℝ) ^ 2 ≤ 1 / 16
    rw [Set.Icc.coe_zero]
    norm_num, h⟩
  have T₂ : ∀ x (hx : x ∉ K), T x = (Li x (off x hx)).symm := by
    intro x hx
    by_cases h : ∃ c, ρ c < 1 / 4 ∧ κ c = x
    swap
    · exact (dite_eq_right h).trans (dite_eq_left (off x hx))
    obtain ⟨c, h₁, rfl⟩ := h
    have hc := small c (h₁.trans (by norm_num))
    have h₂ : 1 / 16 ≤ ρ c := le_of_lt (not_le.1 fun h => hx ⟨c, h, rfl⟩)
    rw [T₁ c hc h₁]
    refine ContinuousLinearEquiv.ext (funext fun v => ?_)
    obtain ⟨ξ, rfl⟩ := (Li (κ c) (off _ hx)).surjective v
    change Lc c hc (turnAt c ((Ls c hc).symm (Li (κ c) (off _ hx) ξ))) =
      (Li (κ c) (off _ hx)).symm (Li (κ c) (off _ hx) ξ)
    rw [far c hc h₂ (off _ hx), ContinuousLinearEquiv.symm_apply_apply]
  set U₁ : Set X := κ '' {c | ρ c < 1 / 4} with hU₁
  have U₁o : IsOpen U₁ := isOpen_image_of_localDiffeoAt (isOpen_lt ρc continuous_const)
    fun c hc => hκ c (small c (lt_trans hc (by norm_num)))
  have cover : ∀ x, x ∈ U₁ ∨ x ∉ K := fun x => by
    by_cases h : x ∈ K
    · obtain ⟨c, hc, rfl⟩ := h
      exact Or.inl ⟨c, lt_of_le_of_lt (show ρ c ≤ 1 / 16 from hc)
        (show (1 : ℝ) / 16 < 1 / 4 by norm_num), rfl⟩
    · exact Or.inr h
  set S : Set X := (range fun n : N => κ (originC n))ᶜ with hS
  have So : IsOpen S := (isCompact_range (hκc.comp ((continuous_id.prodMk continuous_const).prodMk
    continuous_const))).isClosed.isOpen_compl
  have hid' : ∀ x ∈ S, ∀ (hx : ∀ n, κ (originC n) ≠ x),
      ContMDiffAt (manifoldModel (m + 2)) (cobordismModel (m + 1)) ∞ (id : X → X) x ∧
        ∀ v, mfderiv (manifoldModel (m + 2)) (cobordismModel (m + 1)) (id : X → X) x v =
          (Li x hx).symm v := by
    intro x _ hx
    have hl := hid x hx
    have eq : (hl.localInverse : X → X) =ᶠ[𝓝 x] (id : X → X) := by
      filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with z hz
      exact hl.localInverse_right_inv hz
    have s : ContMDiffAt (manifoldModel (m + 2)) (cobordismModel (m + 1)) ∞ (id : X → X) x :=
      (hl.contMDiffOn_localInverse.contMDiffAt
        (hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source)).congr_of_eventuallyEq
        eq.symm
    refine ⟨s, fun v => ?_⟩
    have d := mfderiv_comp (I' := manifoldModel (m + 2)) x (g := (id : X → X)) (f := (id : X → X))
      (show MDifferentiableAt (manifoldModel (m + 2)) (cobordismModel (m + 1)) (id : X → X)
        x from s.mdifferentiableAt hn) (show MDifferentiableAt (cobordismModel (m + 1))
          (manifoldModel (m + 2)) (id : X → X) x from hl.mdifferentiableAt hn)
    rw [show (id : X → X) ∘ (id : X → X) = id from rfl, mfderiv_id] at d
    obtain ⟨u, rfl⟩ := (Li x hx).surjective v
    rw [(Li x hx).symm_apply_apply]
    exact (DFunLike.congr_fun d u).symm
  have hid'' : ∀ (x : X) (hx : ∀ n, κ (originC n) ≠ x),
      ContMDiffAt (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞ (id : X → X) x :=
    fun x hx => (hid x hx).contMDiffAt
  have bm : ∀ {H H' E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
      {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {M : Type u}
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {M' : Type u}
      [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] (f : M → M') (O : Set M)
      (_ : IsOpen O) (_ : ∀ x ∈ O, ContMDiffAt I I' ∞ f x) (z : TangentBundle I M),
      z.proj ∈ O → ContinuousAt (tangentMap I I' f) z := by
    intro H H' E E' _ _ _ _ _ _ I I' M _ _ _ M' _ _ _ f O Oo hf z hz
    have hs : ContMDiffOn I I' ∞ f O := fun x hx => (hf x hx).contMDiffWithinAt
    have h := hs.continuousOn_tangentMapWithin (by simp) Oo.uniqueMDiffOn
    have ho : IsOpen (π E (TangentSpace I) ⁻¹' O) :=
      Oo.preimage (FiberBundle.continuous_proj E _)
    refine (h.continuousAt (ho.mem_nhds hz)).congr ?_
    filter_upwards [ho.mem_nhds hz] with y hy
    exact tangentMapWithin_eq_tangentMap (Oo.uniqueMDiffWithinAt hy)
      ((hf _ hy).mdifferentiableAt hn)
  have value : ∀ {H E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] (f : M → ℝ) (_ : ContMDiff I 𝓘(ℝ) ∞ f),
      Continuous fun z : TangentBundle I M => (show ℝ from mfderiv I 𝓘(ℝ) f z.proj z.2) :=
    fun f hf => Novikov.WallSurgery.Normal.continuous_tangent_value hf
  have r₁ : ContMDiff (cornerDomainModel m) 𝓘(ℝ) ∞
      fun c : (N × unitInterval) × unitInterval => (c.1.2 : ℝ) :=
    (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp
      (contMDiff_snd.comp contMDiff_fst)
  have t₁ : ContMDiff (cornerDomainModel m) 𝓘(ℝ) ∞
      fun c : (N × unitInterval) × unitInterval => (c.2 : ℝ) :=
    (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp contMDiff_snd
  have pc : Continuous fun c : (N × unitInterval) × unitInterval => turnP c.1.2 c.2 :=
    continuous_turnP.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have qc : Continuous fun c : (N × unitInterval) × unitInterval => turnQ c.1.2 c.2 :=
    continuous_turnQ.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have Φc : ∀ z : TangentBundle (halfDomainModel m) ((N × ℝ) × Collaring.Time), z.proj ∈ halfDisc →
      ContinuousAt (fun z : TangentBundle (halfDomainModel m) ((N × ℝ) × Collaring.Time) =>
        (⟨rootC z.proj, turnAt (rootC z.proj)
          (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1) from z.2)⟩ :
          TangentBundle (cornerDomainModel m) ((N × unitInterval) × unitInterval))) z := by
    intro z hz
    have base : ContinuousAt (fun z : TangentBundle (halfDomainModel m)
        ((N × ℝ) × Collaring.Time) => rootC z.proj) z :=
      (continuous_rootC.comp (FiberBundle.continuous_proj _ _)).continuousAt
    have nn : Continuous fun z : TangentBundle (halfDomainModel m) ((N × ℝ) × Collaring.Time) =>
        (⟨z.proj.1.1, (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1) from z.2).1.1⟩ :
          TangentBundle (closedModel m) N) := by
      have h := (contMDiff_fst.comp contMDiff_fst : ContMDiff (halfDomainModel m) (closedModel m) ∞
        fun y : (N × ℝ) × Collaring.Time => y.1.1).continuous_tangentMap (by simp)
      refine h.congr fun z => ?_
      have c := tangentMap_comp (I := halfDomainModel m) (I' := (closedModel m).prod 𝓘(ℝ))
        (I'' := closedModel m) (g := Prod.fst) (f := Prod.fst)
        ((contMDiff_fst (I := closedModel m) (J := 𝓘(ℝ)) (M := N) (N := ℝ) (n := ∞)).mdifferentiable
          hn)
        ((contMDiff_fst (I := (closedModel m).prod 𝓘(ℝ)) (J := 𝓡∂ 1) (M := N × ℝ)
          (N := Collaring.Time) (n := ∞)).mdifferentiable hn)
      refine (congrFun c z).trans ?_
      rw [comp_apply, tangentMap_prodFst, tangentMap_prodFst]
    have da : Continuous fun z : TangentBundle (halfDomainModel m) ((N × ℝ) × Collaring.Time) =>
        (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1) from z.2).1.2 := by
      have h := value (I := halfDomainModel m) (fun y : (N × ℝ) × Collaring.Time => y.1.2)
        (contMDiff_snd.comp contMDiff_fst)
      refine h.congr fun z => ?_
      have d := mfderiv_comp (I := halfDomainModel m) (I' := (closedModel m).prod 𝓘(ℝ))
        (I'' := 𝓘(ℝ)) z.proj (g := Prod.snd) (f := Prod.fst) mdifferentiableAt_snd
        mdifferentiableAt_fst
      rw [mfderiv_snd, mfderiv_fst] at d
      exact DFunLike.congr_fun d z.2
    have db : Continuous fun z : TangentBundle (halfDomainModel m) ((N × ℝ) × Collaring.Time) =>
        (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1) from z.2).2 0 := by
      have h := value (I := halfDomainModel m) (fun y : (N × ℝ) × Collaring.Time =>
        Collaring.time y.2) (Collaring.contMDiff_time.comp contMDiff_snd)
      refine h.congr fun z => ?_
      have d := mfderiv_comp (I := halfDomainModel m) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ)) z.proj
        (f := Prod.snd) (Collaring.contMDiff_time.mdifferentiableAt hn) mdifferentiableAt_snd
      rw [mfderiv_snd] at d
      exact (DFunLike.congr_fun d z.2).trans (dtime_apply _ _)
    have w₁ : ContinuousAt (fun z : TangentBundle (halfDomainModel m)
        ((N × ℝ) × Collaring.Time) => (turnP (rootC z.proj).1.2 (rootC z.proj).2 *
          (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1) from z.2).1.2 +
        turnQ (rootC z.proj).1.2 (rootC z.proj).2 *
          (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1) from z.2).2 0) • unitUp) z :=
      (((pc.continuousAt.comp base).mul da.continuousAt).add
        ((qc.continuousAt.comp base).mul db.continuousAt)).smul continuousAt_const
    have w₂ : ContinuousAt (fun z : TangentBundle (halfDomainModel m)
        ((N × ℝ) × Collaring.Time) => (turnP (rootC z.proj).1.2 (rootC z.proj).2 *
          (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1) from z.2).2 0 -
        turnQ (rootC z.proj).1.2 (rootC z.proj).2 *
          (show ((Fin m → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 1) from z.2).1.2) • unitUp) z :=
      (((pc.continuousAt.comp base).mul db.continuousAt).sub
        ((qc.continuousAt.comp base).mul da.continuousAt)).smul continuousAt_const
    obtain ⟨h₁, h₂⟩ := rootC_mem hz
    have rT := Novikov.WallSurgery.Normal.continuousAt_tangent_interval
      (τ := fun z : TangentBundle (halfDomainModel m) ((N × ℝ) × Collaring.Time) =>
        (rootC z.proj).1.2) (continuous_snd.continuousAt.comp
          (continuous_fst.continuousAt.comp base)) w₁ h₁
    have tT := Novikov.WallSurgery.Normal.continuousAt_tangent_interval
      (τ := fun z : TangentBundle (halfDomainModel m) ((N × ℝ) × Collaring.Time) =>
        (rootC z.proj).2) (continuous_snd.continuousAt.comp base) w₂ h₂
    have s₁ := (contMDiff_equivTangentBundleProd_symm (I := closedModel m) (M := N) (I' := 𝓡∂ 1)
      (M' := unitInterval) (n := ∞)).continuous.continuousAt.comp (nn.continuousAt.prodMk rT)
    exact (contMDiff_equivTangentBundleProd_symm (I := (closedModel m).prod (𝓡∂ 1))
      (M := N × unitInterval) (I' := 𝓡∂ 1) (M' := unitInterval)
      (n := ∞)).continuous.continuousAt.comp (s₁.prodMk tT)
  have Ψc : ∀ z₀ : TangentBundle (cornerDomainModel m) ((N × unitInterval) × unitInterval),
      z₀.proj ∈ cornerQuad → ContinuousAt (fun z : TangentBundle (cornerDomainModel m)
        ((N × unitInterval) × unitInterval) => (⟨sqD z.proj, (turnAt z.proj).symm
          (show ((Fin m → ℝ) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) from z.2)⟩ :
          TangentBundle (halfDomainModel m) ((N × ℝ) × Collaring.Time))) z₀ := by
    intro z₀ hz₀
    have base : Continuous fun z : TangentBundle (cornerDomainModel m)
        ((N × unitInterval) × unitInterval) => z.proj := FiberBundle.continuous_proj _ _
    have nn : Continuous fun z : TangentBundle (cornerDomainModel m)
        ((N × unitInterval) × unitInterval) => (⟨z.proj.1.1,
          (show ((Fin m → ℝ) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) from z.2).1.1⟩ :
          TangentBundle (closedModel m) N) := by
      have h := (contMDiff_fst.comp contMDiff_fst : ContMDiff (cornerDomainModel m) (closedModel m)
        ∞ fun c : (N × unitInterval) × unitInterval => c.1.1).continuous_tangentMap (by simp)
      refine h.congr fun z => ?_
      have c := tangentMap_comp (I := cornerDomainModel m) (I' := (closedModel m).prod (𝓡∂ 1))
        (I'' := closedModel m) (g := Prod.fst) (f := Prod.fst)
        ((contMDiff_fst (I := closedModel m) (J := 𝓡∂ 1) (M := N) (N := unitInterval)
          (n := ∞)).mdifferentiable hn)
        ((contMDiff_fst (I := (closedModel m).prod (𝓡∂ 1)) (J := 𝓡∂ 1) (M := N × unitInterval)
          (N := unitInterval) (n := ∞)).mdifferentiable hn)
      refine (congrFun c z).trans ?_
      rw [comp_apply, tangentMap_prodFst, tangentMap_prodFst]
    have quad : ∀ᶠ z : TangentBundle (cornerDomainModel m) ((N × unitInterval) × unitInterval) in
        𝓝 z₀, z.proj ∈ cornerQuad :=
      base.continuousAt.preimage_mem_nhds (isOpen_cornerQuad.mem_nhds hz₀)
    set p : TangentBundle (cornerDomainModel m) ((N × unitInterval) × unitInterval) → ℝ :=
      fun z => turnP z.proj.1.2 z.proj.2 with hp
    set q : TangentBundle (cornerDomainModel m) ((N × unitInterval) × unitInterval) → ℝ :=
      fun z => turnQ z.proj.1.2 z.proj.2 with hq
    have d0 : ∀ z, p z ^ 2 + q z ^ 2 ≠ 0 := fun z => (turn_pos z.proj.1.2.2.1 z.proj.2.2.1).ne'
    have pc' : Continuous p := pc.comp base
    have qc' : Continuous q := qc.comp base
    set rd : TangentBundle (cornerDomainModel m) ((N × unitInterval) × unitInterval) → ℝ :=
      fun z => (show ((Fin m → ℝ) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) from
        z.2).1.2 0 with hrd
    set td : TangentBundle (cornerDomainModel m) ((N × unitInterval) × unitInterval) → ℝ :=
      fun z => (show ((Fin m → ℝ) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) from
        z.2).2 0 with htd
    have rdc : ContinuousAt rd z₀ := by
      refine (value _ r₁).continuousAt.congr ?_
      filter_upwards [quad] with z hz
      exact mfderiv_radius hz z.2
    have tdc : ContinuousAt td z₀ := by
      refine (value _ t₁).continuousAt.congr ?_
      filter_upwards [quad] with z hz
      exact mfderiv_time hz z.2
    have ad : ContinuousAt (fun z => (p z * rd z - q z * td z) / (p z ^ 2 + q z ^ 2)) z₀ :=
      ((pc'.continuousAt.mul rdc).sub (qc'.continuousAt.mul tdc)).div
        ((pc'.continuousAt.pow 2).add (qc'.continuousAt.pow 2)) (d0 _)
    have bd : ContinuousAt (fun z => (q z * rd z + p z * td z) / (p z ^ 2 + q z ^ 2)) z₀ :=
      ((qc'.continuousAt.mul rdc).add (pc'.continuousAt.mul tdc)).div
        ((pc'.continuousAt.pow 2).add (qc'.continuousAt.pow 2)) (d0 _)
    have aT : ContinuousAt (fun z => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm
        (((sqD z.proj).1.2, (p z * rd z - q z * td z) / (p z ^ 2 + q z ^ 2)))) z₀ :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.continuousAt.comp
        (((continuous_snd.comp continuous_fst).comp (continuous_sqD.comp base)).continuousAt.prodMk
          ad)
    have bT : ContinuousAt (fun z => (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm
        (((sqD z.proj).2, ((q z * rd z + p z * td z) / (p z ^ 2 + q z ^ 2)) • unitUp))) z₀ :=
      (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm.continuous.continuousAt.comp
        ((continuous_snd.comp (continuous_sqD.comp base)).continuousAt.prodMk
          (bd.smul continuousAt_const))
    have s₁ := (contMDiff_equivTangentBundleProd_symm (I := closedModel m) (M := N) (I' := 𝓘(ℝ))
      (M' := ℝ) (n := ∞)).continuous.continuousAt.comp (nn.continuousAt.prodMk aT)
    exact (contMDiff_equivTangentBundleProd_symm (I := (closedModel m).prod 𝓘(ℝ))
      (M := N × ℝ) (I' := 𝓡∂ 1) (M' := Collaring.Time)
      (n := ∞)).continuous.continuousAt.comp (s₁.prodMk bT)
  have κsm : ∀ y ∈ halfDisc, ContMDiffAt (halfDomainModel m) (manifoldModel (m + 2)) ∞ κs y :=
    fun y hy => (hκs y hy).contMDiffAt
  have κm : ∀ c ∈ cornerQuad, ContMDiffAt (cornerDomainModel m) (cobordismModel (m + 1)) ∞ κ c :=
    fun c hc => (hκ c hc).contMDiffAt
  have idsc : ∀ x ∈ S, ContMDiffAt (manifoldModel (m + 2)) (cobordismModel (m + 1)) ∞
      (id : X → X) x := fun x hx =>
    (hid' x hx fun n h => hx ⟨n, h⟩).1
  have idcs : ∀ x ∈ S, ContMDiffAt (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞
      (id : X → X) x := fun x hx => hid'' x fun n h => hx ⟨n, h⟩
  have KS : ∀ x ∉ K, x ∈ S := fun x hx ⟨n, h⟩ => off x hx n h
  refine ⟨T, continuous_iff_continuousAt.2 fun ξ₀ => ?_,
    continuous_iff_continuousAt.2 fun η₀ => ?_, fun c hc h ζ => ?_, fun x hx ξ => ?_⟩
  · have base : Continuous fun ξ : TangentBundle (manifoldModel (m + 2)) X => ξ.proj :=
      FiberBundle.continuous_proj _ _
    rcases cover ξ₀.proj with ⟨c₀, hc₀, ex⟩ | hx₀
    swap
    · refine (bm (id : X → X) S So idsc ξ₀ (KS _ hx₀)).congr ?_
      filter_upwards [base.continuousAt.preimage_mem_nhds (Kc.isOpen_compl.mem_nhds hx₀)]
        with ξ hξ
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      change mfderiv (manifoldModel (m + 2)) (cobordismModel (m + 1)) (id : X → X) ξ.proj ξ.2 =
        T ξ.proj ξ.2
      rw [T₂ _ hξ]
      exact (hid' _ (KS _ hξ) (off _ hξ)).2 _
    have q₀ : c₀ ∈ cornerQuad := small c₀ (lt_trans hc₀ (by norm_num))
    have hl := hκs (sqD c₀) (sqD_mem q₀)
    set σ := hl.localInverse with hσ
    have ex' : ξ₀.proj = κs (sqD c₀) := by rw [κsq, ex]
    have hmem : ξ₀.proj ∈ σ.source := ex' ▸ hl.localInverse_mem_source
    have σx : σ ξ₀.proj = sqD c₀ := by
      rw [ex']
      exact hl.localInverse_left_inv hl.localInverse_mem_target
    have σs : ∀ x ∈ σ.source, ContMDiffAt (manifoldModel (m + 2)) (halfDomainModel m) ∞ σ x :=
      fun x hx => hl.contMDiffOn_localInverse.contMDiffAt (σ.open_source.mem_nhds hx)
    have t₀ : ContinuousAt (tangentMap (manifoldModel (m + 2)) (halfDomainModel m) σ) ξ₀ :=
      bm σ σ.source σ.open_source σs ξ₀ hmem
    have p₀ : (tangentMap (manifoldModel (m + 2)) (halfDomainModel m) σ ξ₀).proj ∈ halfDisc := by
      change σ ξ₀.proj ∈ halfDisc
      rw [σx]
      exact sqD_mem q₀
    have m₁ := (Φc _ p₀).comp t₀
    have p₁ : rootC (σ ξ₀.proj) ∈ cornerQuad := by
      rw [σx, rootC_sqD]
      exact q₀
    have m₂ := ContinuousAt.comp (g := tangentMap (cornerDomainModel m) (cobordismModel (m + 1)) κ)
      (bm κ cornerQuad isOpen_cornerQuad κm _ p₁) m₁
    refine m₂.congr ?_
    have e₁ : ∀ᶠ ξ : TangentBundle (manifoldModel (m + 2)) X in 𝓝 ξ₀, ξ.proj ∈ σ.source :=
      base.continuousAt.preimage_mem_nhds (σ.open_source.mem_nhds hmem)
    have σc : ContinuousAt (fun ξ : TangentBundle (manifoldModel (m + 2)) X => σ ξ.proj) ξ₀ :=
      (σs _ hmem).continuousAt.comp base.continuousAt
    have e₂ : ∀ᶠ ξ : TangentBundle (manifoldModel (m + 2)) X in 𝓝 ξ₀, σ ξ.proj ∈ halfDisc :=
      σc.preimage_mem_nhds (isOpen_halfDisc.mem_nhds (σx ▸ sqD_mem q₀))
    have e₃ : ∀ᶠ ξ : TangentBundle (manifoldModel (m + 2)) X in 𝓝 ξ₀,
        ρ (rootC (σ ξ.proj)) < 1 / 4 := by
      have c : ContinuousAt (fun ξ : TangentBundle (manifoldModel (m + 2)) X =>
          ρ (rootC (σ ξ.proj))) ξ₀ :=
        (ρc.comp continuous_rootC).continuousAt.comp σc
      refine c.eventually (gt_mem_nhds ?_)
      change ρ (rootC (σ ξ₀.proj)) < 1 / 4
      rw [σx, rootC_sqD]
      exact hc₀
    filter_upwards [e₁, e₂, e₃] with ξ h₁ h₂ h₃
    set c := rootC (σ ξ.proj) with hc
    have hq : c ∈ cornerQuad := rootC_mem h₂
    have sc : sqD c = σ ξ.proj := sqD_rootC h₂
    have ec : κ c = ξ.proj := by
      rw [← κsq, sc]
      exact hl.localInverse_right_inv h₁
    have v : (Ls c hq).symm ξ.2 = mfderiv (manifoldModel (m + 2)) (halfDomainModel m) σ
        ξ.proj ξ.2 := by
      have inv : κs ∘ σ =ᶠ[𝓝 ξ.proj] id := by
        filter_upwards [σ.open_source.mem_nhds h₁] with z hz
        exact hl.localInverse_right_inv hz
      have ks : MDifferentiableAt (halfDomainModel m) (manifoldModel (m + 2)) κs (σ ξ.proj) :=
        (κsm _ h₂).mdifferentiableAt hn
      have d := mfderiv_comp (I' := halfDomainModel m) ξ.proj ks
        ((σs _ h₁).mdifferentiableAt hn)
      rw [inv.mfderiv_eq, mfderiv_id] at d
      refine (Ls c hq).injective (((Ls c hq).apply_symm_apply _).trans ?_)
      change ξ.2 = mfderiv (halfDomainModel m) (manifoldModel (m + 2)) κs (sqD c)
        (mfderiv (manifoldModel (m + 2)) (halfDomainModel m) σ ξ.proj ξ.2)
      rw [sc]
      exact DFunLike.congr_fun d ξ.2
    have Tx : T ξ.proj = (Ls c hq).symm.trans ((turnAt c).trans (Lc c hq)) := by
      rw [← ec]
      exact T₁ c hq h₃
    refine Bundle.TotalSpace.ext ec (heq_of_eq ?_)
    change mfderiv (cornerDomainModel m) (cobordismModel (m + 1)) κ c (turnAt c
      (mfderiv (manifoldModel (m + 2)) (halfDomainModel m) σ ξ.proj ξ.2)) = T ξ.proj ξ.2
    rw [Tx, ← v]
    rfl
  · have base : Continuous fun η : TangentBundle (cobordismModel (m + 1)) X => η.proj :=
      FiberBundle.continuous_proj _ _
    rcases cover η₀.proj with ⟨c₀, hc₀, ex⟩ | hx₀
    swap
    · refine (bm (id : X → X) S So idcs η₀ (KS _ hx₀)).congr ?_
      filter_upwards [base.continuousAt.preimage_mem_nhds (Kc.isOpen_compl.mem_nhds hx₀)]
        with η hη
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      change mfderiv (cobordismModel (m + 1)) (manifoldModel (m + 2)) (id : X → X) η.proj η.2 =
        (T η.proj).symm η.2
      rw [T₂ _ hη]
      rfl
    have q₀ : c₀ ∈ cornerQuad := small c₀ (lt_trans hc₀ (by norm_num))
    have hl := hκ c₀ q₀
    set τ := hl.localInverse with hτ
    have hmem : η₀.proj ∈ τ.source := ex ▸ hl.localInverse_mem_source
    have τx : τ η₀.proj = c₀ := by
      rw [← ex]
      exact hl.localInverse_left_inv hl.localInverse_mem_target
    have τs : ∀ x ∈ τ.source, ContMDiffAt (cobordismModel (m + 1)) (cornerDomainModel m) ∞ τ x :=
      fun x hx => hl.contMDiffOn_localInverse.contMDiffAt (τ.open_source.mem_nhds hx)
    have t₀ : ContinuousAt (tangentMap (cobordismModel (m + 1)) (cornerDomainModel m) τ) η₀ :=
      bm τ τ.source τ.open_source τs η₀ hmem
    have p₀ : (tangentMap (cobordismModel (m + 1)) (cornerDomainModel m) τ η₀).proj ∈
        cornerQuad := by
      change τ η₀.proj ∈ cornerQuad
      rw [τx]
      exact q₀
    have m₁ := (Ψc _ p₀).comp t₀
    have p₁ : sqD (τ η₀.proj) ∈ halfDisc := by
      rw [τx]
      exact sqD_mem q₀
    have m₂ := ContinuousAt.comp (g := tangentMap (halfDomainModel m) (manifoldModel (m + 2)) κs)
      (bm κs halfDisc isOpen_halfDisc κsm _ p₁) m₁
    refine m₂.congr ?_
    have e₁ : ∀ᶠ η : TangentBundle (cobordismModel (m + 1)) X in 𝓝 η₀, η.proj ∈ τ.source :=
      base.continuousAt.preimage_mem_nhds (τ.open_source.mem_nhds hmem)
    have τc : ContinuousAt (fun η : TangentBundle (cobordismModel (m + 1)) X => τ η.proj) η₀ :=
      (τs _ hmem).continuousAt.comp base.continuousAt
    have e₂ : ∀ᶠ η : TangentBundle (cobordismModel (m + 1)) X in 𝓝 η₀, ρ (τ η.proj) < 1 / 4 := by
      have c : ContinuousAt (fun η : TangentBundle (cobordismModel (m + 1)) X => ρ (τ η.proj)) η₀ :=
        ρc.continuousAt.comp τc
      refine c.eventually (gt_mem_nhds ?_)
      change ρ (τ η₀.proj) < 1 / 4
      rw [τx]
      exact hc₀
    filter_upwards [e₁, e₂] with η h₁ h₃
    set c := τ η.proj with hc
    have hq : c ∈ cornerQuad := small c (lt_trans h₃ (by norm_num))
    have ec : κ c = η.proj := hl.localInverse_right_inv h₁
    have v : (Lc c hq).symm η.2 = mfderiv (cobordismModel (m + 1)) (cornerDomainModel m) τ
        η.proj η.2 := by
      have inv : κ ∘ τ =ᶠ[𝓝 η.proj] id := by
        filter_upwards [τ.open_source.mem_nhds h₁] with z hz
        exact hl.localInverse_right_inv hz
      have kc : MDifferentiableAt (cornerDomainModel m) (cobordismModel (m + 1)) κ (τ η.proj) :=
        (κm _ hq).mdifferentiableAt hn
      have d := mfderiv_comp (I' := cornerDomainModel m) η.proj kc
        ((τs _ h₁).mdifferentiableAt hn)
      rw [inv.mfderiv_eq, mfderiv_id] at d
      refine (Lc c hq).injective (((Lc c hq).apply_symm_apply _).trans ?_)
      exact DFunLike.congr_fun d η.2
    have Tx : T η.proj = (Ls c hq).symm.trans ((turnAt c).trans (Lc c hq)) := by
      rw [← ec]
      exact T₁ c hq h₃
    refine Bundle.TotalSpace.ext ((κsq c).trans ec) (heq_of_eq ?_)
    change mfderiv (halfDomainModel m) (manifoldModel (m + 2)) κs (sqD c) ((turnAt c).symm
      (mfderiv (cobordismModel (m + 1)) (cornerDomainModel m) τ η.proj η.2)) =
      (T η.proj).symm η.2
    rw [Tx, ← v]
    rfl
  · rw [T₁ c hc h]
    exact congrArg (fun z => Lc c hc (turnAt c z)) ((Ls c hc).symm_apply_apply ζ)
  · have hxK : x ∉ K := by
      rintro ⟨c, hc, rfl⟩
      exact hx c (small c (lt_of_le_of_lt hc (by norm_num))) hc rfl
    rw [T₂ x hxK]
    exact (Li x (off x hxK)).symm_apply_apply ξ

end Iso

end Novikov.WallSurgery.Realization
