module

public import Novikov.SmoothCobordism.Basic
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery.Closing

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere
  IsSmoothOpenEmbedding)

variable {n : ℕ}

instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

def baseDirection (n : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

def direction (y : EuclideanSpace ℝ (Fin (n + 1))) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  if h : y = 0 then baseDirection n
  else ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h)⟩

theorem coe_direction {y : EuclideanSpace ℝ (Fin (n + 1))} (h : y ≠ 0) :
    (direction y : EuclideanSpace ℝ (Fin (n + 1))) = ‖y‖⁻¹ • y := by
  rw [direction, dite_eq_right h]

theorem direction_smul {t : ℝ} (ht : 0 < t) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    direction (t • (v : EuclideanSpace ℝ (Fin (n + 1)))) = v := by
  have hv : ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  have h : t • (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 :=
    smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere v)
  refine Subtype.ext ?_
  rw [coe_direction h, norm_smul, Real.norm_of_nonneg ht.le, hv, mul_one,
    inv_smul_smul₀ ht.ne']

theorem contMDiffOn_direction :
    ContMDiffOn (𝓡 (n + 1)) (𝓡 n) ∞ (direction (n := n)) {0}ᶜ := by
  intro y hy
  let U : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have val : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
      (Subtype.val : U → EuclideanSpace ℝ (Fin (n + 1))) := contMDiff_subtype_val
  have norm : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ fun z : U => ‖z.1‖ := fun z =>
    (contDiffAt_norm ℝ (show z.1 ≠ 0 from z.2)).contMDiffAt.comp z (val z)
  have unit : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ fun z : U => ‖z.1‖⁻¹ • z.1 :=
    (norm.inv₀ fun z => norm_ne_zero_iff.2 z.2).smul val
  have smooth : ContMDiff (𝓡 (n + 1)) (𝓡 n) ∞ fun z : U => direction z.1 :=
    (unit.codRestrict_sphere fun z => mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm z.2)).congr fun z => Subtype.ext (coe_direction z.2)
  exact (contMDiffAt_subtype_iff.1 (smooth ⟨y, hy⟩)).contMDiffWithinAt

abbrev sphereChart (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (EuclideanSpace ℝ (Fin n)) :=
  chartAt (EuclideanSpace ℝ (Fin n)) u

theorem sphereChart_target (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereChart u).target = univ :=
  stereographic'_target (-u)

theorem contMDiff_sphereChart_symm (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (sphereChart u).symm := by
  rw [← contMDiffOn_univ, ← sphereChart_target u]
  exact contMDiffOn_chart_symm

def polarForward (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : Fin (n + 1) → ℝ :=
  Fin.cons (Real.log ‖y‖) (WithLp.ofLp (sphereChart u (direction y)))

def polarBackward (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (w : Fin (n + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  Real.exp (w 0) •
    ((sphereChart u).symm (WithLp.toLp 2 (Fin.tail w)) : EuclideanSpace ℝ (Fin (n + 1)))

variable {u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}

theorem norm_polarBackward (w : Fin (n + 1) → ℝ) : ‖polarBackward u w‖ = Real.exp (w 0) := by
  rw [polarBackward, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    mem_sphere_zero_iff_norm.1 ((sphereChart u).symm _).2, mul_one]

theorem polarBackward_ne_zero (w : Fin (n + 1) → ℝ) : polarBackward u w ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_polarBackward]
  exact (Real.exp_pos _).ne'

theorem direction_polarBackward (w : Fin (n + 1) → ℝ) :
    direction (polarBackward u w) = (sphereChart u).symm (WithLp.toLp 2 (Fin.tail w)) :=
  direction_smul (Real.exp_pos _) _

theorem direction_polarBackward_mem (w : Fin (n + 1) → ℝ) :
    direction (polarBackward u w) ∈ (sphereChart u).source := by
  rw [direction_polarBackward]
  exact (sphereChart u).map_target (by rw [sphereChart_target]; exact mem_univ _)

theorem polarForward_polarBackward (w : Fin (n + 1) → ℝ) :
    polarForward u (polarBackward u w) = w := by
  rw [polarForward, norm_polarBackward, Real.log_exp, direction_polarBackward,
    (sphereChart u).right_inv (by rw [sphereChart_target]; exact mem_univ _)]
  exact Fin.cons_self_tail w

theorem polarBackward_polarForward {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0)
    (hs : direction y ∈ (sphereChart u).source) :
    polarBackward u (polarForward u y) = y := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [polarBackward, polarForward, Fin.cons_zero, Fin.tail_cons, Real.exp_log hn,
    WithLp.toLp_ofLp, (sphereChart u).left_inv hs, coe_direction hy, smul_inv_smul₀ hn.ne']

theorem contMDiff_polarBackward :
    ContMDiff 𝓘(ℝ, Fin (n + 1) → ℝ) (𝓡 (n + 1)) ∞ (polarBackward u) := by
  have radius : ContDiff ℝ ∞ fun w : Fin (n + 1) → ℝ => Real.exp (w 0) :=
    Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ => ℝ) (0 : Fin (n + 1)))
  have rest : ContDiff ℝ ∞ fun w : Fin (n + 1) → ℝ =>
      (WithLp.toLp 2 (Fin.tail w) : EuclideanSpace ℝ (Fin n)) :=
    (PiLp.contDiff_toLp (p := 2)).comp
      (contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) i.succ)
  exact radius.contMDiff.smul
    (contMDiff_coe_sphere.comp ((contMDiff_sphereChart_symm u).comp rest.contMDiff))

theorem contMDiffOn_polarForward :
    ContMDiffOn (𝓡 (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (polarForward u)
      ({0}ᶜ ∩ direction ⁻¹' (sphereChart u).source) := by
  have radius : ContMDiffOn (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) => Real.log ‖y‖)
      ({0}ᶜ ∩ direction ⁻¹' (sphereChart u).source) := fun y hy =>
    ((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hy.1)).comp y
      (contDiffAt_norm ℝ hy.1)).contMDiffAt.contMDiffWithinAt
  have angle : ContMDiffOn (𝓡 (n + 1)) (𝓡 n) ∞
      (fun y => sphereChart u (direction y))
      ({0}ᶜ ∩ direction ⁻¹' (sphereChart u).source) :=
    contMDiffOn_chart.comp (contMDiffOn_direction.mono inter_subset_left) fun _ hy => hy.2
  have join : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      (Fin.cons p.1 (WithLp.ofLp p.2) : Fin (n + 1) → ℝ) := by
    refine contDiff_pi.2 fun i => ?_
    induction i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using contDiff_fst
    | succ i =>
      simp only [Fin.cons_succ]
      exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp
        ((PiLp.contDiff_ofLp (p := 2)).comp contDiff_snd)
  exact join.contMDiff.comp_contMDiffOn (radius.prodMk_space angle)

theorem model_symm_of_nonneg {v : Fin (n + 1) → ℝ} (hv : 0 ≤ v 0) :
    ((manifoldModel (n + 1)).symm v).1 = v := by
  funext i
  change (if i.val = 0 then max (v i) 0 else v i) = v i
  split_ifs with h
  · obtain rfl : i = 0 := Fin.ext h
    exact max_eq_left hv
  · rfl

theorem range_model :
    range (manifoldModel (n + 1)) = (fun v : Fin (n + 1) → ℝ => v 0) ⁻¹' Ici 0 := by
  ext v
  constructor
  · rintro ⟨h, rfl⟩
    exact h.2 0 rfl
  · intro hv
    exact ⟨(manifoldModel (n + 1)).symm v, model_symm_of_nonneg hv⟩

theorem frontier_range_model :
    frontier (range (manifoldModel (n + 1))) = {v : Fin (n + 1) → ℝ | v 0 = 0} := by
  rw [range_model, ← (isOpenMap_eval (0 : Fin (n + 1))).preimage_frontier_eq_frontier_preimage
    (continuous_apply 0), frontier_Ici]
  rfl

def expShift (v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := update v 0 (Real.exp (v 0))

def logShift (w : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := update w 0 (Real.log (w 0))

theorem expShift_zero (v : Fin (n + 1) → ℝ) : expShift v 0 = Real.exp (v 0) :=
  update_self ..

theorem logShift_expShift (v : Fin (n + 1) → ℝ) : logShift (expShift v) = v := by
  rw [logShift, expShift_zero, Real.log_exp, expShift, update_idem, update_eq_self]

theorem expShift_logShift {w : Fin (n + 1) → ℝ} (hw : 0 < w 0) : expShift (logShift w) = w := by
  rw [expShift, logShift, update_self, Real.exp_log hw, update_idem, update_eq_self]

theorem contDiff_expShift : ContDiff ℝ ∞ (expShift (n := n)) := by
  refine contDiff_pi.2 fun i => ?_
  by_cases hi : i = 0
  · subst hi
    simp only [expShift, update_self]
    exact Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ => ℝ) (0 : Fin (n + 1)))
  · simp only [expShift, update_of_ne hi]
    exact contDiff_apply ℝ (fun _ => ℝ) i

theorem contDiffOn_logShift : ContDiffOn ℝ ∞ (logShift (n := n)) {w | 0 < w 0} := by
  refine contDiffOn_pi.2 fun i => ?_
  by_cases hi : i = 0
  · subst hi
    simp only [logShift, update_self]
    exact (contDiff_apply ℝ (fun _ => ℝ) (0 : Fin (n + 1))).contDiffOn.log fun w hw => hw.ne'
  · simp only [logShift, update_of_ne hi]
    exact (contDiff_apply ℝ (fun _ => ℝ) i).contDiffOn

structure Disc (M : CompactManifold.{u} (closedModel (n + 1))) where
  toFun : EuclideanSpace ℝ (Fin (n + 1)) → M
  isSmoothOpenEmbedding :
    IsSmoothOpenEmbedding (𝓡 (n + 1)) (closedModel (n + 1)) toFun

namespace Disc

variable {M : CompactManifold.{u} (closedModel (n + 1))} (d : Disc M)

theorem continuous : Continuous d.toFun := d.isSmoothOpenEmbedding.isOpenEmbedding.continuous

theorem injective : Injective d.toFun := d.isSmoothOpenEmbedding.isOpenEmbedding.injective

def inverse : M → EuclideanSpace ℝ (Fin (n + 1)) := invFun d.toFun

theorem inverse_apply (y : EuclideanSpace ℝ (Fin (n + 1))) : d.inverse (d.toFun y) = y :=
  leftInverse_invFun d.injective y

theorem contMDiffOn_inverse :
    ContMDiffOn (closedModel (n + 1)) (𝓡 (n + 1)) ∞ d.inverse (range d.toFun) := by
  rintro _ ⟨y, rfl⟩
  have h := d.isSmoothOpenEmbedding.isLocalDiffeomorph y
  have smooth : ContMDiffAt (closedModel (n + 1)) (𝓡 (n + 1)) ∞ h.localInverse (d.toFun y) :=
    h.contMDiffOn_localInverse.contMDiffAt
      (h.localInverse_open_source.mem_nhds h.localInverse_mem_source)
  refine (smooth.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h.localInverse_eventuallyEq_right] with z hz
  conv_lhs => rw [← show d.toFun (h.localInverse z) = z from hz]
  exact d.inverse_apply _

def core : Set M := (d.toFun '' closedBall 0 1)ᶜ

theorem isOpen_core : IsOpen d.core :=
  ((isCompact_closedBall _ _).image d.continuous).isClosed.isOpen_compl

abbrev Exterior : Type u := {x : M // x ∈ (d.toFun '' ball 0 1)ᶜ}

theorem core_subset : d.core ⊆ (d.toFun '' ball 0 1)ᶜ :=
  compl_subset_compl.2 (image_mono ball_subset_closedBall)

theorem apply_mem_iff (y : EuclideanSpace ℝ (Fin (n + 1))) :
    d.toFun y ∈ (d.toFun '' ball 0 1)ᶜ ↔ 1 ≤ ‖y‖ := by
  rw [mem_compl_iff, d.injective.mem_set_image, mem_ball_zero_iff, not_lt]

instance : CompactSpace d.Exterior :=
  isCompact_iff_compactSpace.1
    (d.isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _ isOpen_ball).isClosed_compl.isCompact

def polarDomain (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : Set M :=
  d.toFun '' ({0}ᶜ ∩ direction ⁻¹' (sphereChart u).source)

theorem isOpen_polarDomain (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    IsOpen (d.polarDomain u) :=
  d.isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _
    (contMDiffOn_direction.continuousOn.isOpen_inter_preimage isOpen_compl_singleton
      (sphereChart u).open_source)

theorem polarDomain_subset (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    d.polarDomain u ⊆ range d.toFun :=
  image_subset_range ..

theorem contMDiffOn_polarExtension (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ContMDiffOn (closedModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
      (fun z => polarForward u (d.inverse z)) (d.polarDomain u) := by
  refine contMDiffOn_polarForward.comp (d.contMDiffOn_inverse.mono (d.polarDomain_subset u)) ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_preimage, d.inverse_apply]
  exact hy

def polarToFun (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (x : d.Exterior) :
    ManifoldHalfSpace (n + 1) :=
  (manifoldModel (n + 1)).symm (polarForward u (d.inverse x.1))

def polarInvFun (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (h : ManifoldHalfSpace (n + 1)) : d.Exterior :=
  ⟨d.toFun (polarBackward u h.1), (d.apply_mem_iff _).2 (by
    rw [norm_polarBackward]
    exact Real.one_le_exp (h.2 0 rfl))⟩

theorem polarInvFun_mem (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (h : ManifoldHalfSpace (n + 1)) : (d.polarInvFun u h).1 ∈ d.polarDomain u :=
  ⟨polarBackward u h.1, ⟨polarBackward_ne_zero _, direction_polarBackward_mem _⟩, rfl⟩

theorem polar_left_inv (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (x : d.Exterior)
    (hx : x.1 ∈ d.polarDomain u) : d.polarInvFun u (d.polarToFun u x) = x := by
  obtain ⟨y, hy, e⟩ := hx
  have h1 : 1 ≤ ‖y‖ := (d.apply_mem_iff y).1 (e ▸ x.2)
  have h : (d.polarToFun u x).1 = polarForward u y := by
    change ((manifoldModel (n + 1)).symm (polarForward u (d.inverse x.1))).1 = _
    rw [← e, d.inverse_apply]
    exact model_symm_of_nonneg (by rw [polarForward, Fin.cons_zero]; exact Real.log_nonneg h1)
  refine Subtype.ext ?_
  change d.toFun (polarBackward u (d.polarToFun u x).1) = x.1
  rw [h, polarBackward_polarForward hy.1 hy.2, e]

theorem polar_right_inv (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (h : ManifoldHalfSpace (n + 1)) : d.polarToFun u (d.polarInvFun u h) = h := by
  change (manifoldModel (n + 1)).symm
    (polarForward u (d.inverse (d.toFun (polarBackward u h.1)))) = h
  rw [d.inverse_apply, polarForward_polarBackward]
  exact (manifoldModel (n + 1)).left_inv h

theorem continuousOn_polarToFun (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ContinuousOn (d.polarToFun u) (Subtype.val ⁻¹' d.polarDomain u) :=
  (manifoldModel (n + 1)).continuous_symm.comp_continuousOn
    ((d.contMDiffOn_polarExtension u).continuousOn.comp continuous_subtype_val.continuousOn
      fun _ hx => hx)

theorem continuous_polarInvFun (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Continuous (d.polarInvFun u) :=
  (d.continuous.comp (contMDiff_polarBackward.continuous.comp
    continuous_subtype_val)).subtype_mk _

def polarChart (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    OpenPartialHomeomorph d.Exterior (ManifoldHalfSpace (n + 1)) where
  toFun := d.polarToFun u
  invFun := d.polarInvFun u
  source := Subtype.val ⁻¹' d.polarDomain u
  target := univ
  map_source' _ _ := mem_univ _
  map_target' h _ := d.polarInvFun_mem u h
  left_inv' x hx := d.polar_left_inv u x hx
  right_inv' h _ := d.polar_right_inv u h
  open_source := (d.isOpen_polarDomain u).preimage continuous_subtype_val
  open_target := isOpen_univ
  continuousOn_toFun := d.continuousOn_polarToFun u
  continuousOn_invFun := (d.continuous_polarInvFun u).continuousOn

def interiorDomain (p : M) : Set (Fin (n + 1) → ℝ) :=
  {w | 0 < w 0} ∩ logShift ⁻¹' ((chartAt (Fin (n + 1) → ℝ) p).target ∩
    (chartAt (Fin (n + 1) → ℝ) p).symm ⁻¹' d.core)

theorem isOpen_interiorDomain (p : M) : IsOpen (d.interiorDomain p) :=
  contDiffOn_logShift.continuousOn.isOpen_inter_preimage
    (isOpen_lt continuous_const (continuous_apply 0))
    ((chartAt (Fin (n + 1) → ℝ) p).isOpen_inter_preimage_symm d.isOpen_core)

open Classical in
def interiorChart (p : d.core) :
    OpenPartialHomeomorph d.Exterior (ManifoldHalfSpace (n + 1)) where
  toFun x := (manifoldModel (n + 1)).symm (expShift (chartAt (Fin (n + 1) → ℝ) p.1 x.1))
  invFun h :=
    if hx : (chartAt (Fin (n + 1) → ℝ) p.1).symm (logShift h.1) ∈ d.core then
      ⟨_, d.core_subset hx⟩
    else ⟨p.1, d.core_subset p.2⟩
  source := Subtype.val ⁻¹' ((chartAt (Fin (n + 1) → ℝ) p.1).source ∩ d.core)
  target := Subtype.val ⁻¹' d.interiorDomain p.1
  map_source' := by
    rintro x ⟨hx, hc⟩
    have h : ((manifoldModel (n + 1)).symm
        (expShift (chartAt (Fin (n + 1) → ℝ) p.1 x.1))).1 =
        expShift (chartAt (Fin (n + 1) → ℝ) p.1 x.1) :=
      model_symm_of_nonneg (by rw [expShift_zero]; positivity)
    refine ⟨?_, ?_⟩
    · change 0 < _
      rw [h, expShift_zero]
      positivity
    · have hl : logShift ((manifoldModel (n + 1)).symm
          (expShift (chartAt (Fin (n + 1) → ℝ) p.1 x.1))).1 =
          chartAt (Fin (n + 1) → ℝ) p.1 x.1 := by rw [h, logShift_expShift]
      rw [mem_preimage, hl]
      refine ⟨(chartAt (Fin (n + 1) → ℝ) p.1).map_source hx, ?_⟩
      rw [mem_preimage, (chartAt (Fin (n + 1) → ℝ) p.1).left_inv hx]
      exact hc
  map_target' := by
    rintro h ⟨_, ht, hc⟩
    rw [dite_eq_left (show (chartAt (Fin (n + 1) → ℝ) p.1).symm (logShift h.1) ∈ d.core from hc)]
    exact ⟨(chartAt (Fin (n + 1) → ℝ) p.1).map_target ht, hc⟩
  left_inv' := by
    rintro ⟨x, hx⟩ ⟨hs, hc⟩
    have h : ((manifoldModel (n + 1)).symm (expShift (chartAt (Fin (n + 1) → ℝ) p.1 x))).1 =
        expShift (chartAt (Fin (n + 1) → ℝ) p.1 x) :=
      model_symm_of_nonneg (by rw [expShift_zero]; positivity)
    have e : (chartAt (Fin (n + 1) → ℝ) p.1).symm (logShift ((manifoldModel (n + 1)).symm
        (expShift (chartAt (Fin (n + 1) → ℝ) p.1 x))).1) = x := by
      rw [h, logShift_expShift, (chartAt (Fin (n + 1) → ℝ) p.1).left_inv hs]
    have hm : (chartAt (Fin (n + 1) → ℝ) p.1).symm (logShift ((manifoldModel (n + 1)).symm
        (expShift (chartAt (Fin (n + 1) → ℝ) p.1 x))).1) ∈ d.core := e.symm ▸ hc
    exact (dite_eq_left hm).trans (Subtype.ext e)
  right_inv' := by
    rintro h ⟨h0, ht, hc⟩
    have hm : (chartAt (Fin (n + 1) → ℝ) p.1).symm (logShift h.1) ∈ d.core := hc
    refine (congrArg (fun z : d.Exterior =>
      (manifoldModel (n + 1)).symm (expShift (chartAt (Fin (n + 1) → ℝ) p.1 z.1)))
        (dite_eq_left hm)).trans ?_
    change (manifoldModel (n + 1)).symm (expShift (chartAt (Fin (n + 1) → ℝ) p.1
      ((chartAt (Fin (n + 1) → ℝ) p.1).symm (logShift h.1)))) = h
    rw [(chartAt (Fin (n + 1) → ℝ) p.1).right_inv ht, expShift_logShift h0]
    exact (manifoldModel (n + 1)).left_inv h
  open_source := ((chartAt (Fin (n + 1) → ℝ) p.1).open_source.inter d.isOpen_core).preimage
    continuous_subtype_val
  open_target := (d.isOpen_interiorDomain p.1).preimage continuous_subtype_val
  continuousOn_toFun :=
    (manifoldModel (n + 1)).continuous_symm.comp_continuousOn
      (contDiff_expShift.continuous.comp_continuousOn
        ((chartAt (Fin (n + 1) → ℝ) p.1).continuousOn.comp continuous_subtype_val.continuousOn
          fun _ hx => hx.1))
  continuousOn_invFun := by
    have h : ContinuousOn (fun h : ManifoldHalfSpace (n + 1) =>
        (chartAt (Fin (n + 1) → ℝ) p.1).symm (logShift h.1))
        (Subtype.val ⁻¹' d.interiorDomain p.1) :=
      (chartAt (Fin (n + 1) → ℝ) p.1).continuousOn_symm.comp
        (contDiffOn_logShift.continuousOn.comp continuous_subtype_val.continuousOn
          fun _ hh => hh.1) fun _ hh => hh.2.1
    refine IsEmbedding.subtypeVal.continuousOn_iff.2 (h.congr fun x hx => ?_)
    rw [comp_apply, dite_eq_left
      (show (chartAt (Fin (n + 1) → ℝ) p.1).symm (logShift x.1) ∈ d.core from hx.2.2)]

theorem exists_sphere_of_notMem_core {x : d.Exterior} (h : x.1 ∉ d.core) :
    ∃ y ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, d.toFun y = x.1 := by
  obtain ⟨y, hy, e⟩ := not_not.1 (show ¬x.1 ∉ d.toFun '' closedBall 0 1 from h)
  have h1 : 1 ≤ ‖y‖ := (d.apply_mem_iff y).1 (e ▸ x.2)
  exact ⟨y, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hy) h1), e⟩

theorem mem_polarDomain_of_notMem_core {x : d.Exterior} (h : x.1 ∉ d.core) :
    x.1 ∈ d.polarDomain (direction (d.inverse x.1)) := by
  obtain ⟨y, hy, e⟩ := d.exists_sphere_of_notMem_core h
  rw [← e, d.inverse_apply]
  exact ⟨y, ⟨ne_zero_of_mem_unit_sphere ⟨y, hy⟩,
    mem_chart_source (EuclideanSpace ℝ (Fin n)) (direction y)⟩, rfl⟩

open Classical in
instance : ChartedSpace (ManifoldHalfSpace (n + 1)) d.Exterior where
  atlas := range d.interiorChart ∪ range d.polarChart
  chartAt x :=
    if h : x.1 ∈ d.core then d.interiorChart ⟨x.1, h⟩
    else d.polarChart (direction (d.inverse x.1))
  mem_chart_source x := by
    split_ifs with h
    · exact ⟨mem_chart_source _ _, h⟩
    · exact d.mem_polarDomain_of_notMem_core h
  chart_mem_atlas x := by
    split_ifs with h
    · exact Or.inl (mem_range_self _)
    · exact Or.inr (mem_range_self _)

structure Extension (χ : OpenPartialHomeomorph d.Exterior (ManifoldHalfSpace (n + 1))) where
  domain : Set M
  codomain : Set (Fin (n + 1) → ℝ)
  forward : M → Fin (n + 1) → ℝ
  backward : (Fin (n + 1) → ℝ) → M
  isOpen_domain : IsOpen domain
  isOpen_codomain : IsOpen codomain
  contMDiffOn_forward :
    ContMDiffOn (closedModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ forward domain
  contMDiffOn_backward :
    ContMDiffOn 𝓘(ℝ, Fin (n + 1) → ℝ) (closedModel (n + 1)) ∞ backward codomain
  mem_domain : ∀ x ∈ χ.source, x.1 ∈ domain
  forward_eq : ∀ x ∈ χ.source, (χ x).1 = forward x.1
  mem_codomain : ∀ h ∈ χ.target, h.1 ∈ codomain
  backward_eq : ∀ h ∈ χ.target, (χ.symm h).1 = backward h.1

def polarChartExtension (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    d.Extension (d.polarChart u) where
  domain := d.polarDomain u
  codomain := univ
  forward z := polarForward u (d.inverse z)
  backward w := d.toFun (polarBackward u w)
  isOpen_domain := d.isOpen_polarDomain u
  isOpen_codomain := isOpen_univ
  contMDiffOn_forward := d.contMDiffOn_polarExtension u
  contMDiffOn_backward :=
    (d.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.comp
      contMDiff_polarBackward).contMDiffOn
  mem_domain _ hx := hx
  forward_eq := by
    rintro ⟨x, hx⟩ ⟨y, _, rfl⟩
    refine model_symm_of_nonneg ?_
    rw [d.inverse_apply, polarForward, Fin.cons_zero]
    exact Real.log_nonneg ((d.apply_mem_iff y).1 hx)
  mem_codomain _ _ := mem_univ _
  backward_eq _ _ := rfl

open Classical in
def interiorChartExtension (p : d.core) : d.Extension (d.interiorChart p) where
  domain := (chartAt (Fin (n + 1) → ℝ) p.1).source
  codomain := d.interiorDomain p.1
  forward z := expShift (chartAt (Fin (n + 1) → ℝ) p.1 z)
  backward w := (chartAt (Fin (n + 1) → ℝ) p.1).symm (logShift w)
  isOpen_domain := (chartAt (Fin (n + 1) → ℝ) p.1).open_source
  isOpen_codomain := d.isOpen_interiorDomain p.1
  contMDiffOn_forward :=
    contDiff_expShift.contMDiff.comp_contMDiffOn contMDiffOn_chart
  contMDiffOn_backward :=
    contMDiffOn_chart_symm.comp
      (contDiffOn_logShift.contMDiffOn.mono inter_subset_left) fun _ hw => hw.2.1
  mem_domain _ hx := hx.1
  forward_eq _ _ := model_symm_of_nonneg (by rw [expShift_zero]; positivity)
  mem_codomain _ hh := hh
  backward_eq h hh := by
    change Subtype.val (dite _ _ _) = _
    rw [dite_eq_left
      (show (chartAt (Fin (n + 1) → ℝ) p.1).symm (logShift h.1) ∈ d.core from hh.2.2)]

theorem nonempty_extension {χ : OpenPartialHomeomorph d.Exterior (ManifoldHalfSpace (n + 1))}
    (hχ : χ ∈ atlas (ManifoldHalfSpace (n + 1)) d.Exterior) : Nonempty (d.Extension χ) := by
  change χ ∈ range d.interiorChart ∪ range d.polarChart at hχ
  rcases hχ with ⟨p, rfl⟩ | ⟨u, rfl⟩
  · exact ⟨d.interiorChartExtension p⟩
  · exact ⟨d.polarChartExtension u⟩

instance : IsManifold (manifoldModel (n + 1)) ∞ d.Exterior := by
  refine isManifold_of_contDiffOn _ _ _ fun χ χ' hχ hχ' => ?_
  obtain ⟨E⟩ := d.nonempty_extension hχ
  obtain ⟨E'⟩ := d.nonempty_extension hχ'
  have smooth : ContMDiffOn 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
      (E'.forward ∘ E.backward) (E.codomain ∩ E.backward ⁻¹' E'.domain) :=
    E'.contMDiffOn_forward.comp (E.contMDiffOn_backward.mono inter_subset_left)
      inter_subset_right
  have key : ∀ w ∈ (manifoldModel (n + 1)).symm ⁻¹' (χ.symm ≫ₕ χ').source ∩
      range (manifoldModel (n + 1)),
      w ∈ E.codomain ∩ E.backward ⁻¹' E'.domain ∧
        ((manifoldModel (n + 1)) ∘ (χ.symm ≫ₕ χ') ∘ (manifoldModel (n + 1)).symm) w =
          (E'.forward ∘ E.backward) w := by
    rintro w ⟨hw, hr⟩
    have hv : ((manifoldModel (n + 1)).symm w).1 = w := (manifoldModel (n + 1)).right_inv hr
    have h₁ : (manifoldModel (n + 1)).symm w ∈ χ.target := hw.1
    have h₂ : χ.symm ((manifoldModel (n + 1)).symm w) ∈ χ'.source := hw.2
    have hb := E.backward_eq _ h₁
    rw [hv] at hb
    refine ⟨⟨hv ▸ E.mem_codomain _ h₁, ?_⟩, ?_⟩
    · rw [mem_preimage, ← hb]
      exact E'.mem_domain _ h₂
    · change (χ' (χ.symm ((manifoldModel (n + 1)).symm w))).1 = E'.forward (E.backward w)
      rw [E'.forward_eq _ h₂, hb]
  exact (contMDiffOn_iff_contDiffOn.1 (smooth.mono fun w hw => (key w hw).1)).congr
    fun w hw => (key w hw).2

def exterior : CompactManifold.{u} (manifoldModel (n + 1)) where
  carrier := d.Exterior

def inclusion (x : d.exterior) : M := Subtype.val (show d.Exterior from x)

theorem inclusion_injective : Injective d.inclusion := Subtype.val_injective

theorem contMDiff_inclusion_and_bijective_mfderiv (x : d.exterior) :
    ContMDiffAt (manifoldModel (n + 1)) (closedModel (n + 1)) ∞ d.inclusion x ∧
      Bijective (mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) d.inclusion x) := by
  set χ := chartAt (ManifoldHalfSpace (n + 1)) x with hχ
  obtain ⟨E⟩ := d.nonempty_extension (χ := χ) (chart_mem_atlas _ x)
  have hx : x ∈ χ.source := mem_chart_source _ x
  have coords : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
      (extChartAt (manifoldModel (n + 1)) x) x := contMDiffAt_extChartAt
  have hw : (χ x).1 ∈ E.codomain := E.mem_codomain _ (χ.map_source hx)
  have back : (extChartAt (manifoldModel (n + 1)) x x) = (χ x).1 := rfl
  have incl : d.inclusion =ᶠ[𝓝 x] E.backward ∘ extChartAt (manifoldModel (n + 1)) x := by
    filter_upwards [χ.open_source.mem_nhds hx] with y hy
    exact (congrArg d.inclusion (χ.left_inv hy)).symm.trans (E.backward_eq _ (χ.map_source hy))
  have smooth : ContMDiffAt (manifoldModel (n + 1)) (closedModel (n + 1)) ∞ d.inclusion x :=
    ((E.contMDiffOn_backward.contMDiffAt (E.isOpen_codomain.mem_nhds (back ▸ hw))).comp x
      coords).congr_of_eventuallyEq incl
  refine ⟨smooth, ?_⟩
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have forward : (E.forward ∘ d.inclusion) =ᶠ[𝓝 x] extChartAt (manifoldModel (n + 1)) x := by
    filter_upwards [χ.open_source.mem_nhds hx] with y hy
    exact (E.forward_eq y hy).symm
  have hF : MDifferentiableAt (closedModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) E.forward
      (d.inclusion x) :=
    (E.contMDiffOn_forward.contMDiffAt (E.isOpen_domain.mem_nhds (E.mem_domain x hx)))
      |>.mdifferentiableAt h1
  have chain := mfderiv_comp x hF (smooth.mdifferentiableAt h1)
  rw [forward.mfderiv_eq] at chain
  have inv : (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ)
      (extChartAt (manifoldModel (n + 1)) x) x).IsInvertible :=
    isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)
  have inj : Injective (show (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) from
      mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) d.inclusion x) := by
    intro a b h
    refine inv.injective ?_
    have ha := DFunLike.congr_fun chain a
    have hb := DFunLike.congr_fun chain b
    exact ha.trans ((congrArg (mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) E.forward
      (d.inclusion x)) h).trans hb.symm)
  exact ⟨inj, (LinearMap.injective_iff_surjective
    (f := (show (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) from
      mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) d.inclusion x).toLinearMap)).1 inj⟩

theorem chart_zero_eq_zero_iff (x : d.Exterior) :
    (chartAt (ManifoldHalfSpace (n + 1)) x x).1 0 = 0 ↔ x.1 ∈ d.toFun '' sphere 0 1 := by
  by_cases h : x.1 ∈ d.core
  · have e : chartAt (ManifoldHalfSpace (n + 1)) x = d.interiorChart ⟨x.1, h⟩ := dite_eq_left h
    rw [e, (d.interiorChartExtension ⟨x.1, h⟩).forward_eq x ⟨mem_chart_source _ _, h⟩]
    refine iff_of_false ?_ fun hs => h (image_mono sphere_subset_closedBall hs)
    change expShift (chartAt (Fin (n + 1) → ℝ) x.1 x.1) 0 ≠ 0
    rw [expShift_zero]
    exact (Real.exp_pos _).ne'
  · have e : chartAt (ManifoldHalfSpace (n + 1)) x =
        d.polarChart (direction (d.inverse x.1)) := dite_eq_right h
    have hm := d.mem_polarDomain_of_notMem_core h
    rw [e, (d.polarChartExtension (direction (d.inverse x.1))).forward_eq x hm]
    obtain ⟨y, hy, ey⟩ := d.exists_sphere_of_notMem_core h
    refine iff_of_true ?_ ⟨y, hy, ey⟩
    change polarForward (direction (d.inverse x.1)) (d.inverse x.1) 0 = 0
    rw [← ey, d.inverse_apply, polarForward, Fin.cons_zero, mem_sphere_zero_iff_norm.1 hy,
      Real.log_one]

theorem mem_boundary_iff (x : d.exterior) :
    x ∈ (manifoldModel (n + 1)).boundary d.exterior ↔ d.inclusion x ∈ d.toFun '' sphere 0 1 := by
  change (chartAt (ManifoldHalfSpace (n + 1)) x x).1 ∈
    frontier (range (manifoldModel (n + 1))) ↔ _
  rw [frontier_range_model]
  exact d.chart_zero_eq_zero_iff x

section Boundary

variable {S : CompactManifold.{u} (closedModel n)}
  (Φ : S ≃ₘ⟮closedModel n, 𝓡 n⟯ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

def boundaryMap (s : S) : d.exterior :=
  show d.Exterior from
    ⟨d.toFun (Φ s), (d.apply_mem_iff _).2 (mem_sphere_zero_iff_norm.1 (Φ s).2).ge⟩

theorem continuous_boundaryMap : Continuous (d.boundaryMap Φ) :=
  (d.continuous.comp (continuous_subtype_val.comp Φ.continuous)).subtype_mk _

theorem injective_boundaryMap : Injective (d.boundaryMap Φ) := fun _ _ h =>
  Φ.injective (Subtype.ext (d.injective (congrArg d.inclusion h)))

theorem isSmoothEmbedding_boundaryMap :
    Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ (d.boundaryMap Φ) := by
  refine ⟨?_, ((d.continuous_boundaryMap Φ).isClosedEmbedding
    (d.injective_boundaryMap Φ)).isEmbedding⟩
  refine Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun s => ?_
  set u := Φ s with hu
  set c : OpenPartialHomeomorph S (Fin n → ℝ) :=
    Φ.toHomeomorph.toOpenPartialHomeomorph.trans ((sphereChart u).trans
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).toHomeomorph.toOpenPartialHomeomorph)
    with hc
  have hsource : s ∈ c.source := ⟨mem_univ _, mem_chart_source _ u, mem_univ _⟩
  have forward : ContMDiffOn (closedModel n) (closedModel n) ∞ c c.source := by
    refine (PiLp.contDiff_ofLp (p := 2)).contMDiff.comp_contMDiffOn
      (contMDiffOn_chart.comp Φ.contMDiff.contMDiffOn fun x hx => hx.2.1)
  have backward : ContMDiffOn (closedModel n) (closedModel n) ∞ c.symm c.target :=
    (Φ.symm.contMDiff.comp ((contMDiff_sphereChart_symm u).comp
      (PiLp.contDiff_toLp (p := 2)).contMDiff)).contMDiffOn
  have hmax : c ∈ IsManifold.maximalAtlas (closedModel n) ∞ S :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c forward backward
  have hpolar : d.polarChart u ∈ IsManifold.maximalAtlas (manifoldModel (n + 1)) ∞ d.exterior :=
    IsManifold.subset_maximalAtlas (Or.inr (mem_range_self u))
  have htarget : d.boundaryMap Φ s ∈ (d.polarChart u).source :=
    ⟨u, ⟨ne_zero_of_mem_unit_sphere u, ?_⟩, rfl⟩
  swap
  · have hd : direction (u : EuclideanSpace ℝ (Fin (n + 1))) = u := by
      simpa only [one_smul] using direction_smul one_pos u
    rw [mem_preimage, hd]
    exact mem_chart_source (EuclideanSpace ℝ (Fin n)) u
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (d.continuous_boundaryMap Φ).continuousAt
    ((ContinuousLinearEquiv.prodComm ℝ (Fin n → ℝ) ℝ).trans
      (Fin.consEquivL ℝ fun _ : Fin (n + 1) => ℝ))
    c (d.polarChart u) hsource htarget hmax hpolar fun w hw => ?_
  have e : (Φ (c.symm w) : EuclideanSpace ℝ (Fin (n + 1))) =
      (sphereChart u).symm (WithLp.toLp 2 w) :=
    congrArg Subtype.val (Φ.apply_symm_apply ((sphereChart u).symm (WithLp.toLp 2 w)))
  have one : ‖(Φ (c.symm w) : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (Φ (c.symm w)).2
  have value : polarForward u (Φ (c.symm w) : EuclideanSpace ℝ (Fin (n + 1))) =
      Fin.cons 0 w := by
    have dir : direction (Φ (c.symm w) : EuclideanSpace ℝ (Fin (n + 1))) =
        (sphereChart u).symm (WithLp.toLp 2 w) := by
      rw [e]
      simpa only [one_smul] using direction_smul one_pos ((sphereChart u).symm (WithLp.toLp 2 w))
    rw [polarForward, one, Real.log_one, dir,
      (sphereChart u).right_inv (by rw [sphereChart_target]; exact mem_univ _)]
  change ((manifoldModel (n + 1)).symm
    (polarForward u (d.inverse (d.toFun (Φ (c.symm w)))))).1 = Fin.cons 0 w
  rw [d.inverse_apply, value]
  exact model_symm_of_nonneg (by rw [Fin.cons_zero])

def boundaryParametrization : BoundaryParametrization S d.exterior where
  toFun := d.boundaryMap Φ
  isSmoothEmbedding := d.isSmoothEmbedding_boundaryMap Φ
  range_eq := by
    ext x
    rw [d.mem_boundary_iff]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, (Φ s).2, rfl⟩
    · rintro ⟨y, hy, e⟩
      refine ⟨Φ.symm ⟨y, hy⟩, d.inclusion_injective ?_⟩
      change d.toFun (Φ (Φ.symm ⟨y, hy⟩)) = d.inclusion x
      rw [Φ.apply_symm_apply]
      exact e

end Boundary

end Disc

end Novikov.HomotopySphere.EvenSurgery.Closing
