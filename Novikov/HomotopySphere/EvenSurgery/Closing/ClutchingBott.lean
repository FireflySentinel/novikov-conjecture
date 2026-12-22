module

public import Novikov.HomotopySphere.EvenSurgery.Closing.Clutching

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Matrix Module Novikov.PontryaginDef Novikov.ThomSpace
open Novikov.Serre Novikov.Serre.VectorK
open scoped unitInterval Topology.Homotopy Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (HandleSphere)

def inversion {n : ℕ} (z : Fin n → ℝ) : OnePoint (Fin n → ℝ) :=
  if z = 0 then OnePoint.infty else ((‖z‖ ^ 2)⁻¹ • z : Fin n → ℝ)

theorem continuous_inversion (s : ℕ) : Continuous (inversion (n := s + 1)) := by
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  by_cases h : z₀ = 0
  · subst h
    have value : inversion (0 : Fin (s + 1) → ℝ) = OnePoint.infty := ite_eq_left rfl
    change Tendsto inversion (𝓝 0) (𝓝 (inversion 0))
    rw [value, ← nhdsNE_sup_pure (0 : Fin (s + 1) → ℝ)]
    refine Tendsto.sup ?_ ?_
    · have far : Tendsto (fun z : Fin (s + 1) → ℝ => ‖(‖z‖ ^ 2)⁻¹ • z‖) (𝓝[≠] 0) atTop := by
        have inv : Tendsto (fun z : Fin (s + 1) → ℝ => ‖z‖⁻¹) (𝓝[≠] 0) atTop :=
          tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
        refine inv.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have n0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        rw [norm_smul, norm_inv, norm_pow, norm_norm]
        field_simp
      refine (tendsto_coe_infty (s := s) (k := 0) far).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (ite_eq_right hz).symm
    · rw [tendsto_pure_left]
      intro U hU
      rw [value]
      exact mem_of_mem_nhds hU
  · have near : ∀ᶠ z in 𝓝 z₀, z ≠ 0 := isOpen_ne.mem_nhds h
    have c : ContinuousAt (fun z : Fin (s + 1) → ℝ =>
        (((‖z‖ ^ 2)⁻¹ • z : Fin (s + 1) → ℝ) : OnePoint (Fin (s + 1) → ℝ))) z₀ :=
      OnePoint.continuous_coe.continuousAt.comp
        (((continuous_norm.pow 2).continuousAt.inv₀
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))).smul continuousAt_id)
    refine c.congr ?_
    filter_upwards [near] with z hz
    exact (ite_eq_right hz).symm

def cubeNormalize {s : ℕ} (u : HandleSphere (s + 1)) : Fin (s + 1) → ℝ :=
  ‖WithLp.ofLp (u : EuclideanSpace ℝ (Fin (s + 1)))‖⁻¹ •
    WithLp.ofLp (u : EuclideanSpace ℝ (Fin (s + 1)))

theorem ofLp_sphere_ne_zero {s : ℕ} (u : HandleSphere (s + 1)) :
    WithLp.ofLp (u : EuclideanSpace ℝ (Fin (s + 1))) ≠ 0 := fun h =>
  ne_zero_of_mem_unit_sphere u ((WithLp.ofLp_eq_zero 2).mp h)

theorem norm_cubeNormalize {s : ℕ} (u : HandleSphere (s + 1)) : ‖cubeNormalize u‖ = 1 :=
  norm_smul_inv_norm (ofLp_sphere_ne_zero u)

theorem continuous_cubeNormalize (s : ℕ) : Continuous (cubeNormalize (s := s)) := by
  have c : Continuous fun u : HandleSphere (s + 1) =>
      WithLp.ofLp (u : EuclideanSpace ℝ (Fin (s + 1))) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  exact (c.norm.inv₀ fun u => norm_ne_zero_iff.mpr (ofLp_sphere_ne_zero u)).smul c

def polarPoint {s : ℕ} (p : HandleSphere (s + 1) × I) : OnePoint (Fin (s + 1) → ℝ) :=
  inversion (((p.2 : ℝ) / (1 - p.2)) • cubeNormalize p.1)

theorem polarPoint_zero {s : ℕ} (u : HandleSphere (s + 1)) : polarPoint (u, 0) = OnePoint.infty := by
  refine ite_eq_left ?_
  change ((0 : ℝ) / (1 - 0)) • cubeNormalize u = 0
  rw [zero_div, zero_smul]

theorem polarPoint_of_pos {s : ℕ} (u : HandleSphere (s + 1)) (t : I) (h0 : (t : ℝ) ≠ 0)
    (h1 : (t : ℝ) ≠ 1) : polarPoint (u, t) =
      ((((1 - (t : ℝ)) / t) • cubeNormalize u : Fin (s + 1) → ℝ) :
        OnePoint (Fin (s + 1) → ℝ)) := by
  have d : (1 : ℝ) - t ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have q : (t : ℝ) / (1 - t) ≠ 0 := div_ne_zero h0 d
  have u0 : cubeNormalize u ≠ 0 := by
    intro h
    have := norm_cubeNormalize u
    rw [h, norm_zero] at this
    exact zero_ne_one this
  refine (ite_eq_right (smul_ne_zero q u0)).trans (congrArg _ ?_)
  change (‖((t : ℝ) / (1 - t)) • cubeNormalize u‖ ^ 2)⁻¹ • ((t : ℝ) / (1 - t)) • cubeNormalize u = _
  rw [norm_smul, norm_cubeNormalize, mul_one, Real.norm_eq_abs, sq_abs, smul_smul]
  congr 1
  field_simp

def outerPoint {s : ℕ} (p : HandleSphere (s + 1) × I) : OnePoint (Fin (s + 1) → ℝ) :=
  if (p.2 : ℝ) = 1 then ((0 : Fin (s + 1) → ℝ) : OnePoint (Fin (s + 1) → ℝ)) else polarPoint p

theorem outerPoint_coe {s : ℕ} (u : HandleSphere (s + 1)) (t : I) (h : (1 : ℝ) / 2 ≤ t) :
    outerPoint (u, t) = ((((1 - (t : ℝ)) / t) • cubeNormalize u : Fin (s + 1) → ℝ) :
      OnePoint (Fin (s + 1) → ℝ)) := by
  by_cases h1 : (t : ℝ) = 1
  · refine (ite_eq_left h1).trans (congrArg _ ?_)
    rw [h1, sub_self, zero_div, zero_smul]
  · exact (ite_eq_right h1).trans (polarPoint_of_pos u t (by positivity) h1)

theorem continuous_outerPoint (s : ℕ) : Continuous (outerPoint (s := s)) := by
  have half : Continuous fun p : HandleSphere (s + 1) × I => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  let inner : HandleSphere (s + 1) × I → OnePoint (Fin (s + 1) → ℝ) := fun p =>
    ((((1 - max (p.2 : ℝ) (1 / 2)) / max (p.2 : ℝ) (1 / 2)) • cubeNormalize p.1 :
      Fin (s + 1) → ℝ) : OnePoint (Fin (s + 1) → ℝ))
  let outer : HandleSphere (s + 1) × I → OnePoint (Fin (s + 1) → ℝ) := fun p =>
    inversion ((min (p.2 : ℝ) (1 / 2) / (1 - min (p.2 : ℝ) (1 / 2))) • cubeNormalize p.1)
  have nc : Continuous fun p : HandleSphere (s + 1) × I => cubeNormalize p.1 :=
    (continuous_cubeNormalize s).comp continuous_fst
  have ic : Continuous inner := by
    have m : Continuous fun p : HandleSphere (s + 1) × I => max (p.2 : ℝ) (1 / 2) :=
      half.max continuous_const
    exact OnePoint.continuous_coe.comp (((continuous_const.sub m).div m fun p =>
      (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne').smul nc)
  have oc : Continuous outer := by
    have m : Continuous fun p : HandleSphere (s + 1) × I => min (p.2 : ℝ) (1 / 2) :=
      half.min continuous_const
    exact (continuous_inversion s).comp ((m.div (continuous_const.sub m) fun p =>
      (sub_pos.mpr (lt_of_le_of_lt (min_le_right _ _) (by norm_num))).ne').smul nc)
  have eq : outerPoint (s := s) = fun p => if (p.2 : ℝ) ≤ 1 / 2 then outer p else inner p := by
    funext p
    split_ifs with h
    · have ne : (p.2 : ℝ) ≠ 1 := by linarith
      change _ = inversion _
      rw [min_eq_left h]
      exact ite_eq_right ne
    · have h' : (1 : ℝ) / 2 ≤ p.2 := (not_le.mp h).le
      refine (outerPoint_coe p.1 p.2 h').trans ?_
      change _ = ((_ : Fin (s + 1) → ℝ) : OnePoint (Fin (s + 1) → ℝ))
      rw [max_eq_left h']
  rw [eq]
  refine continuous_if_le half continuous_const oc.continuousOn ic.continuousOn fun p hp => ?_
  change inversion _ = ((_ : Fin (s + 1) → ℝ) : OnePoint (Fin (s + 1) → ℝ))
  rw [hp, min_self, max_self]
  have h := polarPoint_of_pos p.1 p.2 (by rw [hp]; norm_num) (by rw [hp]; norm_num)
  rw [hp] at h
  change inversion (((p.2 : ℝ) / (1 - p.2)) • cubeNormalize p.1) = _ at h
  rwa [hp] at h

theorem surjective_outerPoint (s : ℕ) : Surjective (outerPoint (s := s)) := by
  intro y
  have base : HandleSphere (s + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  induction y using OnePoint.rec with
  | infty =>
    refine ⟨(base, 0), ?_⟩
    have ne : ((0 : I) : ℝ) ≠ 1 := by simp
    exact (ite_eq_right ne).trans (polarPoint_zero base)
  | coe y =>
    by_cases y0 : y = 0
    · refine ⟨(base, 1), ?_⟩
      exact (ite_eq_left Set.Icc.coe_one).trans (by rw [y0])
    set w : EuclideanSpace ℝ (Fin (s + 1)) := WithLp.toLp 2 y with hw
    have w0 : w ≠ 0 := fun h => y0 ((WithLp.toLp_eq_zero 2).mp h)
    let u : HandleSphere (s + 1) := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr
      (norm_smul_inv_norm w0)⟩
    have n0 : (0 : ℝ) < ‖y‖ := norm_pos_iff.mpr y0
    have dir : cubeNormalize u = ‖y‖⁻¹ • y := by
      have e : WithLp.ofLp (u : EuclideanSpace ℝ (Fin (s + 1))) = ‖w‖⁻¹ • y := rfl
      have c : (0 : ℝ) < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr w0)
      unfold cubeNormalize
      rw [e, norm_smul, Real.norm_of_nonneg c.le, smul_smul]
      congr 1
      field_simp
    let t : I := ⟨1 / (1 + ‖y‖), div_nonneg zero_le_one (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩
    have t0 : (t : ℝ) ≠ 0 := (div_pos one_pos (by linarith)).ne'
    have t1 : (t : ℝ) ≠ 1 := by
      intro h
      change 1 / (1 + ‖y‖) = 1 at h
      rw [div_eq_one_iff_eq (by linarith)] at h
      linarith
    refine ⟨(u, t), (ite_eq_right t1).trans ((polarPoint_of_pos u t t0 t1).trans
      (congrArg _ ?_))⟩
    have r : (1 - (t : ℝ)) / t = ‖y‖ := by
      change (1 - 1 / (1 + ‖y‖)) / (1 / (1 + ‖y‖)) = ‖y‖
      have : (1 : ℝ) + ‖y‖ ≠ 0 := by linarith
      field_simp
      ring
    rw [r, dir, smul_inv_smul₀ n0.ne']

def innerCube {s : ℕ} (p : HandleSphere (s + 1) × I) : Fin (s + 1) → I := fun i =>
  projIcc 0 1 zero_le_one
    (((1 - max (p.2 : ℝ) (1 / 2)) / max (p.2 : ℝ) (1 / 2) * cubeNormalize p.1 i + 1) / 2)

def farCube {s : ℕ} (p : HandleSphere (s + 1) × I) : Fin (s + 1) → I := fun i =>
  projIcc 0 1 zero_le_one
    ((min (p.2 : ℝ) (1 / 2) / (1 - min (p.2 : ℝ) (1 / 2)) * cubeNormalize p.1 i + 1) / 2)

theorem continuous_innerCube (s : ℕ) : Continuous (innerCube (s := s)) := by
  have m : Continuous fun p : HandleSphere (s + 1) × I => max (p.2 : ℝ) (1 / 2) :=
    (continuous_subtype_val.comp continuous_snd).max continuous_const
  refine continuous_pi fun i => continuous_projIcc.comp ((((continuous_const.sub m).div m
    fun p => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne').mul
      (((continuous_apply i).comp ((continuous_cubeNormalize s).comp continuous_fst)))).add
        continuous_const |>.div_const 2)

theorem continuous_farCube (s : ℕ) : Continuous (farCube (s := s)) := by
  have m : Continuous fun p : HandleSphere (s + 1) × I => min (p.2 : ℝ) (1 / 2) :=
    (continuous_subtype_val.comp continuous_snd).min continuous_const
  refine continuous_pi fun i => continuous_projIcc.comp (((m.div (continuous_const.sub m)
    fun p => (sub_pos.mpr (lt_of_le_of_lt (min_le_right _ _) (by norm_num))).ne').mul
      (((continuous_apply i).comp ((continuous_cubeNormalize s).comp continuous_fst)))).add
        continuous_const |>.div_const 2)

theorem cube_value {s : ℕ} (u : HandleSphere (s + 1)) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (fun i => 2 * ((projIcc (0 : ℝ) 1 zero_le_one ((r * cubeNormalize u i + 1) / 2) : ℝ)) - 1) =
      r • cubeNormalize u := by
  funext i
  have b : |cubeNormalize u i| ≤ 1 := by
    have := norm_le_pi_norm (cubeNormalize u) i
    rwa [norm_cubeNormalize, Real.norm_eq_abs] at this
  have q : |r * cubeNormalize u i| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul h1 b (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  obtain ⟨a, c⟩ := abs_le.mp q
  have m : (r * cubeNormalize u i + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [projIcc_of_mem zero_le_one m, Pi.smul_apply, smul_eq_mul]
  change 2 * ((r * cubeNormalize u i + 1) / 2) - 1 = _
  ring

def diskPoint {s : ℕ} (c : Fin (s + 1) → I) : Fin (s + 1) → ℝ := fun i => 2 * (c i : ℝ) - 1

theorem continuous_diskPoint (s : ℕ) : Continuous (diskPoint (s := s)) :=
  continuous_pi fun i => (continuous_const.mul
    (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const

theorem exists_lift_of_disk {s K : ℕ} (hK : 0 < K)
    (f : C((Fin (s + 1) → ℝ), OrientedPlane (K + K) K)) :
    ∃ F : C(Fin (s + 1) → I, Frame (K + K) K), ∀ c,
      Quotient.mk (frameSetoid (K + K) K) (F c) = f (diskPoint c) := by
  obtain ⟨A, hA⟩ := Quotient.mk_surjective (f 0)
  let H : C((Fin (s + 1) → I) × I, OrientedPlane (K + K) K) :=
    f.comp ⟨fun z => (z.2 : ℝ) • diskPoint z.1,
      (continuous_subtype_val.comp continuous_snd).smul
        ((continuous_diskPoint s).comp continuous_fst)⟩
  obtain ⟨G, hG, -⟩ := isSerreFibration_planeProjection (K + K) K hK (s + 1)
    (ContinuousMap.const _ A) H fun c => by
      change f (((0 : I) : ℝ) • diskPoint c) = Quotient.mk _ A
      rw [Set.Icc.coe_zero, zero_smul, hA]
  refine ⟨G.comp ⟨fun c => (c, 1), continuous_id.prodMk continuous_const⟩, fun c => ?_⟩
  have h := hG (c, 1)
  change Quotient.mk _ (G (c, 1)) = f (((1 : I) : ℝ) • diskPoint c) at h
  rwa [Set.Icc.coe_one, one_smul] at h

def frameEmbed {q q' k : ℕ} (e : Matrix (Fin q) (Fin k) ℝ → Matrix (Fin q') (Fin k) ℝ)
    (h : ∀ A : Matrix (Fin q) (Fin k) ℝ, Aᵀ * A = 1 → (e A)ᵀ * e A = 1)
    (m : ∀ (A : Matrix (Fin q) (Fin k) ℝ) (g : Matrix (Fin k) (Fin k) ℝ), e (A * g) = e A * g)
    (c : Continuous e) : C(OrientedPlane q k, OrientedPlane q' k) :=
  ⟨Quotient.map (fun A => ⟨e A.1, h _ A.2⟩) fun A B r => by
      obtain ⟨g, hg, r⟩ := r
      exact ⟨g, hg, by
        change e B.1 = e A.1 * g
        rw [r, m]⟩,
    Continuous.quotient_map' ((c.comp continuous_subtype_val).subtype_mk _) _⟩

theorem planeOperator_frameEmbed {q q' k : ℕ}
    (e : Matrix (Fin q) (Fin k) ℝ → Matrix (Fin q') (Fin k) ℝ) (h m c)
    (A : Frame q k) : planeOperator true (frameEmbed e h m c (Quotient.mk _ A)) =
      e A.1 * (e A.1)ᵀ :=
  planeOperator_true _

theorem exists_bott_clutching (j K : ℕ) (hK : 4 * (j + 1) + 1 < K) (hs : 0 < 4 * j + 3) :
    ∃ a : C(HandleSphere (4 * j + 3 + 1), Matrix.specialOrthogonalGroup (Fin K) ℝ),
      ∃ ha : a (basePoint (4 * j + 3) hs) = 1,
        ∀ (c : ∀ i : ℕ, LinearStableCochain (4 * (i + 1))),
          (∀ i, IsLinearStableCocycle (c i)) → (∀ i, LinearNormalizedPontryagin i (c i)) →
          planeClass c (Nat.le_add_left K K)
            ((cubeSphereModel (4 * j + 3)).descLoop
              (clutchLoop hs a ha (cubeLoop hs))) j ≠ 0 := by
  set s := 4 * j + 3 with hsd
  have K0 : 0 < K := by omega
  obtain ⟨f, hf⟩ := exists_grassmann_sphere_pontryagin_ne_zero (k := K) (d := K) (m := j + 1)
    (by omega) hK hK
  let f' : C(OnePoint (Fin (s + 1) → ℝ), OrientedPlane (K + K) K) := f
  obtain ⟨F1, hF1⟩ := exists_lift_of_disk (s := s) K0
    (f'.comp ⟨fun z => (z : OnePoint (Fin (s + 1) → ℝ)), OnePoint.continuous_coe⟩)
  obtain ⟨F2, hF2⟩ := exists_lift_of_disk (s := s) K0
    (f'.comp ⟨inversion, continuous_inversion s⟩)
  let E1 (p : HandleSphere (s + 1) × I) : Matrix (Fin (K + K)) (Fin K) ℝ := (F1 (innerCube p)).1
  let E2 (p : HandleSphere (s + 1) × I) : Matrix (Fin (K + K)) (Fin K) ℝ := (F2 (farCube p)).1
  have E1o (p : HandleSphere (s + 1) × I) : (E1 p)ᵀ * E1 p = 1 := (F1 (innerCube p)).2
  have E2o (p : HandleSphere (s + 1) × I) : (E2 p)ᵀ * E2 p = 1 := (F2 (farCube p)).2
  have E1c : Continuous E1 :=
    continuous_subtype_val.comp (F1.continuous.comp (continuous_innerCube s))
  have E2c : Continuous E2 :=
    continuous_subtype_val.comp (F2.continuous.comp (continuous_farCube s))
  have E1plane (p : HandleSphere (s + 1) × I) (h : (1 : ℝ) / 2 ≤ p.2) :
      Quotient.mk (frameSetoid (K + K) K) (F1 (innerCube p)) = f' (outerPoint p) := by
    have pos : (0 : ℝ) < p.2 := by linarith
    have r0 : 0 ≤ (1 - (p.2 : ℝ)) / p.2 := div_nonneg (by linarith [p.2.2.2]) pos.le
    have r1 : (1 - (p.2 : ℝ)) / p.2 ≤ 1 := by
      rw [div_le_one pos]
      linarith
    have v : diskPoint (innerCube p) = ((1 - (p.2 : ℝ)) / p.2) • cubeNormalize p.1 := by
      have e : innerCube p = fun i => projIcc (0 : ℝ) 1 zero_le_one
          (((1 - (p.2 : ℝ)) / p.2 * cubeNormalize p.1 i + 1) / 2) := by
        funext i
        unfold innerCube
        rw [max_eq_left h]
      rw [e]
      exact cube_value p.1 _ r0 r1
    rw [hF1]
    change f' (diskPoint (innerCube p) : OnePoint (Fin (s + 1) → ℝ)) = _
    rw [v, outerPoint_coe p.1 p.2 h]
  have E2plane (p : HandleSphere (s + 1) × I) (h : (p.2 : ℝ) ≤ 1 / 2) :
      Quotient.mk (frameSetoid (K + K) K) (F2 (farCube p)) = f' (outerPoint p) := by
    have d : (0 : ℝ) < 1 - p.2 := by linarith
    have r0 : 0 ≤ (p.2 : ℝ) / (1 - p.2) := div_nonneg p.2.2.1 d.le
    have r1 : (p.2 : ℝ) / (1 - p.2) ≤ 1 := by
      rw [div_le_one d]
      linarith
    have v : diskPoint (farCube p) = ((p.2 : ℝ) / (1 - p.2)) • cubeNormalize p.1 := by
      have e : farCube p = fun i => projIcc (0 : ℝ) 1 zero_le_one
          (((p.2 : ℝ) / (1 - p.2) * cubeNormalize p.1 i + 1) / 2) := by
        funext i
        unfold farCube
        rw [min_eq_left h]
      rw [e]
      exact cube_value p.1 _ r0 r1
    have ne : (p.2 : ℝ) ≠ 1 := by linarith
    rw [hF2]
    change f' (inversion (diskPoint (farCube p))) = _
    rw [v]
    exact congrArg f' (ite_eq_right ne).symm
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have seam (u : HandleSphere (s + 1)) : ∃ g : Matrix (Fin K) (Fin K) ℝ,
      g ∈ specialOrthogonalGroup (Fin K) ℝ ∧ E1 (u, mid) = E2 (u, mid) * g := by
    have h2 : Quotient.mk (frameSetoid (K + K) K) (F2 (farCube (u, mid))) =
        Quotient.mk (frameSetoid (K + K) K) (F1 (innerCube (u, mid))) :=
      (E2plane (u, mid) le_rfl).trans (E1plane (u, mid) le_rfl).symm
    exact Quotient.exact h2
  let g0 (u : HandleSphere (s + 1)) : Matrix (Fin K) (Fin K) ℝ := (E2 (u, mid))ᵀ * E1 (u, mid)
  have g0mem (u : HandleSphere (s + 1)) : g0 u ∈ specialOrthogonalGroup (Fin K) ℝ ∧
      E1 (u, mid) = E2 (u, mid) * g0 u := by
    obtain ⟨g, hg, e⟩ := seam u
    have eq : g0 u = g := by
      change (E2 (u, mid))ᵀ * E1 (u, mid) = g
      rw [e, ← Matrix.mul_assoc, E2o, Matrix.one_mul]
    rw [eq]
    exact ⟨hg, e⟩
  let b0 := basePoint s hs
  let G (u : HandleSphere (s + 1)) : specialOrthogonalGroup (Fin K) ℝ := ⟨g0 u, (g0mem u).1⟩
  have g0c : Continuous g0 := by
    have c : Continuous fun u : HandleSphere (s + 1) => (u, mid) :=
      continuous_id.prodMk continuous_const
    exact (E2c.comp c).matrix_transpose.matrix_mul (E1c.comp c)
  have Gc : Continuous G := g0c.subtype_mk _
  let a : C(HandleSphere (s + 1), specialOrthogonalGroup (Fin K) ℝ) :=
    ⟨fun u => (G b0)⁻¹ * G u, continuous_const.mul Gc⟩
  have ha : a b0 = 1 := inv_mul_cancel (G b0)
  refine ⟨a, ha, fun c hc hcn => ?_⟩
  set W := (cubeSphereModel s).descLoop (clutchLoop hs a ha (cubeLoop hs)) with hW
  let A (u : HandleSphere (s + 1)) : Matrix (Fin K) (Fin K) ℝ := (a u).1
  have Ac : Continuous A := continuous_subtype_val.comp a.continuous
  have Ao (u : HandleSphere (s + 1)) : (A u)ᵀ * A u = 1 :=
    (mem_orthogonalGroup_iff' (Fin K) ℝ).mp (mem_specialOrthogonalGroup_iff.mp (a u).2).1
  have Ao' (u : HandleSphere (s + 1)) : A u * (A u)ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin K) ℝ).mp (mem_specialOrthogonalGroup_iff.mp (a u).2).1
  have Adet (u : HandleSphere (s + 1)) : (A u).det = 1 :=
    (mem_specialOrthogonalGroup_iff.mp (a u).2).2
  let E2' (p : HandleSphere (s + 1) × I) : Matrix (Fin (K + K)) (Fin K) ℝ := E2 p * g0 b0
  have g0o : (g0 b0)ᵀ * g0 b0 = 1 :=
    (mem_orthogonalGroup_iff' (Fin K) ℝ).mp
      (mem_specialOrthogonalGroup_iff.mp (g0mem b0).1).1
  have g0o' : g0 b0 * (g0 b0)ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin K) ℝ).mp
      (mem_specialOrthogonalGroup_iff.mp (g0mem b0).1).1
  have E2'o (p : HandleSphere (s + 1) × I) : (E2' p)ᵀ * E2' p = 1 := by
    change (E2 p * g0 b0)ᵀ * (E2 p * g0 b0) = 1
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (E2 p)ᵀ, E2o, Matrix.one_mul, g0o]
  have Aeq (u : HandleSphere (s + 1)) : A u = (g0 b0)ᵀ * g0 u := by
    change ((G b0)⁻¹ * G u).1 = _
    rfl
  have glueE (u : HandleSphere (s + 1)) : E1 (u, mid) = E2' (u, mid) * A u := by
    change E1 (u, mid) = E2 (u, mid) * g0 b0 * A u
    rw [Aeq, Matrix.mul_assoc, ← Matrix.mul_assoc (g0 b0), g0o', Matrix.one_mul]
    exact (g0mem u).2
  let angle (p : HandleSphere (s + 1) × I) : ℝ := Real.pi / 2 * (p.2 : ℝ)
  have anglec : Continuous angle :=
    continuous_const.mul (continuous_subtype_val.comp continuous_snd)
  let M1 (p : HandleSphere (s + 1) × I) : Matrix (Fin (K + K)) (Fin K) ℝ :=
    clutchMatrix (A p.1) (angle p)
  let M2 (p : HandleSphere (s + 1) × I) : Matrix (Fin (K + K)) (Fin K) ℝ := M1 p * (A p.1)ᵀ
  have M1o (p : HandleSphere (s + 1) × I) : (M1 p)ᵀ * M1 p = 1 :=
    clutchMatrix_orthonormal (Ao p.1) _
  have M2o (p : HandleSphere (s + 1) × I) : (M2 p)ᵀ * M2 p = 1 := by
    change (M1 p * (A p.1)ᵀ)ᵀ * (M1 p * (A p.1)ᵀ) = 1
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (M1 p)ᵀ, M1o,
      Matrix.one_mul, Ao']
  have M1c : Continuous M1 := continuous_clutchMatrix (Ac.comp continuous_fst) anglec
  have M2c : Continuous M2 := M1c.matrix_mul (Ac.comp continuous_fst).matrix_transpose
  have glueM (u : HandleSphere (s + 1)) : M1 (u, mid) = M2 (u, mid) * A u := by
    change M1 (u, mid) = M1 (u, mid) * (A u)ᵀ * A u
    rw [Matrix.mul_assoc, Ao, Matrix.mul_one]
  set q := (K + K) + (K + K) with hq
  have size : K + (q - K) = q := by omega
  have k0 : 0 < q - K := by omega
  let B1 (t : I) (p : HandleSphere (s + 1) × I) : Matrix (Fin q) (Fin K) ℝ :=
    stack ((1 - (t : ℝ)) • E1 p) ((t : ℝ) • M1 p)
  let B2 (t : I) (p : HandleSphere (s + 1) × I) : Matrix (Fin q) (Fin K) ℝ :=
    stack ((1 - (t : ℝ)) • E2' p) ((t : ℝ) • M2 p)
  have inj (t : I) (E M : Matrix (Fin (K + K)) (Fin K) ℝ) (hE : Eᵀ * E = 1) (hM : Mᵀ * M = 1) :
      Function.Injective (stack ((1 - (t : ℝ)) • E) ((t : ℝ) • M)).mulVec := by
    by_cases h : (t : ℝ) = 1
    · exact injective_stack_right E hM (by rw [h]; exact one_ne_zero)
    · exact injective_stack_left M hE (sub_ne_zero.mpr (Ne.symm h))
  have inj1 (z : I × HandleSphere (s + 1) × I) : Function.Injective (B1 z.1 z.2).mulVec :=
    inj z.1 _ _ (E1o _) (M1o _)
  have inj2 (z : I × HandleSphere (s + 1) × I) : Function.Injective (B2 z.1 z.2).mulVec :=
    inj z.1 _ _ (E2'o _) (M2o _)
  have tc : Continuous fun z : I × HandleSphere (s + 1) × I => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have B1c : Continuous fun z : I × HandleSphere (s + 1) × I => B1 z.1 z.2 :=
    continuous_stack ((continuous_const.sub tc).smul (E1c.comp continuous_snd))
      (tc.smul (M1c.comp continuous_snd))
  have B2c : Continuous fun z : I × HandleSphere (s + 1) × I => B2 z.1 z.2 :=
    continuous_stack ((continuous_const.sub tc).smul
      ((E2c.comp continuous_snd).matrix_mul continuous_const))
      (tc.smul (M2c.comp continuous_snd))
  let γ (z : I × HandleSphere (s + 1) × I) : OrientedPlane q (q - K) :=
    if (z.2.2 : ℝ) ≤ 1 / 2 then orientedComplement size k0 (B2 z.1 z.2) (inj2 z)
    else orientedComplement size k0 (B1 z.1 z.2) (inj1 z)
  have seamB (t : I) (u : HandleSphere (s + 1)) :
      orientedComplement size k0 (B2 t (u, mid)) (inj2 (t, u, mid)) =
        orientedComplement size k0 (B1 t (u, mid)) (inj1 (t, u, mid)) := by
    have e : B1 t (u, mid) = B2 t (u, mid) * A u := by
      change stack _ _ = stack _ _ * A u
      rw [stack_mul, Matrix.smul_mul, Matrix.smul_mul, ← glueE, ← glueM]
    have i' : Function.Injective (B2 t (u, mid) * A u).mulVec := e ▸ inj1 (t, u, mid)
    have h := orientedComplement_mul size k0 (inj2 (t, u, mid)) (G := A u)
      (by rw [Adet]; exact one_pos) i'
    rw [← h]
    congr 1
    exact e.symm
  have γc : Continuous γ := by
    refine continuous_if_le (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
      continuous_const (continuous_orientedComplement size k0 _ B2c inj2).continuousOn
      (continuous_orientedComplement size k0 _ B1c inj1).continuousOn fun z hz => ?_
    have e : z.2.2 = mid := Subtype.ext hz
    obtain ⟨t, u, τ⟩ := z
    change τ = mid at e
    subst e
    exact seamB t u
  have ends (t : I) (u v : HandleSphere (s + 1)) (τ : I) (h : τ = 0 ∨ τ = 1) :
      γ (t, u, τ) = γ (t, v, τ) := by
    have congrOC : ∀ (X Y : Matrix (Fin q) (Fin K) ℝ) (hX : Function.Injective X.mulVec)
        (hY : Function.Injective Y.mulVec), X = Y →
        orientedComplement size k0 X hX = orientedComplement size k0 Y hY := by
      rintro X _ hX hY rfl
      rfl
    rcases h with rfl | rfl
    · have le : ((0 : I) : ℝ) ≤ 1 / 2 := by
        rw [Set.Icc.coe_zero]
        norm_num
      have far (w : HandleSphere (s + 1)) : farCube (w, 0) = fun _ => mid := by
        funext i
        unfold farCube
        refine Subtype.ext ?_
        change (projIcc (0 : ℝ) 1 zero_le_one ((min ((0 : I) : ℝ) (1 / 2) /
          (1 - min ((0 : I) : ℝ) (1 / 2)) * cubeNormalize w i + 1) / 2) : ℝ) = 1 / 2
        rw [Set.Icc.coe_zero, min_eq_left (by norm_num), zero_div, zero_mul, zero_add,
          projIcc_of_mem zero_le_one (by norm_num)]
      have M2v (w : HandleSphere (s + 1)) : M2 (w, 0) = stack 1 0 := by
        change clutchMatrix (A w) (Real.pi / 2 * ((0 : I) : ℝ)) * (A w)ᵀ = _
        rw [Set.Icc.coe_zero, mul_zero]
        unfold clutchMatrix
        rw [stack_mul]
        simp [Ao']
      refine (ite_eq_left le).trans (Eq.trans (congrOC _ _ _ (inj2 (t, v, 0)) ?_)
        (ite_eq_left le).symm)
      change stack _ _ = stack _ _
      have e2 : E2' (u, 0) = E2' (v, 0) := by
        change (F2 (farCube (u, 0))).1 * g0 b0 = (F2 (farCube (v, 0))).1 * g0 b0
        rw [far, far]
      rw [e2, M2v, M2v]
    · have gt : ¬((1 : I) : ℝ) ≤ 1 / 2 := by
        rw [Set.Icc.coe_one]
        norm_num
      have near (w : HandleSphere (s + 1)) : innerCube (w, 1) = fun _ => mid := by
        funext i
        unfold innerCube
        refine Subtype.ext ?_
        change (projIcc (0 : ℝ) 1 zero_le_one (((1 - max ((1 : I) : ℝ) (1 / 2)) /
          max ((1 : I) : ℝ) (1 / 2) * cubeNormalize w i + 1) / 2) : ℝ) = 1 / 2
        rw [Set.Icc.coe_one, max_eq_left (by norm_num), sub_self, zero_div, zero_mul, zero_add,
          projIcc_of_mem zero_le_one (by norm_num)]
      have M1v (w : HandleSphere (s + 1)) : M1 (w, 1) = stack 1 0 := by
        change clutchMatrix (A w) (Real.pi / 2 * ((1 : I) : ℝ)) = _
        rw [Set.Icc.coe_one, mul_one]
        unfold clutchMatrix
        simp
      refine (ite_eq_right gt).trans (Eq.trans (congrOC _ _ _ (inj1 (t, v, 1)) ?_)
        (ite_eq_right gt).symm)
      change stack _ _ = stack _ _
      have e1 : E1 (u, 1) = E1 (v, 1) := by
        change (F1 (innerCube (u, 1))).1 = (F1 (innerCube (v, 1))).1
        rw [near, near]
      rw [e1, M1v, M1v]
  let Q : C(I × HandleSphere (s + 1) × I, I × OnePoint (Fin (s + 1) → ℝ)) :=
    (ContinuousMap.id I).prodMap ⟨outerPoint, continuous_outerPoint s⟩
  have quot : IsQuotientMap Q := IsQuotientMap.of_surjective_continuous
    (surjective_id.prodMap (surjective_outerPoint s)) Q.continuous
  have fibre : ∀ (u v : HandleSphere (s + 1)) (τ τ₁ : I), outerPoint (u, τ) = outerPoint (v, τ₁) →
      (u, τ) = (v, τ₁) ∨ τ = τ₁ ∧ (τ = 0 ∨ τ = 1) := by
    intro u v τ τ₁ h
    have at1 : ∀ (w : HandleSphere (s + 1)) (ρ : I), ρ = 1 →
        outerPoint (w, ρ) = ((0 : Fin (s + 1) → ℝ) : OnePoint (Fin (s + 1) → ℝ)) := by
      rintro w ρ rfl
      exact ite_eq_left Set.Icc.coe_one
    have at0 : ∀ (w : HandleSphere (s + 1)) (ρ : I), ρ = 0 → outerPoint (w, ρ) = OnePoint.infty := by
      rintro w ρ rfl
      exact (ite_eq_right (by simp)).trans (polarPoint_zero w)
    have mid' : ∀ (w : HandleSphere (s + 1)) (ρ : I), ρ ≠ 0 → ρ ≠ 1 →
        ∃ y : Fin (s + 1) → ℝ, outerPoint (w, ρ) = y ∧ y = ((1 - (ρ : ℝ)) / ρ) • cubeNormalize w ∧
          ‖y‖ = (1 - (ρ : ℝ)) / ρ ∧ 0 < ‖y‖ := by
      intro w ρ r0 r1
      have r0' : (ρ : ℝ) ≠ 0 := fun h => r0 (Subtype.ext h)
      have r1' : (ρ : ℝ) ≠ 1 := fun h => r1 (Subtype.ext h)
      have pos : 0 < (1 - (ρ : ℝ)) / ρ := div_pos (sub_pos.mpr (lt_of_le_of_ne ρ.2.2 r1'))
        (lt_of_le_of_ne ρ.2.1 (Ne.symm r0'))
      have n : ‖((1 - (ρ : ℝ)) / ρ) • cubeNormalize w‖ = (1 - (ρ : ℝ)) / ρ := by
        rw [norm_smul, norm_cubeNormalize, mul_one, Real.norm_of_nonneg pos.le]
      exact ⟨_, (ite_eq_right r1').trans (polarPoint_of_pos w ρ r0' r1'), rfl, n, n.symm ▸ pos⟩
    by_cases t0 : τ = 0
    · have s0 : τ₁ = 0 := by
        by_contra s0
        rw [at0 u τ t0] at h
        by_cases s1 : τ₁ = 1
        · rw [at1 v τ₁ s1] at h
          exact OnePoint.infty_ne_coe _ h
        · obtain ⟨y, hy, -⟩ := mid' v τ₁ s0 s1
          rw [hy] at h
          exact OnePoint.infty_ne_coe _ h
      exact Or.inr ⟨t0.trans s0.symm, Or.inl t0⟩
    by_cases t1 : τ = 1
    · have s1 : τ₁ = 1 := by
        by_contra s1
        rw [at1 u τ t1] at h
        by_cases s0 : τ₁ = 0
        · rw [at0 v τ₁ s0] at h
          exact OnePoint.coe_ne_infty _ h
        · obtain ⟨y, hy, -, -, pos⟩ := mid' v τ₁ s0 s1
          rw [hy] at h
          rw [← OnePoint.coe_injective h, norm_zero] at pos
          exact lt_irrefl _ pos
      exact Or.inr ⟨t1.trans s1.symm, Or.inr t1⟩
    obtain ⟨y, hy, ye, yn, ypos⟩ := mid' u τ t0 t1
    rw [hy] at h
    have s0 : τ₁ ≠ 0 := fun s0 => by
      rw [at0 v τ₁ s0] at h
      exact OnePoint.coe_ne_infty _ h
    have s1 : τ₁ ≠ 1 := fun s1 => by
      rw [at1 v τ₁ s1] at h
      rw [OnePoint.coe_injective h, norm_zero] at ypos
      exact lt_irrefl _ ypos
    obtain ⟨z, hz, ze, zn, -⟩ := mid' v τ₁ s0 s1
    rw [hz] at h
    have yz := OnePoint.coe_injective h
    have radii : (1 - (τ : ℝ)) / τ = (1 - (τ₁ : ℝ)) / τ₁ := by rw [← yn, ← zn, yz]
    have τ0 : (τ : ℝ) ≠ 0 := fun h => t0 (Subtype.ext h)
    have τ₁0 : (τ₁ : ℝ) ≠ 0 := fun h => s0 (Subtype.ext h)
    have times : τ = τ₁ := by
      rw [div_eq_div_iff τ0 τ₁0] at radii
      exact Subtype.ext (by linarith)
    subst times
    have dirs : cubeNormalize u = cubeNormalize v := by
      have e : ((1 - (τ : ℝ)) / τ) • cubeNormalize u = ((1 - (τ : ℝ)) / τ) • cubeNormalize v := by
        rw [← ye, ← ze, yz]
      exact smul_right_injective _ (yn ▸ ypos.ne') e
    have uv : u = v := by
      have unit : ∀ w : HandleSphere (s + 1), (w : EuclideanSpace ℝ (Fin (s + 1))) =
          ‖WithLp.toLp 2 (cubeNormalize w)‖⁻¹ • WithLp.toLp 2 (cubeNormalize w) := by
        intro w
        have c : (0 : ℝ) < ‖WithLp.ofLp (w : EuclideanSpace ℝ (Fin (s + 1)))‖⁻¹ :=
          inv_pos.mpr (norm_pos_iff.mpr (ofLp_sphere_ne_zero w))
        have e : WithLp.toLp 2 (cubeNormalize w) =
            ‖WithLp.ofLp (w : EuclideanSpace ℝ (Fin (s + 1)))‖⁻¹ •
              (w : EuclideanSpace ℝ (Fin (s + 1))) := rfl
        rw [e, norm_smul, Real.norm_of_nonneg c.le, mem_sphere_zero_iff_norm.mp w.2, mul_one,
          inv_smul_smul₀ c.ne']
      refine Subtype.ext ?_
      rw [unit u, unit v, dirs]
    exact Or.inl (by rw [uv])
  have factor : FactorsThrough (⟨γ, γc⟩ : C(_, OrientedPlane q (q - K))) Q := by
    rintro ⟨t, u, τ⟩ ⟨t', v, τ₁⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    change t = t' at h1
    subst h1
    rcases fibre u v τ τ₁ h2 with e | ⟨e, edge⟩
    · change γ (t, u, τ) = γ (t, v, τ₁)
      rw [e]
    · subst e
      exact ends t u v τ edge
  set Γ := quot.lift ⟨γ, γc⟩ factor with hΓ
  have Γv (t : I) (p : HandleSphere (s + 1) × I) : Γ (t, outerPoint p) = γ (t, p) :=
    DFunLike.congr_fun (quot.lift_comp ⟨γ, γc⟩ factor) (t, p)
  obtain ⟨κ, κv, κ01⟩ := exists_reducedMap hs
  let P : C(HandleSphere (s + 1) × I, OnePoint (Fin (s + 1) → ℝ)) :=
    ⟨outerPoint, continuous_outerPoint s⟩
  have quotP : IsQuotientMap P := IsQuotientMap.of_surjective_continuous
    (surjective_outerPoint s) P.continuous
  have factorP : FactorsThrough κ P := by
    rintro ⟨u, τ⟩ ⟨v, τ₁⟩ h
    rcases fibre u v τ τ₁ h with e | ⟨e, edge⟩
    · rw [e]
    · subst e
      rw [κ01 u τ edge, κ01 v τ edge]
  set κ' := quotP.lift κ factorP with hκ'
  have κ'v (p : HandleSphere (s + 1) × I) : κ' (outerPoint p) = κ p :=
    DFunLike.congr_fun (quotP.lift_comp κ factorP) p
  have Wv (u : HandleSphere (s + 1)) (τ : I) :
      W (κ (u, τ)) = clutchPlane (a u) (Real.pi / 2 * (τ : ℝ)) := by
    obtain ⟨x, rfl⟩ := surjective_sphereCube hs u
    rw [κv]
    refine ((cubeSphereModel s).descLoop_map _ _).trans ?_
    change clutchPlane (a (sphereCube s hs (Fin.init (Fin.snoc x τ : Fin (s + 1) → I))))
      (Real.pi / 2 * ((Fin.snoc x τ : Fin (s + 1) → I) (Fin.last s) : ℝ)) = _
    rw [Fin.init_snoc, Fin.snoc_last]
  set h := W.comp κ' with hh
  have hv (p : HandleSphere (s + 1) × I) :
      h (outerPoint p) = Quotient.mk (frameSetoid (K + K) K) ⟨M1 p, M1o p⟩ := by
    change W (κ' (outerPoint p)) = _
    rw [κ'v]
    exact Wv p.1 p.2
  let e0 : C(OrientedPlane (K + K) K, OrientedPlane q K) :=
    frameEmbed (fun X => stack X 0)
      (fun X hX => by rw [stack_transpose_mul_stack, hX, Matrix.mul_zero, add_zero])
      (fun X g => by rw [stack_mul, Matrix.zero_mul])
      (continuous_stack continuous_id continuous_const)
  let e1 : C(OrientedPlane (K + K) K, OrientedPlane q K) :=
    frameEmbed (fun X => stack 0 X)
      (fun X hX => by rw [stack_transpose_mul_stack, hX, Matrix.mul_zero, zero_add])
      (fun X g => by rw [stack_mul, Matrix.zero_mul])
      (continuous_stack continuous_const continuous_id)
  have Kq : K ≤ q := by omega
  have oc0 (t : I) (y : OnePoint (Fin (s + 1) → ℝ)) (ht : t = 0) :
      planeOperator true (Γ (t, y)) = 1 - planeOperator true (e0 (f' y)) := by
    subst ht
    obtain ⟨p, rfl⟩ := surjective_outerPoint s y
    rw [Γv]
    have val (E M : Matrix (Fin (K + K)) (Fin K) ℝ) :
        stack ((1 - ((0 : I) : ℝ)) • E) (((0 : I) : ℝ) • M) = stack E 0 := by
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul]
    by_cases hp : (p.2 : ℝ) ≤ 1 / 2
    · have plane : f' (outerPoint p) = Quotient.mk (frameSetoid (K + K) K)
          ⟨(F2 (farCube p)).1 * g0 b0, E2'o p⟩ := by
        rw [← E2plane p hp]
        exact Quotient.sound (s := frameSetoid (K + K) K) ⟨g0 b0, (g0mem b0).1, rfl⟩
      rw [show γ (0, p) = orientedComplement size k0 (B2 0 p) (inj2 (0, p)) from ite_eq_left hp,
        plane, planeOperator_frameEmbed]
      have eq : B2 0 p = stack (E2' p) 0 := val _ _
      have o : (B2 0 p)ᵀ * B2 0 p = 1 := by
        rw [eq, stack_transpose_mul_stack, E2'o, Matrix.mul_zero, add_zero]
      rw [planeOperator_orientedComplement size k0 o, eq]
    · have plane : f' (outerPoint p) = Quotient.mk (frameSetoid (K + K) K) (F1 (innerCube p)) :=
        (E1plane p (not_le.mp hp).le).symm
      rw [show γ (0, p) = orientedComplement size k0 (B1 0 p) (inj1 (0, p)) from ite_eq_right hp,
        plane, planeOperator_frameEmbed]
      have eq : B1 0 p = stack (E1 p) 0 := val _ _
      have o : (B1 0 p)ᵀ * B1 0 p = 1 := by
        rw [eq, stack_transpose_mul_stack, E1o, Matrix.mul_zero, add_zero]
      rw [planeOperator_orientedComplement size k0 o, eq]
  have oc1 (y : OnePoint (Fin (s + 1) → ℝ)) :
      planeOperator true (Γ (1, y)) = 1 - planeOperator true (e1 (h y)) := by
    obtain ⟨p, rfl⟩ := surjective_outerPoint s y
    rw [Γv, hv, planeOperator_frameEmbed]
    have val (E M : Matrix (Fin (K + K)) (Fin K) ℝ) :
        stack ((1 - ((1 : I) : ℝ)) • E) (((1 : I) : ℝ) • M) = stack 0 M := by
      rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul]
    by_cases hp : (p.2 : ℝ) ≤ 1 / 2
    · rw [show γ (1, p) = orientedComplement size k0 (B2 1 p) (inj2 (1, p)) from ite_eq_left hp]
      have eq : B2 1 p = stack 0 (M2 p) := val _ _
      have o : (B2 1 p)ᵀ * B2 1 p = 1 := by
        rw [eq, stack_transpose_mul_stack, M2o, Matrix.mul_zero, zero_add]
      have same : stack (0 : Matrix (Fin (K + K)) (Fin K) ℝ) (M2 p) *
          (stack (0 : Matrix (Fin (K + K)) (Fin K) ℝ) (M2 p))ᵀ =
          stack (0 : Matrix (Fin (K + K)) (Fin K) ℝ) (M1 p) *
            (stack (0 : Matrix (Fin (K + K)) (Fin K) ℝ) (M1 p))ᵀ := by
        have r : stack (0 : Matrix (Fin (K + K)) (Fin K) ℝ) (M2 p) =
            stack (0 : Matrix (Fin (K + K)) (Fin K) ℝ) (M1 p) * (A p.1)ᵀ := by
          rw [stack_mul, Matrix.zero_mul]
        rw [r, transpose_mul, transpose_transpose, Matrix.mul_assoc,
          ← Matrix.mul_assoc (A p.1)ᵀ, Ao, Matrix.one_mul]
      rw [planeOperator_orientedComplement size k0 o, eq, same]
    · rw [show γ (1, p) = orientedComplement size k0 (B1 1 p) (inj1 (1, p)) from ite_eq_right hp]
      have eq : B1 1 p = stack 0 (M1 p) := val _ _
      have o : (B1 1 p)ᵀ * B1 1 p = 1 := by
        rw [eq, stack_transpose_mul_stack, M1o, Matrix.mul_zero, zero_add]
      rw [planeOperator_orientedComplement size k0 o, eq]
  let γ0 : C(OnePoint (Fin (s + 1) → ℝ), OrientedPlane q (q - K)) :=
    Γ.comp ⟨fun y => (0, y), continuous_const.prodMk continuous_id⟩
  let γ1 : C(OnePoint (Fin (s + 1) → ℝ), OrientedPlane q (q - K)) :=
    Γ.comp ⟨fun y => (1, y), continuous_const.prodMk continuous_id⟩
  have homotopic : γ0.Homotopic γ1 := ⟨{ toContinuousMap := Γ
                                         map_zero_left := fun _ => rfl
                                         map_one_left := fun _ => rfl }⟩
  have le' : q - K ≤ q := by omega
  have same : total c le' γ0 = total c le' γ1 := by
    refine PowerSeries.ext fun n => ?_
    cases n with
    | zero => rw [coeff_total_zero, coeff_total_zero]
    | succ i =>
      rw [coeff_total_succ, coeff_total_succ]
      exact congrArg _ (cohomologyMap_homotopic homotopic _ _)
  have m0 : total c le' γ0 * total c Kq (e0.comp f') = 1 :=
    total_complement_mul c hc hcn size le' Kq γ0 (e0.comp f') fun y => oc0 0 y rfl
  have m1 : total c le' γ1 * total c Kq (e1.comp h) = 1 :=
    total_complement_mul c hc hcn size le' Kq γ1 (e1.comp h) oc1
  have cancel : total c Kq (e0.comp f') = total c Kq (e1.comp h) := by
    rw [← same] at m1
    calc total c Kq (e0.comp f')
        = total c Kq (e0.comp f') * (total c le' γ0 * total c Kq (e1.comp h)) := by
          rw [m1, mul_one]
      _ = (total c le' γ0 * total c Kq (e0.comp f')) * total c Kq (e1.comp h) := by ring
      _ = total c Kq (e1.comp h) := by rw [m0, one_mul]
  have KK : K ≤ K + K := Nat.le_add_left K K
  have embed : ∀ (g : C(OnePoint (Fin (s + 1) → ℝ), OrientedPlane (K + K) K))
      (e : C(OrientedPlane (K + K) K, OrientedPlane q K))
      (V : Matrix (Fin q) (Fin (K + K)) ℝ), Vᵀ * V = 1 →
      (∀ P, planeOperator true (e P) = V * planeOperator true P * Vᵀ) →
      total c KK g = total c Kq (e.comp g) := by
    intro g e V hV he
    refine total_isometry c hc hcn KK Kq g (e.comp g)
      ⟨fun y => V * planeOperator true (g y),
        continuous_const.matrix_mul ((continuous_planeOperator true).comp g.continuous)⟩
      (fun y => ?_) fun y => ?_
    · change (V * planeOperator true (g y))ᵀ * (V * planeOperator true (g y)) = _
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul,
        planeOperator_transpose, planeOperator_idem]
    · change V * planeOperator true (g y) * (V * planeOperator true (g y))ᵀ =
        planeOperator true (e (g y))
      rw [transpose_mul, planeOperator_transpose, he, Matrix.mul_assoc,
        ← Matrix.mul_assoc (planeOperator true (g y)), planeOperator_idem, Matrix.mul_assoc]
  have op (V : Matrix (Fin q) (Fin (K + K)) ℝ) (e : C(OrientedPlane (K + K) K, OrientedPlane q K))
      (he : ∀ X : Frame (K + K) K, planeOperator true (e (Quotient.mk _ X)) =
        (V * X.1) * (V * X.1)ᵀ) (P : OrientedPlane (K + K) K) :
      planeOperator true (e P) = V * planeOperator true P * Vᵀ := by
    obtain ⟨X, rfl⟩ := Quotient.mk_surjective P
    rw [he, planeOperator_true, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X.1,
      ← Matrix.mul_assoc V]
  let V0 : Matrix (Fin q) (Fin (K + K)) ℝ :=
    stack (1 : Matrix (Fin (K + K)) (Fin (K + K)) ℝ) (0 : Matrix (Fin (K + K)) (Fin (K + K)) ℝ)
  let V1 : Matrix (Fin q) (Fin (K + K)) ℝ :=
    stack (0 : Matrix (Fin (K + K)) (Fin (K + K)) ℝ) (1 : Matrix (Fin (K + K)) (Fin (K + K)) ℝ)
  have one0 : V0ᵀ * V0 = 1 := by
    change (stack _ _)ᵀ * stack _ _ = _
    rw [stack_transpose_mul_stack, transpose_one, Matrix.one_mul, Matrix.mul_zero, add_zero]
  have one1 : V1ᵀ * V1 = 1 := by
    change (stack _ _)ᵀ * stack _ _ = _
    rw [stack_transpose_mul_stack, transpose_one, Matrix.one_mul, Matrix.mul_zero, zero_add]
  have t0 : total c KK f' = total c Kq (e0.comp f') := by
    refine embed f' e0 V0 one0 (op V0 e0 fun X => ?_)
    have v : V0 * X.1 = stack X.1 (0 : Matrix (Fin (K + K)) (Fin K) ℝ) := by
      change stack _ _ * X.1 = _
      rw [stack_mul, Matrix.one_mul, Matrix.zero_mul]
    rw [planeOperator_frameEmbed, v]
  have t1 : total c KK h = total c Kq (e1.comp h) := by
    refine embed h e1 V1 one1 (op V1 e1 fun X => ?_)
    have v : V1 * X.1 = stack (0 : Matrix (Fin (K + K)) (Fin K) ℝ) X.1 := by
      change stack _ _ * X.1 = _
      rw [stack_mul, Matrix.one_mul, Matrix.zero_mul]
    rw [planeOperator_frameEmbed, v]
  have totals : total c KK f' = total c KK h := t0.trans (cancel.trans t1.symm)
  have nonzero : planeClass c KK f' j ≠ 0 := by
    have q0 := hf j rfl (c j) (hc j) (hcn j)
    rw [planeTangentClass_eq_planeClass c rfl] at q0
    exact q0
  intro zero
  refine nonzero ((planeClass_eq_of_total_eq c KK KK f' h totals j).trans ?_)
  have pull : planeClass c KK h j =
      rationalCohomologyMap (TopCat.ofHom κ') (4 * (j + 1)) (planeClass c KK W j) := by
    unfold planeClass
    rw [hh]
    exact (cohomologyMap_comp (TopCat.ofHom κ') (TopCat.ofHom W) _ _).symm ▸ rfl
  rw [pull, zero, map_zero]

end Novikov.HomotopySphere.EvenSurgery.Closing
