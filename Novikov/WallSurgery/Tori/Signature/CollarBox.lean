module

public import Novikov.WallSurgery.Tori.Cobordism
public import Novikov.WallSurgery.Tori.Signature.Shrink
public import Novikov.WallSurgery.Tori.Signature.SurgeryData
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Data.Finset.Sort

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere closedModel)
open HomotopySphere (IsParallelizable)

variable {k n r q : ℕ}

def boxBandVector (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 1 (WithLp.ofLp z))

theorem boxBandVector_zero_coord (z : EuclideanSpace ℝ (Fin k)) : boxBandVector z 0 = 1 := rfl

theorem boxBandVector_succ (z : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    boxBandVector z i.succ = z i := rfl

theorem one_le_norm_boxBandVector (z : EuclideanSpace ℝ (Fin k)) : 1 ≤ ‖boxBandVector z‖ := by
  have h := PiLp.norm_apply_le (boxBandVector z) 0
  rwa [boxBandVector_zero_coord, norm_one] at h

theorem boxBandVector_ne_zero (z : EuclideanSpace ℝ (Fin k)) : boxBandVector z ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le one_pos (one_le_norm_boxBandVector z))

def boxBandPoint (z : EuclideanSpace ℝ (Fin k)) : HandleSphere (k + 1) :=
  ⟨‖boxBandVector z‖⁻¹ • boxBandVector z,
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (boxBandVector_ne_zero z))⟩

theorem contDiff_boxBandVector : ContDiff ℝ ∞ (boxBandVector (k := k)) := by
  refine PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]
    exact contDiff_const
  · simp only [Fin.cons_succ]
    exact (contDiff_apply ℝ (fun _ => ℝ) i).comp PiLp.contDiff_ofLp

def bandInverse (y : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => y i.succ / y 0

theorem boxBandPoint_zero (z : EuclideanSpace ℝ (Fin k)) :
    (boxBandPoint z : EuclideanSpace ℝ (Fin (k + 1))) 0 = ‖boxBandVector z‖⁻¹ := by
  change ‖boxBandVector z‖⁻¹ * boxBandVector z 0 = _
  rw [boxBandVector_zero_coord, mul_one]

theorem boxBandPoint_zero_pos (z : EuclideanSpace ℝ (Fin k)) :
    0 < (boxBandPoint z : EuclideanSpace ℝ (Fin (k + 1))) 0 := by
  rw [boxBandPoint_zero]
  exact inv_pos.2 (lt_of_lt_of_le one_pos (one_le_norm_boxBandVector z))

theorem bandInverse_boxBandPoint (z : EuclideanSpace ℝ (Fin k)) :
    bandInverse (boxBandPoint z : EuclideanSpace ℝ (Fin (k + 1))) = z := by
  refine PiLp.ext fun i => ?_
  change (‖boxBandVector z‖⁻¹ * boxBandVector z i.succ) / (boxBandPoint z : EuclideanSpace ℝ (Fin (k + 1))) 0
    = z i
  rw [boxBandPoint_zero, boxBandVector_succ]
  have : ‖boxBandVector z‖ ≠ 0 := norm_ne_zero_iff.2 (boxBandVector_ne_zero z)
  field_simp

theorem boxBandPoint_bandInverse (u : HandleSphere (k + 1))
    (h : 0 < (u : EuclideanSpace ℝ (Fin (k + 1))) 0) :
    boxBandPoint (bandInverse (u : EuclideanSpace ℝ (Fin (k + 1)))) = u := by
  set y : EuclideanSpace ℝ (Fin (k + 1)) := u.1 with hy
  have e : boxBandVector (bandInverse y) = (y 0)⁻¹ • y := by
    refine PiLp.ext fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · change 1 = (y 0)⁻¹ * y 0
      rw [inv_mul_cancel₀ h.ne']
    · change y i.succ / y 0 = (y 0)⁻¹ * y i.succ
      rw [div_eq_inv_mul]
  refine Subtype.ext ?_
  change ‖boxBandVector (bandInverse y)‖⁻¹ • boxBandVector (bandInverse y) = y
  have ny : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  rw [e, norm_smul, norm_inv, Real.norm_of_nonneg h.le, ny, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ h.ne', one_smul]

theorem contMDiff_boxBandPoint :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ (boxBandPoint (k := k)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have s : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin k) =>
      ‖boxBandVector z‖⁻¹ • boxBandVector z :=
    ((contDiff_boxBandVector.norm ℝ boxBandVector_ne_zero).inv fun z =>
      norm_ne_zero_iff.2 (boxBandVector_ne_zero z)).smul contDiff_boxBandVector
  exact s.contMDiff.codRestrict_sphere fun z => (boxBandPoint z).2

structure CollarChart (k n r : ℕ) (s : ℕ) where
  torus : Fin r ⊕ Fin s ≃ Fin n
  fiber : EuclideanSpace ℝ (Fin q) ≃L[ℝ] EuclideanSpace ℝ (Fin k) × ℝ × (Fin s → ℝ)

namespace CollarChart

variable {s : ℕ} (C : CollarChart (q := q) k n r s)

def sphereBall (k : ℕ) : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)) :=
  OpenPartialHomeomorph.univBall 0 (1 / 10)

def heightBall : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univBall (3 / 4) (1 / 8)

def circleBall : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univBall 0 (1 / 4)

theorem sphereBall_target (k : ℕ) : (sphereBall k).target = ball 0 (1 / 10) :=
  OpenPartialHomeomorph.univBall_target _ (by norm_num)

theorem heightBall_target : heightBall.target = ball (3 / 4) (1 / 8) :=
  OpenPartialHomeomorph.univBall_target _ (by norm_num)

theorem circleBall_target : circleBall.target = ball 0 (1 / 4) :=
  OpenPartialHomeomorph.univBall_target _ (by norm_num)

theorem sphereBall_source (k : ℕ) : (sphereBall k).source = univ :=
  OpenPartialHomeomorph.univBall_source _ _

theorem heightBall_source : heightBall.source = univ := OpenPartialHomeomorph.univBall_source _ _

theorem circleBall_source : circleBall.source = univ := OpenPartialHomeomorph.univBall_source _ _

theorem heightBall_mem (t : ℝ) : 5 / 8 < heightBall t ∧ heightBall t < 7 / 8 := by
  have h : heightBall t ∈ heightBall.target :=
    heightBall.map_source (by rw [heightBall_source]; exact mem_univ t)
  rw [heightBall_target, mem_ball, Real.dist_eq, abs_lt] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem circleBall_mem (t : ℝ) : -(1 / 4) < circleBall t ∧ circleBall t < 1 / 4 := by
  have h : circleBall t ∈ circleBall.target :=
    circleBall.map_source (by rw [circleBall_source]; exact mem_univ t)
  rw [circleBall_target, mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at h
  exact h

theorem norm_sphereBall (z : EuclideanSpace ℝ (Fin k)) : ‖sphereBall k z‖ < 1 / 10 := by
  have h : sphereBall k z ∈ (sphereBall k).target :=
    (sphereBall k).map_source (by rw [sphereBall_source]; exact mem_univ z)
  rwa [sphereBall_target, mem_ball_zero_iff] at h

def heightPoint (t : ℝ) : unitInterval :=
  ⟨heightBall t, ⟨by linarith [(heightBall_mem t).1], by linarith [(heightBall_mem t).2]⟩⟩

def spherePoint (x : EuclideanSpace ℝ (Fin q)) : HandleSphere (k + 1) :=
  boxBandPoint (sphereBall k (C.fiber x).1)

def torusPoint (a : Fin r → ℝ) (x : EuclideanSpace ℝ (Fin q)) : Fin n → ℝ :=
  fun i => Sum.elim a (fun j => circleBall ((C.fiber x).2.2 j)) (C.torus.symm i)

theorem spherePoint_mem_band (hk : 0 < k) (x : EuclideanSpace ℝ (Fin q)) :
    C.spherePoint x ∈ equatorBand k := by
  change |(boxBandPoint (sphereBall k (C.fiber x).1) : EuclideanSpace ℝ (Fin (k + 1)))
    (Fin.last k)| < Real.sin (Real.pi / 8)
  set z := sphereBall k (C.fiber x).1 with hz
  obtain ⟨i, hi⟩ : ∃ i : Fin k, Fin.last k = i.succ := by
    refine ⟨⟨k - 1, by omega⟩, Fin.ext ?_⟩
    simp only [Fin.val_last, Fin.val_succ]
    omega
  have small : |z i| < 1 / 10 := by
    refine lt_of_le_of_lt ?_ (norm_sphereBall (C.fiber x).1)
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le z i
  have le : |(boxBandPoint z : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| ≤ |z i| := by
    rw [hi]
    change |‖boxBandVector z‖⁻¹ * boxBandVector z i.succ| ≤ |z i|
    rw [boxBandVector_succ, abs_mul, abs_inv, abs_norm]
    exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (one_le_norm_boxBandVector z))
  have sine : (1 / 10 : ℝ) < Real.sin (Real.pi / 8) := by
    have p0 : (0 : ℝ) ≤ Real.pi / 8 := by positivity
    have p1 : Real.pi / 8 ≤ 1 := by linarith [Real.pi_le_four]
    have h := Real.sin_gt_sub_cube (x := Real.pi / 8) (by positivity)
    have lo : (3 / 8 : ℝ) < Real.pi / 8 := by linarith [Real.pi_gt_three]
    have hi' : Real.pi / 8 ≤ 1 / 2 := by linarith [Real.pi_le_four]
    have cube : (Real.pi / 8) ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ p0 hi' 3
    norm_num at cube
    linarith
  exact lt_of_le_of_lt le (lt_trans small sine)

def point (hk : 0 < k) (p : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q)) :
    collarDomain (k + 1) n (equatorBand k) :=
  ⟨(C.spherePoint p.2, C.torusPoint p.1 p.2, heightPoint (C.fiber p.2).2.1),
    C.spherePoint_mem_band hk p.2, by
      change heightBall (C.fiber p.2).2.1 < 1
      linarith [(heightBall_mem (C.fiber p.2).2.1).2]⟩

theorem torusPoint_inl (a : Fin r → ℝ) (x : EuclideanSpace ℝ (Fin q)) (i : Fin r) :
    C.torusPoint a x (C.torus (.inl i)) = a i := by
  simp [torusPoint]

theorem torusPoint_inr (a : Fin r → ℝ) (x : EuclideanSpace ℝ (Fin q)) (i : Fin s) :
    C.torusPoint a x (C.torus (.inr i)) = circleBall ((C.fiber x).2.2 i) := by
  simp [torusPoint]

theorem circle_injective {t t' : ℝ}
    (h : ((circleBall t : ℝ) : AddCircle (1 : ℝ)) = (circleBall t' : AddCircle (1 : ℝ))) :
    t = t' := by
  have m := circleBall_mem t
  have m' := circleBall_mem t'
  have e : circleBall t = circleBall t' := by
    have d : ((circleBall t - circleBall t' : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, h, sub_self]
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff 1).1 d
    rw [zsmul_eq_mul, mul_one] at hz
    have a1 : (z : ℝ) < 1 := by rw [hz]; linarith [m.2, m'.1]
    have a2 : -1 < (z : ℝ) := by rw [hz]; linarith [m.1, m'.2]
    have b1 : z < 1 := by exact_mod_cast a1
    have b2 : -1 < z := by exact_mod_cast a2
    have z0 : z = 0 := by omega
    rw [z0, Int.cast_zero] at hz
    linarith
  exact circleBall.injOn (by rw [circleBall_source]; exact mem_univ _)
    (by rw [circleBall_source]; exact mem_univ _) e

theorem collarPoint_eq_iff (hk : 0 < k) (p p' : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q)) :
    ((C.point hk p).1.1 = (C.point hk p').1.1 ∧
      torusMk (C.point hk p).1.2.1 = torusMk (C.point hk p').1.2.1 ∧
      (C.point hk p).1.2.2 = (C.point hk p').1.2.2) ↔
      torusMk p.1 = torusMk p'.1 ∧ p.2 = p'.2 := by
  constructor
  · rintro ⟨hu, ht, hs⟩
    have e1 : (C.fiber p.2).1 = (C.fiber p'.2).1 := by
      have h := congrArg (fun u : HandleSphere (k + 1) =>
        bandInverse (u : EuclideanSpace ℝ (Fin (k + 1)))) hu
      change bandInverse (boxBandPoint (sphereBall k (C.fiber p.2).1) :
          EuclideanSpace ℝ (Fin (k + 1))) =
        bandInverse (boxBandPoint (sphereBall k (C.fiber p'.2).1) :
          EuclideanSpace ℝ (Fin (k + 1))) at h
      rw [bandInverse_boxBandPoint, bandInverse_boxBandPoint] at h
      exact (sphereBall k).injOn (by rw [sphereBall_source]; exact mem_univ _)
        (by rw [sphereBall_source]; exact mem_univ _) h
    have e2 : (C.fiber p.2).2.1 = (C.fiber p'.2).2.1 := by
      have h : heightBall (C.fiber p.2).2.1 = heightBall (C.fiber p'.2).2.1 :=
        congrArg (fun s : unitInterval => (s : ℝ)) hs
      exact heightBall.injOn (by rw [heightBall_source]; exact mem_univ _)
        (by rw [heightBall_source]; exact mem_univ _) h
    have e3 : (C.fiber p.2).2.2 = (C.fiber p'.2).2.2 := funext fun i => by
      have h := congrFun ht (C.torus (.inr i))
      change ((C.torusPoint p.1 p.2 (C.torus (.inr i)) : ℝ) : AddCircle (1 : ℝ)) =
        (C.torusPoint p'.1 p'.2 (C.torus (.inr i)) : AddCircle (1 : ℝ)) at h
      rw [torusPoint_inr, torusPoint_inr] at h
      exact circle_injective h
    refine ⟨funext fun i => ?_, C.fiber.injective (Prod.ext e1 (Prod.ext e2 e3))⟩
    have h := congrFun ht (C.torus (.inl i))
    change ((C.torusPoint p.1 p.2 (C.torus (.inl i)) : ℝ) : AddCircle (1 : ℝ)) =
      (C.torusPoint p'.1 p'.2 (C.torus (.inl i)) : AddCircle (1 : ℝ)) at h
    rwa [torusPoint_inl, torusPoint_inl] at h
  · rintro ⟨ha, hx⟩
    refine ⟨by change C.spherePoint p.2 = C.spherePoint p'.2; rw [hx], funext fun i => ?_,
      by change heightPoint _ = heightPoint _; rw [hx]⟩
    change ((C.torusPoint p.1 p.2 i : ℝ) : AddCircle (1 : ℝ)) =
      (C.torusPoint p'.1 p'.2 i : AddCircle (1 : ℝ))
    obtain ⟨j, rfl⟩ := C.torus.surjective i
    rcases j with j | j
    · rw [torusPoint_inl, torusPoint_inl]
      exact congrFun ha j
    · rw [torusPoint_inr, torusPoint_inr, hx]

theorem isLocalDiffeomorph_point (hk : 0 < k) :
    IsLocalDiffeomorph (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q)))
      (collarModel (k + 1) n) ∞ (C.point hk) := by
  intro p₀
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set T : Set (collarDomain (k + 1) n (equatorBand k)) :=
    {c | 0 < (c.1.1 : EuclideanSpace ℝ (Fin (k + 1))) 0 ∧
      bandInverse (c.1.1 : EuclideanSpace ℝ (Fin (k + 1))) ∈ ball 0 (1 / 10) ∧
      (c.1.2.2 : ℝ) ∈ ball (3 / 4) (1 / 8) ∧
      ∀ j : Fin s, c.1.2.1 (C.torus (.inr j)) ∈ ball (0 : ℝ) (1 / 4)} with hT
  let back (c : collarDomain (k + 1) n (equatorBand k)) :
      (Fin r → ℝ) × EuclideanSpace ℝ (Fin q) :=
    (fun i => c.1.2.1 (C.torus (.inl i)), C.fiber.symm
      ((sphereBall k).symm (bandInverse (c.1.1 : EuclideanSpace ℝ (Fin (k + 1)))),
        heightBall.symm (c.1.2.2 : ℝ),
        fun j => circleBall.symm (c.1.2.1 (C.torus (.inr j)))))
  have uc : Continuous fun c : collarDomain (k + 1) n (equatorBand k) =>
      (c.1.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have tc (i : Fin n) : Continuous fun c : collarDomain (k + 1) n (equatorBand k) => c.1.2.1 i :=
    (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have sc : Continuous fun c : collarDomain (k + 1) n (equatorBand k) => (c.1.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have pos : IsOpen {c : collarDomain (k + 1) n (equatorBand k) |
      0 < (c.1.1 : EuclideanSpace ℝ (Fin (k + 1))) 0} :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp uc)
  have invc : ContinuousOn (fun c : collarDomain (k + 1) n (equatorBand k) =>
      bandInverse (c.1.1 : EuclideanSpace ℝ (Fin (k + 1))))
      {c | 0 < (c.1.1 : EuclideanSpace ℝ (Fin (k + 1))) 0} := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    exact (((PiLp.continuous_apply 2 _ i.succ).comp uc).continuousOn).div
      (((PiLp.continuous_apply 2 _ 0).comp uc).continuousOn) fun c hc => hc.ne'
  have Topen : IsOpen T := by
    have h1 := invc.isOpen_inter_preimage pos (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin k)))
      (ε := 1 / 10))
    have h2 : IsOpen {c : collarDomain (k + 1) n (equatorBand k) |
        (c.1.2.2 : ℝ) ∈ ball (3 / 4) (1 / 8)} := isOpen_ball.preimage sc
    have h3 : IsOpen {c : collarDomain (k + 1) n (equatorBand k) |
        ∀ j : Fin s, c.1.2.1 (C.torus (.inr j)) ∈ ball (0 : ℝ) (1 / 4)} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_ball.preimage (tc _)
    have e : T = ({c | 0 < (c.1.1 : EuclideanSpace ℝ (Fin (k + 1))) 0} ∩
        (fun c : collarDomain (k + 1) n (equatorBand k) =>
          bandInverse (c.1.1 : EuclideanSpace ℝ (Fin (k + 1)))) ⁻¹' ball 0 (1 / 10)) ∩
        ({c | (c.1.2.2 : ℝ) ∈ ball (3 / 4) (1 / 8)} ∩
          {c | ∀ j : Fin s, c.1.2.1 (C.torus (.inr j)) ∈ ball (0 : ℝ) (1 / 4)}) := by
      ext c
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩,
        fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩
    rw [e]
    exact h1.inter (h2.inter h3)
  have maps (p : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q)) : C.point hk p ∈ T := by
    refine ⟨boxBandPoint_zero_pos _, ?_, ?_, fun j => ?_⟩
    · change bandInverse (boxBandPoint (sphereBall k (C.fiber p.2).1) :
        EuclideanSpace ℝ (Fin (k + 1))) ∈ _
      rw [bandInverse_boxBandPoint, mem_ball_zero_iff]
      exact norm_sphereBall _
    · change heightBall (C.fiber p.2).2.1 ∈ _
      rw [← heightBall_target]
      exact heightBall.map_source (by rw [heightBall_source]; exact mem_univ _)
    · change C.torusPoint p.1 p.2 (C.torus (.inr j)) ∈ _
      rw [torusPoint_inr, ← circleBall_target]
      exact circleBall.map_source (by rw [circleBall_source]; exact mem_univ _)
  have left (p : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q)) : back (C.point hk p) = p := by
    refine Prod.ext (funext fun i => C.torusPoint_inl p.1 p.2 i) ?_
    change C.fiber.symm (_, _, _) = p.2
    refine (ContinuousLinearEquiv.symm_apply_eq _).2 (Prod.ext ?_ (Prod.ext ?_ (funext fun j => ?_)))
    · change (sphereBall k).symm (bandInverse (boxBandPoint (sphereBall k (C.fiber p.2).1) :
        EuclideanSpace ℝ (Fin (k + 1)))) = _
      rw [bandInverse_boxBandPoint]
      exact (sphereBall k).left_inv (by rw [sphereBall_source]; exact mem_univ _)
    · exact heightBall.left_inv (by rw [heightBall_source]; exact mem_univ _)
    · change circleBall.symm (C.torusPoint p.1 p.2 (C.torus (.inr j))) = _
      rw [torusPoint_inr]
      exact circleBall.left_inv (by rw [circleBall_source]; exact mem_univ _)
  have right (c : collarDomain (k + 1) n (equatorBand k)) (hc : c ∈ T) :
      C.point hk (back c) = c := by
    obtain ⟨h0, h1, h2, h3⟩ := hc
    have f : C.fiber (back c).2 = ((sphereBall k).symm
        (bandInverse (c.1.1 : EuclideanSpace ℝ (Fin (k + 1)))), heightBall.symm (c.1.2.2 : ℝ),
        fun j => circleBall.symm (c.1.2.1 (C.torus (.inr j)))) := C.fiber.apply_symm_apply _
    refine Subtype.ext (Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Subtype.ext ?_)))
    · change boxBandPoint (sphereBall k (C.fiber (back c).2).1) = c.1.1
      rw [f]
      change boxBandPoint (sphereBall k ((sphereBall k).symm
        (bandInverse (c.1.1 : EuclideanSpace ℝ (Fin (k + 1)))))) = c.1.1
      rw [(sphereBall k).right_inv (by rwa [sphereBall_target])]
      exact boxBandPoint_bandInverse _ h0
    · change C.torusPoint (back c).1 (back c).2 i = c.1.2.1 i
      obtain ⟨j, rfl⟩ := C.torus.surjective i
      rcases j with j | j
      · rw [torusPoint_inl]
      · rw [torusPoint_inr, f]
        exact circleBall.right_inv (by rw [circleBall_target]; exact h3 j)
    · change heightBall (C.fiber (back c).2).2.1 = (c.1.2.2 : ℝ)
      rw [f]
      exact heightBall.right_inv (by rwa [heightBall_target])
  have forward : ContMDiff (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q)))
      (collarModel (k + 1) n) ∞ (C.point hk) := by
    intro p
    have x2 : ContMDiffAt (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ (fun p => p.2) p := contMDiffAt_snd
    have fib : ContDiff ℝ ∞ C.fiber := C.fiber.contDiff
    have f1 := (contDiff_fst.comp fib).contMDiff.contMDiffAt.comp p x2
    have f2 := ((contDiff_fst.comp contDiff_snd).comp fib).contMDiff.contMDiffAt.comp p x2
    have f3 (j : Fin s) := ((contDiff_apply ℝ (fun _ : Fin s => ℝ) j).comp
      ((contDiff_snd.comp contDiff_snd).comp fib)).contMDiff.contMDiffAt.comp p x2
    have sb : ContDiff ℝ ∞ (sphereBall k) := OpenPartialHomeomorph.contDiff_univBall
    have hb : ContDiff ℝ ∞ heightBall := OpenPartialHomeomorph.contDiff_univBall
    have cb : ContDiff ℝ ∞ circleBall := OpenPartialHomeomorph.contDiff_univBall
    have c1 : ContMDiffAt (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q))) (𝓡 k) ∞
        (fun p => C.spherePoint p.2) p :=
      contMDiff_boxBandPoint.contMDiffAt.comp p (sb.contMDiff.contMDiffAt.comp p f1)
    have c2 : ContMDiffAt (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q)))
        𝓘(ℝ, Fin n → ℝ) ∞ (fun p => C.torusPoint p.1 p.2) p := by
      refine contMDiffAt_pi_module_iff.2 fun i => ?_
      obtain ⟨j, rfl⟩ := C.torus.surjective i
      rcases j with j | j
      · simp only [torusPoint_inl]
        have a : ContDiff ℝ ∞ fun a : Fin r → ℝ => a j := contDiff_apply ℝ (fun _ : Fin r => ℝ) j
        exact a.contMDiff.contMDiffAt.comp p contMDiffAt_fst
      · simp only [torusPoint_inr]
        exact cb.contMDiff.contMDiffAt.comp p (f3 j)
    have c3 : ContMDiffAt (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q))) (𝓡∂ 1) ∞
        (fun p => heightPoint (C.fiber p.2).2.1) p := by
      have e : (fun p : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q) =>
          heightPoint (C.fiber p.2).2.1) =
          fun p => projIcc 0 1 zero_le_one (heightBall (C.fiber p.2).2.1) := funext fun p => by
        rw [projIcc_of_mem]
        rfl
      rw [e]
      have m := heightBall_mem (C.fiber p.2).2.1
      have inner := hb.contMDiff.contMDiffAt.comp p f2
      exact ((contMDiffOn_projIcc (x := 0) (y := 1) (n := ∞)).contMDiffAt
        (Icc_mem_nhds (by linarith [m.1]) (by linarith [m.2]))).comp p inner
    exact HomotopySphere.contMDiffAt_opens (c1.prodMk (c2.prodMk c3))
  have inverse : ContMDiffOn (collarModel (k + 1) n)
      (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q))) ∞ back T := by
    intro c hc
    refine ContMDiffAt.contMDiffWithinAt ?_
    obtain ⟨h0, h1, h2, h3⟩ := hc
    have v : ContMDiffAt (collarModel (k + 1) n) (collarModel (k + 1) n) ∞
        (Subtype.val : collarDomain (k + 1) n (equatorBand k) → _) c :=
      contMDiff_subtype_val.contMDiffAt
    have pu : ContMDiffAt (collarModel (k + 1) n) (𝓡 k) ∞
        (fun c : collarDomain (k + 1) n (equatorBand k) => c.1.1) c := contMDiffAt_fst.comp c v
    have u : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
        (fun c : collarDomain (k + 1) n (equatorBand k) =>
          (c.1.1 : EuclideanSpace ℝ (Fin (k + 1)))) c :=
      (contMDiff_handleSphere_val (k + 1)).contMDiffAt.comp c pu
    have pt : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun c : collarDomain (k + 1) n (equatorBand k) => c.1.2.1) c :=
      contMDiffAt_fst.comp c (contMDiffAt_snd.comp c v)
    have ps : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ) ∞
        (fun c : collarDomain (k + 1) n (equatorBand k) => (c.1.2.2 : ℝ)) c :=
      (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).contMDiffAt.comp c
        (contMDiffAt_snd.comp c (contMDiffAt_snd.comp c v))
    have ti (i : Fin n) : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ) ∞
        (fun c : collarDomain (k + 1) n (equatorBand k) => c.1.2.1 i) c :=
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contMDiff.contMDiffAt.comp c pt
    have binv : ContDiffAt ℝ ∞ (bandInverse (k := k)) (c.1.1 : EuclideanSpace ℝ (Fin (k + 1))) := by
      refine PiLp.contDiff_toLp.contDiffAt.comp _ (contDiffAt_pi.2 fun i => ?_)
      have a (l : Fin (k + 1)) : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (k + 1)) => y l :=
        (contDiff_apply ℝ (fun _ : Fin (k + 1) => ℝ) l).comp PiLp.contDiff_ofLp
      exact (a i.succ).contDiffAt.div (a 0).contDiffAt h0.ne'
    have q1 : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
        (fun c : collarDomain (k + 1) n (equatorBand k) =>
          (sphereBall k).symm (bandInverse (c.1.1 : EuclideanSpace ℝ (Fin (k + 1))))) c := by
      have s : ContDiffAt ℝ ∞ (sphereBall k).symm
          (bandInverse (c.1.1 : EuclideanSpace ℝ (Fin (k + 1)))) :=
        OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (isOpen_ball.mem_nhds h1)
      exact ContMDiffAt.comp (g := fun y => (sphereBall k).symm (bandInverse y))
        (f := fun c : collarDomain (k + 1) n (equatorBand k) =>
          (c.1.1 : EuclideanSpace ℝ (Fin (k + 1)))) c (s.comp _ binv).contMDiffAt u
    have q2 : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ) ∞
        (fun c : collarDomain (k + 1) n (equatorBand k) => heightBall.symm (c.1.2.2 : ℝ)) c := by
      have s : ContDiffAt ℝ ∞ heightBall.symm (c.1.2.2 : ℝ) :=
        OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (isOpen_ball.mem_nhds h2)
      exact s.contMDiffAt.comp c ps
    have q3 : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ, Fin s → ℝ) ∞
        (fun c : collarDomain (k + 1) n (equatorBand k) =>
          fun j => circleBall.symm (c.1.2.1 (C.torus (.inr j)))) c := by
      refine contMDiffAt_pi_module_iff.2 fun j => ?_
      have s : ContDiffAt ℝ ∞ circleBall.symm (c.1.2.1 (C.torus (.inr j))) :=
        OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (isOpen_ball.mem_nhds (h3 j))
      exact s.contMDiffAt.comp c (ti _)
    have first : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ, Fin r → ℝ) ∞
        (fun c : collarDomain (k + 1) n (equatorBand k) => fun i => c.1.2.1 (C.torus (.inl i)))
        c := contMDiffAt_pi_module_iff.2 fun i => ti _
    have inner := q1.prodMk_space (q2.prodMk_space q3)
    have fs : ContDiff ℝ ∞ C.fiber.symm := C.fiber.symm.contDiff
    exact first.prodMk (fs.contMDiff.contMDiffAt.comp c inner)
  let Φ : PartialDiffeomorph (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q)))
      (collarModel (k + 1) n) ((Fin r → ℝ) × EuclideanSpace ℝ (Fin q))
      (collarDomain (k + 1) n (equatorBand k)) ∞ :=
    { toFun := C.point hk
      invFun := back
      source := univ
      target := T
      map_source' := fun p _ => maps p
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun p _ => left p
      right_inv' := right
      open_source := isOpen_univ
      open_target := Topen
      contMDiffOn_toFun := forward.contMDiffOn
      contMDiffOn_invFun := inverse }
  exact Φ.isLocalDiffeomorphAt _ _ _ (mem_univ p₀)

theorem radius_point (hk : 0 < k) (a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q)) :
    ‖((collarPoint (C.point hk a).1 : Target (k + 1) n).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ =
      1 - heightBall (C.fiber a.2).2.1 / 2 := by
  change ‖(1 - heightBall (C.fiber a.2).2.1 / 2) •
    (C.spherePoint a.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ = _
  have m := heightBall_mem (C.fiber a.2).2.1
  rw [norm_smul, mem_sphere_zero_iff_norm.1 (C.spherePoint a.2).2, mul_one,
    Real.norm_of_nonneg (by linarith [m.2])]

theorem collarPoint_point_eq_iff (hk : 0 < k) (a b : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q)) :
    (collarPoint (C.point hk a).1 : Target (k + 1) n) = collarPoint (C.point hk b).1 ↔
      torusMk a.1 = torusMk b.1 ∧ a.2 = b.2 := by
  rw [← C.collarPoint_eq_iff hk]
  constructor
  · intro h
    have hn := congrArg (fun z : Target (k + 1) n =>
      ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖) h
    change ‖((collarPoint (C.point hk a).1 : Target (k + 1) n).1 :
      EuclideanSpace ℝ (Fin (k + 1)))‖ = ‖((collarPoint (C.point hk b).1 : Target (k + 1) n).1 :
      EuclideanSpace ℝ (Fin (k + 1)))‖ at hn
    rw [radius_point, radius_point] at hn
    have hs : (C.point hk a).1.2.2 = (C.point hk b).1.2.2 := by
      refine Subtype.ext ?_
      change heightBall (C.fiber a.2).2.1 = heightBall (C.fiber b.2).2.1
      linarith
    refine ⟨?_, congrArg Prod.snd h, hs⟩
    have hd := congrArg (fun z : Target (k + 1) n => (z.1 : EuclideanSpace ℝ (Fin (k + 1)))) h
    change (1 - ((C.point hk a).1.2.2 : ℝ) / 2) •
        ((C.point hk a).1.1 : EuclideanSpace ℝ (Fin (k + 1))) =
      (1 - ((C.point hk b).1.2.2 : ℝ) / 2) •
        ((C.point hk b).1.1 : EuclideanSpace ℝ (Fin (k + 1))) at hd
    rw [← hs] at hd
    have ne : (1 - ((C.point hk a).1.2.2 : ℝ) / 2) ≠ 0 := by
      change 1 - heightBall (C.fiber a.2).2.1 / 2 ≠ 0
      have := (heightBall_mem (C.fiber a.2).2.1).2
      intro h
      linarith
    exact Subtype.ext (smul_right_injective _ ne hd)
  · rintro ⟨hu, ht, hs⟩
    refine Prod.ext (Subtype.ext ?_) ht
    change (1 - ((C.point hk a).1.2.2 : ℝ) / 2) •
        ((C.point hk a).1.1 : EuclideanSpace ℝ (Fin (k + 1))) =
      (1 - ((C.point hk b).1.2.2 : ℝ) / 2) •
        ((C.point hk b).1.1 : EuclideanSpace ℝ (Fin (k + 1)))
    rw [hu, hs]

theorem isOpenMap_collarPoint_point (hk : 0 < k) :
    IsOpenMap fun a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q) =>
      (collarPoint (C.point hk a).1 : Target (k + 1) n) := by
  refine isOpenMap_iff_nhds_le.2 fun a₀ => ?_
  set g := fun a : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q) =>
    (collarPoint (C.point hk a).1 : Target (k + 1) n) with hg
  let ρ (z : Target (k + 1) n) : ℝ := ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖
  let u (z : Target (k + 1) n) : EuclideanSpace ℝ (Fin (k + 1)) :=
    (ρ z)⁻¹ • (z.1 : EuclideanSpace ℝ (Fin (k + 1)))
  let w (z : Target (k + 1) n) : EuclideanSpace ℝ (Fin k) := bandInverse (u z)
  let h (z : Target (k + 1) n) : ℝ := 2 * (1 - ρ z)
  let lift (i : Fin n) (z : Target (k + 1) n) : ℝ :=
    AddCircle.equivIco (1 : ℝ) (C.torusPoint a₀.1 a₀.2 i - 1 / 2) (z.2 i)
  let c (z : Target (k + 1) n) (j : Fin s) : ℝ := lift (C.torus (.inr j)) z
  let σ (z : Target (k + 1) n) : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q) :=
    (fun i => lift (C.torus (.inl i)) z, C.fiber.symm
      ((sphereBall k).symm (w z), heightBall.symm (h z), fun j => circleBall.symm (c z j)))
  set z₀ := g a₀ with hz₀
  have ρ₀ : ρ z₀ = 1 - heightBall (C.fiber a₀.2).2.1 / 2 := C.radius_point hk a₀
  have m := heightBall_mem (C.fiber a₀.2).2.1
  have ρpos : 0 < ρ z₀ := by rw [ρ₀]; linarith [m.2]
  have u₀ : u z₀ = (C.spherePoint a₀.2 : EuclideanSpace ℝ (Fin (k + 1))) := by
    change (ρ z₀)⁻¹ • ((1 - heightBall (C.fiber a₀.2).2.1 / 2) •
      (C.spherePoint a₀.2 : EuclideanSpace ℝ (Fin (k + 1)))) = _
    rw [← ρ₀, smul_smul, inv_mul_cancel₀ ρpos.ne', one_smul]
  have w₀ : w z₀ = sphereBall k (C.fiber a₀.2).1 := by
    change bandInverse (u z₀) = _
    rw [u₀]
    exact bandInverse_boxBandPoint _
  have h₀ : h z₀ = heightBall (C.fiber a₀.2).2.1 := by
    change 2 * (1 - ρ z₀) = _
    rw [ρ₀]
    ring
  have lift₀ (i : Fin n) : lift i z₀ = C.torusPoint a₀.1 a₀.2 i := by
    change ((AddCircle.equivIco (1 : ℝ) (C.torusPoint a₀.1 a₀.2 i - 1 / 2)
      ((C.torusPoint a₀.1 a₀.2 i : ℝ) : AddCircle (1 : ℝ))) : ℝ) = _
    rw [AddCircle.equivIco_coe_eq ⟨by linarith, by linarith⟩]
  have c₀ (j : Fin s) : c z₀ j = circleBall ((C.fiber a₀.2).2.2 j) := by
    change lift (C.torus (.inr j)) z₀ = _
    rw [lift₀, torusPoint_inr]
  have σ₀ : σ z₀ = a₀ := by
    refine Prod.ext (funext fun i => ?_) ?_
    · change lift (C.torus (.inl i)) z₀ = a₀.1 i
      rw [lift₀, torusPoint_inl]
    change C.fiber.symm (_, _, _) = a₀.2
    refine (ContinuousLinearEquiv.symm_apply_eq _).2 (Prod.ext ?_ (Prod.ext ?_ (funext fun j => ?_)))
    · change (sphereBall k).symm (w z₀) = _
      rw [w₀]
      exact (sphereBall k).left_inv (by rw [sphereBall_source]; exact mem_univ _)
    · change heightBall.symm (h z₀) = _
      rw [h₀]
      exact heightBall.left_inv (by rw [heightBall_source]; exact mem_univ _)
    · change circleBall.symm (c z₀ j) = _
      rw [c₀]
      exact circleBall.left_inv (by rw [circleBall_source]; exact mem_univ _)
  have dc : Continuous fun z : Target (k + 1) n => (z.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
    continuous_subtype_val.comp continuous_fst
  have ρc : Continuous ρ := dc.norm
  have uc : ContinuousAt u z₀ := (ρc.continuousAt.inv₀ ρpos.ne').smul dc.continuousAt
  have u0pos : 0 < u z₀ 0 := by
    rw [u₀]
    exact boxBandPoint_zero_pos _
  have coord (l : Fin (k + 1)) : ContinuousAt (fun z => u z l) z₀ :=
    (PiLp.continuous_apply 2 _ l).continuousAt.comp uc
  have wc : ContinuousAt w z₀ := by
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    exact (coord i.succ).div (coord 0) u0pos.ne'
  have hc : ContinuousAt h z₀ :=
    continuousAt_const.mul (continuousAt_const.sub ρc.continuousAt)
  have liftc (i : Fin n) : ContinuousAt (lift i) z₀ := by
    have at_point : z₀.2 i = (C.torusPoint a₀.1 a₀.2 i : AddCircle (1 : ℝ)) := rfl
    have ne : z₀.2 i ≠ ((C.torusPoint a₀.1 a₀.2 i - 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [at_point]
      intro e
      have d : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        have := sub_eq_zero.2 e
        rwa [← AddCircle.coe_sub, sub_sub_cancel] at this
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 d
      rw [zsmul_eq_mul, mul_one] at hn
      have : (2 * n : ℤ) = 1 := by
        have : (2 * n : ℝ) = 1 := by rw [hn]; norm_num
        exact_mod_cast this
      omega
    have e := AddCircle.continuousAt_equivIco (1 : ℝ) (C.torusPoint a₀.1 a₀.2 i - 1 / 2) ne
    have p : ContinuousAt (fun z : Target (k + 1) n => z.2 i) z₀ :=
      ((continuous_apply i).comp continuous_snd).continuousAt
    exact continuous_subtype_val.continuousAt.comp
      (ContinuousAt.comp (f := fun z : Target (k + 1) n => z.2 i) (x := z₀) e p)
  have wball : w z₀ ∈ ball (0 : EuclideanSpace ℝ (Fin k)) (1 / 10) := by
    rw [w₀, mem_ball_zero_iff]
    exact norm_sphereBall _
  have hball : h z₀ ∈ ball (3 / 4 : ℝ) (1 / 8) := by
    rw [h₀, ← heightBall_target]
    exact heightBall.map_source (by rw [heightBall_source]; exact mem_univ _)
  have cball (j : Fin s) : c z₀ j ∈ ball (0 : ℝ) (1 / 4) := by
    rw [c₀, ← circleBall_target]
    exact circleBall.map_source (by rw [circleBall_source]; exact mem_univ _)
  have cc (j : Fin s) : ContinuousAt (fun z => c z j) z₀ := liftc _
  have σc : ContinuousAt σ z₀ := by
    refine (continuousAt_pi.2 fun i => liftc _).prodMk
      (C.fiber.symm.continuous.continuousAt.comp (?_ : ContinuousAt _ z₀))
    refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ (continuousAt_pi.2 fun j => ?_))
    · have s : ContinuousAt (sphereBall k).symm (w z₀) :=
        OpenPartialHomeomorph.continuousAt_symm _ (by rwa [sphereBall_target])
      exact s.comp wc
    · have s : ContinuousAt heightBall.symm (h z₀) :=
        OpenPartialHomeomorph.continuousAt_symm _ (by rwa [heightBall_target])
      exact s.comp hc
    · have s : ContinuousAt circleBall.symm (c z₀ j) :=
        OpenPartialHomeomorph.continuousAt_symm _ (by rw [circleBall_target]; exact cball j)
      exact ContinuousAt.comp (f := fun z => c z j) (x := z₀) s (cc j)
  have right : ∀ᶠ z in 𝓝 z₀, g (σ z) = z := by
    have e1 : ∀ᶠ z in 𝓝 z₀, 0 < ρ z := ρc.continuousAt.eventually_const_lt ρpos
    have e2 : ∀ᶠ z in 𝓝 z₀, 0 < u z 0 := (coord 0).eventually_const_lt u0pos
    have e3 : ∀ᶠ z in 𝓝 z₀, w z ∈ ball (0 : EuclideanSpace ℝ (Fin k)) (1 / 10) :=
      wc.preimage_mem_nhds (isOpen_ball.mem_nhds wball)
    have e4 : ∀ᶠ z in 𝓝 z₀, h z ∈ ball (3 / 4 : ℝ) (1 / 8) :=
      hc.preimage_mem_nhds (isOpen_ball.mem_nhds hball)
    have e5 : ∀ᶠ z in 𝓝 z₀, ∀ j, c z j ∈ ball (0 : ℝ) (1 / 4) :=
      eventually_all.2 fun j => (cc j).preimage_mem_nhds (isOpen_ball.mem_nhds (cball j))
    filter_upwards [e1, e2, e3, e4, e5] with z z1 z2 z3 z4 z5
    have f : C.fiber (σ z).2 = ((sphereBall k).symm (w z), heightBall.symm (h z),
        fun j => circleBall.symm (c z j)) := C.fiber.apply_symm_apply _
    have hh : heightBall (C.fiber (σ z).2).2.1 = h z := by
      rw [f]
      exact heightBall.right_inv (by rwa [heightBall_target])
    have sp : (C.spherePoint (σ z).2 : EuclideanSpace ℝ (Fin (k + 1))) = u z := by
      have nu : ‖u z‖ = 1 := by
        change ‖(ρ z)⁻¹ • (z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 z1.le)]
        exact inv_mul_cancel₀ z1.ne'
      have eq : boxBandPoint (bandInverse (u z)) = ⟨u z, mem_sphere_zero_iff_norm.2 nu⟩ :=
        boxBandPoint_bandInverse ⟨u z, mem_sphere_zero_iff_norm.2 nu⟩ z2
      change (boxBandPoint (sphereBall k (C.fiber (σ z).2).1) :
        EuclideanSpace ℝ (Fin (k + 1))) = _
      rw [f]
      change (boxBandPoint (sphereBall k ((sphereBall k).symm (w z))) :
        EuclideanSpace ℝ (Fin (k + 1))) = _
      rw [(sphereBall k).right_inv (by rwa [sphereBall_target])]
      exact congrArg Subtype.val eq
    refine Prod.ext (Subtype.ext ?_) (funext fun i => ?_)
    · change (1 - heightBall (C.fiber (σ z).2).2.1 / 2) •
        (C.spherePoint (σ z).2 : EuclideanSpace ℝ (Fin (k + 1))) =
        (z.1 : EuclideanSpace ℝ (Fin (k + 1)))
      rw [hh, sp, show 1 - h z / 2 = ρ z by simp only [h]; ring, smul_smul,
        mul_inv_cancel₀ z1.ne', one_smul]
    · change ((C.torusPoint (σ z).1 (σ z).2 i : ℝ) : AddCircle (1 : ℝ)) = z.2 i
      have v : C.torusPoint (σ z).1 (σ z).2 i = lift i z := by
        obtain ⟨j, rfl⟩ := C.torus.surjective i
        rcases j with j | j
        · rw [torusPoint_inl]
        · rw [torusPoint_inr, f]
          exact circleBall.right_inv (by rw [circleBall_target]; exact z5 j)
      rw [v]
      exact (AddCircle.equivIco (1 : ℝ) (C.torusPoint a₀.1 a₀.2 i - 1 / 2)).symm_apply_apply (z.2 i)
  have tend : Tendsto σ (𝓝 z₀) (𝓝 a₀) := by
    have := σc.tendsto
    rwa [σ₀] at this
  calc 𝓝 z₀ = map (g ∘ σ) (𝓝 z₀) := by
        rw [show map (g ∘ σ) (𝓝 z₀) = map id (𝓝 z₀) from map_congr right, map_id]
    _ = map g (map σ (𝓝 z₀)) := by rw [map_map]
    _ ≤ map g (𝓝 a₀) := map_mono tend

def normalBox (hk : 0 < k) {m : ℕ} (C : CollarChart (q := m + 1) k n r s)
    {ξ : Coefficient (k + 1) n (equatorBand k)} (x : NormalRep ξ)
    (hd : r + (m + 1) = k + 1 + n) (M : CompactManifold.{0} (closedModel (m + 1)))
    (d : HomotopySphere.EvenSurgery.Closing.Disc M) (par : IsParallelizable d.exterior) :
    NormalBox (shrinkRep x) r m where
  dimension := hd
  manifold := M
  disc := d
  parallelizable := par
  box := fun a => x.collar.toFun (C.point hk a)
  isLocalDiffeomorph_box := fun a => by
    exact IsLocalDiffeomorphAt.comp (hf := C.isLocalDiffeomorph_point hk a)
      (hg := x.collar.isLocalDiffeomorph _)
  box_eq_iff a b := (x.collar.eq_iff _ _).trans (C.collarPoint_eq_iff hk a b)
  tube := fun a => shrinkTarget (k + 1) n (collarPoint (C.point hk a).1)
  continuous_tube := (shrinkTarget (k + 1) n).continuous.comp
    (by
      have e : (fun a => (collarPoint (C.point hk a).1 : Target (k + 1) n)) =
          fun a => x.map (x.collar.toFun (C.point hk a)) :=
        funext fun a => (x.collar.map_toFun _).symm
      rw [e]
      exact x.map.continuous.comp (x.collar.isLocalDiffeomorph.contMDiff.continuous.comp
        (C.isLocalDiffeomorph_point hk).contMDiff.continuous))
  isOpenMap_tube := (shrinkTarget (k + 1) n).isOpenMap.comp (C.isOpenMap_collarPoint_point hk)
  tube_eq_iff a b := (shrinkTarget (k + 1) n).injective.eq_iff.trans
    (C.collarPoint_point_eq_iff hk a b)
  map_box a := congrArg (shrinkTarget (k + 1) n) (x.collar.map_toFun _)
  preimage p a e := by
    have e' : x.map p = collarPoint (C.point hk a).1 := (shrinkTarget (k + 1) n).injective e
    have mem : x.map p ∈ collarImage (k + 1) n (equatorBand k) := by
      have t : ((C.point hk a).1.2.2 : ℝ) < 1 := (C.point hk a).2.2
      have s0 : (0 : ℝ) ≤ (C.point hk a).1.2.2 := (C.point hk a).1.2.2.2.1
      rw [e']
      exact ⟨(C.point hk a).1.1, (C.point hk a).2.1, 1 - ((C.point hk a).1.2.2 : ℝ) / 2,
        ⟨by linarith, by linarith⟩, rfl⟩
    have mem' : p ∈ range x.collar.toFun := by
      rw [x.collar.range_toFun]
      exact mem
    obtain ⟨b, rfl⟩ := mem'
    rw [x.collar.map_toFun] at e'
    have h1 : (b.1.2.2 : ℝ) < 1 := b.2.2
    have hs : b.1.2.2 = (C.point hk a).1.2.2 := by
      have hn := congrArg (fun z : Target (k + 1) n =>
        ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖) e'
      change ‖(1 - (b.1.2.2 : ℝ) / 2) • (b.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ =
        ‖(1 - ((C.point hk a).1.2.2 : ℝ) / 2) •
          ((C.point hk a).1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ at hn
      have h2 : ((C.point hk a).1.2.2 : ℝ) < 1 := (C.point hk a).2.2
      rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 b.1.1.2,
        mem_sphere_zero_iff_norm.1 (C.point hk a).1.1.2, mul_one, mul_one,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)] at hn
      exact Subtype.ext (by linarith)
    have hd' := congrArg (fun z : Target (k + 1) n => (z.1 : EuclideanSpace ℝ (Fin (k + 1)))) e'
    change (1 - (b.1.2.2 : ℝ) / 2) • (b.1.1 : EuclideanSpace ℝ (Fin (k + 1))) =
      (1 - ((C.point hk a).1.2.2 : ℝ) / 2) •
        ((C.point hk a).1.1 : EuclideanSpace ℝ (Fin (k + 1))) at hd'
    rw [← hs] at hd'
    have ne : 1 - (b.1.2.2 : ℝ) / 2 ≠ 0 := fun h => by linarith
    exact (x.collar.eq_iff _ _).2 ⟨Subtype.ext (smul_right_injective _ ne hd'),
      congrArg Prod.snd e', hs⟩
  away a := by
    rintro ⟨u, -, ρ, hρ, e⟩
    have m1 := heightBall_mem (C.fiber a.2).2.1
    have n1 : ‖((shrinkTarget (k + 1) n (collarPoint (C.point hk a).1)).1 :
        EuclideanSpace ℝ (Fin (k + 1)))‖ = ρ := by
      rw [e, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one,
        Real.norm_of_nonneg (le_trans (by norm_num) hρ.1.le)]
    rw [shrinkTarget_fst, norm_radialScale shrinkFactor_pos, C.radius_point hk,
      shrinkFactor_of_le (by linarith [m1.1])] at n1
    linarith [hρ.1, m1.1]

end CollarChart

end Novikov.WallSurgery.Tori
