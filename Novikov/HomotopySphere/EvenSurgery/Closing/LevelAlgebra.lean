module

public import Novikov.HomotopySphere.EvenSurgery.Closing.BoundaryMatrix
public import Novikov.HomotopySphere.EvenSurgery.Plumbing.Framing
public import Novikov.HomotopySphere.EvenSurgery.Plumbing.Twist
public import Novikov.HomotopySphere.Framed.Cobordant.Tube

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module
open scoped RealInnerProductSpace unitInterval

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (HandleSphere)

def joinL (s k : ℕ) : (EuclideanSpace ℝ (Fin (s + 1)) × (Fin k → ℝ)) →L[ℝ]
    (Fin (s + (k + 1)) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => sphereJoin s k q.1 q.2
      map_add' := fun a c => by
        funext l
        change Fin.append (WithLp.ofLp (a.1 + c.1)) (a.2 + c.2) _ =
          Fin.append (WithLp.ofLp a.1) a.2 _ + Fin.append (WithLp.ofLp c.1) c.2 _
        generalize Fin.cast _ l = x
        induction x using Fin.addCases with
        | left x => simp only [Fin.append_left]; rfl
        | right x => simp only [Fin.append_right]; rfl
      map_smul' := fun t a => by
        funext l
        change Fin.append (WithLp.ofLp (t • a.1)) (t • a.2) _ =
          t * Fin.append (WithLp.ofLp a.1) a.2 _
        generalize Fin.cast _ l = x
        induction x using Fin.addCases with
        | left x => simp only [Fin.append_left]; rfl
        | right x => simp only [Fin.append_right]; rfl }

def consZeroL (m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => Fin.cons 0 a
      map_add' := fun a b => funext fun l => by
        refine Fin.cases ?_ (fun l => ?_) l
        · exact (add_zero 0).symm
        · rfl
      map_smul' := fun c a => funext fun l => by
        refine Fin.cases ?_ (fun l => ?_) l
        · exact (mul_zero c).symm
        · rfl }

def normalPart {s : ℕ} (u : HandleSphere (s + 1)) :
    EuclideanSpace ℝ (Fin (s + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (s + 1)) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (s + 1))) -
    (innerSL ℝ (u : EuclideanSpace ℝ (Fin (s + 1)))).smulRight
      (u : EuclideanSpace ℝ (Fin (s + 1)))

def tailL (k : ℕ) : (Fin (k + 1) → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj a.succ

def radialL (s k : ℕ) (u : HandleSphere (s + 1)) :
    (Fin (k + 1) → ℝ) →L[ℝ] (Fin (s + (k + 1)) → ℝ) :=
  joinL s k ∘L ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) 0).smulRight
    (u : EuclideanSpace ℝ (Fin (s + 1)))).prod (tailL k)

def baseL (s k : ℕ) (u : HandleSphere (s + 1)) : Fin (s + (k + 1)) → ℝ :=
  joinL s k ((u : EuclideanSpace ℝ (Fin (s + 1))), 0)

def tangentL (s k : ℕ) (u : HandleSphere (s + 1)) :
    EuclideanSpace ℝ (Fin (s + 1)) →L[ℝ] (Fin (s + (k + 1)) → ℝ) :=
  joinL s k ∘L (normalPart u).prod 0

theorem injective_cubeCoordsDeriv (N : ℕ) (y : Fin N → ℝ) : Injective (cubeCoordsDeriv N y) :=
  ((cubeCoordsDeriv N y).toContinuousLinearEquivOfDetNeZero
    (det_cubeCoordsDeriv_pos _ _).ne').injective

theorem continuous_cubeCoordsDeriv (N : ℕ) : Continuous (cubeCoordsDeriv N) := by
  refine continuous_clm_apply.mpr fun v => continuous_pi fun a => ?_
  change Continuous fun y : Fin N → ℝ => Real.sigmoid (y a) * (1 - Real.sigmoid (y a)) * v a
  have c : Continuous fun y : Fin N → ℝ => Real.sigmoid (y a) :=
    contDiff_sigmoid.continuous.comp (continuous_apply a)
  exact (c.mul (continuous_const.sub c)).mul continuous_const

theorem det_toMatrix_ne_zero {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Injective L) :
    (LinearMap.toMatrix' L).det ≠ 0 := by
  intro hd
  obtain ⟨z, z0, hz⟩ := exists_mulVec_eq_zero_iff.mpr hd
  rw [LinearMap.toMatrix'_mulVec] at hz
  exact z0 (hL (hz.trans (map_zero L).symm))

theorem eq_zero_of_join {s k : ℕ} {a : EuclideanSpace ℝ (Fin (s + 1))} {c : Fin k → ℝ}
    (h : joinL s k (a, c) = 0) : a = 0 ∧ c = 0 := by
  have parts := congrArg (sphereSplit s k) (show sphereJoin s k a c = 0 from h)
  rw [sphereSplit_sphereJoin] at parts
  have z : sphereSplit s k (0 : Fin (s + (k + 1)) → ℝ) = (0, 0) :=
    Prod.ext (PiLp.ext fun _ => rfl) rfl
  rw [z] at parts
  exact Prod.mk.injEq _ _ _ _ ▸ parts

theorem inner_sphere_self {s : ℕ} (u : HandleSphere (s + 1)) :
    ⟪(u : EuclideanSpace ℝ (Fin (s + 1))), (u : EuclideanSpace ℝ (Fin (s + 1)))⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2, one_pow]

theorem normalPart_apply {s : ℕ} (u : HandleSphere (s + 1))
    (z : EuclideanSpace ℝ (Fin (s + 1))) : normalPart u z =
      z - ⟪(u : EuclideanSpace ℝ (Fin (s + 1))), z⟫ • (u : EuclideanSpace ℝ (Fin (s + 1))) :=
  rfl

theorem continuous_radialL {s k : ℕ} {X : Type*} [TopologicalSpace X]
    {u : X → HandleSphere (s + 1)} (hu : Continuous u) {v : X → Fin (k + 1) → ℝ}
    (hv : Continuous v) : Continuous fun p => radialL s k (u p) (v p) := by
  change Continuous fun p => joinL s k
    (v p 0 • (u p : EuclideanSpace ℝ (Fin (s + 1))), tailL k (v p))
  exact (joinL s k).continuous.comp ((((continuous_apply 0).comp hv).smul
    (continuous_subtype_val.comp hu)).prodMk ((tailL k).continuous.comp hv))

theorem continuous_baseL {s k : ℕ} {X : Type*} [TopologicalSpace X]
    {u : X → HandleSphere (s + 1)} (hu : Continuous u) :
    Continuous fun p => baseL s k (u p) :=
  (joinL s k).continuous.comp ((continuous_subtype_val.comp hu).prodMk continuous_const)

theorem continuous_tangentL {s k : ℕ} {X : Type*} [TopologicalSpace X]
    {u : X → HandleSphere (s + 1)} (hu : Continuous u)
    (z : EuclideanSpace ℝ (Fin (s + 1))) : Continuous fun p => tangentL s k (u p) z := by
  have c : Continuous fun p => (u p : EuclideanSpace ℝ (Fin (s + 1))) :=
    continuous_subtype_val.comp hu
  have i : Continuous fun p => ⟪(u p : EuclideanSpace ℝ (Fin (s + 1))), z⟫ :=
    Continuous.inner (𝕜 := ℝ) c continuous_const
  have d : Continuous fun p => z - ⟪(u p : EuclideanSpace ℝ (Fin (s + 1))), z⟫ •
      (u p : EuclideanSpace ℝ (Fin (s + 1))) := continuous_const.sub (i.smul c)
  have e : (fun p => tangentL s k (u p) z) = fun p => joinL s k (z -
      ⟪(u p : EuclideanSpace ℝ (Fin (s + 1))), z⟫ • (u p : EuclideanSpace ℝ (Fin (s + 1))), 0) :=
    rfl
  rw [e]
  exact (joinL s k).continuous.comp (d.prodMk continuous_const)

theorem tangentL_add_radialL {s k : ℕ} (u : HandleSphere (s + 1))
    (z : EuclideanSpace ℝ (Fin (s + 1))) (w : Fin (k + 1) → ℝ) :
    tangentL s k u z + radialL s k u w =
      joinL s k (z - (⟪(u : EuclideanSpace ℝ (Fin (s + 1))), z⟫ - w 0) •
        (u : EuclideanSpace ℝ (Fin (s + 1))), tailL k w) := by
  change joinL s k (normalPart u z, 0) +
    joinL s k (w 0 • (u : EuclideanSpace ℝ (Fin (s + 1))), tailL k w) = _
  rw [← map_add, Prod.mk_add_mk, zero_add, normalPart_apply]
  refine congrArg (joinL s k) (Prod.ext ?_ rfl)
  module

section

variable (s k : ℕ)

def reflectionVector (p : I × HandleSphere (s + 1)) : Fin (s + 1 + (k + 1)) → ℝ :=
  Fin.append (Real.cos (Real.pi / 4 * (1 + p.1)) •
      WithLp.ofLp (p.2 : EuclideanSpace ℝ (Fin (s + 1))))
    (Pi.single 0 (-Real.sin (Real.pi / 4 * (1 + p.1))))

theorem dotProduct_append (a c : Fin (s + 1) → ℝ) (a' c' : Fin (k + 1) → ℝ) :
    Fin.append a a' ⬝ᵥ Fin.append c c' = a ⬝ᵥ c + a' ⬝ᵥ c' := by
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem dotProduct_ofLp (a c : EuclideanSpace ℝ (Fin (s + 1))) :
    WithLp.ofLp a ⬝ᵥ WithLp.ofLp c = ⟪a, c⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem dotProduct_reflectionVector (p : I × HandleSphere (s + 1)) :
    reflectionVector s k p ⬝ᵥ reflectionVector s k p = 1 := by
  unfold reflectionVector
  rw [dotProduct_append, smul_dotProduct, dotProduct_smul, dotProduct_ofLp, inner_sphere_self,
    single_dotProduct, Pi.single_eq_same]
  simp only [smul_eq_mul, mul_one, neg_mul_neg]
  rw [← sq, ← sq, Real.cos_sq_add_sin_sq]

theorem continuous_reflectionVector : Continuous (reflectionVector s k) := by
  have ac : Continuous fun p : I × HandleSphere (s + 1) => Real.pi / 4 * (1 + (p.1 : ℝ)) :=
    continuous_const.mul (continuous_const.add (continuous_subtype_val.comp continuous_fst))
  have uc : Continuous fun p : I × HandleSphere (s + 1) =>
      WithLp.ofLp (p.2 : EuclideanSpace ℝ (Fin (s + 1))) :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_snd)
  refine continuous_pi fun l => ?_
  induction l using Fin.addCases with
  | left l =>
    simp only [reflectionVector, Fin.append_left, Pi.smul_apply, smul_eq_mul]
    exact (Real.continuous_cos.comp ac).mul ((continuous_apply l).comp uc)
  | right l =>
    simp only [reflectionVector, Fin.append_right]
    exact (continuous_apply l).comp ((continuous_single (0 : Fin (k + 1))).comp
      (Real.continuous_sin.comp ac).neg)

theorem householder_reflectionVector (u : HandleSphere (s + 1))
    (y : Fin (s + 1 + (k + 1)) → ℝ) :
    householder (reflectionVector s k (0, u)) *ᵥ y =
      Fin.append (WithLp.ofLp (sphereDirections (n := s) (s := k + 1) y -
          (⟪(u : EuclideanSpace ℝ (Fin (s + 1))), sphereDirections (n := s) (s := k + 1) y⟫ -
            y (Fin.natAdd (s + 1) 0)) • (u : EuclideanSpace ℝ (Fin (s + 1)))))
        (Function.update (fun c => y (Fin.natAdd (s + 1) c)) 0
          ⟪(u : EuclideanSpace ℝ (Fin (s + 1))), sphereDirections (n := s) (s := k + 1) y⟫) := by
  set x := sphereDirections (n := s) (s := k + 1) y with hx
  set c := ⟪(u : EuclideanSpace ℝ (Fin (s + 1))), x⟫ with hc
  set q := y (Fin.natAdd (s + 1) 0) with hq
  set v := reflectionVector s k (0, u) with hv
  have a0 : Real.pi / 4 * (1 + ((0 : I) : ℝ)) = Real.pi / 4 := by
    rw [Set.Icc.coe_zero, add_zero, mul_one]
  have vform : v = Fin.append (Real.cos (Real.pi / 4) •
      WithLp.ofLp (u : EuclideanSpace ℝ (Fin (s + 1))))
        (Pi.single 0 (-Real.sin (Real.pi / 4))) := by
    rw [hv]
    unfold reflectionVector
    rw [a0]
  have ysplit : y = Fin.append (WithLp.ofLp x) fun c => y (Fin.natAdd (s + 1) c) := by
    funext l
    induction l using Fin.addCases with
    | left l => rw [Fin.append_left]; rfl
    | right l => rw [Fin.append_right]
  have vy : v ⬝ᵥ y = Real.sqrt 2 / 2 * (c - q) := by
    conv_lhs => rw [ysplit, vform]
    rw [dotProduct_append, smul_dotProduct, dotProduct_ofLp, single_dotProduct,
      Real.cos_pi_div_four, Real.sin_pi_div_four, smul_eq_mul]
    change Real.sqrt 2 / 2 * c + -(Real.sqrt 2 / 2) * q = _
    ring
  have half : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have base : householder v *ᵥ y = y - (2 * (v ⬝ᵥ y)) • v := by
    unfold householder
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  rw [base, vy]
  funext l
  induction l using Fin.addCases with
  | left l =>
    rw [Fin.append_left]
    change y (Fin.castAdd (k + 1) l) - 2 * (Real.sqrt 2 / 2 * (c - q)) *
      v (Fin.castAdd (k + 1) l) = x l - (c - q) * WithLp.ofLp
        (u : EuclideanSpace ℝ (Fin (s + 1))) l
    have vl : v (Fin.castAdd (k + 1) l) = Real.sqrt 2 / 2 *
        WithLp.ofLp (u : EuclideanSpace ℝ (Fin (s + 1))) l := by
      rw [vform, Fin.append_left, Pi.smul_apply, Real.cos_pi_div_four, smul_eq_mul]
    have yl : y (Fin.castAdd (k + 1) l) = x l := rfl
    rw [vl, yl]
    linear_combination (-2 * (c - q) * WithLp.ofLp (u : EuclideanSpace ℝ (Fin (s + 1))) l) * half
  | right l =>
    rw [Fin.append_right]
    change y (Fin.natAdd (s + 1) l) - 2 * (Real.sqrt 2 / 2 * (c - q)) *
      v (Fin.natAdd (s + 1) l) = Function.update (fun c => y (Fin.natAdd (s + 1) c)) 0 c l
    have vl : v (Fin.natAdd (s + 1) l) =
        (Pi.single 0 (-(Real.sqrt 2 / 2)) : Fin (k + 1) → ℝ) l := by
      rw [vform, Fin.append_right, Real.sin_pi_div_four]
    rw [vl]
    refine Fin.cases ?_ (fun l => ?_) l
    · rw [Pi.single_eq_same, Function.update_self, ← hq]
      linear_combination (2 * (c - q)) * half
    · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero l), mul_zero, sub_zero,
        Function.update_of_ne (Fin.succ_ne_zero l)]

def tangentFrame (u : HandleSphere (s + 1)) (z : EuclideanSpace ℝ (Fin (s + 1))) :
    Fin (s + (k + 1) + 1) → ℝ :=
  consZeroL _ (cubeCoordsDeriv _ (baseL s k u) (tangentL s k u z)) +
    ⟪(u : EuclideanSpace ℝ (Fin (s + 1))), z⟫ • Pi.single 0 1

theorem tangentFrame_add (u : HandleSphere (s + 1)) (a c : EuclideanSpace ℝ (Fin (s + 1))) :
    tangentFrame s k u (a + c) = tangentFrame s k u a + tangentFrame s k u c := by
  unfold tangentFrame
  rw [map_add, map_add, map_add, inner_add_right, add_smul]
  exact add_add_add_comm _ _ _ _

theorem tangentFrame_smul (u : HandleSphere (s + 1)) (t : ℝ)
    (a : EuclideanSpace ℝ (Fin (s + 1))) :
    tangentFrame s k u (t • a) = t • tangentFrame s k u a := by
  unfold tangentFrame
  rw [map_smul, map_smul, map_smul, real_inner_smul_right, mul_smul, smul_add]

def tangentFrameLinear (u : HandleSphere (s + 1)) :
    EuclideanSpace ℝ (Fin (s + 1)) →ₗ[ℝ] (Fin (s + (k + 1) + 1) → ℝ) where
  toFun := tangentFrame s k u
  map_add' := tangentFrame_add s k u
  map_smul' := tangentFrame_smul s k u

def radialFrame (t : ℝ) (u : HandleSphere (s + 1)) (L : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ)) :
    (Fin (s + 1 + (k + 1)) → ℝ) →ₗ[ℝ] (Fin (s + (k + 1) + 1) → ℝ) :=
  (consZeroL _).toLinearMap ∘ₗ (cubeCoordsDeriv _ ((1 - t) • baseL s k u)).toLinearMap ∘ₗ
      ((tangentL s k u).toLinearMap ∘ₗ sphereDirections +
        (radialL s k u).toLinearMap ∘ₗ L ∘ₗ stableDirections) +
    ((innerSL ℝ (u : EuclideanSpace ℝ (Fin (s + 1)))).toLinearMap ∘ₗ
      sphereDirections).smulRight (Pi.single 0 1)

theorem eq_zero_of_directions (z : Fin (s + 1 + (k + 1)) → ℝ)
    (a : sphereDirections (n := s) (s := k + 1) z = 0)
    (c : stableDirections (n := s) (s := k + 1) z = 0) : z = 0 := by
  funext l
  induction l using Fin.addCases with
  | left l => exact congrFun (congrArg WithLp.ofLp a) l
  | right l => exact congrFun c l

theorem apply_zero_consZero {m : ℕ} (x : Fin m → ℝ) (c : ℝ) :
    (consZeroL m x + c • Pi.single 0 1 : Fin (m + 1) → ℝ) 0 = c := by
  change (0 : ℝ) + c * (Pi.single 0 1 : Fin (m + 1) → ℝ) 0 = c
  rw [Pi.single_eq_same, mul_one, zero_add]

theorem injective_consZero (m : ℕ) : Injective (consZeroL m) := fun x y h => by
  have := congrArg Fin.tail h
  exact this

theorem injective_tangentFrame (u : HandleSphere (s + 1))
    (z : EuclideanSpace ℝ (Fin (s + 1))) (h : tangentFrame s k u z = 0) : z = 0 := by
  have c0 : ⟪(u : EuclideanSpace ℝ (Fin (s + 1))), z⟫ = 0 := by
    have := congrFun h 0
    rwa [tangentFrame, apply_zero_consZero] at this
  unfold tangentFrame at h
  rw [c0, zero_smul, add_zero] at h
  have x0 : tangentL s k u z = 0 := by
    refine injective_cubeCoordsDeriv _ (baseL s k u) ?_
    rw [map_zero]
    exact injective_consZero _ (h.trans (map_zero _).symm)
  have n0 : z - ⟪(u : EuclideanSpace ℝ (Fin (s + 1))), z⟫ •
      (u : EuclideanSpace ℝ (Fin (s + 1))) = 0 := (eq_zero_of_join x0).1
  rwa [c0, zero_smul, sub_zero] at n0

theorem injective_radialFrame (t : ℝ) (u : HandleSphere (s + 1))
    (L : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ)) (hL : Injective L) :
    Injective (radialFrame s k t u L) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  set w := L (stableDirections z) with hw
  set x := tangentL s k u (sphereDirections z) + radialL s k u w with hx
  have split : consZeroL _ (cubeCoordsDeriv _ ((1 - t) • baseL s k u) x) +
      ⟪(u : EuclideanSpace ℝ (Fin (s + 1))), sphereDirections z⟫ • Pi.single 0 1 = 0 := hz
  have c0 : ⟪(u : EuclideanSpace ℝ (Fin (s + 1))), sphereDirections z⟫ = 0 := by
    have := congrFun split 0
    rwa [apply_zero_consZero] at this
  rw [c0, zero_smul, add_zero] at split
  have x0 : x = 0 := by
    refine injective_cubeCoordsDeriv _ ((1 - t) • baseL s k u) ?_
    rw [map_zero]
    exact injective_consZero _ (split.trans (map_zero _).symm)
  rw [hx, tangentL_add_radialL, c0] at x0
  obtain ⟨p1, p2⟩ := eq_zero_of_join x0
  have w00 : w 0 = 0 := by
    have := congrArg (fun a => ⟪(u : EuclideanSpace ℝ (Fin (s + 1))), a⟫) p1
    rw [zero_sub, neg_smul, sub_neg_eq_add, inner_add_right, c0, zero_add, real_inner_smul_right,
      inner_sphere_self, mul_one, inner_zero_right] at this
    exact this
  have zs : sphereDirections z = 0 := by
    rwa [w00, sub_zero, zero_smul, sub_zero] at p1
  have wz : w = 0 := by
    funext l
    refine Fin.cases w00 (fun l => ?_) l
    exact congrFun p2 l
  exact eq_zero_of_directions s k z zs (hL (wz.trans (map_zero L).symm))

def straightFrame : (Fin (s + 1 + (k + 1)) → ℝ) →ₗ[ℝ] (Fin (s + (k + 1) + 1) → ℝ) :=
  (consZeroL _).toLinearMap ∘ₗ (cubeCoordsDeriv _ 0).toLinearMap ∘ₗ (joinL s k).toLinearMap ∘ₗ
      sphereDirections.prod ((tailL k).toLinearMap ∘ₗ stableDirections) +
    ((LinearMap.proj 0 : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ) ∘ₗ stableDirections).smulRight
      (Pi.single 0 1)

theorem injective_straightFrame : Injective (straightFrame s k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  set y := stableDirections (n := s) (s := k + 1) z with hy
  have split : consZeroL _ (cubeCoordsDeriv _ 0 (joinL s k (sphereDirections z, tailL k y))) +
      y 0 • Pi.single 0 1 = 0 := hz
  have c0 : y 0 = 0 := by
    have := congrFun split 0
    rwa [apply_zero_consZero] at this
  rw [c0, zero_smul, add_zero] at split
  have x0 : joinL s k (sphereDirections z, tailL k y) = 0 := by
    refine injective_cubeCoordsDeriv _ 0 ?_
    rw [map_zero]
    exact injective_consZero _ (split.trans (map_zero _).symm)
  obtain ⟨p1, p2⟩ := eq_zero_of_join x0
  refine eq_zero_of_directions s k z p1 (funext fun l => ?_)
  refine Fin.cases c0 (fun l => ?_) l
  exact congrFun p2 l

theorem radialFrame_factor (u : HandleSphere (s + 1))
    (R B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (z : Fin (s + 1 + (k + 1)) → ℝ) :
    radialFrame s k 1 u (B.mulVecLin ∘ₗ R.mulVecLin) z =
      straightFrame s k (householder (reflectionVector s k (0, u)) *ᵥ
        (blockDiag (s + 1) (k + 1) B *ᵥ (blockDiag (s + 1) (k + 1) R *ᵥ z))) := by
  set y := blockDiag (s + 1) (k + 1) B *ᵥ (blockDiag (s + 1) (k + 1) R *ᵥ z) with hy
  have ys : sphereDirections (n := s) (s := k + 1) y = sphereDirections z := by
    refine PiLp.ext fun l => ?_
    change y (Fin.castAdd (k + 1) l) = z (Fin.castAdd (k + 1) l)
    rw [hy, blockDiag_mulVec, Fin.append_left, blockDiag_mulVec, Fin.append_left]
  have yt : stableDirections (n := s) (s := k + 1) y = B *ᵥ (R *ᵥ stableDirections z) := by
    funext c
    change y (Fin.natAdd (s + 1) c) = _
    rw [hy, blockDiag_mulVec, Fin.append_right]
    refine congrFun (congrArg (B *ᵥ ·) (funext fun d => ?_)) c
    rw [blockDiag_mulVec, Fin.append_right]
    rfl
  set x := sphereDirections (n := s) (s := k + 1) z with hx
  set c := ⟪(u : EuclideanSpace ℝ (Fin (s + 1))), x⟫ with hc
  set q := y (Fin.natAdd (s + 1) 0) with hq
  have image := householder_reflectionVector s k u y
  rw [ys, ← hc, ← hq] at image
  have s1 : sphereDirections (householder (reflectionVector s k (0, u)) *ᵥ y) =
      x - (c - q) • (u : EuclideanSpace ℝ (Fin (s + 1))) := by
    rw [image]
    refine PiLp.ext fun l => ?_
    change Fin.append _ _ (Fin.castAdd (k + 1) l) = _
    rw [Fin.append_left]
  have s2 : stableDirections (householder (reflectionVector s k (0, u)) *ᵥ y) =
      Function.update (stableDirections y) 0 c := by
    rw [image]
    funext l
    change Fin.append _ _ (Fin.natAdd (s + 1) l) = _
    rw [Fin.append_right]
    rfl
  have left : radialFrame s k 1 u (B.mulVecLin ∘ₗ R.mulVecLin) z =
      consZeroL _ (cubeCoordsDeriv _ ((1 - (1 : ℝ)) • baseL s k u)
        (tangentL s k u x + radialL s k u (stableDirections y))) + c • Pi.single 0 1 := by
    rw [yt]
    rfl
  have right (h : Fin (s + 1 + (k + 1)) → ℝ) : straightFrame s k h =
      consZeroL _ (cubeCoordsDeriv _ 0 (joinL s k (sphereDirections h,
        tailL k (stableDirections h)))) + stableDirections h 0 • Pi.single 0 1 := rfl
  rw [left, right, sub_self, zero_smul, s1, s2, Function.update_self, tangentL_add_radialL, ← hc]
  have tt : tailL k (Function.update (stableDirections (n := s) (s := k + 1) y) 0 c) =
      tailL k (stableDirections y) := by
    funext l
    change Function.update (stableDirections y) 0 c l.succ = stableDirections y l.succ
    rw [Function.update_of_ne (Fin.succ_ne_zero l)]
  rw [tt]
  rfl

theorem matrixEquivalent_of_frames
    (b : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin (k + 1)) ℝ))
    (M : HandleSphere (s + 1) → Matrix (Fin (s + 1 + (k + 1))) (Fin (s + 1 + (k + 1))) ℝ)
    (C : (Fin (s + (k + 1) + 1) → ℝ) ≃ₗ[ℝ] (Fin (s + 1 + (k + 1)) → ℝ))
    (A : HandleSphere (s + 1) → (Fin (s + (k + 1) + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ))
    (Nm : HandleSphere (s + 1) → Matrix (Fin (s + (k + 1) + 1)) (Fin (k + 1)) ℝ)
    (Ncont : Continuous Nm) (hN : ∀ u w, A u (Nm u *ᵥ w) = w)
    (R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (Rdet : R.det ≠ 0)
    (hN' : ∀ u w, A u (consZeroL _ (cubeCoordsDeriv _ (baseL s k u)
      (radialL s k u ((b u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ (R *ᵥ w))))) = w)
    (hT : ∀ u z, A u (tangentFrame s k u z) = 0)
    (hM : ∀ u x, M u *ᵥ x = C (tangentFrame s k u (sphereDirections x) +
      Nm u *ᵥ stableDirections x)) :
    MatrixEquivalent M fun u =>
      blockDiag (s + 1) (k + 1) (b u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) := by
  let B (u : HandleSphere (s + 1)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := b u
  have Bdet (u : HandleSphere (s + 1)) : (B u).det = 1 :=
    (mem_specialOrthogonalGroup_iff.mp (b u).2).2
  have Bc : Continuous B := continuous_subtype_val.comp b.continuous
  have Rinj : Injective R.mulVecLin := fun x y h => by
    have := congrArg (R⁻¹ *ᵥ ·) h
    change R⁻¹ *ᵥ (R *ᵥ x) = R⁻¹ *ᵥ (R *ᵥ y) at this
    rwa [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit Rdet), one_mulVec,
      one_mulVec] at this
  have Binj (u : HandleSphere (s + 1)) : Injective (B u).mulVecLin := fun x y h => by
    have := congrArg ((B u)⁻¹ *ᵥ ·) h
    change (B u)⁻¹ *ᵥ (B u *ᵥ x) = (B u)⁻¹ *ᵥ (B u *ᵥ y) at this
    have d : IsUnit (B u).det := by
      rw [Bdet]
      exact isUnit_one
    rwa [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ d, one_mulVec, one_mulVec] at this
  let N' (u : HandleSphere (s + 1)) : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (s + (k + 1) + 1) → ℝ) :=
    (consZeroL _).toLinearMap ∘ₗ (cubeCoordsDeriv _ (baseL s k u)).toLinearMap ∘ₗ
      (radialL s k u).toLinearMap ∘ₗ (B u).mulVecLin ∘ₗ R.mulVecLin
  have N'right (u : HandleSphere (s + 1)) (w : Fin (k + 1) → ℝ) : A u (N' u w) = w := hN' u w
  let L1 (t : ℝ) (u : HandleSphere (s + 1)) :
      (Fin (s + 1 + (k + 1)) → ℝ) →ₗ[ℝ] (Fin (s + (k + 1) + 1) → ℝ) :=
    tangentFrameLinear s k u ∘ₗ sphereDirections +
      ((1 - t) • (Nm u).mulVecLin + t • N' u) ∘ₗ stableDirections
  have L1inj (t : ℝ) (u : HandleSphere (s + 1)) : Injective (L1 t u) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    let N : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (s + (k + 1) + 1) → ℝ) :=
      (1 - t) • (Nm u).mulVecLin + t • N' u
    have right (w : Fin (k + 1) → ℝ) : A u (N w) = w := by
      change A u ((1 - t) • (Nm u *ᵥ w) + t • N' u w) = w
      rw [map_add, map_smul, map_smul, hN, N'right, ← add_smul, sub_add_cancel, one_smul]
    have q : tangentFrame s k u (sphereDirections z) + N (stableDirections z) = 0 := hz
    have w0 : stableDirections (n := s) (s := k + 1) z = 0 := by
      have := congrArg (A u) q
      rwa [map_add, hT, zero_add, right, map_zero] at this
    rw [w0, map_zero, add_zero] at q
    exact eq_zero_of_directions s k z (injective_tangentFrame s k u _ q) w0
  let H1 (p : I × HandleSphere (s + 1)) :
      Matrix (Fin (s + 1 + (k + 1))) (Fin (s + 1 + (k + 1))) ℝ :=
    LinearMap.toMatrix' (C.toLinearMap ∘ₗ L1 p.1 p.2)
  let H2 (p : I × HandleSphere (s + 1)) :
      Matrix (Fin (s + 1 + (k + 1))) (Fin (s + 1 + (k + 1))) ℝ :=
    LinearMap.toMatrix' (C.toLinearMap ∘ₗ
      radialFrame s k p.1 p.2 ((B p.2).mulVecLin ∘ₗ R.mulVecLin))
  have entries (T : I × HandleSphere (s + 1) →
      (Fin (s + 1 + (k + 1)) → ℝ) →ₗ[ℝ] (Fin (s + (k + 1) + 1) → ℝ))
      (hc : ∀ z, Continuous fun p => T p z) :
      Continuous fun p => LinearMap.toMatrix' (C.toLinearMap ∘ₗ T p) := by
    refine continuous_matrix fun a c => ?_
    exact (continuous_apply a).comp ((LinearMap.continuous_of_finiteDimensional
      C.toLinearMap).comp (hc (Pi.single c 1)))
  have uc : Continuous fun p : I × HandleSphere (s + 1) => p.2 := continuous_snd
  have tc : Continuous fun p : I × HandleSphere (s + 1) => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have DCc (f : I × HandleSphere (s + 1) → Fin (s + (k + 1)) → ℝ) (hf : Continuous f)
      (g : I × HandleSphere (s + 1) → Fin (s + (k + 1)) → ℝ) (hg : Continuous g) :
      Continuous fun p => consZeroL _ (cubeCoordsDeriv _ (f p) (g p)) :=
    (consZeroL _).continuous.comp (((continuous_cubeCoordsDeriv _).comp hf).clm_apply hg)
  have innerc (z : EuclideanSpace ℝ (Fin (s + 1))) : Continuous fun p : I × HandleSphere (s + 1) =>
      ⟪(p.2 : EuclideanSpace ℝ (Fin (s + 1))), z⟫ • (Pi.single 0 1 : Fin (s + (k + 1) + 1) → ℝ) := by
    have c : Continuous fun p : I × HandleSphere (s + 1) =>
        (p.2 : EuclideanSpace ℝ (Fin (s + 1))) := continuous_subtype_val.comp uc
    have i : Continuous fun p : I × HandleSphere (s + 1) =>
        ⟪(p.2 : EuclideanSpace ℝ (Fin (s + 1))), z⟫ :=
      Continuous.inner (𝕜 := ℝ) c continuous_const
    exact i.smul continuous_const
  have H1c : Continuous H1 := by
    refine entries (fun p => L1 p.1 p.2) fun z => ?_
    change Continuous fun p : I × HandleSphere (s + 1) =>
      tangentFrame s k p.2 (sphereDirections z) +
        ((1 - (p.1 : ℝ)) • (Nm p.2 *ᵥ stableDirections z) +
          (p.1 : ℝ) • N' p.2 (stableDirections z))
    refine ((DCc _ (continuous_baseL uc) _ (continuous_tangentL uc _)).add (innerc _)).add ?_
    refine ((continuous_const.sub tc).smul ((Ncont.comp uc).matrix_mulVec continuous_const)).add
      (tc.smul ?_)
    exact DCc _ (continuous_baseL uc) _ (continuous_radialL uc
      ((Bc.comp uc).matrix_mulVec continuous_const))
  have H2c : Continuous H2 := by
    refine entries (fun p => radialFrame s k p.1 p.2 ((B p.2).mulVecLin ∘ₗ R.mulVecLin))
      fun z => ?_
    change Continuous fun p : I × HandleSphere (s + 1) =>
      consZeroL _ (cubeCoordsDeriv _ ((1 - (p.1 : ℝ)) • baseL s k p.2)
        (tangentL s k p.2 (sphereDirections z) +
          radialL s k p.2 (B p.2 *ᵥ (R *ᵥ stableDirections z)))) +
        ⟪(p.2 : EuclideanSpace ℝ (Fin (s + 1))), sphereDirections z⟫ • Pi.single 0 1
    exact (DCc _ ((continuous_const.sub tc).smul (continuous_baseL uc)) _
      ((continuous_tangentL uc _).add (continuous_radialL uc
        ((Bc.comp uc).matrix_mulVec continuous_const)))).add (innerc _)
  have first : MatrixHomotopic M fun u => H1 (1, u) := by
    refine ⟨H1, H1c, fun u => ?_, fun u => rfl, fun p => det_toMatrix_ne_zero _ ?_⟩
    · refine ext_of_mulVec_single fun a => ?_
      generalize (Pi.single a 1 : Fin (s + 1 + (k + 1)) → ℝ) = z
      rw [hM]
      change LinearMap.toMatrix' (C.toLinearMap ∘ₗ L1 ((0 : I) : ℝ) u) *ᵥ z = _
      rw [LinearMap.toMatrix'_mulVec, Set.Icc.coe_zero]
      change C (tangentFrame s k u (sphereDirections z) +
        ((1 - (0 : ℝ)) • (Nm u *ᵥ stableDirections z) + (0 : ℝ) • N' u (stableDirections z))) = _
      rw [sub_zero, one_smul, zero_smul, add_zero]
    · exact C.injective.comp (L1inj p.1 p.2)
  have second : MatrixHomotopic (fun u => H1 (1, u)) fun u => H2 (1, u) := by
    refine ⟨H2, H2c, fun u => ?_, fun u => rfl, fun p => det_toMatrix_ne_zero _ ?_⟩
    · refine congrArg (fun L => LinearMap.toMatrix' (C.toLinearMap ∘ₗ L))
        (LinearMap.ext fun z => ?_)
      change consZeroL _ (cubeCoordsDeriv _ ((1 - (0 : ℝ)) • baseL s k u)
          (tangentL s k u (sphereDirections z) +
            radialL s k u (B u *ᵥ (R *ᵥ stableDirections z)))) +
          ⟪(u : EuclideanSpace ℝ (Fin (s + 1))), sphereDirections z⟫ • Pi.single 0 1 =
        tangentFrame s k u (sphereDirections z) +
          ((1 - (1 : ℝ)) • (Nm u *ᵥ stableDirections z) + (1 : ℝ) • N' u (stableDirections z))
      rw [sub_zero, one_smul, sub_self, zero_smul, zero_add, one_smul, map_add, map_add]
      exact add_right_comm _ _ _
    · exact C.injective.comp (injective_radialFrame s k _ _ _ ((Binj p.2).comp Rinj))
  let C₁ := LinearMap.toMatrix' (C.toLinearMap ∘ₗ straightFrame s k)
  have C₁det : C₁.det ≠ 0 := det_toMatrix_ne_zero _ (C.injective.comp (injective_straightFrame s k))
  have C₂det : (blockDiag (s + 1) (k + 1) R).det ≠ 0 := by rwa [det_blockDiag]
  have third : (fun u => H2 (1, u)) = fun u => C₁ * householder (reflectionVector s k (0, u)) *
      blockDiag (s + 1) (k + 1) (B u) * blockDiag (s + 1) (k + 1) R := by
    funext u
    refine ext_of_mulVec_single fun a => ?_
    generalize (Pi.single a 1 : Fin (s + 1 + (k + 1)) → ℝ) = z
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    change LinearMap.toMatrix' (C.toLinearMap ∘ₗ
        radialFrame s k 1 u ((B u).mulVecLin ∘ₗ R.mulVecLin)) *ᵥ z =
      LinearMap.toMatrix' (C.toLinearMap ∘ₗ straightFrame s k) *ᵥ _
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact congrArg C (radialFrame_factor s k u R (B u) z)
  have move : MatrixHomotopic (fun u : HandleSphere (s + 1) =>
      householder (reflectionVector s k (0, u)))
      fun u => householder (reflectionVector s k (1, u)) :=
    matrixHomotopic_householder (reflectionVector s k) (continuous_reflectionVector s k)
      (fun _ => rfl) (fun _ => rfl) (dotProduct_reflectionVector s k)
  set u₁ : HandleSphere (s + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩ with hu₁
  have const : ∀ u, reflectionVector s k (1, u) = reflectionVector s k (1, u₁) := by
    have a1 : Real.pi / 4 * (1 + ((1 : I) : ℝ)) = Real.pi / 2 := by
      rw [Set.Icc.coe_one]
      ring
    intro u
    unfold reflectionVector
    rw [a1, Real.cos_pi_div_two, zero_smul, zero_smul]
  have Hdet : (householder (reflectionVector s k (1, u₁))).det ≠ 0 :=
    det_householder_ne_zero (dotProduct_reflectionVector s k _)
  have Dfam : IsMatrixFamily fun u => blockDiag (s + 1) (k + 1) (B u) :=
    ⟨continuous_blockDiag Bc, fun u => by
      rw [det_blockDiag, Bdet]
      exact one_ne_zero⟩
  refine (first.trans second).equivalent.trans
    ⟨C₁ * householder (reflectionVector s k (1, u₁)), blockDiag (s + 1) (k + 1) R, by
      rw [det_mul]
      exact mul_ne_zero C₁det Hdet, C₂det, ?_⟩
  rw [third]
  have q := (((MatrixHomotopic.refl (isMatrixFamily_const (X := HandleSphere (s + 1)) C₁det)).mul
    move).mul (MatrixHomotopic.refl Dfam)).mul
    (MatrixHomotopic.refl (isMatrixFamily_const (X := HandleSphere (s + 1)) C₂det))
  simp only [const] at q
  exact q

end

end Novikov.HomotopySphere.EvenSurgery.Closing
