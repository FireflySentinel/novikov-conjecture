module

public import Novikov.HomotopySphere.EvenSurgery.Closing.FrameHomotopy
public import Novikov.HomotopySphere.EvenSurgery.Closing.Puncture

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere)
open WallSurgery.Normal (ProjectionBundle StableFraming)

variable {n s : ℕ}

def sphereDirections : (Fin (n + 1 + s) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.funLeft ℝ ℝ (Fin.castAdd s)

def stableDirections : (Fin (n + 1 + s) → ℝ) →ₗ[ℝ] (Fin s → ℝ) :=
  LinearMap.funLeft ℝ ℝ (Fin.natAdd (n + 1))

section

variable {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ (Fin (n + 1) → ℝ) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

structure IsTransverse (i : HandleSphere (n + 1) → M)
    (ν : (u : HandleSphere (n + 1)) → TangentSpace J (i u)) : Prop where
  smooth : ContMDiff (𝓡 n) J ∞ i
  injective : ∀ u, Injective (mfderiv (𝓡 n) J i u)
  continuous : Continuous fun u => (⟨i u, ν u⟩ : TangentBundle J M)
  notMem : ∀ u, ν u ∉ range (mfderiv (𝓡 n) J i u)

def radialExtension (i : HandleSphere (n + 1) → M) (y : EuclideanSpace ℝ (Fin (n + 1))) : M :=
  i (direction y)

omit [TopologicalSpace M] [IsManifold J ∞ M] in
theorem radialExtension_coe (i : HandleSphere (n + 1) → M) (u : HandleSphere (n + 1)) :
    radialExtension i (u : EuclideanSpace ℝ (Fin (n + 1))) = i u := by
  have h := direction_smul (n := n) one_pos u
  rw [one_smul] at h
  exact congrArg i h

def boundaryVector (i : HandleSphere (n + 1) → M)
    (ν : (u : HandleSphere (n + 1)) → TangentSpace J (i u)) (u : HandleSphere (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ) from
      mfderiv (𝓡 (n + 1)) J (radialExtension i)
        (u : EuclideanSpace ℝ (Fin (n + 1)))).toLinearMap +
    (innerSL ℝ (u : EuclideanSpace ℝ (Fin (n + 1)))).toLinearMap.smulRight
      (show Fin (n + 1) → ℝ from ν u)

theorem contMDiffAt_direction (u : HandleSphere (n + 1)) :
    ContMDiffAt (𝓡 (n + 1)) (𝓡 n) ∞ (direction (n := n))
      (u : EuclideanSpace ℝ (Fin (n + 1))) :=
  contMDiffOn_direction.contMDiffAt
    (isOpen_compl_singleton.mem_nhds (ne_zero_of_mem_unit_sphere u))

theorem direction_coe (u : HandleSphere (n + 1)) :
    direction (u : EuclideanSpace ℝ (Fin (n + 1))) = u := by
  have h := direction_smul (n := n) one_pos u
  rwa [one_smul] at h

omit [IsManifold J ∞ M] in
theorem boundaryVector_eq {i : HandleSphere (n + 1) → M}
    (hi : ContMDiff (𝓡 n) J ∞ i) (ν : (u : HandleSphere (n + 1)) → TangentSpace J (i u))
    (u : HandleSphere (n + 1)) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    boundaryVector i ν u z =
      (show Fin (n + 1) → ℝ from mfderiv (𝓡 n) J i u
        (mfderiv (𝓡 (n + 1)) (𝓡 n) (direction (n := n))
          (u : EuclideanSpace ℝ (Fin (n + 1))) z)) +
      ⟪(u : EuclideanSpace ℝ (Fin (n + 1))), z⟫ • (show Fin (n + 1) → ℝ from ν u) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have d := (contMDiffAt_direction u).mdifferentiableAt h1
  have c := mfderiv_comp_of_eq (I := 𝓡 (n + 1)) (I' := 𝓡 n) (I'' := J)
    (g := i) (f := direction (n := n)) (x := (u : EuclideanSpace ℝ (Fin (n + 1))))
    (hi.mdifferentiableAt (x := u) h1) d (direction_coe u)
  have move : ∀ y : HandleSphere (n + 1), y = u → ∀ w : EuclideanSpace ℝ (Fin n),
      (show Fin (n + 1) → ℝ from mfderiv (𝓡 n) J i y w) =
        (show Fin (n + 1) → ℝ from mfderiv (𝓡 n) J i u w) := by
    rintro y rfl w
    rfl
  exact congrArg (fun w : Fin (n + 1) → ℝ =>
    w + ⟪(u : EuclideanSpace ℝ (Fin (n + 1))), z⟫ • (show Fin (n + 1) → ℝ from ν u))
      ((DFunLike.congr_fun c z).trans (move _ (direction_coe u) _))

theorem hasFDerivAt_direction (u : HandleSphere (n + 1)) :
    HasFDerivAt (fun y => (direction (n := n) y : EuclideanSpace ℝ (Fin (n + 1))))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) -
        (innerSL ℝ (u : EuclideanSpace ℝ (Fin (n + 1)))).smulRight
          (u : EuclideanSpace ℝ (Fin (n + 1))))
      (u : EuclideanSpace ℝ (Fin (n + 1))) := by
  set v : EuclideanSpace ℝ (Fin (n + 1)) := (u : EuclideanSpace ℝ (Fin (n + 1))) with hv
  have vn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have v0 : v ≠ 0 := ne_zero_of_mem_unit_sphere u
  have eq : (fun y => (direction (n := n) y : EuclideanSpace ℝ (Fin (n + 1)))) =ᶠ[𝓝 v]
      fun y => ‖y‖⁻¹ • y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds v0] with y hy
    exact coe_direction hy
  have nd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) => ‖y‖)
      (‖v‖⁻¹ • innerSL ℝ v) v := by
    have sq := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
    have r := sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr v0))
    have e : (fun y : EuclideanSpace ℝ (Fin (n + 1)) => √(‖y‖ ^ 2)) = fun y => ‖y‖ :=
      funext fun y => Real.sqrt_sq (norm_nonneg y)
    rw [e, Real.sqrt_sq (norm_nonneg v)] at r
    refine r.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    change 1 / (2 * ‖v‖) * (2 • ⟪v, w⟫) = ‖v‖⁻¹ * ⟪v, w⟫
    rw [nsmul_eq_mul, vn]
    push_cast
    ring
  have nid := ((hasDerivAt_inv (norm_ne_zero_iff.mpr v0)).comp_hasFDerivAt v nd).smul
    (hasFDerivAt_id v)
  refine (nid.congr_of_eventuallyEq eq).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
  change ‖v‖⁻¹ • z + (-(‖v‖ ^ 2)⁻¹ • (‖v‖⁻¹ • innerSL ℝ v)) z • v = z - ⟪v, z⟫ • v
  rw [vn]
  change (1 : ℝ)⁻¹ • z + (-((1 : ℝ) ^ 2)⁻¹ * ((1 : ℝ)⁻¹ * ⟪v, z⟫)) • v = z - ⟪v, z⟫ • v
  simp [sub_eq_add_neg]

theorem injective_mfderiv_direction_orthogonal (u : HandleSphere (n + 1))
    (z : EuclideanSpace ℝ (Fin (n + 1)))
    (hz : mfderiv (𝓡 (n + 1)) (𝓡 n) (direction (n := n))
      (u : EuclideanSpace ℝ (Fin (n + 1))) z = 0) :
    z = ⟪(u : EuclideanSpace ℝ (Fin (n + 1))), z⟫ • (u : EuclideanSpace ℝ (Fin (n + 1))) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set v : EuclideanSpace ℝ (Fin (n + 1)) := (u : EuclideanSpace ℝ (Fin (n + 1))) with hv
  have d := (contMDiffAt_direction u).mdifferentiableAt h1
  let back : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y => (direction (n := n) y : EuclideanSpace ℝ (Fin (n + 1)))
  have c := mfderiv_comp (I := 𝓡 (n + 1)) (I' := 𝓡 n) (I'' := 𝓡 (n + 1))
    (g := ((↑) : HandleSphere (n + 1) → EuclideanSpace ℝ (Fin (n + 1))))
    (f := direction (n := n)) v
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt h1) d
  have val : mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) back v z = z - ⟪v, z⟫ • v := by
    rw [mfderiv_eq_fderiv]
    exact DFunLike.congr_fun (hasFDerivAt_direction u).fderiv z
  have both := DFunLike.congr_fun c z
  change mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) back v z =
    mfderiv (𝓡 n) (𝓡 (n + 1)) ((↑) : HandleSphere (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
      (direction v) (mfderiv (𝓡 (n + 1)) (𝓡 n) (direction (n := n)) v z) at both
  rw [val, hz, map_zero] at both
  exact sub_eq_zero.mp both

theorem injective_boundaryVector {i : HandleSphere (n + 1) → M}
    {ν : (u : HandleSphere (n + 1)) → TangentSpace J (i u)} (h : IsTransverse i ν)
    (u : HandleSphere (n + 1)) (z : EuclideanSpace ℝ (Fin (n + 1)))
    (hz : boundaryVector i ν u z = 0) : z = 0 := by
  rw [boundaryVector_eq h.smooth] at hz
  set w : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 (n + 1)) (𝓡 n) (direction (n := n))
    (u : EuclideanSpace ℝ (Fin (n + 1))) z with hw
  set D : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin (n + 1) → ℝ) := mfderiv (𝓡 n) J i u with hD
  set N : Fin (n + 1) → ℝ := ν u with hN
  set a : ℝ := ⟪(u : EuclideanSpace ℝ (Fin (n + 1))), z⟫ with ha
  change D w + a • N = 0 at hz
  have c : a = 0 := by
    by_contra c
    have e : D (-a⁻¹ • w) = N := by
      rw [map_smul, eq_neg_of_add_eq_zero_left hz, neg_smul, smul_neg, neg_neg,
        inv_smul_smul₀ c]
    exact h.notMem u ⟨-a⁻¹ • w, e⟩
  rw [c, zero_smul, add_zero] at hz
  have d : w = 0 := h.injective u (hz.trans (map_zero D).symm)
  have e := injective_mfderiv_direction_orthogonal u z d
  rwa [← ha, c, zero_smul] at e

end

section Framing

variable {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ (Fin (n + 1) → ℝ) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  {η : ProjectionBundle M}

def framingLinear (F : StableFraming J η s) (x : M) :
    ((Fin (n + 1) → ℝ) × (Fin s → ℝ)) →ₗ[ℝ] (Fin (n + 1 + s) → ℝ) :=
  let T : ((Fin (n + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin s → ℝ)) →L[ℝ]
      (Fin (n + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin s → ℝ) := F.toFun x
  (WallSurgery.Normal.appendStab (n + 1) s).toLinearEquiv.toLinearMap ∘ₗ
    (LinearMap.fst ℝ _ _ |>.prod (LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _)) ∘ₗ
      T.toLinearMap ∘ₗ
        (LinearMap.fst ℝ _ _ |>.prod (LinearMap.prod 0 (LinearMap.snd ℝ _ _)))

theorem injective_framingLinear (F : StableFraming J η s) (hr : η.rank = 0) (x : M) :
    Injective (framingLinear F x) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have : Subsingleton (Fin η.rank → ℝ) := by
    rw [hr]
    infer_instance
  set T : ((Fin (n + 1) → ℝ) × (Fin η.amb → ℝ) × (Fin s → ℝ)) →L[ℝ]
      (Fin (n + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin s → ℝ) := F.toFun x with hT
  have z : ((T (p.1, 0, p.2)).1, (T (p.1, 0, p.2)).2.2) = 0 :=
    (WallSurgery.Normal.appendStab (n + 1) s).injective
      (hp.trans (map_zero (WallSurgery.Normal.appendStab (n + 1) s)).symm)
  obtain ⟨z1, z2⟩ := Prod.ext_iff.mp z
  have all : T (p.1, 0, p.2) = 0 := Prod.ext z1 (Prod.ext (Subsingleton.elim _ _) z2)
  have inj := (F.bijOn x).injOn (x₁ := (p.1, (0 : Fin η.amb → ℝ), p.2))
    (by exact map_zero (η.proj x)) (x₂ := 0) (by exact map_zero (η.proj x))
    (all.trans (map_zero T).symm)
  exact Prod.ext (Prod.ext_iff.mp inj).1 (Prod.ext_iff.mp (Prod.ext_iff.mp inj).2).2

def boundaryMatrix (F : StableFraming J η s) (i : HandleSphere (n + 1) → M)
    (ν : (u : HandleSphere (n + 1)) → TangentSpace J (i u)) (u : HandleSphere (n + 1)) :
    Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℝ :=
  LinearMap.toMatrix' (framingLinear F (i u) ∘ₗ
    (boundaryVector i ν u ∘ₗ sphereDirections).prod stableDirections)

theorem boundaryMatrix_mulVec (F : StableFraming J η s) (i : HandleSphere (n + 1) → M)
    (ν : (u : HandleSphere (n + 1)) → TangentSpace J (i u)) (u : HandleSphere (n + 1))
    (z : Fin (n + 1 + s) → ℝ) : boundaryMatrix F i ν u *ᵥ z =
      framingLinear F (i u) (boundaryVector i ν u (sphereDirections z), stableDirections z) :=
  LinearMap.toMatrix'_mulVec _ _

theorem det_boundaryMatrix_ne_zero (F : StableFraming J η s) (hr : η.rank = 0)
    {i : HandleSphere (n + 1) → M} {ν : (u : HandleSphere (n + 1)) → TangentSpace J (i u)}
    (h : IsTransverse i ν) (u : HandleSphere (n + 1)) : (boundaryMatrix F i ν u).det ≠ 0 := by
  intro hd
  obtain ⟨z, z0, hz⟩ := exists_mulVec_eq_zero_iff.mpr hd
  rw [boundaryMatrix_mulVec] at hz
  have p := injective_framingLinear F hr (i u) (hz.trans (map_zero _).symm)
  have p1 : boundaryVector i ν u (sphereDirections z) = 0 := (Prod.ext_iff.mp p).1
  have p2 : stableDirections (n := n) z = 0 := (Prod.ext_iff.mp p).2
  have s1 := injective_boundaryVector h u _ p1
  refine z0 (funext fun j => ?_)
  induction j using Fin.addCases with
  | left j => exact congrFun (congrArg WithLp.ofLp s1) j
  | right j => exact congrFun p2 j

end Framing

end Novikov.HomotopySphere.EvenSurgery.Closing
