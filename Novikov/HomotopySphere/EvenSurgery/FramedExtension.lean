module

public import Novikov.HomotopySphere.EvenSurgery.FramedSurgery
public import Novikov.HomotopySphere.EvenSurgery.Closing.Surgery

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module unitInterval Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere CompactManifold IsSmoothOpenEmbedding SurgeryTube Surgery)
open WallSurgery.Normal (ProjectionBundle StableFraming NormalMap SphereDatum tubeModel
  FramingExtends InImmersionClass sphereToBall appendStab canSurger_iff_inImmersionClass)
open Closing

universe u v

section Frame

variable {a n s : ℕ} {V : CompactManifold.{u} (manifoldModel n)} {X : Type v} [TopologicalSpace X]
  {ξ : ProjectionBundle X} {φ : C(V, X)}

local notation "E" => EuclideanSpace ℝ (Fin (a + 1))
local notation "R" => EuclideanSpace ℝ (Fin (a + 2))

def tubeDifferential (T : SurgeryTube V (a + 2) a) (z : HandleSphere (a + 2)) :
    (R × E) →L[ℝ] (Fin n → ℝ) :=
  (show (EuclideanSpace ℝ (Fin (a + 2 - 1)) × E) →L[ℝ] (Fin n → ℝ) from
    mfderiv (tubeModel (a + 2) a) (manifoldModel n) T.toFun (z, 0)) ∘L
  (show R →L[ℝ] EuclideanSpace ℝ (Fin (a + 1)) from
    mfderiv (𝓡 (a + 2)) (𝓡 (a + 1)) (direction (n := a + 1)) (z : R)).prodMap
      (ContinuousLinearMap.id ℝ E)

theorem continuous_tubeDifferential (T : SurgeryTube V (a + 2) a) (w : R × E) :
    Continuous fun z : HandleSphere (a + 2) =>
      (⟨T.toFun (z, 0), tubeDifferential T z w⟩ : TangentBundle (manifoldModel n) V) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set U : Set (R × E) := {p | p.1 ≠ 0} with hU
  have Uopen : IsOpen U := isOpen_ne_fun continuous_fst continuous_const
  set g : R × E → HandleSphere (a + 2) × E := fun p => (direction (n := a + 1) p.1, p.2) with hg
  have gsmooth : ContMDiffOn 𝓘(ℝ, R × E) (tubeModel (a + 2) a) ∞ g U :=
    (contMDiffOn_direction.comp contDiff_fst.contMDiff.contMDiffOn fun _ hp => hp).prodMk
      contDiff_snd.contMDiff.contMDiffOn
  have Tsmooth : ContMDiff (tubeModel (a + 2) a) (manifoldModel n) ∞ T.toFun :=
    T.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
  have Gsmooth : ContMDiffOn 𝓘(ℝ, R × E) (manifoldModel n) ∞ (T.toFun ∘ g) U :=
    Tsmooth.comp_contMDiffOn gsmooth
  have tangent := Gsmooth.continuousOn_tangentMapWithin (by simp) Uopen.uniqueMDiffOn
  have section_ : Continuous fun z : HandleSphere (a + 2) =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, R × E)).symm (((z : R), (0 : E)), w) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, R × E)).symm.continuous.comp
      ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
  have both := tangent.comp_continuous section_ fun z => ne_zero_of_mem_unit_sphere z
  refine both.congr fun z => ?_
  have zU : (((z : R), (0 : E)) : R × E) ∈ U := ne_zero_of_mem_unit_sphere z
  have dir := (contMDiffAt_direction z).mdifferentiableAt h1
  have fstd : MDifferentiableAt 𝓘(ℝ, R × E) (𝓡 (a + 2)) (Prod.fst : R × E → R)
      ((z : R), 0) := differentiableAt_fst.mdifferentiableAt
  have first : MDifferentiableAt 𝓘(ℝ, R × E) (𝓡 (a + 1))
      (fun p : R × E => direction (n := a + 1) p.1) ((z : R), 0) :=
    MDifferentiableAt.comp (I' := 𝓡 (a + 2)) (g := direction (n := a + 1))
      ((z : R), (0 : E)) dir fstd
  have second : MDifferentiableAt 𝓘(ℝ, R × E) (𝓡 (a + 1)) (fun p : R × E => p.2)
      ((z : R), 0) := differentiableAt_snd.mdifferentiableAt
  have derivative : (show EuclideanSpace ℝ (Fin (a + 1)) × E from
      mfderiv 𝓘(ℝ, R × E) (tubeModel (a + 2) a) g ((z : R), 0) w) =
      (show EuclideanSpace ℝ (Fin (a + 1)) from
        mfderiv (𝓡 (a + 2)) (𝓡 (a + 1)) (direction (n := a + 1)) (z : R) w.1, w.2) := by
    have e := mfderiv_prodMk first second
    refine (DFunLike.congr_fun e w).trans (Prod.ext ?_ ?_)
    · have c := mfderiv_comp ((z : R), (0 : E)) (f := Prod.fst) (g := direction (n := a + 1))
        dir differentiableAt_fst.mdifferentiableAt
      refine (DFunLike.congr_fun c w).trans ?_
      rw [mfderiv_eq_fderiv, fderiv_fst]
      rfl
    · change mfderiv 𝓘(ℝ, R × E) (𝓡 (a + 1)) (fun p : R × E => p.2) ((z : R), 0) w = w.2
      rw [mfderiv_eq_fderiv, fderiv_snd]
      rfl
  have chain := mfderiv_comp ((z : R), (0 : E)) (f := g) (g := T.toFun)
    (Tsmooth.mdifferentiableAt h1) ((gsmooth.contMDiffAt (Uopen.mem_nhds zU)).mdifferentiableAt h1)
  have value : (show Fin n → ℝ from
      mfderivWithin 𝓘(ℝ, R × E) (manifoldModel n) (T.toFun ∘ g) U ((z : R), 0) w) =
      mfderiv (tubeModel (a + 2) a) (manifoldModel n) T.toFun (g ((z : R), 0))
        (mfderiv 𝓘(ℝ, R × E) (tubeModel (a + 2) a) g ((z : R), 0) w) := by
    rw [mfderivWithin_of_isOpen Uopen zU]
    exact DFunLike.congr_fun chain w
  have key : ∀ q : HandleSphere (a + 2), q = z → ∀ x : EuclideanSpace ℝ (Fin (a + 2 - 1)) × E,
      (⟨T.toFun (q, 0), mfderiv (tubeModel (a + 2) a) (manifoldModel n) T.toFun (q, 0) x⟩ :
        TangentBundle (manifoldModel n) V) =
      ⟨T.toFun (z, 0), mfderiv (tubeModel (a + 2) a) (manifoldModel n) T.toFun (z, 0) x⟩ := by
    rintro q rfl x
    rfl
  change (⟨T.toFun (direction (n := a + 1) (z : R), 0), mfderivWithin 𝓘(ℝ, R × E)
    (manifoldModel n) (T.toFun ∘ g) U ((z : R), 0) w⟩ : TangentBundle (manifoldModel n) V) = _
  refine (congrArg (TotalSpace.mk (T.toFun (direction (n := a + 1) (z : R), 0)))
    (value.trans (congrArg (mfderiv (tubeModel (a + 2) a) (manifoldModel n) T.toFun
      (g ((z : R), 0))) derivative))).trans ?_
  exact key _ (direction_coe z) _

variable (F : StableFraming (manifoldModel n) (ξ.pullback φ) s)

def tubeFrame (T : SurgeryTube V (a + 2) a) (z : HandleSphere (a + 2)) :
    ((R × E) × (Fin ξ.amb → ℝ) × (Fin (s + 0) → ℝ)) →L[ℝ]
      (Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + 1 + 0) → ℝ) :=
  let input : ((R × E) × (Fin ξ.amb → ℝ) × (Fin (s + 0) → ℝ)) →L[ℝ]
      (Fin n → ℝ) × (Fin ξ.amb → ℝ) × (Fin s → ℝ) :=
    (tubeDifferential T z ∘L ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _).prod
        ((ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd 0 i)) ∘L
          ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _))
  let y : ((R × E) × (Fin ξ.amb → ℝ) × (Fin (s + 0) → ℝ)) →L[ℝ]
      (Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) :=
    (show ((Fin n → ℝ) × (Fin ξ.amb → ℝ) × (Fin s → ℝ)) →L[ℝ]
      (Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from F.toFun (T.toFun (z, 0))) ∘L input
  let radial : ((R × E) × (Fin ξ.amb → ℝ) × (Fin (s + 0) → ℝ)) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ => innerSL ℝ (z : R) ∘L ContinuousLinearMap.fst ℝ _ _ ∘L
      ContinuousLinearMap.fst ℝ _ _
  let tail : ((R × E) × (Fin ξ.amb → ℝ) × (Fin (s + 0) → ℝ)) →L[ℝ] (Fin 0 → ℝ) :=
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd s i)) ∘L
      ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _
  (ContinuousLinearMap.fst ℝ _ _ ∘L y).prod
    ((ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L y).prod
      ((appendStab (s + 1) 0).toContinuousLinearMap ∘L
        (((appendStab s 1).toContinuousLinearMap ∘L
          (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L y).prod
            radial).prod tail)))

theorem continuous_tubeFrame (T : SurgeryTube V (a + 2) a) :
    Continuous (tubeFrame F T) := by
  refine continuous_clm_apply.2 fun p => ?_
  have h : Continuous fun z : HandleSphere (a + 2) =>
      (show (Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from
        F.toFun (T.toFun (z, 0)) (tubeDifferential T z p.1, p.2.1,
          fun i => p.2.2 (Fin.castAdd 0 i))) :=
    F.continuous.comp ((continuous_tubeDifferential T p.1).prodMk
      (continuous_const (y := (p.2.1, fun i => p.2.2 (Fin.castAdd 0 i)))))
  have radial : Continuous fun z : HandleSphere (a + 2) =>
      (fun _ : Fin 1 => ⟪(z : R), p.1.1⟫) :=
    continuous_pi fun _ => continuous_subtype_val.inner continuous_const
  exact (continuous_fst.comp h).prodMk ((continuous_fst.comp (continuous_snd.comp h)).prodMk
    ((appendStab (s + 1) 0).continuous.comp
      (((appendStab s 1).continuous.comp
        ((continuous_snd.comp (continuous_snd.comp h)).prodMk radial)).prodMk
        continuous_const)))

theorem injective_tubeFrame (T : SurgeryTube V (a + 2) a) (ha : ξ.amb = 0)
    (z : HandleSphere (a + 2)) : Injective (tubeFrame F T z) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine (injective_iff_map_eq_zero (tubeFrame F T z)).mpr fun ⟨⟨h, e⟩, w, c⟩ hz => ?_
  have : Subsingleton (Fin ξ.amb → ℝ) := by
    rw [ha]
    infer_instance
  obtain ⟨z1, z2⟩ := Prod.ext_iff.mp hz
  obtain ⟨z2, z3⟩ := Prod.ext_iff.mp z2
  have z4 := (appendStab (s + 1) 0).injective (z3.trans (map_zero (appendStab (s + 1) 0)).symm)
  have z5 := (appendStab s 1).injective
    ((Prod.ext_iff.mp z4).1.trans (map_zero (appendStab s 1)).symm)
  obtain ⟨last, radial⟩ := Prod.ext_iff.mp z5
  have inner0 : ⟪(z : R), h⟫ = 0 := congrFun radial 0
  set input : (Fin n → ℝ) × (Fin ξ.amb → ℝ) × (Fin s → ℝ) :=
    (tubeDifferential T z (h, e), w, fun i => c (Fin.castAdd 0 i)) with hinput
  have image : (show (Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from
      F.toFun (T.toFun (z, 0)) input) = 0 := Prod.ext z1 (Prod.ext z2 last)
  have zero : input = 0 := by
    have inj := (F.bijOn (T.toFun (z, 0))).injOn
    refine inj (x₁ := input) ?_ (x₂ := 0) ?_ ?_
    · exact Subsingleton.elim (α := Fin ξ.amb → ℝ) _ _
    · exact Subsingleton.elim (α := Fin ξ.amb → ℝ) _ _
    · exact image.trans (map_zero (F.toFun (T.toFun (z, 0)))).symm
  obtain ⟨d0, rest⟩ := Prod.ext_iff.mp zero
  have c0 := (Prod.ext_iff.mp rest).2
  have pair : (mfderiv (𝓡 (a + 2)) (𝓡 (a + 1)) (direction (n := a + 1)) (z : R) h, e) =
      (0 : EuclideanSpace ℝ (Fin (a + 1)) × E) := by
    have inj := ((T.isSmoothOpenEmbedding.isLocalDiffeomorph
      (z, 0)).mfderivToContinuousLinearEquiv h1).injective
    have d1 : (show (EuclideanSpace ℝ (Fin (a + 2 - 1)) × E) →L[ℝ] (Fin n → ℝ) from
        mfderiv (tubeModel (a + 2) a) (manifoldModel n) T.toFun (z, 0))
        (mfderiv (𝓡 (a + 2)) (𝓡 (a + 1)) (direction (n := a + 1)) (z : R) h, e) = 0 := d0
    rw [← (T.isSmoothOpenEmbedding.isLocalDiffeomorph
      (z, 0)).mfderivToContinuousLinearEquiv_coe h1] at d1
    exact inj (d1.trans (map_zero _).symm)
  obtain ⟨dir0, e0⟩ := Prod.ext_iff.mp pair
  have h0 : h = 0 := by
    have := injective_mfderiv_direction_orthogonal (n := a + 1) z h dir0
    rwa [inner0, zero_smul] at this
  have c00 : c = 0 := funext fun i => by
    have e' : i = Fin.castAdd 0 (Fin.cast (by omega) i : Fin s) := Fin.ext rfl
    rw [e']
    exact congrFun c0 _
  exact Prod.ext (Prod.ext h0 e0) (Prod.ext (Subsingleton.elim _ _) c00)

theorem tubeFrame_boundary (T : SurgeryTube V (a + 2) a) (z : HandleSphere (a + 2))
    (v : EuclideanSpace ℝ (Fin (a + 2 - 1))) (r : ℝ) (e : E) (w : Fin ξ.amb → ℝ)
    (c : Fin (s + 0) → ℝ) :
    let y := F.toFun (T.toFun (z, 0))
      (mfderiv (tubeModel (a + 2) a) (manifoldModel n) T.toFun (z, 0) (v, e), w,
        fun i => c (Fin.castAdd 0 i))
    tubeFrame F T z
        (((show R from mfderiv (𝓡 (a + 2 - 1)) 𝓘(ℝ, R)
          ((↑) : HandleSphere (a + 2) → R) z v) + r • z.1, e), w, c) =
      (y.1, y.2.1, appendStab (s + 1) 0
        (Fin.snoc (α := fun _ => ℝ) y.2.2 r, fun i => c (Fin.natAdd s i))) := by
  intro y
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set p : R := (z : R) with hp
  set tangent : R := (show R from mfderiv (𝓡 (a + 1)) (𝓡 (a + 2))
    ((↑) : HandleSphere (a + 2) → R) z v) with htangent
  have dir := (contMDiffAt_direction z).mdifferentiableAt h1
  have coe : MDifferentiableAt (𝓡 (a + 1)) (𝓡 (a + 2))
      ((↑) : HandleSphere (a + 2) → R) z :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt h1
  have left : mfderiv (𝓡 (a + 2)) (𝓡 (a + 1)) (direction (n := a + 1)) p tangent = v := by
    have c' := mfderiv_comp_of_eq (I' := 𝓡 (a + 2)) (I'' := 𝓡 (a + 1))
      (g := direction (n := a + 1)) (f := ((↑) : HandleSphere (a + 2) → R)) (x := z) (y := p)
      dir coe rfl
    rw [show direction (n := a + 1) ∘ ((↑) : HandleSphere (a + 2) → R) = id from
      funext fun q => direction_coe q, mfderiv_id] at c'
    exact (DFunLike.congr_fun c' v).symm
  set Dp : R →L[ℝ] EuclideanSpace ℝ (Fin (a + 1)) :=
    mfderiv (𝓡 (a + 2)) (𝓡 (a + 1)) (direction (n := a + 1)) p with hDp
  have radial_ : Dp p = 0 := by
    have line : HasFDerivAt (fun t : ℝ => t • p)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight p) 1 := (hasFDerivAt_id (1 : ℝ)).smul_const p
    have const : direction (n := a + 1) ∘ (fun t : ℝ => t • p) =ᶠ[𝓝 1] fun _ => z := by
      filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Ioi 0 from one_pos)] with t ht
      exact direction_smul ht z
    have c' := mfderiv_comp_of_eq (I' := 𝓡 (a + 2)) (I'' := 𝓡 (a + 1))
      (g := direction (n := a + 1)) (f := fun t : ℝ => t • p) (x := 1) (y := p) dir
      line.differentiableAt.mdifferentiableAt (one_smul ℝ p)
    rw [const.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv, line.fderiv] at c'
    have value := DFunLike.congr_fun c' (1 : ℝ)
    change (0 : EuclideanSpace ℝ (Fin (a + 1))) =
      mfderiv (𝓡 (a + 2)) (𝓡 (a + 1)) (direction (n := a + 1)) ((1 : ℝ) • p)
        ((1 : ℝ) • p) at value
    have base : ∀ q : R, q = p → ∀ b : R, (show EuclideanSpace ℝ (Fin (a + 1)) from
        mfderiv (𝓡 (a + 2)) (𝓡 (a + 1)) (direction (n := a + 1)) q b) = Dp b := by
      rintro q rfl b
      rfl
    exact ((value.trans (base _ (one_smul ℝ p) _)).trans (congrArg Dp (one_smul ℝ p))).symm
  have dirsum : Dp (tangent + r • p) = v := by
    have l : Dp tangent = v := left
    rw [map_add, map_smul, l, radial_, smul_zero, add_zero]
  have orth : ⟪p, tangent⟫ = 0 := by
    have square : (fun x : R => ‖x‖ ^ 2) ∘ ((↑) : HandleSphere (a + 2) → R) = fun _ => 1 :=
      funext fun q => by
        change ‖(q : R)‖ ^ 2 = 1
        rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
    have c' := mfderiv_comp (I' := 𝓡 (a + 2)) (I'' := 𝓘(ℝ, ℝ)) z
      (g := fun x : R => ‖x‖ ^ 2) (f := ((↑) : HandleSphere (a + 2) → R))
      ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.differentiableAt.mdifferentiableAt) coe
    rw [square, mfderiv_const, mfderiv_eq_fderiv,
      (hasStrictFDerivAt_norm_sq p).hasFDerivAt.fderiv] at c'
    have value := DFunLike.congr_fun c' v
    change (0 : ℝ) = 2 • ⟪p, tangent⟫ at value
    rw [two_nsmul] at value
    linarith
  have inner_ : ⟪p, tangent + r • p⟫ = r := by
    rw [inner_add_right, inner_smul_right, orth, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp z.2, zero_add, one_pow, mul_one]
  have diff : tubeDifferential T z (tangent + r • p, e) =
      mfderiv (tubeModel (a + 2) a) (manifoldModel n) T.toFun (z, 0) (v, e) := by
    change mfderiv (tubeModel (a + 2) a) (manifoldModel n) T.toFun (z, 0)
      (Dp (tangent + r • p), e) = _
    rw [dirsum]
  have same : (show (Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from
      F.toFun (T.toFun (z, 0)) (tubeDifferential T z (tangent + r • p, e), w,
        fun i => c (Fin.castAdd 0 i))) = y :=
    congrArg (fun d : Fin n → ℝ => (show (Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from
      F.toFun (T.toFun (z, 0)) (d, w, fun i => c (Fin.castAdd 0 i)))) diff
  set Q : (Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) :=
    F.toFun (T.toFun (z, 0)) (tubeDifferential T z (tangent + r • p, e), w,
      fun i => c (Fin.castAdd 0 i)) with hQ
  have whole : tubeFrame F T z ((tangent + r • p, e), w, c) =
      (Q.1, Q.2.1, appendStab (s + 1) 0
        (appendStab s 1 (Q.2.2, fun _ => ⟪p, tangent + r • p⟫),
          fun i => c (Fin.natAdd s i))) := rfl
  refine whole.trans ?_
  rw [same, inner_, WallSurgery.Normal.appendStab_apply s 1, Fin.append_right_eq_snoc]
  rfl

theorem framingExtends_of_homotopy (T : SurgeryTube V (a + 2) a) (ha : ξ.amb = 0)
    (M : ((R × E) × (Fin ξ.amb → ℝ) × (Fin (s + 0) → ℝ)) →L[ℝ]
      (Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + 1 + 0) → ℝ))
    (H : C(I × HandleSphere (a + 2), ((R × E) × (Fin ξ.amb → ℝ) × (Fin (s + 0) → ℝ)) →L[ℝ]
      (Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + 1 + 0) → ℝ)))
    (H0 : ∀ z, H (0, z) = tubeFrame F T z) (H1 : ∀ z, H (1, z) = M)
    (bij : ∀ p, Bijective (H p)) (g : C(closedBall (0 : R) 1, X)) :
    FramingExtends F T.toFun g := by
  have : Subsingleton (Fin ξ.amb → ℝ) := by
    rw [ha]
    infer_instance
  set t : closedBall (0 : R) 1 → I := fun x => projIcc 0 1 zero_le_one (2 - 2 * ‖(x : R)‖)
    with ht
  set Φ : closedBall (0 : R) 1 → (((R × E) × (Fin ξ.amb → ℝ) × (Fin (s + 0) → ℝ)) →L[ℝ]
      (Fin n → ℝ) × (Fin ξ.rank → ℝ) × (Fin (s + 1 + 0) → ℝ)) :=
    fun x => H (t x, direction (n := a + 1) (x : R)) with hΦ
  have tc : Continuous t := continuous_projIcc.comp
    (continuous_const.sub (continuous_const.mul continuous_subtype_val.norm))
  have Φc : Continuous Φ := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : (x : R) = 0
    · have near : Φ =ᶠ[𝓝 x] fun _ => M := by
        have small : {y : closedBall (0 : R) 1 | ‖(y : R)‖ < 1 / 2} ∈ 𝓝 x := by
          refine (isOpen_lt continuous_subtype_val.norm continuous_const).mem_nhds ?_
          change ‖(x : R)‖ < 1 / 2
          rw [hx, norm_zero]
          norm_num
        filter_upwards [small] with y hy
        have one : t y = 1 := projIcc_of_right_le _ (by
          have : ‖(y : R)‖ < 1 / 2 := hy
          linarith)
        change H (t y, direction (n := a + 1) (y : R)) = M
        rw [one, H1]
      exact continuousAt_const.congr near.symm
    have dir : ContinuousAt (direction (n := a + 1)) (x : R) :=
      contMDiffOn_direction.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hx)
    exact H.continuous.continuousAt.comp (tc.continuousAt.prodMk
      (dir.comp continuous_subtype_val.continuousAt))
  refine ⟨0, Φ, Φc, fun x h w c => ?_, fun x => ?_, fun z v r e w c => ?_⟩
  · exact congrArg (fun q => Φ x (h, q, c)) (Subsingleton.elim _ _)
  · refine ⟨mapsTo_univ _ _, (bij _).1.injOn, fun y _ => ?_⟩
    obtain ⟨p, hp⟩ := (bij (t x, direction (n := a + 1) (x : R))).2 y
    exact ⟨p, Subsingleton.elim (α := Fin ξ.amb → ℝ) _ _, hp⟩
  · have unit : ‖(sphereToBall z : R)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have zero : t (sphereToBall z) = 0 := by
      change projIcc 0 1 zero_le_one (2 - 2 * ‖(sphereToBall z : R)‖) = 0
      rw [unit, mul_one, sub_self]
      exact projIcc_left _
    have base : direction (n := a + 1) (sphereToBall z : R) = z := direction_coe z
    have value : Φ (sphereToBall z) = tubeFrame F T z := by
      change H (t (sphereToBall z), direction (n := a + 1) (sphereToBall z : R)) = _
      rw [zero, base, H0]
    dsimp only
    rw [value]
    exact tubeFrame_boundary F T z v r e w c

end Frame

end Novikov.HomotopySphere.EvenSurgery
