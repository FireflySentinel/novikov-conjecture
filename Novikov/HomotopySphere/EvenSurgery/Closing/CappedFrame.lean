module

public import Novikov.HomotopySphere.EvenSurgery.Closing.TangentPlanes
public import Novikov.HomotopySphere.EvenSurgery.Closing.BoundaryMatrix
public import Novikov.HomotopySphere.EvenSurgery.Closing.Surgery

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module Bundle unitInterval
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere
  IsSmoothOpenEmbedding)
open WallSurgery.Normal (ProjectionBundle StableFraming)

variable {n s Q : ℕ}

theorem continuous_outerFrame {V : Type*} [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) V] [IsManifold (manifoldModel (n + 1)) ∞ V]
    (F : StableFraming (manifoldModel (n + 1)) (nullBundle V) s) {g : V → Fin Q → ℝ}
    (hg : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) ∞ g)
    (J : V → Matrix (Fin Q) (Fin (n + 1)) ℝ)
    (hJ : ∀ v z, J v *ᵥ z = (show (Fin (n + 1) → ℝ) →L[ℝ] (Fin Q → ℝ) from
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) g v) z)
    (K : V → Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℝ)
    (hK : ∀ v z, K v *ᵥ z = framingLinear F v (z ∘ Fin.castAdd s, z ∘ Fin.natAdd (n + 1)))
    (unit : ∀ v, (K v).det ≠ 0) :
    Continuous fun v => blockMatrix (J v) (1 : Matrix (Fin s) (Fin s) ℝ) * (K v)⁻¹ := by
  refine continuous_iff_continuousAt.mpr fun v₀ => ?_
  set t := trivializationAt (Fin (n + 1) → ℝ) (TangentSpace (manifoldModel (n + 1)) (M := V)) v₀
    with ht
  have mem : v₀ ∈ t.baseSet := mem_baseSet_trivializationAt _ _ v₀
  let T (v : V) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    LinearMap.toMatrix' (show (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) from
      (t.symmₗ ℝ v))
  have T_apply (v : V) (hv : v ∈ t.baseSet) (z : Fin (n + 1) → ℝ) : T v *ᵥ z =
      (show Fin (n + 1) → ℝ from t.symm v z) := by
    rw [LinearMap.toMatrix'_mulVec]
    exact t.symmₗ_apply hv z
  have section_ (z : Fin (n + 1) → ℝ) : ContinuousOn
      (fun v => (⟨v, t.symm v z⟩ : TangentBundle (manifoldModel (n + 1)) V)) t.baseSet :=
    t.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      fun v hv => ⟨hv, trivial⟩
  have first : ContinuousOn (fun v => J v * T v) t.baseSet := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have tangent : Continuous fun p : TangentBundle (manifoldModel (n + 1)) V =>
        (tangentMap (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) g p).2 :=
      (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin Q → ℝ)).continuous).comp
        (hg.continuous_tangentMap (by simp))
    have h := (continuous_apply i).comp_continuousOn
      (tangent.comp_continuousOn (section_ (Pi.single j 1)))
    refine h.congr fun v hv => ?_
    have e : (J v * T v) *ᵥ Pi.single j 1 = (show Fin Q → ℝ from
        (tangentMap (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) g
          ⟨v, t.symm v (Pi.single j 1)⟩).2) := by
      rw [← mulVec_mulVec, T_apply v hv, hJ]
      rfl
    exact (by rw [mulVec_single_one] at e; exact congrFun e i)
  have second : ContinuousOn (fun v => K v * blockMatrix (T v) (1 : Matrix (Fin s) (Fin s) ℝ))
      t.baseSet := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    set z : Fin (n + 1 + s) → ℝ := Pi.single j 1 with hz
    have lift : ContinuousOn (fun v => ((⟨v, t.symm v (z ∘ Fin.castAdd s)⟩ :
          TangentBundle (manifoldModel (n + 1)) V),
          ((0 : Fin (nullBundle V).amb → ℝ), z ∘ Fin.natAdd (n + 1)))) t.baseSet :=
      (section_ _).prodMk continuousOn_const
    have h := F.continuous.comp_continuousOn lift
    have h' := (continuous_apply i).comp_continuousOn
      ((WallSurgery.Normal.appendStab (n + 1) s).continuous.comp_continuousOn
        ((continuous_fst.comp_continuousOn h).prodMk
          (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn h))))
    refine h'.congr fun v hv => ?_
    have e : (K v * blockMatrix (T v) (1 : Matrix (Fin s) (Fin s) ℝ)) *ᵥ z =
        framingLinear F v (show Fin (n + 1) → ℝ from t.symm v (z ∘ Fin.castAdd s),
          z ∘ Fin.natAdd (n + 1)) := by
      rw [← mulVec_mulVec, blockMatrix_mulVec, one_mulVec, T_apply v hv, hK]
      exact congrArg (framingLinear F v) (Prod.ext (funext fun a => Fin.append_left _ _ a)
        (funext fun a => Fin.append_right _ _ a))
    exact (by rw [hz, mulVec_single_one] at e; exact congrFun e i)
  have T_unit (v : V) (hv : v ∈ t.baseSet) : (T v).det ≠ 0 := by
    intro c
    obtain ⟨z, z0, hz⟩ := exists_mulVec_eq_zero_iff.mpr c
    refine z0 ?_
    rw [T_apply v hv] at hz
    have h := t.apply_mk_symm hv z
    have zero : (show Fin (n + 1) → ℝ from t.symm v z) =
        (show Fin (n + 1) → ℝ from t.symm v 0) := by
      refine hz.trans ?_
      exact ((t.symmₗ_apply hv 0).symm.trans (map_zero (t.symmₗ ℝ v))).symm
    have h0 := t.apply_mk_symm hv 0
    have same : (⟨v, t.symm v z⟩ : TangentBundle (manifoldModel (n + 1)) V) = ⟨v, t.symm v 0⟩ :=
      congrArg (TotalSpace.mk v) zero
    rw [same, h0] at h
    exact (Prod.ext_iff.mp h).2.symm
  have block_unit (v : V) (hv : v ∈ t.baseSet) :
      (blockMatrix (T v) (1 : Matrix (Fin s) (Fin s) ℝ)).det ≠ 0 := by
    have inv : blockMatrix (T v) (1 : Matrix (Fin s) (Fin s) ℝ) * blockMatrix (T v)⁻¹ 1 = 1 := by
      rw [blockMatrix_mul, mul_nonsing_inv _ (T_unit v hv).isUnit, Matrix.one_mul,
        blockMatrix_one]
    exact (isUnit_det_of_right_inverse inv).ne_zero
  have near : t.baseSet ∈ 𝓝 v₀ := t.open_baseSet.mem_nhds mem
  have inverse : ContinuousAt
      (fun v => (K v * blockMatrix (T v) (1 : Matrix (Fin s) (Fin s) ℝ))⁻¹) v₀ := by
    refine ContinuousAt.comp (g := fun m => m⁻¹)
      (continuousAt_matrix_inv _ ?_) (second.continuousAt near)
    rw [Ring.inverse_eq_inv']
    refine continuousAt_inv₀ ?_
    rw [det_mul]
    exact mul_ne_zero (unit v₀) (block_unit v₀ mem)
  have product := ((continuous_fst.matrix_mul continuous_snd).continuousAt).comp
    (((continuousOn_blockMatrix first (1 : Matrix (Fin s) (Fin s) ℝ)).continuousAt near).prodMk
      inverse)
  refine product.congr ?_
  filter_upwards [near] with v hv
  have split : blockMatrix (J v * T v) (1 : Matrix (Fin s) (Fin s) ℝ) =
      blockMatrix (J v) (1 : Matrix (Fin s) (Fin s) ℝ) *
        blockMatrix (T v) (1 : Matrix (Fin s) (Fin s) ℝ) := by
    rw [blockMatrix_mul, Matrix.one_mul]
  change blockMatrix (J v * T v) 1 * (K v * blockMatrix (T v) 1)⁻¹ = _
  rw [split, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (blockMatrix (T v) 1),
    mul_nonsing_inv _ (block_unit v hv).isUnit, Matrix.one_mul]

theorem hasMFDerivAt_exp_smul (u : EuclideanSpace ℝ (Fin (n + 1))) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (fun t : EuclideanHalfSpace 1 => Real.exp (t.1 0) • u) (halfLine 0 le_rfl)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight u) := by
  have flat : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) => Real.exp (w 0) • u)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight u) (halfLine 0 le_rfl).1 := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
      (x := (halfLine 0 le_rfl).1)).exp.smul_const u
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    change (Real.exp 0 * w 0) • u = w 0 • u
    rw [Real.exp_zero, one_mul]
  refine ⟨(Real.continuous_exp.comp ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    continuous_subtype_val)).smul continuous_const |>.continuousAt, ?_⟩
  refine flat.hasFDerivWithinAt.congr (fun w hw => ?_) ?_
  swap
  · change Real.exp (((𝓡∂ 1).symm ((𝓡∂ 1) (halfLine 0 le_rfl))).1 0) • u = _
    rw [(𝓡∂ 1).left_inv]
  change Real.exp (((𝓡∂ 1).symm w).1 0) • u = Real.exp (w 0) • u
  rw [show ((𝓡∂ 1).symm w).1 = w from (𝓡∂ 1).right_inv hw]

structure GluedFrame (s : ℕ) {M : CompactManifold.{0} (closedModel (n + 1))} (d : Disc M)
    {V : Type} [TopologicalSpace V] (ι : V → M)
    (i : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → V)
    (D : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℝ) (f : M → Fin Q → ℝ) where
  inner : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (Q + s)) (Fin (n + 1 + s)) ℝ
  outer : V → Matrix (Fin (Q + s)) (Fin (n + 1 + s)) ℝ
  continuous_inner : Continuous inner
  continuous_outer : Continuous outer
  inner_tangent : ∀ y, IsStableTangent (n + 1) s f (d.toFun y) (inner y)
  outer_tangent : ∀ v, IsStableTangent (n + 1) s f (ι v) (outer v)
  agree : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
    inner (u : EuclideanSpace ℝ (Fin (n + 1))) = outer (i u) * D u

theorem nonempty_gluedFrame {M : CompactManifold.{0} (closedModel (n + 1))} (d : Disc M)
    {V : Type} [TopologicalSpace V] [ChartedSpace (ManifoldHalfSpace (n + 1)) V]
    [IsManifold (manifoldModel (n + 1)) ∞ V] (ι : V → M)
    (hι : ContMDiff (manifoldModel (n + 1)) (closedModel (n + 1)) ∞ ι)
    (hιb : ∀ v, Bijective (mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) ι v))
    (i : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → V)
    (hi : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ι (i u) = d.toFun (u : EuclideanSpace ℝ (Fin (n + 1))))
    (F : StableFraming (manifoldModel (n + 1)) (nullBundle V) s)
    (ν : (u : HandleSphere (n + 1)) → TangentSpace (manifoldModel (n + 1)) (i u))
    (hν : IsTransverse (J := manifoldModel (n + 1)) i ν)
    (hder : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (show Fin (n + 1) → ℝ from mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) ι (i u)
          (ν u)) =
        mfderiv (𝓡 (n + 1)) (closedModel (n + 1)) d.toFun
          (u : EuclideanSpace ℝ (Fin (n + 1))) (u : EuclideanSpace ℝ (Fin (n + 1))))
    (D : C(HandleSphere (n + 1), Matrix.specialOrthogonalGroup (Fin (n + 1 + s)) ℝ))
    (hD : MatrixEquivalent (boundaryMatrix F i ν) fun u => (D u : Matrix _ _ ℝ))
    (f : M → Fin Q → ℝ) (hf : ContMDiff (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) ∞ f)
    (hfi : ∀ x, Injective (mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) f x)) :
    Nonempty (GluedFrame s d ι i (fun u => (D u : Matrix _ _ ℝ)) f) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨C₁, C₂, hC₁, hC₂, H, Hc, H0, H1, Hdet⟩ := hD
  have Ddet (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      (D u : Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℝ).det = 1 :=
    (mem_specialOrthogonalGroup_iff.mp (D u).2).2
  have dsmooth := d.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
  have dbij (y : EuclideanSpace ℝ (Fin (n + 1))) :
      Bijective (mfderiv (𝓡 (n + 1)) (closedModel (n + 1)) d.toFun y) := by
    have h := d.isSmoothOpenEmbedding.isLocalDiffeomorph y
    have e := h.mfderivToContinuousLinearEquiv_coe h1
    rw [← e]
    exact (h.mfderivToContinuousLinearEquiv h1).bijective
  set g : EuclideanSpace ℝ (Fin (n + 1)) → Fin Q → ℝ := f ∘ d.toFun with hg
  have gsmooth : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.mp (hf.comp dsmooth)
  have gchain (y z : EuclideanSpace ℝ (Fin (n + 1))) :
      fderiv ℝ g y z = (show Fin Q → ℝ from
        mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) f (d.toFun y)
          (mfderiv (𝓡 (n + 1)) (closedModel (n + 1)) d.toFun y z)) := by
    have c := mfderiv_comp (I' := closedModel (n + 1)) y
      (hf.mdifferentiableAt (x := d.toFun y) h1) (dsmooth.mdifferentiableAt h1)
    rw [mfderiv_eq_fderiv] at c
    exact DFunLike.congr_fun c z
  set toE : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1) => ℝ).symm.toContinuousLinearMap
    with htoE
  let Jd (y : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin Q) (Fin (n + 1)) ℝ :=
    LinearMap.toMatrix' ((fderiv ℝ g y).comp toE).toLinearMap
  have Jd_apply (y) (z : Fin (n + 1) → ℝ) : Jd y *ᵥ z = fderiv ℝ g y (WithLp.toLp 2 z) :=
    LinearMap.toMatrix'_mulVec _ _
  have Jd_cont : Continuous Jd := by
    refine continuous_matrix fun a b => ?_
    have e : (fun y => Jd y a b) = fun y => fderiv ℝ g y (WithLp.toLp 2 (Pi.single b 1)) a :=
      funext fun y => by
        rw [← Jd_apply, mulVec_single_one]
        rfl
    rw [e]
    exact (continuous_apply a).comp
      ((gsmooth.continuous_fderiv h1).clm_apply continuous_const)
  let J (v : V) : Matrix (Fin Q) (Fin (n + 1)) ℝ :=
    LinearMap.toMatrix' (show (Fin (n + 1) → ℝ) →L[ℝ] (Fin Q → ℝ) from
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) (f ∘ ι) v).toLinearMap
  have J_apply (v) (z : Fin (n + 1) → ℝ) : J v *ᵥ z = (show Fin Q → ℝ from
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) (f ∘ ι) v z) :=
    LinearMap.toMatrix'_mulVec _ _
  have fchain (v : V) (z : Fin (n + 1) → ℝ) :
      (show Fin Q → ℝ from mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) (f ∘ ι) v z) =
        mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) f (ι v)
          (mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) ι v z) :=
    DFunLike.congr_fun (mfderiv_comp (I' := closedModel (n + 1)) v
      (hf.mdifferentiableAt h1) (hι.mdifferentiableAt h1)) z
  let split : (Fin (n + 1 + s) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) × (Fin s → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Fin.castAdd s)).prod (LinearMap.funLeft ℝ ℝ (Fin.natAdd (n + 1)))
  let K (v : V) : Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℝ :=
    LinearMap.toMatrix' (framingLinear F v ∘ₗ split)
  have K_apply (v) (z : Fin (n + 1 + s) → ℝ) :
      K v *ᵥ z = framingLinear F v (z ∘ Fin.castAdd s, z ∘ Fin.natAdd (n + 1)) :=
    LinearMap.toMatrix'_mulVec _ _
  have K_unit (v : V) : (K v).det ≠ 0 := by
    intro c
    obtain ⟨z, z0, hz⟩ := exists_mulVec_eq_zero_iff.mpr c
    rw [K_apply] at hz
    have h := injective_framingLinear F rfl v (hz.trans (map_zero _).symm)
    refine z0 (funext fun a => ?_)
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · exact congrFun (Prod.ext_iff.mp h).1 a
    · exact congrFun (Prod.ext_iff.mp h).2 a
  have vector (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (z : EuclideanSpace ℝ (Fin (n + 1))) :
      (show Fin Q → ℝ from mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) (f ∘ ι) (i u)
        (boundaryVector i ν u z)) =
        fderiv ℝ g (u : EuclideanSpace ℝ (Fin (n + 1))) z := by
    set w : EuclideanSpace ℝ (Fin (n + 1)) := (u : EuclideanSpace ℝ (Fin (n + 1))) with hw
    have dir := (contMDiffAt_direction u).mdifferentiableAt h1
    have radial : MDifferentiableAt (𝓡 (n + 1)) (manifoldModel (n + 1)) (radialExtension i) w :=
      (hν.smooth.mdifferentiableAt h1).comp w dir
    have fι : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) ∞ (f ∘ ι) := hf.comp hι
    have along : (show Fin Q → ℝ from
        mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) (f ∘ ι) (radialExtension i w)
          (mfderiv (𝓡 (n + 1)) (manifoldModel (n + 1)) (radialExtension i) w z)) =
        fderiv ℝ g w (z - ⟪w, z⟫ • w) := by
      have c := mfderiv_comp (I' := manifoldModel (n + 1)) w
        (fι.mdifferentiableAt h1) radial
      have same : (f ∘ ι) ∘ radialExtension i =
          g ∘ fun y => (direction (n := n) y : EuclideanSpace ℝ (Fin (n + 1))) :=
        funext fun y => congrArg f (hi (direction y))
      rw [same, mfderiv_eq_fderiv] at c
      have inside := hasFDerivAt_direction u
      have value : (direction (n := n) w : EuclideanSpace ℝ (Fin (n + 1))) = w :=
        congrArg Subtype.val (direction_coe u)
      have outside : HasFDerivAt g (fderiv ℝ g w) ((direction (n := n) w :
          EuclideanSpace ℝ (Fin (n + 1)))) := by
        rw [value]
        exact (gsmooth.differentiable h1 w).hasFDerivAt
      rw [(outside.comp w inside).fderiv] at c
      exact (DFunLike.congr_fun c z).symm
    have normal : (show Fin Q → ℝ from
        mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) (f ∘ ι) (i u) (ν u)) =
        fderiv ℝ g w w := by
      have base : ∀ x y : M, x = y → ∀ a : Fin (n + 1) → ℝ,
          (show Fin Q → ℝ from mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) f x a) =
            mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) f y a := by
        rintro x _ rfl a
        rfl
      refine (fchain (i u) (ν u)).trans (Eq.trans ?_ (gchain w w).symm)
      exact (base _ _ (hi u) _).trans
        (congrArg (mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) f (d.toFun w)) (hder u))
    have move : ∀ y : V, y = i u → ∀ a : Fin (n + 1) → ℝ,
        (show Fin Q → ℝ from mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) (f ∘ ι) y a) =
          mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) (f ∘ ι) (i u) a := by
      rintro y rfl a
      rfl
    replace along := (move _ (radialExtension_coe i u) _).symm.trans along
    set L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin Q → ℝ) :=
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) (f ∘ ι) (i u) with hL
    change L ((show Fin (n + 1) → ℝ from
      mfderiv (𝓡 (n + 1)) (manifoldModel (n + 1)) (radialExtension i) w z) +
        ⟪w, z⟫ • (show Fin (n + 1) → ℝ from ν u)) = fderiv ℝ g w z
    change L _ = fderiv ℝ g w (z - ⟪w, z⟫ • w) at along
    change L _ = fderiv ℝ g w w at normal
    rw [map_add, map_smul, along, normal, map_sub, map_smul, sub_add_cancel]
  let B (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    LinearMap.toMatrix' (boundaryVector i ν u ∘ₗ toE.toLinearMap)
  have B_apply (u) (z : Fin (n + 1) → ℝ) :
      B u *ᵥ z = boundaryVector i ν u (WithLp.toLp 2 z) :=
    LinearMap.toMatrix'_mulVec _ _
  have product (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      boundaryMatrix F i ν u = K (i u) * blockMatrix (B u) (1 : Matrix (Fin s) (Fin s) ℝ) := by
    refine Matrix.toLin'.injective (LinearMap.ext fun z => ?_)
    rw [toLin'_apply, toLin'_apply, boundaryMatrix_mulVec, ← mulVec_mulVec, K_apply,
      blockMatrix_mulVec, one_mulVec, B_apply]
    exact congrArg (framingLinear F (i u)) (Prod.ext
      (funext fun a => (Fin.append_left _ _ a).symm)
      (funext fun a => (Fin.append_right _ _ a).symm))
  have chain (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      Jd (u : EuclideanSpace ℝ (Fin (n + 1))) = J (i u) * B u := by
    refine Matrix.toLin'.injective (LinearMap.ext fun z => ?_)
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, J_apply, B_apply, Jd_apply]
    exact (vector u _).symm
  let G (y : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℝ :=
    (H (projIcc 0 1 zero_le_one (2 * (1 - ‖y‖)), direction y))⁻¹ * C₁ * D (direction y)
  have inverse_unit (p) : ((H p)⁻¹).det ≠ 0 :=
    (isUnit_nonsing_inv_det _ (Hdet p).isUnit).ne_zero
  have G_unit (y) : (G y).det ≠ 0 := by
    rw [det_mul, det_mul, Ddet, mul_one]
    exact mul_ne_zero (inverse_unit _) hC₁
  have G_deep (y : EuclideanSpace ℝ (Fin (n + 1))) (hy : ‖y‖ ≤ 1 / 2) : G y = C₂⁻¹ := by
    have one : projIcc (0 : ℝ) 1 zero_le_one (2 * (1 - ‖y‖)) = 1 :=
      projIcc_of_right_le _ (by linarith)
    change (H (projIcc 0 1 zero_le_one (2 * (1 - ‖y‖)), direction y))⁻¹ * C₁ * D (direction y) = _
    rw [one, H1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc C₁⁻¹, nonsing_inv_mul _ hC₁.isUnit, Matrix.one_mul,
      nonsing_inv_mul _ (by rw [Ddet]; exact isUnit_one), Matrix.mul_one]
  have G_cont : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y = 0
    · have near : G =ᶠ[𝓝 y] fun _ => C₂⁻¹ := by
        have small : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) ∈ 𝓝 y := by
          rw [hy]
          exact ball_mem_nhds _ (by norm_num)
        filter_upwards [small] with z hz
        exact G_deep z (mem_ball_zero_iff.mp hz).le
      exact continuousAt_const.congr near.symm
    have dir : ContinuousAt (direction (n := n)) y :=
      contMDiffOn_direction.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy)
    have inv : ContinuousAt
        (fun z => (H (projIcc 0 1 zero_le_one (2 * (1 - ‖z‖)), direction z))⁻¹) y := by
      refine ContinuousAt.comp (g := fun m => m⁻¹) (continuousAt_matrix_inv _ ?_)
        (Hc.continuousAt.comp ((continuous_projIcc.comp
          (continuous_const.mul (continuous_const.sub continuous_norm))).continuousAt.prodMk dir))
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (Hdet _)
    exact ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
      (((continuous_id.matrix_mul continuous_const).continuousAt.comp inv).prodMk
        ((continuous_subtype_val.comp D.continuous).continuousAt.comp dir)))
  refine ⟨{
    inner := fun y => blockMatrix (Jd y) (1 : Matrix (Fin s) (Fin s) ℝ) * G y
    outer := fun v => blockMatrix (J v) (1 : Matrix (Fin s) (Fin s) ℝ) * (K v)⁻¹ * C₁
    continuous_inner := (continuous_blockMatrix Jd_cont 1).matrix_mul G_cont
    continuous_outer := (continuous_outerFrame F (hf.comp hι) J J_apply K K_apply
      K_unit).matrix_mul continuous_const
    inner_tangent := fun y => ?_
    outer_tangent := fun v => ?_
    agree := fun u => ?_ }⟩
  · have values (z : Fin (n + 1) → ℝ) : Jd y *ᵥ z = (show Fin Q → ℝ from
        mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) f (d.toFun y)
          (mfderiv (𝓡 (n + 1)) (closedModel (n + 1)) d.toFun y (WithLp.toLp 2 z))) := by
      rw [Jd_apply, gchain]
    refine ⟨⟨Jd y, G y, G_unit y, fun a b hab => ?_, ?_, rfl⟩⟩
    · rw [values, values] at hab
      exact congrArg WithLp.ofLp ((dbij y).1 (hfi _ hab))
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩
        exact ⟨_, (values z).symm⟩
      · rintro _ ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := (dbij y).2 a
        exact ⟨WithLp.ofLp b, (values _).trans (congrArg _ hb)⟩
  · have values (z : Fin (n + 1) → ℝ) : J v *ᵥ z = (show Fin Q → ℝ from
        mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) f (ι v)
          (mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) ι v z)) := by
      rw [J_apply, fchain]
    refine ⟨⟨J v, (K v)⁻¹ * C₁, ?_, fun a b hab => ?_, ?_, Matrix.mul_assoc _ _ _⟩⟩
    · rw [det_mul]
      exact mul_ne_zero (isUnit_nonsing_inv_det _ (K_unit v).isUnit).ne_zero hC₁
    · rw [values, values] at hab
      exact (hιb v).1 (hfi _ hab)
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩
        exact ⟨_, (values z).symm⟩
      · rintro _ ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := (hιb v).2 a
        exact ⟨b, (values _).trans (congrArg _ hb)⟩
  · have unit : ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have zero : projIcc (0 : ℝ) 1 zero_le_one
        (2 * (1 - ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖)) = 0 := by
      rw [unit, sub_self, mul_zero]
      exact projIcc_left _
    have top : G (u : EuclideanSpace ℝ (Fin (n + 1))) =
        (boundaryMatrix F i ν u)⁻¹ * C₁ * D u := by
      change (H (projIcc 0 1 zero_le_one (2 * (1 - ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖)),
        direction (u : EuclideanSpace ℝ (Fin (n + 1)))))⁻¹ * C₁ *
          D (direction (u : EuclideanSpace ℝ (Fin (n + 1)))) = _
      rw [zero, direction_coe, H0]
    have block : (blockMatrix (B u) (1 : Matrix (Fin s) (Fin s) ℝ)).det ≠ 0 := by
      intro c
      have := det_boundaryMatrix_ne_zero F rfl hν u
      rw [product, det_mul, c, mul_zero] at this
      exact this rfl
    have split' : blockMatrix (J (i u) * B u) (1 : Matrix (Fin s) (Fin s) ℝ) =
        blockMatrix (J (i u)) (1 : Matrix (Fin s) (Fin s) ℝ) *
          blockMatrix (B u) (1 : Matrix (Fin s) (Fin s) ℝ) := by
      rw [blockMatrix_mul, Matrix.one_mul]
    change blockMatrix (Jd (u : EuclideanSpace ℝ (Fin (n + 1)))) 1 *
        G (u : EuclideanSpace ℝ (Fin (n + 1))) =
      blockMatrix (J (i u)) 1 * (K (i u))⁻¹ * C₁ *
        (D u : Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℝ)
    rw [top, chain, product, split', Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (blockMatrix (B u) 1) (blockMatrix (B u) 1)⁻¹,
      mul_nonsing_inv _ block.isUnit, Matrix.one_mul]

end Novikov.HomotopySphere.EvenSurgery.Closing
