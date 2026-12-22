module

public import Novikov.HomotopySphere.EvenSurgery.Closing.BoundaryMatrix
public import Novikov.HomotopySphere.EvenSurgery.Closing.FrameHomotopy
public import Novikov.HomotopySphere.EvenSurgery.Closing.Capped

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module Bundle
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere
  IsSmoothOpenEmbedding)
open WallSurgery.Normal (ProjectionBundle StableFraming)

variable {n : ℕ} {S : OrientedHomotopySphere.{0} n}
  (e : S.space ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1))
  {V : CompactManifold.{0} (manifoldModel (n + 1))}
  (β : BoundaryParametrization S.toCompactManifold V)
  (κ : S.space × EuclideanHalfSpace 1 → V)

def collarNormal (u : HandleSphere (n + 1)) :
    TangentSpace (manifoldModel (n + 1)) (β.toFun (e.symm u)) :=
  show Fin (n + 1) → ℝ from
    mfderiv ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ
      (e.symm u, halfLine 0 le_rfl) (0, EuclideanSpace.single 0 1)

variable (hκ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ)
  (hκ0 : ∀ x, κ (x, halfLine 0 le_rfl) = β.toFun x)

include hκ

theorem collar_boundary_derivative (x : S.space) (a : TangentSpace (closedModel n) x)
    (b : TangentSpace (closedModel n) x →L[ℝ] Fin (n + 1) → ℝ)
    (hb : b = mfderiv (closedModel n) (manifoldModel (n + 1))
      (fun y : S.space => κ (y, halfLine 0 le_rfl)) x) :
    b a = mfderiv ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ
      (x, halfLine 0 le_rfl) (a, 0) := by
  have ks : MDifferentiableAt ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ
      (x, halfLine 0 le_rfl) :=
    hκ.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)
  have c := mfderiv_comp x (I' := (closedModel n).prod (𝓡∂ 1)) (g := κ)
    (f := fun y : S.space => (y, halfLine 0 le_rfl)) ks
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  rw [hb]
  change mfderiv (closedModel n) (manifoldModel (n + 1))
    (κ ∘ fun y : S.space => (y, halfLine 0 le_rfl)) x a = _
  rw [c, mfderiv_prod_left]
  rfl

include hκ0

theorem isTransverse_collarNormal :
    IsTransverse (J := manifoldModel (n + 1)) (fun u => β.toFun (e.symm u))
      (collarNormal e β κ) := by
  have βs : ContMDiff (closedModel n) (manifoldModel (n + 1)) ∞ β.toFun :=
    β.isSmoothEmbedding.contMDiff
  have eβ : (fun y : S.space => κ (y, halfLine 0 le_rfl)) = β.toFun := funext hκ0
  have ismooth : ContMDiff (𝓡 n) (manifoldModel (n + 1)) ∞
      fun u => β.toFun (e.symm u) := βs.comp e.symm.contMDiff
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have kinj (x : S.space) : Injective (mfderiv ((closedModel n).prod (𝓡∂ 1))
      (manifoldModel (n + 1)) κ (x, halfLine 0 le_rfl)) := by
    have := (hκ.isLocalDiffeomorph (x, halfLine 0 le_rfl)).mfderivToContinuousLinearEquiv h1
    exact ((hκ.isLocalDiffeomorph (x, halfLine 0 le_rfl)).mfderivToContinuousLinearEquiv
      h1).injective
  have chain (u : HandleSphere (n + 1)) (a : TangentSpace (𝓡 n) u) :
      (show Fin (n + 1) → ℝ from mfderiv (𝓡 n) (manifoldModel (n + 1))
        (fun u => β.toFun (e.symm u)) u a) =
      mfderiv ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ
        (e.symm u, halfLine 0 le_rfl)
        (mfderiv (𝓡 n) (closedModel n) e.symm u a, 0) := by
    have c := mfderiv_comp u (I' := closedModel n) (g := β.toFun) (f := e.symm)
      (βs.mdifferentiableAt h1) (e.symm.contMDiff.mdifferentiableAt h1)
    refine (DFunLike.congr_fun c a).trans ?_
    exact collar_boundary_derivative κ hκ (e.symm u) _ _ (by rw [eβ])
  have einj (u : HandleSphere (n + 1)) : Injective (mfderiv (𝓡 n) (closedModel n) e.symm u) :=
    ((e.symm.isLocalDiffeomorph u).mfderivToContinuousLinearEquiv h1).injective
  refine ⟨ismooth, fun u => ?_, ?_, fun u ⟨a, ha⟩ => ?_⟩
  · intro a b h
    have q := (chain u a).symm.trans (h.trans (chain u b))
    have p := kinj (e.symm u) q
    exact einj u (Prod.ext_iff.mp p).1
  · have zero : Continuous fun u : HandleSphere (n + 1) =>
        (⟨e.symm u, 0⟩ : TangentBundle (closedModel n) S.space) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (closedModel n) : S.space → Type _)
        (IB := closedModel n) (n := ∞)).continuous.comp e.symm.continuous
    let w : TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1) :=
      ⟨halfLine 0 le_rfl, EuclideanSpace.single 0 1⟩
    have pair := (contMDiff_equivTangentBundleProd_symm (I := closedModel n) (I' := 𝓡∂ 1)
      (M := S.space) (M' := EuclideanHalfSpace 1) (n := ∞)).continuous.comp
        (zero.prodMk (continuous_const (y := w)))
    have t := (hκ.isLocalDiffeomorph.contMDiff.continuous_tangentMap (mod_cast le_top)).comp pair
    refine t.congr fun u => ?_
    exact Bundle.TotalSpace.ext (hκ0 (e.symm u)) HEq.rfl
  · have q : (show Fin (n + 1) → ℝ from mfderiv (𝓡 n) (manifoldModel (n + 1))
        (fun u => β.toFun (e.symm u)) u a) =
        mfderiv ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ
          (e.symm u, halfLine 0 le_rfl) (0, EuclideanSpace.single 0 1) := ha
    have p := kinj (e.symm u) ((chain u a).symm.trans q)
    have s := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) (Prod.ext_iff.mp p).2
    change (0 : ℝ) = (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 at s
    simp at s

theorem collar_height_derivative_nonneg (φ : V → ℝ)
    (φs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ φ) (φ0 : ∀ y, 0 ≤ φ y)
    (φi : ∀ x, φ (β.toFun x) = 0) (u : HandleSphere (n + 1)) :
    0 ≤ (show ℝ from mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) φ (β.toFun (e.symm u))
      (collarNormal e β κ u)) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set x := e.symm u with hx
  set z : EuclideanHalfSpace 1 := halfLine 0 le_rfl with hz
  let f : EuclideanHalfSpace 1 → ℝ := fun h => φ (κ (x, h))
  have ks : MDifferentiableAt ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ (x, z) :=
    hκ.isLocalDiffeomorph.contMDiff.mdifferentiableAt h1
  have fs : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) f z :=
    (φs.mdifferentiableAt h1).comp z (ks.comp z
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
  have value : (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) f z (EuclideanSpace.single 0 1)) =
      (show ℝ from mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) φ (β.toFun x)
        (collarNormal e β κ u)) := by
    have inner := mfderiv_comp z (I' := (closedModel n).prod (𝓡∂ 1)) (g := κ)
      (f := fun h : EuclideanHalfSpace 1 => (x, h)) ks
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have outer := mfderiv_comp_of_eq (I' := manifoldModel (n + 1)) (g := φ)
      (f := κ ∘ fun h : EuclideanHalfSpace 1 => (x, h)) (x := z) (y := β.toFun x)
      (φs.mdifferentiableAt h1) (ks.comp z (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
      (hκ0 x)
    have move : ∀ y : V, y = β.toFun x → ∀ w : Fin (n + 1) → ℝ,
        (show ℝ from mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) φ y w) =
          (show ℝ from mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) φ (β.toFun x) w) := by
      rintro y rfl w
      rfl
    have normal : (show Fin (n + 1) → ℝ from
        mfderiv (𝓡∂ 1) (manifoldModel (n + 1)) (κ ∘ fun h : EuclideanHalfSpace 1 => (x, h)) z
          (EuclideanSpace.single 0 1)) =
        (show Fin (n + 1) → ℝ from collarNormal e β κ u) := by
      refine (DFunLike.congr_fun inner _).trans ?_
      rw [mfderiv_prod_right]
      rfl
    refine (DFunLike.congr_fun outer _).trans ?_
    exact (move _ (hκ0 x) _).trans (congrArg (fun w : Fin (n + 1) → ℝ =>
      (show ℝ from mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) φ (β.toFun x) w)) normal)
  rw [← value]
  have d := fs.hasMFDerivAt.2
  have at_ : extChartAt (𝓡∂ 1) z z = 0 := by
    refine PiLp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    rfl
  have rng : range (𝓡∂ 1) = {v : EuclideanSpace ℝ (Fin 1) | 0 ≤ v 0} :=
    range_modelWithCornersEuclideanHalfSpace 1
  have back (v : EuclideanSpace ℝ (Fin 1)) (hv : 0 ≤ v 0) :
      writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) z f v = f ((𝓡∂ 1).symm v) := rfl
  have zback : (𝓡∂ 1).symm 0 = z := by
    have := (𝓡∂ 1).left_inv z
    have q : (𝓡∂ 1) z = 0 := at_
    rwa [q] at this
  have fz : f z = 0 := (congrArg φ (hκ0 x)).trans (φi x)
  have low : IsLocalMinOn (writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) z f) (range (𝓡∂ 1)) 0 := by
    refine IsMinOn.isLocalMinOn fun v hv => ?_
    rw [rng] at hv
    change writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) z f 0 ≤ writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) z f v
    rw [back 0 le_rfl, back v hv, zback, fz]
    exact φ0 _
  rw [at_] at d
  refine low.hasFDerivWithinAt_nonneg d ?_
  refine mem_posTangentConeAt_of_segment_subset ?_
  rw [zero_add, rng]
  intro v hv
  have c : Convex ℝ {v : EuclideanSpace ℝ (Fin 1) | 0 ≤ v 0} :=
    convex_halfSpace_ge (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).toLinearMap.isLinear 0
  refine c.segment_subset (le_refl (0 : ℝ)) ?_ hv
  change (0 : ℝ) ≤ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  simp

omit hκ hκ0 in
theorem continuous_boundaryMatrix {η : ProjectionBundle V} {s : ℕ}
    (F : StableFraming (manifoldModel (n + 1)) η s) {i : HandleSphere (n + 1) → V}
    {ν : (u : HandleSphere (n + 1)) → TangentSpace (manifoldModel (n + 1)) (i u)}
    (h : IsTransverse (J := manifoldModel (n + 1)) i ν) :
    Continuous (boundaryMatrix F i ν) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have vec (w : EuclideanSpace ℝ (Fin (n + 1))) : Continuous fun u : HandleSphere (n + 1) =>
      (⟨i u, boundaryVector (J := manifoldModel (n + 1)) i ν u w⟩ :
        TangentBundle (manifoldModel (n + 1)) V) := by
    let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := {0}ᶜ
    have Uo : IsOpen U := isOpen_compl_singleton
    have rs : ContMDiffOn (𝓡 (n + 1)) (manifoldModel (n + 1)) ∞ (radialExtension i) U :=
      fun y hy => (h.smooth.contMDiffAt.comp y (contMDiffOn_direction.contMDiffAt
        (isOpen_compl_singleton.mem_nhds hy))).contMDiffWithinAt
    have tc := rs.continuousOn_tangentMapWithin (mod_cast le_top) Uo.uniqueMDiffOn
    have lift : Continuous fun u : HandleSphere (n + 1) =>
        (tangentBundleModelSpaceHomeomorph (𝓡 (n + 1))).symm
          ((u : EuclideanSpace ℝ (Fin (n + 1))), w) :=
      (tangentBundleModelSpaceHomeomorph (𝓡 (n + 1))).symm.continuous.comp
        (continuous_subtype_val.prodMk continuous_const)
    have ne (u : HandleSphere (n + 1)) : (u : EuclideanSpace ℝ (Fin (n + 1))) ∈ U :=
      ne_zero_of_mem_unit_sphere u
    have A : Continuous fun u : HandleSphere (n + 1) =>
        tangentMapWithin (𝓡 (n + 1)) (manifoldModel (n + 1)) (radialExtension i) U
          ((tangentBundleModelSpaceHomeomorph (𝓡 (n + 1))).symm
            ((u : EuclideanSpace ℝ (Fin (n + 1))), w)) :=
      tc.comp_continuous lift fun u => ne u
    have value (u : HandleSphere (n + 1)) :
        tangentMapWithin (𝓡 (n + 1)) (manifoldModel (n + 1)) (radialExtension i) U
          ((tangentBundleModelSpaceHomeomorph (𝓡 (n + 1))).symm
            ((u : EuclideanSpace ℝ (Fin (n + 1))), w)) =
        ⟨i u, mfderiv (𝓡 (n + 1)) (manifoldModel (n + 1)) (radialExtension i)
          (u : EuclideanSpace ℝ (Fin (n + 1))) w⟩ := by
      refine Bundle.TotalSpace.ext (radialExtension_coe i u) (heq_of_eq ?_)
      change mfderivWithin (𝓡 (n + 1)) (manifoldModel (n + 1)) (radialExtension i) U
        (u : EuclideanSpace ℝ (Fin (n + 1))) w = _
      rw [mfderivWithin_of_isOpen Uo (ne u)]
    have A' := A.congr value
    refine continuous_iff_continuousAt.mpr fun u₀ => ?_
    have c1 := (FiberBundle.continuousAt_totalSpace (Fin (n + 1) → ℝ) _).mp
      (A'.continuousAt (x := u₀))
    have c2 := (FiberBundle.continuousAt_totalSpace (Fin (n + 1) → ℝ) _).mp
      (h.continuous.continuousAt (x := u₀))
    refine (FiberBundle.continuousAt_totalSpace (Fin (n + 1) → ℝ) _).mpr
      ⟨h.smooth.continuous.continuousAt, ?_⟩
    set T := trivializationAt (Fin (n + 1) → ℝ)
      (TangentSpace (manifoldModel (n + 1)) : V → Type _) (i u₀) with hT
    have base : ∀ᶠ u in 𝓝 u₀, i u ∈ T.baseSet := by
      refine h.smooth.continuous.continuousAt.preimage_mem_nhds (T.open_baseSet.mem_nhds ?_)
      exact FiberBundle.mem_baseSet_trivializationAt' _
    have c : ContinuousAt (fun u : HandleSphere (n + 1) =>
        Inner.inner ℝ (u : EuclideanSpace ℝ (Fin (n + 1))) w) u₀ :=
      (continuous_subtype_val.inner continuous_const).continuousAt
    refine (c1.2.add (c.smul c2.2)).congr ?_
    filter_upwards [base] with u hu
    have l := T.linear ℝ hu
    exact ((l.map_add _ _).trans (congrArg _ (l.map_smul _ _))).symm
  have entry (z : Fin (n + 1 + s) → ℝ) : Continuous fun u => boundaryMatrix F i ν u *ᵥ z := by
    have q : Continuous fun u : HandleSphere (n + 1) =>
        F.toFun (i u) (boundaryVector (J := manifoldModel (n + 1)) i ν u (sphereDirections z),
          0, stableDirections z) :=
      F.continuous.comp ((vec (sphereDirections z)).prodMk
        (continuous_const.prodMk continuous_const))
    have e : (fun u => boundaryMatrix F i ν u *ᵥ z) = fun u =>
        WallSurgery.Normal.appendStab (n + 1) s
          ((F.toFun (i u) (boundaryVector (J := manifoldModel (n + 1)) i ν u (sphereDirections z),
            0, stableDirections z)).1,
          (F.toFun (i u) (boundaryVector (J := manifoldModel (n + 1)) i ν u (sphereDirections z),
            0, stableDirections z)).2.2) :=
      funext fun u => boundaryMatrix_mulVec F i ν u z
    rw [e]
    exact (WallSurgery.Normal.appendStab (n + 1) s).continuous.comp
      ((continuous_fst.comp q).prodMk (continuous_snd.comp (continuous_snd.comp q)))
  refine continuous_matrix fun a b => ?_
  have c := (continuous_apply a).comp (entry (Pi.single b 1))
  refine c.congr fun u => ?_
  change (boundaryMatrix F i ν u *ᵥ Pi.single b 1) a = _
  rw [mulVec_single_one]
  rfl

theorem matrixHomotopic_collarNormal {η : ProjectionBundle V} {s : ℕ}
    (F : StableFraming (manifoldModel (n + 1)) η s) (hr : η.rank = 0)
    (ν : (u : HandleSphere (n + 1)) →
      TangentSpace (manifoldModel (n + 1)) (β.toFun (e.symm u)))
    (hν : IsTransverse (J := manifoldModel (n + 1)) (fun u => β.toFun (e.symm u)) ν)
    (φ : V → ℝ) (φs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ φ) (φ0 : ∀ y, 0 ≤ φ y)
    (φi : ∀ x, φ (β.toFun x) = 0)
    (φν : ∀ u, (show ℝ from mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) φ (β.toFun (e.symm u))
      (ν u)) = 1) :
    MatrixHomotopic (boundaryMatrix F (fun u => β.toFun (e.symm u)) (collarNormal e β κ))
      (boundaryMatrix F (fun u => β.toFun (e.symm u)) ν) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set i : HandleSphere (n + 1) → V := fun u => β.toFun (e.symm u) with hi
  set ν' := collarNormal e β κ with hν'
  have t' := isTransverse_collarNormal e β κ hκ hκ0
  let mix (τ : ℝ) (u : HandleSphere (n + 1)) : TangentSpace (manifoldModel (n + 1)) (i u) :=
    (1 - τ) • ν' u + τ • ν u
  have mixT (τ : unitInterval) : IsTransverse (J := manifoldModel (n + 1)) i (mix τ) := by
    refine ⟨t'.smooth, t'.injective, ?_, fun u ⟨a, ha⟩ => ?_⟩
    · refine continuous_iff_continuousAt.mpr fun u₀ => ?_
      have c1 := (FiberBundle.continuousAt_totalSpace (Fin (n + 1) → ℝ) _).mp
        (t'.continuous.continuousAt (x := u₀))
      have c2 := (FiberBundle.continuousAt_totalSpace (Fin (n + 1) → ℝ) _).mp
        (hν.continuous.continuousAt (x := u₀))
      refine (FiberBundle.continuousAt_totalSpace (Fin (n + 1) → ℝ) _).mpr ⟨c1.1, ?_⟩
      set T := trivializationAt (Fin (n + 1) → ℝ)
        (TangentSpace (manifoldModel (n + 1)) : V → Type _) (i u₀) with hT
      have base : ∀ᶠ u in 𝓝 u₀, i u ∈ T.baseSet := by
        refine c1.1.preimage_mem_nhds (T.open_baseSet.mem_nhds ?_)
        exact FiberBundle.mem_baseSet_trivializationAt' _
      refine ((c1.2.const_smul (1 - (τ : ℝ))).add (c2.2.const_smul (τ : ℝ))).congr ?_
      filter_upwards [base] with u hu
      have l := T.linear ℝ hu
      exact (((l.map_add _ _).trans (congrArg₂ (· + ·) (l.map_smul _ _) (l.map_smul _ _)))).symm
    · have height (v : TangentSpace (manifoldModel (n + 1)) (i u)) : ℝ := 0
      let dφ : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
        mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) φ (i u)
      have tangent (b : TangentSpace (𝓡 n) u) :
          dφ (mfderiv (𝓡 n) (manifoldModel (n + 1)) i u b) = 0 := by
        have c := mfderiv_comp u (I' := manifoldModel (n + 1)) (g := φ) (f := i)
          (φs.mdifferentiableAt h1) (t'.smooth.mdifferentiableAt h1)
        have z : φ ∘ i = fun _ => 0 := funext fun w => φi _
        rw [z, mfderiv_const] at c
        exact (DFunLike.congr_fun c b).symm
      by_cases one : (τ : ℝ) = 1
      · refine hν.notMem u ⟨a, ha.trans ?_⟩
        change (1 - (τ : ℝ)) • ν' u + (τ : ℝ) • ν u = ν u
        rw [one, sub_self, zero_smul, zero_add, one_smul]
      by_cases zero : (τ : ℝ) = 0
      · refine t'.notMem u ⟨a, ha.trans ?_⟩
        change (1 - (τ : ℝ)) • ν' u + (τ : ℝ) • ν u = ν' u
        rw [zero, sub_zero, one_smul, zero_smul, add_zero]
      have q : dφ (mix τ u) = 0 := by
        rw [← ha]
        exact tangent a
      have e1 : dφ (mix τ u) = (1 - (τ : ℝ)) * dφ (ν' u) + (τ : ℝ) * dφ (ν u) := by
        change dφ ((1 - (τ : ℝ)) • (show Fin (n + 1) → ℝ from ν' u) +
          (τ : ℝ) • (show Fin (n + 1) → ℝ from ν u)) = _
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have n0 : 0 ≤ dφ (ν' u) :=
        collar_height_derivative_nonneg e β κ hκ hκ0 φ φs φ0 φi u
      have v1 : dφ (ν u) = 1 := φν u
      rw [e1, v1, mul_one] at q
      have p : 0 < (τ : ℝ) := lt_of_le_of_ne τ.2.1 (Ne.symm zero)
      have := mul_nonneg (sub_nonneg.mpr τ.2.2) n0
      linarith
  have linear (τ : ℝ) (u : HandleSphere (n + 1)) : boundaryMatrix F i (mix τ) u =
      (1 - τ) • boundaryMatrix F i ν' u + τ • boundaryMatrix F i ν u := by
    refine ext_of_mulVec_single fun l => ?_
    set z : Fin (n + 1 + s) → ℝ := Pi.single l 1
    have vec (w : EuclideanSpace ℝ (Fin (n + 1))) : boundaryVector i (mix τ) u w =
        (1 - τ) • boundaryVector i ν' u w + τ • boundaryVector i ν u w := by
      have alg : ∀ (A x y : Fin (n + 1) → ℝ) (c : ℝ),
          A + c • ((1 - τ) • x + τ • y) = (1 - τ) • (A + c • x) + τ • (A + c • y) := by
        intro A x y c
        module
      exact alg _ _ _ _
    rw [add_mulVec, smul_mulVec, smul_mulVec, boundaryMatrix_mulVec, boundaryMatrix_mulVec,
      boundaryMatrix_mulVec]
    have pair : (boundaryVector i (mix τ) u (sphereDirections z), stableDirections (n := n) z) =
        (1 - τ) • (boundaryVector i ν' u (sphereDirections z), stableDirections (n := n) z) +
          τ • (boundaryVector i ν u (sphereDirections z), stableDirections (n := n) z) := by
      refine Prod.ext (vec _) ?_
      change stableDirections (n := n) z =
        (1 - τ) • stableDirections (n := n) z + τ • stableDirections (n := n) z
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [pair, map_add, map_smul, map_smul]
  have cont (w : (u : HandleSphere (n + 1)) → TangentSpace (manifoldModel (n + 1)) (i u))
      (hw : IsTransverse (J := manifoldModel (n + 1)) i w) :
      Continuous (boundaryMatrix F i w) := continuous_boundaryMatrix F hw
  refine ⟨fun p => boundaryMatrix F i (mix p.1) p.2, ?_, fun u => ?_, fun u => ?_,
    fun p => det_boundaryMatrix_ne_zero F hr (mixT p.1) p.2⟩
  · have e1 : (fun p : unitInterval × HandleSphere (n + 1) => boundaryMatrix F i (mix p.1) p.2) =
        fun p => (1 - (p.1 : ℝ)) • boundaryMatrix F i ν' p.2 +
          (p.1 : ℝ) • boundaryMatrix F i ν p.2 := funext fun p => linear _ _
    rw [e1]
    have tc : Continuous fun p : unitInterval × HandleSphere (n + 1) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub tc).smul ((cont ν' t').comp continuous_snd)).add
      (tc.smul ((cont ν hν).comp continuous_snd))
  · change boundaryMatrix F i (mix ((0 : unitInterval) : ℝ)) u = _
    rw [linear, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  · change boundaryMatrix F i (mix ((1 : unitInterval) : ℝ)) u = _
    rw [linear, Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]

end Novikov.HomotopySphere.EvenSurgery.Closing
