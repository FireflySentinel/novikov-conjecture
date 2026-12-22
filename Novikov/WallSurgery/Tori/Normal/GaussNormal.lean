module

public import Novikov.WallSurgery.Tori.Normal.GaussCoords

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Module Matrix
open scoped InnerProductSpace

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

namespace TubeData

variable {k n K : ℕ} {y : StructureRep k n} (d : TubeData y K)

def gaussD (x : y.manifold) :
    (TangentSpace (manifoldModel (k + n)) x × (Fin 2 → ℝ)) →L[ℝ] (Fin (n + k + 2 + K) → ℝ) :=
  (gaussCoords k n K).comp (ContinuousLinearMap.prodMap
    (show TangentSpace (manifoldModel (k + n)) x →L[ℝ] TubeLift k n K from d.deriv x)
    (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)))

theorem injective_deriv (x : y.manifold) : Injective (d.deriv x) := d.imm x

theorem injective_gaussD (x : y.manifold) : Injective (d.gaussD x) :=
  (injective_gaussCoords k n K).comp ((d.injective_deriv x).prodMap injective_id)

theorem continuous_deriv : Continuous fun p : TangentBundle (manifoldModel (k + n)) y.manifold =>
    d.deriv p.proj p.2 := by
  have h := ContMDiff.continuous_tangentMap (n := ∞) d.smooth (by simp)
  have h₁ := continuous_snd.comp ((tangentBundleModelSpaceHomeomorph
    𝓘(ℝ, TubeAmb k n K)).continuous.comp h)
  set δ : TangentBundle (manifoldModel (k + n)) y.manifold → TubeAmb k n K := fun p =>
    mfderiv (manifoldModel (k + n)) 𝓘(ℝ, TubeAmb k n K) d.amb p.proj p.2 with hδ
  have hδc : Continuous δ := h₁
  have hc : Continuous fun p : TangentBundle (manifoldModel (k + n)) y.manifold =>
      d.circ p.proj := by
    have h' : Continuous fun x => ((d.disc x, d.circ x), d.fib x) := d.smooth.continuous
    exact (continuous_snd.comp (continuous_fst.comp h')).comp
      (FiberBundle.continuous_proj _ _)
  have h₂ : Continuous fun p => (((δ p).1.1, fun i => (2 * Real.pi)⁻¹ *
      (starRingEnd ℂ (d.circ p.proj i) * (δ p).1.2 i).im), (δ p).2) := by
    refine ((continuous_fst.comp (continuous_fst.comp hδc)).prodMk
      (continuous_pi fun i => ?_)).prodMk (continuous_snd.comp hδc)
    have h₃ : Continuous fun p => (δ p).1.2 i :=
      (continuous_apply i).comp (continuous_snd.comp (continuous_fst.comp hδc))
    exact continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp ((continuous_apply i).comp hc)).mul h₃))
  exact h₂

theorem continuous_gaussD : Continuous fun p : TangentBundle (manifoldModel (k + n)) y.manifold ×
    (Fin 2 → ℝ) => d.gaussD p.1.proj (p.1.2, p.2) :=
  (gaussCoords k n K).continuous.comp ((d.continuous_deriv.comp continuous_fst).prodMk
    continuous_snd)

def gaussB (x : y.manifold) : (TangentSpace (manifoldModel (k + n)) x × (Fin 2 → ℝ)) →L[ℝ]
    EuclideanSpace ℝ (Fin (n + k + 2 + K)) :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + k + 2 + K) => ℝ).symm :
    (Fin (n + k + 2 + K) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + k + 2 + K))).comp (d.gaussD x)

theorem injective_gaussB (x : y.manifold) : Injective (d.gaussB x) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + k + 2 + K) => ℝ).symm.injective.comp
    (d.injective_gaussD x)

def gaussQ (x : y.manifold) : EuclideanSpace ℝ (Fin (n + k + 2 + K)) →L[ℝ]
    EuclideanSpace ℝ (Fin (n + k + 2 + K)) :=
  (LinearMap.range (d.gaussB x).toLinearMap)ᗮ.starProjection

theorem continuous_gaussQ : Continuous d.gaussQ := by
  have hB : Continuous fun p : TangentBundle (manifoldModel (k + n)) y.manifold × (Fin 2 → ℝ) =>
      d.gaussB p.1.proj (p.1.2, p.2) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + k + 2 + K) => ℝ).symm.continuous.comp
      d.continuous_gaussD
  have h := continuous_starProjection_tangent_prod (B := d.gaussB) hB d.injective_gaussB
  have e : d.gaussQ = fun x => ContinuousLinearMap.id ℝ _ -
      (LinearMap.range (d.gaussB x).toLinearMap).starProjection :=
    funext fun x => Submodule.starProjection_orthogonal _
  rw [e]
  exact continuous_const.sub h

theorem finrank_range_gaussQ (x : y.manifold) :
    finrank ℝ (LinearMap.range (d.gaussQ x).toLinearMap) = K := by
  have h₁ : LinearMap.range (d.gaussQ x).toLinearMap =
      (LinearMap.range (d.gaussB x).toLinearMap)ᗮ := Submodule.range_starProjection _
  have h₂ : finrank ℝ (LinearMap.range (d.gaussB x).toLinearMap) = k + n + 2 := by
    refine (LinearMap.finrank_range_of_inj (f := (d.gaussB x).toLinearMap)
      (d.injective_gaussB x)).trans ?_
    change finrank ℝ ((Fin (k + n) → ℝ) × (Fin 2 → ℝ)) = _
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]
  have h₃ := Submodule.finrank_add_finrank_orthogonal
    (LinearMap.range (d.gaussB x).toLinearMap)
  rw [h₂, finrank_euclideanSpace_fin] at h₃
  rw [h₁]
  omega

def gaussMatrix (x : y.manifold) : Matrix (Fin (n + k + 2 + K)) (Fin (n + k + 2 + K)) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin (n + k + 2 + K)) (𝕜 := ℝ)).symm (d.gaussQ x)

theorem toEuclideanCLM_gaussMatrix (x : y.manifold) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (d.gaussMatrix x) = d.gaussQ x :=
  (Matrix.toEuclideanCLM (n := Fin (n + k + 2 + K)) (𝕜 := ℝ)).apply_symm_apply _

theorem rank_eq_finrank_toEuclideanCLM {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    M.rank = finrank ℝ (LinearMap.range
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap) := by
  have h : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap =
      Matrix.toLin (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis M := by
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rfl
  rw [h]
  exact Matrix.rank_eq_finrank_range_toLin M _ _

def gaussP : C(y.manifold, NormalGrass (n + k + 2 + K) K) :=
  ⟨fun x => ⟨d.gaussMatrix x, by
    have hs : star (d.gaussMatrix x) = d.gaussMatrix x := by
      rw [gaussMatrix, ← map_star]
      exact congrArg _ (isSelfAdjoint_starProjection _).star_eq
    refine ⟨?_, ?_, ?_⟩
    · rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hs
    · rw [gaussMatrix, ← map_mul]
      exact congrArg _ (Submodule.isIdempotentElem_starProjection _).eq
    · rw [rank_eq_finrank_toEuclideanCLM, d.toEuclideanCLM_gaussMatrix, d.finrank_range_gaussQ]⟩,
    by
      refine Continuous.subtype_mk ?_ _
      have h : Continuous ((Matrix.toEuclideanCLM (n := Fin (n + k + 2 + K))
          (𝕜 := ℝ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap) :=
        LinearMap.continuous_of_finiteDimensional _
      exact h.comp d.continuous_gaussQ⟩

theorem gaussP_mulVec (x : y.manifold)
    (v : TangentSpace (manifoldModel (k + n)) x × (Fin 2 → ℝ)) :
    (d.gaussP x).1 *ᵥ d.gaussD x v = 0 := by
  have h : d.gaussQ x (d.gaussB x v) = 0 := by
    refine (Submodule.starProjection_apply_eq_zero_iff _).2 ?_
    rw [Submodule.orthogonal_orthogonal]
    exact ⟨v, rfl⟩
  rw [← d.toEuclideanCLM_gaussMatrix] at h
  exact congrArg WithLp.ofLp h

theorem gaussP_eq_fibre {x : y.manifold} (h : ∀ v, (d.deriv x v).2 = 0) :
    d.gaussP x = fibreProjection k n K := by
  refine Subtype.ext ?_
  change d.gaussMatrix x = (fibreProjection k n K).1
  refine (Matrix.toEuclideanCLM (n := Fin (n + k + 2 + K)) (𝕜 := ℝ)).injective ?_
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (d.gaussMatrix x) =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (fibreProjection k n K).1
  rw [d.toEuclideanCLM_gaussMatrix]
  have hsurj : ∀ a : EuclideanSpace ℝ (Fin k) × (Fin n → ℝ), ∃ v, d.deriv x v = (a, 0) := by
    set F : (Fin (k + n) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) × (Fin n → ℝ) :=
      (LinearMap.fst ℝ _ (Fibre K)).comp (d.deriv x).toLinearMap with hF
    have hFi : Injective F := fun a b hab => by
      refine d.injective_deriv x (Prod.ext hab ?_)
      rw [h a, h b]
    have hdim : finrank ℝ (Fin (k + n) → ℝ) =
        finrank ℝ (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) := by
      rw [finrank_prod, finrank_euclideanSpace_fin, finrank_fin_fun, finrank_fin_fun]
    intro a
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hFi a
    exact ⟨v, Prod.ext hv (h v)⟩
  refine ContinuousLinearMap.ext fun u => ?_
  have hP : Matrix.toEuclideanCLM (𝕜 := ℝ) (fibreProjection k n K).1 u =
      WithLp.toLp 2 (gaussCoords k n K ((0, (gaussInverse k n K u.ofLp).1.2), 0)) := by
    rw [← fibreProjection_mulVec]
    rfl
  rw [hP]
  refine Submodule.eq_starProjection_of_mem_orthogonal' (z := u -
    WithLp.toLp 2 (gaussCoords k n K ((0, (gaussInverse k n K u.ofLp).1.2), 0))) ?_ ?_
    (add_sub_cancel _ _).symm
  · rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    have e : d.deriv x v.1 = ((d.deriv x v.1).1, 0) := Prod.ext rfl (h v.1)
    change ⟪WithLp.toLp 2 (gaussCoords k n K (d.deriv x v.1, v.2)), _⟫_ℝ = 0
    rw [e]
    exact inner_gaussCoords_eq_zero k n K _ _ _
  · rw [Submodule.orthogonal_orthogonal]
    obtain ⟨v, hv⟩ := hsurj (gaussInverse k n K u.ofLp).1.1
    refine ⟨(v, (gaussInverse k n K u.ofLp).2), ?_⟩
    change WithLp.toLp 2 (gaussCoords k n K (d.deriv x v, (gaussInverse k n K u.ofLp).2)) = _
    rw [hv]
    have e : u = WithLp.toLp 2 (gaussCoords k n K (gaussInverse k n K u.ofLp)) := by
      rw [gaussCoords_gaussInverse]
    conv_rhs => arg 1; rw [e]
    rw [← WithLp.toLp_sub, ← map_sub]
    refine congrArg _ (congrArg _ ?_)
    refine Prod.ext (Prod.ext (sub_zero _).symm (sub_self _).symm) (sub_zero _).symm

end TubeData

end Novikov.WallSurgery.Tori
