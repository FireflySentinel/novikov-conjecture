module

public import Novikov.HomotopySphere.Framed.Obstruction.FramedParallel.RangeEq

@[expose] public section

noncomputable section

open Matrix Function Set Topology Filter Bundle Module Metric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel)

variable {n : ℕ} {M : OrientedHomotopySphere.{u} n}

theorem isSParallelizable_of_isStandardSphere (hn : 1 ≤ n) (hS : IsStandardSphere M) :
    IsSParallelizable M.toCompactManifold := by
  obtain ⟨φ⟩ := hS
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨finrank_euclideanSpace_fin⟩
  set V := EuclideanSpace ℝ (Fin (n+1)) with hV
  set e : V ≃L[ℝ] (Fin (n+1) → ℝ) := EuclideanSpace.equiv (Fin (n+1)) ℝ with he
  set ι : M.space → V := fun x => (φ x).1 with hι
  have hιs : ContMDiff (closedModel n) 𝓘(ℝ, V) ∞ ι := (contMDiff_coe_sphere).comp φ.contMDiff
  set f : M.space → (Fin (n+1) → ℝ) := e ∘ ι with hf
  have hfs : ContMDiff (closedModel n) 𝓘(ℝ, Fin (n+1) → ℝ) ∞ f :=
    e.toContinuousLinearMap.contMDiff.comp hιs
  set dι : M.space → (Fin n → ℝ) →L[ℝ] V := fun x =>
    mfderiv (closedModel n) 𝓘(ℝ, V) ι x with hdι
  set df : M.space → (Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) := fun x =>
    mfderiv (closedModel n) 𝓘(ℝ, Fin (n+1) → ℝ) f x with hdf
  have hde : ∀ x v, df x v = e (dι x v) := by
    intro x v
    have h := mfderiv_comp x (e.toContinuousLinearMap.contMDiff.mdifferentiableAt h1
      (x := ι x)) (hιs.mdifferentiableAt h1 (x := x))
    rw [mfderiv_eq_fderiv, e.toContinuousLinearMap.fderiv] at h
    exact DFunLike.congr_fun h v
  have htan : ∀ x v, Inner.inner ℝ (ι x) (dι x v) = 0 ∧ (dι x v = 0 → v = 0) := by
    intro x v
    have hc := mfderiv_comp x (I' := 𝓡 n) (g := ((↑) : sphere (0 : V) 1 → V)) (f := φ)
      (contMDiff_coe_sphere.mdifferentiableAt h1) (φ.contMDiff.mdifferentiableAt h1)
    have hv : dι x v = mfderiv (𝓡 n) 𝓘(ℝ, V) ((↑) : sphere (0 : V) 1 → V) (φ x)
        (mfderiv (closedModel n) (𝓡 n) φ x v) := DFunLike.congr_fun hc v
    constructor
    · have h2 : dι x v ∈ (mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) (φ x)).range := by
        rw [hv]
        exact ⟨_, rfl⟩
      rw [range_mvfderiv_subtypeVal] at h2
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h2
    · intro h0
      rw [hv] at h0
      have h2 := injective_mvfderiv_subtypeVal_sphere (n := n) (φ x)
      have h3 := h2 (h0.trans (map_zero _).symm)
      apply (φ.mfderivToContinuousLinearEquiv h1 x).injective
      have ec : ∀ u, φ.mfderivToContinuousLinearEquiv h1 x u =
          mfderiv (closedModel n) (𝓡 n) φ x u := fun u =>
        DFunLike.congr_fun (φ.mfderivToContinuousLinearEquiv_coe h1) u
      exact (ec v).trans (h3.trans ((map_zero _).symm.trans (ec 0).symm))
  set one : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0 with hone
  set A : M.space → ((Fin n → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin (n+1) → ℝ) := fun x =>
    (df x).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin 1 → ℝ)) +
      (one.comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin 1 → ℝ))).smulRight (f x) with hA
  have hAi : ∀ x, Injective (A x) := by
    intro x
    refine (injective_iff_map_eq_zero (A x)).2 fun z hz => ?_
    change df x z.1 + z.2 0 • f x = 0 at hz
    rw [hde] at hz
    have h2 : dι x z.1 + z.2 0 • ι x = 0 := by
      apply e.injective
      rw [map_add, map_smul, map_zero]
      exact hz
    have hn1 : Inner.inner ℝ (ι x) (ι x) = (1 : ℝ) := by
      have h3 : ‖ι x‖ = 1 := mem_sphere_zero_iff_norm.1 (φ x).2
      rw [real_inner_self_eq_norm_sq, h3, one_pow]
    have h4 := congrArg (fun w => Inner.inner ℝ (ι x) w) h2
    rw [inner_add_right, inner_smul_right, inner_zero_right, (htan x z.1).1, hn1, zero_add,
      mul_one] at h4
    rw [h4, zero_smul, add_zero] at h2
    refine Prod.ext ((htan x z.1).2 h2) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact h4
  have hAc : Continuous fun p : TangentBundle (closedModel n) M.space × (Fin 1 → ℝ) =>
      A p.1.proj (p.1.2, p.2) := by
    have htm : Continuous fun p : TangentBundle (closedModel n) M.space => df p.proj p.2 := by
      have h2 := hfs.continuous_tangentMap (mod_cast le_top)
      exact continuous_snd.comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin (n+1) → ℝ)).continuous.comp h2)
    have hpr : Continuous fun p : TangentBundle (closedModel n) M.space × (Fin 1 → ℝ) =>
        p.1.proj :=
      (FiberBundle.continuous_proj (Fin n → ℝ) (TangentSpace (closedModel n))).comp continuous_fst
    exact (htm.comp continuous_fst).add
      ((one.continuous.comp continuous_snd).smul (hfs.continuous.comp hpr))
  set D : GaussDatum (closedModel n) M.space 1 (n+1) := ⟨A, hAi, hAc⟩ with hD
  refine isSParallelizable_of_range_eq hn D (fun _ => (e : V →L[ℝ] (Fin (n+1) → ℝ)))
    continuous_const (fun _ => e.injective) fun x => ?_
  have hs : Surjective (A x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun])
      (f := (A x).toLinearMap)).1 (hAi x)
  change range e = range (A x)
  rw [e.surjective.range_eq, hs.range_eq]

end Novikov.HomotopySphere
