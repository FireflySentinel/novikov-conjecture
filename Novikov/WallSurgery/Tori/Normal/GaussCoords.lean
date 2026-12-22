module

public import Novikov.WallSurgery.Tori.Normal.TubeExists
public import Novikov.WallSurgery.Tori.Normal.TubeData
public import Novikov.WallSurgery.Tori.Normal.Grass
public import Novikov.WallSurgery.Odd.NormalData
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Module Matrix
open scoped InnerProductSpace

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

theorem continuous_starProjection_tangent_prod {E H F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {B : (x : M) → (TangentSpace I x × F) →L[ℝ] W}
    (hB : Continuous fun p : TangentBundle I M × F => B p.1.proj (p.1.2, p.2))
    (hi : ∀ x, Injective (B x)) :
    Continuous fun x => (LinearMap.range (B x).toLinearMap).starProjection := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set τ := trivializationAt E (TangentSpace I) x₀ with hτ
  let C : M → E × F →L[ℝ] W := fun y =>
    (B y).comp ((τ.symmL ℝ y).prodMap (ContinuousLinearMap.id ℝ F))
  have hC : ContinuousOn C τ.baseSet := by
    refine continuousOn_clm_apply.2 fun v => ?_
    have h₁ : ContinuousOn (fun y => ((⟨y, τ.symm y v.1⟩ : TangentBundle I M), v.2))
        τ.baseSet :=
      (τ.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
        fun y hy => ⟨hy, mem_univ _⟩).prodMk continuousOn_const
    exact (hB.comp_continuousOn h₁).congr fun y hy =>
      congrArg (fun a => B y (a, v.2)) (τ.symmL_apply hy v.1)
  have hsurj : ∀ y ∈ τ.baseSet, LinearMap.range (C y).toLinearMap =
      LinearMap.range (B y).toLinearMap := by
    intro y hy
    refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun v => ?_)
    exact ⟨(τ.continuousLinearMapAt ℝ y v.1, v.2),
      Prod.ext (τ.symmL_continuousLinearMapAt hy v.1) rfl⟩
  have hinj : ∀ y ∈ τ.baseSet, Injective (C y) := by
    intro y hy
    refine (hi y).comp fun u v huv => ?_
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 huv
    have h := congrArg (τ.continuousLinearMapAt ℝ y) h₁
    exact Prod.ext ((τ.continuousLinearMapAt_symmL hy u.1).symm.trans
      (h.trans (τ.continuousLinearMapAt_symmL hy v.1))) h₂
  let ε : EuclideanSpace ℝ (Fin (finrank ℝ (E × F))) ≃L[ℝ] E × F :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  have h := Odd.continuousOn_starProjection_range
    (A := fun y => (C y).comp ε.toContinuousLinearMap) (s := τ.baseSet)
    (hC.clm_comp continuousOn_const) (fun y hy => (hinj y hy).comp ε.injective)
  have hmem : τ.baseSet ∈ 𝓝 x₀ :=
    τ.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
  refine (h.continuousAt hmem).congr ?_
  filter_upwards [hmem] with y hy
  have e : LinearMap.range ((C y).comp ε.toContinuousLinearMap).toLinearMap =
      LinearMap.range (B y).toLinearMap :=
    (LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range ε.toLinearEquiv)).trans
      (hsurj y hy)
  simp only [e]

abbrev GaussIndex (k n K : ℕ) := (Fin k ⊕ Fin n) ⊕ (Fin K ⊕ Fin 2)

def gaussEquiv (k n K : ℕ) : Fin (n + k + 2 + K) ≃ GaussIndex k n K :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum]
    omega)

def gaussCoords (k n K : ℕ) : TubeLift k n K × (Fin 2 → ℝ) →L[ℝ] (Fin (n + k + 2 + K) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q i => Sum.elim (Sum.elim (fun a => q.1.1.1 a) q.1.1.2)
        (Sum.elim (fun b => q.1.2 b) q.2) (gaussEquiv k n K i)
      map_add' := fun p q => funext fun i => by
        rcases h : gaussEquiv k n K i with (a | a) | (a | a) <;> simp [h]
      map_smul' := fun c q => funext fun i => by
        rcases h : gaussEquiv k n K i with (a | a) | (a | a) <;> simp [h] }

def gaussInverse (k n K : ℕ) : (Fin (n + k + 2 + K) → ℝ) →L[ℝ] TubeLift k n K × (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (((WithLp.toLp 2 fun a => u ((gaussEquiv k n K).symm (.inl (.inl a))),
          fun a => u ((gaussEquiv k n K).symm (.inl (.inr a)))),
          WithLp.toLp 2 fun b => u ((gaussEquiv k n K).symm (.inr (.inl b)))),
          fun b => u ((gaussEquiv k n K).symm (.inr (.inr b))))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem gaussCoords_apply (k n K : ℕ) (q : TubeLift k n K × (Fin 2 → ℝ)) (j : GaussIndex k n K) :
    gaussCoords k n K q ((gaussEquiv k n K).symm j) =
      Sum.elim (Sum.elim (fun a => q.1.1.1 a) q.1.1.2) (Sum.elim (fun b => q.1.2 b) q.2) j := by
  change Sum.elim _ _ (gaussEquiv k n K ((gaussEquiv k n K).symm j)) = _
  rw [Equiv.apply_symm_apply]

theorem gaussInverse_gaussCoords (k n K : ℕ) (q : TubeLift k n K × (Fin 2 → ℝ)) :
    gaussInverse k n K (gaussCoords k n K q) = q := by
  refine Prod.ext (Prod.ext (Prod.ext (PiLp.ext fun a => ?_) (funext fun a => ?_))
    (PiLp.ext fun b => ?_)) (funext fun b => ?_)
  · exact gaussCoords_apply k n K q (.inl (.inl a))
  · exact gaussCoords_apply k n K q (.inl (.inr a))
  · exact gaussCoords_apply k n K q (.inr (.inl b))
  · exact gaussCoords_apply k n K q (.inr (.inr b))

theorem gaussCoords_gaussInverse (k n K : ℕ) (u : Fin (n + k + 2 + K) → ℝ) :
    gaussCoords k n K (gaussInverse k n K u) = u := by
  refine funext fun i => ?_
  obtain ⟨j, rfl⟩ := (gaussEquiv k n K).symm.surjective i
  rw [gaussCoords_apply]
  rcases j with (a | a) | (a | a) <;> rfl

theorem injective_gaussCoords (k n K : ℕ) : Injective (gaussCoords k n K) :=
  LeftInverse.injective (gaussInverse_gaussCoords k n K)

theorem inner_gaussCoords (k n K : ℕ) (p q : TubeLift k n K × (Fin 2 → ℝ)) :
    ⟪WithLp.toLp 2 (gaussCoords k n K p), WithLp.toLp 2 (gaussCoords k n K q)⟫_ℝ =
      ∑ j : GaussIndex k n K,
        Sum.elim (Sum.elim (fun a => q.1.1.1 a) q.1.1.2) (Sum.elim (fun b => q.1.2 b) q.2) j *
        Sum.elim (Sum.elim (fun a => p.1.1.1 a) p.1.1.2) (Sum.elim (fun b => p.1.2 b) p.2) j := by
  rw [PiLp.inner_apply, ← (gaussEquiv k n K).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  change gaussCoords k n K q ((gaussEquiv k n K).symm j) *
    gaussCoords k n K p ((gaussEquiv k n K).symm j) = _
  rw [gaussCoords_apply, gaussCoords_apply]

theorem inner_gaussCoords_eq_zero (k n K : ℕ) (a : EuclideanSpace ℝ (Fin k) × (Fin n → ℝ))
    (w : Fin 2 → ℝ) (f : Fibre K) :
    ⟪WithLp.toLp 2 (gaussCoords k n K ((a, 0), w)),
      WithLp.toLp 2 (gaussCoords k n K ((0, f), 0))⟫_ℝ = 0 := by
  rw [inner_gaussCoords]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases j with (i | i) | (i | i) <;> simp

def fibreProjection (k n K : ℕ) : NormalGrass (n + k + 2 + K) K := by
  refine ⟨diagonal fun i => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0)
    (gaussEquiv k n K i), diagonal_transpose _, ?_, ?_⟩
  · rw [diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i => ?_)
    rcases gaussEquiv k n K i with (a | a) | (a | a) <;> simp
  · classical
    rw [rank_diagonal]
    refine (Fintype.card_congr ?_).trans (Fintype.card_fin K)
    refine Equiv.ofBijective (fun b : Fin K => ⟨(gaussEquiv k n K).symm (.inr (.inl b)), by
      rw [Equiv.apply_symm_apply]
      exact one_ne_zero⟩) ⟨fun a b h => ?_, fun ⟨i, hi⟩ => ?_⟩ |>.symm
    · have h₁ := (gaussEquiv k n K).symm.injective (congrArg Subtype.val h)
      exact Sum.inl_injective (Sum.inr_injective h₁)
    · obtain ⟨j, rfl⟩ := (gaussEquiv k n K).symm.surjective i
      rw [Equiv.apply_symm_apply] at hi
      rcases j with (a | a) | (a | a)
      · exact absurd rfl hi
      · exact absurd rfl hi
      · exact ⟨a, rfl⟩
      · exact absurd rfl hi

theorem fibreProjection_mulVec (k n K : ℕ) (u : Fin (n + k + 2 + K) → ℝ) :
    (fibreProjection k n K).1 *ᵥ u =
      gaussCoords k n K ((0, (gaussInverse k n K u).1.2), 0) := by
  refine funext fun i => ?_
  obtain ⟨j, rfl⟩ := (gaussEquiv k n K).symm.surjective i
  change (diagonal _ *ᵥ u) _ = _
  rw [mulVec_diagonal, gaussCoords_apply, Equiv.apply_symm_apply]
  rcases j with (a | a) | (a | a)
  · exact zero_mul _
  · exact zero_mul _
  · exact one_mul _
  · exact zero_mul _

end Novikov.WallSurgery.Tori
