module

public import Novikov.HomotopySphere.EvenSurgery.Closing.GaussPlanes
public import Novikov.GaussMapClasses

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.PontryaginDef Novikov.ThomSpace Novikov.Serre
open Novikov.Serre.VectorK
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere
  IsSmoothOpenEmbedding)
open WallSurgery.Normal (ProjectionBundle StableFraming)

theorem contMDiff_comp_charts {d N : ℕ} {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℝ) X] [TopologicalSpace Y] [ChartedSpace (Fin d → ℝ) Y] {f : X → Y}
    {g : Y → Fin N → ℝ} (hg : ContMDiff (closedModel d) 𝓘(ℝ, Fin N → ℝ) ∞ g)
    (hf : ContMDiff (closedModel d) (closedModel d) ∞ f) :
    ContMDiff (closedModel d) 𝓘(ℝ, Fin N → ℝ) ∞ (g ∘ f) :=
  hg.comp hf

theorem mfderiv_comp_charts {d N : ℕ} {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℝ) X] [TopologicalSpace Y] [ChartedSpace (Fin d → ℝ) Y] {f : X → Y}
    {g : Y → Fin N → ℝ} (hg : ContMDiff (closedModel d) 𝓘(ℝ, Fin N → ℝ) ∞ g)
    (hf : ContMDiff (closedModel d) (closedModel d) ∞ f) (x : X) (w : Fin d → ℝ) :
    (show Fin N → ℝ from mfderiv (closedModel d) 𝓘(ℝ, Fin N → ℝ) (g ∘ f) x w) =
      mfderiv (closedModel d) 𝓘(ℝ, Fin N → ℝ) g (f x)
        (mfderiv (closedModel d) (closedModel d) f x w) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  exact DFunLike.congr_fun (mfderiv_comp x (hg.mdifferentiableAt h1) (hf.mdifferentiableAt h1)) w

theorem bijective_mfderiv_of_leftInverse {d : ℕ} {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℝ) X] [TopologicalSpace Y] [ChartedSpace (Fin d → ℝ) Y] (f : X → Y)
    (g : Y → X) (hf : ContMDiff (closedModel d) (closedModel d) ∞ f)
    (hg : ContMDiff (closedModel d) (closedModel d) ∞ g) (inverse : ∀ x, g (f x) = x) (x : X) :
    Bijective (mfderiv (closedModel d) (closedModel d) f x) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have c := mfderiv_comp x (hg.mdifferentiableAt (x := f x) h1) (hf.mdifferentiableAt h1)
  rw [show g ∘ f = id from funext inverse, mfderiv_id] at c
  have injective : Injective (mfderiv (closedModel d) (closedModel d) f x) :=
    LeftInverse.injective (g := mfderiv (closedModel d) (closedModel d) g (f x))
      fun w => (DFunLike.congr_fun c w).symm
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    (show (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) from
      mfderiv (closedModel d) (closedModel d) f x).toLinearMap
  exact ⟨injective, (LinearMap.injective_iff_surjective (f := L)).mp injective⟩

theorem immersion_of_reoriented {X : Type} [TopologicalSpace X] {d N : ℕ}
    (cs cs' : ChartedSpace (Fin d → ℝ) X)
    (manifold : @IsManifold ℝ _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) ∞ X _ cs')
    (forward : @ContMDiff ℝ _ _ _ _ _ _ (closedModel d) X _ cs _ _ _ _ _ (closedModel d)
      X _ cs' ∞ id)
    (backward : @ContMDiff ℝ _ _ _ _ _ _ (closedModel d) X _ cs' _ _ _ _ _ (closedModel d)
      X _ cs ∞ id)
    (T : @TubularEmbedding X _ d N cs') :
    @ContMDiff ℝ _ _ _ _ _ _ (closedModel d) X _ cs _ _ _ _ _ 𝓘(ℝ, Fin N → ℝ)
      (Fin N → ℝ) _ _ ∞ T.embed ∧
    (∀ x, Injective (@mfderiv ℝ _ _ _ _ _ _ (closedModel d) X _ cs _ _ _ _ _
      𝓘(ℝ, Fin N → ℝ) (Fin N → ℝ) _ _ T.embed x)) ∧
    ∀ x, @derivativeRange N X _ d cs T.embed x =
      LinearMap.range (fderiv ℝ T.retraction (T.embed x)).toLinearMap := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have smooth : @ContMDiff ℝ _ _ _ _ _ _ (closedModel d) X _ cs _ _ _ _ _ 𝓘(ℝ, Fin N → ℝ)
      (Fin N → ℝ) _ _ ∞ T.embed :=
    @contMDiff_comp_charts d N X X _ cs _ cs' id T.embed T.contMDiff_embed forward
  have split : ∀ x : X, ∃ A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ), Bijective A ∧ ∀ w,
      (show Fin N → ℝ from @mfderiv ℝ _ _ _ _ _ _ (closedModel d) X _ cs _ _ _ _ _
        𝓘(ℝ, Fin N → ℝ) (Fin N → ℝ) _ _ T.embed x w) =
      (show (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) from @mfderiv ℝ _ _ _ _ _ _ (closedModel d) X _ cs'
        _ _ _ _ _ 𝓘(ℝ, Fin N → ℝ) (Fin N → ℝ) _ _ T.embed x) (A w) := fun x =>
    ⟨@mfderiv ℝ _ _ _ _ _ _ (closedModel d) X _ cs _ _ _ _ _ (closedModel d) X _ cs' id x,
      @bijective_mfderiv_of_leftInverse d X X _ cs _ cs' id id forward backward (fun _ => rfl) x,
      fun w => @mfderiv_comp_charts d N X X _ cs _ cs' id T.embed T.contMDiff_embed forward x w⟩
  refine ⟨smooth, fun x v w h => ?_, fun x => ?_⟩
  · obtain ⟨A, Ab, spec⟩ := split x
    have e := (spec v).symm.trans (h.trans (spec w))
    exact Ab.1 ((@TubularEmbedding.range_mfderiv_embed X _ d N cs' manifold T x).2 e)
  · obtain ⟨A, Ab, spec⟩ := split x
    refine Eq.trans ?_ (@TubularEmbedding.range_mfderiv_embed X _ d N cs' manifold T x).1
    refine le_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact ⟨A w, (spec w).symm⟩
    · rintro _ ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := Ab.2 w
      exact ⟨v, spec v⟩

theorem exists_normal_gauss {n s Q k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] {f : M → Fin Q → ℝ} (rank : n + s + k = Q + s) (kpos : 0 < k)
    (γ'' : C(M, OrientedPlane (Q + s) k))
    (tangent : ∀ x, ∃ (A : Matrix (Fin (Q + s)) (Fin (n + s)) ℝ)
      (hA : IsStableTangent n s f x A), γ'' x = orientedComplement rank kpos A hA.injective)
    (kle : k ≤ Q + s) (le' : k ≤ Q)
    (c : ∀ j : ℕ, LinearStableCochain (4 * (j + 1)))
    (hc : ∀ j, IsLinearStableCocycle (c j)) (hcn : ∀ j, LinearNormalizedPontryagin j (c j)) :
    ∃ γ' : C(M, OrientedPlane Q k), total c kle γ'' = total c le' γ' ∧
      ∀ x (K : Submodule ℝ (EuclideanSpace ℝ (Fin Q))),
        (∀ v, v ∈ K ↔ WithLp.ofLp v ∈ derivativeRange n f x) →
        (γ' x).projection = Kᗮ.starProjection := by
  have normal : ∀ x, ∃ L : Matrix (Fin Q) (Fin n) ℝ, Injective L.mulVec ∧
      LinearMap.range L.mulVecLin = derivativeRange n f x ∧
      planeOperator true (γ'' x) =
        blockMatrix (normalMatrix L) (0 : Matrix (Fin s) (Fin s) ℝ) := by
    intro x
    obtain ⟨A, hA, e⟩ := tangent x
    obtain ⟨L, K, -, hL, hr, -⟩ := hA.factor
    refine ⟨L, hL, hr, ?_⟩
    rw [e, planeOperator_orientedComplement_gram]
    exact hA.normalMatrix_eq hL hr
  set E : Matrix (Fin (Q + s)) (Fin Q) ℝ :=
    stack (1 : Matrix (Fin Q) (Fin Q) ℝ) (0 : Matrix (Fin s) (Fin Q) ℝ) with hE
  set V' : C(M, Matrix (Fin Q) (Fin (Q + s)) ℝ) :=
    ⟨fun x => Eᵀ * planeOperator true (γ'' x),
      continuous_const.matrix_mul ((continuous_planeOperator true).comp γ''.continuous)⟩ with hV'
  have Estack : E * Eᵀ =
      blockMatrix (1 : Matrix (Fin Q) (Fin Q) ℝ) (0 : Matrix (Fin s) (Fin s) ℝ) := by
    have h := stack_mul_transpose (1 : Matrix (Fin Q) (Fin Q) ℝ) (1 : Matrix (Fin Q) (Fin Q) ℝ)
      (0 : Matrix (Fin s) (Fin Q) ℝ) (0 : Matrix (Fin s) (Fin Q) ℝ)
    simp only [transpose_one, transpose_zero, Matrix.mul_one, Matrix.mul_zero] at h
    exact h
  have Va : ∀ x, (V' x)ᵀ * V' x = planeOperator true (γ'' x) := by
    intro x
    obtain ⟨L, -, -, op⟩ := normal x
    have absorb : blockMatrix (1 : Matrix (Fin Q) (Fin Q) ℝ) (0 : Matrix (Fin s) (Fin s) ℝ) *
        planeOperator true (γ'' x) = planeOperator true (γ'' x) := by
      rw [op, blockMatrix_mul, Matrix.one_mul, Matrix.zero_mul]
    change (Eᵀ * planeOperator true (γ'' x))ᵀ * (Eᵀ * planeOperator true (γ'' x)) = _
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, planeOperator_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc E, Estack, absorb, planeOperator_idem]
  set γ' : C(M, OrientedPlane Q k) := isometryPlane γ'' V' Va with hγ'
  have Vb : ∀ x, V' x * (V' x)ᵀ = planeOperator true (γ' x) := fun x =>
    (operator_isometryPlane γ'' V' Va x).symm
  refine ⟨γ', total_isometry c hc hcn kle le' γ'' γ' V' Va Vb, fun x K hK => ?_⟩
  obtain ⟨L, hL, hr, op⟩ := normal x
  have value : planeOperator true (γ' x) = normalMatrix L := by
    have idem : planeOperator true (γ'' x) * planeOperator true (γ'' x) =
        planeOperator true (γ'' x) := planeOperator_idem _ _
    have compressed : Eᵀ * blockMatrix (normalMatrix L) (0 : Matrix (Fin s) (Fin s) ℝ) * E =
        normalMatrix L := by
      have a := blockMatrix_mul_stack (normalMatrix L) (0 : Matrix (Fin s) (Fin s) ℝ)
        (1 : Matrix (Fin Q) (Fin Q) ℝ) (0 : Matrix (Fin s) (Fin Q) ℝ)
      rw [Matrix.mul_one, Matrix.zero_mul] at a
      have b := stack_transpose_mul_stack (1 : Matrix (Fin Q) (Fin Q) ℝ)
        (0 : Matrix (Fin s) (Fin Q) ℝ) (normalMatrix L) (0 : Matrix (Fin s) (Fin Q) ℝ)
      rw [transpose_one, Matrix.one_mul, transpose_zero, Matrix.zero_mul, add_zero] at b
      rw [Matrix.mul_assoc, a]
      exact b
    rw [← Vb]
    change Eᵀ * planeOperator true (γ'' x) * (Eᵀ * planeOperator true (γ'' x))ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, planeOperator_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (planeOperator true (γ'' x)), idem, op,
      ← Matrix.mul_assoc]
    exact compressed
  rw [projection_eq_planeOperator, value]
  refine toEuclidean_normalMatrix hL K fun v => ?_
  rw [hK, ← hr]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

end Novikov.HomotopySphere.EvenSurgery.Closing
