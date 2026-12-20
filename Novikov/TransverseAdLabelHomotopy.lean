module
public import Novikov.TransverseAdModelComparison
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Idempotents
open HomologicalComplex Opposite OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped Simplicial Classical

namespace Novikov

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {f₀ f₁ : C(Z, Y)}
  (H : ContinuousMap.Homotopy f₀ f₁)

def labelTrace (x : Z) : Path.Homotopic.Quotient (f₀ x) (f₁ x) :=
  Path.Homotopic.Quotient.mk (H.evalAt x)

theorem singularEdge_labelTrace {r : ℕ} (σ : C(Simplex r, Z)) (a b : Simplex r) :
    (singularEdge f₀ σ a b).trans (labelTrace H (σ b)) =
      (labelTrace H (σ a)).trans (singularEdge f₁ σ a b) :=
  (Path.Homotopic.Quotient.mk_trans _ _).symm.trans
    ((Quotient.sound (Path.Homotopic.map_trans_evalAt H
      ((simplexSegment a b).map σ.continuous))).trans (Path.Homotopic.Quotient.mk_trans _ _))

theorem labelTrace_symm_singularEdge {r : ℕ} (σ : C(Simplex r, Z)) (a b : Simplex r) :
    (labelTrace H (σ a)).symm.trans (singularEdge f₀ σ a b) =
      (singularEdge f₁ σ a b).trans (labelTrace H (σ b)).symm := by
  have e := congrArg (fun m => ((labelTrace H (σ a)).symm.trans m).trans
    (labelTrace H (σ b)).symm) (singularEdge_labelTrace H σ a b)
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc
      (labelTrace H (σ a)).symm (labelTrace H (σ a)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] using e

variable {W : Type} [TopologicalSpace W] (κ : C(W, Z))
  (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
  (u : ∀ (p : ℕ) (σ : C(Simplex p, W)),
    pathObj (f₀ (κ (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ K.X p)

def traceVertex (p : ℕ) (σ : C(Simplex p, W)) :
    pathObj (f₁ (κ (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ K.X p :=
  pathHom (labelTrace H (κ (σ (FunctionSimplex.stdSimplex.vertex 0)))).symm ≫ u p σ

theorem pathHom_labelTrace_symm_singularEdge {r : ℕ} (σ : C(Simplex r, Z)) (a b : Simplex r) :
    pathHom (labelTrace H (σ a)).symm ≫ pathHom (singularEdge f₀ σ a b) =
      pathHom (singularEdge f₁ σ a b) ≫ pathHom (labelTrace H (σ b)).symm :=
  (pathHom_trans _ _).symm.trans
    ((congrArg pathHom (labelTrace_symm_singularEdge H σ a b)).trans (pathHom_trans _ _))

theorem isVertexChain_traceVertex (hu : IsVertexChain (f₀.comp κ) K u) :
    IsVertexChain (f₁.comp κ) K (traceVertex H κ K u) := by
  refine ⟨fun p σ => ?_, fun σ => ?_⟩
  · refine (Category.assoc _ _ _).trans
      ((congrArg (pathHom (labelTrace H (κ (σ (FunctionSimplex.stdSimplex.vertex 0)))).symm ≫ ·)
        (hu.1 p σ)).trans ((Preadditive.comp_sum _ _ _).trans
          (Finset.sum_congr rfl fun i _ => (Preadditive.comp_zsmul _ _ _).trans
            (congrArg _ ?_))))
    exact (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ u p (σ.comp (facet i)))
      (pathHom_labelTrace_symm_singularEdge H (κ.comp σ) (FunctionSimplex.stdSimplex.vertex 0)
        (facet i (FunctionSimplex.stdSimplex.vertex 0)))).trans (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).trans ((congrArg
      (pathHom (labelTrace H (κ (σ (FunctionSimplex.stdSimplex.vertex 0)))).symm ≫ ·)
        (hu.2 σ)).trans comp_zero)

theorem diagonalTerm_traceVertex
    (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f₀ (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (i j : ℕ) (σ : C(Simplex (i+j), Z)) :
    diagonalTerm f₁ K (traceVertex H (ContinuousMap.id Z) K v) i j σ =
      diagonalTerm f₀ K v i j σ := by
  let a := frontFace i j (FunctionSimplex.stdSimplex.vertex 0)
  let b := backFace i j (FunctionSimplex.stdSimplex.vertex 0)
  have h₁ : AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y)
        (traceVertex H (ContinuousMap.id Z) K v i (σ.comp (frontFace i j))) =
      AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (v i (σ.comp (frontFace i j))) ≫
        AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y)
          (pathHom (labelTrace H (σ a)).symm) :=
    AdditiveAdjoint.projectiveAdjoint_comp (pathMatrixAdjoint Y) _ _
  have h₂ : AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y)
        (pathHom (labelTrace H (σ a)).symm) ≫ pathUnitPairing (f₁ (σ a)) =
      pathUnitPairing (f₀ (σ a)) ≫ pathHom (labelTrace H (σ a)) :=
    (pathAdjoint_pathHom_unit _).trans (congrArg (fun m => _ ≫ pathHom m)
      (show (labelTrace H (σ a)).symm.symm = labelTrace H (σ a) from
        congrArg Path.Homotopic.Quotient.mk (Path.symm_symm _)))
  have h₃ : pathHom (labelTrace H (σ a)) ≫ pathHom (singularEdge f₁ σ a b) ≫
      pathHom (labelTrace H (σ b)).symm = pathHom (singularEdge f₀ σ a b) := by
    rw [← pathHom_labelTrace_symm_singularEdge H σ a b, ← Category.assoc, ← pathHom_trans,
      Path.Homotopic.Quotient.trans_symm, pathHom_refl]
    exact Category.id_comp _
  unfold diagonalTerm
  refine (congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  refine Eq.trans ?_ (congrArg (· ≫ v j (σ.comp (backFace i j))) h₃)
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

theorem averageDiagonal_traceVertex
    (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f₀ (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (n : ℤ) (z : ∀ p : ℕ, Chains ℤ Z p) :
    averageDiagonal f₁ K (traceVertex H (ContinuousMap.id Z) K v) n z =
      averageDiagonal f₀ K v n z := by
  have e : diagonalTerm f₁ K (traceVertex H (ContinuousMap.id Z) K v) = diagonalTerm f₀ K v := by
    funext i j σ
    exact diagonalTerm_traceVertex H K v i j σ
  have h : cycleDiagonal f₁ K (traceVertex H (ContinuousMap.id Z) K v) n z =
      cycleDiagonal f₀ K v n z := by
    unfold cycleDiagonal
    rw [e]
  exact congrArg (AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y)
    (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) K n) h

def traceCoverSimplex (y : Y) (p : ℕ) : CoverSimplex f₁ y p ≃ CoverSimplex f₀ y p :=
  Equiv.sigmaCongrRight fun σ =>
    { toFun := fun δ => δ.trans (labelTrace H (σ (FunctionSimplex.stdSimplex.vertex 0))).symm
      invFun := fun δ => δ.trans (labelTrace H (σ (FunctionSimplex.stdSimplex.vertex 0)))
      left_inv := fun δ => by
        simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
      right_inv := fun δ => by
        simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.trans_refl] }

theorem coverBoundary_traceCoverSimplex (y : Y) (p : ℕ) (z : CoverSimplex f₁ y (p+1) →₀ ℂ) :
    coverBoundary f₀ y p (Finsupp.domLCongr (R := ℂ) (traceCoverSimplex H y (p+1)) z) =
      Finsupp.domLCongr (R := ℂ) (traceCoverSimplex H y p) (coverBoundary f₁ y p z) := by
  have h : (coverBoundary f₀ y p).comp
        (Finsupp.domLCongr (R := ℂ) (traceCoverSimplex H y (p+1))).toLinearMap =
      (Finsupp.domLCongr (R := ℂ) (traceCoverSimplex H y p)).toLinearMap.comp
        (coverBoundary f₁ y p) := by
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
    obtain ⟨σ, δ⟩ := a
    change coverBoundary f₀ y p (Finsupp.domLCongr (traceCoverSimplex H y (p+1))
        (Finsupp.single ⟨σ, δ⟩ 1)) =
      Finsupp.domLCongr (R := ℂ) (traceCoverSimplex H y p)
        (coverBoundary f₁ y p (Finsupp.single ⟨σ, δ⟩ 1))
    rw [Finsupp.domLCongr_single]
    unfold coverBoundary
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
      map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Finsupp.domLCongr_single]
    refine congrArg (fun t => (-1 : ℂ)^i.val • Finsupp.single t 1) ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (δ.trans (labelTrace H (σ (FunctionSimplex.stdSimplex.vertex 0))).symm).trans
        (singularEdge f₀ σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) =
      (δ.trans (singularEdge f₁ σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0)))).trans
        (labelTrace H (σ (facet i (FunctionSimplex.stdSimplex.vertex 0)))).symm
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      labelTrace_symm_singularEdge]
  exact LinearMap.congr_fun h z

theorem coverEvaluation_traceVertex
    (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f₀ (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (y : Y) (p : ℕ) (z : CoverSimplex f₁ y p →₀ ℂ) :
    coverEvaluation f₁ K (traceVertex H (ContinuousMap.id Z) K v) y p z =
      coverEvaluation f₀ K v y p (Finsupp.domLCongr (R := ℂ) (traceCoverSimplex H y p) z) := by
  have h : coverEvaluation f₁ K (traceVertex H (ContinuousMap.id Z) K v) y p =
      (coverEvaluation f₀ K v y p).comp
        (Finsupp.domLCongr (R := ℂ) (traceCoverSimplex H y p)).toLinearMap := by
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
    obtain ⟨σ, δ⟩ := a
    change coverEvaluation f₁ K (traceVertex H (ContinuousMap.id Z) K v) y p
        (Finsupp.single ⟨σ, δ⟩ 1) =
      coverEvaluation f₀ K v y p (Finsupp.domLCongr (traceCoverSimplex H y p)
        (Finsupp.single ⟨σ, δ⟩ 1))
    rw [Finsupp.domLCongr_single]
    unfold coverEvaluation
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
    refine congrArg CategoryTheory.Idempotents.Karoubi.Hom.f ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v p σ) (pathHom_trans _ _).symm)
  exact LinearMap.congr_fun h z

theorem isCoverModel_traceVertex
    (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f₀ (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (hv : IsCoverModel f₀ K v) :
    IsCoverModel f₁ K (traceVertex H (ContinuousMap.id Z) K v) := by
  have hcyc (y : Y) (p : ℕ) (z : CoverSimplex f₁ y p →₀ ℂ) :
      z ∈ coverCycles f₁ y p ↔
        Finsupp.domLCongr (R := ℂ) (traceCoverSimplex H y p) z ∈ coverCycles f₀ y p := by
    cases p with
    | zero => exact ⟨fun _ => trivial, fun _ => trivial⟩
    | succ p =>
      change coverBoundary f₁ y p z = 0 ↔ coverBoundary f₀ y p _ = 0
      rw [coverBoundary_traceCoverSimplex, LinearEquiv.map_eq_zero_iff]
  refine ⟨fun y p c hc => ?_, fun y p z hz b hb => ?_⟩
  · obtain ⟨z, hz, b, e⟩ := hv.surjective y p c hc
    refine ⟨(Finsupp.domLCongr (R := ℂ) (traceCoverSimplex H y p)).symm z, ?_, b, ?_⟩
    · rw [hcyc, LinearEquiv.apply_symm_apply]
      exact hz
    · rw [coverEvaluation_traceVertex, LinearEquiv.apply_symm_apply]
      exact e
  · rw [coverEvaluation_traceVertex] at hb
    obtain ⟨w, hw⟩ := hv.injective y p _ ((hcyc y p z).mp hz) b hb
    refine ⟨(Finsupp.domLCongr (R := ℂ) (traceCoverSimplex H y (p+1))).symm w, ?_⟩
    refine (Finsupp.domLCongr (R := ℂ) (traceCoverSimplex H y p)).injective ?_
    rw [← coverBoundary_traceCoverSimplex, LinearEquiv.apply_symm_apply]
    exact hw

theorem vertexPair_traceVertex {V : Type} [TopologicalSpace V] (ι : C(V, Z))
    (B : ChainComplex (Karoubi (PathMatrix Y)) ℤ) (g : B ⟶ K)
    (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f₀ (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (w : ∀ (p : ℕ) (σ : C(Simplex p, V)),
      pathObj (f₀ (ι (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ B.X p)
    (h : VertexPair f₀ ι K v B w g) :
    VertexPair f₁ ι K (traceVertex H (ContinuousMap.id Z) K v) B (traceVertex H ι B w) g := by
  refine ⟨isVertexChain_traceVertex H (ContinuousMap.id Z) K v h.chain,
    isVertexChain_traceVertex H ι B w h.boundaryChain, h.split, fun p σ => ?_⟩
  change pathHom _ ≫ v p (ι.comp σ) = (pathHom _ ≫ w p σ) ≫ g.f p
  rw [Category.assoc, h.compatible p σ]
  rfl

theorem isNondegeneratePair_traceVertex {V : Type} [TopologicalSpace V] (ι : C(V, Z))
    (B : ChainComplex (Karoubi (PathMatrix Y)) ℤ) (g : B ⟶ K)
    (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f₀ (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (w : ∀ (p : ℕ) (σ : C(Simplex p, V)),
      pathObj (f₀ (ι (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ B.X p)
    (h : VertexPair f₀ ι K v B w g)
    (h' : VertexPair f₁ ι K (traceVertex H (ContinuousMap.id Z) K v) B (traceVertex H ι B w) g)
    (n : ℤ) (z : ∀ p : ℕ, Chains ℤ Z p) (y : ∀ p : ℕ, Chains ℤ V p)
    (hz : ∀ p : ℕ, (p : ℤ) = n-1 → boundary ℤ p (z (p+1)) = push ℤ ι p (y p)) :
    IsNondegeneratePair h' n z y hz ↔ IsNondegeneratePair h n z y hz := by
  refine (AdditiveAdjoint.relativeSymmetricNondegenerate_iff_of_boundary (pathMatrixAdjoint Y)
    (vertexStructure h n z y hz) (vertexStructure h' n z y hz) 0 ?_ ?_).symm
  · have e : averageDiagonal (f₁.comp ι) B (traceVertex H ι B w) (n-1) y =
        averageDiagonal (f₀.comp ι) B w (n-1) y :=
      averageDiagonal_traceVertex (f₀ := f₀.comp ι) (f₁ := f₁.comp ι)
        (H.comp (ContinuousMap.Homotopy.refl ι)) B w (n-1) y
    change averageDiagonal (f₁.comp ι) B (traceVertex H ι B w) (n-1) y =
      averageDiagonal (f₀.comp ι) B w (n-1) y +
        AdditiveAdjoint.pairingBoundary (pathMatrixAdjoint Y) B n 0
    rw [map_zero, add_zero]
    exact e
  · change averageDiagonal f₁ K (traceVertex H (ContinuousMap.id Z) K v) n z =
      averageDiagonal f₀ K v n z + AdditiveAdjoint.pushPairing (pathMatrixAdjoint Y) g n 0
    rw [map_zero, add_zero]
    exact averageDiagonal_traceVertex H K v n z

end Novikov

end
