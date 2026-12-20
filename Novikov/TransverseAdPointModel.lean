module
public import Novikov.TransverseAdModelComparison
public import Novikov.TransverseAdQuasiIso

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Idempotents
  HomologicalComplex Opposite OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped Simplicial Classical ZeroObject

namespace Novikov

variable {Y : Type} [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z] [Finite Z] (f : C(Z, Y))

theorem exists_eq_const_of_discrete {Z : Type} [TopologicalSpace Z] [DiscreteTopology Z] {p : ℕ}
    (σ : C(Simplex p, Z)) : ∃ x, σ = ContinuousMap.const _ x :=
  ⟨σ (FunctionSimplex.stdSimplex.vertex 0), ContinuousMap.ext fun _ =>
    PreconnectedSpace.constant inferInstance σ.continuous⟩

abbrev pointObj : Karoubi (PathMatrix Y) := ⨁ fun x : Z => pathObj (f x)

def pointComplex : ChainComplex (Karoubi (PathMatrix Y)) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj (pointObj f)

def pointVertex (p : ℕ) (σ : C(Simplex p, Z)) :
    pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ (pointComplex f).X p :=
  match p, σ with
  | Nat.zero, σ =>
    biproduct.ι (fun x : Z => pathObj (f x)) (σ (FunctionSimplex.stdSimplex.vertex 0)) ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (pointObj f)).inv
  | Nat.succ _, _ => 0

theorem isZero_pointComplex_X (i : ℤ) (hi : i ≠ 0) : IsZero ((pointComplex f).X i) :=
  HomologicalComplex.isZero_single_obj_X _ _ _ _ hi

theorem isZero_pointObj [IsEmpty Z] : IsZero (pointObj f) := by
  refine (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ fun x => ?_)
  exact isEmptyElim x

theorem isZero_pointComplex_X_of_isEmpty [IsEmpty Z] (i : ℤ) : IsZero ((pointComplex f).X i) := by
  by_cases hi : i = 0
  · subst hi
    exact (isZero_pointObj f).of_iso (HomologicalComplex.singleObjXSelf _ _ _)
  · exact isZero_pointComplex_X f i hi

theorem pointComplex_d (i j : ℤ) : (pointComplex f).d i j = 0 :=
  HomologicalComplex.single_obj_d _ _ _ _ _

theorem isVertexChain_pointVertex [DiscreteTopology Z] : IsVertexChain f (pointComplex f) (pointVertex f) := by
  refine ⟨fun p σ => ?_, fun σ => ?_⟩
  · rw [pointComplex_d, comp_zero]
    obtain ⟨x, rfl⟩ := exists_eq_const_of_discrete σ
    cases p with
    | zero =>
      rw [Fin.sum_univ_two]
      have h (i : Fin 2) : pathHom (singularEdge f (ContinuousMap.const (Simplex 1) x)
            (FunctionSimplex.stdSimplex.vertex 0)
            (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫
          pointVertex f 0 ((ContinuousMap.const (Simplex 1) x).comp (facet i)) =
          pointVertex f 0 (ContinuousMap.const (Simplex 0) x) := by
        have e : singularEdge f (ContinuousMap.const (Simplex 1) x)
            (FunctionSimplex.stdSimplex.vertex 0)
            (facet i (FunctionSimplex.stdSimplex.vertex 0)) =
            Path.Homotopic.Quotient.refl (f x) :=
          congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
        exact (congrArg (fun m => pathHom m ≫ pointVertex f 0
          (ContinuousMap.const (Simplex 0) x)) e).trans
          ((congrArg (· ≫ pointVertex f 0 (ContinuousMap.const (Simplex 0) x))
            (pathHom_refl (f x))).trans (Category.id_comp _))
      rw [h 0, h 1]
      exact ((congrArg₂ (· + ·) (one_zsmul _) (neg_one_zsmul _)).trans (add_neg_cancel _)).symm
    | succ p =>
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      have h : pointVertex f (p+1)
          ((ContinuousMap.const (Simplex (p+1+1)) x).comp (facet i)) = 0 := rfl
      rw [h, comp_zero, smul_zero]
  · rw [pointComplex_d, comp_zero]

omit [Finite Z] in
theorem coverEvaluation_eq_linearCombination (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (y : Y) (p : ℕ) (z : CoverSimplex f y p →₀ ℂ) :
    coverEvaluation f K v y p z =
      (Finsupp.linearCombination ℂ (fun a => pathHom a.2 ≫ v p a.1) z).f := by
  induction z using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    rfl
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb]
    rfl
  | single a c =>
    unfold coverEvaluation
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    rfl

def pointSimplexEquiv [DiscreteTopology Z] (y : Y) (p : ℕ) :
    CoverSimplex f y p ≃ Σ x : Z, Path.Homotopic.Quotient y (f x) where
  toFun a := ⟨a.1 (FunctionSimplex.stdSimplex.vertex 0), a.2⟩
  invFun b := ⟨ContinuousMap.const _ b.1, b.2⟩
  left_inv := by
    rintro ⟨σ, δ⟩
    obtain ⟨x, rfl⟩ := exists_eq_const_of_discrete σ
    rfl
  right_inv _ := rfl

omit [Finite Z] in
theorem coverBoundary_pointSimplex [DiscreteTopology Z] (y : Y) (p : ℕ)
    (w : (Σ x : Z, Path.Homotopic.Quotient y (f x)) →₀ ℂ) :
    coverBoundary f y p
        ((Finsupp.domLCongr (R := ℂ) (pointSimplexEquiv f y (p+1))).symm w) =
      (∑ i : Fin (p+2), (-1 : ℂ)^i.val) •
        (Finsupp.domLCongr (R := ℂ) (pointSimplexEquiv f y p)).symm w := by
  have h : (coverBoundary f y p).comp
        (Finsupp.domLCongr (R := ℂ) (pointSimplexEquiv f y (p+1))).symm.toLinearMap =
      (∑ i : Fin (p+2), (-1 : ℂ)^i.val) •
        (Finsupp.domLCongr (R := ℂ) (pointSimplexEquiv f y p)).symm.toLinearMap := by
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
    obtain ⟨x, δ⟩ := a
    change coverBoundary f y p ((Finsupp.domLCongr (R := ℂ) (pointSimplexEquiv f y (p+1))).symm
        (Finsupp.single ⟨x, δ⟩ 1)) =
      (∑ i : Fin (p+2), (-1 : ℂ)^i.val) •
        (Finsupp.domLCongr (R := ℂ) (pointSimplexEquiv f y p)).symm (Finsupp.single ⟨x, δ⟩ 1)
    rw [Finsupp.domLCongr_symm, Finsupp.domLCongr_symm, Finsupp.domLCongr_single,
      Finsupp.domLCongr_single]
    unfold coverBoundary
    rw [Finsupp.linearCombination_single, one_smul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg (fun t => (-1 : ℂ)^i.val • Finsupp.single t 1) ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    have e : singularEdge f (ContinuousMap.const (Simplex (p+1)) x)
        (FunctionSimplex.stdSimplex.vertex 0)
        (facet i (FunctionSimplex.stdSimplex.vertex 0)) =
        Path.Homotopic.Quotient.refl (f x) :=
      congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
    exact (congrArg (fun m => Path.Homotopic.Quotient.trans δ m) e).trans
      (Path.Homotopic.Quotient.trans_refl δ)
  exact LinearMap.congr_fun h w

theorem isCoverModel_pointVertex [DiscreteTopology Z] : IsCoverModel f (pointComplex f) (pointVertex f) := by
  have := Fintype.ofFinite Z
  have hzero (p : ℕ) : IsZero ((pointComplex f).X ((p : ℤ)+1)) :=
    isZero_pointComplex_X f _ (by omega)
  refine ⟨fun y p c _ => ?_, fun y p z hz b hb => ?_⟩
  · cases p with
    | zero =>
      let J := HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (pointObj f)
      let c' : pathObj y ⟶ pointObj f := c ≫ J.hom
      let a (x : Z) : Path.Homotopic.Quotient y (f x) →₀ ℂ :=
        (pathCombination y (f x)).symm (c' ≫ biproduct.π (fun x : Z => pathObj (f x)) x)
      let z : CoverSimplex f y 0 →₀ ℂ := ∑ x : Z, Finsupp.mapDomain
        (fun δ => (⟨ContinuousMap.const _ x, δ⟩ : CoverSimplex f y 0)) (a x)
      refine ⟨z, trivial, 0, ?_⟩
      have h : Finsupp.linearCombination ℂ (fun b : CoverSimplex f y 0 =>
          pathHom b.2 ≫ pointVertex f 0 b.1) z = c := by
        have h₁ (x : Z) : Finsupp.linearCombination ℂ (fun b : CoverSimplex f y 0 =>
              pathHom b.2 ≫ pointVertex f 0 b.1) (Finsupp.mapDomain
              (fun δ => (⟨ContinuousMap.const _ x, δ⟩ : CoverSimplex f y 0)) (a x)) =
            (c' ≫ biproduct.π (fun x : Z => pathObj (f x)) x) ≫
              biproduct.ι (fun x : Z => pathObj (f x)) x ≫ J.inv := by
          refine (Finsupp.linearCombination_mapDomain ℂ _ _).trans ?_
          have e : (pathCombination y (f x)) (a x) =
              c' ≫ biproduct.π (fun x : Z => pathObj (f x)) x :=
            (pathCombination y (f x)).apply_symm_apply _
          refine Eq.trans ?_ (congrArg (· ≫ biproduct.ι (fun x : Z => pathObj (f x)) x ≫ J.inv) e)
          exact (Finsupp.apply_linearCombination ℂ
            (CategoryTheory.Linear.rightComp ℂ (pathObj y)
              (biproduct.ι (fun x : Z => pathObj (f x)) x ≫ J.inv))
            (fun δ => pathHom δ) (a x)).symm
        refine (map_sum _ _ _).trans ((Finset.sum_congr rfl fun x _ => h₁ x).trans ?_)
        have h₂ : ∑ x : Z, (c' ≫ biproduct.π (fun x : Z => pathObj (f x)) x) ≫
            biproduct.ι (fun x : Z => pathObj (f x)) x ≫ J.inv = c' ≫ J.inv := by
          simp only [Category.assoc]
          rw [← Preadditive.comp_sum]
          congr 1
          conv_rhs => rw [← Category.id_comp J.inv, ← biproduct.total]
          rw [Preadditive.sum_comp]
          simp only [Category.assoc]
        exact h₂.trans ((Category.assoc _ _ _).trans
          ((congrArg (c ≫ ·) J.hom_inv_id).trans (Category.comp_id _)))
      rw [coverEvaluation_eq_linearCombination, h, zero_comp]
      exact (add_zero _).symm
    | succ p =>
      have h0 : IsZero ((pointComplex f).X ((p+1 : ℕ) : ℤ)) := isZero_pointComplex_X f _ (by omega)
      refine ⟨0, Submodule.zero_mem _, 0, ?_⟩
      rw [map_zero, h0.eq_of_tgt c 0, zero_comp]
      exact (add_zero _).symm
  · have hb' : coverEvaluation f (pointComplex f) (pointVertex f) y p z = 0 := by
      rw [hb, (hzero p).eq_of_tgt b 0, zero_comp]
      rfl
    cases p with
    | zero =>
      refine ⟨0, (map_zero _).trans ?_⟩
      symm
      have hE : Finsupp.linearCombination ℂ (fun b : CoverSimplex f y 0 =>
          pathHom b.2 ≫ pointVertex f 0 b.1) z = 0 := by
        refine Karoubi.hom_ext _ _ ?_
        exact (coverEvaluation_eq_linearCombination f _ _ y 0 z).symm.trans hb'
      let J := HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (pointObj f)
      let w := Finsupp.domLCongr (R := ℂ) (pointSimplexEquiv f y 0) z
      have hw : w = 0 := by
        ext ⟨x, δ⟩
        let j (δ : Path.Homotopic.Quotient y (f x)) : Σ x : Z, Path.Homotopic.Quotient y (f x) :=
          ⟨x, δ⟩
        have hj : Function.Injective j := fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
        have key : (Finsupp.lcomapDomain (R := ℂ) (M := ℂ) j hj).comp
              (Finsupp.domLCongr (R := ℂ) (pointSimplexEquiv f y 0)).toLinearMap =
            (pathCombination y (f x)).symm.toLinearMap.comp
              ((CategoryTheory.Linear.rightComp ℂ (pathObj y)
                  (J.hom ≫ biproduct.π (fun x : Z => pathObj (f x)) x)).comp
                (Finsupp.linearCombination ℂ (fun b : CoverSimplex f y 0 =>
                  pathHom b.2 ≫ pointVertex f 0 b.1))) := by
          refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring ?_
          obtain ⟨x', δ'⟩ := (pointSimplexEquiv f y 0).symm.surjective.exists.mp
            ⟨a, rfl⟩ |>.choose
          have ha : a = (pointSimplexEquiv f y 0).symm ((pointSimplexEquiv f y 0) a) :=
            ((pointSimplexEquiv f y 0).symm_apply_apply a).symm
          rw [ha]
          obtain ⟨x', δ'⟩ := pointSimplexEquiv f y 0 a
          change Finsupp.comapDomain j (Finsupp.domLCongr (R := ℂ) (pointSimplexEquiv f y 0)
              (Finsupp.single ((pointSimplexEquiv f y 0).symm ⟨x', δ'⟩) 1)) hj.injOn =
            (pathCombination y (f x)).symm
              (Finsupp.linearCombination ℂ (fun b : CoverSimplex f y 0 =>
                  pathHom b.2 ≫ pointVertex f 0 b.1)
                (Finsupp.single ((pointSimplexEquiv f y 0).symm ⟨x', δ'⟩) 1) ≫
                (J.hom ≫ biproduct.π (fun x : Z => pathObj (f x)) x))
          rw [Finsupp.domLCongr_single, Equiv.apply_symm_apply,
            Finsupp.linearCombination_single, one_smul]
          change _ = (pathCombination y (f x)).symm
            ((pathHom δ' ≫ biproduct.ι (fun x : Z => pathObj (f x)) x' ≫ J.inv) ≫
              J.hom ≫ biproduct.π (fun x : Z => pathObj (f x)) x)
          have e : (pathHom δ' ≫ biproduct.ι (fun x : Z => pathObj (f x)) x' ≫ J.inv) ≫
              J.hom ≫ biproduct.π (fun x : Z => pathObj (f x)) x =
              pathHom δ' ≫ biproduct.ι (fun x : Z => pathObj (f x)) x' ≫
                biproduct.π (fun x : Z => pathObj (f x)) x := by
            simp only [Category.assoc, J.inv_hom_id_assoc]
          rw [e]
          by_cases hx : x' = x
          · subst hx
            rw [biproduct.ι_π_self, Category.comp_id]
            have h₁ : (pathCombination y (f x')).symm (pathHom δ') = Finsupp.single δ' 1 :=
              pathEntry_pathHom δ'
            rw [h₁]
            exact Finsupp.comapDomain_single j δ' 1 _
          · rw [biproduct.ι_π_ne _ hx, comp_zero, map_zero]
            refine Finsupp.ext fun δ'' => ?_
            rw [Finsupp.comapDomain_apply, Finsupp.zero_apply]
            exact Finsupp.single_eq_of_ne fun h => hx (Sigma.mk.inj_iff.mp h).1.symm
        have h := LinearMap.congr_fun key z
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply] at h
        have h₀ := h.trans ((congrArg (fun m => (pathCombination y (f x)).symm
          (CategoryTheory.Linear.rightComp ℂ (pathObj y)
            (J.hom ≫ biproduct.π (fun x : Z => pathObj (f x)) x) m)) hE).trans
          ((congrArg (pathCombination y (f x)).symm (map_zero _)).trans (map_zero _)))
        exact DFunLike.congr_fun h₀ δ
      exact (Finsupp.domLCongr (R := ℂ) (pointSimplexEquiv f y 0)).map_eq_zero_iff.mp hw
    | succ p =>
      let C (p : ℕ) : (CoverSimplex f y p →₀ ℂ) ≃ₗ[ℂ]
          ((Σ x : Z, Path.Homotopic.Quotient y (f x)) →₀ ℂ) :=
        Finsupp.domLCongr (pointSimplexEquiv f y p)
      let w := C (p+1) z
      have hz' : (C (p+1)).symm w = z := (C (p+1)).symm_apply_apply z
      have hs (p : ℕ) : (∑ i : Fin (p+2), (-1 : ℂ)^i.val) = if Even p then 0 else 1 := by
        rw [Fin.sum_neg_one_pow]
        simp [Nat.even_add]
      by_cases hp : Even (p+1)
      · have hp' : ¬ Even p := Nat.even_add_one.mp hp
        have h0 : coverBoundary f y p z = 0 := hz
        rw [← hz'] at h0
        rw [coverBoundary_pointSimplex, hs, ite_eq_right hp', one_smul] at h0
        have hw : w = 0 := (C p).symm.map_eq_zero_iff.mp h0
        refine ⟨0, (map_zero _).trans ?_⟩
        rw [← hz', hw, map_zero]
      · refine ⟨(C (p+2)).symm w, ?_⟩
        rw [coverBoundary_pointSimplex, hs, ite_eq_right hp, one_smul, hz']

def pathUnitInverse (y : Y) :
    pathObj y ⟶ AdditiveAdjoint.projectiveDualObj (pathMatrixAdjoint Y) (pathObj y) where
  f := 𝟙 _
  comm := by
    change 𝟙 _ ≫ 𝟙 _ ≫ (pathMatrixAdjoint Y).adj _ _ (𝟙 _) = 𝟙 _
    rw [(pathMatrixAdjoint Y).adj_id, Category.comp_id, Category.comp_id]

theorem pathUnitPairing_inverse (y : Y) : pathUnitPairing y ≫ pathUnitInverse y = 𝟙 _ := by
  refine Karoubi.hom_ext _ _ ?_
  change 𝟙 _ ≫ 𝟙 _ = (pathMatrixAdjoint Y).adj _ _ (𝟙 _)
  rw [(pathMatrixAdjoint Y).adj_id, Category.comp_id]

theorem pathUnitInverse_pairing (y : Y) : pathUnitInverse y ≫ pathUnitPairing y = 𝟙 _ := by
  refine Karoubi.hom_ext _ _ ?_
  exact Category.comp_id _

theorem pairingTranspose_conj (y : Y) {Q : Karoubi (PathMatrix Y)} (A : pathObj y ⟶ Q) :
    AdditiveAdjoint.pairingTranspose (pathMatrixAdjoint Y)
        (AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) A ≫ pathUnitPairing y ≫ A) =
      AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) A ≫ pathUnitPairing y ≫ A := by
  refine Karoubi.hom_ext _ _ ?_
  change (pathMatrixAdjoint Y).adj _ _ ((pathMatrixAdjoint Y).adj _ _ A.f ≫ 𝟙 _ ≫ A.f) =
    (pathMatrixAdjoint Y).adj _ _ A.f ≫ 𝟙 _ ≫ A.f
  rw [(pathMatrixAdjoint Y).adj_comp, (pathMatrixAdjoint Y).adj_comp, (pathMatrixAdjoint Y).adj_id,
    (pathMatrixAdjoint Y).adj_adj, Category.assoc]

theorem isIso_pointDiagonal [Fintype Z] (c : Z → ℤ) (hc : ∀ x, c x * c x = 1) :
    IsIso (∑ x : Z, c x • (AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y)
        (biproduct.ι (fun x : Z => pathObj (f x)) x) ≫ pathUnitPairing (f x) ≫
          biproduct.ι (fun x : Z => pathObj (f x)) x)) := by
  let d := pathMatrixAdjoint Y
  let ι (x : Z) := biproduct.ι (fun x : Z => pathObj (f x)) x
  let π (x : Z) := biproduct.π (fun x : Z => pathObj (f x)) x
  let S := ∑ x : Z, c x • (AdditiveAdjoint.projectiveAdjoint d (ι x) ≫ pathUnitPairing (f x) ≫ ι x)
  let R := ∑ x : Z, c x • (π x ≫ pathUnitInverse (f x) ≫
    AdditiveAdjoint.projectiveAdjoint d (π x))
  have hadj (x x' : Z) : AdditiveAdjoint.projectiveAdjoint d (π x) ≫
      AdditiveAdjoint.projectiveAdjoint d (ι x') =
      AdditiveAdjoint.projectiveAdjoint d (ι x' ≫ π x) :=
    (AdditiveAdjoint.projectiveAdjoint_comp d _ _).symm
  have htotal : ∑ x : Z, AdditiveAdjoint.projectiveAdjoint d (π x ≫ ι x) =
      AdditiveAdjoint.projectiveAdjoint d (𝟙 (pointObj f)) := by
    refine Eq.trans ?_ (congrArg (AdditiveAdjoint.projectiveAdjoint d)
      (biproduct.total (f := fun x : Z => pathObj (f x))))
    exact (map_sum (AdditiveAdjoint.projectiveAdjointHom d (pointObj f) (pointObj f))
      (fun x => π x ≫ ι x) Finset.univ).symm
  have hSR : S ≫ R = 𝟙 _ := by
    have h (x : Z) : (c x • (AdditiveAdjoint.projectiveAdjoint d (ι x) ≫
          pathUnitPairing (f x) ≫ ι x)) ≫ R =
        AdditiveAdjoint.projectiveAdjoint d (π x ≫ ι x) := by
      rw [Preadditive.comp_sum, Finset.sum_eq_single x]
      · rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hc, one_smul]
        simp only [Category.assoc]
        rw [biproduct.ι_π_self_assoc, reassoc_of% (pathUnitPairing_inverse (f x))]
        exact (AdditiveAdjoint.projectiveAdjoint_comp d _ _).symm
      · intro x' _ hx
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
        simp only [Category.assoc]
        rw [biproduct.ι_π_ne_assoc _ (Ne.symm hx), zero_comp, comp_zero, comp_zero, smul_zero,
          smul_zero]
      · exact fun h => absurd (Finset.mem_univ x) h
    refine (Preadditive.sum_comp _ _ _).trans ((Finset.sum_congr rfl fun x _ => h x).trans
      (htotal.trans (AdditiveAdjoint.projectiveAdjoint_id d _)))
  have hRS : R ≫ S = 𝟙 _ := by
    have h (x : Z) : (c x • (π x ≫ pathUnitInverse (f x) ≫
          AdditiveAdjoint.projectiveAdjoint d (π x))) ≫ S = π x ≫ ι x := by
      rw [Preadditive.comp_sum, Finset.sum_eq_single x]
      · rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hc, one_smul]
        simp only [Category.assoc]
        rw [reassoc_of% (hadj x x), biproduct.ι_π_self, AdditiveAdjoint.projectiveAdjoint_id,
          Category.id_comp, reassoc_of% (pathUnitInverse_pairing (f x))]
      · intro x' _ hx
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
        simp only [Category.assoc]
        have e : AdditiveAdjoint.projectiveAdjoint d (ι x' ≫ π x) = 0 := by
          rw [biproduct.ι_π_ne _ hx]
          exact map_zero (AdditiveAdjoint.projectiveAdjointHom d _ _)
        rw [reassoc_of% (hadj x x'), e, zero_comp, comp_zero, comp_zero, smul_zero, smul_zero]
      · exact fun h => absurd (Finset.mem_univ x) h
    exact (Preadditive.sum_comp _ _ _).trans ((Finset.sum_congr rfl fun x _ => h x).trans
      (biproduct.total (f := fun x : Z => pathObj (f x))))
  exact ⟨⟨R, hSR, hRS⟩⟩

theorem isZero_projectiveDualObj {P : Karoubi (PathMatrix Y)} (h : IsZero P) :
    IsZero (AdditiveAdjoint.projectiveDualObj (pathMatrixAdjoint Y) P) := by
  refine (IsZero.iff_id_eq_zero _).mpr ?_
  rw [← AdditiveAdjoint.projectiveAdjoint_id (pathMatrixAdjoint Y), h.eq_of_src (𝟙 P) 0]
  exact map_zero (AdditiveAdjoint.projectiveAdjointHom (pathMatrixAdjoint Y) P P)

theorem cycleDiagonal_pointVertex_zero [DiscreteTopology Z] [Fintype Z] (z : ∀ p : ℕ, Chains ℤ Z p)
    (t : AdditiveAdjoint.GradingIndex 0) (h₁ : t.val.1 = 0) (h₂ : t.val.2 = 0) :
    IsIso (cycleDiagonal f (pointComplex f) (pointVertex f) 0 z t) ↔
      IsIso (∑ x : Z, z 0 (ContinuousMap.const _ x) •
        (AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y)
          (biproduct.ι (fun x : Z => pathObj (f x)) x) ≫ pathUnitPairing (f x) ≫
            biproduct.ι (fun x : Z => pathObj (f x)) x)) := by
  obtain ⟨⟨a, b⟩, hab⟩ := t
  obtain rfl : a = 0 := h₁
  obtain rfl : b = 0 := h₂
  let d := pathMatrixAdjoint Y
  let J := HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (pointObj f)
  let S := ∑ x : Z, z 0 (ContinuousMap.const _ x) •
    (AdditiveAdjoint.projectiveAdjoint d (biproduct.ι (fun x : Z => pathObj (f x)) x) ≫
      pathUnitPairing (f x) ≫ biproduct.ι (fun x : Z => pathObj (f x)) x)
  have hterm (x : Z) : diagonalTerm f (pointComplex f) (pointVertex f) 0 0
        (ContinuousMap.const (Simplex 0) x) =
      AdditiveAdjoint.projectiveAdjoint d J.inv ≫
        (AdditiveAdjoint.projectiveAdjoint d (biproduct.ι (fun x : Z => pathObj (f x)) x) ≫
          pathUnitPairing (f x) ≫ biproduct.ι (fun x : Z => pathObj (f x)) x) ≫ J.inv := by
    have e : singularEdge f (ContinuousMap.const (Simplex 0) x)
        (frontFace 0 0 (FunctionSimplex.stdSimplex.vertex 0))
        (backFace 0 0 (FunctionSimplex.stdSimplex.vertex 0)) =
        Path.Homotopic.Quotient.refl (f x) :=
      congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
    have h : diagonalTerm f (pointComplex f) (pointVertex f) 0 0
          (ContinuousMap.const (Simplex 0) x) =
        AdditiveAdjoint.projectiveAdjoint d
            (biproduct.ι (fun x : Z => pathObj (f x)) x ≫ J.inv) ≫
          pathUnitPairing (f x) ≫ pathHom (Path.Homotopic.Quotient.refl (f x)) ≫
            biproduct.ι (fun x : Z => pathObj (f x)) x ≫ J.inv :=
      congrArg (fun m => AdditiveAdjoint.projectiveAdjoint d
          (biproduct.ι (fun x : Z => pathObj (f x)) x ≫ J.inv) ≫ pathUnitPairing (f x) ≫
            pathHom m ≫ biproduct.ι (fun x : Z => pathObj (f x)) x ≫ J.inv) e
    rw [h, AdditiveAdjoint.projectiveAdjoint_comp, pathHom_refl]
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _))
  have hsum : Finsupp.linearCombination ℤ
        (diagonalTerm f (pointComplex f) (pointVertex f) 0 0) (z 0) =
      AdditiveAdjoint.projectiveAdjoint d J.inv ≫ S ≫ J.inv := by
    let e : Z ≃ C(Simplex 0, Z) :=
      { toFun := fun x => ContinuousMap.const _ x
        invFun := fun σ => σ (FunctionSimplex.stdSimplex.vertex 0)
        left_inv := fun _ => rfl
        right_inv := fun σ => by
          obtain ⟨x, rfl⟩ := exists_eq_const_of_discrete σ
          rfl }
    have : Fintype C(Simplex 0, Z) := Fintype.ofEquiv Z e
    refine (Finsupp.linearCombination_apply ℤ (z 0)).trans
      ((Finsupp.sum_fintype (z 0) (fun σ (a : ℤ) =>
        a • diagonalTerm f (pointComplex f) (pointVertex f) 0 0 σ) fun _ => zero_smul ℤ _).trans ?_)
    rw [← e.sum_comp, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    exact congrArg _ (hterm x)
  have h : cycleDiagonal f (pointComplex f) (pointVertex f) 0 z ⟨(0, 0), hab⟩ =
      AdditiveAdjoint.projectiveAdjoint d J.inv ≫ S ≫ J.inv := by
    have h' : cycleDiagonal f (pointComplex f) (pointVertex f) 0 z ⟨(0, 0), hab⟩ =
        AdditiveAdjoint.projectiveAdjoint d (𝟙 ((pointComplex f).X 0)) ≫
          Finsupp.linearCombination ℤ
            (diagonalTerm f (pointComplex f) (pointVertex f) 0 0) (z 0) ≫
            𝟙 ((pointComplex f).X 0) :=
      dite_eq_left (show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0 from ⟨le_rfl, le_rfl⟩)
    exact h'.trans ((congrArg (fun m => m ≫ Finsupp.linearCombination ℤ
      (diagonalTerm f (pointComplex f) (pointVertex f) 0 0) (z 0) ≫ 𝟙 ((pointComplex f).X 0))
        (AdditiveAdjoint.projectiveAdjoint_id d _)).trans
      ((Category.id_comp _).trans ((Category.comp_id _).trans hsum)))
  rw [h]
  have : IsIso (AdditiveAdjoint.projectiveAdjoint d J.inv) :=
    ⟨⟨AdditiveAdjoint.projectiveAdjoint d J.hom, by
      rw [← AdditiveAdjoint.projectiveAdjoint_comp, J.hom_inv_id,
        AdditiveAdjoint.projectiveAdjoint_id], by
      rw [← AdditiveAdjoint.projectiveAdjoint_comp, J.inv_hom_id,
        AdditiveAdjoint.projectiveAdjoint_id]⟩⟩
  exact (@isIso_comp_left_iff _ _ _ _ _ _ _ this).trans
    (@isIso_comp_right_iff _ _ _ _ _ _ J.inv (Iso.isIso_inv J))

theorem pairingTranspose_linearCombination {P : Karoubi (PathMatrix Y)} {α : Type*}
    (t : α → (AdditiveAdjoint.projectiveDualObj (pathMatrixAdjoint Y) P ⟶ P))
    (ht : ∀ a, AdditiveAdjoint.pairingTranspose (pathMatrixAdjoint Y) (t a) = t a)
    (c : α →₀ ℤ) :
    AdditiveAdjoint.pairingTranspose (pathMatrixAdjoint Y) (Finsupp.linearCombination ℤ t c) =
      Finsupp.linearCombination ℤ t c := by
  let T : (AdditiveAdjoint.projectiveDualObj (pathMatrixAdjoint Y) P ⟶ P) →+
      (AdditiveAdjoint.projectiveDualObj (pathMatrixAdjoint Y) P ⟶ P) :=
    AddMonoidHom.mk' (AdditiveAdjoint.pairingTranspose (pathMatrixAdjoint Y))
      (AdditiveAdjoint.pairingTranspose_add (pathMatrixAdjoint Y))
  change T _ = _
  rw [Finsupp.linearCombination_apply]
  refine (map_finsuppSum T _ _).trans (Finsupp.sum_congr fun a _ => ?_)
  exact (map_zsmul T _ _).trans (congrArg _ (ht a))

theorem pairingTranspose_diagonalTerm_pointVertex [DiscreteTopology Z] (σ : C(Simplex 0, Z)) :
    AdditiveAdjoint.pairingTranspose (pathMatrixAdjoint Y)
        (diagonalTerm f (pointComplex f) (pointVertex f) 0 0 σ) =
      diagonalTerm f (pointComplex f) (pointVertex f) 0 0 σ := by
  obtain ⟨x, rfl⟩ := exists_eq_const_of_discrete σ
  have e : singularEdge f (ContinuousMap.const (Simplex 0) x)
      (frontFace 0 0 (FunctionSimplex.stdSimplex.vertex 0))
      (backFace 0 0 (FunctionSimplex.stdSimplex.vertex 0)) =
      Path.Homotopic.Quotient.refl (f x) :=
    congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  have h : diagonalTerm f (pointComplex f) (pointVertex f) 0 0
        (ContinuousMap.const (Simplex 0) x) =
      AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y)
          (pointVertex f 0 (ContinuousMap.const (Simplex 0) x)) ≫
        pathUnitPairing (f x) ≫ pointVertex f 0 (ContinuousMap.const (Simplex 0) x) := by
    refine (congrArg (fun m => AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y)
        (pointVertex f 0 (ContinuousMap.const (Simplex 0) x)) ≫ pathUnitPairing (f x) ≫
          pathHom m ≫ pointVertex f 0 (ContinuousMap.const (Simplex 0) x)) e).trans
      (congrArg (fun m => AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y)
        (pointVertex f 0 (ContinuousMap.const (Simplex 0) x)) ≫ pathUnitPairing (f x) ≫ m) ?_)
    exact (congrArg (· ≫ pointVertex f 0 (ContinuousMap.const (Simplex 0) x))
      (pathHom_refl (f x))).trans (Category.id_comp _)
  exact (congrArg (AdditiveAdjoint.pairingTranspose (pathMatrixAdjoint Y)) h).trans
    ((pairingTranspose_conj (f x) _).trans h.symm)

theorem cycleDiagonal_pointVertex_eq (z : ∀ p : ℕ, Chains ℤ Z p)
    (hab : (0 : ℤ)+0 = 0) :
    cycleDiagonal f (pointComplex f) (pointVertex f) 0 z ⟨(0, 0), hab⟩ =
      Finsupp.linearCombination ℤ
        (diagonalTerm f (pointComplex f) (pointVertex f) 0 0) (z 0) := by
  have h' : cycleDiagonal f (pointComplex f) (pointVertex f) 0 z ⟨(0, 0), hab⟩ =
      AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (𝟙 ((pointComplex f).X 0)) ≫
        Finsupp.linearCombination ℤ
          (diagonalTerm f (pointComplex f) (pointVertex f) 0 0) (z 0) ≫
          𝟙 ((pointComplex f).X 0) :=
    dite_eq_left (show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0 from ⟨le_rfl, le_rfl⟩)
  exact h'.trans ((congrArg (fun m => m ≫ Finsupp.linearCombination ℤ
    (diagonalTerm f (pointComplex f) (pointVertex f) 0 0) (z 0) ≫ 𝟙 ((pointComplex f).X 0))
      (AdditiveAdjoint.projectiveAdjoint_id (pathMatrixAdjoint Y) _)).trans
    ((Category.id_comp _).trans (Category.comp_id _)))

theorem averageDiagonal_pointVertex_zero [DiscreteTopology Z] (z : ∀ p : ℕ, Chains ℤ Z p) :
    averageDiagonal f (pointComplex f) (pointVertex f) 0 z =
      cycleDiagonal f (pointComplex f) (pointVertex f) 0 z := by
  have hT : AdditiveAdjoint.gradedTranspose (pathMatrixAdjoint Y) (pointComplex f) 0
        (cycleDiagonal f (pointComplex f) (pointVertex f) 0 z) =
      cycleDiagonal f (pointComplex f) (pointVertex f) 0 z := by
    funext t
    obtain ⟨⟨a, b⟩, hab⟩ := t
    by_cases hb : b = 0
    swap
    · exact (isZero_pointComplex_X f b hb).eq_of_tgt _ _
    obtain rfl : a = 0 := by
      change a+b = 0 at hab
      omega
    subst hb
    have h1 : AdditiveAdjoint.orientationSign (0*0) = 1 := rfl
    have h2 := cycleDiagonal_pointVertex_eq f z hab
    have h3 := pairingTranspose_linearCombination _
      (pairingTranspose_diagonalTerm_pointVertex f) (z 0)
    have h4 : AdditiveAdjoint.pairingTranspose (pathMatrixAdjoint Y)
          (cycleDiagonal f (pointComplex f) (pointVertex f) 0 z ⟨(0, 0), hab⟩) =
        cycleDiagonal f (pointComplex f) (pointVertex f) 0 z ⟨(0, 0), hab⟩ :=
      (congrArg (AdditiveAdjoint.pairingTranspose (pathMatrixAdjoint Y)) h2).trans
        (h3.trans h2.symm)
    exact (congrArg (· • AdditiveAdjoint.pairingTranspose (pathMatrixAdjoint Y)
      (cycleDiagonal f (pointComplex f) (pointVertex f) 0 z ⟨(0, 0), hab⟩)) h1).trans
      ((one_smul _ _).trans h4)
  change AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y)
    (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) (pointComplex f) 0
    (cycleDiagonal f (pointComplex f) (pointVertex f) 0 z) = _
  rw [AdditiveAdjoint.averageGradedPairing_apply, hT, map_add]
  exact AdditiveAdjoint.halfPairing_double _ _ _ _ _

theorem nondegenerate_pointStructure [DiscreteTopology Z] {B : ChainComplex (Karoubi (PathMatrix Y)) ℤ}
    (hB : ∀ i, IsZero (B.X i)) (g : B ⟶ pointComplex f) (m : ℤ)
    (s : AdditiveAdjoint.RelativeSymmetricStructure (pathMatrixAdjoint Y) g m)
    (z : ∀ p : ℕ, Chains ℤ Z p)
    (hs : s.leading = averageDiagonal f (pointComplex f) (pointVertex f) m z)
    (hm : m = 0 ∨ IsEmpty Z)
    (hz : m = 0 → ∀ x, z 0 (ContinuousMap.const _ x) * z 0 (ContinuousMap.const _ x) = 1) :
    AdditiveAdjoint.relativeSymmetricNondegenerate (pathMatrixAdjoint Y) s := by
  have := Fintype.ofFinite Z
  refine ⟨?_, ?_⟩
  · have h₁ (i : ℤ) : IsZero
        ((AdditiveAdjoint.projectiveDualChain (pathMatrixAdjoint Y) (m-1) B).X i) :=
      isZero_projectiveDualObj (hB _)
    exact ⟨{ hom := s.boundaryStructure.chainMap (pathMatrixAdjoint Y)
             inv := 0
             homotopyHomInvId := Homotopy.ofEq
               (HomologicalComplex.hom_ext _ _ fun i => (h₁ i).eq_of_src _ _)
             homotopyInvHomId := Homotopy.ofEq
               (HomologicalComplex.hom_ext _ _ fun i => (hB i).eq_of_src _ _) }, rfl⟩
  have hzeroZ (h : IsEmpty Z) (i : ℤ) : IsZero ((pointComplex f).X i) :=
    isZero_pointComplex_X_of_isEmpty f i
  have hsource (i : ℤ) (hi : ¬ (m = 0 ∧ i = 0 ∧ ¬ IsEmpty Z)) :
      IsZero ((pointComplex f).X (m-i)) ∧ IsZero ((pointComplex f).X i) := by
    by_cases h : IsEmpty Z
    · exact ⟨hzeroZ h _, hzeroZ h _⟩
    have hm0 : m = 0 := hm.resolve_right h
    have hi0 : i ≠ 0 := fun hi0 => hi ⟨hm0, hi0, h⟩
    exact ⟨isZero_pointComplex_X f _ (by omega), isZero_pointComplex_X f i hi0⟩
  have hlead (i : ℤ) : IsIso (s.leading ⟨(m-i, i), by dsimp; omega⟩) := by
    by_cases hi : m = 0 ∧ i = 0 ∧ ¬ IsEmpty Z
    swap
    · obtain ⟨h₁, h₂⟩ := hsource i hi
      exact isIso_of_source_target_iso_zero _ (isZero_projectiveDualObj h₁).isoZero h₂.isoZero
    obtain ⟨hm0, hi0, -⟩ := hi
    subst hm0
    rw [hs, averageDiagonal_pointVertex_zero]
    exact (cycleDiagonal_pointVertex_zero f z _ (by change (0:ℤ)-i = 0; omega) hi0).mpr
      (isIso_pointDiagonal f _ (hz rfl))
  have hg (j : ℤ) : g.f j = 0 := (hB j).eq_of_src _ _
  have hcomp (i : ℤ) : s.relativeComponent (pathMatrixAdjoint Y) i =
      s.leading ⟨(m-i, i), by dsimp; omega⟩ ≫ homotopyCofiber.inrX g i := by
    unfold AdditiveAdjoint.RelativeSymmetricStructure.relativeComponent
    have e : AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (g.f (m-i)) = 0 := by
      rw [hg]
      exact map_zero (AdditiveAdjoint.projectiveAdjointHom (pathMatrixAdjoint Y) _ _)
    rw [e, zero_comp, smul_zero, zero_comp, zero_add]
  have hinr (i : ℤ) : IsIso (homotopyCofiber.inrX g i) := by
    refine ⟨⟨homotopyCofiber.sndX g i, homotopyCofiber.inrX_sndX g i, ?_⟩⟩
    have hr : (ComplexShape.down ℤ).Rel i (i-1) := by
      change i-1+1 = i
      omega
    refine homotopyCofiber.ext_to_X g i (i-1) hr ((hB _).eq_of_tgt _ _) ?_
    rw [Category.assoc, homotopyCofiber.inrX_sndX, Category.comp_id, Category.id_comp]
  have hiso (i : ℤ) : IsIso (s.relativeComponent (pathMatrixAdjoint Y) i) := by
    rw [hcomp]
    have h₁ := hlead i
    have h₂ := hinr i
    exact IsIso.comp_isIso' h₁ h₂
  have hzt (i : ℤ) (hi : ¬ (m = 0 ∧ i = 0 ∧ ¬ IsEmpty Z)) :
      IsZero ((homotopyCofiber g).X i) := by
    have := hinr i
    exact (hsource i hi).2.of_iso (asIso (homotopyCofiber.inrX g i)).symm
  let e : AdditiveAdjoint.projectiveDualChain (pathMatrixAdjoint Y) m (pointComplex f) ≅
      homotopyCofiber g :=
    HomologicalComplex.Hom.isoOfComponents
      (fun i => have := hiso i; asIso (s.relativeComponent (pathMatrixAdjoint Y) i))
      (fun i j (hij : j+1 = i) => by
        by_cases hj : m = 0 ∧ j = 0 ∧ ¬ IsEmpty Z
        swap
        · exact (hzt j hj).eq_of_tgt _ _
        have hi : ¬ (m = 0 ∧ i = 0 ∧ ¬ IsEmpty Z) := fun hi => by
          have h₁ := hj.2.1
          have h₂ := hi.2.1
          omega
        exact (isZero_projectiveDualObj (hsource i hi).1).eq_of_src _ _)
  exact ⟨HomotopyEquiv.ofIso e, fun _ => rfl⟩

end Novikov

end
