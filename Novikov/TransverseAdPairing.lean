module

public import Novikov.TransverseAdModel
public import Novikov.SymmetricSignature
public import Novikov.ProjectiveLSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
  OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped Simplicial

namespace Novikov

variable {Y : Type} [TopologicalSpace Y]

theorem singularEdge_comp {Z : Type} [TopologicalSpace Z] (f : C(Z, Y)) {p r : ℕ}
    (σ : C(Simplex r, Z)) (θ : C(Simplex p, Simplex r)) (a b : Simplex p) :
    singularEdge f (σ.comp θ) a b = singularEdge f σ (θ a) (θ b) := by
  refine Eq.symm ?_
  rw [singularEdge_eq_path f σ ((simplexSegment a b).map θ.continuous)]
  rfl

theorem singularEdge_symm {Z : Type} [TopologicalSpace Z] (f : C(Z, Y)) {r : ℕ}
    (σ : C(Simplex r, Z)) (a b : Simplex r) :
    (singularEdge f σ a b).symm = singularEdge f σ b a := by
  refine Eq.symm ?_
  rw [singularEdge_eq_path f σ (simplexSegment a b).symm]
  rfl

theorem pathAdjoint_pathHom_unit {y y' : Y} (γ : Path.Homotopic.Quotient y y') :
    AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (pathHom γ) ≫ pathUnitPairing y =
      pathUnitPairing y' ≫ pathHom γ.symm := by
  refine Karoubi.hom_ext _ _ ?_
  change (pathMatrixAdjoint Y).adj _ _ (pathHom γ).f ≫ 𝟙 _ = 𝟙 _ ≫ (pathHom γ.symm).f
  erw [Category.comp_id, Category.id_comp]
  funext i j
  let a : (⟨y⟩ : FundamentalGroupoid Y) ⟶ ⟨y'⟩ := γ
  have h : pathAdjointHom ⟨y⟩ ⟨y'⟩ (Finsupp.single a 1) =
      Finsupp.single (Groupoid.inv a) 1 := by
    rw [pathAdjointHom_single, star_one]
  refine h.trans ?_
  have e : Groupoid.inv a = γ.symm := by
    rw [Groupoid.inv_eq_inv]
    refine IsIso.inv_eq_of_hom_inv_id ?_
    exact γ.trans_symm
  rw [e]
  rfl

variable {Z : Type} [TopologicalSpace Z] (f : C(Z, Y))
  (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
  (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
    pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)

def alexanderTerm {N i j : ℕ} (σ : C(Simplex N, Z)) (φ : C(Simplex i, Simplex N))
    (ψ : C(Simplex j, Simplex N)) :
    AdditiveAdjoint.projectiveDualObj (pathMatrixAdjoint Y) (K.X i) ⟶ K.X j :=
  AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (v i (σ.comp φ)) ≫
    pathUnitPairing _ ≫
    pathHom (singularEdge f σ (φ (FunctionSimplex.stdSimplex.vertex 0))
      (ψ (FunctionSimplex.stdSimplex.vertex 0))) ≫
    v j (σ.comp ψ)

theorem diagonalTerm_eq (i j : ℕ) (σ : C(Simplex (i+j), Z)) :
    diagonalTerm f K v i j σ = alexanderTerm f K v σ (frontFace i j) (backFace i j) := rfl

theorem alexanderTerm_congr {N i j : ℕ} (σ : C(Simplex N, Z)) {φ φ' : C(Simplex i, Simplex N)}
    {ψ ψ' : C(Simplex j, Simplex N)} (hφ : φ = φ') (hψ : ψ = ψ') :
    alexanderTerm f K v σ φ ψ = alexanderTerm f K v σ φ' ψ' := by
  subst hφ
  subst hψ
  rfl

theorem alexanderTerm_comp {N M i j : ℕ} (σ : C(Simplex N, Z)) (θ : C(Simplex M, Simplex N))
    (φ : C(Simplex i, Simplex M)) (ψ : C(Simplex j, Simplex M)) :
    alexanderTerm f K v (σ.comp θ) φ ψ = alexanderTerm f K v σ (θ.comp φ) (θ.comp ψ) := by
  unfold alexanderTerm
  rw [singularEdge_comp]
  rfl

variable (v_boundary : ∀ (p : ℕ) (σ : C(Simplex (p+1), Z)),
    v (p+1) σ ≫ K.d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ v p (σ.comp (facet i))))

include v_boundary in
theorem adjoint_d_alexanderTerm {N i j : ℕ} (σ : C(Simplex N, Z)) (φ : C(Simplex (i+1), Simplex N))
    (ψ : C(Simplex j, Simplex N)) :
    AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (K.d (i+1 : ℕ) i) ≫
        alexanderTerm f K v σ φ ψ =
      ∑ l : Fin (i+2), (-1 : ℤ)^l.val • alexanderTerm f K v σ (φ.comp (facet l)) ψ := by
  let d := pathMatrixAdjoint Y
  unfold alexanderTerm
  rw [← Category.assoc]
  have h : AdditiveAdjoint.projectiveAdjoint d (K.d (i+1 : ℕ) i) ≫
      AdditiveAdjoint.projectiveAdjoint d (v (i+1) (σ.comp φ)) =
        AdditiveAdjoint.projectiveAdjoint d (v (i+1) (σ.comp φ) ≫ K.d (i+1 : ℕ) i) :=
    (AdditiveAdjoint.projectiveAdjoint_comp d _ _).symm
  rw [h, v_boundary]
  change AdditiveAdjoint.projectiveAdjointHom d _ _ (∑ l, _) ≫ _ = _
  rw [map_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_zsmul, Preadditive.zsmul_comp]
  refine congrArg (fun w => (-1 : ℤ)^l.val • w) ?_
  change AdditiveAdjoint.projectiveAdjoint d (_ ≫ _) ≫ _ = _
  rw [AdditiveAdjoint.projectiveAdjoint_comp, Category.assoc]
  refine congrArg (CategoryStruct.comp _) ?_
  rw [← Category.assoc, pathAdjoint_pathHom_unit, Category.assoc]
  refine congrArg (CategoryStruct.comp _) ?_
  rw [← Category.assoc]
  refine congrArg (· ≫ v j (σ.comp ψ)) ?_
  refine (pathHom_trans _ _).symm.trans (congrArg pathHom ?_)
  rw [singularEdge_comp, singularEdge_symm, singularEdge_trans]
  rfl

include v_boundary in
theorem alexanderTerm_d {N i j : ℕ} (σ : C(Simplex N, Z)) (φ : C(Simplex i, Simplex N))
    (ψ : C(Simplex (j+1), Simplex N)) :
    alexanderTerm f K v σ φ ψ ≫ K.d (j+1 : ℕ) j =
      ∑ l : Fin (j+2), (-1 : ℤ)^l.val • alexanderTerm f K v σ φ (ψ.comp (facet l)) := by
  unfold alexanderTerm
  simp only [Category.assoc]
  rw [v_boundary]
  simp only [Preadditive.comp_sum, Preadditive.comp_zsmul]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine congrArg (fun w => (-1 : ℤ)^l.val • w) ?_
  refine congrArg (CategoryStruct.comp _) (congrArg (CategoryStruct.comp _) ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v j ((σ.comp ψ).comp (facet l))) ?_)
  refine (pathHom_trans _ _).symm.trans (congrArg pathHom ?_)
  rw [singularEdge_comp, singularEdge_trans]
  rfl

include v_boundary in
theorem alexanderWhitney (a b : ℕ) (σ : C(Simplex (a+b+1), Z)) :
    AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (K.d (a+1 : ℕ) a) ≫
        alexanderTerm f K v σ (i := a+1) (j := b)
          (simplexMap fun x : Fin (a+2) => ⟨x.val, by omega⟩)
          (simplexMap fun y : Fin (b+1) => ⟨a+1+y.val, by omega⟩) +
      (-1 : ℤ)^a • (alexanderTerm f K v σ (i := a) (j := b+1)
          (simplexMap fun x : Fin (a+1) => ⟨x.val, by omega⟩)
          (simplexMap fun y : Fin (b+2) => ⟨a+y.val, by omega⟩) ≫ K.d (b+1 : ℕ) b) =
      ∑ k : Fin (a+b+2), (-1 : ℤ)^k.val •
        diagonalTerm f K v a b (σ.comp (facet k)) := by
  let F : Fin (a+1) → Fin (a+b+1) := Fin.castLE (by omega)
  let B : Fin (b+1) → Fin (a+b+1) := fun y => ⟨a+y.val, by omega⟩
  let T : Fin (a+b+2) → (AdditiveAdjoint.projectiveDualObj (pathMatrixAdjoint Y) (K.X a) ⟶
      K.X b) := fun k => alexanderTerm f K v σ (simplexMap (k.succAbove ∘ F))
        (simplexMap (k.succAbove ∘ B))
  have hR : ∀ k : Fin (a+b+2), diagonalTerm f K v a b (σ.comp (facet k)) = T k := fun k => by
    rw [diagonalTerm_eq]
    refine (alexanderTerm_comp f K v σ (facet k) _ _).trans (alexanderTerm_congr f K v σ ?_ ?_)
    · exact (simplexMap_comp F k.succAbove).symm
    · exact (simplexMap_comp B k.succAbove).symm
  simp only [hR]
  rw [adjoint_d_alexanderTerm f K v v_boundary, alexanderTerm_d f K v v_boundary,
    Fin.sum_univ_castSucc (n := a+1), Fin.sum_univ_succ (n := b+1), smul_add]
  conv_rhs => rw [← Fin.sum_congr' (fun k : Fin (a+b+2) => (-1 : ℤ)^k.val • T k)
    (show (a+1)+(b+1) = a+b+2 by omega), Fin.sum_univ_add]
  have h₁ : ∀ l : Fin (a+1), (-1 : ℤ)^l.castSucc.val • alexanderTerm f K v σ
        ((simplexMap fun x : Fin (a+2) => (⟨x.val, by omega⟩ : Fin (a+b+2))).comp
          (facet l.castSucc))
        (simplexMap fun y : Fin (b+1) => ⟨a+1+y.val, by omega⟩) =
      (-1 : ℤ)^(Fin.cast (show (a+1)+(b+1) = a+b+2 by omega) (Fin.castAdd (b+1) l)).val •
        T (Fin.cast (show (a+1)+(b+1) = a+b+2 by omega) (Fin.castAdd (b+1) l)) := fun l => by
    refine congrArg (fun w => (-1 : ℤ)^l.val • w) (alexanderTerm_congr f K v σ ?_ ?_)
    · refine (simplexMap_comp l.castSucc.succAbove
        (fun x : Fin (a+2) => (⟨x.val, by omega⟩ : Fin (a+b+2)))).symm.trans
          (congrArg simplexMap (funext fun x => Fin.ext ?_))
      simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, F, Fin.val_castSucc,
        Fin.val_cast, Fin.val_castAdd, Fin.val_castLE]
      split_ifs <;> simp_all
    · refine congrArg simplexMap (funext fun y => Fin.ext ?_)
      have := l.isLt
      simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, B, Fin.val_castSucc,
        Fin.val_cast, Fin.val_castAdd]
      rw [ite_eq_right (by omega)]
      simp only [Fin.val_succ]
      omega
  have h₂ : ∀ l : Fin (b+1), (-1 : ℤ)^a • ((-1 : ℤ)^l.succ.val • alexanderTerm f K v σ
        (simplexMap fun x : Fin (a+1) => ⟨x.val, by omega⟩)
        ((simplexMap fun y : Fin (b+2) => (⟨a+y.val, by omega⟩ : Fin (a+b+2))).comp
          (facet l.succ))) =
      (-1 : ℤ)^(Fin.cast (show (a+1)+(b+1) = a+b+2 by omega) (Fin.natAdd (a+1) l)).val •
        T (Fin.cast (show (a+1)+(b+1) = a+b+2 by omega) (Fin.natAdd (a+1) l)) := fun l => by
    have hs : (-1 : ℤ)^a * (-1 : ℤ)^l.succ.val =
        (-1 : ℤ)^(Fin.cast (show (a+1)+(b+1) = a+b+2 by omega) (Fin.natAdd (a+1) l)).val := by
      rw [← pow_add, Fin.val_succ, Fin.val_cast, Fin.val_natAdd]
      congr 1
      omega
    rw [smul_smul, hs]
    refine congrArg (fun w => _ • w) (alexanderTerm_congr f K v σ ?_ ?_)
    · refine congrArg simplexMap (funext fun x => Fin.ext ?_)
      have := x.isLt
      simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, F, Fin.val_castSucc,
        Fin.val_cast, Fin.val_natAdd, Fin.val_castLE]
      rw [ite_eq_left (by omega)]
      simp only [Fin.val_castSucc, Fin.val_castLE]
    · refine (simplexMap_comp l.succ.succAbove
        (fun y : Fin (b+2) => (⟨a+y.val, by omega⟩ : Fin (a+b+2)))).symm.trans
          (congrArg simplexMap (funext fun y => Fin.ext ?_))
      simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, B, Fin.val_castSucc,
        Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  have h₀ : (-1 : ℤ)^(Fin.last (a+1)).val • alexanderTerm f K v σ
        ((simplexMap fun x : Fin (a+2) => (⟨x.val, by omega⟩ : Fin (a+b+2))).comp
          (facet (Fin.last (a+1))))
        (simplexMap fun y : Fin (b+1) => ⟨a+1+y.val, by omega⟩) +
      (-1 : ℤ)^a • ((-1 : ℤ)^(0 : Fin (b+2)).val • alexanderTerm f K v σ
        (simplexMap fun x : Fin (a+1) => ⟨x.val, by omega⟩)
        ((simplexMap fun y : Fin (b+2) => (⟨a+y.val, by omega⟩ : Fin (a+b+2))).comp
          (facet 0))) = 0 := by
    have e : alexanderTerm f K v σ
          ((simplexMap fun x : Fin (a+2) => (⟨x.val, by omega⟩ : Fin (a+b+2))).comp
            (facet (Fin.last (a+1))))
          (simplexMap fun y : Fin (b+1) => ⟨a+1+y.val, by omega⟩) =
        alexanderTerm f K v σ (simplexMap fun x : Fin (a+1) => ⟨x.val, by omega⟩)
          ((simplexMap fun y : Fin (b+2) => (⟨a+y.val, by omega⟩ : Fin (a+b+2))).comp
            (facet 0)) := by
      refine alexanderTerm_congr f K v σ ?_ ?_
      · refine (simplexMap_comp (Fin.last (a+1)).succAbove
          (fun x : Fin (a+2) => (⟨x.val, by omega⟩ : Fin (a+b+2)))).symm.trans
            (congrArg simplexMap (funext fun x => Fin.ext ?_))
        simp only [Function.comp_apply, Fin.succAbove_last, Fin.val_castSucc]
      · refine Eq.trans ?_ (simplexMap_comp (0 : Fin (b+2)).succAbove
          (fun y : Fin (b+2) => (⟨a+y.val, by omega⟩ : Fin (a+b+2))))
        refine congrArg simplexMap (funext fun y => Fin.ext ?_)
        simp only [Function.comp_apply, Fin.succAbove_zero, Fin.val_succ]
        omega
    rw [e, Fin.val_last, Fin.val_zero, pow_zero, one_smul, pow_succ, mul_neg_one, neg_smul,
      neg_add_cancel]
  rw [← Finset.sum_congr rfl fun l _ => h₁ l, ← Finset.sum_congr rfl fun l _ => h₂ l,
    ← Finset.smul_sum]
  rw [eq_neg_of_add_eq_zero_left h₀]
  abel

def diagonalChain (i j p : ℕ) (h : i+j = p) : Chains ℤ Z p →ₗ[ℤ]
    (AdditiveAdjoint.projectiveDualObj (pathMatrixAdjoint Y) (K.X i) ⟶ K.X j) :=
  h ▸ Finsupp.linearCombination ℤ (diagonalTerm f K v i j)

theorem diagonalChain_single (i j : ℕ) (σ : C(Simplex (i+j), Z)) :
    diagonalChain f K v i j (i+j) rfl (generator σ) = diagonalTerm f K v i j σ :=
  (Finsupp.linearCombination_single ℤ 1 σ).trans (one_smul _ _)

theorem diagonalChain_alexander (i j N : ℕ) (h : i+j = N) (σ : C(Simplex N, Z))
    (φ : C(Simplex i, Simplex N)) (ψ : C(Simplex j, Simplex N))
    (hφ : ∀ x, φ x = simplexMap (fun x : Fin (i+1) => (⟨x.val, by omega⟩ : Fin (N+1))) x)
    (hψ : ∀ y, ψ y = simplexMap (fun y : Fin (j+1) => (⟨i+y.val, by omega⟩ : Fin (N+1))) y) :
    diagonalChain f K v i j N h (generator σ) = alexanderTerm f K v σ φ ψ := by
  subst h
  rw [diagonalChain_single, diagonalTerm_eq]
  exact alexanderTerm_congr f K v σ (ContinuousMap.ext fun x => (hφ x).symm)
    (ContinuousMap.ext fun y => (hψ y).symm)

include v_boundary in
theorem diagonalChain_boundary (a b : ℕ) (p : ℕ) (h : a+b = p) (h₁ : a+1+b = p+1)
    (h₂ : a+(b+1) = p+1) (z : Chains ℤ Z (p+1)) :
    AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (K.d (a+1 : ℕ) a) ≫
        diagonalChain f K v (a+1) b (p+1) h₁ z +
      (-1 : ℤ)^a • (diagonalChain f K v a (b+1) (p+1) h₂ z ≫ K.d (b+1 : ℕ) b) =
      diagonalChain f K v a b p h (boundary ℤ p z) := by
  subst h
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Preadditive.comp_add, Preadditive.add_comp, smul_add]
    rw [← hx, ← hy]
    abel
  | single σ c =>
    have e : (Finsupp.single σ c : Chains ℤ Z (a+b+1)) = c • generator σ :=
      (Finsupp.smul_single_one σ c).symm
    have key : AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (K.d (a+1 : ℕ) a) ≫
          diagonalChain f K v (a+1) b (a+b+1) h₁ (generator σ) +
        (-1 : ℤ)^a • (diagonalChain f K v a (b+1) (a+b+1) h₂ (generator σ) ≫
          K.d (b+1 : ℕ) b) =
        diagonalChain f K v a b (a+b) rfl (boundary ℤ (a+b) (generator σ)) := by
      have r : diagonalChain f K v a b (a+b) rfl (boundary ℤ (a+b) (generator σ)) =
          ∑ k : Fin (a+b+2), (-1 : ℤ)^k.val • diagonalTerm f K v a b (σ.comp (facet k)) := by
        rw [boundary_generator, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_zsmul, diagonalChain_single]
      rw [r, diagonalChain_alexander f K v (a+1) b (a+b+1) h₁ σ
          (simplexMap fun x : Fin (a+2) => ⟨x.val, by omega⟩)
          (simplexMap fun y : Fin (b+1) => ⟨a+1+y.val, by omega⟩) (fun _ => rfl) (fun _ => rfl),
        diagonalChain_alexander f K v a (b+1) (a+b+1) h₂ σ
          (simplexMap fun x : Fin (a+1) => ⟨x.val, by omega⟩)
          (simplexMap fun y : Fin (b+2) => ⟨a+y.val, by omega⟩) (fun _ => rfl) (fun _ => rfl)]
      exact alexanderWhitney f K v v_boundary a b σ
    rw [e, map_zsmul, map_zsmul, map_zsmul, map_zsmul, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, smul_comm, ← smul_add, key]

theorem cycleDiagonal_apply (n : ℤ) (z : ∀ p : ℕ, Chains ℤ Z p) (i j p : ℕ) (h : i+j = p)
    (hn : (i : ℤ) + j = n) :
    cycleDiagonal f K v n z ⟨((i : ℤ), (j : ℤ)), hn⟩ = diagonalChain f K v i j p h (z p) := by
  subst h
  unfold cycleDiagonal
  rw [dite_eq_left (show 0 ≤ (i : ℤ) ∧ 0 ≤ (j : ℤ) from ⟨by omega, by omega⟩)]
  change AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (𝟙 (K.X i)) ≫
    Finsupp.linearCombination ℤ (diagonalTerm f K v i j) (z (i+j)) ≫ 𝟙 (K.X j) = _
  rw [AdditiveAdjoint.projectiveAdjoint_id, Category.id_comp, Category.comp_id]
  rfl

theorem cycleDiagonal_neg (n : ℤ) (z : ∀ p : ℕ, Chains ℤ Z p) (q : AdditiveAdjoint.GradingIndex n)
    (h : ¬ (0 ≤ q.val.1 ∧ 0 ≤ q.val.2)) : cycleDiagonal f K v n z q = 0 :=
  dite_eq_right h

include v_boundary in
theorem pairingBoundary_cycleDiagonal
    (v_boundary_zero : ∀ σ : C(Simplex 0, Z), v 0 σ ≫ K.d 0 (-1) = 0) (n : ℤ)
    (z : ∀ p : ℕ, Chains ℤ Z p) (w : ∀ p : ℕ, Chains ℤ Z p)
    (hw : ∀ p : ℕ, (p : ℤ) = n-1 → w p = boundary ℤ p (z (p+1))) :
    AdditiveAdjoint.pairingBoundary (pathMatrixAdjoint Y) K n (cycleDiagonal f K v n z) =
      cycleDiagonal f K v (n-1) w := by
  let d := pathMatrixAdjoint Y
  funext q
  obtain ⟨⟨a, b⟩, hq⟩ := q
  change a + b = n-1 at hq
  change AdditiveAdjoint.projectiveAdjoint d (K.d (a+1) a) ≫
      cycleDiagonal f K v n z ⟨(a+1, b), by dsimp; omega⟩ +
    AdditiveAdjoint.orientationSign a •
      (cycleDiagonal f K v n z ⟨(a, b+1), by dsimp; omega⟩ ≫ K.d (b+1) b) = _
  have zeroAdj : ∀ {P Q : Karoubi (PathMatrix Y)},
      AdditiveAdjoint.projectiveAdjoint d (0 : P ⟶ Q) = 0 := fun {P Q} =>
    map_zero (AdditiveAdjoint.projectiveAdjointHom d P Q)
  have kill₁ : ∀ (b' : ℕ) (hn : (0 : ℤ) + b' = n),
      AdditiveAdjoint.projectiveAdjoint d (K.d 0 (-1)) ≫
        cycleDiagonal f K v n z ⟨((0 : ℤ), (b' : ℤ)), hn⟩ = 0 := fun b' hn => by
    have e₀ := cycleDiagonal_apply f K v n z 0 b' (0+b') rfl hn
    refine (congrArg (CategoryStruct.comp _) e₀).trans ?_
    generalize z (0+b') = c
    change AdditiveAdjoint.projectiveAdjoint d (K.d 0 (-1)) ≫
      Finsupp.linearCombination ℤ (diagonalTerm f K v 0 b') c = 0
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero, comp_zero]
    | add x y hx hy => rw [map_add, Preadditive.comp_add, hx, hy, add_zero]
    | single σ c =>
      rw [Finsupp.linearCombination_single, Preadditive.comp_zsmul]
      have h : AdditiveAdjoint.projectiveAdjoint d (K.d 0 (-1)) ≫
          diagonalTerm f K v 0 b' σ = 0 := by
        unfold diagonalTerm
        rw [← Category.assoc]
        have e : AdditiveAdjoint.projectiveAdjoint d (K.d 0 (-1)) ≫
            AdditiveAdjoint.projectiveAdjoint d (v 0 (σ.comp (frontFace 0 b'))) =
              AdditiveAdjoint.projectiveAdjoint d
                (v 0 (σ.comp (frontFace 0 b')) ≫ K.d 0 (-1)) :=
          (AdditiveAdjoint.projectiveAdjoint_comp d _ _).symm
        erw [e, v_boundary_zero, zeroAdj, zero_comp]
      rw [h, smul_zero]
  have kill₂ : ∀ (a' : ℕ) (hn : (a' : ℤ) + 0 = n),
      cycleDiagonal f K v n z ⟨((a' : ℤ), (0 : ℤ)), hn⟩ ≫ K.d 0 (-1) = 0 := fun a' hn => by
    have e₀ := cycleDiagonal_apply f K v n z a' 0 (a'+0) rfl hn
    refine (congrArg (· ≫ K.d 0 (-1)) e₀).trans ?_
    generalize z (a'+0) = c
    change Finsupp.linearCombination ℤ (diagonalTerm f K v a' 0) c ≫ K.d 0 (-1) = 0
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero, zero_comp]
    | add x y hx hy => rw [map_add, Preadditive.add_comp, hx, hy, add_zero]
    | single σ c =>
      rw [Finsupp.linearCombination_single, Preadditive.zsmul_comp]
      have h : diagonalTerm f K v a' 0 σ ≫ K.d 0 (-1) = 0 := by
        unfold diagonalTerm
        simp only [Category.assoc]
        have e : v ((0 : ℕ)) (σ.comp (backFace a' 0)) ≫ K.d 0 (-1) = 0 := v_boundary_zero _
        erw [e, comp_zero, comp_zero, comp_zero]
      rw [h, smul_zero]
  by_cases hab : 0 ≤ a ∧ 0 ≤ b
  · obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le hab.1
    obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hab.2
    have e₁ : cycleDiagonal f K v n z ⟨((a' : ℤ)+1, (b' : ℤ)), by dsimp; omega⟩ =
        diagonalChain f K v (a'+1) b' (a'+b'+1) (by omega) (z (a'+b'+1)) :=
      cycleDiagonal_apply f K v n z (a'+1) b' (a'+b'+1) (by omega) (by omega)
    have e₂ : cycleDiagonal f K v n z ⟨((a' : ℤ), (b' : ℤ)+1), by dsimp; omega⟩ =
        diagonalChain f K v a' (b'+1) (a'+b'+1) (by omega) (z (a'+b'+1)) :=
      cycleDiagonal_apply f K v n z a' (b'+1) (a'+b'+1) (by omega) (by omega)
    have e₃ : cycleDiagonal f K v (n-1) w ⟨((a' : ℤ), (b' : ℤ)), hq⟩ =
        diagonalChain f K v a' b' (a'+b') rfl (w (a'+b')) :=
      cycleDiagonal_apply f K v (n-1) w a' b' (a'+b') rfl hq
    have s : AdditiveAdjoint.orientationSign (a' : ℤ) = (-1 : ℤ)^a' := by
      unfold AdditiveAdjoint.orientationSign
      rw [neg_one_pow_eq_ite]
      simp only [Int.even_coe_nat]
    rw [e₁, e₂, e₃, s, hw (a'+b') (by omega)]
    exact diagonalChain_boundary f K v v_boundary a' b' (a'+b') rfl (by omega) (by omega) _
  · rw [cycleDiagonal_neg f K v (n-1) w ⟨(a, b), hq⟩ hab]
    have t₁ : AdditiveAdjoint.projectiveAdjoint d (K.d (a+1) a) ≫
        cycleDiagonal f K v n z ⟨(a+1, b), by dsimp; omega⟩ = 0 := by
      by_cases h : 0 ≤ a+1 ∧ 0 ≤ b
      · have ha : a = -1 := by omega
        subst ha
        obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le h.2
        exact kill₁ b' (show (0 : ℤ) + (b' : ℤ) = n by omega)
      · rw [cycleDiagonal_neg f K v n z ⟨(a+1, b), _⟩ h, comp_zero]
    have t₂ : cycleDiagonal f K v n z ⟨(a, b+1), by dsimp; omega⟩ ≫ K.d (b+1) b = 0 := by
      by_cases h : 0 ≤ a ∧ 0 ≤ b+1
      · have hb : b = -1 := by omega
        subst hb
        obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le h.1
        exact kill₂ a' (show (a' : ℤ) + 0 = n by omega)
      · rw [cycleDiagonal_neg f K v n z ⟨(a, b+1), _⟩ h, zero_comp]
    rw [t₁, t₂, smul_zero, add_zero]

theorem cycleDiagonal_add (n : ℤ) (z w : ∀ p : ℕ, Chains ℤ Z p) :
    cycleDiagonal f K v n (z + w) = cycleDiagonal f K v n z + cycleDiagonal f K v n w := by
  funext q
  change _ = cycleDiagonal f K v n z q + cycleDiagonal f K v n w q
  unfold cycleDiagonal
  split
  · rw [Pi.add_apply, map_add, Preadditive.add_comp, Preadditive.comp_add]
  · rw [add_zero]

def cycleDiagonalHom (n : ℤ) : (∀ p : ℕ, Chains ℤ Z p) →+
    AdditiveAdjoint.GradedPairing (pathMatrixAdjoint Y) K n :=
  AddMonoidHom.mk' (cycleDiagonal f K v n) (cycleDiagonal_add f K v n)

theorem pushPairing_cycleDiagonal {W : Type} [TopologicalSpace W] (ι : C(W, Z)) (f' : C(W, Y))
    (hf : f' = f.comp ι) (L : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (w : ∀ (p : ℕ) (σ : C(Simplex p, W)),
      pathObj (f' (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ L.X p)
    (g : L ⟶ K)
    (hv : ∀ p σ, v p (ι.comp σ) = eqToHom (by rw [hf]; rfl) ≫ w p σ ≫ g.f p) (n : ℤ)
    (z : ∀ p : ℕ, Chains ℤ W p) :
    AdditiveAdjoint.pushPairing (pathMatrixAdjoint Y) g n (cycleDiagonal f' L w n z) =
      cycleDiagonal f K v n (fun p => push ℤ ι p (z p)) := by
  subst hf
  let d := pathMatrixAdjoint Y
  funext q
  obtain ⟨⟨a, b⟩, hq⟩ := q
  change a + b = n at hq
  change AdditiveAdjoint.projectiveAdjoint d (g.f a) ≫
    cycleDiagonal (f.comp ι) L w n z ⟨(a, b), hq⟩ ≫ g.f b = _
  by_cases hab : 0 ≤ a ∧ 0 ≤ b
  swap
  · rw [cycleDiagonal_neg _ L w n z ⟨(a, b), hq⟩ hab,
      cycleDiagonal_neg f K v n _ ⟨(a, b), hq⟩ hab, zero_comp, comp_zero]
  obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le hab.1
  obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hab.2
  rw [cycleDiagonal_apply _ L w n z a' b' (a'+b') rfl hq,
    cycleDiagonal_apply f K v n _ a' b' (a'+b') rfl hq]
  change AdditiveAdjoint.projectiveAdjoint d (g.f a') ≫
      Finsupp.linearCombination ℤ (diagonalTerm (f.comp ι) L w a' b') (z (a'+b')) ≫ g.f b' =
    Finsupp.linearCombination ℤ (diagonalTerm f K v a' b') (push ℤ ι (a'+b') (z (a'+b')))
  generalize z (a'+b') = c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Preadditive.add_comp, Preadditive.comp_add]
    rw [hx, hy]
  | single σ c =>
    have e : (Finsupp.single σ c : Chains ℤ W (a'+b')) = c • generator σ :=
      (Finsupp.smul_single_one σ c).symm
    rw [e, map_zsmul, map_zsmul, push_generator, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, map_zsmul]
    refine congrArg (fun t => c • t) ?_
    have l : ∀ {Z' : Type} [TopologicalSpace Z'] (h : C(Z', Y))
        (M : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
        (u : ∀ (p : ℕ) (σ : C(Simplex p, Z')),
          pathObj (h (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ M.X p)
        (τ : C(Simplex (a'+b'), Z')),
        Finsupp.linearCombination ℤ (diagonalTerm h M u a' b') (generator τ) =
          diagonalTerm h M u a' b' τ := fun h M u τ =>
      (Finsupp.linearCombination_single ℤ 1 τ).trans (one_smul _ _)
    rw [l, l]
    have e₁ : v a' ((ι.comp σ).comp (frontFace a' b')) =
        w a' (σ.comp (frontFace a' b')) ≫ g.f a' := by
      refine (hv a' (σ.comp (frontFace a' b'))).trans ?_
      exact Category.id_comp _
    have e₂ : v b' ((ι.comp σ).comp (backFace a' b')) =
        w b' (σ.comp (backFace a' b')) ≫ g.f b' := by
      refine (hv b' (σ.comp (backFace a' b'))).trans ?_
      exact Category.id_comp _
    unfold diagonalTerm
    rw [e₁, e₂, AdditiveAdjoint.projectiveAdjoint_comp]
    simp only [Category.assoc]
    rfl

section Relative

variable {C : Type*} [Category* C] [Preadditive C] (d : AdditiveAdjoint C)

theorem pushPairing_injective {X X' : AdditiveAdjoint.ProjectiveChain (C := C)} (g : X ⟶ X')
    (hg : ∀ i, IsSplitMono (g.f i)) (n : ℤ) :
    Function.Injective (AdditiveAdjoint.pushPairing d g n) := by
  intro p p' h
  funext q
  have e := congrFun h q
  change AdditiveAdjoint.projectiveAdjoint d (g.f q.val.1) ≫ p q ≫ g.f q.val.2 =
    AdditiveAdjoint.projectiveAdjoint d (g.f q.val.1) ≫ p' q ≫ g.f q.val.2 at e
  have := hg q.val.1
  have := hg q.val.2
  have : Epi (AdditiveAdjoint.projectiveAdjoint d (g.f q.val.1)) := by
    refine (IsSplitEpi.mk' ⟨AdditiveAdjoint.projectiveAdjoint d (retraction (g.f q.val.1)),
      ?_⟩).epi
    rw [← AdditiveAdjoint.projectiveAdjoint_comp, IsSplitMono.id,
      AdditiveAdjoint.projectiveAdjoint_id]
  exact (cancel_mono (g.f q.val.2)).mp ((cancel_epi _).mp e)

def relativeOfSymmetric {X X' : AdditiveAdjoint.ProjectiveChain (C := C)} (g : X ⟶ X')
    (hg : ∀ i, IsSplitMono (g.f i)) (n : ℤ)
    (ψ : AdditiveAdjoint.GradedPairing d X (n-1)) (φ : AdditiveAdjoint.GradedPairing d X' n)
    (hψ : AdditiveAdjoint.gradedTranspose d X (n-1) ψ = ψ)
    (hφ : AdditiveAdjoint.gradedTranspose d X' n φ = φ)
    (h : AdditiveAdjoint.pairingBoundary d X' n φ = AdditiveAdjoint.pushPairing d g (n-1) ψ) :
    AdditiveAdjoint.RelativeSymmetricStructure d g n where
  boundaryStructure :=
    { leading := ψ
      higher := fun _ => 0
      leadingCycle := by
        refine pushPairing_injective d g hg (n-1-1) ?_
        rw [map_zero, ← AdditiveAdjoint.pushPairing_boundary, ← h,
          AdditiveAdjoint.pairingBoundary_sq]
      firstBoundary := fun q => by
        rw [map_zero, hψ, sub_self]
        rfl
      higherBoundary := fun s q => by
        simp only [map_zero, Pi.zero_apply, smul_zero, add_zero] }
  leading := φ
  higher := fun _ => 0
  leadingBoundary := h
  firstBoundary := fun q => by
    rw [map_zero, hφ, sub_self, neg_zero]
    exact ((add_zero _).trans (congrFun (map_zero (AdditiveAdjoint.pushPairing d g _)) _)).symm
  higherBoundary := fun s q => by
    simp only [map_zero, Pi.zero_apply, smul_zero, add_zero, neg_zero]

theorem quasiOfRelative_relativeOfSymmetric {X X' : AdditiveAdjoint.ProjectiveChain (C := C)}
    (g : X ⟶ X') (hg : ∀ i, IsSplitMono (g.f i)) (n : ℤ)
    (ψ : AdditiveAdjoint.GradedPairing d X (n-1)) (φ : AdditiveAdjoint.GradedPairing d X' n) hψ hφ h :
    AdditiveAdjoint.quasiOfRelative d (relativeOfSymmetric d g hg n ψ φ hψ hφ h) = (φ, 0) := by
  refine Prod.ext rfl (funext fun s => ?_)
  exact smul_zero _

theorem quasiOfSymmetric_relativeOfSymmetric {X X' : AdditiveAdjoint.ProjectiveChain (C := C)}
    (g : X ⟶ X') (hg : ∀ i, IsSplitMono (g.f i)) (n : ℤ)
    (ψ : AdditiveAdjoint.GradedPairing d X (n-1)) (φ : AdditiveAdjoint.GradedPairing d X' n) hψ hφ h :
    AdditiveAdjoint.quasiOfSymmetric d
      (relativeOfSymmetric d g hg n ψ φ hψ hφ h).boundaryStructure = (ψ, 0) :=
  rfl

end Relative

end Novikov
