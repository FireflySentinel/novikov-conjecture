module

public import Novikov.CollaredSymmetricSignature
public import Novikov.TransverseAdTransfer
public import Novikov.InducedSpectrum
public import Novikov.BorelSlantAugmentation
public import Novikov.TransverseAdCoverMap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
  OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped Classical Simplicial TensorProduct

namespace Novikov

section PathArrow

variable {G : Type} [Group G] {Y : Type} [TopologicalSpace Y]
  (ψ : C(RealizationModel (groupNerve G), Y))

def classifyingPathProjection : C(UniversalGroupSpace G, Y) := ψ.comp (universalProjectionMap G)

theorem classifyingPathProjection_smul (g : G) (e : UniversalGroupSpace G) :
    classifyingPathProjection ψ (g • e) = classifyingPathProjection ψ e :=
  congrArg ψ (universalGroupProjection_smul g e)

def coverArrow (a b : UniversalGroupSpace G) {u v : Y}
    (hu : classifyingPathProjection ψ a = u) (hv : classifyingPathProjection ψ b = v) :
    Path.Homotopic.Quotient u v :=
  Path.Homotopic.Quotient.mk
    (((PathConnectedSpace.somePath a b).map (classifyingPathProjection ψ).continuous).cast
      hu.symm hv.symm)

theorem coverArrow_eq {a b : UniversalGroupSpace G} {u v : Y}
    (hu : classifyingPathProjection ψ a = u) (hv : classifyingPathProjection ψ b = v)
    (γ : Path a b) (δ : Path u v) (h : ∀ t, δ t = classifyingPathProjection ψ (γ t)) :
    coverArrow ψ a b hu hv = Path.Homotopic.Quotient.mk δ := by
  subst hu hv
  have e : δ = γ.map (classifyingPathProjection ψ).continuous := Path.ext (funext h)
  subst e
  exact Quotient.sound ((SimplyConnectedSpace.paths_homotopic
    (PathConnectedSpace.somePath a b) γ).map (classifyingPathProjection ψ))

theorem coverArrow_trans {a b c : UniversalGroupSpace G} {u v w : Y}
    (hu : classifyingPathProjection ψ a = u) (hv : classifyingPathProjection ψ b = v)
    (hw : classifyingPathProjection ψ c = w) :
    (coverArrow ψ a b hu hv).trans (coverArrow ψ b c hv hw) = coverArrow ψ a c hu hw := by
  subst hu hv hw
  let α := PathConnectedSpace.somePath a b
  let β := PathConnectedSpace.somePath b c
  rw [coverArrow_eq ψ rfl rfl α (α.map (classifyingPathProjection ψ).continuous) (fun _ => rfl),
    coverArrow_eq ψ rfl rfl β (β.map (classifyingPathProjection ψ).continuous) (fun _ => rfl),
    coverArrow_eq ψ rfl rfl (α.trans β) ((α.trans β).map (classifyingPathProjection ψ).continuous)
      (fun _ => rfl), Path.map_trans]
  rfl

theorem coverArrow_self (a : UniversalGroupSpace G) {u : Y}
    (hu hu' : classifyingPathProjection ψ a = u) :
    coverArrow ψ a a hu hu' = Path.Homotopic.Quotient.refl u :=
  coverArrow_eq ψ hu hu' (Path.refl a) (Path.refl u) (fun _ => hu.symm)

theorem coverArrow_symm {a b : UniversalGroupSpace G} {u v : Y}
    (hu : classifyingPathProjection ψ a = u) (hv : classifyingPathProjection ψ b = v) :
    (coverArrow ψ a b hu hv).symm = coverArrow ψ b a hv hu := by
  subst hu hv
  let α := PathConnectedSpace.somePath a b
  rw [coverArrow_eq ψ rfl rfl α (α.map (classifyingPathProjection ψ).continuous) (fun _ => rfl),
    coverArrow_eq ψ rfl rfl α.symm (α.map (classifyingPathProjection ψ).continuous).symm
      (fun _ => rfl)]
  rfl

theorem coverArrow_smul (g : G) (a b : UniversalGroupSpace G) {u v : Y}
    (hu : classifyingPathProjection ψ (g • a) = u)
    (hv : classifyingPathProjection ψ (g • b) = v) :
    coverArrow ψ (g • a) (g • b) hu hv =
      coverArrow ψ a b ((classifyingPathProjection_smul ψ g a).symm.trans hu)
        ((classifyingPathProjection_smul ψ g b).symm.trans hv) := by
  have ha := (classifyingPathProjection_smul ψ g a).symm.trans hu
  have hb := (classifyingPathProjection_smul ψ g b).symm.trans hv
  subst ha hb
  let α := PathConnectedSpace.somePath a b
  rw [coverArrow_eq ψ rfl rfl α (α.map (classifyingPathProjection ψ).continuous) (fun _ => rfl)]
  exact coverArrow_eq ψ hu hv (α.map (continuous_const_smul g))
    (α.map (classifyingPathProjection ψ).continuous)
    (fun t => (classifyingPathProjection_smul ψ g (α t)).symm)

abbrev coverBasepoint : Y := classifyingPathProjection ψ (universalBaseVertex G)

def coverLoop (g : G) : Path.Homotopic.Quotient (coverBasepoint ψ) (coverBasepoint ψ) :=
  coverArrow ψ (universalBaseVertex G) (g⁻¹ • universalBaseVertex G) rfl
    (classifyingPathProjection_smul ψ g⁻¹ _)

theorem coverArrow_congr {a b a' b' : UniversalGroupSpace G} {u v : Y} (ea : a = a') (eb : b = b')
    (hu : classifyingPathProjection ψ a = u) (hv : classifyingPathProjection ψ b = v) :
    coverArrow ψ a b hu hv = coverArrow ψ a' b' (ea ▸ hu) (eb ▸ hv) := by
  subst ea eb
  rfl

theorem coverLoop_one : coverLoop ψ (1 : G) = Path.Homotopic.Quotient.refl (coverBasepoint ψ) := by
  have e : ((1 : G)⁻¹ • universalBaseVertex G) = universalBaseVertex G := by
    rw [inv_one, one_smul]
  exact (coverArrow_congr ψ rfl e _ _).trans (coverArrow_self ψ _ _ _)

theorem coverLoop_mul (g h : G) :
    coverLoop ψ (h * g) = (coverLoop ψ g).trans (coverLoop ψ h) := by
  have e : ((h * g)⁻¹ • universalBaseVertex G) = g⁻¹ • h⁻¹ • universalBaseVertex G := by
    rw [mul_inv_rev, mul_smul]
  have p : classifyingPathProjection ψ (g⁻¹ • h⁻¹ • universalBaseVertex G) = coverBasepoint ψ :=
    (classifyingPathProjection_smul ψ _ _).trans (classifyingPathProjection_smul ψ _ _)
  have s : coverArrow ψ (g⁻¹ • universalBaseVertex G) (g⁻¹ • h⁻¹ • universalBaseVertex G)
      (classifyingPathProjection_smul ψ g⁻¹ _) p = coverLoop ψ h :=
    coverArrow_smul ψ g⁻¹ _ _ _ _
  rw [← s]
  refine (coverArrow_congr ψ rfl e _ _).trans ?_
  exact (coverArrow_trans ψ rfl (classifyingPathProjection_smul ψ g⁻¹ _) p).symm

theorem coverLoop_symm (g : G) : (coverLoop ψ g).symm = coverLoop ψ g⁻¹ := by
  have e : universalBaseVertex G = g⁻¹ • g⁻¹⁻¹ • universalBaseVertex G := by
    rw [inv_inv, inv_smul_smul]
  have p : classifyingPathProjection ψ (g⁻¹ • g⁻¹⁻¹ • universalBaseVertex G) = coverBasepoint ψ :=
    (classifyingPathProjection_smul ψ _ _).trans (classifyingPathProjection_smul ψ _ _)
  refine (coverArrow_symm ψ _ _).trans ?_
  refine (coverArrow_congr ψ rfl e _ _).trans ?_
  exact coverArrow_smul ψ g⁻¹ _ _ (classifyingPathProjection_smul ψ g⁻¹ _) p

end PathArrow

section PathFunctor

variable {G : Type} [Group G] {Y : Type} [TopologicalSpace Y]
  (ψ : C(RealizationModel (groupNerve G), Y))

def coverLoopArrow (g : G) :
    (FundamentalGroupoid.mk (coverBasepoint ψ)) ⟶ FundamentalGroupoid.mk (coverBasepoint ψ) :=
  coverLoop ψ g

def coverGroupRingPath : coverGroupRing G →+
    (CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk (coverBasepoint ψ)) ⟶
      CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk (coverBasepoint ψ))) :=
  AddMonoidHom.mk' (fun a => a.coeff.sum fun g c => Finsupp.single (coverLoopArrow ψ g) (c : ℂ))
    fun a b => by
      rw [MonoidAlgebra.coeff_add]
      exact Finsupp.sum_add_index' (fun g => by rw [Rat.cast_zero]; exact Finsupp.single_zero _)
        fun g c c' => by rw [Rat.cast_add]; exact Finsupp.single_add _ _ _

theorem coverGroupRingPath_single (g : G) (c : ℚ) :
    coverGroupRingPath ψ (MonoidAlgebra.single g c) =
      Finsupp.single (coverLoopArrow ψ g) (c : ℂ) := by
  change ((MonoidAlgebra.single g c).coeff.sum fun g c =>
    Finsupp.single (coverLoopArrow ψ g) (c : ℂ)) = _
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by rw [Rat.cast_zero]; exact Finsupp.single_zero _)

theorem coverGroupRingPath_one : coverGroupRingPath ψ (1 : coverGroupRing G) = 𝟙 _ := by
  rw [MonoidAlgebra.one_def, coverGroupRingPath_single, Rat.cast_one]
  exact congrArg (fun a : (FundamentalGroupoid.mk (coverBasepoint ψ)) ⟶
    FundamentalGroupoid.mk (coverBasepoint ψ) => Finsupp.single a (1 : ℂ)) (coverLoop_one ψ)

theorem coverGroupRingPath_mul (a b : coverGroupRing G) :
    coverGroupRingPath ψ (b * a) = coverGroupRingPath ψ a ≫ coverGroupRingPath ψ b := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, map_zero, zero_comp]
  | add a a' h h' => rw [mul_add, map_add, map_add, add_comp, h, h']
  | single g c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, map_zero, comp_zero]
    | add b b' h h' => rw [add_mul, map_add, map_add, comp_add, h, h']
    | single h d =>
      rw [MonoidAlgebra.single_mul_single, coverGroupRingPath_single,
        coverGroupRingPath_single, coverGroupRingPath_single]
      refine Eq.trans ?_ (CategoryTheory.Free.single_comp_single ℂ (FundamentalGroupoid Y)
        (coverLoopArrow ψ g) (coverLoopArrow ψ h) (c : ℂ) (d : ℂ)).symm
      rw [Rat.cast_mul, mul_comm]
      exact congrArg (fun a : (FundamentalGroupoid.mk (coverBasepoint ψ)) ⟶
        FundamentalGroupoid.mk (coverBasepoint ψ) => Finsupp.single a ((c : ℂ) * d))
        (coverLoop_mul ψ g h)

def coverPathFunctor : SingleObj (coverGroupRing G) ⥤ PathLinear Y where
  obj _ := CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk (coverBasepoint ψ))
  map a := coverGroupRingPath ψ a
  map_id _ := coverGroupRingPath_one ψ
  map_comp a b := coverGroupRingPath_mul ψ a b

instance coverPathFunctor_additive : (coverPathFunctor ψ).Additive where
  map_add {_ _ a b} := map_add (coverGroupRingPath ψ) a b

theorem coverPathFunctor_adj {X Z : SingleObj (coverGroupRing G)} (a : X ⟶ Z) :
    (coverPathFunctor ψ).map ((singleObjAdjointData (coverGroupRing G)).adj X Z a) =
      (pathLinearAdjoint Y).adj _ _ ((coverPathFunctor ψ).map a) := by
  let x : FundamentalGroupoid Y := FundamentalGroupoid.mk (coverBasepoint ψ)
  change coverGroupRingPath ψ (star (show coverGroupRing G from a)) =
    pathAdjointHom x x (coverGroupRingPath ψ (show coverGroupRing G from a))
  generalize (show coverGroupRing G from a) = b
  induction b using MonoidAlgebra.induction_linear with
  | zero => rw [star_zero, map_zero]; exact (map_zero (pathAdjointHom x x)).symm
  | add b b' h h' =>
    rw [star_add, map_add, map_add, h, h']
    exact (map_add (pathAdjointHom x x) _ _).symm
  | single g c =>
    rw [realCoefficientGroupStar_single, coverGroupRingPath_single, coverGroupRingPath_single]
    refine Eq.trans ?_ (pathAdjointHom_single (x := x) (x' := x) (coverLoopArrow ψ g) (c : ℂ)).symm
    rw [star_ratCast]
    refine congrArg (fun a : x ⟶ x => Finsupp.single a (c : ℂ)) ?_
    exact (coverLoop_symm ψ g).symm

end PathFunctor

section Transport

variable {G : Type} [Group G] {Y : Type} [TopologicalSpace Y]
  (ψ : C(RealizationModel (groupNerve G), Y))

abbrev coverPathCompleted : Karoubi (CoverMatrixCategory G) ⥤ Karoubi (PathMatrix Y) :=
  completedProjectiveFunctor (coverPathFunctor ψ)

abbrev coverPathChain (K : ChainComplex (Karoubi (CoverMatrixCategory G)) ℤ) :
    ChainComplex (Karoubi (PathMatrix Y)) ℤ :=
  (projectiveChainMapFunctor (coverPathFunctor ψ)).obj K

def coverPathUnit : pathObj (coverBasepoint ψ) ⟶
    (coverPathCompleted ψ).obj (coverMatrixUnit G) where
  f := 𝟙 ((Mat_.embedding (PathLinear Y)).obj
    (CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk (coverBasepoint ψ))))
  comm := by
    change 𝟙 _ ≫ 𝟙 _ ≫ (coverPathFunctor ψ).mapMat_.map (𝟙 (coverMatrixUnitFree G)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id]
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 ((Mat_.embedding (PathLinear Y)).obj
      (CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk (coverBasepoint ψ)))) = 𝟙 _
    rw [Category.id_comp, Category.id_comp]

theorem coverPathUnit_action (g : G) :
    coverPathUnit ψ ≫ (coverPathCompleted ψ).map (coverMatrixUnitAction g) =
      pathHom (coverLoop ψ g⁻¹) ≫ coverPathUnit ψ := by
  refine Karoubi.hom_ext _ _ ?_
  let M := (Mat_.embedding (PathLinear Y)).obj
    (CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk (coverBasepoint ψ)))
  let a : M ⟶ M := (coverPathFunctor ψ).mapMat_.map (coverMatrixUnitAction g).f
  let b : M ⟶ M := (pathHom (coverLoop ψ g⁻¹)).f
  have e : a = b := by
    refine Mat_.hom_ext _ _ fun i j => ?_
    change coverGroupRingPath ψ (MonoidAlgebra.single g⁻¹ (1 : ℚ)) =
      Finsupp.single (coverLoopArrow ψ g⁻¹) (1 : ℂ)
    rw [coverGroupRingPath_single, Rat.cast_one]
  change 𝟙 M ≫ a = b ≫ 𝟙 M
  rw [Category.id_comp, Category.comp_id, e]

theorem coverMapProjectivePairing_f {X Z : Karoubi (CoverMatrixCategory G)}
    (p : AdditiveAdjoint.projectiveDualObj (coverAdjoint G) X ⟶ Z) :
    (mapProjectivePairing (coverPathFunctor ψ) (singleObjAdjointData (coverGroupRing G))
      (pathLinearAdjoint Y) (coverPathFunctor_adj ψ) p).f =
      (coverPathFunctor ψ).mapMat_.map p.f := by
  have h : (projectiveDualMapIso (coverPathFunctor ψ) (singleObjAdjointData (coverGroupRing G))
      (pathLinearAdjoint Y) (coverPathFunctor_adj ψ) X).inv.f =
      (coverPathFunctor ψ).mapMat_.map
        (AdditiveAdjoint.projectiveDualObj (coverAdjoint G) X).p := by
    unfold projectiveDualMapIso
    rw [eqToIso.inv, Karoubi.eqToHom_f]
    exact (Category.comp_id _).trans
      (Mat_.hom_ext _ _ fun i j => (coverPathFunctor_adj ψ (X.p j i)).symm)
  change _ ≫ (coverPathFunctor ψ).mapMat_.map p.f = _
  rw [h]
  exact ((coverPathFunctor ψ).mapMat_.map_comp _ _).symm.trans (congrArg _ (Karoubi.p_comp p))

def coverMapPairing (X Z : Karoubi (CoverMatrixCategory G)) :
    (AdditiveAdjoint.projectiveDualObj (coverAdjoint G) X ⟶ Z) →+
      (AdditiveAdjoint.projectiveDualObj (pathMatrixAdjoint Y) ((coverPathCompleted ψ).obj X) ⟶
        (coverPathCompleted ψ).obj Z) :=
  AddMonoidHom.mk' (mapProjectivePairing (coverPathFunctor ψ)
    (singleObjAdjointData (coverGroupRing G)) (pathLinearAdjoint Y) (coverPathFunctor_adj ψ))
    fun a b => by
      unfold mapProjectivePairing
      rw [Functor.map_add, comp_add]
      rfl

theorem coverPathAdjoint_map {X Z : Karoubi (CoverMatrixCategory G)} (a : X ⟶ Z) :
    (coverPathFunctor ψ).mapMat_.map (AdditiveAdjoint.projectiveAdjoint (coverAdjoint G) a).f =
      (AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) ((coverPathCompleted ψ).map a)).f := by
  refine Mat_.hom_ext _ _ fun i j => ?_
  exact coverPathFunctor_adj ψ (a.f j i)

theorem coverMapProjectivePairing_sandwich {X Z : Karoubi (CoverMatrixCategory G)}
    (a : coverMatrixUnit G ⟶ X) (b : coverMatrixUnit G ⟶ Z) :
    mapProjectivePairing (coverPathFunctor ψ) (singleObjAdjointData (coverGroupRing G))
        (pathLinearAdjoint Y) (coverPathFunctor_adj ψ)
        (AdditiveAdjoint.projectiveAdjoint (coverAdjoint G) a ≫ coverMatrixUnitPairing G ≫ b) =
      AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y)
          (coverPathUnit ψ ≫ (coverPathCompleted ψ).map a) ≫
        pathUnitPairing (coverBasepoint ψ) ≫ coverPathUnit ψ ≫ (coverPathCompleted ψ).map b := by
  refine Karoubi.hom_ext _ _ ?_
  rw [coverMapProjectivePairing_f]
  have u : (AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (coverPathUnit ψ)).f = 𝟙 _ :=
    (pathMatrixAdjoint Y).adj_id _
  rw [AdditiveAdjoint.projectiveAdjoint_comp]
  change (coverPathFunctor ψ).mapMat_.map
      ((AdditiveAdjoint.projectiveAdjoint (coverAdjoint G) a).f ≫ 𝟙 _ ≫ b.f) =
    ((AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) ((coverPathCompleted ψ).map a)).f ≫
      (AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (coverPathUnit ψ)).f) ≫
      𝟙 _ ≫ 𝟙 _ ≫ (coverPathFunctor ψ).mapMat_.map b.f
  rw [u, Functor.map_comp, coverPathAdjoint_map]
  congr 1
  · exact (Category.comp_id _).symm
  · exact (congrArg _ (Category.id_comp b.f)).trans
      ((Category.id_comp _).trans (Category.id_comp _)).symm

end Transport

theorem pathUnitPairing_conjugate {Y : Type} [TopologicalSpace Y] {y u v : Y}
    {X Z : Karoubi (PathMatrix Y)} (A : pathObj y ⟶ X) (B : pathObj y ⟶ Z)
    (l₁ : Path.Homotopic.Quotient u y) (l₂ : Path.Homotopic.Quotient v y)
    (w : Path.Homotopic.Quotient u v)
    (k : l₁.symm.trans (w.trans l₂) = Path.Homotopic.Quotient.refl y) :
    AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) A ≫ pathUnitPairing y ≫ B =
      AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (pathHom l₁ ≫ A) ≫
        pathUnitPairing u ≫ pathHom w ≫ pathHom l₂ ≫ B := by
  have h : pathHom l₁.symm ≫ pathHom w ≫ pathHom l₂ = 𝟙 (pathObj y) := by
    rw [← pathHom_trans, ← pathHom_trans, k, pathHom_refl]
  have m : AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (pathHom l₁) ≫
      pathUnitPairing u ≫ pathHom w ≫ pathHom l₂ ≫ B = pathUnitPairing y ≫ B := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ pathHom w ≫ pathHom l₂ ≫ B) (pathAdjoint_pathHom_unit l₁)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (pathUnitPairing y ≫ ·) ?_)
    refine Eq.trans ?_ ((congrArg (· ≫ B) h).trans (Category.id_comp B))
    simp only [Category.assoc]
  rw [AdditiveAdjoint.projectiveAdjoint_comp, Category.assoc]
  exact congrArg (_ ≫ ·) m.symm

section Vertex

variable {G : Type} [Group G] {Y : Type} [TopologicalSpace Y]
  (ψ : C(RealizationModel (groupNerve G), Y)) {X : TopCat.{0}} (F : X ⟶ classifyingSpace G)

def coverBaseMap : C(X, Y) := ψ.comp (classifyingModelMap F)

def transportSimplex {p : ℕ} (x : classifyingCoverSingular F _⦋p⦌) : C(Simplex p, X) :=
  (classifyingCoverFirst F).hom.comp
    (integralSingularSimplexEquiv (classifyingCoverTop F) p x)

def transportSheet {p : ℕ} (x : classifyingCoverSingular F _⦋p⦌) : C(Simplex p, UniversalGroupSpace G) :=
  (classifyingCoverSecond F).hom.comp
    (integralSingularSimplexEquiv (classifyingCoverTop F) p x)

theorem classifyingPathProjection_coverSheet {p : ℕ} (x : classifyingCoverSingular F _⦋p⦌)
    (t : Simplex p) :
    classifyingPathProjection ψ (transportSheet F x t) = coverBaseMap ψ F (transportSimplex F x t) :=
  congrArg ψ (integralSingularSimplexEquiv (classifyingCoverTop F) p x t).property.symm

theorem transportSimplex_eq {p : ℕ} (x : classifyingCoverSingular F _⦋p⦌) :
    transportSimplex F x = integralSingularSimplexEquiv X p
      ((TopCat.toSSet.map (classifyingCoverFirst F)).app _ x) :=
  (integralSingularSimplexEquiv_natural (classifyingCoverFirst F) p x).symm

def transportLift {p : ℕ} (σ : C(Simplex p, X)) : classifyingCoverSingular F _⦋p⦌ :=
  ((classifyingCoverSingularFreeOrbit F).surjective p
    ((integralSingularSimplexEquiv X p).symm σ)).choose

theorem transportSimplex_lift {p : ℕ} (σ : C(Simplex p, X)) : transportSimplex F (transportLift F σ) = σ := by
  rw [transportSimplex_eq]
  refine (congrArg _ ((classifyingCoverSingularFreeOrbit F).surjective p
    ((integralSingularSimplexEquiv X p).symm σ)).choose_spec).trans ?_
  exact Equiv.apply_symm_apply _ _

variable {n : ℕ} (P : CoverChainModel F n)

def coverVertexChain {p : ℕ} (x : classifyingCoverSingular F _⦋p⦌) {u : Y}
    (hu : coverBaseMap ψ F (transportSimplex F x (FunctionSimplex.stdSimplex.vertex 0)) = u) :
    pathObj u ⟶ (coverPathCompleted ψ).obj ((matrixCoverModelExtended P).X (p : ℤ)) :=
  pathHom (coverArrow ψ (transportSheet F x (FunctionSimplex.stdSimplex.vertex 0))
      (universalBaseVertex G)
      ((classifyingPathProjection_coverSheet ψ F x _).trans hu) rfl) ≫
    coverPathUnit ψ ≫ (coverPathCompleted ψ).map (coverVertex P p x)

theorem coverVertexChain_smul {p : ℕ} (g : G) (x : classifyingCoverSingular F _⦋p⦌) {u : Y}
    (hu : coverBaseMap ψ F (transportSimplex F x (FunctionSimplex.stdSimplex.vertex 0)) = u)
    (hu' : coverBaseMap ψ F (transportSimplex F
      (@SMul.smul G _ ((classifyingCoverSingularAction F).action p).toSMul g x)
      (FunctionSimplex.stdSimplex.vertex 0)) = u) :
    coverVertexChain ψ F P
        (@SMul.smul G _ ((classifyingCoverSingularAction F).action p).toSMul g x) hu' =
      coverVertexChain ψ F P x hu := by
  let v : Simplex p := FunctionSimplex.stdSimplex.vertex 0
  let e := transportSheet F x v
  let e₀ := universalBaseVertex G
  have he : classifyingPathProjection ψ e = u :=
    (classifyingPathProjection_coverSheet ψ F x v).trans hu
  have hs : transportSheet F
      (@SMul.smul G _ ((classifyingCoverSingularAction F).action p).toSMul g x) v = g • e := by
    have h := integralSingularSimplexEquiv_natural
      (TopCat.ofHom (classifyingCoverTranslate F g)) p x
    exact congrArg (fun k : C(Simplex p, ClassifyingCover F) => (k v).val.2) h
  have h₁ : classifyingPathProjection ψ (g • e) = u :=
    (classifyingPathProjection_smul ψ g e).trans he
  have h₂ : classifyingPathProjection ψ (g • e₀) = coverBasepoint ψ :=
    classifyingPathProjection_smul ψ g e₀
  have l : coverLoop ψ g⁻¹ = coverArrow ψ e₀ (g • e₀) rfl h₂ :=
    coverArrow_congr ψ rfl (by rw [inv_inv]) _ _
  have k : (coverArrow ψ (g • e) e₀ h₁ rfl).trans (coverLoop ψ g⁻¹) =
      coverArrow ψ e e₀ he rfl := by
    rw [l, coverArrow_trans, coverArrow_smul]
  unfold coverVertexChain
  rw [coverVertex_equivariant, Functor.map_comp]
  have a := coverPathUnit_action ψ g
  refine (congrArg (pathHom _ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) a).trans (Category.assoc _ _ _)))).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (congrArg (fun z => pathHom z ≫ pathHom (coverLoop ψ g⁻¹))
    (coverArrow_congr ψ hs rfl _ rfl)).trans ?_
  exact (pathHom_trans _ _).symm.trans (congrArg pathHom k)

theorem coverVertexChain_eq {p : ℕ} (x y : classifyingCoverSingular F _⦋p⦌)
    (h : (TopCat.toSSet.map (classifyingCoverFirst F)).app _ x =
      (TopCat.toSSet.map (classifyingCoverFirst F)).app _ y) {u : Y}
    (hx : coverBaseMap ψ F (transportSimplex F x (FunctionSimplex.stdSimplex.vertex 0)) = u)
    (hy : coverBaseMap ψ F (transportSimplex F y (FunctionSimplex.stdSimplex.vertex 0)) = u) :
    coverVertexChain ψ F P x hx = coverVertexChain ψ F P y hy := by
  obtain ⟨g, hg⟩ := (classifyingCoverSingularFreeOrbit F).orbit p x y h
  subst hg
  exact coverVertexChain_smul ψ F P g y hy hx

def coverChainVertex (p : ℕ) (σ : C(Simplex p, X)) :
    pathObj (coverBaseMap ψ F (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶
      (coverPathChain ψ (matrixCoverModelExtended P)).X p :=
  coverVertexChain ψ F P (transportLift F σ)
    (congrArg (fun k : C(Simplex p, X) => coverBaseMap ψ F (k (FunctionSimplex.stdSimplex.vertex 0)))
      (transportSimplex_lift F σ))

theorem coverChainVertex_eq {p : ℕ} (σ : C(Simplex p, X)) (x : classifyingCoverSingular F _⦋p⦌)
    (h : transportSimplex F x = σ)
    (hx : coverBaseMap ψ F (transportSimplex F x (FunctionSimplex.stdSimplex.vertex 0)) =
      coverBaseMap ψ F (σ (FunctionSimplex.stdSimplex.vertex 0))) :
    coverChainVertex ψ F P p σ = coverVertexChain ψ F P x hx := by
  refine coverVertexChain_eq ψ F P _ _ ?_ _ _
  apply (integralSingularSimplexEquiv X p).injective
  rw [← transportSimplex_eq, ← transportSimplex_eq, transportSimplex_lift, h]

theorem coverChainVertex_isVertexChain :
    IsVertexChain (coverBaseMap ψ F) (coverPathChain ψ (matrixCoverModelExtended P))
      (coverChainVertex ψ F P) := by
  refine ⟨fun p σ => ?_, fun σ => ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x, transportSimplex F x = σ := ⟨_, transportSimplex_lift F σ⟩
    subst hx
    let v : Simplex (p+1) := FunctionSimplex.stdSimplex.vertex 0
    rw [coverChainVertex_eq ψ F P _ x rfl rfl]
    change coverVertexChain ψ F P x rfl ≫
      (coverPathCompleted ψ).map ((matrixCoverModelExtended P).d (p+1 : ℕ) p) = _
    unfold coverVertexChain
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, coverVertex_boundary, Functor.map_sum,
      comp_sum, comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have s : (-1 : ℚ)^i.val • coverVertex P p ((classifyingCoverSingular F).δ i x) =
        (-1 : ℤ)^i.val • coverVertex P p ((classifyingCoverSingular F).δ i x) := by
      rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [s, Functor.map_zsmul, comp_zsmul, comp_zsmul]
    refine congrArg _ ?_
    have hf : transportSimplex F ((classifyingCoverSingular F).δ i x) =
        (transportSimplex F x).comp (facet i) := by
      rw [transportSimplex, transportSimplex, integralSingularSimplexEquiv_face]
      rfl
    have hd : transportSheet F ((classifyingCoverSingular F).δ i x) (FunctionSimplex.stdSimplex.vertex 0) =
        transportSheet F x (facet i (FunctionSimplex.stdSimplex.vertex 0)) := by
      rw [transportSheet, transportSheet, integralSingularSimplexEquiv_face]
      rfl
    have hv : coverBaseMap ψ F (transportSimplex F ((classifyingCoverSingular F).δ i x)
        (FunctionSimplex.stdSimplex.vertex 0)) =
        coverBaseMap ψ F (((transportSimplex F x).comp (facet i))
          (FunctionSimplex.stdSimplex.vertex 0)) := by
      rw [hf]
    rw [coverChainVertex_eq ψ F P _ _ hf hv]
    unfold coverVertexChain
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ _) ?_
    let w := facet i (FunctionSimplex.stdSimplex.vertex (0 : Fin (p+1)))
    have he : coverArrow ψ (transportSheet F x v) (transportSheet F x w)
        (classifyingPathProjection_coverSheet ψ F x v)
        (classifyingPathProjection_coverSheet ψ F x w) =
        singularEdge (coverBaseMap ψ F) (transportSimplex F x) v w :=
      coverArrow_eq ψ _ _ ((simplexSegment v w).map (transportSheet F x).continuous)
        ((simplexSegment v w).map ((coverBaseMap ψ F).comp (transportSimplex F x)).continuous)
        (fun t => (classifyingPathProjection_coverSheet ψ F x (simplexSegment v w t)).symm)
    refine Eq.trans ?_ (pathHom_trans _ _)
    refine congrArg pathHom ?_
    rw [← he]
    refine Eq.symm ?_
    refine (congrArg _ (coverArrow_congr ψ hd rfl _ rfl)).trans ?_
    exact coverArrow_trans ψ _ _ _
  · have h := (matrixCoverEquivariantPath P).degreeZero (transportLift F (p := 0) σ)
    change (coverVertexChain ψ F P _ _) ≫
      (coverPathCompleted ψ).map ((matrixCoverModelExtended P).d 0 (-1)) = 0
    unfold coverVertexChain
    rw [Category.assoc, Category.assoc, ← Functor.map_comp]
    change pathHom _ ≫ coverPathUnit ψ ≫ (coverPathCompleted ψ).map
      (coverVertex P 0 (transportLift F σ) ≫ (matrixCoverModelExtended P).d 0 (-1)) = 0
    change coverVertex P 0 (transportLift F σ) ≫ (matrixCoverModelExtended P).d 0 (-1) = 0 at h
    rw [h, Functor.map_zero, comp_zero, comp_zero]

theorem transportSimplex_restriction {a l m : ℕ} (h : a + l ≤ m)
    (x : classifyingCoverSingular F _⦋m⦌) (θ : C(Simplex l, Simplex m))
    (hθ : ∀ t, θ t = FunctionSimplex.stdSimplex.map
      (fun i : Fin (l+1) => (⟨a + i.val, by omega⟩ : Fin (m+1))) t) :
    integralSingularSimplexEquiv (classifyingCoverTop F) l
        (simplexRestriction (classifyingCoverSingular F) a l m h x) =
      (integralSingularSimplexEquiv (classifyingCoverTop F) m x).comp θ := by
  apply ContinuousMap.ext
  intro t
  obtain ⟨s, rfl⟩ := (singularFunctionSimplexHomeomorph l).surjective t
  change (classifyingCoverTop F).toSSetObjEquiv _
      (simplexRestriction (classifyingCoverSingular F) a l m h x)
      ((singularFunctionSimplexHomeomorph l).symm (singularFunctionSimplexHomeomorph l s)) =
    (classifyingCoverTop F).toSSetObjEquiv _ x
      ((singularFunctionSimplexHomeomorph m).symm (θ (singularFunctionSimplexHomeomorph l s)))
  have e : (singularFunctionSimplexHomeomorph m).symm (θ (singularFunctionSimplexHomeomorph l s)) =
      Convexity.StdSimplex.map (simplexInterval a l m h).toOrderHom s := by
    apply (singularFunctionSimplexHomeomorph m).injective
    rw [Homeomorph.apply_symm_apply, hθ]
    apply Subtype.ext
    funext j
    change (FunctionSimplex.stdSimplex.map _ (singularFunctionSimplexHomeomorph l s)).val j =
      (Convexity.StdSimplex.map _ s).weights j
    rw [Convexity.StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
      Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.single_apply]
    change FunOnFinite.linearMap ℝ ℝ (fun i : Fin (l+1) => (⟨a + i.val, by omega⟩ : Fin (m+1)))
      (singularFunctionSimplexHomeomorph l s).val j = _
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    rfl
  rw [e, Homeomorph.symm_apply_apply]
  rfl

theorem coverDiagonal_transport (m : ℕ) (z : ∀ p : ℕ, Chains ℤ X p) :
    mapGradedPairing (coverPathFunctor ψ) (singleObjAdjointData (coverGroupRing G))
        (pathLinearAdjoint Y) (coverPathFunctor_adj ψ) (matrixCoverModelExtended P) m
        (projectiveDiagonal (classifyingCoverSingularAction F) (coverAdjoint G)
          (matrixCoverEquivariantPath P) (classifyingCoverSingularFreeOrbit F) m
          (oaiIntegralChainToRationalFree X m (z m))) =
      cycleDiagonal (coverBaseMap ψ F) (coverPathChain ψ (matrixCoverModelExtended P))
        (coverChainVertex ψ F P) m z := by
  funext t
  obtain ⟨⟨i, j⟩, hij⟩ := t
  change i + j = (m : ℤ) at hij
  change mapProjectivePairing _ _ _ _ (projectiveDiagonal _ _ _ _ m _ ⟨(i, j), hij⟩) = _
  by_cases h : 0 ≤ i ∧ 0 ≤ j
  swap
  · have z₀ : projectiveDiagonal (classifyingCoverSingularAction F) (coverAdjoint G)
        (matrixCoverEquivariantPath P) (classifyingCoverSingularFreeOrbit F) m
        (oaiIntegralChainToRationalFree X m (z m)) ⟨(i, j), hij⟩ = 0 := by
      by_cases hi : i < 0
      · exact projectiveDiagonalComponent_neg_left _ _ _ _ _ _ _ hi
      · exact projectiveDiagonalComponent_neg_right _ _ _ _ _ _ _
          (lt_of_not_ge fun hj => h ⟨le_of_not_gt hi, hj⟩)
    rw [z₀, cycleDiagonal_neg _ _ _ _ _ _ h]
    exact map_zero (coverMapPairing ψ _ _)
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le h.2
  have hm : p + q = m := by omega
  subst hm
  rw [cycleDiagonal_apply (coverBaseMap ψ F) _ _ _ z p q (p+q) rfl hij]
  unfold projectiveDiagonal
  change mapProjectivePairing _ _ _ _ (projectiveDiagonalComponent _ _ _ _ (p+q) _ ⟨((p : ℤ), (q : ℤ)), _⟩) =
    Finsupp.linearCombination ℤ (diagonalTerm (coverBaseMap ψ F) _ (coverChainVertex ψ F P) p q)
      (z (p+q))
  rw [projectiveDiagonalComponent_nat _ _ _ _ p q (p+q) rfl]
  generalize z (p+q) = c
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero, map_zero, map_zero]
    exact map_zero (coverMapPairing ψ _ _)
  | add a b ha hb =>
    simp only [map_add]
    exact (map_add (coverMapPairing ψ _ _) _ _).trans (congrArg₂ (· + ·) ha hb)
  | single σ k =>
    have e : (Finsupp.single σ k : Chains ℤ X (p+q)) = k • generator σ :=
      (Finsupp.smul_single_one σ k).symm
    rw [e]
    simp only [map_zsmul]
    refine (map_zsmul (coverMapPairing ψ _ _) k _).trans (congrArg (k • ·) ?_)
    let y := (integralSingularSimplexEquiv X (p+q)).symm σ
    have g : oaiIntegralChainToRationalFree X (p+q) (generator σ) = Finsupp.single y 1 := by
      change integerFreeChainToRational (p+q)
        ((integerFreeChainToOAI X (p+q)).symm (Finsupp.single σ 1)) = _
      rw [integerFreeChainToOAI, Finsupp.domLCongr_symm, Finsupp.domLCongr_single]
      change Finsupp.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero (Finsupp.single y 1) = _
      rw [Finsupp.mapRange_single, Int.cast_one]
    let x := orbitSection (classifyingCoverSingularFreeOrbit F) (p+q) y
    have hx : transportSimplex F x = σ := by
      rw [transportSimplex_eq, orbitSection_apply]
      exact Equiv.apply_symm_apply _ _
    have aw : orbitAlexanderWhitneyComponent (classifyingCoverSingularFreeOrbit F) p q (p+q) rfl
        (Finsupp.single y 1) = Finsupp.single (Quot.mk _
          (alexanderWhitneyPair (classifyingCoverSingular F) p q (p+q) rfl x)) 1 := by
      unfold orbitAlexanderWhitneyComponent
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [g, aw, diagonalOrbitToPairing_single, one_smul]
    have lc : ∀ (w : C(Simplex (p+q), X) →
          (AdditiveAdjoint.projectiveDualObj (pathMatrixAdjoint Y)
              ((coverPathChain ψ (matrixCoverModelExtended P)).X p) ⟶
            (coverPathChain ψ (matrixCoverModelExtended P)).X q)),
        Finsupp.linearCombination ℤ w (generator σ) = w σ := fun w =>
      (Finsupp.linearCombination_single ℤ 1 σ).trans (one_smul _ _)
    refine Eq.trans ?_ (lc _).symm
    clear_value x
    clear aw g y
    subst hx
    let x₁ := simplexRestriction (classifyingCoverSingular F) 0 p (p+q) (by omega) x
    let x₂ := simplexRestriction (classifyingCoverSingular F) p q (p+q) le_rfl x
    change mapProjectivePairing _ _ _ _ (AdditiveAdjoint.projectiveAdjoint (coverAdjoint G)
        (coverVertex P p x₁) ≫ coverMatrixUnitPairing G ≫ coverVertex P q x₂) = _
    refine (coverMapProjectivePairing_sandwich ψ _ _).trans ?_
    have r₁ := transportSimplex_restriction F (a := 0) (l := p) (m := p+q) (by omega) x
      (frontFace p q) (fun t => by
        refine congrArg (fun k => FunctionSimplex.stdSimplex.map k t) (funext fun a => Fin.ext ?_)
        exact (Nat.zero_add _).symm)
    have r₂ := transportSimplex_restriction F (a := p) (l := q) (m := p+q) le_rfl x
      (backFace p q) (fun t => rfl)
    have s₁ : transportSimplex F x₁ = (transportSimplex F x).comp (frontFace p q) := by
      unfold transportSimplex
      rw [r₁]
      rfl
    have s₂ : transportSimplex F x₂ = (transportSimplex F x).comp (backFace p q) := by
      unfold transportSimplex
      rw [r₂]
      rfl
    let v₁ := frontFace p q (FunctionSimplex.stdSimplex.vertex 0)
    let v₂ := backFace p q (FunctionSimplex.stdSimplex.vertex 0)
    have t₁ : transportSheet F x₁ (FunctionSimplex.stdSimplex.vertex 0) = transportSheet F x v₁ := by
      unfold transportSheet
      rw [r₁]
      rfl
    have t₂ : transportSheet F x₂ (FunctionSimplex.stdSimplex.vertex 0) = transportSheet F x v₂ := by
      unfold transportSheet
      rw [r₂]
      rfl
    have u₁ : coverBaseMap ψ F (transportSimplex F x₁ (FunctionSimplex.stdSimplex.vertex 0)) =
        coverBaseMap ψ F (((transportSimplex F x).comp (frontFace p q))
          (FunctionSimplex.stdSimplex.vertex 0)) := by rw [s₁]
    have u₂ : coverBaseMap ψ F (transportSimplex F x₂ (FunctionSimplex.stdSimplex.vertex 0)) =
        coverBaseMap ψ F (((transportSimplex F x).comp (backFace p q))
          (FunctionSimplex.stdSimplex.vertex 0)) := by rw [s₂]
    unfold diagonalTerm
    rw [coverChainVertex_eq ψ F P _ x₁ s₁ u₁, coverChainVertex_eq ψ F P _ x₂ s₂ u₂]
    unfold coverVertexChain
    let e₀ := universalBaseVertex G
    have p₁ := classifyingPathProjection_coverSheet ψ F x v₁
    have p₂ := classifyingPathProjection_coverSheet ψ F x v₂
    have a₁ : coverArrow ψ (transportSheet F x₁ (FunctionSimplex.stdSimplex.vertex 0)) e₀
        ((classifyingPathProjection_coverSheet ψ F x₁ _).trans u₁) rfl =
        coverArrow ψ (transportSheet F x v₁) e₀ p₁ rfl := coverArrow_congr ψ t₁ rfl _ _
    have a₂ : coverArrow ψ (transportSheet F x₂ (FunctionSimplex.stdSimplex.vertex 0)) e₀
        ((classifyingPathProjection_coverSheet ψ F x₂ _).trans u₂) rfl =
        coverArrow ψ (transportSheet F x v₂) e₀ p₂ rfl := coverArrow_congr ψ t₂ rfl _ _
    have he : singularEdge (coverBaseMap ψ F) (transportSimplex F x) v₁ v₂ =
        coverArrow ψ (transportSheet F x v₁) (transportSheet F x v₂) p₁ p₂ :=
      (coverArrow_eq ψ _ _ ((simplexSegment v₁ v₂).map (transportSheet F x).continuous)
        ((simplexSegment v₁ v₂).map ((coverBaseMap ψ F).comp (transportSimplex F x)).continuous)
        (fun t => (classifyingPathProjection_coverSheet ψ F x (simplexSegment v₁ v₂ t)).symm)).symm
    refine (congrArg₂ (fun α β => AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y)
        (coverPathUnit ψ ≫ (coverPathCompleted ψ).map (coverVertex P p x₁)) ≫
          pathUnitPairing (coverBasepoint ψ) ≫ coverPathUnit ψ ≫
            (coverPathCompleted ψ).map (coverVertex P q x₂)) a₁ a₂).trans ?_
    rw [a₁, a₂, he]
    let A := coverPathUnit ψ ≫ (coverPathCompleted ψ).map (coverVertex P p x₁)
    let B := coverPathUnit ψ ≫ (coverPathCompleted ψ).map (coverVertex P q x₂)
    let l₁ := coverArrow ψ (transportSheet F x v₁) e₀ p₁ rfl
    let l₂ := coverArrow ψ (transportSheet F x v₂) e₀ p₂ rfl
    let w := coverArrow ψ (transportSheet F x v₁) (transportSheet F x v₂) p₁ p₂
    have k : l₁.symm.trans (w.trans l₂) = Path.Homotopic.Quotient.refl (coverBasepoint ψ) := by
      rw [coverArrow_symm, coverArrow_trans, coverArrow_trans, coverArrow_self]
    exact pathUnitPairing_conjugate A B l₁ l₂ w k

theorem coverProjectiveDiagonal_add (L : EquivariantProjectiveChainMap
      (classifyingCoverSingularAction F) (coverAdjoint G) (matrixCoverModelExtended P)) (m : ℕ)
    (c c' : freeSimplicialChain (TopCat.toSSet.obj X) m) :
    projectiveDiagonal (classifyingCoverSingularAction F) (coverAdjoint G) L
        (classifyingCoverSingularFreeOrbit F) m (c + c') =
      projectiveDiagonal (classifyingCoverSingularAction F) (coverAdjoint G) L
          (classifyingCoverSingularFreeOrbit F) m c +
        projectiveDiagonal (classifyingCoverSingularAction F) (coverAdjoint G) L
          (classifyingCoverSingularFreeOrbit F) m c' := by
  funext t
  obtain ⟨⟨i, j⟩, hij⟩ := t
  change i + j = (m : ℤ) at hij
  unfold projectiveDiagonal
  change _ = projectiveDiagonalComponent (classifyingCoverSingularAction F) (coverAdjoint G) L
      (classifyingCoverSingularFreeOrbit F) m c ⟨(i, j), hij⟩ +
    projectiveDiagonalComponent (classifyingCoverSingularAction F) (coverAdjoint G) L
      (classifyingCoverSingularFreeOrbit F) m c' ⟨(i, j), hij⟩
  by_cases hi : i < 0
  · rw [projectiveDiagonalComponent_neg_left _ _ _ _ _ _ _ hi,
      projectiveDiagonalComponent_neg_left _ _ _ _ _ _ _ hi,
      projectiveDiagonalComponent_neg_left _ _ _ _ _ _ _ hi]
    exact (add_zero _).symm
  by_cases hj : j < 0
  · rw [projectiveDiagonalComponent_neg_right _ _ _ _ _ _ _ hj,
      projectiveDiagonalComponent_neg_right _ _ _ _ _ _ _ hj,
      projectiveDiagonalComponent_neg_right _ _ _ _ _ _ _ hj]
    exact (add_zero _).symm
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
  have hm : p + q = m := by omega
  rw [projectiveDiagonalComponent_nat _ _ _ _ p q m hm,
    projectiveDiagonalComponent_nat _ _ _ _ p q m hm,
    projectiveDiagonalComponent_nat _ _ _ _ p q m hm, map_add, map_add]

theorem coverMapGradedPairing_average (X : ChainComplex (Karoubi (CoverMatrixCategory G)) ℤ) (r : ℤ)
    (p : AdditiveAdjoint.GradedPairing (coverAdjoint G) X r) :
    mapGradedPairing (coverPathFunctor ψ) (singleObjAdjointData (coverGroupRing G))
        (pathLinearAdjoint Y) (coverPathFunctor_adj ψ) X r
        (AdditiveAdjoint.averageGradedPairing (coverAdjoint G) (coverUniqueHalf (G := G)) X r p) =
      AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y)
        (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) (coverPathChain ψ X) r
        (mapGradedPairing (coverPathFunctor ψ) (singleObjAdjointData (coverGroupRing G))
          (pathLinearAdjoint Y) (coverPathFunctor_adj ψ) X r p) := by
  refine (AdditiveAdjoint.gradedPairingUniqueHalf (pathMatrixAdjoint Y)
    (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y))
    (coverPathChain ψ X) r).injective ?_
  refine ((map_add _ _ _).symm.trans (congrArg _
    (AdditiveAdjoint.halfPairing_double (coverAdjoint G) (coverUniqueHalf (G := G)) X r _))).trans
      (Eq.trans ?_ (AdditiveAdjoint.halfPairing_double (pathMatrixAdjoint Y)
        (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) (coverPathChain ψ X) r _).symm)
  refine (map_add _ _ _).trans (congrArg (_ + ·) ?_)
  exact mapGradedPairing_transpose (coverPathFunctor ψ) (singleObjAdjointData (coverGroupRing G))
    (pathLinearAdjoint Y) (coverPathFunctor_adj ψ) X r p

theorem coverRelativeBoundaryDiagonal_transport (m : ℕ) (r : ℤ) (hr : r = m)
    (z : ∀ p : ℕ, Chains ℤ X p) :
    mapGradedPairing (coverPathFunctor ψ) (singleObjAdjointData (coverGroupRing G))
        (pathLinearAdjoint Y) (coverPathFunctor_adj ψ) (matrixCoverModelExtended P) r
        (fun t => projectiveDiagonal (classifyingCoverSingularAction F) (coverAdjoint G)
          (matrixCoverEquivariantPath P) (classifyingCoverSingularFreeOrbit F) m
          (oaiIntegralChainToRationalFree X m (z m)) ⟨t.val, t.property.trans hr⟩) =
      cycleDiagonal (coverBaseMap ψ F) (coverPathChain ψ (matrixCoverModelExtended P))
        (coverChainVertex ψ F P) r z := by
  subst hr
  exact coverDiagonal_transport ψ F P m z

end Vertex

section Universal

variable {G : Type} [Group G]

abbrev universalLabel (G : Type) [Group G] :
    C(RealizationModel (groupNerve G), RealizationModel (groupNerve G)) :=
  ContinuousMap.id _

def universalLift (y : RealizationModel (groupNerve G)) : UniversalGroupSpace G :=
  ((universalGroupProjection_quotientMap G).surjective y).choose

theorem universalLift_spec (y : RealizationModel (groupNerve G)) :
    classifyingPathProjection (universalLabel G) (universalLift y) = y :=
  ((universalGroupProjection_quotientMap G).surjective y).choose_spec

theorem exists_coverArrow_eq (a : UniversalGroupSpace G) {u v : RealizationModel (groupNerve G)}
    (hu : classifyingPathProjection (universalLabel G) a = u)
    (γ : Path.Homotopic.Quotient u v) :
    ∃ (b : UniversalGroupSpace G) (hv : classifyingPathProjection (universalLabel G) b = v),
      coverArrow (universalLabel G) a b hu hv = γ := by
  induction γ using Quotient.inductionOn with
  | h δ =>
    have cov := universalGroupProjection_isCoveringMap G
    have h0 : δ.toContinuousMap 0 = universalGroupProjection G a := δ.source.trans hu.symm
    have hl := cov.liftPath_lifts δ.toContinuousMap a h0
    have h1 : universalGroupProjection G (cov.liftPath δ.toContinuousMap a h0 1) = v :=
      (congrFun hl 1).trans δ.target
    exact ⟨_, h1, coverArrow_eq (universalLabel G) hu h1
      ⟨cov.liftPath δ.toContinuousMap a h0, cov.liftPath_zero δ.toContinuousMap a h0, rfl⟩ δ
      fun t => (congrFun hl t).symm⟩

theorem coverArrow_injective (a b b' : UniversalGroupSpace G)
    {u v : RealizationModel (groupNerve G)}
    (hu : classifyingPathProjection (universalLabel G) a = u)
    (hv : classifyingPathProjection (universalLabel G) b = v)
    (hv' : classifyingPathProjection (universalLabel G) b' = v)
    (h : coverArrow (universalLabel G) a b hu hv = coverArrow (universalLabel G) a b' hu hv') :
    b = b' := by
  have cov := universalGroupProjection_isCoveringMap G
  let α := PathConnectedSpace.somePath a b
  let β := PathConnectedSpace.somePath a b'
  let p := classifyingPathProjection (universalLabel G)
  let δ : Path u v := (α.map p.continuous).cast hu.symm hv.symm
  let ε : Path u v := (β.map p.continuous).cast hu.symm hv'.symm
  have k : Path.Homotopic δ ε := Quotient.exact h
  have h0 : δ.toContinuousMap 0 = universalGroupProjection G a := δ.source.trans hu.symm
  have h0' : ε.toContinuousMap 0 = universalGroupProjection G a := ε.source.trans hu.symm
  have l : α.toContinuousMap = cov.liftPath δ.toContinuousMap a h0 :=
    (cov.eq_liftPath_iff' h0).mpr ⟨funext fun _ => rfl, α.source⟩
  have l' : β.toContinuousMap = cov.liftPath ε.toContinuousMap a h0' :=
    (cov.eq_liftPath_iff' h0').mpr ⟨funext fun _ => rfl, β.source⟩
  have m := cov.liftPath_apply_one_eq_of_homotopicRel (γ₀ := δ.toContinuousMap)
    (γ₁ := ε.toContinuousMap) k a h0 h0'
  rw [← l, ← l'] at m
  exact α.target.symm.trans (m.trans β.target)

theorem universal_smul_left_cancel (g h : G) (e : UniversalGroupSpace G) (k : g • e = h • e) :
    g = h := by
  obtain ⟨U, hU, hd⟩ := universalGroupProjection_disjoint (G := G) e
  have m : h⁻¹ * g = 1 := hd _ ⟨e, ⟨e, mem_of_mem_nhds hU, by
    change (h⁻¹ * g) • e = e
    rw [mul_smul, k, inv_smul_smul]⟩, mem_of_mem_nhds hU⟩
  exact (inv_mul_eq_one.mp m).symm

def baseArrow (y : RealizationModel (groupNerve G)) :
    Path.Homotopic.Quotient y (coverBasepoint (universalLabel G)) :=
  coverArrow (universalLabel G) (universalLift y) (universalBaseVertex G)
    (universalLift_spec y) rfl

theorem baseArrow_loop (y : RealizationModel (groupNerve G)) (g : G) :
    (baseArrow y).trans (coverLoop (universalLabel G) g) =
      coverArrow (universalLabel G) (universalLift y) (g⁻¹ • universalBaseVertex G)
        (universalLift_spec y) (classifyingPathProjection_smul (universalLabel G) g⁻¹ _) :=
  coverArrow_trans (universalLabel G) _ rfl _

theorem baseArrow_loop_bijective (y : RealizationModel (groupNerve G)) :
    Function.Bijective fun g : G => (baseArrow y).trans (coverLoop (universalLabel G) g) := by
  constructor
  · intro g g' h
    simp only [baseArrow_loop] at h
    exact inv_injective (universal_smul_left_cancel _ _ _
      (coverArrow_injective _ _ _ _ _ _ h))
  · intro γ
    obtain ⟨b, hb, e⟩ := exists_coverArrow_eq (universalLift y) (universalLift_spec y) γ
    obtain ⟨g, hg⟩ := (universalGroupProjection_fiber b (universalBaseVertex G)).mp hb
    refine ⟨g⁻¹, (baseArrow_loop y g⁻¹).trans (Eq.trans ?_ e)⟩
    exact coverArrow_congr (universalLabel G) rfl (by rw [inv_inv]; exact hg) _ _

def loopEquiv (y : RealizationModel (groupNerve G)) :
    G ≃ Path.Homotopic.Quotient y (coverBasepoint (universalLabel G)) :=
  Equiv.ofBijective _ (baseArrow_loop_bijective y)

end Universal

def complexLift {V N : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup N] [Module ℂ N]
    (E : V →+ N) : ℂ ⊗[ℚ] V →ₗ[ℂ] N :=
  letI : Module ℚ N := Module.compHom N (Rat.castHom ℂ)
  haveI : IsScalarTower ℚ ℂ N := ⟨fun r z n => by
    change (r • z : ℂ) • n = (r : ℂ) • z • n
    rw [Rat.smul_def, mul_smul]⟩
  LinearMap.liftBaseChange ℂ
    ({ toFun := E
       map_add' := E.map_add
       map_smul' := fun r v => by
        have h := map_ratCast_smul E ℚ ℂ r v
        rw [Rat.cast_id] at h
        exact h } : V →ₗ[ℚ] N)

theorem complexLift_tmul {V N : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup N] [Module ℂ N]
    (E : V →+ N) (z : ℂ) (v : V) : complexLift E (z ⊗ₜ[ℚ] v) = z • E v := rfl

theorem matSum_apply {G : Type} [Group G] {M N : CoverMatrixCategory G} {α : Type*} (s : Finset α)
    (f : α → (M ⟶ N)) (i : M.ι) (j : N.ι) : (∑ x ∈ s, f x) i j = ∑ x ∈ s, f x i j := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s h ih => rw [Finset.sum_cons, Finset.sum_cons, Mat_.add_apply, ih]

section ModelSide

variable {G : Type} [Group G] (X : Karoubi (CoverMatrixCategory G))

def elementMorphism (v : (matrixCoverRepFunctor (G:=G)).obj X) : coverMatrixUnit G ⟶ X :=
  (matrixCoverRepFunctor (G:=G)).preimage
    ((coverMatrixUnitRepIso (G:=G)).hom ≫ Rep.leftRegularHom _ v)

def generatorValue : (coverMatrixUnit G ⟶ X) →+ (matrixCoverRepFunctor (G:=G)).obj X where
  toFun m := ((matrixCoverRepFunctor (G:=G)).map m).hom (coverMatrixUnitGenerator (G:=G))
  map_zero' := by
    rw [(matrixCoverRepFunctor (G:=G)).map_zero]
    rfl
  map_add' a b := by
    rw [(matrixCoverRepFunctor (G:=G)).map_add]
    rfl

theorem generatorValue_elementMorphism (v : (matrixCoverRepFunctor (G:=G)).obj X) :
    generatorValue X (elementMorphism X v) = v := by
  change ((matrixCoverRepFunctor (G:=G)).map (elementMorphism X v)).hom
    (coverMatrixUnitGenerator (G:=G)) = v
  rw [elementMorphism, Functor.map_preimage]
  change (Rep.leftRegularHom _ v).hom
    ((coverMatrixUnitRepIso (G:=G)).hom.hom (coverMatrixUnitGenerator (G:=G))) = _
  rw [show (coverMatrixUnitRepIso (G:=G)).hom.hom (coverMatrixUnitGenerator (G:=G)) = 1 from
      Rep.hom_inv_apply _ _ _ _, MonoidAlgebra.one_def, Rep.leftRegularHom_hom_single,
    one_smul, map_one]
  rfl

theorem elementMorphism_generatorValue (m : coverMatrixUnit G ⟶ X) :
    elementMorphism X (generatorValue X m) = m :=
  coverMatrixUnitHom_ext _ _ (generatorValue_elementMorphism X (generatorValue X m))

theorem elementMorphism_naturality {X X' : Karoubi (CoverMatrixCategory G)} (m : X ⟶ X')
    (v : (matrixCoverRepFunctor (G:=G)).obj X) :
    elementMorphism X' (((matrixCoverRepFunctor (G:=G)).map m).hom v) =
      elementMorphism X v ≫ m := by
  have k : generatorValue X' (elementMorphism X v ≫ m) =
      ((matrixCoverRepFunctor (G:=G)).map m).hom v := by
    change ((matrixCoverRepFunctor (G:=G)).map (elementMorphism X v ≫ m)).hom
      (coverMatrixUnitGenerator (G:=G)) = _
    rw [(matrixCoverRepFunctor (G:=G)).map_comp]
    change ((matrixCoverRepFunctor (G:=G)).map m).hom
      (generatorValue X (elementMorphism X v)) = _
    rw [generatorValue_elementMorphism]
  rw [← k, elementMorphism_generatorValue]

def rowHom (j : X.X.ι) : coverGroupRing G →+ (coverMatrixUnitFree G ⟶ X.X) :=
  AddMonoidHom.mk' (fun a => ((fun _ k => if k = j then
      (show SingleObj.star (coverGroupRing G) ⟶ X.X.X k from a) else 0) :
        coverMatrixUnitFree G ⟶ X.X)) fun a b => by
    refine Mat_.hom_ext _ _ fun _ k => ?_
    change (if k = j then (show SingleObj.star (coverGroupRing G) ⟶ X.X.X k from a + b) else 0) =
      (if k = j then (show SingleObj.star (coverGroupRing G) ⟶ X.X.X k from a) else 0) +
        (if k = j then (show SingleObj.star (coverGroupRing G) ⟶ X.X.X k from b) else 0)
    split_ifs
    · rfl
    · exact (add_zero _).symm

def entryHom (j : X.X.ι) : coverGroupRing G →+ (coverMatrixUnit G ⟶ X) :=
  AddMonoidHom.mk' (fun a => ⟨rowHom X j a ≫ X.p, by
      change 𝟙 _ ≫ (rowHom X j a ≫ X.p) ≫ X.p = rowHom X j a ≫ X.p
      rw [Category.id_comp, Category.assoc, X.idem]⟩) fun a b => by
    refine Karoubi.hom_ext _ _ ?_
    change rowHom X j (a + b) ≫ X.p = rowHom X j a ≫ X.p + rowHom X j b ≫ X.p
    rw [map_add, Preadditive.add_comp]

theorem sum_entryHom (m : coverMatrixUnit G ⟶ X) :
    ∑ j : X.X.ι, entryHom X j (m.f PUnit.unit j) = m := by
  refine Karoubi.hom_ext _ _ ?_
  rw [Karoubi.sum_hom]
  change ∑ j : X.X.ι, rowHom X j (m.f PUnit.unit j) ≫ X.p = m.f
  have k : ∑ j : X.X.ι, rowHom X j (m.f PUnit.unit j) = m.f := by
    refine Mat_.hom_ext _ _ fun u k => ?_
    rw [matSum_apply]
    change (∑ j : X.X.ι, if k = j then
      (show SingleObj.star (coverGroupRing G) ⟶ X.X.X k from m.f PUnit.unit j) else 0) = m.f u k
    refine (Finset.sum_eq_single k (fun j _ h => ite_eq_right h.symm)
      (fun h => (h (Finset.mem_univ k)).elim)).trans (ite_eq_left rfl)
  rw [← Preadditive.sum_comp, k]
  exact Karoubi.comp_p m

theorem entryHom_f (j k : X.X.ι) (a : coverGroupRing G) :
    (entryHom X j a).f PUnit.unit k =
      (show SingleObj.star (coverGroupRing G) ⟶ X.X.X j from a) ≫ X.p j k := by
  change ∑ l : X.X.ι, rowHom X j a PUnit.unit l ≫ X.p l k = _
  refine (Finset.sum_eq_single j (fun l _ h => ?_) (fun h => (h (Finset.mem_univ j)).elim)).trans ?_
  · have z : rowHom X j a PUnit.unit l = 0 := ite_eq_right h
    rw [z, zero_comp]
  · have z : rowHom X j a PUnit.unit j =
        (show SingleObj.star (coverGroupRing G) ⟶ X.X.X j from a) := ite_eq_left rfl
    rw [z]

def modelTerm (y : RealizationModel (groupNerve G)) :
    (matrixCoverRepFunctor (G:=G)).obj X →+
      (pathObj y ⟶ (coverPathCompleted (universalLabel G)).obj X) :=
  AddMonoidHom.mk' (fun v => pathHom (baseArrow y) ≫ coverPathUnit (universalLabel G) ≫
      (coverPathCompleted (universalLabel G)).map (elementMorphism X v)) fun a b => by
    have k : elementMorphism X (a + b) = elementMorphism X a + elementMorphism X b := by
      refine coverMatrixUnitHom_ext _ _ ?_
      change generatorValue X (elementMorphism X (a + b)) =
        generatorValue X (elementMorphism X a + elementMorphism X b)
      rw [map_add, generatorValue_elementMorphism, generatorValue_elementMorphism,
        generatorValue_elementMorphism]
    rw [k, Functor.map_add, comp_add, comp_add]

def modelMap (y : RealizationModel (groupNerve G)) :
    ℂ ⊗[ℚ] (matrixCoverRepFunctor (G:=G)).obj X →ₗ[ℂ]
      (pathObj y ⟶ (coverPathCompleted (universalLabel G)).obj X) :=
  complexLift (modelTerm X y)

def modelEntry (y : RealizationModel (groupNerve G)) (j : X.X.ι) :
    (pathObj y ⟶ (coverPathCompleted (universalLabel G)).obj X) →ₗ[ℂ]
      (Path.Homotopic.Quotient y (coverBasepoint (universalLabel G)) →₀ ℂ) where
  toFun c := c.f PUnit.unit j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def modelInverse (y : RealizationModel (groupNerve G)) :
    (pathObj y ⟶ (coverPathCompleted (universalLabel G)).obj X) →ₗ[ℂ]
      ℂ ⊗[ℚ] (matrixCoverRepFunctor (G:=G)).obj X :=
  ∑ j : X.X.ι, (Finsupp.linearCombination ℂ fun γ => (1 : ℂ) ⊗ₜ[ℚ]
    generatorValue X (entryHom X j (MonoidAlgebra.single ((loopEquiv y).symm γ) 1))) ∘ₗ
      modelEntry X y j

theorem modelInverse_apply (y : RealizationModel (groupNerve G))
    (c : pathObj y ⟶ (coverPathCompleted (universalLabel G)).obj X) :
    modelInverse X y c = ∑ j : X.X.ι, Finsupp.linearCombination ℂ (fun γ => (1 : ℂ) ⊗ₜ[ℚ]
      generatorValue X (entryHom X j (MonoidAlgebra.single ((loopEquiv y).symm γ) 1)))
        (modelEntry X y j c) :=
  LinearMap.sum_apply _ _ _

theorem baseArrow_comp_path (y : RealizationModel (groupNerve G)) (a : coverGroupRing G) :
    CategoryStruct.comp (obj := PathLinear (RealizationModel (groupNerve G)))
      (X := CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk y))
      (Y := CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk (coverBasepoint (universalLabel G))))
      (Z := CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk (coverBasepoint (universalLabel G))))
      (Finsupp.single (baseArrow y) (1 : ℂ)) (coverGroupRingPath (universalLabel G) a) =
      a.coeff.sum fun g q => Finsupp.single (loopEquiv y g) (q : ℂ) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, comp_zero, MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
    rfl
  | add a b ha hb =>
    rw [map_add, comp_add, ha, hb, MonoidAlgebra.coeff_add]
    exact (Finsupp.sum_add_index' (fun g => by rw [Rat.cast_zero]; exact Finsupp.single_zero _)
      fun g c c' => by rw [Rat.cast_add]; exact Finsupp.single_add _ _ _).symm
  | single g q =>
    rw [coverGroupRingPath_single, MonoidAlgebra.coeff_single, Finsupp.sum_single_index
      (by rw [Rat.cast_zero]; exact Finsupp.single_zero _)]
    refine (CategoryTheory.Free.single_comp_single ℂ
      (FundamentalGroupoid (RealizationModel (groupNerve G)))
      (baseArrow y) (coverLoopArrow (universalLabel G) g) (1 : ℂ) (q : ℂ)).trans ?_
    rw [one_mul]
    rfl

theorem modelTerm_entry (y : RealizationModel (groupNerve G))
    (v : (matrixCoverRepFunctor (G:=G)).obj X) (j : X.X.ι) :
    modelEntry X y j (modelTerm X y v) =
      ((elementMorphism X v).f PUnit.unit j : coverGroupRing G).coeff.sum fun g q =>
        Finsupp.single (loopEquiv y g) (q : ℂ) := by
  refine Eq.trans ?_ (baseArrow_comp_path y ((elementMorphism X v).f PUnit.unit j))
  change ∑ u : PUnit, (pathHom (baseArrow y)).f PUnit.unit u ≫
    ∑ u' : PUnit, (𝟙 ((Mat_.embedding (PathLinear (RealizationModel (groupNerve G)))).obj
      (CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk
        (coverBasepoint (universalLabel G))))) : _ ⟶ _) u u' ≫
      (coverPathFunctor (universalLabel G)).map ((elementMorphism X v).f u' j) = _
  rw [Fintype.sum_unique, Fintype.sum_unique]
  erw [Mat_.id_apply_self, Category.id_comp]
  rfl

theorem entry_expand (j : X.X.ι) (a : coverGroupRing G) :
    (a.coeff.sum fun g q => (q : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ]
      generatorValue X (entryHom X j (MonoidAlgebra.single g 1)))) =
      (1 : ℂ) ⊗ₜ[ℚ] generatorValue X (entryHom X j a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index, map_zero, map_zero,
      TensorProduct.tmul_zero]
  | add a b ha hb =>
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun g => by rw [Rat.cast_zero, zero_smul])
      fun g c c' => by rw [Rat.cast_add, add_smul], ha, hb, map_add, map_add,
      TensorProduct.tmul_add]
  | single g q =>
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by rw [Rat.cast_zero, zero_smul])]
    have k : (MonoidAlgebra.single g q : coverGroupRing G) = q • MonoidAlgebra.single g 1 := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    have l : generatorValue X (entryHom X j (MonoidAlgebra.single g q)) =
        q • generatorValue X (entryHom X j (MonoidAlgebra.single g 1)) := by
      rw [k]
      exact map_rat_smul ((generatorValue X).comp (entryHom X j)) q _
    rw [l, ← TensorProduct.smul_tmul, Rat.smul_def, TensorProduct.smul_tmul', smul_eq_mul]

theorem modelInverse_modelMap (y : RealizationModel (groupNerve G))
    (w : ℂ ⊗[ℚ] (matrixCoverRepFunctor (G:=G)).obj X) :
    modelInverse X y (modelMap X y w) = w := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul z v =>
    have k : z ⊗ₜ[ℚ] v = z • ((1 : ℂ) ⊗ₜ[ℚ] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [k, map_smul, map_smul]
    refine congrArg (z • ·) ?_
    have m : modelMap X y ((1 : ℂ) ⊗ₜ[ℚ] v) = modelTerm X y v :=
      (complexLift_tmul _ _ _).trans (one_smul _ _)
    have n (j : X.X.ι) : Finsupp.linearCombination ℂ (fun γ => (1 : ℂ) ⊗ₜ[ℚ]
        generatorValue X (entryHom X j (MonoidAlgebra.single ((loopEquiv y).symm γ) 1)))
          (modelEntry X y j (modelTerm X y v)) =
        (1 : ℂ) ⊗ₜ[ℚ] generatorValue X (entryHom X j ((elementMorphism X v).f PUnit.unit j)) := by
      rw [modelTerm_entry, map_finsuppSum]
      refine Eq.trans ?_ (entry_expand X j _)
      refine Finsupp.sum_congr fun g _ => ?_
      rw [Finsupp.linearCombination_single, Equiv.symm_apply_apply]
    rw [m, modelInverse_apply, Finset.sum_congr rfl fun j _ => n j, ← TensorProduct.tmul_sum,
      ← map_sum, sum_entryHom, generatorValue_elementMorphism]

theorem modelMap_modelInverse (y : RealizationModel (groupNerve G))
    (c : pathObj y ⟶ (coverPathCompleted (universalLabel G)).obj X) :
    modelMap X y (modelInverse X y c) = c := by
  refine Karoubi.hom_ext _ _ (Mat_.hom_ext _ _ fun u (k : X.X.ι) => ?_)
  change modelEntry X y k (modelMap X y (modelInverse X y c)) = modelEntry X y k c
  have one (j : X.X.ι) (γ : Path.Homotopic.Quotient y (coverBasepoint (universalLabel G))) :
      modelEntry X y k (modelMap X y ((1 : ℂ) ⊗ₜ[ℚ]
        generatorValue X (entryHom X j (MonoidAlgebra.single ((loopEquiv y).symm γ) 1)))) =
      CategoryStruct.comp (obj := PathLinear (RealizationModel (groupNerve G)))
        (X := CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk y))
        (Y := CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk (coverBasepoint (universalLabel G))))
        (Z := CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk (coverBasepoint (universalLabel G))))
        (Finsupp.single γ (1 : ℂ)) ((coverPathFunctor (universalLabel G)).map (X.p j k)) := by
    have m : modelMap X y ((1 : ℂ) ⊗ₜ[ℚ]
        generatorValue X (entryHom X j (MonoidAlgebra.single ((loopEquiv y).symm γ) 1))) =
        modelTerm X y
          (generatorValue X (entryHom X j (MonoidAlgebra.single ((loopEquiv y).symm γ) 1))) :=
      (complexLift_tmul _ _ _).trans (one_smul _ _)
    have s : (MonoidAlgebra.single ((loopEquiv y).symm γ) (1 : ℚ) : coverGroupRing G).coeff.sum
        (fun g q => Finsupp.single (loopEquiv y g) (q : ℂ)) = Finsupp.single γ (1 : ℂ) := by
      rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index
        (by rw [Rat.cast_zero]; exact Finsupp.single_zero _), Equiv.apply_symm_apply,
        Rat.cast_one]
    rw [m, modelTerm_entry, elementMorphism_generatorValue, entryHom_f,
      ← baseArrow_comp_path]
    refine (congrArg (_ ≫ ·) (coverGroupRingPath_mul (universalLabel G) _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact (baseArrow_comp_path y _).trans s
  let R (j : X.X.ι) : (Path.Homotopic.Quotient y (coverBasepoint (universalLabel G)) →₀ ℂ) →ₗ[ℂ]
      (Path.Homotopic.Quotient y (coverBasepoint (universalLabel G)) →₀ ℂ) :=
    CategoryTheory.Linear.rightComp ℂ (C := PathLinear (RealizationModel (groupNerve G)))
      (CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk y))
      (Y := CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk (coverBasepoint (universalLabel G))))
      (Z := CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk (coverBasepoint (universalLabel G))))
      ((coverPathFunctor (universalLabel G)).map (X.p j k))
  have total (j : X.X.ι) : modelEntry X y k ∘ₗ modelMap X y ∘ₗ
      Finsupp.linearCombination ℂ (fun γ => (1 : ℂ) ⊗ₜ[ℚ]
        generatorValue X (entryHom X j (MonoidAlgebra.single ((loopEquiv y).symm γ) 1))) = R j := by
    refine Finsupp.lhom_ext fun γ z => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul,
      map_smul, ← Finsupp.smul_single_one γ z, map_smul]
    exact congrArg (z • ·) (one j γ)
  have total' (j : X.X.ι) := LinearMap.congr_fun (total j) (modelEntry X y j c)
  simp only [LinearMap.comp_apply] at total'
  rw [modelInverse_apply, map_sum, map_sum, Finset.sum_congr rfl fun j _ => total' j]
  have p := congrArg (fun m => m u k) (Karoubi.comp_p c)
  exact p

theorem modelMap_bijective (y : RealizationModel (groupNerve G)) :
    Function.Bijective (modelMap X y) :=
  ⟨Function.LeftInverse.injective (modelInverse_modelMap X y),
    Function.RightInverse.surjective (modelMap_modelInverse X y)⟩

theorem modelMap_naturality {X X' : Karoubi (CoverMatrixCategory G)}
    (y : RealizationModel (groupNerve G)) (m : X ⟶ X')
    (w : ℂ ⊗[ℚ] (matrixCoverRepFunctor (G:=G)).obj X) :
    modelMap X' y
        ((((matrixCoverRepFunctor (G:=G)).map m).hom.toLinearMap.baseChange ℂ) w) =
      modelMap X y w ≫ (coverPathCompleted (universalLabel G)).map m := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, Preadditive.add_comp]
  | tmul z v =>
    rw [LinearMap.baseChange_tmul]
    change z • modelTerm X' y (((matrixCoverRepFunctor (G:=G)).map m).hom v) =
      (z • modelTerm X y v) ≫ _
    rw [CategoryTheory.Linear.smul_comp]
    refine congrArg (z • ·) ?_
    change pathHom (baseArrow y) ≫ coverPathUnit (universalLabel G) ≫
        (coverPathCompleted (universalLabel G)).map
          (elementMorphism X' (((matrixCoverRepFunctor (G:=G)).map m).hom v)) =
      (pathHom (baseArrow y) ≫ coverPathUnit (universalLabel G) ≫
        (coverPathCompleted (universalLabel G)).map (elementMorphism X v)) ≫ _
    rw [elementMorphism_naturality, Functor.map_comp]
    simp only [Category.assoc]

end ModelSide

section SimplexSide

variable {G : Type} [Group G] {S : TopCat.{0}} (F : S ⟶ classifyingSpace G)

def sheetSimplex (y : RealizationModel (groupNerve G)) {p : ℕ}
    (x : classifyingCoverSingular F _⦋p⦌) : CoverSimplex (coverBaseMap (universalLabel G) F) y p :=
  ⟨transportSimplex F x, coverArrow (universalLabel G) (universalLift y)
    (transportSheet F x (FunctionSimplex.stdSimplex.vertex 0)) (universalLift_spec y)
    (classifyingPathProjection_coverSheet (universalLabel G) F x _)⟩

theorem sheetSimplex_bijective (y : RealizationModel (groupNerve G)) (p : ℕ) :
    Function.Bijective (sheetSimplex F y (p := p)) := by
  constructor
  · intro x x' h
    have key : ∀ (σ σ' : C(Simplex p, S)) (b b' : UniversalGroupSpace G) hb hb',
        (⟨σ, coverArrow (universalLabel G) (universalLift y) b (universalLift_spec y) hb⟩ :
          CoverSimplex (coverBaseMap (universalLabel G) F) y p) =
          ⟨σ', coverArrow (universalLabel G) (universalLift y) b' (universalLift_spec y) hb'⟩ →
        σ = σ' ∧ b = b' := by
      intro σ σ' b b' hb hb' k
      obtain ⟨k₁, k₂⟩ := Sigma.mk.inj_iff.mp k
      subst k₁
      exact ⟨rfl, coverArrow_injective _ _ _ _ _ _ (eq_of_heq k₂)⟩
    obtain ⟨hσ, hb⟩ := key _ _ _ _ _ _ h
    have hs : ⇑(transportSheet F x) = ⇑(transportSheet F x') := by
      refine (universalGroupProjection_isCoveringMap G).eq_of_comp_eq (transportSheet F x).continuous
        (transportSheet F x').continuous (funext fun t => ?_)
        (FunctionSimplex.stdSimplex.vertex 0) hb
      refine (classifyingPathProjection_coverSheet (universalLabel G) F x t).trans
        (Eq.trans ?_ (classifyingPathProjection_coverSheet (universalLabel G) F x' t).symm)
      rw [hσ]
    apply (integralSingularSimplexEquiv (classifyingCoverTop F) p).injective
    refine ContinuousMap.ext fun t => Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg (fun k : C(Simplex p, S) => k t) hσ
    · exact congrFun hs t
  · rintro ⟨σ, γ⟩
    obtain ⟨b, hb, e⟩ := exists_coverArrow_eq (universalLift y) (universalLift_spec y) γ
    let x₀ := transportLift F σ
    let v : Simplex p := FunctionSimplex.stdSimplex.vertex 0
    have h₀ : universalGroupProjection G (transportSheet F x₀ v) =
        universalGroupProjection G b :=
      (classifyingPathProjection_coverSheet (universalLabel G) F x₀ v).trans
        ((congrArg (fun k : C(Simplex p, S) => coverBaseMap (universalLabel G) F (k v))
          (transportSimplex_lift F σ)).trans hb.symm)
    obtain ⟨g, hg⟩ := (universalGroupProjection_fiber b (transportSheet F x₀ v)).mp h₀.symm
    let x := @SMul.smul G _ ((classifyingCoverSingularAction F).action p).toSMul g x₀
    have hσ : transportSimplex F x = σ := by
      refine Eq.trans ?_ (transportSimplex_lift F σ)
      rw [transportSimplex_eq, transportSimplex_eq]
      exact congrArg _ ((classifyingCoverSingularFreeOrbit F).equivariant p g x₀)
    have hs : transportSheet F x v = b := by
      have h := integralSingularSimplexEquiv_natural
        (TopCat.ofHom (classifyingCoverTranslate F g)) p x₀
      exact (congrArg (fun k : C(Simplex p, ClassifyingCover F) => (k v).val.2) h).trans hg
    refine ⟨x, ?_⟩
    have key : ∀ (σ' : C(Simplex p, S)) (b' : UniversalGroupSpace G) hb', σ' = σ → b' = b →
        (⟨σ', coverArrow (universalLabel G) (universalLift y) b' (universalLift_spec y) hb'⟩ :
          CoverSimplex (coverBaseMap (universalLabel G) F) y p) = ⟨σ, γ⟩ := by
      intro σ' b' hb' h₁ h₂
      subst h₁ h₂
      rw [← e]
    exact key _ _ _ hσ hs

def sheetEquiv (y : RealizationModel (groupNerve G)) (p : ℕ) :
    classifyingCoverSingular F _⦋p⦌ ≃ CoverSimplex (coverBaseMap (universalLabel G) F) y p :=
  Equiv.ofBijective _ (sheetSimplex_bijective F y p)

theorem sheetSimplex_face (y : RealizationModel (groupNerve G)) {p : ℕ}
    (x : classifyingCoverSingular F _⦋p+1⦌) (i : Fin (p+2)) :
    sheetSimplex F y ((classifyingCoverSingular F).δ i x) =
      ⟨(sheetSimplex F y x).1.comp (facet i), (sheetSimplex F y x).2.trans
        (singularEdge (coverBaseMap (universalLabel G) F) (sheetSimplex F y x).1
          (FunctionSimplex.stdSimplex.vertex 0) (facet i (FunctionSimplex.stdSimplex.vertex 0)))⟩ := by
  let v : Simplex (p+1) := FunctionSimplex.stdSimplex.vertex 0
  let w : Simplex (p+1) := facet i (FunctionSimplex.stdSimplex.vertex 0)
  have hf : transportSimplex F ((classifyingCoverSingular F).δ i x) =
      (transportSimplex F x).comp (facet i) := by
    rw [transportSimplex, transportSimplex, integralSingularSimplexEquiv_face]
    rfl
  have hd : transportSheet F ((classifyingCoverSingular F).δ i x) (FunctionSimplex.stdSimplex.vertex 0) =
      transportSheet F x w := by
    change _ = transportSheet F x (facet i (FunctionSimplex.stdSimplex.vertex 0))
    rw [transportSheet, transportSheet, integralSingularSimplexEquiv_face]
    rfl
  have edge : singularEdge (coverBaseMap (universalLabel G) F) (transportSimplex F x) v w =
      coverArrow (universalLabel G) (transportSheet F x v) (transportSheet F x w)
        (classifyingPathProjection_coverSheet (universalLabel G) F x v)
        (classifyingPathProjection_coverSheet (universalLabel G) F x w) :=
    (coverArrow_eq (universalLabel G) _ _
      ((simplexSegment v w).map (transportSheet F x).continuous)
      ((simplexSegment v w).map
        ((coverBaseMap (universalLabel G) F).comp (transportSimplex F x)).continuous)
      fun t => (classifyingPathProjection_coverSheet (universalLabel G) F x _).symm).symm
  have key : ∀ (σ σ' : C(Simplex p, S)) (b b' : UniversalGroupSpace G) hb hb', σ = σ' → b = b' →
      (⟨σ, coverArrow (universalLabel G) (universalLift y) b (universalLift_spec y) hb⟩ :
        CoverSimplex (coverBaseMap (universalLabel G) F) y p) =
        ⟨σ', coverArrow (universalLabel G) (universalLift y) b' (universalLift_spec y) hb'⟩ := by
    intro σ σ' b b' hb hb' h₁ h₂
    subst h₁ h₂
    rfl
  have k : (sheetSimplex F y x).2.trans
      (singularEdge (coverBaseMap (universalLabel G) F) (transportSimplex F x) v w) =
      coverArrow (universalLabel G) (universalLift y) (transportSheet F x w) (universalLift_spec y)
        (classifyingPathProjection_coverSheet (universalLabel G) F x w) := by
    rw [edge]
    exact coverArrow_trans (universalLabel G) _ _ _
  refine (key _ _ _ _ _ (classifyingPathProjection_coverSheet (universalLabel G) F x w) hf hd).trans ?_
  exact congrArg (Sigma.mk _) k.symm

def sheetChains (y : RealizationModel (groupNerve G)) (p : ℕ) :
    (CoverSimplex (coverBaseMap (universalLabel G) F) y p →₀ ℂ) ≃ₗ[ℂ]
      ℂ ⊗[ℚ] freeSimplicialChain (classifyingCoverSingular F) p :=
  (Finsupp.domLCongr (sheetEquiv F y p).symm).trans
    (TensorProduct.finsuppScalarRight ℚ ℂ ℂ _).symm

theorem sheetChains_single (y : RealizationModel (groupNerve G)) {p : ℕ}
    (x : classifyingCoverSingular F _⦋p⦌) (c : ℂ) :
    sheetChains F y p (Finsupp.single (sheetSimplex F y x) c) =
      c ⊗ₜ[ℚ] (Finsupp.single x 1 : freeSimplicialChain (classifyingCoverSingular F) p) := by
  change (TensorProduct.finsuppScalarRight ℚ ℂ ℂ _).symm
    (Finsupp.domLCongr (sheetEquiv F y p).symm (Finsupp.single (sheetEquiv F y p x) c)) = _
  rw [Finsupp.domLCongr_single, Equiv.symm_apply_apply,
    TensorProduct.finsuppScalarRight_symm_apply_single]

theorem sheetChains_boundary (y : RealizationModel (groupNerve G)) (p : ℕ)
    (z : CoverSimplex (coverBaseMap (universalLabel G) F) y (p+1) →₀ ℂ) :
    sheetChains F y p (coverBoundary (coverBaseMap (universalLabel G) F) y p z) =
      (freeSimplicialBoundary (classifyingCoverSingular F) p).baseChange ℂ
        (sheetChains F y (p+1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c =>
    obtain ⟨x, rfl⟩ := (sheetSimplex_bijective F y (p+1)).2 a
    have l : coverBoundary (coverBaseMap (universalLabel G) F) y p
        (Finsupp.single (sheetSimplex F y x) c) =
        c • ∑ i : Fin (p+2), (-1 : ℂ)^i.val •
          Finsupp.single (sheetSimplex F y ((classifyingCoverSingular F).δ i x)) 1 := by
      unfold coverBoundary
      rw [Finsupp.linearCombination_single]
      refine congrArg (c • ·) (Finset.sum_congr rfl fun i _ => ?_)
      rw [sheetSimplex_face]
    rw [l, sheetChains_single, LinearMap.baseChange_tmul, freeSimplicialBoundary_single,
      map_smul, map_sum, Finset.smul_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have s : (-1 : ℂ)^i.val = (((-1 : ℚ)^i.val : ℚ) : ℂ) := by
      rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
    rw [map_smul, sheetChains_single, s, ← TensorProduct.smul_tmul, Rat.smul_def,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
      mul_comm]

end SimplexSide

section BaseChange

variable {M M' N W : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup M'] [Module ℚ M']
  [AddCommGroup N] [Module ℚ N] [AddCommGroup W] [Module ℚ W]

theorem baseChange_square {a : M' →ₗ[ℚ] N} {b : M →ₗ[ℚ] M'} {c : W →ₗ[ℚ] N} {d : M →ₗ[ℚ] W}
    (e : a ∘ₗ b = c ∘ₗ d) (w : ℂ ⊗[ℚ] M) :
    a.baseChange ℂ (b.baseChange ℂ w) = c.baseChange ℂ (d.baseChange ℂ w) := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, e, LinearMap.baseChange_comp,
    LinearMap.comp_apply]

theorem baseChange_homotopy_zero {f : M →ₗ[ℚ] W} {g : W →ₗ[ℚ] M} {D : M' →ₗ[ℚ] M}
    {h : M →ₗ[ℚ] M'} (e : g ∘ₗ f = D ∘ₗ h + LinearMap.id) (w : ℂ ⊗[ℚ] M) :
    g.baseChange ℂ (f.baseChange ℂ w) = D.baseChange ℂ (h.baseChange ℂ w) + w := by
  have k := congrArg (fun φ : M →ₗ[ℚ] M => φ.baseChange ℂ w) e
  simpa only [LinearMap.baseChange_comp, LinearMap.baseChange_add, LinearMap.baseChange_id,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] using k

theorem baseChange_homotopy_cycle {f : M →ₗ[ℚ] W} {g : W →ₗ[ℚ] M} {D₀ : M →ₗ[ℚ] N}
    {h₀ : N →ₗ[ℚ] M} {D : M' →ₗ[ℚ] M} {h : M →ₗ[ℚ] M'}
    (e : g ∘ₗ f = h₀ ∘ₗ D₀ + D ∘ₗ h + LinearMap.id) (w : ℂ ⊗[ℚ] M)
    (hw : D₀.baseChange ℂ w = 0) :
    g.baseChange ℂ (f.baseChange ℂ w) = D.baseChange ℂ (h.baseChange ℂ w) + w := by
  have k := congrArg (fun φ : M →ₗ[ℚ] M => φ.baseChange ℂ w) e
  simp only [LinearMap.baseChange_comp, LinearMap.baseChange_add, LinearMap.baseChange_id,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at k
  rw [hw, map_zero, zero_add] at k
  exact k

end BaseChange

section ModelQuasiIso

variable {G : Type} [Group G] {S : TopCat.{0}} (F : S ⟶ classifyingSpace G) {n : ℕ}
  (Q : CoverChainModel F n)

def modelToChains (p : ℕ) :
    (matrixCoverRepFunctor (G:=G)).obj (Q.K.X p) →ₗ[ℚ]
      freeSimplicialChain (classifyingCoverSingular F) p :=
  (Q.equivalence.hom.f p).hom.toLinearMap

def chainsToModel (p : ℕ) :
    freeSimplicialChain (classifyingCoverSingular F) p →ₗ[ℚ]
      (matrixCoverRepFunctor (G:=G)).obj (Q.K.X p) :=
  (Q.equivalence.inv.f p).hom.toLinearMap

def modelDifferential (p : ℕ) :
    (matrixCoverRepFunctor (G:=G)).obj (Q.K.X (p+1)) →ₗ[ℚ]
      (matrixCoverRepFunctor (G:=G)).obj (Q.K.X p) :=
  ((matrixCoverRepFunctor (G:=G)).map (Q.K.d (p+1) p)).hom.toLinearMap

theorem modelToChains_boundary (p : ℕ) :
    modelToChains F Q p ∘ₗ modelDifferential F Q p =
      freeSimplicialBoundary (classifyingCoverSingular F) p ∘ₗ modelToChains F Q (p+1) := by
  refine LinearMap.ext fun w => ?_
  have h := congrArg (fun φ => φ.hom w) (Q.equivalence.hom.comm (p+1) p)
  rw [equivariantSimplicialComplex_d] at h
  exact h.symm

def coverModelHomotopy (p : ℕ) :
    (matrixCoverRepFunctor (G:=G)).obj (Q.K.X p) →ₗ[ℚ]
      (matrixCoverRepFunctor (G:=G)).obj (Q.K.X (p+1)) :=
  (Q.equivalence.homotopyHomInvId.hom p (p+1)).hom.toLinearMap

def coverChainsHomotopy (p : ℕ) :
    freeSimplicialChain (classifyingCoverSingular F) p →ₗ[ℚ]
      freeSimplicialChain (classifyingCoverSingular F) (p+1) :=
  (Q.equivalence.homotopyInvHomId.hom p (p+1)).hom.toLinearMap

theorem coverModelHomotopy_zero :
    chainsToModel F Q 0 ∘ₗ modelToChains F Q 0 =
      modelDifferential F Q 0 ∘ₗ coverModelHomotopy F Q 0 + LinearMap.id := by
  have h := Q.equivalence.homotopyHomInvId.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at h
  refine LinearMap.ext fun w => ?_
  exact congrArg (fun φ => φ.hom w) h

theorem coverModelHomotopy_succ (p : ℕ) :
    chainsToModel F Q (p+1) ∘ₗ modelToChains F Q (p+1) =
      coverModelHomotopy F Q p ∘ₗ modelDifferential F Q p +
        modelDifferential F Q (p+1) ∘ₗ coverModelHomotopy F Q (p+1) + LinearMap.id := by
  have h := Q.equivalence.homotopyHomInvId.comm (p+1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h
  refine LinearMap.ext fun w => ?_
  exact congrArg (fun φ => φ.hom w) h

theorem coverChainsHomotopy_zero :
    modelToChains F Q 0 ∘ₗ chainsToModel F Q 0 =
      freeSimplicialBoundary (classifyingCoverSingular F) 0 ∘ₗ coverChainsHomotopy F Q 0 +
        LinearMap.id := by
  have h := Q.equivalence.homotopyInvHomId.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add,
    equivariantSimplicialComplex_d] at h
  refine LinearMap.ext fun w => ?_
  exact congrArg (fun φ => φ.hom w) h

theorem coverChainsHomotopy_succ (p : ℕ) :
    modelToChains F Q (p+1) ∘ₗ chainsToModel F Q (p+1) =
      coverChainsHomotopy F Q p ∘ₗ freeSimplicialBoundary (classifyingCoverSingular F) p +
        freeSimplicialBoundary (classifyingCoverSingular F) (p+1) ∘ₗ coverChainsHomotopy F Q (p+1) +
        LinearMap.id := by
  have h := Q.equivalence.homotopyInvHomId.comm (p+1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    equivariantSimplicialComplex_d, equivariantSimplicialComplex_d] at h
  refine LinearMap.ext fun w => ?_
  exact congrArg (fun φ => φ.hom w) h

def modelDegreeIso (p : ℕ) : (matrixCoverModelExtended Q).X (p : ℤ) ≅ Q.K.X p :=
  Q.K.extendXIso naturalChainEmbedding (naturalChainEmbedding_apply p)

def modelChains (y : RealizationModel (groupNerve G)) (p : ℕ) :
    ℂ ⊗[ℚ] (matrixCoverRepFunctor (G:=G)).obj (Q.K.X p) →ₗ[ℂ]
      (pathObj y ⟶
        (coverPathChain (universalLabel G) (matrixCoverModelExtended Q)).X (p : ℤ)) :=
  (CategoryTheory.Linear.rightComp ℂ (pathObj y)
    ((coverPathCompleted (universalLabel G)).map (modelDegreeIso F Q p).inv)) ∘ₗ
    modelMap (Q.K.X p) y

theorem modelChains_bijective (y : RealizationModel (groupNerve G)) (p : ℕ) :
    Function.Bijective (modelChains F Q y p) := by
  have h : Function.Bijective (fun m : pathObj y ⟶
      (coverPathCompleted (universalLabel G)).obj (Q.K.X p) =>
      m ≫ (coverPathCompleted (universalLabel G)).map (modelDegreeIso F Q p).inv) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun m => m ≫ (coverPathCompleted (universalLabel G)).map (modelDegreeIso F Q p).hom,
        fun m => by
          simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
            CategoryTheory.Functor.map_id, Category.comp_id],
        fun m => by
          refine (Category.assoc _ _ _).trans ?_
          rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
          exact Category.comp_id _⟩
  exact h.comp (modelMap_bijective (Q.K.X p) y)

theorem modelChains_differential (y : RealizationModel (groupNerve G)) (p : ℕ)
    (w : ℂ ⊗[ℚ] (matrixCoverRepFunctor (G:=G)).obj (Q.K.X (p+1))) :
    modelChains F Q y (p+1) w ≫
        (coverPathChain (universalLabel G) (matrixCoverModelExtended Q)).d ((p+1 : ℕ) : ℤ) p =
      modelChains F Q y p ((modelDifferential F Q p).baseChange ℂ w) := by
  let i₁ := modelDegreeIso F Q (p+1)
  let i₀ := modelDegreeIso F Q p
  have d : (matrixCoverModelExtended Q).d ((p+1 : ℕ) : ℤ) p =
      i₁.hom ≫ Q.K.d (p+1) p ≫ i₀.inv :=
    Q.K.extend_d_eq naturalChainEmbedding (naturalChainEmbedding_apply (p+1))
      (naturalChainEmbedding_apply p)
  have k : i₁.inv ≫ (matrixCoverModelExtended Q).d ((p+1 : ℕ) : ℤ) p =
      Q.K.d (p+1) p ≫ i₀.inv := by
    rw [d]
    exact i₁.inv_hom_id_assoc (Q.K.d (p+1) p ≫ i₀.inv)
  change (modelMap (Q.K.X (p+1)) y w ≫ (coverPathCompleted (universalLabel G)).map i₁.inv) ≫
      (coverPathCompleted (universalLabel G)).map
        ((matrixCoverModelExtended Q).d ((p+1 : ℕ) : ℤ) p) =
    modelMap (Q.K.X p) y ((modelDifferential F Q p).baseChange ℂ w) ≫
      (coverPathCompleted (universalLabel G)).map i₀.inv
  unfold modelDifferential
  rw [modelMap_naturality, Category.assoc, Category.assoc, ← Functor.map_comp, k,
    Functor.map_comp]

theorem coverEvaluation_model (y : RealizationModel (groupNerve G)) (p : ℕ)
    (z : CoverSimplex (coverBaseMap (universalLabel G) F) y p →₀ ℂ) :
    coverEvaluation (coverBaseMap (universalLabel G) F)
        (coverPathChain (universalLabel G) (matrixCoverModelExtended Q))
        (coverChainVertex (universalLabel G) F Q) y p z =
      (modelChains F Q y p ((chainsToModel F Q p).baseChange ℂ (sheetChains F y p z))).f := by
  induction z using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero]
    rfl
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    rfl
  | single a c =>
    obtain ⟨x, rfl⟩ := (sheetSimplex_bijective F y p).2 a
    unfold coverEvaluation
    rw [Finsupp.linearCombination_single, sheetChains_single, LinearMap.baseChange_tmul]
    let i := modelDegreeIso F Q p
    let e := chainsToModel F Q p (Finsupp.single x 1)
    have r : modelChains F Q y p (c ⊗ₜ[ℚ] e) =
        c • (modelTerm (Q.K.X p) y e ≫ (coverPathCompleted (universalLabel G)).map i.inv) :=
      CategoryTheory.Linear.smul_comp _ _ _ c (modelTerm (Q.K.X p) y e) _
    have u : coverVertex Q p x = elementMorphism (Q.K.X p) e ≫ i.inv :=
      elementMorphism_naturality i.inv e
    have v : pathHom (sheetSimplex F y x).2 ≫
        coverChainVertex (universalLabel G) F Q p (sheetSimplex F y x).1 =
        modelTerm (Q.K.X p) y e ≫ (coverPathCompleted (universalLabel G)).map i.inv := by
      have w := coverChainVertex_eq (universalLabel G) F Q (p := p) (transportSimplex F x) x rfl rfl
      change pathHom (sheetSimplex F y x).2 ≫
        coverChainVertex (universalLabel G) F Q p (transportSimplex F x) = _
      rw [w]
      unfold coverVertexChain
      have t : (sheetSimplex F y x).2.trans
          (coverArrow (universalLabel G) (transportSheet F x (FunctionSimplex.stdSimplex.vertex 0))
            (universalBaseVertex G)
            (classifyingPathProjection_coverSheet (universalLabel G) F x _) rfl) = baseArrow y :=
        coverArrow_trans (universalLabel G) _ _ _
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) ((pathHom_trans _ _).symm.trans (congrArg pathHom t))).trans ?_
      rw [u, Functor.map_comp]
      exact ((Category.assoc _ _ _).trans
        (congrArg (pathHom (baseArrow y) ≫ ·) (Category.assoc _ _ _))).symm
    exact (congrArg (fun m => c • Karoubi.Hom.f m) v).trans (congrArg Karoubi.Hom.f r).symm

theorem modelChains_cycle (y : RealizationModel (groupNerve G)) (p : ℕ)
    (w : ℂ ⊗[ℚ] (matrixCoverRepFunctor (G:=G)).obj (Q.K.X (p+1)))
    (hw : modelChains F Q y (p+1) w ≫
      (coverPathChain (universalLabel G) (matrixCoverModelExtended Q)).d ((p+1 : ℕ) : ℤ)
        (((p+1 : ℕ) : ℤ)-1) = 0) :
    (modelDifferential F Q p).baseChange ℂ w = 0 := by
  have e : ((p+1 : ℕ) : ℤ) - 1 = (p : ℤ) := by omega
  rw [e, modelChains_differential] at hw
  exact (modelChains_bijective F Q y p).1 (hw.trans (map_zero _).symm)

theorem universal_isCoverModel_surjective (y : RealizationModel (groupNerve G)) (p : ℕ)
    (w : ℂ ⊗[ℚ] (matrixCoverRepFunctor (G:=G)).obj (Q.K.X p))
    (hw : (chainsToModel F Q p).baseChange ℂ ((modelToChains F Q p).baseChange ℂ w) =
      (modelDifferential F Q p).baseChange ℂ ((coverModelHomotopy F Q p).baseChange ℂ w) + w)
    (hz : (sheetChains F y p).symm ((modelToChains F Q p).baseChange ℂ w) ∈
      coverCycles (coverBaseMap (universalLabel G) F) y p) :
    ∃ z ∈ coverCycles (coverBaseMap (universalLabel G) F) y p,
      ∃ b : pathObj y ⟶
          (coverPathChain (universalLabel G) (matrixCoverModelExtended Q)).X ((p:ℤ)+1),
        coverEvaluation (coverBaseMap (universalLabel G) F)
            (coverPathChain (universalLabel G) (matrixCoverModelExtended Q))
            (coverChainVertex (universalLabel G) F Q) y p z =
          (modelChains F Q y p w).f +
            (b ≫ (coverPathChain (universalLabel G) (matrixCoverModelExtended Q)).d
              ((p:ℤ)+1) p).f := by
  refine ⟨_, hz, modelChains F Q y (p+1) ((coverModelHomotopy F Q p).baseChange ℂ w), ?_⟩
  have d := modelChains_differential F Q y p ((coverModelHomotopy F Q p).baseChange ℂ w)
  refine (coverEvaluation_model F Q y p _).trans ?_
  rw [LinearEquiv.apply_symm_apply, hw, map_add, add_comm]
  exact congrArg (fun m => (modelChains F Q y p w).f + Karoubi.Hom.f m) d.symm

theorem universal_isCoverModel :
    IsCoverModel (coverBaseMap (universalLabel G) F)
      (coverPathChain (universalLabel G) (matrixCoverModelExtended Q))
      (coverChainVertex (universalLabel G) F Q) := by
  refine ⟨fun y p c hc => ?_, fun y p z hz b hb => ?_⟩
  · obtain ⟨w, rfl⟩ := (modelChains_bijective F Q y p).2 c
    cases p with
    | zero =>
      exact universal_isCoverModel_surjective F Q y 0 w
        (baseChange_homotopy_zero (coverModelHomotopy_zero F Q) w) Submodule.mem_top
    | succ p =>
      have dw := modelChains_cycle F Q y p w hc
      refine universal_isCoverModel_surjective F Q y (p+1) w
        (baseChange_homotopy_cycle (coverModelHomotopy_succ F Q p) w dw) ?_
      change coverBoundary (coverBaseMap (universalLabel G) F) y p _ = 0
      apply (sheetChains F y p).injective
      rw [sheetChains_boundary, LinearEquiv.apply_symm_apply, map_zero,
        ← baseChange_square (modelToChains_boundary F Q p), dw, map_zero]
  · obtain ⟨u, rfl⟩ := (modelChains_bijective F Q y (p+1)).2 b
    let x := sheetChains F y p z
    have ix : (chainsToModel F Q p).baseChange ℂ x = (modelDifferential F Q p).baseChange ℂ u := by
      refine (modelChains_bijective F Q y p).1 (Karoubi.hom_ext _ _ ?_)
      exact (coverEvaluation_model F Q y p z).symm.trans
        (hb.trans (congrArg Karoubi.Hom.f (modelChains_differential F Q y p u)))
    have hx : (modelToChains F Q p).baseChange ℂ ((chainsToModel F Q p).baseChange ℂ x) =
        (freeSimplicialBoundary (classifyingCoverSingular F) p).baseChange ℂ
          ((modelToChains F Q (p+1)).baseChange ℂ u) :=
      (congrArg _ ix).trans (baseChange_square (modelToChains_boundary F Q p) u)
    have k : (modelToChains F Q p).baseChange ℂ ((chainsToModel F Q p).baseChange ℂ x) =
        (freeSimplicialBoundary (classifyingCoverSingular F) p).baseChange ℂ
          ((coverChainsHomotopy F Q p).baseChange ℂ x) + x := by
      cases p with
      | zero => exact baseChange_homotopy_zero (coverChainsHomotopy_zero F Q) x
      | succ p =>
        have dx : (freeSimplicialBoundary (classifyingCoverSingular F) p).baseChange ℂ x = 0 := by
          have hz' : coverBoundary (coverBaseMap (universalLabel G) F) y p z = 0 := hz
          exact (sheetChains_boundary F y p z).symm.trans
            ((congrArg _ hz').trans (map_zero _))
        exact baseChange_homotopy_cycle (coverChainsHomotopy_succ F Q p) x dx
    refine ⟨(sheetChains F y (p+1)).symm ((modelToChains F Q (p+1)).baseChange ℂ u -
      (coverChainsHomotopy F Q p).baseChange ℂ x), ?_⟩
    apply (sheetChains F y p).injective
    rw [sheetChains_boundary, LinearEquiv.apply_symm_apply, map_sub, ← hx, k]
    exact add_sub_cancel_left _ _

end ModelQuasiIso

section ModelPush

variable {G : Type} [Group G] {Y : Type} [TopologicalSpace Y]
  (ψ : C(RealizationModel (groupNerve G), Y)) {S : TopCat.{0}} (F : S ⟶ classifyingSpace G) {n : ℕ}
  (Q : CoverChainModel F n)

theorem coverArrow_map (a b : UniversalGroupSpace G) {u v : RealizationModel (groupNerve G)}
    (hu : classifyingPathProjection (universalLabel G) a = u)
    (hv : classifyingPathProjection (universalLabel G) b = v) :
    coverArrow ψ a b (congrArg ψ hu) (congrArg ψ hv) =
      (coverArrow (universalLabel G) a b hu hv).map ψ := by
  subst hu hv
  rfl

theorem coverGroupRingPath_map (a : coverGroupRing G) :
    coverGroupRingPath ψ a =
      (pathLinearMap ψ).map (coverGroupRingPath (universalLabel G) a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact ((pathLinearMap ψ).map_zero _ _).symm
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb]
    exact ((pathLinearMap ψ).map_add).symm
  | single g c =>
    rw [coverGroupRingPath_single, coverGroupRingPath_single]
    have l : coverLoop ψ g = (coverLoop (universalLabel G) g).map ψ :=
      coverArrow_map ψ _ _ rfl (classifyingPathProjection_smul (universalLabel G) g⁻¹ _)
    refine Eq.trans ?_ (pathLinearMap_single ψ _ _).symm
    exact congrArg (fun a : (FundamentalGroupoid.mk (coverBasepoint ψ)) ⟶
      FundamentalGroupoid.mk (coverBasepoint ψ) => Finsupp.single a (c : ℂ)) l

theorem coverPathChain_map (K : ChainComplex (Karoubi (CoverMatrixCategory G)) ℤ) :
    coverPathChain ψ K =
      ((pathProjectiveMap ψ).mapHomologicalComplex (ComplexShape.down ℤ)).obj
        (coverPathChain (universalLabel G) K) := by
  have key : ∀ (E : SingleObj (coverGroupRing G) ⥤ PathLinear Y) [E.Additive],
      E = coverPathFunctor (universalLabel G) ⋙ pathLinearMap ψ →
      (projectiveChainMapFunctor E).obj K =
        ((pathProjectiveMap ψ).mapHomologicalComplex (ComplexShape.down ℤ)).obj
          (coverPathChain (universalLabel G) K) := by
    intro E _ h
    subst h
    rfl
  exact key _ (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ a =>
    heq_of_eq (coverGroupRingPath_map ψ a))

theorem coverChainVertex_isCoverModel :
    IsCoverModel (coverBaseMap ψ F) (coverPathChain ψ (matrixCoverModelExtended Q))
      (coverChainVertex ψ F Q) := by
  refine isCoverModel_map ψ (coverBaseMap (universalLabel G) F)
    (coverPathChain (universalLabel G) (matrixCoverModelExtended Q))
    (coverChainVertex (universalLabel G) F Q) (coverBaseMap ψ F) rfl
    (coverChainVertex_isVertexChain (universalLabel G) F Q).1
    (fun j hj => (coverPathCompleted (universalLabel G)).map_isZero
      (matrixCoverModelExtended_bounded Q j (Or.inl hj)))
    (universal_isCoverModel F Q) _ (coverPathChain_map ψ _) _ fun p σ => ?_
  refine Karoubi.hom_ext _ _ ?_
  let x := transportLift F σ
  let e := transportSheet F x (FunctionSimplex.stdSimplex.vertex 0)
  have hu : classifyingPathProjection (universalLabel G) e =
      coverBaseMap (universalLabel G) F (σ (FunctionSimplex.stdSimplex.vertex 0)) :=
    (classifyingPathProjection_coverSheet (universalLabel G) F x _).trans
      (congrArg (fun k : C(Simplex p, S) =>
        coverBaseMap (universalLabel G) F (k (FunctionSimplex.stdSimplex.vertex 0)))
        (transportSimplex_lift F σ))
  have m : (coverChainVertex ψ F Q p σ).f =
      (pathHom ((coverArrow (universalLabel G) e (universalBaseVertex G) hu rfl).map ψ)).f ≫
        (coverPathFunctor ψ).mapMat_.map (coverVertex Q p x).f := by
    rw [← coverArrow_map ψ e (universalBaseVertex G) hu rfl]
    exact congrArg ((pathHom (coverArrow ψ e (universalBaseVertex G) (congrArg ψ hu) rfl)).f ≫ ·)
      (Category.id_comp _)
  have m' : ((pathProjectiveMap ψ).map (coverChainVertex (universalLabel G) F Q p σ)).f =
      (pathHom ((coverArrow (universalLabel G) e (universalBaseVertex G) hu rfl).map ψ)).f ≫
        (coverPathFunctor ψ).mapMat_.map (coverVertex Q p x).f := by
    change (pathLinearMap ψ).mapMat_.map ((pathHom (coverArrow (universalLabel G) e
      (universalBaseVertex G) hu rfl)).f ≫ 𝟙 _ ≫
        (coverPathFunctor (universalLabel G)).mapMat_.map (coverVertex Q p x).f) = _
    refine (congrArg (pathLinearMap ψ).mapMat_.map (congrArg ((pathHom (coverArrow (universalLabel G)
      e (universalBaseVertex G) hu rfl)).f ≫ ·) (Category.id_comp _))).trans ?_
    refine ((pathLinearMap ψ).mapMat_.map_comp _ _).trans ?_
    exact congrArg₂ (· ≫ ·) (mapMat_pathHom ψ _)
      (Mat_.hom_ext _ _ fun i j => (coverGroupRingPath_map ψ _).symm)
  rw [Karoubi.comp_f, Karoubi.comp_f, Karoubi.comp_f, Karoubi.eqToHom_f, Karoubi.eqToHom_f]
  refine m.trans (m'.symm.trans ?_)
  have c := Karoubi.comp_p ((pathProjectiveMap ψ).map (coverChainVertex (universalLabel G) F Q p σ))
  change _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫
    ((pathProjectiveMap ψ).map (coverChainVertex (universalLabel G) F Q p σ)).f ≫
      Karoubi.p ((((pathProjectiveMap ψ).mapHomologicalComplex (ComplexShape.down ℤ)).obj
        (coverPathChain (universalLabel G) (matrixCoverModelExtended Q))).X p) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  exact c.symm

end ModelPush

section Collared

open ManifoldCollar

variable {G : Type} [Group G] {Y : Type} [TopologicalSpace Y]
  (ψ : C(RealizationModel (groupNerve G), Y))
  {W : TopCat.{0}} [T2Space W] [CompactSpace W] [SecondCountableTopology W]
  {A : Set W} (K : ManifoldCollar W A) {n : ℕ}
  [ChartedSpace (Fin n → ℝ) A] [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))]
  (D : CollaredFundamentalCycle (W:=W) (A:=A) n) (F : W ⟶ classifyingSpace G)
  (M : ClosedOrientedManifold n) (h : M.space ≅ TopCat.of A)

include K D in
theorem exists_collaredPathPair
    (w : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of A)) (n+1))
    (hw : freeSimplicialMap (TopCat.toSSet.map h.hom) n M.fundamentalFreeCycle =
      oaiIntegralChainToRationalFree (TopCat.of A) n D.edge +
        freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of A)) n w)
    (z : ∀ p : ℕ, Chains ℤ W p) (y : ∀ p : ℕ, Chains ℤ M.space p)
    (hz : z (n+1) = D.chain) (hy : Chains.push ℤ h.hom.hom n (y n) = D.edge) :
    ∃ (B C : ChainComplex (Karoubi (PathMatrix Y)) ℤ) (g : B ⟶ C)
      (v : ∀ (p : ℕ) (σ : C(Simplex p, W)),
        pathObj (coverBaseMap ψ F (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ C.X p)
      (u : ∀ (p : ℕ) (σ : C(Simplex p, M.space)),
        pathObj (coverBaseMap ψ F ((h.hom ≫ singularSubspaceIncl A).hom
          (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ B.X p)
      (pair : VertexPair (coverBaseMap ψ F) (h.hom ≫ singularSubspaceIncl A).hom C v B u g),
      (∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → IsZero (B.X i)) ∧
      (∀ i : ℤ, i < 0 ∨ ((n+1 : ℕ) : ℤ) < i → IsZero (C.X i)) ∧
      (∀ hb, IsNondegeneratePair pair ((n+1 : ℕ) : ℤ) z y hb) ∧
      IsCoverModel (coverBaseMap ψ F) C v ∧
      IsCoverModel ((coverBaseMap ψ F).comp (h.hom ≫ singularSubspaceIncl A).hom) B u := by
  let j := h.hom ≫ singularSubspaceIncl A
  let d := coverAdjoint G
  obtain ⟨P⟩ := matrixCoverModel_exists M (j ≫ F)
  obtain ⟨Q,g₀,hg,hzc,hc,hnd,hsplit⟩ := exists_collaredRelativePoincareStructure K D F M h w hw P
  let X := matrixCoverModelExtended P
  let Z := matrixCoverModelExtended Q
  let g : X ⟶ Z := HomologicalComplex.extendMap g₀ naturalChainEmbedding
  let TW := classifyingCoverSingularFreeOrbit F
  let TM := classifyingCoverSingularFreeOrbit (j ≫ F)
  let LM := matrixCoverEquivariantPath P
  let LW := matrixCoverEquivariantPath Q
  let a := TopCat.toSSet.map (classifyingCoverMap F j)
  let ha := classifyingCoverMap_simplicialEquivariant F j
  let b := TopCat.toSSet.map j
  have hsq : a ≫ classifyingCoverSingularProjection F =
      classifyingCoverSingularProjection (j ≫ F) ≫ b :=
    classifyingCoverMap_simplicialSquare F j
  let w' := freeSimplicialMap (TopCat.toSSet.map h.inv) (n+1) w
  let z' := oaiIntegralChainToRationalFree M.space n (y n)
  let c' := oaiIntegralChainToRationalFree W (n+1) D.chain
  have hcomp : freeSimplicialMap b (n+1) w' =
      freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) (n+1) w := by
    have e : h.inv ≫ j = singularSubspaceIncl A := Iso.inv_hom_id_assoc h _
    have e' : TopCat.toSSet.map h.inv ≫ b = TopCat.toSSet.map (singularSubspaceIncl A) := by
      rw [← TopCat.toSSet.map_comp, e]
    exact freeSimplicialMap_of_comp _ _ _ e' (n+1) w
  have hfund : M.fundamentalFreeCycle =
      z' + freeSimplicialBoundary (TopCat.toSSet.obj M.space) n w' := by
    have e : TopCat.toSSet.map h.hom ≫ TopCat.toSSet.map h.inv = 𝟙 _ := by
      rw [← TopCat.toSSet.map_comp, h.hom_inv_id, CategoryTheory.Functor.map_id]
    have i := congrArg (freeSimplicialMap (TopCat.toSSet.map h.inv) n) hw
    rw [map_add, ← freeSimplicialMap_boundary] at i
    have l : freeSimplicialMap (TopCat.toSSet.map h.inv) n
        (freeSimplicialMap (TopCat.toSSet.map h.hom) n M.fundamentalFreeCycle) =
        M.fundamentalFreeCycle := by
      rw [freeSimplicialMap_of_comp _ _ _ e n]
      simp only [freeSimplicialMap]
      exact Finsupp.sum_single _
    have r : freeSimplicialMap (TopCat.toSSet.map h.inv) n
        (oaiIntegralChainToRationalFree (TopCat.of A) n D.edge) = z' := by
      rw [← oaiIntegralChainToRationalFree_map, ← hy, OAI.Topology.SingularHomology.push_comp]
      have : h.inv.hom.comp h.hom.hom = ContinuousMap.id M.space :=
        congrArg TopCat.Hom.hom h.hom_inv_id
      rw [this, push_id]
    rw [l, r] at i
    exact i
  have hz' : ∀ k, ∀ e : n = k+1,
      freeSimplicialBoundary (TopCat.toSSet.obj M.space) k (e ▸ z') = 0 := by
    intro k e
    subst e
    change freeSimplicialBoundary (TopCat.toSSet.obj M.space) k z' = 0
    have i := congrArg (freeSimplicialBoundary (TopCat.toSSet.obj M.space) k) hfund
    have j' : freeSimplicialBoundary (TopCat.toSSet.obj M.space) k M.fundamentalFreeCycle = 0 :=
      M.fundamentalFreeCycle_cycle k rfl
    rw [map_add, freeSimplicialBoundary_sq_zero, add_zero, j'] at i
    exact i.symm
  have hc' : freeSimplicialBoundary (TopCat.toSSet.obj W) n c' = freeSimplicialMap b n z' := by
    change _ = freeSimplicialMap (TopCat.toSSet.map j) n
      (oaiIntegralChainToRationalFree M.space n (y n))
    rw [oaiIntegralChainToRationalFree_boundary, D.edge_eq, ← hy,
      OAI.Topology.SingularHomology.push_comp,
      ← oaiIntegralChainToRationalFree_map]
    rfl
  let s := relativeSymmetricStructureOfCoverCycle d coverUniqueHalf TW TM LW LM g a b ha hsq hg n
    (c' + freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) (n+1) w)
    M.fundamentalFreeCycle hzc hc
  let s' := relativeSymmetricStructureOfCoverCycle d coverUniqueHalf TW TM LW LM g a b ha hsq hg n
    c' z' hz' hc'
  let η := AdditiveAdjoint.averageGradedPairing d coverUniqueHalf X ((n+1 : ℕ) : ℤ)
    (projectiveDiagonal (classifyingCoverSingularAction (j ≫ F)) d LM TM (n+1) w')
  have hnd' : AdditiveAdjoint.relativeSymmetricNondegenerate d s' := by
    refine (AdditiveAdjoint.relativeSymmetricNondegenerate_iff_of_boundary d s' s η ?_ ?_).mpr hnd
    · have e : relativeBoundaryDiagonal d TM LM n M.fundamentalFreeCycle =
          relativeBoundaryDiagonal d TM LM n z' +
            AdditiveAdjoint.pairingBoundary d X ((n+1 : ℕ) : ℤ)
              (projectiveDiagonal (classifyingCoverSingularAction (j ≫ F)) d LM TM (n+1) w') := by
        funext t
        have k := projectiveDiagonal_boundary (classifyingCoverSingularAction (j ≫ F)) d LM TM n w'
          ⟨t.val, by have := t.property; omega⟩
        have l : projectiveDiagonal (classifyingCoverSingularAction (j ≫ F)) d LM TM n
              M.fundamentalFreeCycle =
            projectiveDiagonal (classifyingCoverSingularAction (j ≫ F)) d LM TM n z' +
              projectiveDiagonal (classifyingCoverSingularAction (j ≫ F)) d LM TM n
                (freeSimplicialBoundary (TopCat.toSSet.obj M.space) n w') := by
          rw [hfund]
          exact coverProjectiveDiagonal_add (j ≫ F) P LM n _ _
        exact (congrFun l ⟨t.val, by have := t.property; omega⟩).trans
          (congrArg (_ + ·) k.symm)
      change AdditiveAdjoint.averageGradedPairing d coverUniqueHalf X (((n+1 : ℕ) : ℤ)-1)
          (relativeBoundaryDiagonal d TM LM n M.fundamentalFreeCycle) =
        AdditiveAdjoint.averageGradedPairing d coverUniqueHalf X (((n+1 : ℕ) : ℤ)-1)
          (relativeBoundaryDiagonal d TM LM n z') +
        AdditiveAdjoint.pairingBoundary d X ((n+1 : ℕ) : ℤ) η
      rw [e, map_add, AdditiveAdjoint.averageGradedPairing_boundary]
    · have e : projectiveDiagonal (classifyingCoverSingularAction F) d LW TW (n+1)
            (c' + freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) (n+1) w) =
          projectiveDiagonal (classifyingCoverSingularAction F) d LW TW (n+1) c' +
            AdditiveAdjoint.pushPairing d g ((n+1 : ℕ) : ℤ)
              (projectiveDiagonal (classifyingCoverSingularAction (j ≫ F)) d LM TM (n+1) w') := by
        refine (coverProjectiveDiagonal_add F Q LW (n+1) _ _).trans (congrArg (_ + ·) ?_)
        rw [← hcomp, ← projectiveDiagonal_pull (classifyingCoverSingularAction F) d LW TW a ha TM b
          hsq (n+1) w', ← hg]
        exact projectiveDiagonal_push (classifyingCoverSingularAction (j ≫ F)) d LM TM g (n+1) w'
      change AdditiveAdjoint.averageGradedPairing d coverUniqueHalf Z ((n+1 : ℕ) : ℤ)
          (projectiveDiagonal (classifyingCoverSingularAction F) d LW TW (n+1)
            (c' + freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) (n+1) w)) =
        AdditiveAdjoint.averageGradedPairing d coverUniqueHalf Z ((n+1 : ℕ) : ℤ)
          (projectiveDiagonal (classifyingCoverSingularAction F) d LW TW (n+1) c') +
        AdditiveAdjoint.pushPairing d g ((n+1 : ℕ) : ℤ) η
      rw [e, map_add, AdditiveAdjoint.averageGradedPairing_push]
  have hXb : AdditiveAdjoint.boundedProjectiveChain X := ⟨0,n,matrixCoverModelExtended_bounded P⟩
  have hZb : AdditiveAdjoint.boundedProjectiveChain Z :=
    ⟨0,((n+1 : ℕ) : ℤ),matrixCoverModelExtended_bounded Q⟩
  let T := AdditiveAdjoint.relativePoincarePairOfNondegenerate d s' hXb hZb hnd'
  let q := mapSymmetricPoincarePair (coverPathFunctor ψ) (singleObjAdjointData (coverGroupRing G))
    (pathLinearAdjoint Y) (coverPathFunctor_adj ψ) T
  have hq : AdditiveAdjoint.relativeSymmetricNondegenerate (pathMatrixAdjoint Y)
      q.relativeStructure :=
    ⟨⟨⟨_, q.boundaryInverse, q.boundaryFormInv, q.boundaryInvForm⟩, rfl⟩,
      ⟨⟨q.relativeForm, q.relativeInverse, q.relativeFormInv, q.relativeInvForm⟩,
        q.relativeFormula⟩⟩
  have pair : VertexPair (coverBaseMap ψ F) j.hom (coverPathChain ψ Z) (coverChainVertex ψ F Q)
      (coverPathChain ψ X) (coverChainVertex ψ (j ≫ F) P)
      ((projectiveChainMapFunctor (coverPathFunctor ψ)).map g) := by
    refine ⟨coverChainVertex_isVertexChain ψ F Q, coverChainVertex_isVertexChain ψ (j ≫ F) P,
      fun i => ?_, fun p σ => ?_⟩
    · have : IsSplitMono (g.f i) := hsplit i
      change IsSplitMono ((coverPathCompleted ψ).map (g.f i))
      infer_instance
    · let x := transportLift (j ≫ F) σ
      have hx : transportSimplex (j ≫ F) x = σ := transportSimplex_lift (j ≫ F) σ
      have n₁ : integralSingularSimplexEquiv (classifyingCoverTop F) p (a.app _ x) =
          (classifyingCoverMap F j).hom.comp
            (integralSingularSimplexEquiv (classifyingCoverTop (j ≫ F)) p x) :=
        integralSingularSimplexEquiv_natural (classifyingCoverMap F j) p x
      have l : transportSimplex F (a.app _ x) = j.hom.comp σ := by
        rw [← hx]
        unfold transportSimplex
        rw [n₁]
        rfl
      have m : transportSheet F (a.app _ x) = transportSheet (j ≫ F) x := by
        unfold transportSheet
        rw [n₁]
        rfl
      have vx : coverVertex P p x ≫ g.f p = coverVertex Q p (a.app _ x) := by
        have k := congrArg (fun L : EquivariantProjectiveChainMap
            (classifyingCoverSingularAction ((h.hom ≫ singularSubspaceIncl A) ≫ F))
            (coverAdjoint G) (matrixCoverModelExtended Q) =>
          (⟨L.unit, L.vertex p x⟩ : Σ U : Karoubi (CoverMatrixCategory G),
            U ⟶ (matrixCoverModelExtended Q).X p)) hg
        exact eq_of_heq (Sigma.mk.inj_iff.mp k).2
      have e₁ : coverBaseMap ψ F (transportSimplex F (a.app _ x)
            (FunctionSimplex.stdSimplex.vertex 0)) =
          coverBaseMap ψ F ((j.hom.comp σ) (FunctionSimplex.stdSimplex.vertex 0)) := by rw [l]
      rw [coverChainVertex_eq ψ F Q _ (a.app _ x) l e₁]
      change _ = coverVertexChain ψ (j ≫ F) P x _ ≫ (coverPathCompleted ψ).map (g.f p)
      unfold coverVertexChain
      rw [← vx, Functor.map_comp]
      simp only [Category.assoc]
      refine congrArg (· ≫ _) (congrArg pathHom ?_)
      exact coverArrow_congr ψ (congrArg (fun k => k (FunctionSimplex.stdSimplex.vertex 0)) m) rfl _ _
  refine ⟨_, _, _, _, _, pair, fun i hi => ?_, fun i hi => ?_, fun hb => ?_,
    coverChainVertex_isCoverModel ψ F Q, coverChainVertex_isCoverModel ψ (j ≫ F) P⟩
  · exact (coverPathCompleted ψ).map_isZero (matrixCoverModelExtended_bounded P i hi)
  · exact (coverPathCompleted ψ).map_isZero (matrixCoverModelExtended_bounded Q i hi)
  have hm : ((n+1 : ℕ) : ℤ)-1 = (n : ℤ) := by omega
  refine (AdditiveAdjoint.relativeSymmetricNondegenerate_iff_of_boundary (pathMatrixAdjoint Y)
    q.relativeStructure (vertexStructure pair _ z y hb) 0 ?_ ?_).mp hq
  · rw [map_zero, add_zero]
    change AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y) _ (coverPathChain ψ X)
        (((n+1 : ℕ) : ℤ)-1)
        (cycleDiagonal (coverBaseMap ψ (j ≫ F)) (coverPathChain ψ X)
          (coverChainVertex ψ (j ≫ F) P) (((n+1 : ℕ) : ℤ)-1) y) =
      mapGradedPairing (coverPathFunctor ψ) (singleObjAdjointData (coverGroupRing G))
        (pathLinearAdjoint Y) (coverPathFunctor_adj ψ) X (((n+1 : ℕ) : ℤ)-1)
        (AdditiveAdjoint.averageGradedPairing d coverUniqueHalf X (((n+1 : ℕ) : ℤ)-1)
          (relativeBoundaryDiagonal d TM LM n z'))
    rw [coverMapGradedPairing_average]
    exact congrArg _ (coverRelativeBoundaryDiagonal_transport ψ (j ≫ F) P n _ hm y).symm
  · rw [map_zero, add_zero]
    change AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y) _ (coverPathChain ψ Z)
        ((n+1 : ℕ) : ℤ)
        (cycleDiagonal (coverBaseMap ψ F) (coverPathChain ψ Z) (coverChainVertex ψ F Q)
          ((n+1 : ℕ) : ℤ) z) =
      mapGradedPairing (coverPathFunctor ψ) (singleObjAdjointData (coverGroupRing G))
        (pathLinearAdjoint Y) (coverPathFunctor_adj ψ) Z ((n+1 : ℕ) : ℤ)
        (AdditiveAdjoint.averageGradedPairing d coverUniqueHalf Z ((n+1 : ℕ) : ℤ)
          (projectiveDiagonal (classifyingCoverSingularAction F) d LW TW (n+1) c'))
    rw [coverMapGradedPairing_average]
    refine congrArg _ ?_
    have k := coverDiagonal_transport ψ F Q (n+1) z
    rw [hz] at k
    exact k.symm

end Collared

end Novikov

end
