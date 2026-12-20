module

public import Novikov.TransverseAdFaces
public import Novikov.TransverseAdCoverMap
public import Novikov.TransverseAdPairing
public import Novikov.GoodSimplex
public import Novikov.InducedSpectrum
public import Novikov.OrbitProjectiveSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
  Opposite OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped Simplicial ContDiff

namespace Novikov

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] (g : C(Y, Y'))
variable {q k m : ℕ}

def pathInAt {y : Y} {y' : Y'} (h : y' = g y) :
    pathObj y' ⟶ (pathProjectiveMap g).obj (pathObj y) :=
  eqToHom (congrArg pathObj h) ≫ pathIn g y

theorem pathInAt_rfl (y : Y) : pathInAt g (rfl : g y = g y) = pathIn g y :=
  Category.id_comp _

theorem pathInAt_eqToHom {y₁ y₂ : Y} {y' : Y'} (h : y' = g y₁) (e : y₁ = y₂) :
    pathInAt g h ≫ (pathProjectiveMap g).map (eqToHom (congrArg pathObj e)) =
      pathInAt g (h.trans (congrArg g e)) := by
  subst e
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]

theorem eqToHom_pathInAt {y : Y} {y₁ y₂ : Y'} (h : y₂ = g y) (e : y₁ = y₂) :
    eqToHom (congrArg pathObj e) ≫ pathInAt g h = pathInAt g (e.trans h) := by
  subst e
  exact Category.id_comp _

theorem karoubiHom_heq {C : Type*} [Category* C] {P P' R R' : Karoubi C} (hP : P = P')
    (hR : R = R') {f : P ⟶ R} {f' : P' ⟶ R'} (h : HEq f.f f'.f) : HEq f f' := by
  subst hP
  subst hR
  exact heq_of_eq (Karoubi.hom_ext _ _ (eq_of_heq h))

theorem pathInAt_comp_f_heq {y : Y} {y' : Y'} (h : y' = g y) {P : Karoubi (PathMatrix Y)}
    (v : pathObj y ⟶ P) : HEq (pathInAt g h ≫ (pathProjectiveMap g).map v).f
      ((pathProjectiveMap g).map v).f := by
  subst h
  rw [pathInAt_rfl]
  exact heq_of_eq (Category.id_comp _)

theorem pathProjectiveMap_id_map_f {P R : Karoubi (PathMatrix Y)} (v : P ⟶ R) :
    HEq ((pathProjectiveMap (ContinuousMap.id Y)).map v).f v.f := by
  refine heq_of_eq (funext fun i => funext fun j => ?_)
  refine (Functor.congr_hom (pathLinearMap_id (Y := Y)) (v.f i j)).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem pathProjectiveMap_id_obj (P : Karoubi (PathMatrix Y)) :
    (pathProjectiveMap (ContinuousMap.id Y)).obj P = P := by
  refine Karoubi.ext (P := (pathProjectiveMap (ContinuousMap.id Y)).obj P) (Q := P) rfl ?_
  erw [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact eq_of_heq (pathProjectiveMap_id_map_f ⟨P.p, by simp [P.idem]⟩)

theorem pathProjectiveMap_comp_map_f {Y'' : Type} [TopologicalSpace Y''] (g' : C(Y', Y''))
    {P R : Karoubi (PathMatrix Y)} (v : P ⟶ R) :
    HEq ((pathProjectiveMap (g'.comp g)).map v).f
      ((pathProjectiveMap g').map ((pathProjectiveMap g).map v)).f := by
  refine heq_of_eq (funext fun i => funext fun j => ?_)
  refine (Functor.congr_hom (pathLinearMap_comp g g') (v.f i j)).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem pathProjectiveMap_comp_obj {Y'' : Type} [TopologicalSpace Y''] (g' : C(Y', Y''))
    (P : Karoubi (PathMatrix Y)) :
    (pathProjectiveMap (g'.comp g)).obj P =
      (pathProjectiveMap g').obj ((pathProjectiveMap g).obj P) := by
  refine Karoubi.ext (P := (pathProjectiveMap (g'.comp g)).obj P)
    (Q := (pathProjectiveMap g').obj ((pathProjectiveMap g).obj P)) rfl ?_
  erw [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact eq_of_heq (pathProjectiveMap_comp_map_f g g' ⟨P.p, by simp [P.idem]⟩)

theorem mapMat_adj {M N : PathMatrix Y} (a : M ⟶ N) :
    (pathLinearMap g).mapMat_.map ((pathMatrixAdjoint Y).adj M N a) =
      (pathMatrixAdjoint Y').adj _ _ ((pathLinearMap g).mapMat_.map a) := by
  funext i j
  exact pathLinearMap_adj g (a j i)

abbrev pathMapPairing {P R : Karoubi (PathMatrix Y)}
    (x : (pathMatrixAdjoint Y).projectiveDualObj P ⟶ R) :
    (pathMatrixAdjoint Y').projectiveDualObj ((pathProjectiveMap g).obj P) ⟶
      (pathProjectiveMap g).obj R :=
  mapProjectivePairing (pathLinearMap g) (pathLinearAdjoint Y) (pathLinearAdjoint Y')
    (fun a => pathLinearMap_adj g a) x

section Diagonal

variable {Z : Type} [TopologicalSpace Z] (f : C(Z, Y))
  (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
  (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
    pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)

abbrev pushedVertex (p : ℕ) (σ : C(Simplex p, Z)) :
    pathObj ((g.comp f) (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶
      (((pathProjectiveMap g).mapHomologicalComplex (ComplexShape.down ℤ)).obj K).X p :=
  pathIn g (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ≫ (pathProjectiveMap g).map (v p σ)

theorem pathMapPairing_diagonalTerm (i j : ℕ) (σ : C(Simplex (i+j), Z)) :
    pathMapPairing g (diagonalTerm f K v i j σ) =
      diagonalTerm (g.comp f)
        (((pathProjectiveMap g).mapHomologicalComplex (ComplexShape.down ℤ)).obj K)
        (pushedVertex g f K v) i j σ := by
  refine Karoubi.hom_ext _ _ ?_
  refine (mapProjectivePairing_f _ _ _ _ _).trans ?_
  have e : ∀ (p : ℕ) (τ : C(Simplex p, Z)), (pushedVertex g f K v p τ).f =
      (pathLinearMap g).mapMat_.map (v p τ).f := fun p τ => Category.id_comp _
  change (pathLinearMap g).mapMat_.map
      ((pathMatrixAdjoint Y).adj _ _ (v i (σ.comp (frontFace i j))).f ≫
        𝟙 _ ≫ (pathHom (singularEdge f σ
          (frontFace i j (FunctionSimplex.stdSimplex.vertex 0))
          (backFace i j (FunctionSimplex.stdSimplex.vertex 0)))).f ≫
        (v j (σ.comp (backFace i j))).f) =
    (pathMatrixAdjoint Y').adj _ _ (pushedVertex g f K v i (σ.comp (frontFace i j))).f ≫
      𝟙 _ ≫ (pathHom (singularEdge (g.comp f) σ
        (frontFace i j (FunctionSimplex.stdSimplex.vertex 0))
        (backFace i j (FunctionSimplex.stdSimplex.vertex 0)))).f ≫
      (pushedVertex g f K v j (σ.comp (backFace i j))).f
  rw [e, e]
  erw [Category.id_comp, Category.id_comp]
  erw [(pathLinearMap g).mapMat_.map_comp, (pathLinearMap g).mapMat_.map_comp, mapMat_adj]
  refine congrArg (CategoryStruct.comp _) (congrArg (fun t => CategoryStruct.comp t
    ((pathLinearMap g).mapMat_.map (v j (σ.comp (backFace i j))).f)) ?_)
  exact mapMat_pathHom g _

theorem mapGradedPairing_cycleDiagonal (n : ℤ) (z : ∀ p : ℕ, Chains ℤ Z p) :
    mapGradedPairing (pathLinearMap g) (pathLinearAdjoint Y) (pathLinearAdjoint Y')
        (fun a => pathLinearMap_adj g a) K n (cycleDiagonal f K v n z) =
      cycleDiagonal (g.comp f)
        (((pathProjectiveMap g).mapHomologicalComplex (ComplexShape.down ℤ)).obj K)
        (pushedVertex g f K v) n z := by
  funext t
  obtain ⟨⟨a, b⟩, hq⟩ := t
  change a + b = n at hq
  change pathMapPairing g (cycleDiagonal f K v n z ⟨(a, b), hq⟩) = _
  have zero : ∀ {P R : Karoubi (PathMatrix Y)},
      pathMapPairing g (0 : (pathMatrixAdjoint Y).projectiveDualObj P ⟶ R) = 0 := fun {P R} =>
    map_zero (mapProjectivePairingHom (pathLinearMap g) (pathLinearAdjoint Y)
      (pathLinearAdjoint Y') (fun a => pathLinearMap_adj g a) P R)
  by_cases hab : 0 ≤ a ∧ 0 ≤ b
  swap
  · rw [cycleDiagonal_neg f K v n z ⟨(a, b), hq⟩ hab,
      cycleDiagonal_neg _ _ _ n z ⟨(a, b), hq⟩ hab]
    exact zero
  obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le hab.1
  obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hab.2
  rw [cycleDiagonal_apply f K v n z a' b' (a'+b') rfl hq,
    cycleDiagonal_apply _ _ _ n z a' b' (a'+b') rfl hq]
  change pathMapPairing g (Finsupp.linearCombination ℤ (diagonalTerm f K v a' b') (z (a'+b'))) =
    Finsupp.linearCombination ℤ (diagonalTerm (g.comp f) _ (pushedVertex g f K v) a' b') (z (a'+b'))
  generalize z (a'+b') = c
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; exact zero
  | add x y hx hy =>
    rw [map_add, map_add]
    exact ((mapProjectivePairingHom _ _ _ (fun a => pathLinearMap_adj g a) _ _).map_add _ _).trans
      (congrArg₂ (· + ·) hx hy)
  | single σ c =>
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    exact ((mapProjectivePairingHom _ _ _ (fun a => pathLinearMap_adj g a) _ _).map_zsmul _ _).trans
      (congrArg (fun t => c • t) (pathMapPairing_diagonalTerm g f K v a' b' σ))

theorem mapGradedPairing_half (n : ℤ)
    (p : AdditiveAdjoint.GradedPairing (pathMatrixAdjoint Y) K n) :
    mapGradedPairing (pathLinearMap g) (pathLinearAdjoint Y) (pathLinearAdjoint Y')
        (fun a => pathLinearMap_adj g a) K n
        (AdditiveAdjoint.halfPairing (pathMatrixAdjoint Y)
          (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) K n p) =
      AdditiveAdjoint.halfPairing (pathMatrixAdjoint Y')
        (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y')) _ n
        (mapGradedPairing (pathLinearMap g) (pathLinearAdjoint Y) (pathLinearAdjoint Y')
          (fun a => pathLinearMap_adj g a) K n p) := by
  refine (AdditiveAdjoint.gradedPairingUniqueHalf (pathMatrixAdjoint Y')
    (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y')) _ n).injective ?_
  refine ((map_add _ _ _).symm.trans (congrArg _
    (AdditiveAdjoint.halfPairing_double _ _ _ _ _))).trans
      (AdditiveAdjoint.halfPairing_double _ _ _ _ _).symm

theorem mapGradedPairing_average (n : ℤ)
    (p : AdditiveAdjoint.GradedPairing (pathMatrixAdjoint Y) K n) :
    mapGradedPairing (pathLinearMap g) (pathLinearAdjoint Y) (pathLinearAdjoint Y')
        (fun a => pathLinearMap_adj g a) K n
        (AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y)
          (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) K n p) =
      AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y')
        (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y')) _ n
        (mapGradedPairing (pathLinearMap g) (pathLinearAdjoint Y) (pathLinearAdjoint Y')
          (fun a => pathLinearMap_adj g a) K n p) := by
  refine (mapGradedPairing_half g K n _).trans (congrArg (AdditiveAdjoint.halfPairing
    (pathMatrixAdjoint Y') (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y')) _ n) ?_)
  refine (map_add _ _ _).trans (congrArg (_ + ·) ?_)
  exact mapGradedPairing_transpose _ _ _ _ K n p

end Diagonal

theorem ThomSpace.map_continuousMap_id (t : ThomSpace q k Y) :
    ThomSpace.map (ContinuousMap.id Y) t = t := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  rcases a with p | u <;> rfl

theorem ThomSpace.map_continuousMap_comp {Y'' : Type} [TopologicalSpace Y''] (g' : C(Y', Y''))
    (t : ThomSpace q k Y) :
    ThomSpace.map (g'.comp g) t = ThomSpace.map g' (ThomSpace.map g t) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  rcases a with p | u <;> rfl

theorem zeroSet_map (τ : C(Simplex m, ThomSpace q k Y)) {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) :
    zeroSet ((ThomSpace.map g).comp τ) F = zeroSet τ F :=
  Set.ext fun x => by
    change ThomSpace.height (ThomSpace.map g (τ (simplexFace F x))) = 0 ↔
      ThomSpace.height (τ (simplexFace F x)) = 0
    rw [ThomSpace.height_map]

def zeroMapForward (τ : C(Simplex m, ThomSpace q k Y)) {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) :
    C(zeroSet ((ThomSpace.map g).comp τ) F, zeroSet τ F) :=
  ⟨fun x => ⟨x.1, (zeroSet_map g τ F) ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩

def zeroMapBackward (τ : C(Simplex m, ThomSpace q k Y)) {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) :
    C(zeroSet τ F, zeroSet ((ThomSpace.map g).comp τ) F) :=
  ⟨fun x => ⟨x.1, (zeroSet_map g τ F).symm ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem zeroLabel_map (τ : C(Simplex m, ThomSpace q k Y)) {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (x : zeroSet ((ThomSpace.map g).comp τ) F) :
    zeroLabel ((ThomSpace.map g).comp τ) F x = g (zeroLabel τ F (zeroMapForward g τ F x)) := by
  have h : ThomSpace.height (τ (simplexFace F x.1)) = 0 := (zeroMapForward g τ F x).2
  have key : ∀ (t : ThomSpace q k Y), ThomSpace.height t = 0 →
      ∀ [Nonempty Y] [Nonempty Y'],
        ThomSpace.label (ThomSpace.map g t) = g (ThomSpace.label t) := by
    intro t ht _ _
    obtain ⟨a, rfl⟩ := Quotient.exists_rep t
    have h₁ : ¬ a.IsBase := by
      intro hb
      have : ThomSpace.repHeight a = 1 := by
        rcases a with p | u
        · exact hb
        · rfl
      exact one_ne_zero (this.symm.trans ht)
    have h₂ : ¬ (ThomSpace.mapRep g a).IsBase := by
      rcases a with p | u
      · exact h₁
      · exact (h₁ trivial).elim
    refine (ThomSpace.label_mk_of_not_isBase h₂).trans
      (Eq.trans ?_ (congrArg g (ThomSpace.label_mk_of_not_isBase h₁).symm))
    rcases a with p | u
    · rfl
    · exact (h₁ trivial).elim
  have : Nonempty Y := ThomSpace.nonempty_of_height_lt _ (h.le.trans_lt one_pos)
  have : Nonempty Y' := ⟨g this.some⟩
  exact key _ h

theorem zeroLabel_map_comp {Y'' : Type} [TopologicalSpace Y''] (g' : C(Y', Y''))
    (τ : C(Simplex m, ThomSpace q k Y)) {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (x : zeroSet ((ThomSpace.map (g'.comp g)).comp τ) F)
    (y : zeroSet ((ThomSpace.map g').comp ((ThomSpace.map g).comp τ)) F) (h : x.1 = y.1) :
    zeroLabel ((ThomSpace.map (g'.comp g)).comp τ) F x =
      zeroLabel ((ThomSpace.map g').comp ((ThomSpace.map g).comp τ)) F y := by
  rw [zeroLabel_map, zeroLabel_map, zeroLabel_map]
  exact congrArg g' (congrArg g (congrArg (zeroLabel τ F) (Subtype.ext h)))

theorem IsTransverseSimplex.map {τ : C(Simplex m, ThomSpace q k Y)} (h : IsTransverseSimplex τ) :
    IsTransverseSimplex ((ThomSpace.map g).comp τ) := by
  have hp : ∀ {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ),
      coordinateProjection ((ThomSpace.map g).comp τ) F = coordinateProjection τ F := fun F =>
    funext fun c => ThomSpace.projection_map g _
  have hv : ∀ {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ),
      coordinateVector ((ThomSpace.map g).comp τ) F = coordinateVector τ F := fun F =>
    funext fun c => ThomSpace.vector_map g _
  refine ⟨?_, fun F c hc h0 => ?_⟩
  · obtain ⟨ε, hε, H⟩ := h.product
    exact ⟨ε, hε, fun i x y hx hy hxy => congrArg (ThomSpace.map g) (H i x y hx hy hxy)⟩
  · rw [hp F, hv F]
    exact h.transverse F c hc ((ThomSpace.height_map g _).symm.trans h0)

theorem pathInAt_vertex_eqToHom {y₁ y₂ : Y} {y' y'' : Y'} (h₁ : y' = g y₁) (h₂ : y'' = g y₂)
    (e : y₁ = y₂) (e' : y' = y'') {Q : Karoubi (PathMatrix Y)} (v₁ : pathObj y₁ ⟶ Q)
    (v₂ : pathObj y₂ ⟶ Q) (hv : v₁ = eqToHom (congrArg pathObj e) ≫ v₂) :
    pathInAt g h₁ ≫ (pathProjectiveMap g).map v₁ =
      eqToHom (congrArg pathObj e') ≫ pathInAt g h₂ ≫ (pathProjectiveMap g).map v₂ := by
  subst e
  subst e'
  rw [hv, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]

theorem pathInAt_vertex_natural {y₁ y₂ : Y} {y' y'' : Y'} (h₁ : y' = g y₁) (h₂ : y'' = g y₂)
    (e : y₁ = y₂) (e' : y' = y'') {P Q : Karoubi (PathMatrix Y)} (v₁ : pathObj y₁ ⟶ Q)
    (v₂ : pathObj y₂ ⟶ P) (d : P ⟶ Q) (hv : v₁ = eqToHom (congrArg pathObj e) ≫ v₂ ≫ d) :
    pathInAt g h₁ ≫ (pathProjectiveMap g).map v₁ =
      eqToHom (congrArg pathObj e') ≫ (pathInAt g h₂ ≫ (pathProjectiveMap g).map v₂) ≫
        (pathProjectiveMap g).map d := by
  refine (pathInAt_vertex_eqToHom g h₁ h₂ e e' v₁ (v₂ ≫ d) hv).trans
    (congrArg (CategoryStruct.comp _) ?_)
  exact (congrArg (CategoryStruct.comp _) ((pathProjectiveMap g).map_comp _ _)).trans
    (Category.assoc _ _ _).symm

theorem pathInAt_vertex_boundary_zero (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ) {y : Y}
    {y' : Y'} (h : y' = g y) (v : pathObj y ⟶ K.X 0) (hv : v ≫ K.d 0 (-1) = 0) :
    (pathInAt g h ≫ (pathProjectiveMap g).map v) ≫
      (((pathProjectiveMap g).mapHomologicalComplex (ComplexShape.down ℤ)).obj K).d 0 (-1) = 0 := by
  refine (Category.assoc _ _ _).trans ?_
  have e : (pathProjectiveMap g).map v ≫ (pathProjectiveMap g).map (K.d 0 (-1)) = 0 :=
    ((pathProjectiveMap g).map_comp _ _).symm.trans
      ((congrArg (pathProjectiveMap g).map hv).trans (Functor.map_zero _ _ _))
  exact (congrArg (CategoryStruct.comp _) e).trans comp_zero

theorem map_pathInAt_comp_f_heq {Y'' : Type} [TopologicalSpace Y''] (g' : C(Y', Y'')) {y : Y}
    {y' : Y'} (h : y' = g y) {P : Karoubi (PathMatrix Y')}
    (u : (pathProjectiveMap g).obj (pathObj y) ⟶ P) :
    HEq ((pathProjectiveMap g').map (pathInAt g h ≫ u)).f ((pathProjectiveMap g').map u).f := by
  subst h
  rw [pathInAt_rfl]
  exact heq_of_eq (congrArg (pathLinearMap g').mapMat_.map (Category.id_comp u.f))

theorem mapQuasiSymmetric_cycleDiagonal {s : ℕ} {Z Z' : Set (Simplex s)} (hZ : Z' = Z)
    (φ : C(Z', Z)) (ψ : C(Z, Z')) (hφ : ∀ y, (φ y).1 = y.1) (hψ : ∀ y, (ψ y).1 = y.1)
    (f : C(Z, Y)) (f' : C(Z', Y')) (hf : ∀ x, f' x = g (f (φ x)))
    (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
      pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)
    (n : ℤ) (z : ∀ p : ℕ, Chains ℤ Z p)
    (x : (pathMatrixAdjoint Y).QuasiSymmetricStructure K n)
    (hx : x = (AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y)
      (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) K n
        (cycleDiagonal f K v n z), 0)) :
    mapQuasiSymmetric (pathLinearMap g) (pathLinearAdjoint Y) (pathLinearAdjoint Y')
        (fun a => pathLinearMap_adj g a) K n x =
      (AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y')
        (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y'))
        (((pathProjectiveMap g).mapHomologicalComplex (ComplexShape.down ℤ)).obj K) n
        (cycleDiagonal f' (((pathProjectiveMap g).mapHomologicalComplex (ComplexShape.down ℤ)).obj K)
          (fun p σ => pathInAt g (hf (σ (FunctionSimplex.stdSimplex.vertex 0))) ≫
            (pathProjectiveMap g).map (v p (φ.comp σ))) n (fun p => push ℤ ψ p (z p))), 0) := by
  subst hx
  refine Prod.ext ?_ (funext fun j => ?_)
  · refine (mapGradedPairing_average g _ _ _).trans (congrArg _ ?_)
    refine (mapGradedPairing_cycleDiagonal g _ _ _ _ _).trans ?_
    exact (cycleDiagonal_of_val hZ φ ψ hφ hψ (f := g.comp f) (f' := f') (ContinuousMap.ext hf)
      (v := pushedVertex g f K v) (fun _ _ => Category.assoc _ _ _) n z).symm
  · exact map_zero (mapGradedPairing (pathLinearMap g) (pathLinearAdjoint Y)
      (pathLinearAdjoint Y') (fun a => pathLinearMap_adj g a) K (n + (j+1 : ℕ)))

namespace TransverseAdSimplex

theorem heq_vertex_of_val {s p : ℕ} {Z Z' : Set (Simplex s)} (hZ : Z' = Z) (φ : C(Z', Z))
    (hφ : ∀ y, (φ y).1 = y.1) {f : C(Z, Y)} {f' : C(Z', Y)} (hf : f' = f.comp φ)
    {X X' : Karoubi (PathMatrix Y)} (hX : X' = X)
    (v : ∀ σ : C(Simplex p, Z), pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ X)
    (v' : ∀ σ : C(Simplex p, Z'), pathObj (f' (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ X')
    (hv : ∀ σ, HEq (v' σ).f (v (φ.comp σ)).f) : HEq v' v := by
  subst hZ
  obtain rfl : φ = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (hφ y)
  obtain rfl : f' = f := hf
  subst hX
  exact heq_of_eq (funext fun σ => Karoubi.hom_ext _ _ (eq_of_heq (hv σ)))

def map (X : TransverseAdSimplex q k Y m) : TransverseAdSimplex q k Y' m where
  simplex := (ThomSpace.map g).comp X.simplex
  isTransverse := X.isTransverse.map g
  ad := ⟨mapProjectiveAdData (pathLinearMap g) (pathLinearAdjoint Y) (pathLinearAdjoint Y')
      (fun a => pathLinearMap_adj g a) X.ad.val,
    strictProjectiveAdTransport (pathLinearMap g) (pathLinearAdjoint Y) (pathLinearAdjoint Y')
      (fun a => pathLinearMap_adj g a) X.ad⟩
  cycle F p := push ℤ (zeroMapBackward g X.simplex F) p (X.cycle F p)
  cycle_eq_zero F p h := by rw [X.cycle_eq_zero F p h, map_zero]
  cycle_boundary F p := by
    rw [← push_boundary, X.cycle_boundary F p, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, push_comp, push_comp]
    rfl
  cycle_oriented F x e t hx h := by
    rw [← map_zsmul]
    refine HasLocalClass.of_val (zeroSet_map g X.simplex F).symm _ (fun _ => rfl) _ _ _ _
      fun x' e' hx' hxx htarget hsymm happly => ?_
    have hcoords : (fun u => simplexCoordinates (e'.symm u).1) =
        (fun u => simplexCoordinates (e.symm u).1) := funext fun u => by rw [hsymm]
    have hsign : IsSignedParametrization X.simplex F x' e' t := by
      refine ⟨hx', ?_, fun A hA => ?_⟩
      · rw [hcoords, htarget]
        exact h.2.1
      · obtain ⟨y, hy⟩ := hA
        have hv : coordinateVector ((ThomSpace.map g).comp X.simplex) F =
            coordinateVector X.simplex F := funext fun c => ThomSpace.vector_map g _
        rw [hcoords, happly, hxx, ← hv]
        refine h.2.2 A ⟨g y, ?_⟩
        change ThomSpace.map g (X.simplex (simplexFace F x.1)) = _
        rw [← hxx, hy]
        rfl
    exact X.cycle_oriented F x' e' t (hxx ▸ hx) hsign
  vertex F p σ :=
    pathInAt g (zeroLabel_map g X.simplex F (σ (FunctionSimplex.stdSimplex.vertex 0))) ≫
      (pathProjectiveMap g).map (X.vertex F p ((zeroMapForward g X.simplex F).comp σ))
  vertex_boundary F p σ :=
    vertexBoundary_of_val (zeroSet_map g X.simplex F) (zeroMapForward g X.simplex F)
      (fun _ => rfl) (f := g.comp (zeroLabel X.simplex F))
      (ContinuousMap.ext fun x => zeroLabel_map g X.simplex F x)
      (K := ((pathProjectiveMap g).mapHomologicalComplex (ComplexShape.down ℤ)).obj
        (X.ad.val.chain.obj (Over.mk F)))
      (pushedVertex g (zeroLabel X.simplex F) (X.ad.val.chain.obj (Over.mk F)) (X.vertex F))
      (fun p σ =>
        pathInAt g (zeroLabel_map g X.simplex F (σ (FunctionSimplex.stdSimplex.vertex 0))) ≫
          (pathProjectiveMap g).map (X.vertex F p ((zeroMapForward g X.simplex F).comp σ)))
      (fun _ _ => Category.assoc _ _ _)
      (pushedVertex_boundary g (zeroLabel X.simplex F) (X.ad.val.chain.obj (Over.mk F))
        (X.vertex F) (X.vertex_boundary F)) p σ
  vertex_boundary_zero F σ :=
    pathInAt_vertex_boundary_zero g (X.ad.val.chain.obj (Over.mk F)) _ _
      (X.vertex_boundary_zero F _)
  vertex_natural F G p σ :=
    pathInAt_vertex_natural g _ _
      (zeroLabel_zeroInclusion X.simplex F G
        ((zeroMapForward g X.simplex (G ≫ F)).comp σ (FunctionSimplex.stdSimplex.vertex 0)))
      (zeroLabel_zeroInclusion ((ThomSpace.map g).comp X.simplex) F G
        (σ (FunctionSimplex.stdSimplex.vertex 0)))
      _ _ _ (X.vertex_natural F G p ((zeroMapForward g X.simplex (G ≫ F)).comp σ))
  cover_model F :=
    IsCoverModel.of_val (zeroSet_map g X.simplex F) (zeroMapForward g X.simplex F) (fun _ => rfl)
      (f := g.comp (zeroLabel X.simplex F))
      (ContinuousMap.ext fun x => zeroLabel_map g X.simplex F x)
      (v := pushedVertex g (zeroLabel X.simplex F) (X.ad.val.chain.obj (Over.mk F)) (X.vertex F))
      (fun _ _ => Category.assoc _ _ _)
      (isCoverModel_map g (zeroLabel X.simplex F) (X.ad.val.chain.obj (Over.mk F)) (X.vertex F)
        (g.comp (zeroLabel X.simplex F)) rfl (X.vertex_boundary F) (X.chain_negative F)
        (X.cover_model F) _ rfl _ (fun _ _ => by
          erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]))
  chain_negative F j hj :=
    (pathProjectiveMap g).map_isZero (X.chain_negative F j hj)
  ad_pairing F :=
    mapQuasiSymmetric_cycleDiagonal g (zeroSet_map g X.simplex F) (zeroMapForward g X.simplex F)
      (zeroMapBackward g X.simplex F) (fun _ => rfl) (fun _ => rfl) (zeroLabel X.simplex F)
      (zeroLabel ((ThomSpace.map g).comp X.simplex) F) (zeroLabel_map g X.simplex F)
      (X.ad.val.chain.obj (Over.mk F)) (X.vertex F) _ (X.cycle F) _ (X.ad_pairing F)

theorem map_restrict {r : ℕ} (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (X : TransverseAdSimplex q k Y m) :
    (X.restrict G).map g = (X.map g).restrict G := by
  have had : ((X.restrict G).map g).ad = ((X.map g).restrict G).ad :=
    Subtype.ext (mapProjectiveAdData_restrict (pathLinearMap g) (pathLinearAdjoint Y)
      (pathLinearAdjoint Y') (fun a => pathLinearMap_adj g a) _ X.ad.val)
  refine ext rfl had (fun s F p => ?_) (fun s F p => ?_)
  · have h₁ : HEq (((X.restrict G).map g).cycle F p) ((X.restrict G).cycle F p) :=
      heq_push_of_val (zeroSet_map g (X.restrict G).simplex F).symm _ (fun _ => rfl) _
    have h₂ : HEq (((X.map g).restrict G).cycle F p) (X.cycle (F ≫ G) p) :=
      (restrict_cycle_heq G (X.map g) F p).trans
        (heq_push_of_val (zeroSet_map g X.simplex (F ≫ G)).symm _ (fun _ => rfl) _)
    exact h₁.trans ((restrict_cycle_heq G X F p).trans h₂.symm)
  · refine heq_of_eq (funext fun σ => ?_)
    exact pathInAt_vertex_eqToHom g _ _
      (DFunLike.congr_fun (zeroLabel_forward X.simplex G F) _)
      (DFunLike.congr_fun (zeroLabel_forward ((ThomSpace.map g).comp X.simplex) G F)
        (σ (FunctionSimplex.stdSimplex.vertex 0))) _ _ rfl

theorem map_id (X : TransverseAdSimplex q k Y m) : X.map (ContinuousMap.id Y) = X := by
  have hs : (X.map (ContinuousMap.id Y)).simplex = X.simplex :=
    ContinuousMap.ext fun x => ThomSpace.map_continuousMap_id _
  have had : (X.map (ContinuousMap.id Y)).ad = X.ad := by
    refine Subtype.ext ?_
    have h : ∀ (F : PathLinear Y ⥤ PathLinear Y) [F.Additive]
        (hF : ∀ {a b : PathLinear Y} (f : a ⟶ b), F.map ((pathLinearAdjoint Y).adj a b f) =
          (pathLinearAdjoint Y).adj _ _ (F.map f)), F = 𝟭 _ →
        mapProjectiveAdData F (pathLinearAdjoint Y) (pathLinearAdjoint Y) hF X.ad.val =
          X.ad.val := by
      intro F _ hF e
      subst e
      exact mapProjectiveAdData_id (pathLinearAdjoint Y) X.ad.val
    exact h _ (fun a => pathLinearMap_adj _ a) pathLinearMap_id
  refine ext hs had (fun s F p => ?_) (fun s F p => ?_)
  · exact heq_push_of_val (zeroSet_map (ContinuousMap.id Y) X.simplex F).symm _ (fun _ => rfl) _
  · refine heq_vertex_of_val (zeroSet_map (ContinuousMap.id Y) X.simplex F)
      (zeroMapForward (ContinuousMap.id Y) X.simplex F) (fun _ => rfl)
      (ContinuousMap.ext fun x => zeroLabel_map (ContinuousMap.id Y) X.simplex F x)
      (congrArg (fun a => (a.val.chain.obj (Over.mk F)).X p) had) _ _ fun σ => ?_
    exact (pathInAt_comp_f_heq _ _ _).trans (pathProjectiveMap_id_map_f _)

theorem map_comp {Y'' : Type} [TopologicalSpace Y''] (g' : C(Y', Y''))
    (X : TransverseAdSimplex q k Y m) : X.map (g'.comp g) = (X.map g).map g' := by
  have hs : (X.map (g'.comp g)).simplex = ((X.map g).map g').simplex :=
    ContinuousMap.ext fun x => ThomSpace.map_continuousMap_comp g g' _
  have had : (X.map (g'.comp g)).ad = ((X.map g).map g').ad := by
    refine Subtype.ext ?_
    have h : ∀ (F : PathLinear Y ⥤ PathLinear Y'') [F.Additive]
        (hF : ∀ {a b : PathLinear Y} (f : a ⟶ b), F.map ((pathLinearAdjoint Y).adj a b f) =
          (pathLinearAdjoint Y'').adj _ _ (F.map f)), F = pathLinearMap g ⋙ pathLinearMap g' →
        mapProjectiveAdData F (pathLinearAdjoint Y) (pathLinearAdjoint Y'') hF X.ad.val =
          ((X.map g).map g').ad.val := by
      intro F _ hF e
      subst e
      exact mapProjectiveAdData_comp (pathLinearMap g) (pathLinearAdjoint Y)
        (pathLinearAdjoint Y') (fun a => pathLinearMap_adj g a) (pathLinearMap g')
        (pathLinearAdjoint Y'') (fun a => pathLinearMap_adj g' a) X.ad.val
    exact h _ (fun a => pathLinearMap_adj _ a) (pathLinearMap_comp g g')
  refine ext hs had (fun s F p => ?_) (fun s F p => ?_)
  · have h₁ : HEq ((X.map (g'.comp g)).cycle F p) (X.cycle F p) :=
      heq_push_of_val (zeroSet_map (g'.comp g) X.simplex F).symm _ (fun _ => rfl) _
    have h₂ : HEq (((X.map g).map g').cycle F p) (X.cycle F p) :=
      (heq_push_of_val (zeroSet_map g' (X.map g).simplex F).symm
        (zeroMapBackward g' (X.map g).simplex F) (fun _ => rfl) _).trans
        (heq_push_of_val (zeroSet_map g X.simplex F).symm _ (fun _ => rfl) _)
    exact h₁.trans h₂.symm
  · have hZ : zeroSet (X.map (g'.comp g)).simplex F = zeroSet ((X.map g).map g').simplex F :=
      congrArg (fun τ => zeroSet τ F) hs
    refine heq_vertex_of_val hZ
      (⟨fun x => ⟨x.1, hZ ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩) (fun _ => rfl)
      (ContinuousMap.ext fun x => ?_)
      (congrArg (fun a => (a.val.chain.obj (Over.mk F)).X p) had) _ _ fun σ => ?_
    · exact zeroLabel_map_comp g g' X.simplex F x ⟨x.1, hZ ▸ x.2⟩ rfl
    · exact (pathInAt_comp_f_heq _ _ _).trans ((pathProjectiveMap_comp_map_f g g' _).trans
        (((pathInAt_comp_f_heq _ _ _).trans (map_pathInAt_comp_f_heq g g' _ _)).symm))

def levelMap (q k : ℕ) (g : C(Y, Y')) : level q k Y ⟶ level q k Y' where
  app _ := TypeCat.ofHom fun X => X.map g
  naturality _ _ G := ConcreteCategory.hom_ext _ _ fun X => map_restrict g (lengthHom G.unop) X

theorem levelMap_id (q k : ℕ) : levelMap q k (ContinuousMap.id Y) = 𝟙 (level q k Y) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun X => map_id X)

theorem levelMap_comp (q k : ℕ) {Y'' : Type} [TopologicalSpace Y''] (g' : C(Y', Y'')) :
    levelMap q k (g'.comp g) = levelMap q k g ≫ levelMap q k g' :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun X => map_comp g g' X)

end TransverseAdSimplex

end Novikov
