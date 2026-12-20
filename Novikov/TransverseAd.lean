module

public import Novikov.ThomSpace
public import Novikov.SimplexCoordinates
public import Novikov.ZeroSetOrientation
public import Novikov.CollarSign
public import Novikov.CollaredFundamentalClass
public import Novikov.SymmetricStrictification
public import NovikovDefinitions.ProjectiveCobordism
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

@[expose] public section

noncomputable section

open Set Function CategoryTheory CategoryTheory.Idempotents Matrix OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped ContDiff Topology Manifold Simplicial

namespace Novikov

variable {q k m r s p : ℕ} {Y : Type} [TopologicalSpace Y]

def simplexFace (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) : C(Simplex r, Simplex m) :=
  ⟨FunctionSimplex.stdSimplex.map (SemiSimplexCategory.homEquiv F),
    FunctionSimplex.stdSimplex.continuous_map _⟩

theorem simplexFace_comp (G : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (x : Simplex s) :
    simplexFace (G ≫ F) x = simplexFace F (simplexFace G x) := by
  have h : ⇑(SemiSimplexCategory.homEquiv (G ≫ F)) =
      SemiSimplexCategory.homEquiv F ∘ SemiSimplexCategory.homEquiv G := rfl
  change FunctionSimplex.stdSimplex.map ⇑(SemiSimplexCategory.homEquiv (G ≫ F)) x =
    FunctionSimplex.stdSimplex.map ⇑(SemiSimplexCategory.homEquiv F)
      (FunctionSimplex.stdSimplex.map ⇑(SemiSimplexCategory.homEquiv G) x)
  rw [h, FunctionSimplex.stdSimplex.map_comp_apply]

def facetMorphism (i : Fin (r+2)) : ⦋r⦌ₛ ⟶ ⦋r+1⦌ₛ :=
  SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb i)

def coordinatesSimplex (c : Fin r → ℝ) : Simplex r :=
  @dite (Simplex r) (c ∈ closedCoordinates r) (Classical.propDecidable _)
    (fun h => coordinatePoint ⟨c, h⟩) (fun _ => FunctionSimplex.stdSimplex.vertex 0)

def simplexCoordinates (x : Simplex r) : Fin r → ℝ := fun i => x.1 i.succ

def IsProductNearFaces {α : Type*} (τ : Simplex m → α) : Prop :=
  ∃ ε > (0 : ℝ), ∀ (i : Fin (m+1)) (x y : Simplex m), x.1 i < ε → y.1 i = 0 →
    (∀ j, j ≠ i → y.1 j * (1 - x.1 i) = x.1 j) → τ x = τ y

def zeroSet (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) : Set (Simplex r) :=
  {x | ThomSpace.height (τ (simplexFace F x)) = 0}

def zeroInclusion (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (G : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) :
    C(zeroSet τ (G ≫ F), zeroSet τ F) :=
  ⟨fun x => ⟨simplexFace G x.1,
      (congrArg (fun y => ThomSpace.height (τ y)) (simplexFace_comp G F x.1)).symm.trans x.2⟩,
    ((simplexFace G).continuous.comp continuous_subtype_val).subtype_mk _⟩

def coordinateProjection (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (c : Fin r → ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  ThomSpace.projection (τ (simplexFace F (coordinatesSimplex c)))

def coordinateVector (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (c : Fin r → ℝ) :
    EuclideanSpace ℝ (Fin q) :=
  ThomSpace.vector (τ (simplexFace F (coordinatesSimplex c)))

structure IsTransverseSimplex (τ : C(Simplex m, ThomSpace q k Y)) : Prop where
  product : IsProductNearFaces τ
  transverse : ∀ {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (c : Fin r → ℝ), c ∈ openCoordinates r →
    ThomSpace.height (τ (simplexFace F (coordinatesSimplex c))) = 0 →
    ∃ U : Set (Fin r → ℝ), IsOpen U ∧ c ∈ U ∧ ContDiffOn ℝ ∞ (coordinateProjection τ F) U ∧
      ContDiffOn ℝ ∞ (coordinateVector τ F) U ∧
      ∀ y, coordinateProjection τ F c y = y →
        ∃ h, fderiv ℝ (fun z => coordinateProjection τ F z (coordinateVector τ F z)) c h = y

omit [TopologicalSpace Y] in
theorem ThomSpace.nonempty_of_height_lt (a : ThomSpace q k Y) (h : ThomSpace.height a < 1) :
    Nonempty Y := by
  induction a using Quotient.inductionOn with
  | h b =>
    rcases b with b | u
    · exact ⟨b.2⟩
    · exact absurd h (lt_irrefl (1 : ℝ))

def zeroLabel (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) : C(zeroSet τ F, Y) :=
  have hlt (x : zeroSet τ F) : ThomSpace.height (τ (simplexFace F x.1)) < 1 := by
    rw [show ThomSpace.height (τ (simplexFace F x.1)) = 0 from x.2]
    exact one_pos
  ⟨fun x =>
    haveI := ThomSpace.nonempty_of_height_lt _ (hlt x)
    ThomSpace.label (τ (simplexFace F x.1)), by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have := ThomSpace.nonempty_of_height_lt _ (hlt x)
    exact (ThomSpace.continuousOn_label.comp_continuous
      (τ.continuous.comp ((simplexFace F).continuous.comp continuous_subtype_val)) hlt).continuousAt⟩

def simplexSegment (a b : Simplex r) : Path a b where
  toFun t := ⟨(1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1,
    FunctionSimplex.convex_stdSimplex ℝ _ a.2 b.2 (sub_nonneg.mpr t.2.2) t.2.1
      (sub_add_cancel _ _)⟩
  continuous_toFun := (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

def singularEdge {Z : Type*} [TopologicalSpace Z] (f : C(Z, Y)) (σ : C(Simplex r, Z)) (a b : Simplex r) :
    Path.Homotopic.Quotient (f (σ a)) (f (σ b)) :=
  Path.Homotopic.Quotient.mk ((simplexSegment a b).map (f.comp σ).continuous)

abbrev PathLinear (Y : Type) [TopologicalSpace Y] := CategoryTheory.Free ℂ (FundamentalGroupoid Y)

abbrev PathMatrix (Y : Type) [TopologicalSpace Y] := Mat_ (PathLinear Y)

def pathAdjointHom (x x' : FundamentalGroupoid Y) :
    ((CategoryTheory.Free.of ℂ x) ⟶ (CategoryTheory.Free.of ℂ x')) →+
      ((CategoryTheory.Free.of ℂ x') ⟶ (CategoryTheory.Free.of ℂ x)) where
  toFun f := Finsupp.mapDomain (Groupoid.inv : (x ⟶ x') → (x' ⟶ x))
    (Finsupp.mapRange star (star_zero ℂ) (f : (x ⟶ x') →₀ ℂ))
  map_zero' := (congrArg (Finsupp.mapDomain _) Finsupp.mapRange_zero).trans Finsupp.mapDomain_zero
  map_add' f g := (congrArg (Finsupp.mapDomain _)
    (Finsupp.mapRange_add (fun a b => star_add a b)
      (f : (x ⟶ x') →₀ ℂ) (g : (x ⟶ x') →₀ ℂ))).trans Finsupp.mapDomain_add

theorem pathAdjointHom_single {x x' : FundamentalGroupoid Y} (a : x ⟶ x') (c : ℂ) :
    pathAdjointHom x x' (Finsupp.single a c) = Finsupp.single (Groupoid.inv a) (star c) :=
  (congrArg (Finsupp.mapDomain _) Finsupp.mapRange_single).trans Finsupp.mapDomain_single

theorem pathAdjointHom_comp {x y z : FundamentalGroupoid Y}
    (f : CategoryTheory.Free.of ℂ x ⟶ CategoryTheory.Free.of ℂ y)
    (g : CategoryTheory.Free.of ℂ y ⟶ CategoryTheory.Free.of ℂ z) :
    pathAdjointHom x z (f ≫ g) = pathAdjointHom y z g ≫ pathAdjointHom x y f := by
  refine Finsupp.induction_linear
    (motive := fun f : CategoryTheory.Free.of ℂ x ⟶ CategoryTheory.Free.of ℂ y =>
      pathAdjointHom x z (f ≫ g) = pathAdjointHom y z g ≫ pathAdjointHom x y f) f ?_ ?_ ?_
  · change pathAdjointHom x z ((0 : CategoryTheory.Free.of ℂ x ⟶ CategoryTheory.Free.of ℂ y) ≫ g) =
      pathAdjointHom y z g ≫ pathAdjointHom x y 0
    rw [Limits.zero_comp, map_zero, map_zero, Limits.comp_zero]
  · intro a b ha hb
    let a' : CategoryTheory.Free.of ℂ x ⟶ CategoryTheory.Free.of ℂ y := a
    let b' : CategoryTheory.Free.of ℂ x ⟶ CategoryTheory.Free.of ℂ y := b
    change pathAdjointHom x z ((a' + b') ≫ g) = pathAdjointHom y z g ≫ pathAdjointHom x y (a' + b')
    change pathAdjointHom x z (a' ≫ g) = pathAdjointHom y z g ≫ pathAdjointHom x y a' at ha
    change pathAdjointHom x z (b' ≫ g) = pathAdjointHom y z g ≫ pathAdjointHom x y b' at hb
    rw [Preadditive.add_comp, map_add, ha, hb, map_add, Preadditive.comp_add]
  · intro a c
    refine Finsupp.induction_linear
      (motive := fun g : CategoryTheory.Free.of ℂ y ⟶ CategoryTheory.Free.of ℂ z =>
        pathAdjointHom x z ((Finsupp.single a c :
            CategoryTheory.Free.of ℂ x ⟶ CategoryTheory.Free.of ℂ y) ≫ g) =
          pathAdjointHom y z g ≫ pathAdjointHom x y (Finsupp.single a c)) g ?_ ?_ ?_
    · change pathAdjointHom x z ((Finsupp.single a c :
          CategoryTheory.Free.of ℂ x ⟶ CategoryTheory.Free.of ℂ y) ≫ 0) =
        pathAdjointHom y z 0 ≫ pathAdjointHom x y (Finsupp.single a c)
      rw [Limits.comp_zero, map_zero, map_zero, Limits.zero_comp]
    · intro g g' h h'
      let b : CategoryTheory.Free.of ℂ y ⟶ CategoryTheory.Free.of ℂ z := g
      let b' : CategoryTheory.Free.of ℂ y ⟶ CategoryTheory.Free.of ℂ z := g'
      let a' : CategoryTheory.Free.of ℂ x ⟶ CategoryTheory.Free.of ℂ y := Finsupp.single a c
      change pathAdjointHom x z (a' ≫ (b + b')) = pathAdjointHom y z (b + b') ≫ pathAdjointHom x y a'
      change pathAdjointHom x z (a' ≫ b) = pathAdjointHom y z b ≫ pathAdjointHom x y a' at h
      change pathAdjointHom x z (a' ≫ b') = pathAdjointHom y z b' ≫ pathAdjointHom x y a' at h'
      rw [Preadditive.comp_add, map_add, h, h', map_add, Preadditive.add_comp]
    · intro b e
      erw [CategoryTheory.Free.single_comp_single]
      erw [pathAdjointHom_single, pathAdjointHom_single, pathAdjointHom_single]
      erw [CategoryTheory.Free.single_comp_single]
      rw [star_mul]
      congr 1
      have h : ∀ (a : x ⟶ y) (b : y ⟶ z),
          Groupoid.inv (a ≫ b) = Groupoid.inv b ≫ Groupoid.inv a := fun a b => by
        rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_comp]
      exact h _ _

theorem pathAdjointHom_adjointHom {x y : FundamentalGroupoid Y}
    (f : CategoryTheory.Free.of ℂ x ⟶ CategoryTheory.Free.of ℂ y) :
    pathAdjointHom y x (pathAdjointHom x y f) = f := by
  refine Finsupp.induction_linear
    (motive := fun f : CategoryTheory.Free.of ℂ x ⟶ CategoryTheory.Free.of ℂ y =>
      pathAdjointHom y x (pathAdjointHom x y f) = f) f ?_ ?_ ?_
  · change pathAdjointHom y x (pathAdjointHom x y 0) = 0
    rw [map_zero, map_zero]
  · intro a b ha hb
    let a' : CategoryTheory.Free.of ℂ x ⟶ CategoryTheory.Free.of ℂ y := a
    let b' : CategoryTheory.Free.of ℂ x ⟶ CategoryTheory.Free.of ℂ y := b
    change pathAdjointHom y x (pathAdjointHom x y (a' + b')) = a' + b'
    change pathAdjointHom y x (pathAdjointHom x y a') = a' at ha
    change pathAdjointHom y x (pathAdjointHom x y b') = b' at hb
    rw [map_add, map_add, ha, hb]
  · intro a c
    have h : ∀ a : x ⟶ y, Groupoid.inv (Groupoid.inv a) = a := fun a => by
      rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_inv]
    erw [pathAdjointHom_single, pathAdjointHom_single, star_star, h]
    rfl

def pathLinearAdjoint (Y : Type) [TopologicalSpace Y] : AdditiveAdjoint (PathLinear Y) where
  adj (x x' : FundamentalGroupoid Y) := pathAdjointHom x x'
  adj_id (x : FundamentalGroupoid Y) := by
    refine (pathAdjointHom_single (𝟙 x) 1).trans ?_
    rw [star_one, Groupoid.inv_eq_inv, IsIso.inv_id]
    rfl
  adj_comp f g := pathAdjointHom_comp f g
  adj_adj f := pathAdjointHom_adjointHom f

def pathMatrixAdjoint (Y : Type) [TopologicalSpace Y] : AdditiveAdjoint (PathMatrix Y) :=
  (pathLinearAdjoint Y).matrixAdjointData

def pathObj (y : Y) : Karoubi (PathMatrix Y) :=
  (toKaroubi _).obj ((Mat_.embedding _).obj (CategoryTheory.Free.of ℂ (FundamentalGroupoid.mk y)))

def pathHom {y y' : Y} (γ : Path.Homotopic.Quotient y y') : pathObj y ⟶ pathObj y' :=
  (toKaroubi _).map ((Mat_.embedding _).map
    ((CategoryTheory.Free.embedding ℂ (FundamentalGroupoid Y)).map (X := ⟨y⟩) (Y := ⟨y'⟩) γ))

def pathUnitPairing (y : Y) :
    AdditiveAdjoint.projectiveDualObj (pathMatrixAdjoint Y) (pathObj y) ⟶ pathObj y where
  f := 𝟙 _
  comm := by
    change (pathMatrixAdjoint Y).adj _ _ (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    rw [(pathMatrixAdjoint Y).adj_id, Category.comp_id, Category.comp_id]

section Cover

variable {Z : Type} [TopologicalSpace Z] (f : C(Z, Y))
  (K : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
  (v : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
    pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ K.X p)

abbrev CoverSimplex (y : Y) (p : ℕ) :=
  Σ σ : C(Simplex p, Z), Path.Homotopic.Quotient y (f (σ (FunctionSimplex.stdSimplex.vertex 0)))

def coverBoundary (y : Y) (p : ℕ) : (CoverSimplex f y (p+1) →₀ ℂ) →ₗ[ℂ] (CoverSimplex f y p →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun a => ∑ i : Fin (p+2), (-1 : ℂ)^i.val •
    Finsupp.single ⟨a.1.comp (facet i), a.2.trans
      (singularEdge f a.1 (FunctionSimplex.stdSimplex.vertex 0)
        (facet i (FunctionSimplex.stdSimplex.vertex 0)))⟩ 1

def coverCycles (y : Y) (p : ℕ) : Submodule ℂ (CoverSimplex f y p →₀ ℂ) :=
  match p with
  | 0 => ⊤
  | p+1 => LinearMap.ker (coverBoundary f y p)

def coverEvaluation (y : Y) (p : ℕ) :
    (CoverSimplex f y p →₀ ℂ) →ₗ[ℂ] ((pathObj y).X ⟶ (K.X p).X) :=
  Finsupp.linearCombination ℂ fun a => (pathHom a.2 ≫ v p a.1).f

structure IsCoverModel : Prop where
  surjective : ∀ (y : Y) (p : ℕ) (c : pathObj y ⟶ K.X p), c ≫ K.d p ((p:ℤ)-1) = 0 →
    ∃ z ∈ coverCycles f y p, ∃ b : pathObj y ⟶ K.X ((p:ℤ)+1),
      coverEvaluation f K v y p z = c.f + (b ≫ K.d ((p:ℤ)+1) p).f
  injective : ∀ (y : Y) (p : ℕ), ∀ z ∈ coverCycles f y p, ∀ b : pathObj y ⟶ K.X ((p:ℤ)+1),
    coverEvaluation f K v y p z = (b ≫ K.d ((p:ℤ)+1) p).f →
    ∃ w, coverBoundary f y p w = z

def frontFace (i j : ℕ) : C(Simplex i, Simplex (i+j)) :=
  ⟨FunctionSimplex.stdSimplex.map (Fin.castLE (by omega : i+1 ≤ i+j+1)),
    FunctionSimplex.stdSimplex.continuous_map _⟩

def backFace (i j : ℕ) : C(Simplex j, Simplex (i+j)) :=
  ⟨FunctionSimplex.stdSimplex.map (fun a : Fin (j+1) => (⟨i+a.val, by omega⟩ : Fin (i+j+1))),
    FunctionSimplex.stdSimplex.continuous_map _⟩

def diagonalTerm (i j : ℕ) (σ : C(Simplex (i+j), Z)) :
    AdditiveAdjoint.projectiveDualObj (pathMatrixAdjoint Y) (K.X i) ⟶ K.X j :=
  AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y) (v i (σ.comp (frontFace i j))) ≫
    pathUnitPairing _ ≫
    pathHom (singularEdge f σ
      (frontFace i j (FunctionSimplex.stdSimplex.vertex 0))
      (backFace i j (FunctionSimplex.stdSimplex.vertex 0))) ≫
    v j (σ.comp (backFace i j))

def cycleDiagonal (n : ℤ) (z : ∀ p : ℕ, Chains ℤ Z p) :
    AdditiveAdjoint.GradedPairing (pathMatrixAdjoint Y) K n := fun t =>
  if h : 0 ≤ t.val.1 ∧ 0 ≤ t.val.2 then
    AdditiveAdjoint.projectiveAdjoint (pathMatrixAdjoint Y)
        (K.XIsoOfEq (Int.toNat_of_nonneg h.1)).hom ≫
      Finsupp.linearCombination ℤ (diagonalTerm f K v t.val.1.toNat t.val.2.toNat) (z _) ≫
      (K.XIsoOfEq (Int.toNat_of_nonneg h.2)).hom
  else 0

end Cover

def IsPositiveParametrization (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋p+k⦌ₛ ⟶ ⦋m⦌ₛ)
    (x : zeroSet τ F) (e : OpenPartialHomeomorph (zeroSet τ F) (Fin p → ℝ)) : Prop :=
  x ∈ e.source ∧ ContDiffOn ℝ ∞ (fun u => simplexCoordinates (e.symm u).1) e.target ∧
  ∀ A : Frame q k,
    (∃ y : Y, τ (simplexFace F x.1) =
      ThomSpace.mk (.inl (⟨(A.1, 0), A.2, by simp⟩, y))) →
    0 < (normalMatrix (rfl : p+k = p+k) (fderiv ℝ (fun u => simplexCoordinates (e.symm u).1) (e x))
      (LinearMap.toMatrix' (frameCoordinates A.1
        (fderiv ℝ (coordinateVector τ F) (simplexCoordinates x.1))).toLinearMap).transpose).det

def IsSignedParametrization (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋p+k⦌ₛ ⟶ ⦋m⦌ₛ)
    (x : zeroSet τ F) (e : OpenPartialHomeomorph (zeroSet τ F) (Fin p → ℝ)) (s : ℤˣ) : Prop :=
  x ∈ e.source ∧ ContDiffOn ℝ ∞ (fun u => simplexCoordinates (e.symm u).1) e.target ∧
  ∀ A : Frame q k,
    (∃ y : Y, τ (simplexFace F x.1) =
      ThomSpace.mk (.inl (⟨(A.1, 0), A.2, by simp⟩, y))) →
    0 < ((s : ℤ) : ℝ) * (normalMatrix (rfl : p+k = p+k)
      (fderiv ℝ (fun u => simplexCoordinates (e.symm u).1) (e x))
      (LinearMap.toMatrix' (frameCoordinates A.1
        (fderiv ℝ (coordinateVector τ F) (simplexCoordinates x.1))).toLinearMap).transpose).det

def HasLocalClass {Z : Type} [TopologicalSpace Z] [T1Space Z] (z : Chains ℤ Z p) (x : Z)
    (e : OpenPartialHomeomorph Z (Fin p → ℝ)) (hx : x ∈ e.source) : Prop :=
  ∃ h : (supportedComplex ℤ ({x}ᶜ : Set Z)).projection.f p z ∈
      (Relative.complex ℤ ({x}ᶜ : Set Z)).cycles p,
    (Relative.complex ℤ ({x}ᶜ : Set Z)).cycleClass _ h =
      relativeEquivChains (TopCat.of Z) ({x}ᶜ : Set Z) p (chartLocalClass p e x hx)

theorem zeroLabel_zeroInclusion (τ : C(Simplex m, ThomSpace q k Y)) (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ)
    (G : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) (x : zeroSet τ (G ≫ F)) :
    zeroLabel τ F (zeroInclusion τ F G x) = zeroLabel τ (G ≫ F) x := by
  have h : τ (simplexFace F (zeroInclusion τ F G x).1) = τ (simplexFace (G ≫ F) x.1) :=
    congrArg τ (simplexFace_comp G F x.1).symm
  unfold zeroLabel
  simp only [ContinuousMap.coe_mk, h]

structure TransverseAdSimplex (q k : ℕ) (Y : Type) [TopologicalSpace Y] (m : ℕ) where
  simplex : C(Simplex m, ThomSpace q k Y)
  isTransverse : IsTransverseSimplex simplex
  ad : (pathMatrixAdjoint Y).ProjectiveAd (k : ℤ) ⦋m⦌ₛ
  cycle : ∀ {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (p : ℕ), Chains ℤ (zeroSet simplex F) p
  cycle_eq_zero : ∀ {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (p : ℕ), p + k ≠ r → cycle F p = 0
  cycle_boundary : ∀ {r : ℕ} (F : ⦋r+1⦌ₛ ⟶ ⦋m⦌ₛ) (p : ℕ),
    boundary ℤ p (cycle F (p+1)) = ∑ i : Fin (r+2), (-1 : ℤ)^i.val •
      push ℤ (zeroInclusion simplex F (facetMorphism i)) p (cycle (facetMorphism i ≫ F) p)
  cycle_oriented : ∀ {p : ℕ} (F : ⦋p+k⦌ₛ ⟶ ⦋m⦌ₛ) (x : zeroSet simplex F)
    (e : OpenPartialHomeomorph (zeroSet simplex F) (Fin p → ℝ)) (s : ℤˣ)
    (_ : ∀ i, 0 < x.1.1 i) (h : IsSignedParametrization simplex F x e s),
    HasLocalClass ((orientationSign p * (s : ℤ)) • cycle F p) x e h.1
  vertex : ∀ {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (p : ℕ) (σ : C(Simplex p, zeroSet simplex F)),
    pathObj (zeroLabel simplex F (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶
      (ad.val.chain.obj (Over.mk F)).X p
  vertex_boundary : ∀ {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (p : ℕ) (σ : C(Simplex (p+1), zeroSet simplex F)),
    vertex F (p+1) σ ≫ (ad.val.chain.obj (Over.mk F)).d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge (zeroLabel simplex F) σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ vertex F p (σ.comp (facet i)))
  vertex_boundary_zero : ∀ {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (σ : C(Simplex 0, zeroSet simplex F)),
    vertex F 0 σ ≫ (ad.val.chain.obj (Over.mk F)).d 0 (-1) = 0
  vertex_natural : ∀ {r s : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (G : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) (p : ℕ)
    (σ : C(Simplex p, zeroSet simplex (G ≫ F))),
    vertex F p ((zeroInclusion simplex F G).comp σ) =
      eqToHom (congrArg pathObj (zeroLabel_zeroInclusion simplex F G
        (σ (FunctionSimplex.stdSimplex.vertex 0)))) ≫
      vertex (G ≫ F) p σ ≫
        (ad.val.chain.map (Over.homMk G : Over.mk (G ≫ F) ⟶ Over.mk F)).f p
  cover_model : ∀ {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ),
    IsCoverModel (zeroLabel simplex F) (ad.val.chain.obj (Over.mk F)) (vertex F)
  chain_negative : ∀ {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (j : ℤ), j < 0 →
    Limits.IsZero ((ad.val.chain.obj (Over.mk F)).X j)
  ad_pairing : ∀ {r : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ),
    ad.val.pairing (Over.mk F) =
      (AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y)
          (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y))
          (ad.val.chain.obj (Over.mk F)) ((r : ℤ) - k)
          (cycleDiagonal (zeroLabel simplex F) (ad.val.chain.obj (Over.mk F)) (vertex F) ((r : ℤ) - k)
            (cycle F)),
        0)

end Novikov
