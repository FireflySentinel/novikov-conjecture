module

public import Novikov.InductionOrbitElements
public import Novikov.ReducedOrbitCoproduct
public import Novikov.ReducedInducedNaturality
public import Novikov.InducedTransportOdd
public import Novikov.ReducedOrbitRationalDiagram
public import Novikov.ModuleBarElements
public import Novikov.RelativeAssemblyConstant

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Bost Opposite AlgebraicTopology
open scoped Classical DirectSum Simplicial

namespace Novikov

universe u v

private theorem elementsBarIso_comp_hom {C : Type u} [Category.{u} C]
    (Q : C ⥤ Type u) (E : Q.Elements ⥤ ModuleCat.{max u v} ℚ)
    {F : C ⥤ ModuleCat.{max u v} ℚ} (e : elementsCoefficientFunctor Q E ≅ F) :
    (elementsBarIso Q E ≪≫ moduleBarCoefficientIso e).hom =
      moduleBarTransform E F (Functor.Elements.π Q)
        (elementsCoefficientInclusion Q E ≫ Functor.whiskerLeft (Functor.Elements.π Q) e.hom) := by
  let J := Functor.Elements.π Q
  let D := elementsCoefficientFunctor Q E
  let η : E ⟶ J ⋙ D := elementsCoefficientInclusion Q E
  let θ : D ⟶ 𝟭 C ⋙ F := e.hom
  have h : (elementsBarIso Q E).hom = moduleBarTransform E D J η := by
    ext1 Δ
    exact ModuleCat.hom_ext (elementsBarTransform_eq Q E Δ)
  change (elementsBarIso Q E).hom ≫ moduleBarTransform D F (𝟭 C) θ = _
  exact (congrArg (fun f : simplicialModuleBar E ⟶ simplicialModuleBar D =>
    f ≫ moduleBarTransform D F (𝟭 C) θ) h).trans
    (moduleBarTransform_comp E D J η F (𝟭 C) θ)

theorem elementsCoefficientInclusion_apply {C : Type u} [Category.{u} C]
    (Q : C ⥤ Type u) (D : Q.Elements ⥤ ModuleCat.{max u v} ℚ) (x : Q.Elements) (a : D.obj x)
    (d : DecidableEq (Q.obj x.obj)) :
    (elementsCoefficientInclusion Q D).app x a =
      @DirectSum.lof ℚ _ (Q.obj x.obj) (fun q => ↑(D.obj (Q.elementsMk x.obj q))) _ _ d x.val a := by
  obtain rfl : d = Classical.decEq _ := Subsingleton.elim _ _
  rfl

theorem elementsCoefficientDesc_natural {C : Type u} [Category.{u} C]
    (Q : C ⥤ Type u) (D : Q.Elements ⥤ ModuleCat.{max u v} ℚ) (P : C ⥤ ModuleCat.{max u v} ℚ)
    (φ : ∀ c, (elementsCoefficientFunctor Q D).obj c ⟶ P.obj c)
    (κ : ∀ x : Q.Elements, D.obj x ⟶ P.obj x.obj)
    (hφ : ∀ x : Q.Elements, (elementsCoefficientInclusion Q D).app x ≫ φ x.obj = κ x)
    (hκ : ∀ {x y : Q.Elements} (g : x ⟶ y), D.map g ≫ κ y = κ x ≫ P.map g.hom)
    {c d : C} (f : c ⟶ d) :
    (elementsCoefficientFunctor Q D).map f ≫ φ d = φ c ≫ P.map f := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro q
  apply LinearMap.ext
  intro a
  let g : Q.elementsMk c q ⟶ Q.elementsMk d (Q.map f q) := ⟨f,rfl⟩
  have h₁ := ConcreteCategory.congr_hom (hφ (Q.elementsMk d (Q.map f q))) (D.map g a)
  have h₂ := ConcreteCategory.congr_hom (hκ g) a
  have h₃ := ConcreteCategory.congr_hom (hφ (Q.elementsMk c q)) a
  exact (congrArg (fun z : elementsCoefficientSum Q D d => φ d z) (elementsCoefficientMap_lof Q D f q a)).trans
    (h₁.trans (h₂.trans (congrArg (fun z => P.map f z) h₃.symm)))

theorem moduleCat_ofHom_square {A B C D : Type v} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [Module ℚ A] [Module ℚ B] [Module ℚ C] [Module ℚ D]
    {f : A →ₗ[ℚ] B} {g : B →ₗ[ℚ] D} {h : A →ₗ[ℚ] C} {k : C →ₗ[ℚ] D} (e : g.comp f = k.comp h) :
    ModuleCat.ofHom f ≫ ModuleCat.ofHom g = ModuleCat.ofHom h ≫ ModuleCat.ofHom k :=
  ModuleCat.hom_ext e

section InducedBar

universe w

variable {G : Type} [Group G] (H : Subgroup G) (F : Orbit H ⥤ ModuleCat.{w} ℚ)
    (E : Orbit G ⥤ ModuleCat.{w} ℚ)

def inducedBarCocone :
    (Orbit.FiniteOrbits G).ι ⋙ E ⟶
      (Functor.const (FiniteOrbitCategory (G:=G))).obj (E.obj (Orbit.terminal G)) where
  app T := E.map (Orbit.terminalIsTerminal.from T.obj)
  naturality S T f := by
    dsimp
    rw [←Functor.map_comp,Category.comp_id]
    exact congrArg E.map (Orbit.terminalIsTerminal.hom_ext _ _)

theorem inducedBarAugmentation_quasiIso [Finite H]
    (κ : ∀ x : InductionOrbitElements H, F.obj ((inductionOrbitRestriction H).obj x) ⟶ E.obj x.obj.obj)
    (hκ : ∀ {x y : InductionOrbitElements H} (g : x ⟶ y),
      F.map ((inductionOrbitRestriction H).map g) ≫ κ y = κ x ≫ E.map g.hom.hom)
    (φ : ∀ T : FiniteOrbitCategory (G:=G),
      (elementsCoefficientFunctor (inducedOrbitComponentFunctor H) (inductionOrbitRestriction H ⋙ F)).obj T ≅
        E.obj T.obj)
    (hφ : ∀ x : InductionOrbitElements H,
      (elementsCoefficientInclusion (inducedOrbitComponentFunctor H) (inductionOrbitRestriction H ⋙ F)).app x ≫
        (φ x.obj).hom = κ x)
    (k : F.obj (Orbit.terminal H) ≅ E.obj (Orbit.terminal G))
    (hk : ∀ x : InductionOrbitElements H,
      F.map (Orbit.terminalIsTerminal.from ((inductionOrbitRestriction H).obj x)) ≫ k.hom =
        κ x ≫ E.map (Orbit.terminalIsTerminal.from x.obj.obj)) :
    QuasiIso (moduleBarAugmentation ((Orbit.FiniteOrbits G).ι ⋙ E) (inducedBarCocone E)) := by
  let Q := inducedOrbitComponentFunctor H
  let R := inductionOrbitRestriction H
  let D := R ⋙ F
  let Φ : elementsCoefficientFunctor Q D ≅ (Orbit.FiniteOrbits G).ι ⋙ E :=
    NatIso.ofComponents φ (fun f => elementsCoefficientDesc_natural Q D ((Orbit.FiniteOrbits G).ι ⋙ E)
      (fun T => (φ T).hom) κ hφ (fun g => hκ g) f)
  let c := terminalModuleBarCocone F (T:=Orbit.terminal H) Orbit.terminalIsTerminal
  let cD : D ⟶ (Functor.const (InductionOrbitElements H)).obj (F.obj (Orbit.terminal H)) :=
    Functor.whiskerLeft R c
  let e := moduleBarRightAdjointHomotopyEquiv F (inductionOrbitAdjunction H)
  have h₁ : QuasiIso (moduleBarAugmentation D cD) := by
    have hcomp : moduleBarAugmentation D cD = e.hom ≫ moduleBarAugmentation F c := by
      have h := moduleBarAugmentation_compare D cD F R (𝟙 _) c (𝟙 _)
        (fun _ => Category.comp_id _ |>.trans (Category.id_comp _).symm)
      rw [(ChainComplex.single₀ _).map_id,Category.comp_id] at h
      exact h
    rw [hcomp]
    exact quasiIso_comp e.hom (moduleBarAugmentation F c) (hφ:=e.quasiIso_hom)
      (hφ':=terminalModuleBarAugmentation_quasiIso F Orbit.terminalIsTerminal)
  let J := Functor.Elements.π Q
  let η : D ⟶ J ⋙ (Orbit.FiniteOrbits G).ι ⋙ E :=
    elementsCoefficientInclusion Q D ≫ Functor.whiskerLeft J Φ.hom
  have hη (x : InductionOrbitElements H) :
      cD.app x ≫ k.hom = η.app x ≫ (inducedBarCocone E).app x.obj :=
    (hk x).trans (congrArg (fun z : D.obj x ⟶ E.obj x.obj.obj =>
      z ≫ E.map (Orbit.terminalIsTerminal.from x.obj.obj)) (hφ x).symm)
  let I := (alternatingFaceMapComplex _).mapIso
    (elementsBarIso Q D ≪≫ moduleBarCoefficientIso Φ)
  have h := moduleBarAugmentation_compare D cD ((Orbit.FiniteOrbits G).ι ⋙ E) J η
    (inducedBarCocone E) k.hom hη
  have hI : I.hom = (alternatingFaceMapComplex _).map
      (moduleBarTransform D ((Orbit.FiniteOrbits G).ι ⋙ E) J η) :=
    congrArg (fun z => (alternatingFaceMapComplex _).map z) (elementsBarIso_comp_hom Q D Φ)
  have h' : moduleBarAugmentation D cD ≫ (ChainComplex.single₀ _).map k.hom = I.hom ≫
      moduleBarAugmentation ((Orbit.FiniteOrbits G).ι ⋙ E) (inducedBarCocone E) :=
    h.trans (congrArg (fun z => z ≫
      moduleBarAugmentation ((Orbit.FiniteOrbits G).ι ⋙ E) (inducedBarCocone E)) hI.symm)
  have hh : QuasiIso (I.hom ≫
      moduleBarAugmentation ((Orbit.FiniteOrbits G).ι ⋙ E) (inducedBarCocone E)) :=
    (congrArg (fun z => QuasiIso z) h').mp
      (quasiIso_comp _ ((ChainComplex.single₀ _).map k.hom) (hφ:=h₁))
  exact quasiIso_of_comp_left I.hom _ (hφφ':=hh)

end InducedBar

variable {G A : Type} [Group G] [NonUnitalCStarAlgebra A]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]

abbrev inductionOrbitCoefficient (n : ℤ) := inductionOrbitRestriction H ⋙ reducedOrbitLQDiagram β n

abbrev inducedFiniteOrbitCoefficient (n : ℤ) :=
  (Orbit.FiniteOrbits G).ι ⋙ reducedOrbitLQDiagram (inducedAction H β) n

def inductionCornerLQMap {S : Type} [MulAction G S] (n : ℤ) :
    ReducedTransportLQ (S:=S) β n →ₗ[ℚ] ReducedTransportLQ (S:=S) (inducedAction H β) n :=
  (show ReducedTransportLQ (S:=S) β n →+ ReducedTransportLQ (S:=S) (inducedAction H β) n from
    (reducedInducedTransportLMap (S:=S) H β n).toAddMonoidHom).toRatLinearMap

theorem inductionCornerLQMap_bijective {S : Type} [MulAction G S] (n : ℤ) :
    Function.Bijective (inductionCornerLQMap (S:=S) H β n) :=
  reducedInducedTransportLMap_bijective (S:=S) H β n

theorem inductionCornerLQMap_natural {S T : Type} [MulAction G S] [MulAction G T]
    (f : S →[G] T) (n : ℤ) :
    (reducedTransportLQMap (inducedAction H β) f n).comp (inductionCornerLQMap H β n) =
      (inductionCornerLQMap H β n).comp (reducedTransportLQMap β (restrictTransportObjectMap H f) n) := by
  apply LinearMap.ext
  intro a
  exact DFunLike.congr_fun (reducedInducedTransportLMap_natural H β f n) a

theorem reducedTransportLQMap_comp {U V W : Type} [MulAction H U] [MulAction H V] [MulAction H W]
    (f : U →[H] V) (g : V →[H] W) (n : ℤ) :
    reducedTransportLQMap β (g.comp f) n =
      (reducedTransportLQMap β g n).comp (reducedTransportLQMap β f n) :=
  LinearMap.ext (fun a => DFunLike.congr_fun (reducedTransportLMap_comp β f g n) a)

theorem inductionCornerLQMap_square {S T : Type} [MulAction G S] [MulAction G T]
    {U V : Type} [MulAction H U] [MulAction H V]
    (f : S →[G] T) (p : U →[H] S) (p' : V →[H] T) (m : U →[H] V)
    (h : p'.comp m = (restrictTransportObjectMap H f).comp p) (n : ℤ) :
    ((inductionCornerLQMap H β n).comp (reducedTransportLQMap β p' n)).comp (reducedTransportLQMap β m n) =
      (reducedTransportLQMap (inducedAction H β) f n).comp
        ((inductionCornerLQMap H β n).comp (reducedTransportLQMap β p n)) := by
  have h₁ : (reducedTransportLQMap β p' n).comp (reducedTransportLQMap β m n) =
      (reducedTransportLQMap β (restrictTransportObjectMap H f) n).comp (reducedTransportLQMap β p n) := by
    rw [←reducedTransportLQMap_comp,←reducedTransportLQMap_comp,h]
  rw [LinearMap.comp_assoc,h₁,←LinearMap.comp_assoc,←inductionCornerLQMap_natural,LinearMap.comp_assoc]

def inductionOrbitCoefficientMap (n : ℤ) (T : FiniteOrbitCategory (G:=G)) :
    elementsCoefficientSum (inducedOrbitComponentFunctor H) (inductionOrbitCoefficient H β n) T →ₗ[ℚ]
      (inducedFiniteOrbitCoefficient H β n).obj T :=
  (inductionCornerLQMap H β n).comp (show
    (⨁ q : TransportOrbit (G:=H) (S:=G ⧸ T.obj.subgroup),
      ReducedTransportLQ (S:=transportOrbitQuotient q) β n) →ₗ[ℚ]
        ReducedTransportLQ (S:=G ⧸ T.obj.subgroup) β n from
    (reducedOrbitCoproductMap (S:=G ⧸ T.obj.subgroup) β n).toAddMonoidHom.toRatLinearMap)

theorem inductionOrbitCoefficientMap_lof (n : ℤ) (T : FiniteOrbitCategory (G:=G))
    (q : TransportOrbit (G:=H) (S:=G ⧸ T.obj.subgroup))
    (a : ReducedTransportLQ (S:=transportOrbitQuotient q) β n) :
    inductionOrbitCoefficientMap H β n T (DirectSum.lof ℚ _ _ q a) =
      inductionCornerLQMap H β n (reducedTransportLQMap β (transportOrbitInclusion q) n a) := by
  change inductionCornerLQMap H β n
    (reducedOrbitCoproductMap (S:=G ⧸ T.obj.subgroup) β n (DirectSum.lof ℤ _ _ q a))=_
  exact congrArg (inductionCornerLQMap (S:=G ⧸ T.obj.subgroup) H β n)
    (reducedOrbitCoproductMap_lof (S:=G ⧸ T.obj.subgroup) β n q a)

theorem inductionOrbitCoefficientMap_bijective (n : ℤ) (T : FiniteOrbitCategory (G:=G)) :
    Function.Bijective (inductionOrbitCoefficientMap H β n T) :=
  (inductionCornerLQMap_bijective (S:=G ⧸ T.obj.subgroup) H β n).comp
    (reducedOrbitCoproductMap_bijective (S:=G ⧸ T.obj.subgroup) β n)

def inductionOrbitCoefficientObjIso (n : ℤ) (T : FiniteOrbitCategory (G:=G)) :
    (elementsCoefficientFunctor (inducedOrbitComponentFunctor H) (inductionOrbitCoefficient H β n)).obj T ≅
      (reducedOrbitLQDiagram (inducedAction H β) n).obj T.obj :=
  (LinearEquiv.ofBijective (inductionOrbitCoefficientMap H β n T)
    (inductionOrbitCoefficientMap_bijective H β n T)).toModuleIso

def inductionOrbitIncludedMap (n : ℤ) (x : InductionOrbitElements H) :
    (reducedOrbitLQDiagram β n).obj ((inductionOrbitRestriction H).obj x) ⟶
      (reducedOrbitLQDiagram (inducedAction H β) n).obj x.obj.obj :=
  ModuleCat.ofHom ((inductionCornerLQMap (S:=G ⧸ x.obj.obj.subgroup) H β n).comp
    (reducedTransportLQMap β (transportOrbitInclusion x.val) n))

theorem inductionOrbitIncludedMap_natural (n : ℤ) {x y : InductionOrbitElements H} (g : x ⟶ y) :
    (reducedOrbitLQDiagram β n).map ((inductionOrbitRestriction H).map g) ≫ inductionOrbitIncludedMap H β n y =
      inductionOrbitIncludedMap H β n x ≫ (reducedOrbitLQDiagram (inducedAction H β) n).map g.hom.hom := by
  let f : (G ⧸ x.obj.obj.subgroup) →[G] (G ⧸ y.obj.obj.subgroup) := g.hom.hom
  let m : transportOrbitQuotient x.val →[H] transportOrbitQuotient y.val :=
    orbitInclusionLift (restrictTransportObjectMap H f) x.val y.val g.map_val
  have he : (transportOrbitInclusion y.val).comp m =
      (restrictTransportObjectMap H f).comp (transportOrbitInclusion x.val) :=
    MulActionHom.ext (orbitInclusionLift_commutes _ x.val y.val g.map_val)
  change ModuleCat.ofHom (reducedTransportLQMap β m n) ≫
      ModuleCat.ofHom ((inductionCornerLQMap (S:=G ⧸ y.obj.obj.subgroup) H β n).comp
        (reducedTransportLQMap β (transportOrbitInclusion y.val) n)) =
    ModuleCat.ofHom ((inductionCornerLQMap (S:=G ⧸ x.obj.obj.subgroup) H β n).comp
        (reducedTransportLQMap β (transportOrbitInclusion x.val) n)) ≫
      ModuleCat.ofHom (reducedTransportLQMap (inducedAction H β) f n)
  exact moduleCat_ofHom_square (inductionCornerLQMap_square H β f (transportOrbitInclusion x.val)
    (transportOrbitInclusion y.val) m he n)

theorem inductionOrbitCoefficientObjIso_inclusion (n : ℤ) (x : InductionOrbitElements H) :
    (elementsCoefficientInclusion (inducedOrbitComponentFunctor H) (inductionOrbitCoefficient H β n)).app x ≫
        (inductionOrbitCoefficientObjIso H β n x.obj).hom =
      inductionOrbitIncludedMap H β n x := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change inductionOrbitCoefficientMap H β n x.obj
      ((elementsCoefficientInclusion (inducedOrbitComponentFunctor H) (inductionOrbitCoefficient H β n)).app x a) =
    inductionCornerLQMap (S:=G ⧸ x.obj.obj.subgroup) H β n
      (reducedTransportLQMap β (transportOrbitInclusion x.val) n a)
  exact (congrArg (inductionOrbitCoefficientMap H β n x.obj)
    (elementsCoefficientInclusion_apply (inducedOrbitComponentFunctor H) (inductionOrbitCoefficient H β n) x a _)).trans
      (inductionOrbitCoefficientMap_lof H β n x.obj x.val a)

def inductionTerminalPointMap : (H ⧸ (⊤ : Subgroup H)) →[H] (G ⧸ (⊤ : Subgroup G)) := by
  haveI : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  exact ⟨fun _ => (1:G),fun _ _ => Subsingleton.elim _ _⟩

def inductionTerminalPointInverse : (G ⧸ (⊤ : Subgroup G)) →[H] (H ⧸ (⊤ : Subgroup H)) := by
  haveI : Subsingleton (H ⧸ (⊤ : Subgroup H)) := QuotientGroup.subsingleton_quotient_top
  exact ⟨fun _ => (1:H),fun _ _ => Subsingleton.elim _ _⟩

theorem inductionTerminalPointMap_leftInv :
    (inductionTerminalPointInverse H).comp (inductionTerminalPointMap H)=MulActionHom.id H := by
  have hs : Subsingleton (H ⧸ (⊤ : Subgroup H)) := QuotientGroup.subsingleton_quotient_top
  exact MulActionHom.ext (fun _ => Subsingleton.elim _ _)

theorem inductionTerminalPointMap_rightInv :
    (inductionTerminalPointMap H).comp (inductionTerminalPointInverse H)=MulActionHom.id H := by
  have hs : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  exact MulActionHom.ext (fun _ => Subsingleton.elim _ _)

theorem inductionTerminalTransportLQMap_bijective (n : ℤ) :
    Function.Bijective (reducedTransportLQMap β (inductionTerminalPointMap H) n) := by
  let f := reducedTransportLQMap β (inductionTerminalPointMap H) n
  let g := reducedTransportLQMap β (inductionTerminalPointInverse H) n
  have hg₁ : Function.LeftInverse g f := by
    intro x
    have h₁ := DFunLike.congr_fun (reducedTransportLMap_comp β (inductionTerminalPointMap H)
      (inductionTerminalPointInverse H) n) x
    have h₂ := congrArg (fun m : (H ⧸ (⊤ : Subgroup H)) →[H] (H ⧸ (⊤ : Subgroup H)) =>
      reducedTransportLMap β m n x) (inductionTerminalPointMap_leftInv H)
    exact h₁.symm.trans (h₂.trans (DFunLike.congr_fun
      (reducedTransportLMap_id (S:=H ⧸ (⊤ : Subgroup H)) β n) x))
  have hg₂ : Function.RightInverse g f := by
    intro x
    have h₁ := DFunLike.congr_fun (reducedTransportLMap_comp β (inductionTerminalPointInverse H)
      (inductionTerminalPointMap H) n) x
    have h₂ := congrArg (fun m : (G ⧸ (⊤ : Subgroup G)) →[H] (G ⧸ (⊤ : Subgroup G)) =>
      reducedTransportLMap β m n x) (inductionTerminalPointMap_rightInv H)
    exact h₁.symm.trans (h₂.trans (DFunLike.congr_fun
      (reducedTransportLMap_id (S:=G ⧸ (⊤ : Subgroup G)) β n) x))
  exact ⟨hg₁.injective,hg₂.surjective⟩

def inductionTerminalCoefficientMap (n : ℤ) :
    (reducedOrbitLQDiagram β n).obj (Orbit.terminal H) →ₗ[ℚ]
      (reducedOrbitLQDiagram (inducedAction H β) n).obj (Orbit.terminal G) :=
  (inductionCornerLQMap H β n).comp (reducedTransportLQMap β (inductionTerminalPointMap H) n)

theorem inductionTerminalCoefficientMap_bijective (n : ℤ) :
    Function.Bijective (inductionTerminalCoefficientMap H β n) :=
  (inductionCornerLQMap_bijective (S:=G ⧸ (⊤ : Subgroup G)) H β n).comp
    (inductionTerminalTransportLQMap_bijective H β n)

def inductionTerminalCoefficientIso (n : ℤ) :
    (reducedOrbitLQDiagram β n).obj (Orbit.terminal H) ≅
      (reducedOrbitLQDiagram (inducedAction H β) n).obj (Orbit.terminal G) :=
  (LinearEquiv.ofBijective (inductionTerminalCoefficientMap H β n)
    (inductionTerminalCoefficientMap_bijective H β n)).toModuleIso

abbrev inducedFiniteOrbitCocone (n : ℤ) :=
  inducedBarCocone (reducedOrbitLQDiagram (inducedAction H β) n)

theorem inductionTerminalCoefficientIso_compatible (n : ℤ) (x : InductionOrbitElements H) :
    (reducedOrbitLQDiagram β n).map (Orbit.terminalIsTerminal.from ((inductionOrbitRestriction H).obj x)) ≫
        (inductionTerminalCoefficientIso H β n).hom =
      inductionOrbitIncludedMap H β n x ≫
        (reducedOrbitLQDiagram (inducedAction H β) n).map (Orbit.terminalIsTerminal.from x.obj.obj) := by
  let t : transportOrbitQuotient x.val →[H] (H ⧸ (⊤ : Subgroup H)) :=
    Orbit.terminalIsTerminal.from ((inductionOrbitRestriction H).obj x)
  let f : (G ⧸ x.obj.obj.subgroup) →[G] (G ⧸ (⊤ : Subgroup G)) :=
    Orbit.terminalIsTerminal.from x.obj.obj
  have hs : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have he : (inductionTerminalPointMap H).comp t =
      (restrictTransportObjectMap H f).comp (transportOrbitInclusion x.val) :=
    MulActionHom.ext (fun _ => Subsingleton.elim _ _)
  change ModuleCat.ofHom (reducedTransportLQMap β t n) ≫
      ModuleCat.ofHom ((inductionCornerLQMap (S:=G ⧸ (⊤ : Subgroup G)) H β n).comp
        (reducedTransportLQMap β (inductionTerminalPointMap H) n)) =
    ModuleCat.ofHom ((inductionCornerLQMap (S:=G ⧸ x.obj.obj.subgroup) H β n).comp
        (reducedTransportLQMap β (transportOrbitInclusion x.val) n)) ≫
      ModuleCat.ofHom (reducedTransportLQMap (inducedAction H β) f n)
  exact moduleCat_ofHom_square (inductionCornerLQMap_square H β f (transportOrbitInclusion x.val)
    (inductionTerminalPointMap H) t he n)

theorem inducedOrbitModuleBarAugmentation_quasiIso [Finite H] (n : ℤ) :
    QuasiIso (moduleBarAugmentation (inducedFiniteOrbitCoefficient H β n) (inducedFiniteOrbitCocone H β n)) :=
  inducedBarAugmentation_quasiIso H (reducedOrbitLQDiagram β n) (reducedOrbitLQDiagram (inducedAction H β) n)
    (inductionOrbitIncludedMap H β n) (inductionOrbitIncludedMap_natural H β n)
    (inductionOrbitCoefficientObjIso H β n) (inductionOrbitCoefficientObjIso_inclusion H β n)
    (inductionTerminalCoefficientIso H β n) (inductionTerminalCoefficientIso_compatible H β n)

end Novikov
