module

public import NovikovDefinitions.ProjectiveSymmetricL
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Final

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped Classical Simplicial BigOperators ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

abbrev QuasiSymmetricStructure (X : ProjectiveChain (C := C)) (n : ℤ) :=
  GradedPairing d X n × ((s : ℕ) → GradedPairing d X (n+(s+1 : ℕ)))

def quasiSymmetricBoundary (X : ProjectiveChain (C := C)) (n : ℤ)
    (p : QuasiSymmetricStructure d X n) : QuasiSymmetricStructure d X (n-1) :=
  (pairingBoundary d X n p.1,
    fun s => match s with
    | 0 => fun t => - (pairingBoundary d X (n+1) (p.2 0) ⟨t.val,by have ht := t.property; omega⟩ -
        (p.1 ⟨t.val,by have ht := t.property; omega⟩ -
        gradedTranspose d X n p.1 ⟨t.val,by have ht := t.property; omega⟩))
    | s+1 => fun t => orientationSign ((s+2 : ℕ) : ℤ) •
        (pairingBoundary d X (n+(s+2 : ℕ)) (p.2 (s+1)) ⟨t.val,by have ht := t.property; omega⟩ -
        (p.2 s ⟨t.val,by have ht := t.property; omega⟩ +
        orientationSign ((s+2 : ℕ) : ℤ) • gradedTranspose d X (n+(s+1 : ℕ)) (p.2 s)
          ⟨t.val,by have ht := t.property; omega⟩)))

def quasiOfSymmetric {X : ProjectiveChain (C := C)} {n : ℤ} (p : SymmetricStructure d X n) :
    QuasiSymmetricStructure d X n := (p.leading,p.higher)

def quasiSymmetricPush {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (n : ℤ) :
    QuasiSymmetricStructure d X n →+ QuasiSymmetricStructure d Y n where
  toFun p := (pushPairing d f n p.1,fun s => pushPairing d f (n+(s+1 : ℕ)) (p.2 s))
  map_zero' := by
    apply Prod.ext
    · exact map_zero _
    · funext s
      exact map_zero _
  map_add' p q := by
    apply Prod.ext
    · exact map_add _ _ _
    · funext s
      exact map_add _ _ _

def quasiOfRelative {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (p : RelativeSymmetricStructure d f n) : QuasiSymmetricStructure d Y n :=
  (p.leading,fun s => orientationSign ((s+1 : ℕ) : ℤ) • p.higher s)

structure ProjectiveAdData (k : ℤ) (S : SemiSimplexCategory) where
  chain : Over S ⥤ ProjectiveChain (C := C)
  pairing : ∀ E : Over S, QuasiSymmetricStructure d (chain.obj E) ((E.left.len : ℤ)-k)

namespace ProjectiveAdData

variable {k : ℤ} {S T U : SemiSimplexCategory}

def reindex (A : ProjectiveAdData d k S) (F : Over T ⥤ Over S)
    (hF : ∀ E, (F.obj E).left.len = E.left.len) : ProjectiveAdData d k T where
  chain := F ⋙ A.chain
  pairing E := cast (congrArg (QuasiSymmetricStructure d (A.chain.obj (F.obj E))) (by rw [hF]))
    (A.pairing (F.obj E))

def restrict (A : ProjectiveAdData d k S) (f : T ⟶ S) : ProjectiveAdData d k T :=
  A.reindex d (Over.map f) (fun _ => rfl)

end ProjectiveAdData

def properSimplexFaces (S : SemiSimplexCategory) : ObjectProperty (Over S) :=
  fun E => E.left.len < S.len

abbrev projectiveAdTop (S : SemiSimplexCategory) : Over S := Over.mk (𝟙 S)

abbrev projectiveAdBoundaryDiagram {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAdData d k S) :
    (properSimplexFaces S).FullSubcategory ⥤ ProjectiveChain (C := C) :=
  (properSimplexFaces S).ι ⋙ A.chain

def projectiveAdTopInclusion {S : SemiSimplexCategory} (E : Over S) : E ⟶ projectiveAdTop S :=
  Over.homMk E.hom (by change E.hom ≫ 𝟙 S = E.hom; simp)

abbrev projectiveAdBoundaryCocone {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAdData d k S) :
    Cocone (projectiveAdBoundaryDiagram d A) where
  pt := A.chain.obj (projectiveAdTop S)
  ι := {
    app E := A.chain.map (projectiveAdTopInclusion E.obj)
    naturality E F f := by
      change A.chain.map f.hom ≫ A.chain.map (projectiveAdTopInclusion F.obj) =
        A.chain.map (projectiveAdTopInclusion E.obj) ≫ 𝟙 _
      rw [Category.comp_id,← CategoryTheory.Functor.map_comp]
      congr 1
      apply Over.OverMorphism.ext
      exact Over.w f.hom }

def projectiveAdFacet (S : SemiSimplexCategory) (h : 0 < S.len) (i : Fin (S.len+1)) :
    (properSimplexFaces S).FullSubcategory := by
  obtain ⟨m⟩ := S
  cases m with
  | zero => exact (Nat.not_lt_zero 0 h).elim
  | succ m =>
    exact ⟨Over.mk (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb i)),by simp [properSimplexFaces]⟩

abbrev projectiveAdBoundaryFacetTerm {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAdData d k S)
    (c : Cocone (projectiveAdBoundaryDiagram d A)) (h : 0 < S.len) (i : Fin (S.len+1)) :
    QuasiSymmetricStructure d c.pt ((S.len : ℤ)-k-1) :=
  cast (congrArg (QuasiSymmetricStructure d c.pt) (by
    have he : (projectiveAdFacet S h i).obj.left.len + 1 = S.len := by
      obtain ⟨m⟩ := S
      cases m with
      | zero => exact (Nat.not_lt_zero 0 h).elim
      | succ m => rfl
    omega : ((projectiveAdFacet S h i).obj.left.len : ℤ)-k = (S.len : ℤ)-k-1))
    (quasiSymmetricPush d (c.ι.app (projectiveAdFacet S h i)) _ (A.pairing (projectiveAdFacet S h i).obj))

def projectiveAdBoundaryPairing {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAdData d k S)
    (c : Cocone (projectiveAdBoundaryDiagram d A)) :
    QuasiSymmetricStructure d c.pt ((S.len : ℤ)-k-1) :=
  if h : 0 < S.len then ∑ i : Fin (S.len+1), orientationSign (i.val : ℤ) • projectiveAdBoundaryFacetTerm d A c h i
  else 0

section AdNondegeneracy

variable [HasFiniteBiproducts C]

def relativeSymmetricNondegenerate {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (p : RelativeSymmetricStructure d f n) : Prop :=
  (∃ e : HomotopyEquiv (projectiveDualChain d (n-1) X) X, e.hom = p.boundaryStructure.chainMap d) ∧
  ∃ e : HomotopyEquiv (projectiveDualChain d n Y) (HomologicalComplex.homotopyCofiber f),
    ∀ i, e.hom.f i = p.relativeComponent d i

def projectiveAdTopPoincare {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAdData d k S) : Prop :=
  ∃ (c : Cocone (projectiveAdBoundaryDiagram d A)) (hc : IsColimit c),
    let f := hc.desc (projectiveAdBoundaryCocone d A)
    boundedProjectiveChain c.pt ∧ (∀ i, IsSplitMono (f.f i)) ∧
    ∃ p : RelativeSymmetricStructure d f ((S.len : ℤ)-k),
      quasiOfSymmetric d p.boundaryStructure = projectiveAdBoundaryPairing d A c ∧
      quasiOfRelative d p = A.pairing (projectiveAdTop S) ∧ relativeSymmetricNondegenerate d p

namespace ProjectiveAdData

def IsAd {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAdData d k S) : Prop :=
  (∀ E, boundedProjectiveChain (A.chain.obj E)) ∧
  (∀ (E F : Over S) (f : E ⟶ F) (i : ℤ), IsSplitMono ((A.chain.map f).f i)) ∧
  ∀ (T : SemiSimplexCategory) (e : T ⟶ S), projectiveAdTopPoincare d (A.restrict d e)

end ProjectiveAdData

abbrev ProjectiveAd (k : ℤ) (S : SemiSimplexCategory) :=
  {A : ProjectiveAdData d k S // A.IsAd d}

end AdNondegeneracy

abbrev coneSimplex (S : SemiSimplexCategory) : SemiSimplexCategory := ⟨S.len+1⟩

def projectiveAdDataDiagram (k : ℤ) : SemiSimplexCategoryᵒᵖ ⥤ Type (max u v) := by
  have reindex_eq {S T : SemiSimplexCategory} (A : ProjectiveAdData d k S) {F G : Over T ⥤ Over S}
      (h : F = G) (hF : ∀ E, (F.obj E).left.len = E.left.len)
      (hG : ∀ E, (G.obj E).left.len = E.left.len) : A.reindex d F hF = A.reindex d G hG := by
    subst G
    rfl

  have reindex_comp {S T U : SemiSimplexCategory} (A : ProjectiveAdData d k S) (F : Over T ⥤ Over S) (G : Over U ⥤ Over T)
      (hF : ∀ E, (F.obj E).left.len = E.left.len) (hG : ∀ E, (G.obj E).left.len = E.left.len) :
      (A.reindex d F hF).reindex d G hG =
        A.reindex d (G ⋙ F) (fun E => (hF (G.obj E)).trans (hG E)) := by
    cases A with
    | mk chain pairing =>
      unfold ProjectiveAdData.reindex
      congr 1
      funext E
      exact cast_cast _ _ _

  have restrict_id {S : SemiSimplexCategory} (A : ProjectiveAdData d k S) : A.restrict d (𝟙 S) = A := by
    calc
      _ = A.reindex d (𝟭 (Over S)) (fun _ => rfl) := reindex_eq A (Over.mapId_eq S) _ _
      _ = A := by cases A; rfl

  have restrict_comp {S T U : SemiSimplexCategory} (A : ProjectiveAdData d k S) (f : U ⟶ T) (g : T ⟶ S) :
      (A.restrict d g).restrict d f = A.restrict d (f ≫ g) := by
    calc
      _ = A.reindex d (Over.map f ⋙ Over.map g) (fun _ => rfl) :=
        reindex_comp A (Over.map g) (Over.map f) _ _
      _ = A.restrict d (f ≫ g) := reindex_eq A (Over.mapComp_eq f g).symm _ _

  exact {
    obj := fun S => ProjectiveAdData d k S.unop
    map := fun f => TypeCat.ofHom (fun A => A.restrict d f.unop)
    map_id := fun S => ConcreteCategory.hom_ext _ _ (fun A => restrict_id A)
    map_comp := fun f g => ConcreteCategory.hom_ext _ _ (fun A => (restrict_comp A g.unop f.unop).symm) }

section Restriction

variable [HasFiniteBiproducts C]

def projectiveAdRestriction {k : ℤ} {S T : SemiSimplexCategory} (f : S ⟶ T) :
    ProjectiveAd d k T → ProjectiveAd d k S :=
  fun A => ⟨A.val.restrict d f,by
    refine ⟨fun E => A.property.1 _,fun E F g i => A.property.2.1 _ _ _ _,?_⟩
    intro U e
    have h : A.val.restrict d (e ≫ f) = (A.val.restrict d f).restrict d e :=
      ConcreteCategory.congr_hom ((projectiveAdDataDiagram d k).map_comp f.op e.op) A.val
    rw [← h]
    exact A.property.2.2 U (e ≫ f)⟩

def projectiveCobordismLevel (k : ℤ) : SemiSimplexCategoryᵒᵖ ⥤ Type (max u v) where
  obj S := ProjectiveAd d k S.unop
  map f := TypeCat.ofHom (projectiveAdRestriction d f.unop)
  map_id _S := ConcreteCategory.hom_ext _ _ (fun A => Subtype.ext (ConcreteCategory.congr_hom ((projectiveAdDataDiagram d k).map_id _S) A.val))
  map_comp f g := ConcreteCategory.hom_ext _ _ (fun A => Subtype.ext (ConcreteCategory.congr_hom ((projectiveAdDataDiagram d k).map_comp f g) A.val))

end Restriction

section ConeDefinitions

def coneOrderEmbedding {m n : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) : Fin (m+2) ↪o Fin (n+2) :=
  OrderEmbedding.ofStrictMono (Fin.snoc (fun i => (f i).castSucc) (Fin.last (n+1))) (by
    intro a b
    refine Fin.lastCases (fun h => False.elim ((not_lt_of_ge (Fin.le_last b)) h)) (fun a => ?_) a
    refine Fin.lastCases (fun _ => ?_) (fun b h => ?_) b
    · simp only [Fin.snoc_castSucc,Fin.snoc_last]
      exact Fin.castSucc_lt_last _
    · simp only [Fin.snoc_castSucc]
      exact Fin.castSucc_lt_castSucc_iff.mpr (f.strictMono (Fin.castSucc_lt_castSucc_iff.mp h)))

def coneSimplexMap {S T : SemiSimplexCategory} (f : S ⟶ T) : coneSimplex S ⟶ coneSimplex T :=
  SemiSimplexCategory.homEquiv.symm (coneOrderEmbedding (SemiSimplexCategory.homEquiv f))

def coneSimplexFunctor : SemiSimplexCategory ⥤ SemiSimplexCategory where
  obj := coneSimplex
  map := coneSimplexMap
  map_id S := by
    apply SemiSimplexCategory.hom_ext
    ext i
    rw [coneSimplexMap,Equiv.apply_symm_apply,SemiSimplexCategory.homEquiv_id,SemiSimplexCategory.homEquiv_id]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [coneOrderEmbedding]
    · simp [coneOrderEmbedding]
  map_comp f g := by
    apply SemiSimplexCategory.hom_ext
    ext i
    simp only [coneSimplexMap,SemiSimplexCategory.homEquiv_comp,Equiv.apply_symm_apply]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [coneOrderEmbedding]
    · simp [coneOrderEmbedding]

instance coneSimplexFaithful : coneSimplexFunctor.Faithful where
  map_injective {S T f g} h := by
    change coneSimplexMap f = coneSimplexMap g at h
    apply SemiSimplexCategory.hom_ext
    have he := congrArg SemiSimplexCategory.homEquiv h
    change coneOrderEmbedding (SemiSimplexCategory.homEquiv f) = coneOrderEmbedding (SemiSimplexCategory.homEquiv g) at he
    ext i
    have hv := congrArg (fun e => e i.castSucc) he
    simp only [coneOrderEmbedding,OrderEmbedding.coe_ofStrictMono,Fin.snoc_castSucc] at hv
    exact congrArg Fin.val (Fin.castSucc_injective _ hv)

abbrev coneFaceFunctor (S : SemiSimplexCategory) : Over S ⥤ Over (coneSimplex S) := Over.post coneSimplexFunctor

def stripConeEmbedding {m n : ℕ} (f : Fin (m+2) ↪o Fin (n+2))
    (h : f (Fin.last (m+1)) = Fin.last (n+1)) :
    {u : Fin (m+1) ↪o Fin (n+1) // coneOrderEmbedding u = f} := by
  let u : Fin (m+1) ↪o Fin (n+1) :=
    OrderEmbedding.ofStrictMono (fun i => (f i.castSucc).castPred (by
      intro e
      exact (Fin.castSucc_lt_last i).ne (f.injective (e.trans h.symm)))) (by
      intro a b hab
      change (f a.castSucc).val < (f b.castSucc).val
      exact f.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hab))
  refine ⟨u,?_⟩
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [coneOrderEmbedding,h]
  · simp only [coneOrderEmbedding,OrderEmbedding.coe_ofStrictMono,Fin.snoc_castSucc]
    rfl

abbrev stripLastOrderEmbedding {m n : ℕ} (f : Fin (m+2) ↪o Fin (n+2))
    (h : f (Fin.last (m+1)) = Fin.last (n+1)) :=
  (stripConeEmbedding f h).val

def coneFaceProperty (S : SemiSimplexCategory) : ObjectProperty (Over (coneSimplex S)) :=
  fun E => 0 < E.left.len ∧
    (SemiSimplexCategory.homEquiv E.hom) (Fin.last E.left.len) = Fin.last (S.len+1)

abbrev coneFaceEmbedding (S : SemiSimplexCategory) : Over S ⥤ (coneFaceProperty S).FullSubcategory :=
  ObjectProperty.lift _ (coneFaceFunctor S) (fun E => by
    refine ⟨Nat.zero_lt_succ _,?_⟩
    change coneOrderEmbedding (SemiSimplexCategory.homEquiv E.hom) (Fin.last (E.left.len+1)) = _
    simp [coneOrderEmbedding])

def coneFaceStripObj (S : SemiSimplexCategory) (E : (coneFaceProperty S).FullSubcategory) : Over S := by
  rcases E with ⟨⟨⟨m⟩,r,e⟩,hE⟩
  have hpos := hE.1
  cases m with
  | zero => exact (Nat.not_lt_zero 0 hpos).elim
  | succ m =>
    exact Over.mk (SemiSimplexCategory.homEquiv.symm
      (stripLastOrderEmbedding (SemiSimplexCategory.homEquiv e) hE.2))

def coneFaceSection (S : SemiSimplexCategory) (E : (coneFaceProperty S).FullSubcategory) :
    {T : Over S // (coneFaceEmbedding S).obj T = E} := by
  refine ⟨coneFaceStripObj S E,ObjectProperty.FullSubcategory.ext ?_⟩
  change (coneFaceFunctor S).obj (coneFaceStripObj S E) = E.obj
  rcases E with ⟨⟨⟨m⟩,r,e⟩,hE⟩
  have hpos := hE.1
  cases m with
  | zero => exact (Nat.not_lt_zero 0 hpos).elim
  | succ m =>
    have he : coneSimplexMap (SemiSimplexCategory.homEquiv.symm
        (stripLastOrderEmbedding (SemiSimplexCategory.homEquiv e) hE.2)) = e := by
      apply SemiSimplexCategory.hom_ext
      simp only [coneSimplexMap,Equiv.apply_symm_apply]
      exact (stripConeEmbedding _ _).property
    change Over.mk (coneSimplexMap (SemiSimplexCategory.homEquiv.symm
        (stripLastOrderEmbedding (SemiSimplexCategory.homEquiv e) hE.2))) = ⟨⟨m+1⟩,r,e⟩
    rw [he]
    cases r
    rfl

instance coneFaceEmbedding_full (S : SemiSimplexCategory) : (coneFaceEmbedding S).Full where
  map_surjective {E F} v := by
    let g : (coneFaceFunctor S).obj E ⟶ (coneFaceFunctor S).obj F := v.hom
    have hlast : (SemiSimplexCategory.homEquiv g.left) (Fin.last (E.left.len+1)) = Fin.last (F.left.len+1) := by
      have he := congrArg SemiSimplexCategory.homEquiv (Over.w g)
      rw [SemiSimplexCategory.homEquiv_comp] at he
      change (SemiSimplexCategory.homEquiv g.left).trans (coneOrderEmbedding (SemiSimplexCategory.homEquiv F.hom)) =
        coneOrderEmbedding (SemiSimplexCategory.homEquiv E.hom) at he
      have hv := congrArg (fun e => e (Fin.last (E.left.len+1))) he
      change coneOrderEmbedding (SemiSimplexCategory.homEquiv F.hom)
        ((SemiSimplexCategory.homEquiv g.left) (Fin.last (E.left.len+1))) = _ at hv
      have hlast' (T : Over S) :
          coneOrderEmbedding (SemiSimplexCategory.homEquiv T.hom) (Fin.last (T.left.len+1)) =
            Fin.last (S.len+1) := by
        change Fin.snoc (α := fun _ : Fin (T.left.len+2) => Fin (S.len+2))
          (fun i => ((SemiSimplexCategory.homEquiv T.hom) i).castSucc)
          (Fin.last (S.len+1)) (Fin.last (T.left.len+1)) = _
        exact Fin.snoc_last _ _
      apply (coneOrderEmbedding (SemiSimplexCategory.homEquiv F.hom)).injective
      exact hv.trans ((hlast' E).trans (hlast' F).symm)
    let u : E.left ⟶ F.left :=
      SemiSimplexCategory.homEquiv.symm (stripLastOrderEmbedding (SemiSimplexCategory.homEquiv g.left) hlast)
    have hu : coneSimplexMap u = g.left := by
      apply SemiSimplexCategory.hom_ext
      simp only [u,coneSimplexMap,Equiv.apply_symm_apply]
      exact (stripConeEmbedding _ _).property
    have hc : u ≫ F.hom = E.hom := by
      apply coneSimplexFunctor.map_injective
      rw [coneSimplexFunctor.map_comp]
      change coneSimplexMap u ≫ coneSimplexMap F.hom = coneSimplexMap E.hom
      rw [hu]
      exact Over.w g
    refine ⟨Over.homMk u hc,?_⟩
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact hu

instance coneFaceEmbedding_faithful (S : SemiSimplexCategory) : (coneFaceEmbedding S).Faithful where
  map_injective h := by
    apply Over.OverMorphism.ext
    apply coneSimplexFunctor.map_injective
    exact congrArg (fun g => g.hom.left) h

instance simplexFaceHomSubsingleton {S : SemiSimplexCategory} (E F : Over S) : Subsingleton (E ⟶ F) where
  allEq f g := Over.OverMorphism.ext ((cancel_mono F.hom).mp ((Over.w f).trans (Over.w g).symm))

abbrev coneFaceStripFunctor (S : SemiSimplexCategory) : (coneFaceProperty S).FullSubcategory ⥤ Over S where
  obj := coneFaceStripObj S
  map {E F} f := (coneFaceEmbedding S).preimage
    (eqToHom ((coneFaceSection S E).property) ≫ f ≫ eqToHom ((coneFaceSection S F).property).symm)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end ConeDefinitions

section ExplicitZeroExtension

variable {I D : Type*} [Category* I] [Category* D] [Preadditive D]
variable (z : D) (hz : IsZero z)
variable (P : ObjectProperty I) (up : ∀ {i j : I}, (i ⟶ j) → P i → P j)
variable (F : P.FullSubcategory ⥤ D)

abbrev zeroExtendObjectAt (i : I) : D := if h : P i then F.obj ⟨i,h⟩ else z

def zeroExtendArrowAt {i j : I} (f : i ⟶ j) : zeroExtendObjectAt z P F i ⟶ zeroExtendObjectAt z P F j :=
  if h : P i then eqToHom (show zeroExtendObjectAt z P F i = F.obj ⟨i,h⟩ from dite_eq_left h) ≫
    F.map (ObjectProperty.homMk (X:=⟨i,h⟩) (Y:=⟨j,up f h⟩) f) ≫
    eqToHom (show zeroExtendObjectAt z P F j = F.obj ⟨j,(up f h)⟩ from dite_eq_left (up f h)).symm
  else 0

abbrev zeroExtendFunctorAt : I ⥤ D where
  obj := zeroExtendObjectAt z P F
  map := zeroExtendArrowAt z P up F
  map_id i := by
    by_cases h : P i
    · rw [zeroExtendArrowAt,dite_eq_left h]
      change eqToHom (show zeroExtendObjectAt z P F i = F.obj ⟨i,h⟩ from dite_eq_left h) ≫ F.map (𝟙 (⟨i,h⟩ : P.FullSubcategory)) ≫
        eqToHom (show zeroExtendObjectAt z P F i = F.obj ⟨i,h⟩ from dite_eq_left h).symm = 𝟙 _
      rw [CategoryTheory.Functor.map_id]
      simp
    · rw [zeroExtendArrowAt,dite_eq_right h]
      have hzi : IsZero (zeroExtendObjectAt z P F i) := by rw [show zeroExtendObjectAt z P F i = z from dite_eq_right h]; exact hz
      exact hzi.eq_of_src _ _
  map_comp {i j k} f g := by
    by_cases h : P i
    · have hj := up f h
      have hk := up g hj
      simp only [zeroExtendArrowAt,dite_eq_left h,dite_eq_left hj,Category.assoc,eqToHom_trans_assoc]
      rw [eqToHom_refl,Category.id_comp]
      let f' : (⟨i,h⟩ : P.FullSubcategory) ⟶ ⟨j,hj⟩ := ObjectProperty.homMk f
      let g' : (⟨j,hj⟩ : P.FullSubcategory) ⟶ ⟨k,hk⟩ := ObjectProperty.homMk g
      change eqToHom (show zeroExtendObjectAt z P F i = F.obj ⟨i,h⟩ from dite_eq_left h) ≫ F.map (f' ≫ g') ≫ eqToHom (show zeroExtendObjectAt z P F k = F.obj ⟨k,hk⟩ from dite_eq_left hk).symm =
        eqToHom (show zeroExtendObjectAt z P F i = F.obj ⟨i,h⟩ from dite_eq_left h) ≫ F.map f' ≫ F.map g' ≫ eqToHom (show zeroExtendObjectAt z P F k = F.obj ⟨k,hk⟩ from dite_eq_left hk).symm
      rw [CategoryTheory.Functor.map_comp,Category.assoc]
    · rw [zeroExtendArrowAt,dite_eq_right h,zeroExtendArrowAt,dite_eq_right h,zero_comp]

end ExplicitZeroExtension

section ExplicitConeAdDefinitions

variable (z : ProjectiveChain (C:=C)) (hz : IsZero z)
variable {k : ℤ} {S : SemiSimplexCategory}

abbrev coneAdChainAt (A : ProjectiveAdData d k S) : Over (coneSimplex S) ⥤ ProjectiveChain (C:=C) :=
  zeroExtendFunctorAt z hz (coneFaceProperty S) (by
    intro E F g hE
    let e := SemiSimplexCategory.homEquiv E.hom
    let f := SemiSimplexCategory.homEquiv F.hom
    let u := SemiSimplexCategory.homEquiv g.left
    have hc : u.trans f = e := by
      exact (SemiSimplexCategory.homEquiv_comp g.left F.hom).symm.trans
        (congrArg SemiSimplexCategory.homEquiv (Over.w g))
    have hlen : E.left.len ≤ F.left.len := by
      have hh := Fintype.card_le_of_injective u u.injective
      simpa using hh
    refine ⟨(hE.1).trans_le hlen,?_⟩
    have he : f (u (Fin.last E.left.len)) = Fin.last (S.len+1) :=
      (congrArg (fun x => x (Fin.last E.left.len)) hc).trans hE.2
    have hle : f (u (Fin.last E.left.len)) ≤ f (Fin.last F.left.len) := f.monotone (Fin.le_last _)
    exact le_antisymm (Fin.le_last _) (he ▸ hle))
    (coneFaceStripFunctor S ⋙ A.chain)

abbrev coneAdDataAt (A : ProjectiveAdData d k S) : ProjectiveAdData d (k+1) (coneSimplex S) where
  chain := coneAdChainAt d z hz A
  pairing E := if h : coneFaceProperty S E then by
    have hh : (coneAdChainAt d z hz A).obj E = A.chain.obj (coneFaceStripObj S ⟨E,h⟩) :=
      dite_eq_left h
    have he := congrArg (fun U => U.obj.left.len) (coneFaceSection S ⟨E,h⟩).property
    change (coneFaceStripObj S ⟨E,h⟩).left.len + 1 = E.left.len at he
    have hn : ((coneFaceStripObj S ⟨E,h⟩).left.len : ℤ)-k = (E.left.len : ℤ)-(k+1) := by omega
    exact cast (congrArg₂ (QuasiSymmetricStructure d) hh.symm hn)
      (A.pairing (coneFaceStripObj S ⟨E,h⟩))
    else 0

def zeroProjectiveAdDataAt (k : ℤ) (S : SemiSimplexCategory) : ProjectiveAdData d k S where
  chain := (Functor.const (Over S)).obj z
  pairing _ := 0

end ExplicitConeAdDefinitions

end Novikov.AdditiveAdjoint
