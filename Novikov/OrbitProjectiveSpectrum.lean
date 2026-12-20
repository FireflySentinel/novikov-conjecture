module

public import Novikov.ProjectiveAdFunctor
public import Novikov.ProjectiveAdLowerColimits
public import NovikovDefinitions.OrbitProjectiveSpectrum
public import Novikov.StableSemiSimplicialChainMap
public import Novikov.TransportCoefficientFunctor
public import Novikov.TransportCoefficientComposition
public import Novikov.ReducedOrbitLDiagram
public import Novikov.BanachStableFibre

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped Classical Simplicial

namespace Novikov

universe v

open AdditiveAdjoint

section StableMaps

variable {C D : Type v} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))

variable (valid : ∀ {k : ℤ} {S : SemiSimplexCategory} (A : d.matrixAdjointData.ProjectiveAd k S),
  (mapProjectiveAdData F d d' h A.val).IsAd d'.matrixAdjointData)

def projectiveStableMapOfValidity :
    canonicalProjectiveStableChains d ⟶ canonicalProjectiveStableChains d' :=
  (canonicalProjectiveStableData d).stableMap (canonicalProjectiveStableData d')
    (fun k => mapProjectiveAdLevel F d d' h valid k)
    (by
      intro k n A ha
      change A.val = zeroProjectiveAdDataAt d.matrixAdjointData (canonicalZeroProjectiveChain C) k ⦋n⦌ₛ at ha
      change mapProjectiveAdData F d d' h A.val =
        zeroProjectiveAdDataAt d'.matrixAdjointData (canonicalZeroProjectiveChain D) k ⦋n⦌ₛ
      rw [ha,mapZeroProjectiveAdDataAt])
    (by
      intro k n A B hab
      change B.val = coneAdDataAt d.matrixAdjointData (canonicalZeroProjectiveChain C)
        (canonicalZeroProjectiveChain_isZero C) A.val at hab
      change mapProjectiveAdData F d d' h B.val =
        coneAdDataAt d'.matrixAdjointData (canonicalZeroProjectiveChain D)
          (canonicalZeroProjectiveChain_isZero D) (mapProjectiveAdData F d d' h A.val)
      rw [hab,mapConeProjectiveAdDataAt])

theorem projectiveStableMapOfValidity_spec :
    IsCanonicalProjectiveStableMap F d d' h (projectiveStableMapOfValidity F d d' h valid) := by
  intro k n A
  refine ⟨⟨mapProjectiveAdData F d d' h A.val,valid A⟩,rfl,?_⟩
  let P := canonicalProjectiveStableData d
  let Q := canonicalProjectiveStableData d'
  let f := mapProjectiveAdLevel F d d' h valid
  let j : ℤ := (n : ℤ)-k
  change (Q.relationSubmodule j).mkQ ((P.rawMap Q f).f j (P.rawGenerator k n j rfl A)) =
    (Q.relationSubmodule j).mkQ (Q.rawGenerator k n j rfl ⟨_,valid A⟩)
  exact congrArg (Q.relationSubmodule j).mkQ (P.rawMap_generator Q f k n j rfl A)

theorem canonicalProjectiveStableMap_ext
    {L₁ L₂ : canonicalProjectiveStableChains d ⟶ canonicalProjectiveStableChains d'}
    (hs₁ : IsCanonicalProjectiveStableMap F d d' h L₁)
    (hs₂ : IsCanonicalProjectiveStableMap F d d' h L₂) : L₁=L₂ := by
  apply HomologicalComplex.Hom.ext
  funext j
  apply (canonicalProjectiveStableData d).stableDegree_hom_ext j
  intro k n e A
  subst j
  obtain ⟨B₁,h₁,hL₁⟩ := hs₁ k n A
  obtain ⟨B₂,h₂,hL₂⟩ := hs₂ k n A
  have hB : B₁=B₂ := Subtype.ext (h₁.trans h₂.symm)
  subst B₂
  exact hL₁.trans hL₂.symm

theorem projectiveStableMapOfValidity_congr {F' : C ⥤ D} [F'.Additive]
    (h' : ∀ {X Y : C} (f : X ⟶ Y), F'.map (d.adj X Y f) = d'.adj (F'.obj X) (F'.obj Y) (F'.map f))
    (valid' : ∀ {k : ℤ} {S : SemiSimplexCategory} (A : d.matrixAdjointData.ProjectiveAd k S),
      (mapProjectiveAdData F' d d' h' A.val).IsAd d'.matrixAdjointData)
    (e : F=F') :
    projectiveStableMapOfValidity F d d' h valid = projectiveStableMapOfValidity F' d d' h' valid' := by
  subst F'
  rfl

theorem projectiveStableMapOfValidity_id
    (valid : ∀ {k : ℤ} {S : SemiSimplexCategory} (A : d.matrixAdjointData.ProjectiveAd k S),
      (mapProjectiveAdData (𝟭 C) d d (idAdjointCompatible d) A.val).IsAd d.matrixAdjointData) :
    projectiveStableMapOfValidity (𝟭 C) d d (idAdjointCompatible d) valid = 𝟙 _ := by
  refine canonicalProjectiveStableMap_ext (𝟭 C) d d (idAdjointCompatible d)
    (projectiveStableMapOfValidity_spec (𝟭 C) d d (idAdjointCompatible d) valid) ?_
  intro k n A
  exact ⟨A,(mapProjectiveAdData_id d A.val).symm,rfl⟩

section Composition

variable {E : Type v} [Category.{v} E] [Preadditive E] (K : D ⥤ E) [K.Additive]
    (d'' : AdditiveAdjoint E)
    (g : ∀ {X Y : D} (f : X ⟶ Y), K.map (d'.adj X Y f) = d''.adj (K.obj X) (K.obj Y) (K.map f))
    (valid' : ∀ {k : ℤ} {S : SemiSimplexCategory} (A : d'.matrixAdjointData.ProjectiveAd k S),
      (mapProjectiveAdData K d' d'' g A.val).IsAd d''.matrixAdjointData)
    (valid'' : ∀ {k : ℤ} {S : SemiSimplexCategory} (A : d.matrixAdjointData.ProjectiveAd k S),
      (mapProjectiveAdData (F⋙K) d d'' (compAdjointCompatible d F K d' d'' h g) A.val).IsAd d''.matrixAdjointData)

theorem projectiveStableMapOfValidity_comp :
    projectiveStableMapOfValidity (F⋙K) d d'' (compAdjointCompatible d F K d' d'' h g) valid'' =
      projectiveStableMapOfValidity F d d' h valid ≫ projectiveStableMapOfValidity K d' d'' g valid' := by
  let hComp {X Y : C} (f : X ⟶ Y) := compAdjointCompatible d F K d' d'' h g f
  refine canonicalProjectiveStableMap_ext (F⋙K) d d'' hComp
    (projectiveStableMapOfValidity_spec (F⋙K) d d'' hComp valid'') ?_
  intro k n A
  obtain ⟨B,hB,eB⟩ := projectiveStableMapOfValidity_spec F d d' h valid k n A
  obtain ⟨Z,hZ,eZ⟩ := projectiveStableMapOfValidity_spec K d' d'' g valid' k n B
  refine ⟨Z,hZ.trans ((congrArg (mapProjectiveAdData K d' d'' g) hB).trans
    (mapProjectiveAdData_comp F d d' h K d'' g A.val).symm),?_⟩
  change (projectiveStableMapOfValidity K d' d'' g valid').f ((n:ℤ)-k)
    ((projectiveStableMapOfValidity F d d' h valid).f ((n:ℤ)-k)
      (canonicalProjectiveStableGenerator d k n A)) = canonicalProjectiveStableGenerator d'' k n Z
  exact (congrArg (fun x => (projectiveStableMapOfValidity K d' d'' g valid').f ((n:ℤ)-k) x) eB).trans eZ

end Composition

end StableMaps


section OrbitSpectra

open Bost Bost.CrossedProduct

variable {G S T U : Type} [Group G] [MulAction G S] [MulAction G T] [MulAction G U]

abbrev StrictProjectiveAdTransport : Prop :=
  ∀ {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))
    {k : ℤ} {P : SemiSimplexCategory} (A : d.matrixAdjointData.ProjectiveAd k P),
    (mapProjectiveAdData F d d' h A.val).IsAd d'.matrixAdjointData

theorem strictProjectiveAdTransport : StrictProjectiveAdTransport := by
  intro C D _ _ _ _ F _ d d' h k S A
  apply mapProjectiveAdData_isAd_of_preserves F d d' h A
  intro T e c hc
  exact ⟨projectiveAdBoundaryMapIsColimit d.matrixAdjointData (completedProjectiveFunctor F)
    (A.val.restrict d.matrixAdjointData e) (A.property.restrict d.matrixAdjointData e) c hc⟩

variable (valid : StrictProjectiveAdTransport)

abbrev projectiveStableMap {C D : Type} [Category.{0} C] [Category.{0} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f)) :
    canonicalProjectiveStableChains d ⟶ canonicalProjectiveStableChains d' :=
  projectiveStableMapOfValidity F d d' h (valid F d d' h)

theorem projectiveStableMap_comp {C D E : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    [Preadditive C] [Preadditive D] [Preadditive E] (F : C ⥤ D) [F.Additive]
    (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))
    (K : D ⥤ E) [K.Additive] (d'' : AdditiveAdjoint E)
    (g : ∀ {X Y : D} (f : X ⟶ Y), K.map (d'.adj X Y f) = d''.adj (K.obj X) (K.obj Y) (K.map f)) :
    projectiveStableMap valid (F⋙K) d d'' (compAdjointCompatible d F K d' d'' h g) =
      projectiveStableMap valid F d d' h ≫ projectiveStableMap valid K d' d'' g :=
  projectiveStableMapOfValidity_comp F d d' h (valid F d d' h) K d'' g (valid K d' d'' g)
    (valid (F⋙K) d d'' (compAdjointCompatible d F K d' d'' h g))

theorem projectiveStableMap_congr {C D : Type} [Category.{0} C] [Category.{0} D]
    [Preadditive C] [Preadditive D] {F K : C ⥤ D} [F.Additive] [K.Additive]
    (e : F=K) (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))
    (g : ∀ {X Y : C} (f : X ⟶ Y), K.map (d.adj X Y f) = d'.adj (K.obj X) (K.obj Y) (K.map f)) :
    projectiveStableMap valid F d d' h = projectiveStableMap valid K d d' g :=
  projectiveStableMapOfValidity_congr F d d' h (valid F d d' h) g (valid K d d' g) e

private theorem projectiveStableMap_eq_id {C : Type} [Category.{0} C] [Preadditive C]
    (F : C ⥤ C) [F.Additive] (d : AdditiveAdjoint C)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d.adj (F.obj X) (F.obj Y) (F.map f))
    (e : F=𝟭 C) : projectiveStableMap valid F d d h = 𝟙 _ :=
  (projectiveStableMap_congr valid e d d h (idAdjointCompatible d)).trans
    (projectiveStableMapOfValidity_id d (valid (𝟭 C) d d (idAdjointCompatible d)))

private theorem projectiveStableMap_comp_id {C D : Type} [Category.{0} C] [Category.{0} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] (K : D ⥤ C) [K.Additive]
    (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))
    (g : ∀ {X Y : D} (f : X ⟶ Y), K.map (d'.adj X Y f) = d.adj (K.obj X) (K.obj Y) (K.map f))
    (e : F⋙K=𝟭 C) : projectiveStableMap valid F d d' h ≫ projectiveStableMap valid K d' d g = 𝟙 _ :=
  (projectiveStableMap_comp valid F d d' h K d g).symm.trans
    (projectiveStableMap_eq_id valid (F⋙K) d (compAdjointCompatible d F K d' d h g) e)

variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B]
  (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]

theorem transportObjectsAdjoint (m : S →[G] T) {X Y : TransportCategory.Obj α S} (a : X ⟶ Y) :
    (TransportCategory.mapObjects (α:=α) m).map ((transportAdjointData α).adj X Y a) =
      (transportAdjointData α).adj _ _ ((TransportCategory.mapObjects (α:=α) m).map a) :=
  Subtype.ext rfl

theorem algebraicTransportObjectsAdjoint (m : S →[G] T)
    {X Y : AlgebraicTransport.Obj G S} (a : X ⟶ Y) :
    (AlgebraicTransport.mapObjects m).map ((algebraicAdjointData G S).adj X Y a) =
      (algebraicAdjointData G T).adj _ _ ((AlgebraicTransport.mapObjects m).map a) :=
  Subtype.ext rfl

abbrev transportProjectiveChains :=
  canonicalProjectiveStableChains (transportAdjointData (S:=S) α)

abbrev algebraicTransportProjectiveChains (G S : Type) [Group G] [MulAction G S] :=
  canonicalProjectiveStableChains (algebraicAdjointData G S)

def transportProjectiveChainMap (m : S →[G] T) :
    transportProjectiveChains (S:=S) α ⟶ transportProjectiveChains (S:=T) α :=
  projectiveStableMap valid (TransportCategory.mapObjects m) (transportAdjointData α)
    (transportAdjointData α) (transportObjectsAdjoint α m)

def algebraicTransportProjectiveChainMap (m : S →[G] T) :
    algebraicTransportProjectiveChains G S ⟶ algebraicTransportProjectiveChains G T :=
  projectiveStableMap valid (AlgebraicTransport.mapObjects m) (algebraicAdjointData G S)
    (algebraicAdjointData G T) (algebraicTransportObjectsAdjoint m)

theorem transportProjectiveChainMap_id :
    transportProjectiveChainMap valid α (MulActionHom.id G : S →[G] S) = 𝟙 _ := by
  exact projectiveStableMap_eq_id valid (TransportCategory.mapObjects (MulActionHom.id G : S →[G] S))
    (transportAdjointData α) (transportObjectsAdjoint α (MulActionHom.id G)) rfl

theorem transportProjectiveChainMap_comp (f : S →[G] T) (g : T →[G] U) :
    transportProjectiveChainMap valid α (g.comp f) =
      transportProjectiveChainMap valid α f ≫ transportProjectiveChainMap valid α g := by
  exact projectiveStableMap_comp valid (TransportCategory.mapObjects f) (transportAdjointData α)
    (transportAdjointData α) (transportObjectsAdjoint α f) (TransportCategory.mapObjects g)
    (transportAdjointData α) (transportObjectsAdjoint α g)

theorem algebraicTransportProjectiveChainMap_id :
    algebraicTransportProjectiveChainMap valid (MulActionHom.id G : S →[G] S) = 𝟙 _ := by
  exact projectiveStableMap_eq_id valid (AlgebraicTransport.mapObjects (MulActionHom.id G : S →[G] S))
    (algebraicAdjointData G S) (algebraicTransportObjectsAdjoint (MulActionHom.id G)) rfl

theorem algebraicTransportProjectiveChainMap_comp (f : S →[G] T) (g : T →[G] U) :
    algebraicTransportProjectiveChainMap valid (g.comp f) =
      algebraicTransportProjectiveChainMap valid f ≫ algebraicTransportProjectiveChainMap valid g := by
  exact projectiveStableMap_comp valid (AlgebraicTransport.mapObjects f) (algebraicAdjointData G S)
    (algebraicAdjointData G T) (algebraicTransportObjectsAdjoint f) (AlgebraicTransport.mapObjects g)
    (algebraicAdjointData G U) (algebraicTransportObjectsAdjoint g)

def transportOrbitProjectiveSpectrum : Orbit G ⥤ ChainComplex (ModuleCat.{1} ℚ) ℤ where
  obj K := transportProjectiveChains (S:=G ⧸ K.subgroup) α
  map m := transportProjectiveChainMap valid α m
  map_id _ := transportProjectiveChainMap_id valid α
  map_comp f g := transportProjectiveChainMap_comp valid α f g

def algebraicOrbitProjectiveSpectrum (G : Type) [Group G] :
    Orbit G ⥤ ChainComplex (ModuleCat.{1} ℚ) ℤ where
  obj K := algebraicTransportProjectiveChains G (G ⧸ K.subgroup)
  map m := algebraicTransportProjectiveChainMap valid m
  map_id _ := algebraicTransportProjectiveChainMap_id valid
  map_comp f g := algebraicTransportProjectiveChainMap_comp valid f g

def transportSpectrumCompletion (G S : Type) [Group G] [MulAction G S] :
    algebraicTransportProjectiveChains G S ⟶
      transportProjectiveChains (S:=S) (AlgebraicTransport.trivialAction (G:=G)) :=
  projectiveStableMap valid AlgebraicTransport.completion (algebraicAdjointData G S)
    (transportAdjointData (AlgebraicTransport.trivialAction (G:=G))) AlgebraicTransport.completion_adjoint

def orbitSpectrumCompletion (G : Type) [Group G] :
    algebraicOrbitProjectiveSpectrum valid G ⟶
      transportOrbitProjectiveSpectrum valid (AlgebraicTransport.trivialAction (G:=G)) where
  app K := transportSpectrumCompletion valid G (G ⧸ K.subgroup)
  naturality K L f := by
    let S := G ⧸ K.subgroup
    let T := G ⧸ L.subgroup
    let a := AlgebraicTransport.trivialAction (G:=G)
    let F := AlgebraicTransport.mapObjects f
    let J := TransportCategory.mapObjects (α:=a) f
    let C := AlgebraicTransport.completion (G:=G) (S:=S)
    let D := AlgebraicTransport.completion (G:=G) (S:=T)
    let d₀ := algebraicAdjointData G S
    let d₁ := algebraicAdjointData G T
    let d₂ := transportAdjointData (S:=S) a
    let d₃ := transportAdjointData (S:=T) a
    let hF {X Y : AlgebraicTransport.Obj G S} (p : X ⟶ Y) := algebraicTransportObjectsAdjoint f p
    let hJ {X Y : TransportCategory.Obj a S} (p : X ⟶ Y) := transportObjectsAdjoint a f p
    let hC {X Y : AlgebraicTransport.Obj G S} (p : X ⟶ Y) := AlgebraicTransport.completion_adjoint p
    let hD {X Y : AlgebraicTransport.Obj G T} (p : X ⟶ Y) := AlgebraicTransport.completion_adjoint p
    exact (projectiveStableMap_comp valid F d₀ d₁ hF D d₃ hD).symm.trans
      ((projectiveStableMap_congr valid (AlgebraicTransport.completion_natural f) d₀ d₃
        (compAdjointCompatible d₀ F D d₁ d₃ hF hD) (compAdjointCompatible d₀ C J d₂ d₃ hC hJ)).trans
        (projectiveStableMap_comp valid C d₀ d₂ hC J d₃ hJ))

def transportCoefficientSpectrumMap (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a)) :
    transportProjectiveChains (S:=S) α ⟶ transportProjectiveChains (S:=S) β :=
  projectiveStableMap valid (transportCoefficientFunctor α β f hf) (transportAdjointData α)
    (transportAdjointData β) (transportCoefficientFunctor_adjoint α β f hf)


theorem transportCoefficientSpectrumMap_id :
    transportCoefficientSpectrumMap (S:=S) valid α α (StarAlgHom.id ℂ A) (fun _ _ => rfl) = 𝟙 _ := by
  let f := StarAlgHom.id ℂ A
  let hf : ∀ g a, f (α g a) = α g (f a) := fun _ _ => rfl
  let F := transportCoefficientFunctor (S:=S) α α f hf
  let _ : F.Additive := transportCoefficientFunctor_additive (S:=S) α α f hf
  have hF : F = 𝟭 _ := by
    fapply CategoryTheory.Functor.ext
    · rintro ⟨s⟩
      rfl
    · intro s t f
      change F.map f = eqToHom (rfl : s=s) ≫ f ≫ eqToHom (rfl : t=t)
      have hm : F.map f = f :=
        Subtype.ext (CrossedProduct.ext (fun _ => rfl))
      exact hm.trans ((Category.id_comp (f ≫ 𝟙 t)).trans (Category.comp_id f)).symm
  exact projectiveStableMap_eq_id valid F (transportAdjointData α) (transportCoefficientFunctor_adjoint α α f hf) hF

theorem transportCoefficientSpectrumMap_congr {f g : A →⋆ₐ[ℂ] B}
    (hf : ∀ x a, f (α x a)=β x (f a)) (hg : ∀ x a, g (α x a)=β x (g a)) (e : f=g) :
    transportCoefficientSpectrumMap (S:=S) valid α β f hf =
      transportCoefficientSpectrumMap (S:=S) valid α β g hg := by
  subst g
  rfl

section CoefficientComposition

variable {D : Type} [CStarAlgebra D] (ε : IsometricAction ℂ G D) [ε.PreservesStar]
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a))
    (g : B →⋆ₐ[ℂ] D) (hg : ∀ h b, g (β h b)=ε h (g b))

theorem transportCoefficientSpectrumMap_comp :
    transportCoefficientSpectrumMap (S:=S) valid α β f hf ≫
      transportCoefficientSpectrumMap (S:=S) valid β ε g hg =
    transportCoefficientSpectrumMap (S:=S) valid α ε (g.comp f)
      (coefficientCompositeEquivariant α β ε f hf g hg) := by
  unfold transportCoefficientSpectrumMap
  rw [← projectiveStableMap_comp valid]
  apply projectiveStableMap_congr valid (transportCoefficientFunctor_comp α β ε f hf g hg)

end CoefficientComposition

def transportOrbitCoefficientSpectrumMap (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a)) :
    transportOrbitProjectiveSpectrum valid α ⟶ transportOrbitProjectiveSpectrum valid β where
  app K := transportCoefficientSpectrumMap (S:=G ⧸ K.subgroup) valid α β f hf
  naturality K L m := by
    change transportProjectiveChainMap valid α m ≫ transportCoefficientSpectrumMap valid α β f hf =
      transportCoefficientSpectrumMap valid α β f hf ≫ transportProjectiveChainMap valid β m
    unfold transportProjectiveChainMap transportCoefficientSpectrumMap
    rw [← projectiveStableMap_comp valid,← projectiveStableMap_comp valid]
    apply projectiveStableMap_congr valid rfl



def finiteStabilizerTransportSpectrumIso (G S : Type) [Group G] [MulAction G S]
    (hf : ∀ s : S, Finite (MulAction.stabilizer G s)) :
    algebraicTransportProjectiveChains G S ≅
      transportProjectiveChains (S:=S) (AlgebraicTransport.trivialAction (G:=G)) where
  hom := transportSpectrumCompletion valid G S
  inv := projectiveStableMap valid (algebraicCompletionInverse G S hf)
    (transportAdjointData (AlgebraicTransport.trivialAction (G:=G))) (algebraicAdjointData G S)
    (fun a => algebraicCompletionInverse_adjoint G S hf a)
  hom_inv_id := by
    exact projectiveStableMap_comp_id valid AlgebraicTransport.completion (algebraicCompletionInverse G S hf)
      (algebraicAdjointData G S) (transportAdjointData (AlgebraicTransport.trivialAction (G:=G)))
      AlgebraicTransport.completion_adjoint (fun a => algebraicCompletionInverse_adjoint G S hf a)
      (algebraicCompletion_inverse_comp G S hf)
  inv_hom_id := by
    exact projectiveStableMap_comp_id valid (algebraicCompletionInverse G S hf) AlgebraicTransport.completion
      (transportAdjointData (AlgebraicTransport.trivialAction (G:=G))) (algebraicAdjointData G S)
      (fun a => algebraicCompletionInverse_adjoint G S hf a) AlgebraicTransport.completion_adjoint
      (algebraicCompletion_comp_inverse G S hf)

def finiteOrbitSpectrumCompletionIso (G : Type) [Group G] :
    (Orbit.FiniteOrbits G).ι ⋙ algebraicOrbitProjectiveSpectrum valid G ≅
      (Orbit.FiniteOrbits G).ι ⋙ transportOrbitProjectiveSpectrum valid (AlgebraicTransport.trivialAction (G:=G)) :=
  let component (K : (Orbit.FiniteOrbits G).FullSubcategory) :
      ((Orbit.FiniteOrbits G).ι ⋙ algebraicOrbitProjectiveSpectrum valid G).obj K ≅
      ((Orbit.FiniteOrbits G).ι ⋙ transportOrbitProjectiveSpectrum valid (AlgebraicTransport.trivialAction (G:=G))).obj K := by
    letI : Finite K.obj.subgroup := K.property
    exact finiteStabilizerTransportSpectrumIso valid G (G ⧸ K.obj.subgroup) (finiteOrbitStabilizer G K.obj.subgroup)
  NatIso.ofComponents component (by
    intro K L f
    change (algebraicOrbitProjectiveSpectrum valid G).map f.hom ≫
        transportSpectrumCompletion valid G (G ⧸ L.obj.subgroup) =
      transportSpectrumCompletion valid G (G ⧸ K.obj.subgroup) ≫
        (transportOrbitProjectiveSpectrum valid (AlgebraicTransport.trivialAction (G:=G))).map f.hom
    exact (orbitSpectrumCompletion valid G).naturality f.hom)

section Reduced

variable {R : Type} [NonUnitalCStarAlgebra R]
    (γ : IsometricAction ℂ G R) [γ.PreservesStar]

abbrev transportOrbitAugmentationSpectrumMap :
    transportOrbitProjectiveSpectrum valid (cstarUnitizationAction γ) ⟶
      transportOrbitProjectiveSpectrum valid (AlgebraicTransport.trivialAction (G:=G)) :=
  transportOrbitCoefficientSpectrumMap valid (cstarUnitizationAction γ) (AlgebraicTransport.trivialAction (G:=G))
    transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant γ)

abbrev transportOrbitScalarSpectrumMap :
    transportOrbitProjectiveSpectrum valid (AlgebraicTransport.trivialAction (G:=G)) ⟶
      transportOrbitProjectiveSpectrum valid (cstarUnitizationAction γ) :=
  transportOrbitCoefficientSpectrumMap valid (AlgebraicTransport.trivialAction (G:=G)) (cstarUnitizationAction γ)
    transportUnitizationScalar (transportUnitizationScalar_equivariant γ)

theorem transportOrbitAugmentationSpectrum_split :
    transportOrbitScalarSpectrumMap valid γ ≫ transportOrbitAugmentationSpectrumMap valid γ = 𝟙 _ := by
  apply NatTrans.ext
  funext K
  let b := cstarUnitizationAction γ
  let a := AlgebraicTransport.trivialAction (G:=G)
  let f := transportUnitizationScalar (A:=R)
  let g := transportUnitizationAugmentation (A:=R)
  let hf := transportUnitizationScalar_equivariant γ
  let hg := transportUnitizationAugmentation_equivariant γ
  let S := G ⧸ K.subgroup
  change transportCoefficientSpectrumMap (S:=S) valid a b f hf ≫
    transportCoefficientSpectrumMap (S:=S) valid b a g hg = 𝟙 _
  have hgf : g.comp f = StarAlgHom.id ℂ ℂ := by
    apply StarAlgHom.ext
    intro z
    rfl
  rw [transportCoefficientSpectrumMap_comp]
  exact (transportCoefficientSpectrumMap_congr (S:=S) valid a a _ _ hgf).trans
    (transportCoefficientSpectrumMap_id (S:=S) valid a)

def reducedOrbitRationalSpectrumDiagram : Orbit G ⥤ ChainComplex (ModuleCat.{1} ℚ) ℤ where
  obj K := kernel ((transportOrbitAugmentationSpectrumMap valid γ).app K)
  map m := kernel.map _ _
    ((transportOrbitProjectiveSpectrum valid (cstarUnitizationAction γ)).map m)
    ((transportOrbitProjectiveSpectrum valid (AlgebraicTransport.trivialAction (G:=G))).map m)
    ((transportOrbitAugmentationSpectrumMap valid γ).naturality m).symm
  map_id K := by
    apply (cancel_mono (kernel.ι ((transportOrbitAugmentationSpectrumMap valid γ).app K))).mp
    rw [kernel.lift_ι,CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]
  map_comp {K L M} f g := by
    apply (cancel_mono (kernel.ι ((transportOrbitAugmentationSpectrumMap valid γ).app M))).mp
    simp only [Category.assoc,kernel.lift_ι,kernel.lift_ι_assoc,CategoryTheory.Functor.map_comp]

theorem reducedOrbitRationalSpectrumDiagram_map_ι {K L : Orbit G} (m : K ⟶ L) :
    (reducedOrbitRationalSpectrumDiagram valid γ).map m ≫ kernel.ι ((transportOrbitAugmentationSpectrumMap valid γ).app L) =
      kernel.ι ((transportOrbitAugmentationSpectrumMap valid γ).app K) ≫
        (transportOrbitProjectiveSpectrum valid (cstarUnitizationAction γ)).map m :=
  kernel.lift_ι _ _ _


section ReducedCoefficientMap

variable {R' R'' : Type} [NonUnitalCStarAlgebra R'] [NonUnitalCStarAlgebra R'']
    (γ' : IsometricAction ℂ G R') (γ'' : IsometricAction ℂ G R'')
    [γ'.PreservesStar] [γ''.PreservesStar]
    (f : R →⋆ₙₐ[ℂ] R') (hf : ∀ g x, f (γ g x) = γ' g (f x))
    (g : R' →⋆ₙₐ[ℂ] R'') (hg : ∀ h x, g (γ' h x) = γ'' h (g x))

abbrev unitizedOrbitCoefficientSpectrumMap :
    transportOrbitProjectiveSpectrum valid (cstarUnitizationAction γ) ⟶
      transportOrbitProjectiveSpectrum valid (cstarUnitizationAction γ') :=
  transportOrbitCoefficientSpectrumMap valid (cstarUnitizationAction γ) (cstarUnitizationAction γ')
    (Unitization.starMap f) (unitizationCoefficientMap_equivariant γ γ' f hf)

theorem unitizedOrbitCoefficientSpectrumMap_augmentation :
    unitizedOrbitCoefficientSpectrumMap valid γ γ' f hf ≫ transportOrbitAugmentationSpectrumMap valid γ' =
      transportOrbitAugmentationSpectrumMap valid γ := by
  apply NatTrans.ext
  funext K
  change transportCoefficientSpectrumMap (S:=G ⧸ K.subgroup) valid
    (cstarUnitizationAction γ) (cstarUnitizationAction γ')
      (Unitization.starMap f) (unitizationCoefficientMap_equivariant γ γ' f hf) ≫
    transportCoefficientSpectrumMap (S:=G ⧸ K.subgroup) valid (cstarUnitizationAction γ')
      (AlgebraicTransport.trivialAction (G:=G)) transportUnitizationAugmentation
      (transportUnitizationAugmentation_equivariant γ') = _
  rw [transportCoefficientSpectrumMap_comp]
  apply transportCoefficientSpectrumMap_congr
  exact unitizationCoefficientMap_augmentation f

theorem unitizedOrbitCoefficientSpectrumMap_id :
    unitizedOrbitCoefficientSpectrumMap valid γ γ (NonUnitalStarAlgHom.id ℂ R) (fun _ _ => rfl) = 𝟙 _ := by
  apply NatTrans.ext
  funext K
  change transportCoefficientSpectrumMap (S:=G ⧸ K.subgroup) valid
    (cstarUnitizationAction γ) (cstarUnitizationAction γ)
      (Unitization.starMap (NonUnitalStarAlgHom.id ℂ R)) _ = 𝟙 _
  exact (transportCoefficientSpectrumMap_congr _ _ _ _ _ (Unitization.starMap_id (R:=ℂ) (B:=R))).trans
    (transportCoefficientSpectrumMap_id _ _)

theorem unitizedOrbitCoefficientSpectrumMap_comp :
    unitizedOrbitCoefficientSpectrumMap valid γ γ' f hf ≫ unitizedOrbitCoefficientSpectrumMap valid γ' γ'' g hg =
      unitizedOrbitCoefficientSpectrumMap valid γ γ'' (g.comp f)
        (reducedCoefficientCompositeEquivariant γ γ' γ'' f hf g hg) := by
  apply NatTrans.ext
  funext K
  change transportCoefficientSpectrumMap (S:=G ⧸ K.subgroup) valid
      (cstarUnitizationAction γ) (cstarUnitizationAction γ') (Unitization.starMap f) _ ≫
    transportCoefficientSpectrumMap (S:=G ⧸ K.subgroup) valid
      (cstarUnitizationAction γ') (cstarUnitizationAction γ'') (Unitization.starMap g) _ =
    transportCoefficientSpectrumMap (S:=G ⧸ K.subgroup) valid
      (cstarUnitizationAction γ) (cstarUnitizationAction γ'') (Unitization.starMap (g.comp f)) _
  rw [transportCoefficientSpectrumMap_comp]
  apply transportCoefficientSpectrumMap_congr
  exact Unitization.starMap_comp.symm

def reducedOrbitCoefficientChainMap (K : Orbit G) :
    (reducedOrbitRationalSpectrumDiagram valid γ).obj K ⟶ (reducedOrbitRationalSpectrumDiagram valid γ').obj K :=
  Banach.reducedStableChainMap _ _ ((unitizedOrbitCoefficientSpectrumMap valid γ γ' f hf).app K)
    (congrArg (fun η => η.app K) (unitizedOrbitCoefficientSpectrumMap_augmentation valid γ γ' f hf))

theorem reducedOrbitCoefficientChainMap_ι (K : Orbit G) :
    reducedOrbitCoefficientChainMap valid γ γ' f hf K ≫ kernel.ι ((transportOrbitAugmentationSpectrumMap valid γ').app K) =
      kernel.ι ((transportOrbitAugmentationSpectrumMap valid γ).app K) ≫
        (unitizedOrbitCoefficientSpectrumMap valid γ γ' f hf).app K :=
  Banach.reducedStableChainMap_ι _ _ _ _

def reducedOrbitRationalSpectrumCoefficientMap :
    reducedOrbitRationalSpectrumDiagram valid γ ⟶ reducedOrbitRationalSpectrumDiagram valid γ' where
  app K := reducedOrbitCoefficientChainMap valid γ γ' f hf K
  naturality K L m := by
    let p := (reducedOrbitRationalSpectrumDiagram valid γ).map m
    let q := (reducedOrbitRationalSpectrumDiagram valid γ').map m
    let s := reducedOrbitCoefficientChainMap valid γ γ' f hf K
    let t := reducedOrbitCoefficientChainMap valid γ γ' f hf L
    let η := unitizedOrbitCoefficientSpectrumMap valid γ γ' f hf
    let j := kernel.ι ((transportOrbitAugmentationSpectrumMap valid γ).app K)
    let j' := kernel.ι ((transportOrbitAugmentationSpectrumMap valid γ').app L)
    let l := kernel.ι ((transportOrbitAugmentationSpectrumMap valid γ).app L)
    let k := kernel.ι ((transportOrbitAugmentationSpectrumMap valid γ').app K)
    let u := (transportOrbitProjectiveSpectrum valid (cstarUnitizationAction γ)).map m
    let v := (transportOrbitProjectiveSpectrum valid (cstarUnitizationAction γ')).map m
    have hp : p ≫ l = j ≫ u := reducedOrbitRationalSpectrumDiagram_map_ι valid γ m
    have hq : q ≫ j' = k ≫ v := reducedOrbitRationalSpectrumDiagram_map_ι valid γ' m
    have hs : s ≫ k = j ≫ η.app K := reducedOrbitCoefficientChainMap_ι valid γ γ' f hf K
    have ht : t ≫ j' = l ≫ η.app L := reducedOrbitCoefficientChainMap_ι valid γ γ' f hf L
    have hp' : (p ≫ l) ≫ η.app L = (j ≫ u) ≫ η.app L :=
      congrArg (fun b : (reducedOrbitRationalSpectrumDiagram valid γ).obj K ⟶
        (transportOrbitProjectiveSpectrum valid (cstarUnitizationAction γ)).obj L => b ≫ η.app L) hp
    have hs' : (j ≫ η.app K) ≫ v = (s ≫ k) ≫ v :=
      congrArg (fun b : (reducedOrbitRationalSpectrumDiagram valid γ).obj K ⟶
        (transportOrbitProjectiveSpectrum valid (cstarUnitizationAction γ')).obj K => b ≫ v) hs.symm
    have hLeft : (p ≫ t) ≫ j' = j ≫ u ≫ η.app L :=
      (Category.assoc p t j').trans ((congrArg (p ≫ ·) ht).trans
        ((Category.assoc p l (η.app L)).symm.trans (hp'.trans (Category.assoc j u (η.app L)))))
    have hRight : j ≫ η.app K ≫ v = (s ≫ q) ≫ j' :=
      (Category.assoc j (η.app K) v).symm.trans (hs'.trans ((Category.assoc s k v).trans
        ((congrArg (s ≫ ·) hq.symm).trans (Category.assoc s q j').symm)))
    apply (cancel_mono j').mp
    exact hLeft.trans ((congrArg (j ≫ ·) (η.naturality m)).trans hRight)

theorem reducedOrbitRationalSpectrumCoefficientMap_id :
    reducedOrbitRationalSpectrumCoefficientMap valid γ γ (NonUnitalStarAlgHom.id ℂ R) (fun _ _ => rfl) = 𝟙 _ := by
  apply NatTrans.ext
  funext K
  let f := NonUnitalStarAlgHom.id ℂ R
  let hf : ∀ g a, f (γ g a) = γ g (f a) := fun _ _ => rfl
  let j := kernel.ι ((transportOrbitAugmentationSpectrumMap valid γ).app K)
  have h := congrArg (fun η => η.app K) (unitizedOrbitCoefficientSpectrumMap_id valid γ)
  apply (cancel_mono j).mp
  change reducedOrbitCoefficientChainMap valid γ γ f hf K ≫ j = 𝟙 _ ≫ j
  exact (reducedOrbitCoefficientChainMap_ι valid γ γ f hf K).trans
    ((congrArg (j ≫ ·) h).trans ((Category.comp_id j).trans (Category.id_comp j).symm))

theorem reducedOrbitRationalSpectrumCoefficientMap_comp :
    reducedOrbitRationalSpectrumCoefficientMap valid γ γ' f hf ≫
      reducedOrbitRationalSpectrumCoefficientMap valid γ' γ'' g hg =
    reducedOrbitRationalSpectrumCoefficientMap valid γ γ'' (g.comp f)
      (reducedCoefficientCompositeEquivariant γ γ' γ'' f hf g hg) := by
  apply NatTrans.ext
  funext K
  let p := reducedOrbitCoefficientChainMap valid γ γ' f hf K
  let q := reducedOrbitCoefficientChainMap valid γ' γ'' g hg K
  let hgf := reducedCoefficientCompositeEquivariant γ γ' γ'' f hf g hg
  let r := reducedOrbitCoefficientChainMap valid γ γ'' (g.comp f) hgf K
  let η := unitizedOrbitCoefficientSpectrumMap valid γ γ' f hf
  let μ := unitizedOrbitCoefficientSpectrumMap valid γ' γ'' g hg
  let ν := unitizedOrbitCoefficientSpectrumMap valid γ γ'' (g.comp f) hgf
  let j := kernel.ι ((transportOrbitAugmentationSpectrumMap valid γ).app K)
  let j' := kernel.ι ((transportOrbitAugmentationSpectrumMap valid γ').app K)
  let j'' := kernel.ι ((transportOrbitAugmentationSpectrumMap valid γ'').app K)
  have h := congrArg (fun θ => θ.app K) (unitizedOrbitCoefficientSpectrumMap_comp valid γ γ' γ'' f hf g hg)
  have hp : p ≫ j' = j ≫ η.app K := reducedOrbitCoefficientChainMap_ι valid γ γ' f hf K
  have hq : q ≫ j'' = j' ≫ μ.app K := reducedOrbitCoefficientChainMap_ι valid γ' γ'' g hg K
  have hp' : (p ≫ j') ≫ μ.app K = (j ≫ η.app K) ≫ μ.app K :=
    congrArg (fun b : (reducedOrbitRationalSpectrumDiagram valid γ).obj K ⟶
      (transportOrbitProjectiveSpectrum valid (cstarUnitizationAction γ')).obj K => b ≫ μ.app K) hp
  have hLeft : (p ≫ q) ≫ j'' = j ≫ η.app K ≫ μ.app K :=
    (Category.assoc p q j'').trans ((congrArg (p ≫ ·) hq).trans
      ((Category.assoc p j' (μ.app K)).symm.trans (hp'.trans (Category.assoc j (η.app K) (μ.app K)))))
  apply (cancel_mono j'').mp
  change (p ≫ q) ≫ j'' = r ≫ j''
  exact hLeft.trans ((congrArg (j ≫ ·) h).trans (reducedOrbitCoefficientChainMap_ι valid γ γ'' (g.comp f) hgf K).symm)

end ReducedCoefficientMap

end Reduced

section Terminal

variable (G : Type) [Group G]

theorem terminalOrbitSubsingleton : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
  ⟨fun x y => Quotient.inductionOn₂' x y (fun g h =>
    QuotientGroup.eq.mpr (Subgroup.mem_top (g⁻¹ * h)))⟩

def terminalTransportFromRing : SingleObj (L1GroupAlgebra G) ⥤ TerminalTransport G where
  obj _ := terminalTransportPoint G
  map f := ⟨f,fun _ hg => False.elim (hg ((terminalOrbitSubsingleton G).elim _ _))⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

instance terminalTransportFromRing_additive : (terminalTransportFromRing G).Additive where
  map_add := Subtype.ext rfl

theorem terminalTransportToRing_adjoint {X Y : TerminalTransport G} (f : X ⟶ Y) :
    (terminalTransportToRing G).map
      ((transportAdjointData (AlgebraicTransport.trivialAction (G:=G))).adj X Y f) =
    (singleObjAdjointData (L1GroupAlgebra G)).adj _ _ ((terminalTransportToRing G).map f) := rfl

theorem terminalTransportFromRing_adjoint {X Y : SingleObj (L1GroupAlgebra G)} (f : X ⟶ Y) :
    (terminalTransportFromRing G).map ((singleObjAdjointData (L1GroupAlgebra G)).adj X Y f) =
      (transportAdjointData (AlgebraicTransport.trivialAction (G:=G))).adj _ _ ((terminalTransportFromRing G).map f) :=
  Subtype.ext rfl

theorem terminalTransportToFromRing :
    terminalTransportToRing G ⋙ terminalTransportFromRing G = 𝟭 _ := by
  let _ : Subsingleton (G ⧸ (⊤ : Subgroup G)) := terminalOrbitSubsingleton G
  have hObj (s : TerminalTransport G) : terminalTransportPoint G = s := by
    cases s with
    | mk s => exact congrArg (TransportCategory.Obj.mk) (Subsingleton.elim _ _)
  fapply CategoryTheory.Functor.ext
  · exact hObj
  · intro X Y f
    change (terminalTransportFromRing G).map ((terminalTransportToRing G).map f) =
      eqToHom (hObj X) ≫ f ≫ eqToHom (hObj Y).symm
    obtain rfl := (hObj X).symm
    obtain rfl := (hObj Y).symm
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    exact Subtype.ext rfl

theorem terminalTransportFromToRing :
    terminalTransportFromRing G ⋙ terminalTransportToRing G = 𝟭 _ := by
  fapply CategoryTheory.Functor.ext
  · intro x
    cases x
    rfl
  · intro X Y f
    cases X
    cases Y
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    rfl

def terminalTransportSpectrumIso :
    (transportOrbitProjectiveSpectrum valid (AlgebraicTransport.trivialAction (G:=G))).obj (Orbit.terminal G) ≅
      canonicalProjectiveStableChains (singleObjAdjointData (L1GroupAlgebra G)) where
  hom := projectiveStableMap valid (terminalTransportToRing G)
    (transportAdjointData (AlgebraicTransport.trivialAction (G:=G))) (singleObjAdjointData (L1GroupAlgebra G))
    (fun f => terminalTransportToRing_adjoint G f)
  inv := projectiveStableMap valid (terminalTransportFromRing G)
    (singleObjAdjointData (L1GroupAlgebra G)) (transportAdjointData (AlgebraicTransport.trivialAction (G:=G)))
    (fun f => terminalTransportFromRing_adjoint G f)
  hom_inv_id := by
    exact projectiveStableMap_comp_id valid (terminalTransportToRing G) (terminalTransportFromRing G)
      (transportAdjointData (AlgebraicTransport.trivialAction (G:=G))) (singleObjAdjointData (L1GroupAlgebra G))
      (terminalTransportToRing_adjoint G) (terminalTransportFromRing_adjoint G) (terminalTransportToFromRing G)
  inv_hom_id := by
    exact projectiveStableMap_comp_id valid (terminalTransportFromRing G) (terminalTransportToRing G)
      (singleObjAdjointData (L1GroupAlgebra G)) (transportAdjointData (AlgebraicTransport.trivialAction (G:=G)))
      (terminalTransportFromRing_adjoint G) (terminalTransportToRing_adjoint G) (terminalTransportFromToRing G)

def terminalAlgebraicTransportFromRing : SingleObj (MonoidAlgebra ℂ G) ⥤ TerminalAlgebraicTransport G where
  obj _ := ⟨((1:G) : G ⧸ (⊤ : Subgroup G))⟩
  map f := ⟨f,fun _ hg => False.elim (hg ((terminalOrbitSubsingleton G).elim _ _))⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

instance terminalAlgebraicTransportFromRing_additive : (terminalAlgebraicTransportFromRing G).Additive where
  map_add := Subtype.ext rfl

theorem terminalAlgebraicTransportToRing_adjoint {X Y : TerminalAlgebraicTransport G} (f : X ⟶ Y) :
    (terminalAlgebraicTransportToRing G).map ((algebraicAdjointData G _).adj X Y f) =
    (singleObjAdjointData (MonoidAlgebra ℂ G)).adj _ _ ((terminalAlgebraicTransportToRing G).map f) := rfl

theorem terminalAlgebraicTransportFromRing_adjoint {X Y : SingleObj (MonoidAlgebra ℂ G)} (f : X ⟶ Y) :
    (terminalAlgebraicTransportFromRing G).map ((singleObjAdjointData (MonoidAlgebra ℂ G)).adj X Y f) =
    (algebraicAdjointData G _).adj _ _ ((terminalAlgebraicTransportFromRing G).map f) :=
  Subtype.ext rfl

theorem terminalAlgebraicTransportToFromRing :
    terminalAlgebraicTransportToRing G ⋙ terminalAlgebraicTransportFromRing G = 𝟭 _ := by
  let _ : Subsingleton (G ⧸ (⊤ : Subgroup G)) := terminalOrbitSubsingleton G
  have hObj (s : TerminalAlgebraicTransport G) :
      (terminalAlgebraicTransportFromRing G).obj (SingleObj.star _) = s := by
    cases s with
    | mk s => exact congrArg (AlgebraicTransport.Obj.mk) (Subsingleton.elim _ _)
  fapply CategoryTheory.Functor.ext
  · exact hObj
  · intro X Y f
    change (terminalAlgebraicTransportFromRing G).map ((terminalAlgebraicTransportToRing G).map f) =
      eqToHom (hObj X) ≫ f ≫ eqToHom (hObj Y).symm
    obtain rfl := (hObj X).symm
    obtain rfl := (hObj Y).symm
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    exact Subtype.ext rfl

theorem terminalAlgebraicTransportFromToRing :
    terminalAlgebraicTransportFromRing G ⋙ terminalAlgebraicTransportToRing G = 𝟭 _ := by
  fapply CategoryTheory.Functor.ext
  · intro x
    cases x
    rfl
  · intro X Y f
    cases X
    cases Y
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    rfl

def terminalAlgebraicTransportSpectrumIso :
    (algebraicOrbitProjectiveSpectrum valid G).obj (Orbit.terminal G) ≅
      canonicalProjectiveStableChains (singleObjAdjointData (MonoidAlgebra ℂ G)) where
  hom := projectiveStableMap valid (terminalAlgebraicTransportToRing G)
    (algebraicAdjointData G _) (singleObjAdjointData (MonoidAlgebra ℂ G))
    (fun f => terminalAlgebraicTransportToRing_adjoint G f)
  inv := projectiveStableMap valid (terminalAlgebraicTransportFromRing G)
    (singleObjAdjointData (MonoidAlgebra ℂ G)) (algebraicAdjointData G _)
    (fun f => terminalAlgebraicTransportFromRing_adjoint G f)
  hom_inv_id := by
    exact projectiveStableMap_comp_id valid (terminalAlgebraicTransportToRing G) (terminalAlgebraicTransportFromRing G)
      (algebraicAdjointData G _) (singleObjAdjointData (MonoidAlgebra ℂ G))
      (terminalAlgebraicTransportToRing_adjoint G) (terminalAlgebraicTransportFromRing_adjoint G)
      (terminalAlgebraicTransportToFromRing G)
  inv_hom_id := by
    exact projectiveStableMap_comp_id valid (terminalAlgebraicTransportFromRing G) (terminalAlgebraicTransportToRing G)
      (singleObjAdjointData (MonoidAlgebra ℂ G)) (algebraicAdjointData G _)
      (terminalAlgebraicTransportFromRing_adjoint G) (terminalAlgebraicTransportToRing_adjoint G)
      (terminalAlgebraicTransportFromToRing G)

theorem terminalTransportSpectrumCompletion_natural :
    (orbitSpectrumCompletion valid G).app (Orbit.terminal G) ≫ (terminalTransportSpectrumIso valid G).hom =
      (terminalAlgebraicTransportSpectrumIso valid G).hom ≫
        projectiveStableMap valid (ringFunctor (groupRingCompletion G))
          (singleObjAdjointData (MonoidAlgebra ℂ G)) (singleObjAdjointData (L1GroupAlgebra G))
          (fun f => groupRingCompletion_involution G f) := by
  let S := G ⧸ (⊤ : Subgroup G)
  let F := AlgebraicTransport.completion (G:=G) (S:=S)
  let K := terminalTransportToRing G
  let F' := terminalAlgebraicTransportToRing G
  let K' := ringFunctor (groupRingCompletion G)
  let d₀ := algebraicAdjointData G S
  let d₁ := transportAdjointData (S:=S) (AlgebraicTransport.trivialAction (G:=G))
  let d₂ := singleObjAdjointData (MonoidAlgebra ℂ G)
  let d₃ := singleObjAdjointData (L1GroupAlgebra G)
  let hF {X Y : TerminalAlgebraicTransport G} (f : X ⟶ Y) := AlgebraicTransport.completion_adjoint f
  let hK {X Y : TerminalTransport G} (f : X ⟶ Y) := terminalTransportToRing_adjoint G f
  let hF' {X Y : TerminalAlgebraicTransport G} (f : X ⟶ Y) := terminalAlgebraicTransportToRing_adjoint G f
  let hK' {X Y : SingleObj (MonoidAlgebra ℂ G)} (f : X ⟶ Y) := groupRingCompletion_involution G f
  have h : F ⋙ K = F' ⋙ K' := rfl
  exact (projectiveStableMap_comp valid F d₀ d₁ hF K d₃ hK).symm.trans
    ((projectiveStableMap_congr valid h d₀ d₃ (compAdjointCompatible d₀ F K d₁ d₃ hF hK)
      (compAdjointCompatible d₀ F' K' d₂ d₃ hF' hK')).trans
      (projectiveStableMap_comp valid F' d₀ d₂ hF' K' d₃ hK'))

end Terminal
end OrbitSpectra

end Novikov
