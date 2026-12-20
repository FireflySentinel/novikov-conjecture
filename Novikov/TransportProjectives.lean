module

public import NovikovDefinitions.OrbitTransport

public import NovikovDefinitions.ProjectiveAdjoint

public import Novikov.AlgebraicTransport
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.CategoryTheory.Idempotents.FunctorExtension

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents
open scoped Classical

namespace Novikov

universe u v w

namespace AdditiveAdjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

theorem matrixAdjoint_id (X : Mat_ C) : matrixAdjoint d (𝟙 X) = 𝟙 X := by
  apply Mat_.hom_ext
  intro i j
  by_cases h : i = j
  · subst j
    change d.adj (X.X i) (X.X i) ((𝟙 X : X ⟶ X) i i) = _
    rw [Mat_.id_apply_self, d.adj_id]
  · change d.adj (X.X j) (X.X i) ((𝟙 X : X ⟶ X) j i) = _
    rw [Mat_.id_apply_of_ne X j i (Ne.symm h), map_zero, Mat_.id_apply_of_ne X i j h]

theorem matrixAdjoint_comp {X Y Z : Mat_ C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    matrixAdjoint d (f ≫ g) = matrixAdjoint d g ≫ matrixAdjoint d f := by
  apply Mat_.hom_ext
  intro i j
  change d.adj (X.X j) (Z.X i) (∑ k : Y.ι, f j k ≫ g k i) =
    ∑ k : Y.ι, d.adj (Y.X k) (Z.X i) (g k i) ≫ d.adj (X.X j) (Y.X k) (f j k)
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => d.adj_comp _ _

theorem matrixAdjoint_adj {X Y : Mat_ C} (f : X ⟶ Y) :
    matrixAdjoint d (matrixAdjoint d f) = f := by
  apply Mat_.hom_ext
  intro i j
  exact d.adj_adj _

theorem projectiveDualObj_dual (P : Karoubi C) : projectiveDualObj d (projectiveDualObj d P) = P := by
  refine Karoubi.ext (P := projectiveDualObj d (projectiveDualObj d P)) (Q := P) rfl ?_
  change d.adj P.X P.X (d.adj P.X P.X P.p) ≫ 𝟙 P.X = 𝟙 P.X ≫ P.p
  rw [d.adj_adj, Category.comp_id, Category.id_comp]

def projectiveDuality : (Karoubi C)ᵒᵖ ⥤ Karoubi C where
  obj P := projectiveDualObj d P.unop
  map f := projectiveAdjoint d f.unop
  map_id P := by apply Karoubi.hom_ext; rfl
  map_comp f g := by
    apply Karoubi.hom_ext
    exact d.adj_comp _ _

end AdditiveAdjoint

section ProjectiveEquivalence

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]

instance [F.Faithful] : F.mapMat_.Faithful where
  map_injective h := by
    apply Mat_.hom_ext
    intro i j
    apply F.map_injective
    exact congrFun (congrFun h i) j

instance [F.Full] : F.mapMat_.Full where
  map_surjective f := ⟨fun i j => F.preimage (f i j), by
    apply Mat_.hom_ext
    intro i j
    exact F.map_preimage (f i j)⟩

def matIsoOfPointwise {ι : Type} [Fintype ι] (x y : ι → D) (e : ∀ i, x i ≅ y i) :
    (⟨ι,x⟩ : Mat_ D) ≅ ⟨ι,y⟩ where
  hom i j := if h : i = j then (e i).hom ≫ eqToHom (congrArg y h) else 0
  inv i j := if h : i = j then (e i).inv ≫ eqToHom (congrArg x h) else 0
  hom_inv_id := by
    apply Mat_.hom_ext
    intro i j
    change (∑ k : ι, (if h : i = k then (e i).hom ≫ eqToHom (congrArg y h) else 0) ≫
      (if h : k = j then (e k).inv ≫ eqToHom (congrArg x h) else 0)) =
      if h : i = j then eqToHom (congrArg x h) else 0
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst j; simp
      · simp [h]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  inv_hom_id := by
    apply Mat_.hom_ext
    intro i j
    change (∑ k : ι, (if h : i = k then (e i).inv ≫ eqToHom (congrArg x h) else 0) ≫
      (if h : k = j then (e k).hom ≫ eqToHom (congrArg y h) else 0)) =
      if h : i = j then eqToHom (congrArg y h) else 0
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst j; simp
      · simp [h]
    · intro k _ hk; simp [Ne.symm hk]
    · simp

instance [F.EssSurj] : F.mapMat_.EssSurj where
  mem_essImage M := by
    let X (i : M.ι) := F.objPreimage (M.X i)
    refine ⟨⟨M.ι,X⟩, ⟨?_⟩⟩
    cases M
    exact matIsoOfPointwise (fun i => F.obj (X i)) _ (fun i => F.objObjPreimageIso _)

variable {C' D' : Type*} [Category.{v} C'] [Category.{v} D']
variable (E : C' ⥤ D')

instance [E.Faithful] : ((functorExtension₂ C' D').obj E).Faithful where
  map_injective h := by
    apply Karoubi.hom_ext
    apply E.map_injective
    exact congrArg Karoubi.Hom.f h

instance [E.Full] [E.Faithful] : ((functorExtension₂ C' D').obj E).Full where
  map_surjective {P Q} f := by
    let g := E.preimage f.f
    have hm : E.map g = f.f := E.map_preimage f.f
    have hg : P.p ≫ g ≫ Q.p = g := by
      apply E.map_injective
      rw [E.map_comp, E.map_comp, hm]
      exact f.comm
    exact ⟨⟨g,hg⟩, Karoubi.hom_ext _ _ hm⟩

instance [E.Full] [E.Faithful] [E.EssSurj] : ((functorExtension₂ C' D').obj E).EssSurj where
  mem_essImage P := by
    obtain ⟨X,⟨e⟩⟩ := Functor.EssSurj.mem_essImage E P.X
    let p := E.preimage (e.hom ≫ P.p ≫ e.inv)
    have hp : p ≫ p = p := by
      apply E.map_injective
      dsimp only [p]
      rw [E.map_comp, E.map_preimage]
      simp [Category.assoc]
    let Q : Karoubi C' := ⟨X,p,hp⟩
    have he : E.map p = e.hom ≫ P.p ≫ e.inv := E.map_preimage _
    refine ⟨Q, ⟨Iso.mk ⟨e.hom ≫ P.p, ?_⟩ ⟨P.p ≫ e.inv, ?_⟩ ?_ ?_⟩⟩
    · change E.map p ≫ (e.hom ≫ P.p) ≫ P.p = e.hom ≫ P.p
      rw [he]; simp [Category.assoc]
    · change P.p ≫ (P.p ≫ e.inv) ≫ E.map p = P.p ≫ e.inv
      rw [he]; simp [Category.assoc]
    · apply Karoubi.hom_ext
      change (e.hom ≫ P.p) ≫ (P.p ≫ e.inv) = E.map p
      rw [he]; simp [Category.assoc]
    · apply Karoubi.hom_ext
      change (P.p ≫ e.inv) ≫ (e.hom ≫ P.p) = P.p
      simp [Category.assoc]

def projectiveCompletionOfEquivalence [F.Full] [F.Faithful] [F.EssSurj] :
    Karoubi (Mat_ C) ≌ Karoubi (Mat_ D) := by
  let P := (functorExtension₂ _ _).obj F.mapMat_
  letI : P.IsEquivalence := {}
  exact P.asEquivalence

def projectiveCompletionEquivalence [F.Full] [F.Faithful] (h : Function.Surjective F.obj) :
    Karoubi (Mat_ C) ≌ Karoubi (Mat_ D) := by
  letI : F.EssSurj := Functor.essSurj_of_surj h
  exact projectiveCompletionOfEquivalence F

theorem matrixAdjoint_map (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))
    {X Y : Mat_ C} (f : X ⟶ Y) :
    F.mapMat_.map (d.matrixAdjoint f) = d'.matrixAdjoint (F.mapMat_.map f) := by
  apply Mat_.hom_ext
  intro i j
  exact h (f j i)

theorem projectiveDualObj_map (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))
    (P : Karoubi (Mat_ C)) :
    ((functorExtension₂ _ _).obj F.mapMat_).obj (d.matrixAdjointData.projectiveDualObj P) =
      d'.matrixAdjointData.projectiveDualObj (((functorExtension₂ _ _).obj F.mapMat_).obj P) := by
  refine Karoubi.ext (P := _) (Q := _) rfl ?_
  change F.mapMat_.map (d.matrixAdjoint P.p) ≫ 𝟙 _ = 𝟙 _ ≫ d'.matrixAdjoint (F.mapMat_.map P.p)
  rw [Category.comp_id, Category.id_comp, matrixAdjoint_map F d d' h]

theorem projectiveAdjoint_map (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))
    {P Q : Karoubi (Mat_ C)} (f : P ⟶ Q) :
    (((functorExtension₂ _ _).obj F.mapMat_).map (d.matrixAdjointData.projectiveAdjoint f)).f =
      (d'.matrixAdjointData.projectiveAdjoint (((functorExtension₂ _ _).obj F.mapMat_).map f)).f :=
  matrixAdjoint_map F d d' h f.f

end ProjectiveEquivalence

open Bost Bost.CrossedProduct

variable {G S A : Type*} [Group G] [MulAction G S] [NormedRing A] [NormedAlgebra ℂ A]
  [CompleteSpace A] [StarRing A] [CStarRing A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

abbrev TransportProjectives := Karoubi (Mat_ (TransportCategory.Obj α S))

def transportProjectiveDuality : (TransportProjectives (S := S) α)ᵒᵖ ⥤ TransportProjectives (S := S) α :=
  (transportAdjointData (S := S) α).matrixAdjointData.projectiveDuality

abbrev StabilizerProjectives (s : TransportCategory.Obj α S) :=
  Karoubi (Mat_ (SingleObj (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype))))

def orbitTransportProjectiveEquivalence [MulAction.IsPretransitive G S] (s : TransportCategory.Obj α S) :
    StabilizerProjectives α s ≌ TransportProjectives (S := S) α := by
  let F := TransportCategory.isotropyFunctor s
  letI : F.Additive := ⟨by
    intro X Y f g
    exact congrArg End.asHom (map_add (TransportCategory.isotropyEndEquiv s) f g)⟩
  exact projectiveCompletionOfEquivalence F

def stabilizerProjectiveDuality (s : TransportCategory.Obj α S) :
    (StabilizerProjectives α s)ᵒᵖ ⥤ StabilizerProjectives α s :=
  (singleObjAdjointData (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype))).matrixAdjointData.projectiveDuality

def isotropyProjectiveFunctor (s : TransportCategory.Obj α S) :
    StabilizerProjectives α s ⥤ TransportProjectives (S := S) α := by
  let F := TransportCategory.isotropyFunctor s
  letI : F.Additive := ⟨by
    intro X Y f g
    exact congrArg End.asHom (map_add (TransportCategory.isotropyEndEquiv s) f g)⟩
  exact (functorExtension₂ _ _).obj F.mapMat_

theorem isotropyProjective_adjoint (s : TransportCategory.Obj α S) {P Q : StabilizerProjectives α s} (f : P ⟶ Q) :
    ((isotropyProjectiveFunctor α s).map
      ((singleObjAdjointData (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype))).matrixAdjointData.projectiveAdjoint f)).f =
      ((transportAdjointData (S := S) α).matrixAdjointData.projectiveAdjoint ((isotropyProjectiveFunctor α s).map f)).f := by
  let F := TransportCategory.isotropyFunctor s
  let : F.Additive := ⟨by
    intro X Y f g
    exact congrArg End.asHom (map_add (TransportCategory.isotropyEndEquiv s) f g)⟩
  exact projectiveAdjoint_map F (singleObjAdjointData _) (transportAdjointData α)
    (fun f => congrArg End.asHom (map_star (TransportCategory.isotropyEndStarEquiv s) f)) f

variable {T : Type*} [MulAction G T]

def transportProjectiveMap (f : S →[G] T) :
    TransportProjectives (S := S) α ⥤ TransportProjectives (S := T) α := by
  let F := TransportCategory.mapObjects (α := α) f
  letI : F.Additive := ⟨by intro X Y f g; exact Subtype.ext rfl⟩
  exact (functorExtension₂ _ _).obj F.mapMat_

variable (G S)

abbrev AlgebraicTransportProjectives := Karoubi (Mat_ (AlgebraicTransport.Obj G S))

def algebraicProjectiveDuality : (AlgebraicTransportProjectives G S)ᵒᵖ ⥤ AlgebraicTransportProjectives G S :=
  (algebraicAdjointData G S).matrixAdjointData.projectiveDuality

def algebraicCompletionProjective : AlgebraicTransportProjectives G S ⥤
    TransportProjectives (S := S) (AlgebraicTransport.trivialAction (G := G)) := by
  let F := AlgebraicTransport.completion (G := G) (S := S)
  letI : F.Additive := ⟨by intro X Y f g; exact Subtype.ext (map_add (groupRingCompletion G) f.val g.val)⟩
  exact (functorExtension₂ _ _).obj F.mapMat_

def algebraicCompletionProjectiveEquivalence (h : ∀ s : S, Finite (MulAction.stabilizer G s)) :
    AlgebraicTransportProjectives G S ≌ TransportProjectives (S := S) (AlgebraicTransport.trivialAction (G := G)) := by
  let F := AlgebraicTransport.completion (G := G) (S := S)
  letI : F.Additive := ⟨by intro X Y f g; exact Subtype.ext (map_add (groupRingCompletion G) f.val g.val)⟩
  letI : F.Full := AlgebraicTransport.completionFull h
  exact projectiveCompletionEquivalence F (by intro s; exact ⟨⟨s.point⟩, by cases s; rfl⟩)

theorem algebraicCompletionProjective_dualObj (P : AlgebraicTransportProjectives G S) :
    (algebraicCompletionProjective G S).obj ((algebraicAdjointData G S).matrixAdjointData.projectiveDualObj P) =
    (transportAdjointData (S := S) (AlgebraicTransport.trivialAction (G := G))).matrixAdjointData.projectiveDualObj
      ((algebraicCompletionProjective G S).obj P) := by
  let F := AlgebraicTransport.completion (G := G) (S := S)
  let : F.Additive := ⟨by intro X Y f g; exact Subtype.ext (map_add (groupRingCompletion G) f.val g.val)⟩
  exact projectiveDualObj_map F (algebraicAdjointData G S)
    (transportAdjointData (AlgebraicTransport.trivialAction (G := G)))
    (fun f => AlgebraicTransport.completion_adjoint f) P

theorem algebraicCompletionProjective_adjoint {P Q : AlgebraicTransportProjectives G S} (f : P ⟶ Q) :
    ((algebraicCompletionProjective G S).map ((algebraicAdjointData G S).matrixAdjointData.projectiveAdjoint f)).f =
      ((transportAdjointData (S := S) (AlgebraicTransport.trivialAction (G := G))).matrixAdjointData.projectiveAdjoint
        ((algebraicCompletionProjective G S).map f)).f := by
  let F := AlgebraicTransport.completion (G := G) (S := S)
  let : F.Additive := ⟨by intro X Y f g; exact Subtype.ext (map_add (groupRingCompletion G) f.val g.val)⟩
  exact projectiveAdjoint_map F (algebraicAdjointData G S)
    (transportAdjointData (AlgebraicTransport.trivialAction (G := G)))
    (fun f => AlgebraicTransport.completion_adjoint f) f

end Novikov
