module

public import Novikov.KKStabilization
public import Novikov.KKProjective
public import Novikov.BanachMoritaAll
public import Novikov.ReducedFormationContinuity
public import Bost.KK.Pullback

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.KK Bost.Criterion Bost.Criterion.Universal
open Bost.Criterion.Haar Bost.Analytic Bost.Statement
open scoped Classical

namespace Novikov.KK

private theorem projectiveMap_bijective_of_starAlgEquiv {A B : Type}
    [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) (n : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap e.toNonUnitalStarAlgHom n) := by
  have h₁ : e.symm.toNonUnitalStarAlgHom.comp e.toNonUnitalStarAlgHom=NonUnitalStarAlgHom.id ℂ A :=
    NonUnitalStarAlgHom.ext e.symm_apply_apply
  have h₂ : e.toNonUnitalStarAlgHom.comp e.symm.toNonUnitalStarAlgHom=NonUnitalStarAlgHom.id ℂ B :=
    NonUnitalStarAlgHom.ext e.apply_symm_apply
  constructor
  · apply Function.LeftInverse.injective (g:=reducedProjectiveRationalLMap e.symm.toNonUnitalStarAlgHom n)
    intro a
    rw [← LinearMap.comp_apply,← reducedProjectiveRationalLMap_comp,h₁,reducedProjectiveRationalLMap_id]
    rfl
  · apply Function.RightInverse.surjective (g:=reducedProjectiveRationalLMap e.symm.toNonUnitalStarAlgHom n)
    intro b
    rw [← LinearMap.comp_apply,← reducedProjectiveRationalLMap_comp,h₂,reducedProjectiveRationalLMap_id]
    rfl

private theorem projectiveTransport_bijective {A B D : Type}
    [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
    [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]
    (c : {f : A →⋆ₙₐ[ℂ] B // Function.Bijective (reducedRationalWittMap f)}) (e : B ≃⋆ₐ[ℂ] D) (n : ℤ)
    (hc : Function.Bijective (reducedProjectiveRationalLMap c.val n)) :
    Function.Bijective (reducedProjectiveRationalLMap (transportCornerMap c e).val n) := by
  change Function.Bijective (reducedProjectiveRationalLMap (e.toNonUnitalStarAlgHom.comp c.val) n)
  rw [reducedProjectiveRationalLMap_comp]
  exact (projectiveMap_bijective_of_starAlgEquiv e n).comp hc

private theorem projectiveMap_bijective_of_comp {A B D : Type}
    [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
    [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]
    (a : A →⋆ₙₐ[ℂ] B) (f : B →⋆ₙₐ[ℂ] D) (c : A →⋆ₙₐ[ℂ] D) (h : f.comp a=c) (n : ℤ)
    (ha : Function.Bijective (reducedProjectiveRationalLMap a n))
    (hc : Function.Bijective (reducedProjectiveRationalLMap c n)) :
    Function.Bijective (reducedProjectiveRationalLMap f n) := by
  have hc' : Function.Bijective ((reducedProjectiveRationalLMap f n).comp
      (reducedProjectiveRationalLMap a n)) := by
    rw [← reducedProjectiveRationalLMap_comp,h]
    exact hc
  refine ⟨?_,Function.Surjective.of_comp hc'.surjective⟩
  intro x y hxy
  obtain ⟨x,rfl⟩ := ha.surjective x
  obtain ⟨y,rfl⟩ := ha.surjective y
  exact congrArg (reducedProjectiveRationalLMap a n) (hc'.injective hxy)

section MatrixFamily

open StarMatrixFamily

variable {A B : Type} {ι : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarModule ℂ A] [CompleteSpace A] [ContinuousStar A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [StarRing B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [StarModule ℂ B] [CompleteSpace B] [ContinuousStar B]
  (F : MatrixFamily ℂ A B ι) (ha : ∀ i j (a : A), star (F.includeEntry i j a)=F.includeEntry j i (star a))

omit [CompleteSpace B] [ContinuousStar B] in
private theorem projectiveFamilyStageCorner_bijective (p : ι) (s : Finset ι) (n : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap (stageCorner F ha p s) n) := by
  rw [stageCorner,reducedProjectiveRationalLMap_comp]
  exact (projectiveMap_bijective_of_starAlgEquiv (stageEquiv F ha p s) n).comp
    (Banach.reducedProjectiveRationalMatrixCornerEquiv (D:=A) (0 : Fin (MatrixFamily.size p s)) n).bijective

theorem projectiveFamilyCorner_bijective (p : ι) (h : F.Spans) (n : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap (corner F ha p) n) := by
  let S := stage F ha p
  have hD : Directed (·≤·) S :=
    fun s t => ⟨s∪t,stage_mono F ha p Finset.subset_union_left,stage_mono F ha p Finset.subset_union_right⟩
  have hd := stage_dense F ha p h
  have hc := stage_closed F ha p
  have hcomp (s : Finset ι) (x : ReducedProjectiveRationalL A n) :
      reducedProjectiveRationalLMap (nonUnitalStageInclusion S s) n
          (reducedProjectiveRationalLMap (stageCorner F ha p s) n x) =
        reducedProjectiveRationalLMap (corner F ha p) n x := by
    rw [← LinearMap.comp_apply,← reducedProjectiveRationalLMap_comp,stageCorner_comp]
  constructor
  · apply (injective_iff_map_eq_zero (reducedProjectiveRationalLMap (corner F ha p) n)).mpr
    intro x hx
    obtain ⟨t,ht,hz⟩ := ReducedProjectiveRationalL.exists_stage_zero_of_map_zero S hD hd hc n ∅
      (reducedProjectiveRationalLMap (stageCorner F ha p ∅) n x) ((hcomp ∅ x).trans hx)
    rw [← LinearMap.comp_apply,← reducedProjectiveRationalLMap_comp,stageCorner_transition F ha p ht] at hz
    exact (projectiveFamilyStageCorner_bijective F ha p t n).injective (hz.trans (map_zero _).symm)
  · intro x
    obtain ⟨s,y,hy⟩ := ReducedProjectiveRationalL.exists_stage_lift S hD hd hc n x
    obtain ⟨z,rfl⟩ := (projectiveFamilyStageCorner_bijective F ha p s n).surjective y
    exact ⟨z,(hcomp s z).symm.trans hy⟩

end MatrixFamily

section Coefficient

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (V : GHilbertSpace ℂ G) (X : Obj.{0} ℂ G)

local instance stabilityPlainCrossedStarRing :
    StarRing (CrossedProduct (plainAction V X)) :=
  @crossedStarRing (compact (stabilizationModule V X)) G _ (stableCompactCStar V X)
    (plainAction V X) (plainPreservesStar V X)

local instance stabilitySourceCrossedStarRing : StarRing (representative (stabilization V X)) :=
  @crossedStarRing (compact (stabilizationModule V X)) G _ (stableCompactCStar V X)
    (compactAction (stabilizationModule V X)) (twistedPreservesStar V X)

omit [IsTopologicalGroup G] in
set_option backward.isDefEq.respectTransparency false in
private theorem twistedProjectiveCorner_bijective {ι : Type*} (b : HilbertBasis ι ℂ V.H) (p : ι) (n : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap (twistedCorner V X b p) n) := by
  have hplain : Function.Bijective (reducedProjectiveRationalLMap (plainCornerData V X b p).val n) := by
    delta plainCornerData crossedCornerMap
    dsimp only
    refine projectiveFamilyCorner_bijective _ _ p (crossedFamily_spans _ _ _ _ ?_) n
    intro y
    exact localBasisFamily_spans V X b y
  unfold twistedCorner twistedCornerData
  exact projectiveTransport_bijective (A:=CrossedProduct X.alg.action)
    (B:=CrossedProduct (plainAction V X))
    (D:=CrossedProduct (compactAction (stabilizationModule V X)))
    (plainCornerData V X b p) (innerStarEquiv V X).symm n hplain

theorem projectiveF_fixedCorner_isIso (hV : ∀ g,V.U g V.unit=V.unit) (n : ℤ) :
    IsIso ((projectiveF (G:=G) n).map (stabilizationCorner V X hV)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  obtain ⟨s,b,p,hp⟩ := exists_pointed_basis V
  change Function.Bijective (reducedProjectiveRationalLMap (crossedMap (stabilizationCorner V X hV)) n)
  rw [fixedCorner_crossed V X b hV p hp]
  exact twistedProjectiveCorner_bijective V X b p n

theorem projectiveF_inclusionCorner_isIso (W : GHilbertSpace ℂ G)
    (f : EquivHom (stabilization V X) (stabilization W X)) (h : IsCorner V W X f) (n : ℤ) :
    IsIso ((projectiveF (G:=G) n).map (X:=stabilization V X) (Y:=stabilization W X) f) := by
  obtain ⟨i,hi,hf⟩ := h
  obtain ⟨s,b,p,_⟩ := exists_pointed_basis V
  let W' : GHilbertSpace ℂ G := {W with unit:=i (b p),norm_unit:=by rw [i.norm_map,b.orthonormal.1 p]}
  obtain ⟨t,c,q,hq⟩ := exists_pointed_basis W'
  let c' : HilbertBasis t ℂ W.H := c
  let f' := crossedMap (X:=stabilization V X) (Y:=stabilization W X) f
  let a := twistedCorner V X b p
  let b' := twistedCorner W X c' q
  have hcomp : f'.comp a=b' := inclusion_crossed V X b W c' f p q i hi hf hq.symm
  have hA := twistedProjectiveCorner_bijective V X b p n
  have hB := twistedProjectiveCorner_bijective W X c' q n
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (reducedProjectiveRationalLMap f' n)
  exact projectiveMap_bijective_of_comp (A:=CrossedProduct X.alg.action)
    (B:=representative (stabilization V X)) (D:=representative (stabilization W X))
    a f' b' hcomp n hA hB

theorem projectiveF_stable (n : ℤ) : Stable (projectiveF (G:=G) n) :=
  ⟨fun V X hV => projectiveF_fixedCorner_isIso V X hV n,
    fun V W X f h => projectiveF_inclusionCorner_isIso V X W f h n⟩

private def restrictedGHilbertSpace (K : Subgroup G) : GHilbertSpace ℂ K where
  H := V.H
  U := V.U.comp K.subtype
  isUnitary g := V.isUnitary g.val
  continuous x := (V.continuous x).comp continuous_subtype_val
  unit := V.unit
  norm_unit := V.norm_unit

end Coefficient

section Restriction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : Subgroup G) {X : Obj.{0} ℂ G}

private def restrictModule (E : EquivariantHilbertModule X.alg.action) :
    EquivariantHilbertModule (X.res K).alg.action where
  hilbert := E.hilbert
  act g := E.act g.val
  act_one := E.act_one
  act_mul g h := E.act_mul g.val h.val
  act_right g := E.act_right g.val
  act_inner g := E.act_inner g.val

private instance restrictModule_strong (E : EquivariantHilbertModule X.alg.action)
    [E.StronglyContinuous] : (restrictModule K E).StronglyContinuous :=
  ⟨fun x => (EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E:=E) x).comp
    continuous_subtype_val⟩

private instance restrictModule_separable (E : EquivariantHilbertModule X.alg.action)
    [TopologicalSpace.SeparableSpace E.hilbert.V] :
    TopologicalSpace.SeparableSpace (restrictModule K E).hilbert.V :=
  inferInstanceAs (TopologicalSpace.SeparableSpace E.hilbert.V)

private def restrictCorner (D : CornerData X) : CornerData (X.res K) where
  E := restrictModule K D.E
  countablyGenerated := D.countablyGenerated
  create := D.create
  annihilate := D.annihilate
  adjoint := D.adjoint
  annihilate_create := D.annihilate_create
  create_equivariant g := D.create_equivariant g.val
  annihilate_equivariant g := D.annihilate_equivariant g.val

omit [IsTopologicalGroup G] in
private theorem compact_restrict (E : EquivariantHilbertModule X.alg.action) :
    compact (restrictModule K E) = compact E := rfl

omit [IsTopologicalGroup G] in
private theorem translate_restrict (E : EquivariantHilbertModule X.alg.action) (g : K) (T : compact E) :
    compactTranslate (restrictModule K E) g T = compactTranslate E g.val T := rfl

omit [IsTopologicalGroup G] in
private theorem compactAction_restrict (E : EquivariantHilbertModule X.alg.action) :
    compactAction (restrictModule K E) = (compactAction E).pullbackGroup K.subtype := rfl

omit [IsTopologicalGroup G] in
private theorem compactObj_restrict (E : EquivariantHilbertModule X.alg.action)
    [E.StronglyContinuous] [TopologicalSpace.SeparableSpace E.hilbert.V]
    [(restrictModule K E).StronglyContinuous]
    [TopologicalSpace.SeparableSpace (restrictModule K E).hilbert.V] :
    (compactObj (restrictModule K E) : Obj ℂ K) =
      Obj.pullback K.subtype continuous_subtype_val (compactObj E) := rfl

omit [IsTopologicalGroup G] in
private theorem cornerOp_restrict (D : CornerData X) (b : X.alg.carrier) :
    CornerData.cornerOp (restrictCorner K D) b = CornerData.cornerOp D b := rfl

omit [IsTopologicalGroup G] in
private theorem corner_restrict (D : CornerData X) (b : X.alg.carrier) :
    ((restrictCorner K D).corner.toHom b : compact D.E) = D.corner.toHom b :=
  Subtype.ext (Subtype.ext (cornerOp_restrict K D b))

omit [IsTopologicalGroup G] in
private theorem corner_restrict_heq (D : CornerData X) :
    HEq (restrictCorner K D).corner
      (EquivHom.pullback K.subtype continuous_subtype_val D.corner) := by
  apply heq_of_eq
  apply EquivHom.ext
  intro b
  exact corner_restrict K D b

omit [IsTopologicalGroup G] in
private theorem cornerData_ext {Y : Obj.{0} ℂ K} (D D' : CornerData Y) (h : D.E = D'.E)
    (c : HEq D.create D'.create) (a : HEq D.annihilate D'.annihilate) : D = D' := by
  cases D
  cases D'
  cases h
  cases c
  cases a
  rfl

omit [IsTopologicalGroup G] in
private theorem module_ext {Y : Obj.{0} ℂ K} (E F : EquivariantHilbertModule.{0} Y.alg.action)
    (h : E.hilbert = F.hilbert) (a : HEq E.act F.act) : E = F := by
  cases E
  cases F
  cases h
  cases a
  rfl

omit [IsTopologicalGroup G] in
private theorem compactObj_of_restrict {E : EquivariantHilbertModule X.alg.action}
    {M : EquivariantHilbertModule (X.res K).alg.action}
    [E.StronglyContinuous] [TopologicalSpace.SeparableSpace E.hilbert.V]
    [M.StronglyContinuous] [TopologicalSpace.SeparableSpace M.hilbert.V]
    (h : M = restrictModule K E) :
    (compactObj M : Obj ℂ K) = Obj.pullback K.subtype continuous_subtype_val (compactObj E) := by
  subst h
  rfl

omit [IsTopologicalGroup G] in
private theorem exists_restrictHom {E₁ E₂ : EquivariantHilbertModule X.alg.action}
    {M₁ M₂ : EquivariantHilbertModule (X.res K).alg.action}
    [E₁.StronglyContinuous] [TopologicalSpace.SeparableSpace E₁.hilbert.V]
    [E₂.StronglyContinuous] [TopologicalSpace.SeparableSpace E₂.hilbert.V]
    [M₁.StronglyContinuous] [TopologicalSpace.SeparableSpace M₁.hilbert.V]
    [M₂.StronglyContinuous] [TopologicalSpace.SeparableSpace M₂.hilbert.V]
    (h₁ : M₁ = restrictModule K E₁) (h₂ : M₂ = restrictModule K E₂)
    (f : EquivHom (compactObj E₁) (compactObj E₂)) :
    ∃ g : EquivHom (compactObj M₁) (compactObj M₂),
      HEq g (EquivHom.pullback K.subtype continuous_subtype_val f) ∧
      ∀ (s : compact M₁) (t : compact E₁) (u : compact M₂) (v : compact E₂),
        HEq s.val.val t.val.val → HEq u.val.val v.val.val → f.toHom t = v → g.toHom s = u := by
  subst h₁
  subst h₂
  refine ⟨EquivHom.pullback K.subtype continuous_subtype_val f, HEq.rfl, fun s t u v h k l => ?_⟩
  have e : (s : compact E₁) = t := Subtype.ext (Subtype.ext (eq_of_heq h))
  have d : (u : compact E₂) = v := Subtype.ext (Subtype.ext (eq_of_heq k))
  subst e
  subst d
  exact l

private theorem isIso_map_of_heq {C : Type*} [Category C] {D : Type*} [Category D] (F : C ⥤ D)
    {X X' Y Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') (hX : X' = X) (hY : Y' = Y) (h : HEq g f)
    (i : IsIso (F.map g)) : IsIso (F.map f) := by
  subst hX
  subst hY
  cases h
  exact i

omit [IsTopologicalGroup G] in
private theorem isIso_restrictCorner (D : CornerData X) (n : ℤ)
    (h : IsIso ((projectiveF (G:=K) n).map (X:=X.res K) (Y:=compactObj (restrictModule K D.E))
      (restrictCorner K D).corner)) :
    IsIso ((projectiveF (G:=K) n).map (X:=Obj.pullback K.subtype continuous_subtype_val X)
      (Y:=Obj.pullback K.subtype continuous_subtype_val (compactObj D.E))
      (EquivHom.pullback K.subtype continuous_subtype_val D.corner)) :=
  isIso_map_of_heq (C:=StarObj ℂ K) (projectiveF (G:=K) n) _ _ rfl (compactObj_restrict K D.E)
    (corner_restrict_heq K D) h

end Restriction

section Coefficient

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (V : GHilbertSpace ℂ G) (X : Obj.{0} ℂ G)

omit [IsTopologicalGroup G] in
private theorem stabilizationModule_restrict (K : Subgroup G) :
    stabilizationModule (restrictedGHilbertSpace V K) (X.res K) =
      restrictModule K (stabilizationModule V X) := by
  apply module_ext K
  · rfl
  · exact heq_of_eq (funext fun g => LinearIsometryEquiv.ext fun x => rfl)

omit [IsTopologicalGroup G] in
private theorem tensorRank_restrict (K : Subgroup G) (x y : V.H) (a b : X.alg.carrier) :
    (tensorRank (restrictedGHilbertSpace V K) (X.res K) x y a b).val.val =
      (tensorRank V X x y a b).val.val := rfl

theorem projectiveF_restrictedFixedCorner_isIso (K : Subgroup G)
    (hV : ∀ g,V.U g V.unit=V.unit) (n : ℤ) :
    IsIso ((projectiveF (G:=K) n).map (X:=Obj.pullback K.subtype continuous_subtype_val X)
      (Y:=Obj.pullback K.subtype continuous_subtype_val (stabilization V X : Obj ℂ G))
      (EquivHom.pullback K.subtype continuous_subtype_val (X:=X)
        (Y:=(stabilization V X : Obj ℂ G)) (stabilizationCorner V X hV))) := by
  have e : stabilizationData (restrictedGHilbertSpace V K) (X.res K) (fun g => hV g.val) =
      restrictCorner K (stabilizationData V X hV) := by
    apply cornerData_ext K
    · exact stabilizationModule_restrict V X K
    · exact HEq.rfl
    · exact HEq.rfl
  have h := projectiveF_fixedCorner_isIso (restrictedGHilbertSpace V K) (X.res K)
    (fun g => hV g.val) n
  change IsIso ((projectiveF (G:=K) n).map (stabilizationData (restrictedGHilbertSpace V K) (X.res K)
    (fun g => hV g.val)).corner) at h
  rw [e] at h
  exact isIso_restrictCorner K _ n h

theorem projectiveF_restrictedInclusionCorner_isIso (K : Subgroup G) (W : GHilbertSpace ℂ G)
    (f : EquivHom (stabilization V X) (stabilization W X)) (h : IsCorner V W X f) (n : ℤ) :
    IsIso ((projectiveF (G:=K) n).map
      (X:=Obj.pullback K.subtype continuous_subtype_val (stabilization V X : Obj ℂ G))
      (Y:=Obj.pullback K.subtype continuous_subtype_val (stabilization W X : Obj ℂ G))
      (EquivHom.pullback K.subtype continuous_subtype_val
        (X:=(stabilization V X : Obj ℂ G)) (Y:=(stabilization W X : Obj ℂ G)) f)) := by
  obtain ⟨i,hi,hf⟩ := h
  have hV := stabilizationModule_restrict V X K
  have hW := stabilizationModule_restrict W X K
  obtain ⟨g,hg,happ⟩ := exists_restrictHom K hV hW f
  have hc : IsCorner (restrictedGHilbertSpace V K) (restrictedGHilbertSpace W K) (X.res K) g := by
    refine ⟨i,fun g x => hi g.val x,fun x y a b => ?_⟩
    exact happ (tensorRank (restrictedGHilbertSpace V K) (X.res K) x y a b)
      (tensorRank V X x y a b)
      (tensorRank (restrictedGHilbertSpace W K) (X.res K) (i x) (i y) a b)
      (tensorRank W X (i x) (i y) a b) (heq_of_eq (tensorRank_restrict V X K x y a b))
      (heq_of_eq (tensorRank_restrict W X K (i x) (i y) a b)) (hf x y a b)
  exact isIso_map_of_heq (C:=StarObj ℂ K) (projectiveF (G:=K) n) _ _
    (compactObj_of_restrict K hV) (compactObj_of_restrict K hW) hg
    (projectiveF_inclusionCorner_isIso (restrictedGHilbertSpace V K) (X.res K)
      (restrictedGHilbertSpace W K) g hc n)

end Coefficient

end Novikov.KK
