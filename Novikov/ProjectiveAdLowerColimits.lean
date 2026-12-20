module

public import Novikov.ProjectiveAdHornFilling

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical Simplicial ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section MappedSplitPushout

variable {V W : Type*} [Category V] [Category W] [Preadditive V] [Preadditive W]
    [HasFiniteBiproducts V] [IsIdempotentComplete V]
variable {L A B : ChainComplex V ℤ} (f : L ⟶ A) (g : L ⟶ B)
variable (hf : ∀ i : ℤ, IsSplitMono (f.f i)) (K : V ⥤ W) [K.Additive]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

abbrev mappedSplitPushoutCocone (i : ℤ) : PushoutCocone (K.map (f.f i)) (K.map (g.f i)) :=
  PushoutCocone.mk (K.map ((splitPushoutCocone f g hf).inl.f i))
    (K.map ((splitPushoutCocone f g hf).inr.f i)) (by
      rw [← K.map_comp,← K.map_comp]
      exact congrArg K.map (congrArg (fun h : L ⟶ (splitPushoutCocone f g hf).pt => h.f i)
        (splitPushoutCocone f g hf).condition))

def mappedSplitPushoutCocone_isColimit (i : ℤ) :
    IsColimit (mappedSplitPushoutCocone f g hf K i) := by
  let Q := splitPushoutQuotient f g hf
  let M := (Novikov.binaryChain A B).X i
  let l : A.X i ⟶ M := (Novikov.binaryChainInl A B).f i
  let r : B.X i ⟶ M := (Novikov.binaryChainInr A B).f i
  let a : M ⟶ A.X i := (Novikov.binaryChainFst A B).f i
  let b : M ⟶ B.X i := (Novikov.binaryChainSnd A B).f i
  let p := Q.projection.f i
  let s := Q.split.sectionHom i
  let t := Q.split.retract i
  let j := (splitPushoutRelation f g).f i
  let c := mappedSplitPushoutCocone f g hf K i
  have hla : K.map l ≫ K.map a = 𝟙 _ := by
    rw [← K.map_comp,show l≫a=𝟙 _ from biprod.inl_fst,K.map_id]
  have hrb : K.map r ≫ K.map b = 𝟙 _ := by
    rw [← K.map_comp,show r≫b=𝟙 _ from biprod.inr_snd,K.map_id]
  have hlb : K.map l ≫ K.map b = 0 := by
    rw [← K.map_comp,show l≫b=0 from biprod.inl_snd,K.map_zero]
  have hra : K.map r ≫ K.map a = 0 := by
    rw [← K.map_comp,show r≫a=0 from biprod.inr_fst,K.map_zero]
  have htot : K.map a≫K.map l+K.map b≫K.map r=𝟙 _ := by
    rw [← K.map_comp,← K.map_comp,← K.map_add,show a≫l+b≫r=𝟙 M from
      congrArg (fun h : Novikov.binaryChain A B ⟶ Novikov.binaryChain A B => h.f i)
        (Novikov.binaryChain_total A B),K.map_id]
  have hsplit : K.map t≫K.map j+K.map p≫K.map s=𝟙 _ := by
    rw [← K.map_comp,← K.map_comp,← K.map_add,Q.split.split_identity,K.map_id]
  have hps : K.map s≫K.map p=𝟙 _ := by rw [← K.map_comp,Q.split.section_projection,K.map_id]
  have hj : K.map j=K.map (f.f i)≫K.map l-K.map (g.f i)≫K.map r := by
    change K.map (f.f i≫l-g.f i≫r)=_
    rw [K.map_sub,K.map_comp,K.map_comp]
  have hcl : c.inl = K.map l≫K.map p := K.map_comp _ _
  have hcr : c.inr = K.map r≫K.map p := K.map_comp _ _
  let U (c' : PushoutCocone (K.map (f.f i)) (K.map (g.f i))) :=
    K.map a≫c'.inl+K.map b≫c'.inr
  have hUl (c' : PushoutCocone (K.map (f.f i)) (K.map (g.f i))) :
      K.map l≫U c'=c'.inl := by
    change K.map l≫(K.map a≫c'.inl+K.map b≫c'.inr)=_
    rw [comp_add,← Category.assoc,← Category.assoc,hla,hlb,Category.id_comp,zero_comp,add_zero]
  have hUr (c' : PushoutCocone (K.map (f.f i)) (K.map (g.f i))) :
      K.map r≫U c'=c'.inr := by
    change K.map r≫(K.map a≫c'.inl+K.map b≫c'.inr)=_
    rw [comp_add,← Category.assoc,← Category.assoc,hra,hrb,Category.id_comp,zero_comp,zero_add]
  have hUj (c' : PushoutCocone (K.map (f.f i)) (K.map (g.f i))) :
      K.map j≫U c'=0 := by
    rw [hj,sub_comp,Category.assoc,Category.assoc,hUl,hUr,c'.condition,sub_self]
  let D (c' : PushoutCocone (K.map (f.f i)) (K.map (g.f i))) := K.map s≫U c'
  have hpD (c' : PushoutCocone (K.map (f.f i)) (K.map (g.f i))) :
      K.map p≫D c'=U c' := by
    have h := congrArg (fun z => z≫U c') hsplit
    rw [add_comp,Category.assoc (K.map t),hUj,comp_zero,zero_add,Category.id_comp] at h
    exact (Category.assoc _ _ _).symm.trans h
  refine PushoutCocone.isColimitAux c D (fun c' => ?_) (fun c' => ?_) (fun c' m hm => ?_)
  · exact (congrArg (fun v => v≫D c') hcl).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun v => K.map l≫v) (hpD c')).trans (hUl c')))
  · exact (congrArg (fun v => v≫D c') hcr).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun v => K.map r≫v) (hpD c')).trans (hUr c')))
  · have h₁ : c.inl≫m=c'.inl := hm WalkingSpan.left
    have h₂ : c.inr≫m=c'.inr := hm WalkingSpan.right
    have h₁' : K.map l≫K.map p≫m=c'.inl := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun v => v≫m) hcl).symm.trans h₁)
    have h₂' : K.map r≫K.map p≫m=c'.inr := (Category.assoc _ _ _).symm.trans
      ((congrArg (fun v => v≫m) hcr).symm.trans h₂)
    have he : K.map p≫m=U c' := by
      calc
        _ = (K.map a≫K.map l+K.map b≫K.map r)≫(K.map p≫m) := by rw [htot,Category.id_comp]
        _ = U c' := by simp only [add_comp,Category.assoc,h₁',h₂',U]
    calc
      m = K.map s≫(K.map p≫m) := ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun v => v≫m) hps).trans (Category.id_comp _))).symm
      _ = D c' := congrArg (fun v => K.map s≫v) he

end MappedSplitPushout

section LowerObjects

variable {I : Type*} [PartialOrder I]

def lowerObjectProperty (P : ObjectProperty I) : Prop :=
  ∀ ⦃x y : I⦄, x ≤ y → P y → P x

def strictLowerObjects (x : I) : ObjectProperty I := fun y => y<x

abbrev attachLowerObject (P : ObjectProperty I) (x : I) : ObjectProperty I := fun y => P y ∨ y=x

end LowerObjects

section GenericLowerColimit

variable {I D : Type*} [PartialOrder I] [Category* D]
variable (F : I ⥤ D)

abbrev restrictLowerCocone {P Q : ObjectProperty I} (h : ∀ y, P y → Q y)
    (c : Cocone (Q.ι ⋙ F)) : Cocone (P.ι ⋙ F) where
  pt := c.pt
  ι :=
    { app y := c.ι.app ⟨y.obj,h _ y.property⟩
      naturality y z a := by
        let a' : (⟨y.obj,h _ y.property⟩ : Q.FullSubcategory) ⟶ ⟨z.obj,h _ z.property⟩ :=
          ObjectProperty.homMk a.hom
        exact c.ι.naturality a' }

abbrev lowerLatchingCocone (x : I) : Cocone ((strictLowerObjects x).ι ⋙ F) where
  pt := F.obj x
  ι :=
    { app y := F.map (homOfLE (le_of_lt y.property))
      naturality y z a := by
        change F.map a.hom≫F.map (homOfLE (le_of_lt z.property)) =
          F.map (homOfLE (le_of_lt y.property))≫𝟙 _
        rw [Category.comp_id,← F.map_comp]
        congr 1 }

def attachLowerLeg {P : ObjectProperty I} {x : I}
    (c : Cocone (P.ι ⋙ F)) {Z : D}
    (a : c.pt ⟶ Z) (b : F.obj x ⟶ Z) (y : (attachLowerObject P x).FullSubcategory) :
    (F.obj y.obj) ⟶ Z :=
  if h : P y.obj then c.ι.app ⟨y.obj,h⟩≫a
  else eqToHom (congrArg F.obj (y.property.resolve_left h))≫b

abbrev attachLowerCoconeOfPushout {P : ObjectProperty I} {x : I} (hP : lowerObjectProperty P)
    (hx : ¬ P x) (hpred : ∀ y, y<x → P y) (c : Cocone (P.ι ⋙ F))
    (l : Cocone ((strictLowerObjects x).ι ⋙ F)) (hl : IsColimit l)
    (p : PushoutCocone (hl.desc (lowerLatchingCocone F x))
      (hl.desc (restrictLowerCocone F hpred c))) :
    Cocone ((attachLowerObject P x).ι ⋙ F) := by
  let f : l.pt ⟶ F.obj x := hl.desc (lowerLatchingCocone F x)
  let g : l.pt ⟶ c.pt := hl.desc (restrictLowerCocone F hpred c)
  refine ⟨p.pt,⟨attachLowerLeg F c p.inr p.inl,?_⟩⟩
  intro y z a
  change F.map a.hom≫attachLowerLeg F c p.inr p.inl z=attachLowerLeg F c p.inr p.inl y≫𝟙 _
  rw [Category.comp_id]
  by_cases hz : P z.obj
  · have hy := hP (leOfHom a.hom) hz
    rw [attachLowerLeg,dite_eq_left hz,attachLowerLeg,dite_eq_left hy]
    rw [← Category.assoc]
    let a' : (⟨y.obj,hy⟩ : P.FullSubcategory) ⟶ ⟨z.obj,hz⟩ := ObjectProperty.homMk a.hom
    have ha : F.map a.hom≫c.ι.app ⟨z.obj,hz⟩=c.ι.app ⟨y.obj,hy⟩ := by
      have hh := c.ι.naturality a'
      change F.map a.hom≫c.ι.app ⟨z.obj,hz⟩=c.ι.app ⟨y.obj,hy⟩≫𝟙 _ at hh
      exact hh.trans (Category.comp_id _)
    exact congrArg (fun m => m≫p.inr) ha
  · have hz' := z.property.resolve_left hz
    by_cases hy : P y.obj
    · have hlt : y.obj<x := lt_of_le_of_ne (by simpa only [hz'] using leOfHom a.hom) (fun h => hx (by simpa only [h] using hy))
      let q : (strictLowerObjects x).FullSubcategory := ⟨y.obj,hlt⟩
      have ha : a.hom≫eqToHom hz' = homOfLE (le_of_lt hlt) := Subsingleton.elim _ _
      rw [attachLowerLeg,dite_eq_right hz,attachLowerLeg,dite_eq_left hy,← Category.assoc,
        ← eqToHom_map F hz',← F.map_comp,ha]
      have h₁ : l.ι.app q≫f=F.map (homOfLE (le_of_lt hlt)) := hl.fac _ q
      have h₂ : l.ι.app q≫g=c.ι.app ⟨y.obj,hy⟩ := hl.fac _ q
      rw [← h₁,Category.assoc,p.condition,← Category.assoc,h₂]
    · have hy' := y.property.resolve_left hy
      have ha : a.hom≫eqToHom hz' = eqToHom hy' := Subsingleton.elim _ _
      rw [attachLowerLeg,dite_eq_right hz,attachLowerLeg,dite_eq_right hy,← Category.assoc,
        ← eqToHom_map F hz',← F.map_comp,ha,eqToHom_map]


def attachLowerCoconeOfPushout_isColimit {P : ObjectProperty I} {x : I} (hP : lowerObjectProperty P)
    (hx : ¬ P x) (hpred : ∀ y, y<x → P y) (c : Cocone (P.ι ⋙ F)) (hc : IsColimit c)
    (l : Cocone ((strictLowerObjects x).ι ⋙ F)) (hl : IsColimit l)
    (p : PushoutCocone (hl.desc (lowerLatchingCocone F x))
      (hl.desc (restrictLowerCocone F hpred c))) (hp : IsColimit p) :
    IsColimit (attachLowerCoconeOfPushout F hP hx hpred c l hl p) := by
  let f : l.pt ⟶ F.obj x := hl.desc (lowerLatchingCocone F x)
  let g : l.pt ⟶ c.pt := hl.desc (restrictLowerCocone F hpred c)
  let Q := attachLowerObject P x
  let C₀ := attachLowerCoconeOfPushout F hP hx hpred c l hl p
  let descCocone (s : Cocone (Q.ι ⋙ F)) : PushoutCocone f g := by
    let u := s.ι.app ⟨x,Or.inr rfl⟩
    let v := hc.desc (restrictLowerCocone F (fun _ hy => Or.inl hy) s)
    refine PushoutCocone.mk u v ?_
    apply hl.hom_ext
    intro y
    have h₁ : l.ι.app y≫f=F.map (homOfLE (le_of_lt y.property)) := hl.fac _ y
    have h₂ : l.ι.app y≫g=c.ι.app ⟨y.obj,hpred _ y.property⟩ := hl.fac _ y
    have h₃ : c.ι.app ⟨y.obj,hpred _ y.property⟩≫v =
      s.ι.app ⟨y.obj,Or.inl (hpred _ y.property)⟩ := hc.fac _ _
    have h₄ : F.map (homOfLE (le_of_lt y.property))≫u =
      s.ι.app ⟨y.obj,Or.inl (hpred _ y.property)⟩ := by
      let m : (⟨y.obj,Or.inl (hpred _ y.property)⟩ : Q.FullSubcategory) ⟶
        ⟨x,Or.inr rfl⟩ := ObjectProperty.homMk (homOfLE (le_of_lt y.property))
      have hh := s.ι.naturality m
      change _ = _≫𝟙 _ at hh
      exact hh.trans (Category.comp_id _)
    rw [← Category.assoc,← Category.assoc,h₁,h₂,h₃,h₄]
  let D (s : Cocone (Q.ι ⋙ F)) : C₀.pt ⟶ s.pt := hp.desc (descCocone s)
  have hleft (s : Cocone (Q.ι ⋙ F)) : p.inl≫D s=s.ι.app ⟨x,Or.inr rfl⟩ :=
    hp.fac (descCocone s) WalkingSpan.left
  have hright (s : Cocone (Q.ι ⋙ F)) : p.inr≫D s=
      hc.desc (restrictLowerCocone F (fun _ hy => Or.inl hy) s) :=
    hp.fac (descCocone s) WalkingSpan.right
  refine ⟨D,?_,?_⟩
  · intro s y
    change attachLowerLeg F c p.inr p.inl y≫D s=s.ι.app y
    by_cases hy : P y.obj
    · rw [attachLowerLeg,dite_eq_left hy,Category.assoc,hright]
      exact hc.fac _ ⟨y.obj,hy⟩
    · have hy' : y.obj=x := y.property.resolve_left hy
      rw [attachLowerLeg,dite_eq_right hy,Category.assoc,hleft]
      cases y
      dsimp at hy'
      subst x
      rw [eqToHom_refl,Category.id_comp]
  · intro s m hm
    apply PushoutCocone.IsColimit.hom_ext hp
    ·
      have he := hm ⟨x,Or.inr rfl⟩
      change attachLowerLeg F c p.inr p.inl ⟨x,Or.inr rfl⟩≫m=_ at he
      rw [attachLowerLeg,dite_eq_right hx,eqToHom_refl,Category.id_comp] at he
      exact he.trans (hleft s).symm
    ·
      apply hc.hom_ext
      intro y
      have he := hm ⟨y.obj,Or.inl y.property⟩
      change attachLowerLeg F c p.inr p.inl ⟨y.obj,Or.inl y.property⟩≫m=_ at he
      rw [attachLowerLeg,dite_eq_left y.property] at he
      change c.ι.app y≫p.inr≫m=c.ι.app y≫p.inr≫D s
      exact (Category.assoc _ _ _).symm.trans (he.trans
        ((congrArg (fun t => c.ι.app y≫t) (hright s)).trans (hc.fac _ y)).symm)


end GenericLowerColimit

section LowerColimit

variable {I : Type*} [PartialOrder I]
variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V] [IsIdempotentComplete V]
variable (F : I ⥤ ChainComplex V ℤ)

abbrev attachLowerCocone {P : ObjectProperty I} {x : I} (hP : lowerObjectProperty P)
    (hx : ¬ P x) (hpred : ∀ y, y<x → P y) (c : Cocone (P.ι ⋙ F))
    (l : Cocone ((strictLowerObjects x).ι ⋙ F)) (hl : IsColimit l)
    (h : ∀ i : ℤ, IsSplitMono ((hl.desc (lowerLatchingCocone F x)).f i)) :
    Cocone ((attachLowerObject P x).ι ⋙ F) :=
  attachLowerCoconeOfPushout F hP hx hpred c l hl
    (splitPushoutCocone (hl.desc (lowerLatchingCocone F x))
      (hl.desc (restrictLowerCocone F hpred c)) h)

def attachLowerCocone_isColimit {P : ObjectProperty I} {x : I} (hP : lowerObjectProperty P)
    (hx : ¬ P x) (hpred : ∀ y, y<x → P y) (c : Cocone (P.ι ⋙ F)) (hc : IsColimit c)
    (l : Cocone ((strictLowerObjects x).ι ⋙ F)) (hl : IsColimit l)
    (h : ∀ i : ℤ, IsSplitMono ((hl.desc (lowerLatchingCocone F x)).f i)) :
    IsColimit (attachLowerCocone F hP hx hpred c l hl h) :=
  attachLowerCoconeOfPushout_isColimit F hP hx hpred c hc l hl _
    (splitPushoutCocone_isColimit (hl.desc (lowerLatchingCocone F x))
      (hl.desc (restrictLowerCocone F hpred c)) h)

structure LowerLatchingSplit (x : I) where
  cocone : Cocone ((strictLowerObjects x).ι ⋙ F)
  isColimit : IsColimit cocone
  split : ∀ i : ℤ, IsSplitMono ((isColimit.desc (lowerLatchingCocone F x)).f i)


end LowerColimit

section SimplexFaceOrder

structure SimplexFaceOrder (S : SemiSimplexCategory) where
  face : Over S

abbrev SimplexFaceOrder.range {S : SemiSimplexCategory} (x : SimplexFaceOrder S) :
    Set (Fin (S.len+1)) := Set.range (SemiSimplexCategory.homEquiv x.face.hom)

instance {S : SemiSimplexCategory} : PartialOrder (SimplexFaceOrder S) where
  le x y := x.range ⊆ y.range
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm x y h h' := by
    cases x
    cases y
    congr
    exact semiSimplexOver_eq_of_range_eq (Set.Subset.antisymm h h')

def simplexFaceRangeOrderEmbedding (S : SemiSimplexCategory) :
    SimplexFaceOrder S ↪o Finset (Fin (S.len+1)) where
  toFun x := x.range.toFinite.toFinset
  inj' := by
    intro x y h
    have he : x.range=y.range := by
      ext i
      have hi := congrArg (fun A : Finset (Fin (S.len+1)) => i ∈ A) h
      exact x.range.toFinite.mem_toFinset.symm.trans ((Iff.of_eq hi).trans y.range.toFinite.mem_toFinset)
    exact le_antisymm (fun _ hi => he ▸ hi) (fun _ hi => he.symm ▸ hi)
  map_rel_iff' := by
    intro x y
    change x.range.toFinite.toFinset ⊆ y.range.toFinite.toFinset ↔ x.range ⊆ y.range
    constructor
    · intro h i hi
      exact y.range.toFinite.mem_toFinset.mp (h (x.range.toFinite.mem_toFinset.mpr hi))
    · intro h i hi
      exact y.range.toFinite.mem_toFinset.mpr (h (x.range.toFinite.mem_toFinset.mp hi))

noncomputable instance (S : SemiSimplexCategory) : Fintype (SimplexFaceOrder S) :=
  Fintype.ofInjective (simplexFaceRangeOrderEmbedding S) (simplexFaceRangeOrderEmbedding S).injective

def simplexOverHomOfRange {S : SemiSimplexCategory} {E F : Over S}
    (h : Set.range (SemiSimplexCategory.homEquiv E.hom) ⊆
      Set.range (SemiSimplexCategory.homEquiv F.hom)) : E ⟶ F := by
  let e := SemiSimplexCategory.homEquiv E.hom
  let f := SemiSimplexCategory.homEquiv F.hom
  let g (i : Fin (E.left.len+1)) := Classical.choose (h ⟨i,rfl⟩)
  have hg (i : Fin (E.left.len+1)) : f (g i)=e i := Classical.choose_spec (h ⟨i,rfl⟩)
  have hmon : StrictMono g := by
    intro i j hij
    apply f.lt_iff_lt.mp
    rw [hg,hg]
    exact e.strictMono hij
  refine Over.homMk (SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono g hmon)) ?_
  apply SemiSimplexCategory.homEquiv.injective
  rw [SemiSimplexCategory.homEquiv_comp,Equiv.apply_symm_apply]
  ext i
  exact congrArg Fin.val (hg i)

abbrev simplexFaceOrderFunctor (S : SemiSimplexCategory) : SimplexFaceOrder S ⥤ Over S where
  obj x := x.face
  map f := simplexOverHomOfRange (leOfHom f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem simplexFaceOrder_range_of_hom {S : SemiSimplexCategory} {E F : Over S} (f : E ⟶ F) :
    (⟨E⟩ : SimplexFaceOrder S) ≤ ⟨F⟩ := by
  rintro j ⟨a,ha⟩
  refine ⟨SemiSimplexCategory.homEquiv f.left a,?_⟩
  have h := congrArg SemiSimplexCategory.homEquiv (Over.w f)
  rw [SemiSimplexCategory.homEquiv_comp] at h
  exact (congrArg (fun q => q a) h).trans ha


theorem simplexFaceRangeOrderEmbedding_card {S : SemiSimplexCategory} (x : SimplexFaceOrder S) :
    (simplexFaceRangeOrderEmbedding S x).card=x.face.left.len+1 := by
  let e := (SemiSimplexCategory.homEquiv x.face.hom).toEmbedding
  have he : simplexFaceRangeOrderEmbedding S x = Finset.univ.map e := by
    ext i
    change i ∈ x.range.toFinite.toFinset ↔ i ∈ Finset.univ.map e
    rw [x.range.toFinite.mem_toFinset,Finset.mem_map]
    constructor
    · rintro ⟨j,h⟩
      exact ⟨j,Finset.mem_univ _,h⟩
    · rintro ⟨j,_,h⟩
      exact ⟨j,h⟩
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem simplexFaceOrder_lt_length {S : SemiSimplexCategory} {x y : SimplexFaceOrder S} (h : x<y) :
    x.face.left.len<y.face.left.len := by
  have hc := Finset.card_lt_card ((simplexFaceRangeOrderEmbedding S).strictMono h)
  rw [simplexFaceRangeOrderEmbedding_card,simplexFaceRangeOrderEmbedding_card] at hc
  omega

theorem simplexFaceOrder_lt_of_length {S : SemiSimplexCategory} {x y : SimplexFaceOrder S}
    (h : x≤y) (hlen : x.face.left.len<y.face.left.len) : x<y := by
  apply lt_of_le_of_ne h
  intro he
  subst y
  exact (Nat.lt_irrefl _) hlen

abbrev properFaceOverMap {S : SemiSimplexCategory} (E : Over S) :
    (properSimplexFaces E.left).FullSubcategory ⥤ (strictLowerObjects (⟨E⟩ : SimplexFaceOrder S)).FullSubcategory where
  obj x := ⟨⟨(Over.map E.hom).obj x.obj⟩,simplexFaceOrder_lt_of_length
    (simplexFaceOrder_range_of_hom (Over.homMk x.obj.hom rfl)) x.property⟩
  map f := ObjectProperty.homMk (homOfLE (simplexFaceOrder_range_of_hom ((Over.map E.hom).map f.hom)))
  map_id _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
  map_comp _ _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)

theorem properFaceOverMap_le_range {S : SemiSimplexCategory} (E : Over S)
    {x y : (properSimplexFaces E.left).FullSubcategory}
    (h : (properFaceOverMap E).obj x ⟶ (properFaceOverMap E).obj y) :
    Set.range (SemiSimplexCategory.homEquiv x.obj.hom) ⊆ Set.range (SemiSimplexCategory.homEquiv y.obj.hom) := by
  let g : (Over.map E.hom).obj x.obj ⟶ (Over.map E.hom).obj y.obj :=
    (simplexFaceOrderFunctor S).map h.hom
  have hg : g.left≫(y.obj.hom≫E.hom) = x.obj.hom≫E.hom := Over.w g
  have he : g.left≫y.obj.hom=x.obj.hom :=
    (cancel_mono E.hom).mp ((Category.assoc _ _ _).trans hg)
  exact simplexFaceOrder_range_of_hom (Over.homMk g.left he)

instance properFaceOverMap_full {S : SemiSimplexCategory} (E : Over S) :
    (properFaceOverMap E).Full where
  map_surjective h := ⟨ObjectProperty.homMk (simplexOverHomOfRange (properFaceOverMap_le_range E h)),
    ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

instance properFaceOverMap_faithful {S : SemiSimplexCategory} (E : Over S) :
    (properFaceOverMap E).Faithful where
  map_injective _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)

instance properFaceOverMap_essSurj {S : SemiSimplexCategory} (E : Over S) :
    (properFaceOverMap E).EssSurj where
  mem_essImage x := by
    let g : x.obj.face ⟶ E := simplexOverHomOfRange (le_of_lt x.property)
    have hlen : x.obj.face.left.len < E.left.len :=
      simplexFaceOrder_lt_length (S:=S) (x:=x.obj) (y:=(⟨E⟩ : SimplexFaceOrder S)) x.property
    let y : (properSimplexFaces E.left).FullSubcategory :=
      ⟨Over.mk g.left,hlen⟩
    have he : ((properFaceOverMap E).obj y).obj.face=x.obj.face := by
      change Over.mk (g.left≫E.hom)=x.obj.face
      have hg : g.left≫E.hom=x.obj.face.hom := Over.w g
      rw [hg]
      have aux (F : Over S) : Over.mk F.hom=F := by
        rcases F with ⟨X,r,h⟩
        cases r
        rfl
      exact aux _
    exact ⟨y,⟨eqToIso (ObjectProperty.FullSubcategory.ext
      (congrArg (fun F : Over S => (⟨F⟩ : SimplexFaceOrder S)) he))⟩⟩

instance properFaceOverMap_equivalence {S : SemiSimplexCategory} (E : Over S) :
    (properFaceOverMap E).IsEquivalence where

end SimplexFaceOrder



section PushoutTransport

variable {D : Type*} [Category* D]
variable {X Y Z : D} {f f' : X ⟶ Y} {g g' : X ⟶ Z}

def pushoutCoconeTransport (h : f'=f) (k : g'=g) (c : PushoutCocone f g) :
    PushoutCocone f' g' :=
  PushoutCocone.mk c.inl c.inr (by rw [h,k]; exact c.condition)

def isColimit_pushoutCoconeTransport (h : f'=f) (k : g'=g) (c : PushoutCocone f g)
    (hc : IsColimit c) : IsColimit (pushoutCoconeTransport h k c) := by
  subst f'
  subst g'
  exact hc.ofIsoColimit (WalkingSpan.ext (Iso.refl _) (Category.comp_id _) (Category.comp_id _))

end PushoutTransport

section MappedLowerColimit

variable {I V W : Type*} [PartialOrder I] [Category V] [Category W]
    [Preadditive V] [Preadditive W] [HasFiniteBiproducts V] [IsIdempotentComplete V]
variable (F : I ⥤ ChainComplex V ℤ)
variable (K : V ⥤ W) [K.Additive] (j : ℤ)

abbrev mappedLowerFunctor : I ⥤ W := F ⋙ HomologicalComplex.eval V (ComplexShape.down ℤ) j ⋙ K

abbrev mappedLowerCocone {P : ObjectProperty I} (c : Cocone (P.ι ⋙ F)) :
    Cocone (P.ι ⋙ mappedLowerFunctor F K j) :=
  (HomologicalComplex.eval V (ComplexShape.down ℤ) j ⋙ K).mapCocone c

def mappedAttachLowerCocone_isColimit {P : ObjectProperty I} {x : I}
    (hP : lowerObjectProperty P) (hx : ¬ P x) (hpred : ∀ y, y<x → P y)
    (c : Cocone (P.ι ⋙ F)) (hc : IsColimit (mappedLowerCocone F K j c))
    (l : Cocone ((strictLowerObjects x).ι ⋙ F)) (hl : IsColimit l)
    (hl' : IsColimit (mappedLowerCocone F K j l))
    (hs : ∀ i : ℤ, IsSplitMono ((hl.desc (lowerLatchingCocone F x)).f i)) :
    IsColimit (mappedLowerCocone F K j (attachLowerCocone F hP hx hpred c l hl hs)) := by
  let G := mappedLowerFunctor F K j
  let c' := mappedLowerCocone F K j c
  let l' := mappedLowerCocone F K j l
  let f := hl.desc (lowerLatchingCocone F x)
  let g := hl.desc (restrictLowerCocone F hpred c)
  have hF : hl'.desc (lowerLatchingCocone G x)=K.map (f.f j) := by
    apply hl'.hom_ext
    intro y
    rw [hl'.fac]
    change K.map ((F.map (homOfLE (le_of_lt y.property))).f j) =
      K.map ((l.ι.app y).f j)≫K.map (f.f j)
    rw [← K.map_comp]
    exact congrArg K.map ((congrArg (fun t : F.obj y.obj ⟶ F.obj x => t.f j)
      (hl.fac (lowerLatchingCocone F x) y)).symm)
  have hG : hl'.desc (restrictLowerCocone G hpred c')=K.map (g.f j) := by
    apply hl'.hom_ext
    intro y
    rw [hl'.fac]
    change K.map ((c.ι.app ⟨y.obj,hpred _ y.property⟩).f j) =
      K.map ((l.ι.app y).f j)≫K.map (g.f j)
    rw [← K.map_comp]
    exact congrArg K.map ((congrArg (fun t : F.obj y.obj ⟶ c.pt => t.f j)
      (hl.fac (restrictLowerCocone F hpred c) y)).symm)
  let p := mappedSplitPushoutCocone f g hs K j
  let p' := pushoutCoconeTransport hF hG p
  have hPush : IsColimit p' :=
    isColimit_pushoutCoconeTransport hF hG p (mappedSplitPushoutCocone_isColimit f g hs K j)
  let c₀ := attachLowerCoconeOfPushout G hP hx hpred c' l' hl' p'
  let c₁ := mappedLowerCocone F K j (attachLowerCocone F hP hx hpred c l hl hs)
  have he : c₀ ≅ c₁ := Cocone.ext (Iso.refl _) (by
    intro y
    change c₀.ι.app y≫𝟙 _ = c₁.ι.app y
    rw [Category.comp_id]
    change attachLowerLeg G c' p'.inr p'.inl y =
      K.map ((attachLowerLeg F c (splitPushoutCocone f g hs).inr (splitPushoutCocone f g hs).inl y).f j)
    by_cases hy : P y.obj
    · rw [attachLowerLeg,attachLowerLeg,dite_eq_left hy,dite_eq_left hy]
      exact (K.map_comp _ _).symm
    · rw [attachLowerLeg,attachLowerLeg,dite_eq_right hy,dite_eq_right hy]
      rw [HomologicalComplex.comp_f,K.map_comp,HomologicalComplex.eqToHom_f,eqToHom_map]
      rfl)
  exact (attachLowerCoconeOfPushout_isColimit G hP hx hpred c' hc l' hl' p' hPush).ofIsoColimit he

end MappedLowerColimit

section FiniteLowerColimits

variable {I V W : Type*} [PartialOrder I] [Fintype I]
    [Category V] [Category W] [Preadditive V] [Preadditive W]
    [HasFiniteBiproducts V] [IsIdempotentComplete V]
variable (F : I ⥤ ChainComplex V ℤ) (K : V ⥤ W) [K.Additive]
variable (L : ∀ x, LowerLatchingSplit F x)

include L in
theorem existsLowerColimit (P : ObjectProperty I) (hP : lowerObjectProperty P) :
    ∃ c : Cocone (P.ι ⋙ F), Nonempty (IsColimit c) ∧
      ∀ j : ℤ, Nonempty (IsColimit (mappedLowerCocone F K j c)) := by
  classical
  let faces (Q : ObjectProperty I) := @Finset.filter I Q (fun i => Classical.propDecidable (Q i)) Finset.univ
  have hmem (Q : ObjectProperty I) (i : I) : i∈faces Q ↔ Q i := by
    exact (@Finset.mem_filter I Q (fun i => Classical.propDecidable (Q i)) Finset.univ i).trans
      ⟨fun h => h.2,fun h => ⟨Finset.mem_univ _,h⟩⟩
  generalize hsize : (faces P).card=n
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
      by_cases hE : ∃ x, P x
      · obtain ⟨x,hx⟩ := (Set.toFinite {i | P i}).exists_maximal hE
        let Q : ObjectProperty I := fun y => P y ∧ y≠x
        have hQ : lowerObjectProperty Q := by
          intro y z hyz hz
          exact ⟨hP hyz hz.1,fun he => hz.2 (hx.eq_of_ge hz.1 (he ▸ hyz))⟩
        have hxQ : ¬ Q x := fun h => h.2 rfl
        have hpred (y : I) (hy : y<x) : Q y := ⟨hP (le_of_lt hy) hx.prop,ne_of_lt hy⟩
        have hQP : attachLowerObject Q x=P := by
          funext y
          apply propext
          constructor
          · rintro (h|rfl)
            · exact h.1
            · exact hx.prop
          · intro h
            by_cases he : y=x
            · exact Or.inr he
            · exact Or.inl ⟨h,he⟩
        have hQsize : (faces Q).card<n := by
          rw [← hsize]
          have hEq : faces Q=(faces P).erase x := by
            ext y
            rw [hmem,Finset.mem_erase,hmem]
            exact and_comm
          rw [hEq]
          exact Finset.card_erase_lt_of_mem ((hmem P x).mpr hx.prop)
        obtain ⟨c,⟨hc⟩,hmc⟩ := ih (faces Q).card hQsize Q hQ rfl
        have hLsize : (faces (strictLowerObjects x)).card<n := by
          exact lt_of_le_of_lt
            (Finset.card_le_card (fun i hi => (hmem Q i).mpr (hpred i ((hmem _ i).mp hi)))) hQsize
        have hLlower : lowerObjectProperty (strictLowerObjects x) := fun {_ _} h₁ h₂ => lt_of_le_of_lt h₁ h₂
        obtain ⟨l,⟨hl⟩,hml⟩ := ih (faces (strictLowerObjects x)).card hLsize _ hLlower rfl
        let e := hl.coconePointUniqueUpToIso (L x).isColimit
        have he : hl.desc (lowerLatchingCocone F x) =
            e.hom≫(L x).isColimit.desc (lowerLatchingCocone F x) :=
          (IsColimit.coconePointUniqueUpToIso_hom_desc hl (L x).isColimit).symm
        have hls (j : ℤ) : IsSplitMono ((hl.desc (lowerLatchingCocone F x)).f j) := by
          obtain ⟨a⟩ := ((L x).split j).exists_splitMono
          rw [he]
          refine ⟨⟨a.retraction≫e.inv.f j,?_⟩⟩
          change (e.hom.f j≫((L x).isColimit.desc (lowerLatchingCocone F x)).f j)≫
            a.retraction≫e.inv.f j=𝟙 _
          rw [Category.assoc,← Category.assoc (((L x).isColimit.desc (lowerLatchingCocone F x)).f j),
            a.id,Category.id_comp]
          exact congrArg (fun t : l.pt ⟶ l.pt => t.f j) e.hom_inv_id
        let t := attachLowerCocone F hQ hxQ hpred c l hl hls
        let ht := attachLowerCocone_isColimit F hQ hxQ hpred c hc l hl hls
        have hmt (j : ℤ) : Nonempty (IsColimit (mappedLowerCocone F K j t)) := by
          obtain ⟨hc'⟩ := hmc j
          obtain ⟨hl'⟩ := hml j
          exact ⟨mappedAttachLowerCocone_isColimit F K j hQ hxQ hpred c hc' l hl hl' hls⟩
        exact hQP ▸ ⟨t,⟨ht⟩,hmt⟩
      · let c : Cocone (P.ι ⋙ F) :=
          { pt := 0
            ι := { app y := (hE ⟨y.obj,y.property⟩).elim
                   naturality y _ _ := (hE ⟨y.obj,y.property⟩).elim } }
        refine ⟨c,⟨?_⟩,fun j => ⟨?_⟩⟩
        · exact { desc := fun _ => 0
                  fac := fun _ y => (hE ⟨y.obj,y.property⟩).elim
                  uniq := fun _ _ _ => (isZero_zero _).eq_of_src _ _ }
        · have hz : IsZero (mappedLowerCocone F K j c).pt :=
            (HomologicalComplex.eval V (ComplexShape.down ℤ) j ⋙ K).map_isZero (isZero_zero _)
          exact { desc := fun _ => 0
                  fac := fun _ y => (hE ⟨y.obj,y.property⟩).elim
                  uniq := fun _ _ _ => hz.eq_of_src _ _ }

def mappedLowerCocone_isColimit {P : ObjectProperty I} (hP : lowerObjectProperty P)
    (c : Cocone (P.ι ⋙ F)) (hc : IsColimit c) (j : ℤ) :
    IsColimit (mappedLowerCocone F K j c) := by
  let H := existsLowerColimit F K L P hP
  let b := Classical.choose H
  let hb := Classical.choice (Classical.choose_spec H).1
  let hm := Classical.choice ((Classical.choose_spec H).2 j)
  let e := hb.coconePointUniqueUpToIso hc
  let G := HomologicalComplex.eval V (ComplexShape.down ℤ) j ⋙ K
  have hIso : mappedLowerCocone F K j b ≅ mappedLowerCocone F K j c := Cocone.ext (G.mapIso e) (by
    intro y
    change G.map (b.ι.app y)≫G.map e.hom=G.map (c.ι.app y)
    rw [← G.map_comp]
    exact congrArg G.map (IsColimit.comp_coconePointUniqueUpToIso_hom hb hc y))
  exact hm.ofIsoColimit hIso

end FiniteLowerColimits


section ProjectiveAdColimits

open scoped Simplicial

universe w x

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable (d : AdditiveAdjoint C) {k : ℤ} {S : SemiSimplexCategory}

abbrev projectiveAdFaceOrderDiagram (A : ProjectiveAdData d k S) :
    SimplexFaceOrder S ⥤ ProjectiveChain (C:=C) :=
  simplexFaceOrderFunctor S ⋙ A.chain

omit [HasFiniteBiproducts C] in
theorem projectiveAdFaceOrderLatching_diagram (A : ProjectiveAdData d k S) (E : Over S) :
    properFaceOverMap E ⋙ ((strictLowerObjects (⟨E⟩ : SimplexFaceOrder S)).ι ⋙ projectiveAdFaceOrderDiagram d A) =
      projectiveAdBoundaryDiagram d (A.restrict d E.hom) := by
  fapply CategoryTheory.Functor.ext
  · intro t
    rfl
  · intro t u f
    change A.chain.map ((simplexFaceOrderFunctor S).map ((properFaceOverMap E).map f).hom) =
      eqToHom rfl≫A.chain.map ((Over.map E.hom).map f.hom)≫eqToHom rfl
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    congr 1
    exact semiOver_hom_eq _ _

def projectiveAdFaceOrderLatching (A : ProjectiveAdData d k S) (hA : A.IsAd d)
    (x : SimplexFaceOrder S) : LowerLatchingSplit (projectiveAdFaceOrderDiagram d A) x := by
  rcases x with ⟨E⟩
  let e := (properFaceOverMap E).asEquivalence
  let Q := (strictLowerObjects (⟨E⟩ : SimplexFaceOrder S)).ι ⋙ projectiveAdFaceOrderDiagram d A
  let B := A.restrict d E.hom
  have h := hA.2.2 E.left E.hom
  unfold projectiveAdTopPoincare at h
  let c := Classical.choose h
  let hc := Classical.choose (Classical.choose_spec h)
  have hs := (Classical.choose_spec (Classical.choose_spec h)).2.1
  let i : e.functor ⋙ Q ≅ projectiveAdBoundaryDiagram d B :=
    eqToIso (projectiveAdFaceOrderLatching_diagram d A E)
  let basis := (Cocone.precompose i.hom).obj c
  let hb := (IsColimit.precomposeHomEquiv i c).symm hc
  let lb := (Cocone.whiskeringEquivalence e).inverse.obj basis
  let hl := IsColimit.ofLeftAdjoint (Cocone.whiskeringEquivalence e).symm.toAdjunction hb
  let target := lowerLatchingCocone (projectiveAdFaceOrderDiagram d A) (⟨E⟩ : SimplexFaceOrder S)
  let h₀ := hl.whiskerEquivalence e
  let t := target.whisker e.functor
  have hTop : E=(Over.map E.hom).obj (projectiveAdTop E.left) := by
    rcases E with ⟨X,r,e'⟩
    cases r
    change Over.mk e'=Over.mk (𝟙 X≫e')
    rw [Category.id_comp]
  let H : target.pt ≅ (projectiveAdBoundaryCocone d B).pt := eqToIso (congrArg A.chain.obj hTop)
  have ht (y : (properSimplexFaces E.left).FullSubcategory) :
      t.ι.app y≫H.hom=i.hom.app y≫(projectiveAdBoundaryCocone d B).ι.app y := by
    let a := (simplexFaceOrderFunctor S).map (homOfLE (le_of_lt ((properFaceOverMap E).obj y).property))
    let b := (Over.map E.hom).map (projectiveAdTopInclusion y.obj)
    have hi : i.hom.app y=𝟙 _ := by
      change (eqToHom (projectiveAdFaceOrderLatching_diagram d A E)).app y=𝟙 _
      rw [eqToHom_app]
      rfl
    change A.chain.map a≫eqToHom (congrArg A.chain.obj hTop)=i.hom.app y≫A.chain.map b
    have hab : a≫eqToHom hTop=b := semiOver_hom_eq _ _
    calc
      _ = A.chain.map (a≫eqToHom hTop) := by rw [A.chain.map_comp,eqToHom_map]
      _ = A.chain.map b := congrArg A.chain.map hab
      _ = _ := (congrArg (fun v => v≫A.chain.map b) hi).trans (Category.id_comp _) |>.symm
  have h₁ : h₀.desc t=hl.desc target := by
    apply h₀.hom_ext
    intro y
    rw [h₀.fac]
    exact (hl.fac target (e.functor.obj y)).symm
  have h₂ : hb.desc t≫H.hom=hc.desc (projectiveAdBoundaryCocone d B) := by
    apply hb.hom_ext
    intro y
    rw [← Category.assoc,hb.fac,ht]
    change i.hom.app y≫(projectiveAdBoundaryCocone d B).ι.app y =
      (i.hom.app y≫c.ι.app y)≫hc.desc (projectiveAdBoundaryCocone d B)
    rw [Category.assoc,hc.fac]
  let U := h₀.coconePointUniqueUpToIso hb
  have h₃ : hl.desc target≫H.hom=U.hom≫hc.desc (projectiveAdBoundaryCocone d B) := by
    rw [← h₁,← h₂,← Category.assoc,IsColimit.coconePointUniqueUpToIso_hom_desc]
  have h₄ : hl.desc target=U.hom≫hc.desc (projectiveAdBoundaryCocone d B)≫H.inv := by
    calc
      _ = (hl.desc target≫H.hom)≫H.inv := by rw [Category.assoc,H.hom_inv_id,Category.comp_id]
      _ = (U.hom≫hc.desc (projectiveAdBoundaryCocone d B))≫H.inv := congrArg (fun v => v≫H.inv) h₃
      _ = _ := Category.assoc _ _ _
  refine ⟨lb,hl,fun j => ?_⟩
  obtain ⟨a⟩ := (hs j).exists_splitMono
  rw [h₄]
  refine ⟨⟨H.hom.f j≫a.retraction≫U.inv.f j,?_⟩⟩
  change (U.hom.f j≫(hc.desc (projectiveAdBoundaryCocone d B)).f j≫H.inv.f j)≫
    H.hom.f j≫a.retraction≫U.inv.f j=𝟙 _
  have h₅ : H.inv.f j≫H.hom.f j=𝟙 _ :=
    congrArg (fun f : (projectiveAdBoundaryCocone d B).pt ⟶ (projectiveAdBoundaryCocone d B).pt => f.f j) H.inv_hom_id
  have h₆ : U.hom.f j≫U.inv.f j=𝟙 _ :=
    congrArg (fun f : lb.pt ⟶ lb.pt => f.f j) U.hom_inv_id
  simp only [Category.assoc]
  rw [← Category.assoc (H.inv.f j) (H.hom.f j),h₅,Category.id_comp,
    ← Category.assoc ((hc.desc (projectiveAdBoundaryCocone d B)).f j),a.id,Category.id_comp,h₆]

def projectiveAdBoundaryMapIsColimit {D : Type w} [Category.{x} D] [Preadditive D]
    (K : Karoubi C ⥤ Karoubi D) [K.Additive]
    (A : ProjectiveAdData d k S) (hA : A.IsAd d)
    (c : Cocone (projectiveAdBoundaryDiagram d A)) (hc : IsColimit c) :
    IsColimit ((K.mapHomologicalComplex (ComplexShape.down ℤ)).mapCocone c) := by
  let Q : ObjectProperty (SimplexFaceOrder S) := strictLowerObjects (⟨projectiveAdTop S⟩ : SimplexFaceOrder S)
  let F := projectiveAdFaceOrderDiagram d A
  let L := projectiveAdFaceOrderLatching d A hA
  let e := (properFaceOverMap (projectiveAdTop S)).asEquivalence
  have i₁ : e.functor ⋙ (Q.ι ⋙ F) = projectiveAdBoundaryDiagram d A := by
    change properFaceOverMap (projectiveAdTop S) ⋙ (Q.ι ⋙ F) = _
    have i₀ : properFaceOverMap (projectiveAdTop S) ⋙ (Q.ι ⋙ F) =
        projectiveAdBoundaryDiagram d (A.restrict d (𝟙 S)) :=
      projectiveAdFaceOrderLatching_diagram d A (projectiveAdTop S)
    rw [ProjectiveAdData.restrict_id] at i₀
    exact i₀
  let i : e.functor ⋙ (Q.ι ⋙ F) ≅ projectiveAdBoundaryDiagram d A := eqToIso i₁
  let c₀ := (Cocone.precompose i.hom).obj c
  let hc₀ := (IsColimit.precomposeHomEquiv i c).symm hc
  let c₁ := (Cocone.whiskeringEquivalence e).inverse.obj c₀
  let hc₁ := IsColimit.ofLeftAdjoint (Cocone.whiskeringEquivalence e).symm.toAdjunction hc₀
  let e₀ := (Cocone.whiskeringEquivalence e).counitIso.app c₀
  apply HomologicalComplex.isColimitOfEval _ _
  intro j
  let P := HomologicalComplex.eval (Karoubi C) (ComplexShape.down ℤ) j ⋙ K
  let h₁ := mappedLowerCocone_isColimit F K L (P:=Q) (fun a b h₁ h₂ => lt_of_le_of_lt h₁ h₂) c₁ hc₁ j
  let h₂ := h₁.whiskerEquivalence e
  let isoMapped : ((P.mapCocone c₁).whisker e.functor) ≅ P.mapCocone c₀ :=
    (Functor.mapCoconeWhisker P).symm ≪≫ (Cocone.functoriality _ P).mapIso e₀
  let h₃ := h₂.ofIsoColimit isoMapped
  let i' := Functor.isoWhiskerRight i P
  exact (IsColimit.precomposeHomEquiv i' (P.mapCocone c))
    (h₃.ofIsoColimit (Functor.mapCoconePrecompose P))

end ProjectiveAdColimits

end Novikov.AdditiveAdjoint
