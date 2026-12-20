module

public import Novikov.AssemblyConeComplex
public import Novikov.ProjectiveLComplexShift
public import Novikov.ComplexRingLPeriodicity

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex Opposite
open scoped Classical Simplicial

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]

def shiftChainFunctor (a : ℤ) : ProjectiveChain (C:=C) ⥤ ProjectiveChain (C:=C) where
  obj X := evenShiftChain X a
  map f := evenShiftMap f a

theorem reindexChain_eq (X : ProjectiveChain (C:=C)) (g : ℤ → ℤ) (hg : g=id)
    (s : ∀ i j, ¬ (ComplexShape.down ℤ).Rel i j → X.d (g i) (g j)=0)
    (t : ∀ i j l, (ComplexShape.down ℤ).Rel i j → (ComplexShape.down ℤ).Rel j l →
      X.d (g i) (g j) ≫ X.d (g j) (g l)=0) :
    ({ X := fun i => X.X (g i), d := fun i j => X.d (g i) (g j), shape := s, d_comp_d' := t } :
      ProjectiveChain (C:=C))=X := by
  subst g
  rfl

theorem shiftChain_cancel (X : ProjectiveChain (C:=C)) (a b : ℤ) (h : a+b=0) :
    evenShiftChain (evenShiftChain X a) b=X :=
  reindexChain_eq X (fun i => i-b-a) (funext fun i => by change i-b-a=i; omega) _ _

theorem reindexMap_heq {X Y : ProjectiveChain (C:=C)} (f : X ⟶ Y) (g : ℤ → ℤ) (hg : g=id)
    (sX : ∀ i j, ¬ (ComplexShape.down ℤ).Rel i j → X.d (g i) (g j)=0)
    (tX : ∀ i j l, (ComplexShape.down ℤ).Rel i j → (ComplexShape.down ℤ).Rel j l →
      X.d (g i) (g j) ≫ X.d (g j) (g l)=0)
    (sY : ∀ i j, ¬ (ComplexShape.down ℤ).Rel i j → Y.d (g i) (g j)=0)
    (tY : ∀ i j l, (ComplexShape.down ℤ).Rel i j → (ComplexShape.down ℤ).Rel j l →
      Y.d (g i) (g j) ≫ Y.d (g j) (g l)=0)
    (c : ∀ i j, (ComplexShape.down ℤ).Rel i j → f.f (g i) ≫ Y.d (g i) (g j)=X.d (g i) (g j) ≫ f.f (g j)) :
    HEq ({ f := fun i => f.f (g i), comm' := c } :
      ({ X := fun i => X.X (g i), d := fun i j => X.d (g i) (g j), shape := sX, d_comp_d' := tX } :
        ProjectiveChain (C:=C)) ⟶
      { X := fun i => Y.X (g i), d := fun i j => Y.d (g i) (g j), shape := sY, d_comp_d' := tY }) f := by
  subst g
  rfl

theorem shiftMap_cancel {X Y : ProjectiveChain (C:=C)} (f : X ⟶ Y) (a b : ℤ) (h : a+b=0) :
    HEq (evenShiftMap (evenShiftMap f a) b) f :=
  reindexMap_heq f (fun i => i-b-a) (funext fun i => by change i-b-a=i; omega) _ _ _ _ _

def shiftChainCancelIso (a b : ℤ) (h : a+b=0) :
    𝟭 (ProjectiveChain (C:=C)) ≅ shiftChainFunctor a ⋙ shiftChainFunctor b :=
  NatIso.ofComponents (fun X => HomologicalComplex.Hom.isoOfComponents
    (fun i => X.XIsoOfEq (show i=i-b-a by omega)) (fun i j _ => by
      change (X.XIsoOfEq _).hom ≫ X.d (i-b-a) (j-b-a)=X.d i j ≫ (X.XIsoOfEq _).hom
      rw [XIsoOfEq_hom_comp_d,d_comp_XIsoOfEq_hom])) (fun {X Y} f => by
      apply HomologicalComplex.Hom.ext
      funext i
      exact HomologicalComplex.XIsoOfEq_hom_naturality f (show i=i-b-a by omega))

instance shiftChainFunctor_isEquivalence (a : ℤ) : (shiftChainFunctor (C:=C) a).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (shiftChainFunctor (C:=C) a) (shiftChainFunctor (-a))
    (shiftChainCancelIso a (-a) (by omega))
    (shiftChainCancelIso (-a) a (by omega)).symm).isEquivalence_functor

variable (d : AdditiveAdjoint C) (J : d.ProjectiveImaginary)

def quasiShift {X : ProjectiveChain (C:=C)} (a r r' : ℤ) (h : r'=r+2*a) :
    QuasiSymmetricStructure d X r →+ QuasiSymmetricStructure d (evenShiftChain X a) r' where
  toFun p := (oddShiftPairingTo d J X r r' a h p.1,
    fun s => oddShiftPairingTo d J X (r+(s+1:ℕ)) (r'+(s+1:ℕ)) a (by omega) (p.2 s))
  map_zero' := Prod.ext (map_zero _) (funext fun _ => map_zero _)
  map_add' _ _ := Prod.ext (map_add _ _ _) (funext fun _ => map_add _ _ _)

theorem quasiShift_push {X Y : ProjectiveChain (C:=C)} (f : X ⟶ Y) (a r r' : ℤ) (h : r'=r+2*a)
    (p : QuasiSymmetricStructure d X r) :
    quasiSymmetricPush d (evenShiftMap f a) r' (quasiShift d J a r r' h p)=
      quasiShift d J a r r' h (quasiSymmetricPush d f r p) :=
  Prod.ext (oddShiftPairingTo_push d J f r r' a h p.1).symm
    (funext fun s => (oddShiftPairingTo_push d J f _ _ a (by omega) (p.2 s)).symm)

theorem quasiShift_cast {X : ProjectiveChain (C:=C)} (a r₁ r₂ r₁' r₂' : ℤ) (h : r₁=r₂) (h' : r₁'=r₂')
    (e₁ : r₁'=r₁+2*a) (e₂ : r₂'=r₂+2*a) (p : QuasiSymmetricStructure d X r₁) :
    quasiShift d J a r₂ r₂' e₂ (cast (congrArg (QuasiSymmetricStructure d X) h) p)=
      cast (congrArg (QuasiSymmetricStructure d (evenShiftChain X a)) h')
        (quasiShift d J a r₁ r₁' e₁ p) := by
  subst r₂
  subst r₂'
  rfl

theorem quasiShift_heq {X Y : ProjectiveChain (C:=C)} (hX : X=Y) (a r r' ρ ρ' : ℤ) (hr : r=ρ) (hr' : r'=ρ')
    (e : r'=r+2*a) (e' : ρ'=ρ+2*a) (p : QuasiSymmetricStructure d X r) (q : QuasiSymmetricStructure d Y ρ)
    (hp : HEq p q) : HEq (quasiShift d J a r r' e p) (quasiShift d J a ρ ρ' e' q) := by
  subst Y
  subst ρ
  subst ρ'
  cases hp
  rfl

theorem quasiZero_heq {X Y : ProjectiveChain (C:=C)} (hX : X=Y) (r r' : ℤ) (hr : r=r') :
    HEq (0 : QuasiSymmetricStructure d X r) (0 : QuasiSymmetricStructure d Y r') := by
  subst Y
  subst r'
  rfl

theorem gradedPairing_heq {X Y : ProjectiveChain (C:=C)} (hX : X=Y) (r r' : ℤ) (hr : r=r')
    (p : GradedPairing d X r) (q : GradedPairing d Y r')
    (h : ∀ (t : GradingIndex r) (t' : GradingIndex r'), t.val=t'.val → HEq (p t) (q t')) : HEq p q := by
  subst Y
  subst r'
  exact heq_of_eq (funext fun t => eq_of_heq (h t t rfl))

theorem gradedPairing_index {X : ProjectiveChain (C:=C)} {r : ℤ} (p : GradedPairing d X r)
    (t t' : GradingIndex r) (h : t=t') : HEq (p t) (p t') := by
  subst h
  rfl

theorem oddShiftPairing_cancel {X : ProjectiveChain (C:=C)} (a b : ℤ) (h : a+b=0) (hb : Odd b)
    (r r₁ r₂ : ℤ) (e₁ : r₁=r+2*a) (e₂ : r₂=r₁+2*b) (p : GradedPairing d X r) :
    HEq (oddShiftPairingTo d J (evenShiftChain X a) r₁ r₂ b e₂
      (oddShiftPairingTo d J X r r₁ a e₁ p)) p := by
  refine gradedPairing_heq d (shiftChain_cancel X a b h) r₂ r (by omega) _ _ (fun t t' ht => ?_)
  obtain ⟨⟨i,j⟩,hij⟩ := t
  obtain ⟨⟨i',j'⟩,hij'⟩ := t'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
  have key (P Q : Karoubi C) (q : d.projectiveDualObj P ⟶ Q) :
      orientationSign (j-b) • J.mulI _ _ (orientationSign (j-b-a) • J.mulI _ _ q)=q := by
    have hs : orientationSign (j-b-a)=orientationSign j := congrArg orientationSign (by omega)
    rw [map_zsmul,J.square,hs,orientationSign_sub_odd j b hb,neg_smul,smul_neg,smul_neg,neg_neg,
      smul_smul,orientationSign_sq,one_smul]
  rw [oddShiftPairingTo_apply,oddShiftPairingTo_apply]
  refine HEq.trans (heq_of_eq (key _ _ _)) (gradedPairing_index d p ⟨(i-b-a,j-b-a),by dsimp at hij ⊢; omega⟩
    ⟨(i,j),hij'⟩ (Subtype.ext (Prod.ext (by change i-b-a=i; omega) (by change j-b-a=j; omega))))

theorem quasiShift_cancel {X : ProjectiveChain (C:=C)} (a b : ℤ) (h : a+b=0) (hb : Odd b)
    (r r₁ r₂ : ℤ) (e₁ : r₁=r+2*a) (e₂ : r₂=r₁+2*b) (p : QuasiSymmetricStructure d X r) :
    HEq (quasiShift d J b r₁ r₂ e₂ (quasiShift d J a r r₁ e₁ p)) p := by
  have key (Y : ProjectiveChain (C:=C)) (hY : Y=X) (s : ℤ) (hs : s=r) (q : QuasiSymmetricStructure d Y s)
      (h₁ : HEq q.1 p.1) (h₂ : ∀ t, HEq (q.2 t) (p.2 t)) : HEq q p := by
    subst Y
    subst s
    exact heq_of_eq (Prod.ext (eq_of_heq h₁) (funext fun t => eq_of_heq (h₂ t)))
  exact key _ (shiftChain_cancel X a b h) r₂ (by omega) _ (oddShiftPairing_cancel d J a b h hb _ _ _ _ _ p.1)
    (fun t => oddShiftPairing_cancel d J a b h hb _ _ _ _ _ (p.2 t))

theorem adData_ext {k : ℤ} {S : SemiSimplexCategory} (A B : d.ProjectiveAdData k S)
    (h : A.chain=B.chain) (hp : ∀ E, HEq (A.pairing E) (B.pairing E)) : A=B := by
  obtain ⟨c,p⟩ := A
  obtain ⟨c',p'⟩ := B
  dsimp only at h
  subst c'
  congr
  funext E
  exact eq_of_heq (hp E)

def shiftAdData {k : ℤ} {S : SemiSimplexCategory} (A : d.ProjectiveAdData k S) (a k' : ℤ)
    (h : k'+2*a=k) : d.ProjectiveAdData k' S where
  chain := A.chain ⋙ shiftChainFunctor a
  pairing E := quasiShift d J a ((E.left.len:ℤ)-k) ((E.left.len:ℤ)-k') (by omega) (A.pairing E)

def shiftBoundaryCocone {k : ℤ} {S : SemiSimplexCategory} (A : d.ProjectiveAdData k S) (a k' : ℤ)
    (h : k'+2*a=k) (c : Cocone (projectiveAdBoundaryDiagram d A)) :
    Cocone (projectiveAdBoundaryDiagram d (shiftAdData d J A a k' h)) where
  pt := evenShiftChain c.pt a
  ι := {
    app j := evenShiftMap (c.ι.app j) a
    naturality _ _ f := congrArg (fun g => evenShiftMap g a) (c.ι.naturality f) }

theorem shiftAdData_boundaryPairing {k : ℤ} {S : SemiSimplexCategory} (A : d.ProjectiveAdData k S)
    (a k' : ℤ) (h : k'+2*a=k) (c : Cocone (projectiveAdBoundaryDiagram d A))
    :
    HEq (projectiveAdBoundaryPairing d (shiftAdData d J A a k' h) (shiftBoundaryCocone d J A a k' h c))
      (quasiShift d J a ((S.len:ℤ)-k-1) ((S.len:ℤ)-k'-1) (by omega)
        (projectiveAdBoundaryPairing d A c)) := by
  refine heq_of_eq ?_
  unfold projectiveAdBoundaryPairing
  split_ifs with hS
  · rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_zsmul]
    refine congrArg (orientationSign (i.val:ℤ) • ·) ?_
    have he : (projectiveAdFacet S hS i).obj.left.len+1=S.len := by
      obtain ⟨m⟩ := S
      cases m with
      | zero => exact (Nat.not_lt_zero 0 hS).elim
      | succ m => rfl
    unfold projectiveAdBoundaryFacetTerm
    refine Eq.trans ?_ (quasiShift_cast d J a
      (((projectiveAdFacet S hS i).obj.left.len:ℤ)-k) ((S.len:ℤ)-k-1)
      (((projectiveAdFacet S hS i).obj.left.len:ℤ)-k') ((S.len:ℤ)-k'-1)
      (by omega) (by omega) (by omega) (by omega) _).symm
    exact congrArg (cast _) (quasiShift_push d J (c.ι.app (projectiveAdFacet S hS i)) a _ _ (by omega)
      (A.pairing (projectiveAdFacet S hS i).obj))
  · exact (map_zero _).symm

variable [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem shiftRelative_exists {X Y : ProjectiveChain (C:=C)} {f : X ⟶ Y} {n : ℤ}
    (p : RelativeSymmetricStructure d f n) (hp : relativeSymmetricNondegenerate d p) (a : ℤ) (ha : Odd a)
    (n' : ℤ) (h : n'=n+2*a) :
    ∃ q : RelativeSymmetricStructure d (evenShiftMap f a) n',
      quasiOfSymmetric d q.boundaryStructure=
        quasiShift d J a (n-1) (n'-1) (by omega) (quasiOfSymmetric d p.boundaryStructure) ∧
      quasiOfRelative d q=quasiShift d J a n n' h (quasiOfRelative d p) ∧
      relativeSymmetricNondegenerate d q := by
  subst h
  obtain ⟨⟨e₁,h₁⟩,e₂,h₂⟩ := hp
  refine ⟨oddShiftRelative d J p a ha,rfl,?_,?_,?_⟩
  · exact Prod.ext rfl (funext fun s => (map_zsmul _ _ _).symm)
  · refine ⟨(HomotopyEquiv.ofIso (oddShiftDualIso d J X (n-1) (n+2*a-1) a (by omega) ha)).trans
      (evenShiftHomotopyEquiv e₁ a),?_⟩
    change (oddShiftDualIso d J X (n-1) (n+2*a-1) a (by omega) ha).hom ≫ evenShiftMap e₁.hom a=_
    rw [h₁]
    exact (oddShiftStructureTo_chainMap d J p.boundaryStructure a ha (by omega)).symm
  · refine ⟨((HomotopyEquiv.ofIso (oddShiftDualIso d J Y n (n+2*a) a rfl ha)).trans
      (evenShiftHomotopyEquiv e₂ a)).trans (HomotopyEquiv.ofIso (evenShiftCofiberIso f a).symm),
      fun i => ?_⟩
    change ((oddShiftDualTransport d J Y n (n+2*a) a rfl i).hom ≫ e₂.hom.f (i-a)) ≫
      (evenShiftCofiberIso f a).inv.f i=_
    rw [h₂]
    have he := congrArg (fun g : homotopyCofiber (evenShiftMap f a) ⟶ homotopyCofiber (evenShiftMap f a) =>
      g.f i) (evenShiftCofiberIso f a).hom_inv_id
    change (evenShiftCofiberIso f a).hom.f i ≫ (evenShiftCofiberIso f a).inv.f i=𝟙 _ at he
    have hc := congrArg (fun g => g ≫ (evenShiftCofiberIso f a).inv.f i)
      (oddShiftRelative_component d J p a ha i)
    rw [Category.assoc,he,Category.comp_id] at hc
    exact hc.symm

theorem shiftAdData_topPoincare {k : ℤ} {S : SemiSimplexCategory} (A : d.ProjectiveAdData k S)
    (hA : projectiveAdTopPoincare d A) (a : ℤ) (ha : Odd a) (k' : ℤ) (h : k'+2*a=k) :
    projectiveAdTopPoincare d (shiftAdData d J A a k' h) := by
  obtain ⟨c,hc,hb,hs,p,h₁,h₂,h₃⟩ := hA
  let F := shiftChainFunctor (C:=C) a
  let c' := shiftBoundaryCocone d J A a k' h c
  have hc' : IsColimit c' := by
    exact (isColimitOfPreserves F hc :)
  have hd : hc'.desc (projectiveAdBoundaryCocone d (shiftAdData d J A a k' h))=
      evenShiftMap (hc.desc (projectiveAdBoundaryCocone d A)) a := by
    refine (hc'.uniq (projectiveAdBoundaryCocone d (shiftAdData d J A a k' h)) _ (fun j => ?_)).symm
    change F.map (c.ι.app j) ≫ F.map (hc.desc (projectiveAdBoundaryCocone d A))=
      F.map ((projectiveAdBoundaryCocone d A).ι.app j)
    rw [← F.map_comp,hc.fac]
  refine ⟨c',hc',evenShiftChain_bounded hb a,?_⟩
  have key (g : c'.pt ⟶ (shiftAdData d J A a k' h).chain.obj (projectiveAdTop S))
      (hg : g=evenShiftMap (hc.desc (projectiveAdBoundaryCocone d A)) a) :
      (∀ i, IsSplitMono (g.f i)) ∧ ∃ q : RelativeSymmetricStructure d g ((S.len:ℤ)-k'),
        quasiOfSymmetric d q.boundaryStructure=
          projectiveAdBoundaryPairing d (shiftAdData d J A a k' h) c' ∧
        quasiOfRelative d q=(shiftAdData d J A a k' h).pairing (projectiveAdTop S) ∧
        relativeSymmetricNondegenerate d q := by
    subst g
    obtain ⟨q,q₁,q₂,q₃⟩ := shiftRelative_exists d J p h₃ a ha ((S.len:ℤ)-k') (by omega)
    refine ⟨fun i => hs (i-a),q,?_,?_,q₃⟩
    · exact q₁.trans ((congrArg _ h₁).trans (eq_of_heq (shiftAdData_boundaryPairing d J A a k' h c)).symm)
    · exact q₂.trans (congrArg (quasiShift d J a ((S.len:ℤ)-k) ((S.len:ℤ)-k') (by omega)) h₂)
  exact key _ hd

theorem shiftAdData_isAd {k : ℤ} {S : SemiSimplexCategory} (A : d.ProjectiveAdData k S) (hA : A.IsAd d)
    (a : ℤ) (ha : Odd a) (k' : ℤ) (h : k'+2*a=k) : (shiftAdData d J A a k' h).IsAd d :=
  ⟨fun E => evenShiftChain_bounded (hA.1 E) a,fun E F f i => hA.2.1 E F f (i-a),
    fun _ e => shiftAdData_topPoincare d J (A.restrict d e) (hA.2.2 _ e) a ha k' h⟩

def shiftAd {k : ℤ} {S : SemiSimplexCategory} (A : d.ProjectiveAd k S) (a : ℤ) (ha : Odd a) (k' : ℤ)
    (h : k'+2*a=k) : d.ProjectiveAd k' S :=
  ⟨shiftAdData d J A.val a k' h,shiftAdData_isAd d J A.val A.property a ha k' h⟩

omit [HasFiniteBiproducts C] in
theorem shiftAdData_cancel {k : ℤ} {S : SemiSimplexCategory} (A : d.ProjectiveAdData k S)
    (a b : ℤ) (hab : a+b=0) (hb : Odd b) (k' : ℤ) (h : k'+2*a=k) (h' : k+2*b=k') :
    shiftAdData d J (shiftAdData d J A a k' h) b k h'=A := by
  refine adData_ext d _ _ ?_ (fun E => quasiShift_cancel d J a b hab hb _ _ _ _ _ (A.pairing E))
  refine CategoryTheory.Functor.ext (fun E => shiftChain_cancel (A.chain.obj E) a b hab) (fun E F f => ?_)
  exact (conj_eqToHom_iff_heq _ _ (shiftChain_cancel (A.chain.obj E) a b hab)
    (shiftChain_cancel (A.chain.obj F) a b hab)).mpr (shiftMap_cancel (A.chain.map f) a b hab)

omit [HasFiniteBiproducts C] in
theorem shiftAdData_zero (z : ProjectiveChain (C:=C)) (a : ℤ) (hza : evenShiftChain z a=z) (k k' : ℤ)
    (h : k'+2*a=k) (S : SemiSimplexCategory)
    (hc : (Functor.const (CategoryTheory.Over S)).obj z ⋙ shiftChainFunctor a=(Functor.const (CategoryTheory.Over S)).obj z) :
    shiftAdData d J (zeroProjectiveAdDataAt d z k S) a k' h=zeroProjectiveAdDataAt d z k' S := by
  refine adData_ext d _ _ hc (fun E => ?_)
  change HEq (quasiShift d J a ((E.left.len:ℤ)-k) ((E.left.len:ℤ)-k') (by omega)
    (0 : QuasiSymmetricStructure d z ((E.left.len:ℤ)-k))) _
  rw [map_zero]
  exact quasiZero_heq d hza _ _ rfl

theorem zeroExtendFunctorAt_comp {I D : Type*} [Category I] [Category D] [Preadditive D] (z : D)
    (hz : IsZero z) (P : ObjectProperty I) (up : ∀ {i j : I}, (i ⟶ j) → P i → P j)
    (F : P.FullSubcategory ⥤ D) (G : D ⥤ D) (hGz : G.obj z=z) (hG : ∀ X Y : D, G.map (0 : X ⟶ Y)=0) :
    zeroExtendFunctorAt z hz P up F ⋙ G=zeroExtendFunctorAt z hz P up (F ⋙ G) := by
  have obj (i : I) : (zeroExtendFunctorAt z hz P up F ⋙ G).obj i=
      (zeroExtendFunctorAt z hz P up (F ⋙ G)).obj i := by
    change G.obj (dite (P i) (fun h => F.obj ⟨i,h⟩) (fun _ => z))=
      dite (P i) (fun h => G.obj (F.obj ⟨i,h⟩)) (fun _ => z)
    by_cases h : P i
    · rw [dite_eq_left h,dite_eq_left h]
    · rw [dite_eq_right h,dite_eq_right h,hGz]
  refine CategoryTheory.Functor.ext obj (fun i j f => ?_)
  change G.map (zeroExtendArrowAt z P up F f)=
    eqToHom (obj i) ≫ zeroExtendArrowAt z P up (F ⋙ G) f ≫ eqToHom (obj j).symm
  by_cases h : P i
  · rw [zeroExtendArrowAt,zeroExtendArrowAt,dite_eq_left h,dite_eq_left h]
    simp only [G.map_comp,eqToHom_map,CategoryTheory.Functor.comp_map,Category.assoc,eqToHom_trans,
      eqToHom_trans_assoc]
  · rw [zeroExtendArrowAt,zeroExtendArrowAt,dite_eq_right h,dite_eq_right h,hG,zero_comp,comp_zero]

theorem coneFaceProperty_up (S : SemiSimplexCategory) {E F : CategoryTheory.Over (coneSimplex S)} (g : E ⟶ F)
    (hE : coneFaceProperty S E) : coneFaceProperty S F := by
  let e := SemiSimplexCategory.homEquiv E.hom
  let f := SemiSimplexCategory.homEquiv F.hom
  let u := SemiSimplexCategory.homEquiv g.left
  have hc : u.trans f=e :=
    (SemiSimplexCategory.homEquiv_comp g.left F.hom).symm.trans
      (congrArg SemiSimplexCategory.homEquiv (CategoryTheory.Over.w g))
  have hlen : E.left.len ≤ F.left.len := by
    have hh := Fintype.card_le_of_injective u u.injective
    simpa using hh
  refine ⟨(hE.1).trans_le hlen,?_⟩
  have he : f (u (Fin.last E.left.len))=Fin.last (S.len+1) :=
    (congrArg (fun x => x (Fin.last E.left.len)) hc).trans hE.2
  have hle : f (u (Fin.last E.left.len)) ≤ f (Fin.last F.left.len) := f.monotone (Fin.le_last _)
  exact le_antisymm (Fin.le_last _) (he ▸ hle)

omit [HasFiniteBiproducts C] in
theorem coneAdDataAt_pairing_face (z : ProjectiveChain (C:=C)) (hz : IsZero z) {k : ℤ}
    {S : SemiSimplexCategory} (B : d.ProjectiveAdData k S) (E : CategoryTheory.Over (coneSimplex S))
    (hE : coneFaceProperty S E) :
    HEq ((coneAdDataAt d z hz B).pairing E) (B.pairing (coneFaceStripObj S ⟨E,hE⟩)) := by
  change HEq (dite _ _ _) _
  rw [dite_eq_left hE]
  exact cast_heq _ _

omit [HasFiniteBiproducts C] in
theorem shiftAdData_cone (z : ProjectiveChain (C:=C)) (hz : IsZero z) (a : ℤ) (hza : evenShiftChain z a=z)
    {k : ℤ} {S : SemiSimplexCategory} (A : d.ProjectiveAdData k S) (k' : ℤ) (h : k'+2*a=k)
    (h₁ : k'+1+2*a=k+1) :
    shiftAdData d J (coneAdDataAt d z hz A) a (k'+1) h₁=coneAdDataAt d z hz (shiftAdData d J A a k' h) := by
  have chain : (coneAdDataAt d z hz A).chain ⋙ shiftChainFunctor a=
      (coneAdDataAt d z hz (shiftAdData d J A a k' h)).chain := by
    unfold coneAdDataAt coneAdChainAt
    exact zeroExtendFunctorAt_comp z hz (coneFaceProperty S) (fun g h => coneFaceProperty_up S g h)
      (coneFaceStripFunctor S ⋙ A.chain) (shiftChainFunctor a) hza (fun _ _ => rfl)
  refine adData_ext d _ _ chain (fun E => ?_)
  have hX := congrArg (fun T => T.obj E) chain
  change HEq (quasiShift d J a ((E.left.len:ℤ)-(k+1)) ((E.left.len:ℤ)-(k'+1)) (by omega)
    ((coneAdDataAt d z hz A).pairing E)) ((coneAdDataAt d z hz (shiftAdData d J A a k' h)).pairing E)
  by_cases hE : coneFaceProperty S E
  · have hh : (coneAdChainAt d z hz A).obj E=A.chain.obj (coneFaceStripObj S ⟨E,hE⟩) := dite_eq_left hE
    have he := congrArg (fun U => U.obj.left.len) (coneFaceSection S ⟨E,hE⟩).property
    change (coneFaceStripObj S ⟨E,hE⟩).left.len+1=E.left.len at he
    refine (quasiShift_heq d J hh a _ _ (((coneFaceStripObj S ⟨E,hE⟩).left.len:ℤ)-k)
      (((coneFaceStripObj S ⟨E,hE⟩).left.len:ℤ)-k') (by omega) (by omega) _ (by omega) _ _
      (coneAdDataAt_pairing_face d z hz A E hE)).trans ?_
    exact (coneAdDataAt_pairing_face d z hz (shiftAdData d J A a k' h) E hE).symm
  · have e₀ : (coneAdDataAt d z hz A).pairing E=0 := dite_eq_right hE
    have e₁ : (coneAdDataAt d z hz (shiftAdData d J A a k' h)).pairing E=0 := dite_eq_right hE
    rw [e₀,e₁,map_zero]
    exact quasiZero_heq d hX _ _ rfl

end Novikov.AdditiveAdjoint

namespace Novikov.RationalStableSemiSimplicialData

universe u

variable (P Q : RationalStableSemiSimplicialData.{u}) (m : ℤ)
    (σ : ∀ k k' : ℤ, k'+m=k → (P.level k ⟶ Q.level k'))

def shiftLevel (k : ℤ) (n : ℕ) (j j' : ℤ) (h : j'=j+m) (e : (n:ℤ)-k=j) :
    (P.shiftedLevelChains k).X j ⟶ Q.rawChains.X j' :=
  ((P.levelChains k).extendXIso (stableLevelEmbedding k) e).hom ≫
    ModuleCat.ofHom (Finsupp.linearCombination ℚ (fun x =>
      Q.rawGenerator (k-m) n j' (by omega) ((σ k (k-m) (by omega)).app (op ⦋n⦌ₛ) x)))

def shiftComponent (j j' : ℤ) (h : j'=j+m) (k : ℤ) : (P.shiftedLevelChains k).X j ⟶ Q.rawChains.X j' :=
  if e : ∃ n : ℕ, (n:ℤ)-k=j then shiftLevel P Q m σ k e.choose j j' h e.choose_spec else 0

theorem shiftComponent_eq (j j' : ℤ) (h : j'=j+m) (k : ℤ) (n : ℕ) (e : (n:ℤ)-k=j) :
    shiftComponent P Q m σ j j' h k=shiftLevel P Q m σ k n j j' h e := by
  have irrel (n₁ n₂ : ℕ) (e₁ : (n₁:ℤ)-k=j) (e₂ : (n₂:ℤ)-k=j) :
      shiftLevel P Q m σ k n₁ j j' h e₁=shiftLevel P Q m σ k n₂ j j' h e₂ := by
    obtain rfl : n₁=n₂ := by omega
    rfl
  have he : ∃ n : ℕ, (n:ℤ)-k=j := ⟨n,e⟩
  rw [shiftComponent,dite_eq_left he]
  exact irrel _ _ _ _

def rawShift (j j' : ℤ) (h : j'=j+m) : P.rawChains.X j ⟶ Q.rawChains.X j' :=
  (isColimitOfHasCoproductOfPreservesColimit (eval (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) j)
    P.shiftedLevelChains).desc
    { pt := Q.rawChains.X j'
      ι := Discrete.natTrans (fun k => shiftComponent P Q m σ j j' h k.as) }

theorem rawShift_generator (k k' : ℤ) (hk : k'+m=k) (n : ℕ) (j j' : ℤ) (h : j'=j+m)
    (e : (n:ℤ)-k=j) (e' : (n:ℤ)-k'=j') (x : (P.level k).obj (op ⦋n⦌ₛ)) :
    rawShift P Q m σ j j' h (P.rawGenerator k n j e x)=
      Q.rawGenerator k' n j' e' ((σ k k' hk).app (op ⦋n⦌ₛ) x) := by
  obtain rfl : k'=k-m := by omega
  have fac : (Sigma.ι P.shiftedLevelChains k).f j ≫ rawShift P Q m σ j j' h=
      shiftComponent P Q m σ j j' h k :=
    (isColimitOfHasCoproductOfPreservesColimit (eval (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) j)
      P.shiftedLevelChains).fac _ ⟨k⟩
  have value := ConcreteCategory.congr_hom (fac.trans (shiftComponent_eq P Q m σ j j' h k n e))
    (((P.levelChains k).extendXIso (stableLevelEmbedding k) e).inv (Finsupp.single x (1:ℚ)))
  refine value.trans ?_
  change (Finsupp.linearCombination ℚ (fun y => Q.rawGenerator (k-m) n j' (by omega)
    ((σ k (k-m) (by omega)).app (op ⦋n⦌ₛ) y)))
      (((P.levelChains k).extendXIso (stableLevelEmbedding k) e).hom
        (((P.levelChains k).extendXIso (stableLevelEmbedding k) e).inv (Finsupp.single x (1:ℚ))))=_
  refine (congrArg _ (Iso.inv_hom_id_apply
    ((P.levelChains k).extendXIso (stableLevelEmbedding k) e) (Finsupp.single x (1:ℚ)))).trans ?_
  exact (Finsupp.linearCombination_single ℚ 1 x).trans (one_smul _ _)

theorem rawShift_d (j l j' l' : ℤ) (h : j'=j+m) (h' : l'=l+m) :
    P.rawChains.d j l ≫ rawShift P Q m σ l l' h'=rawShift P Q m σ j j' h ≫ Q.rawChains.d j' l' := by
  by_cases hr : (ComplexShape.down ℤ).Rel j l
  swap
  · have hr' : ¬ (ComplexShape.down ℤ).Rel j' l' := by
      change ¬ l+1=j at hr
      change ¬ l'+1=j'
      omega
    rw [P.rawChains.shape j l hr,Q.rawChains.shape j' l' hr',zero_comp,comp_zero]
  change l+1=j at hr
  refine P.rawDegree_hom_ext j (fun k n e x => ?_)
  change rawShift P Q m σ l l' h' (P.rawChains.d j l (P.rawGenerator k n j e x))=
    Q.rawChains.d j' l' (rawShift P Q m σ j j' h (P.rawGenerator k n j e x))
  rw [rawShift_generator P Q m σ k (k-m) (by omega) n j j' h e (by omega)]
  cases n with
  | zero =>
    rw [P.rawGenerator_boundary_vertex k j l e x,Q.rawGenerator_boundary_vertex (k-m) j' l' (by omega),
      map_zero]
  | succ n =>
    rw [P.rawGenerator_boundary_succ k n j l e (by omega) x,
      Q.rawGenerator_boundary_succ (k-m) n j' l' (by omega) (by omega),map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_zsmul,rawShift_generator P Q m σ k (k-m) (by omega) n l l' h' (by omega) (by omega)]
    exact congrArg (fun y => (-1:ℤ)^i.val • Q.rawGenerator (k-m) n l' (by omega) y)
      (NatTrans.naturality_apply (σ k (k-m) (by omega)) (semiSimplexFace i).op x)

variable
    (hb : ∀ (k k' : ℤ) (h : k'+m=k) (n : ℕ) (x : (P.level k).obj (op ⦋n⦌ₛ)),
      P.isBase k n x → Q.isBase k' n ((σ k k' h).app (op ⦋n⦌ₛ) x))
    (hs : ∀ (k k' : ℤ) (h : k'+m=k) (n : ℕ) (x : (P.level k).obj (op ⦋n⦌ₛ))
      (y : (P.level (k+1)).obj (op ⦋n+1⦌ₛ)), P.isSuspension k n x y →
      Q.isSuspension k' n ((σ k k' h).app (op ⦋n⦌ₛ) x)
        ((σ (k+1) (k'+1) (by omega)).app (op ⦋n+1⦌ₛ) y))

include hb hs in
theorem rawShift_relations (j j' : ℤ) (h : j'=j+m) (v : P.rawChains.X j) (hv : v ∈ P.relations j) :
    rawShift P Q m σ j j' h v ∈ Q.relations j' := by
  rcases hv with ⟨k,n,x,e,hx,rfl⟩ | ⟨k,n,x,y,e,hxy,rfl⟩
  · exact Or.inl ⟨k-m,n,_,by omega,hb k (k-m) (by omega) n x hx,
      rawShift_generator P Q m σ k (k-m) (by omega) n j j' h e (by omega) x⟩
  · refine Or.inr ⟨k-m,n,_,_,by omega,hs k (k-m) (by omega) n x y hxy,?_⟩
    rw [map_sub,rawShift_generator P Q m σ (k+1) (k-m+1) (by omega) (n+1) j j' h (by omega) (by omega),
      rawShift_generator P Q m σ k (k-m) (by omega) n j j' h e (by omega)]

include hb hs in
theorem rawShift_relationSubmodule (j j' : ℤ) (h : j'=j+m) :
    P.relationSubmodule j ≤ (Q.relationSubmodule j').comap (rawShift P Q m σ j j' h).hom := by
  rw [relationSubmodule,Submodule.span_le]
  rintro v (hv | ⟨y,hy,rfl⟩)
  · exact Submodule.subset_span (Or.inl (rawShift_relations P Q m σ hb hs j j' h v hv))
  · have hd := ConcreteCategory.congr_hom (rawShift_d P Q m σ (j+1) j (j'+1) j' (by omega) h) y
    change rawShift P Q m σ j j' h (P.rawChains.d (j+1) j y) ∈ Q.relationSubmodule j'
    change rawShift P Q m σ j j' h (P.rawChains.d (j+1) j y)=
      Q.rawChains.d (j'+1) j' (rawShift P Q m σ (j+1) (j'+1) (by omega) y) at hd
    rw [hd]
    exact Submodule.subset_span (Or.inr ⟨_,rawShift_relations P Q m σ hb hs (j+1) (j'+1) (by omega) y hy,rfl⟩)

def stableShift (j j' : ℤ) (h : j'=j+m) : P.stableChains.X j ⟶ Q.stableChains.X j' :=
  ModuleCat.ofHom ((P.relationSubmodule j).mapQ (Q.relationSubmodule j') (rawShift P Q m σ j j' h).hom
    (rawShift_relationSubmodule P Q m σ hb hs j j' h))

theorem stableShift_generator (k k' : ℤ) (hk : k'+m=k) (n : ℕ) (j j' : ℤ) (h : j'=j+m)
    (e : (n:ℤ)-k=j) (e' : (n:ℤ)-k'=j') (x : (P.level k).obj (op ⦋n⦌ₛ)) :
    stableShift P Q m σ hb hs j j' h (P.stableGenerator k n j e x)=
      Q.stableGenerator k' n j' e' ((σ k k' hk).app (op ⦋n⦌ₛ) x) :=
  congrArg (Q.relationSubmodule j').mkQ (rawShift_generator P Q m σ k k' hk n j j' h e e' x)

theorem stableShift_d (j l j' l' : ℤ) (h : j'=j+m) (h' : l'=l+m) :
    P.stableChains.d j l ≫ stableShift P Q m σ hb hs l l' h'=
      stableShift P Q m σ hb hs j j' h ≫ Q.stableChains.d j' l' := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (P.relationSubmodule j).mkQ_surjective z
  change (Q.relationSubmodule l').mkQ (rawShift P Q m σ l l' h' (P.rawChains.d j l x))=
    (Q.relationSubmodule l').mkQ (Q.rawChains.d j' l' (rawShift P Q m σ j j' h x))
  exact congrArg (Q.relationSubmodule l').mkQ
    (ConcreteCategory.congr_hom (rawShift_d P Q m σ j l j' l' h h') x)

theorem stableShift_natural (P' Q' : RationalStableSemiSimplicialData.{u})
    (σ' : ∀ k k' : ℤ, k'+m=k → (P'.level k ⟶ Q'.level k'))
    (hb' : ∀ (k k' : ℤ) (h : k'+m=k) (n : ℕ) (x : (P'.level k).obj (op ⦋n⦌ₛ)),
      P'.isBase k n x → Q'.isBase k' n ((σ' k k' h).app (op ⦋n⦌ₛ) x))
    (hs' : ∀ (k k' : ℤ) (h : k'+m=k) (n : ℕ) (x : (P'.level k).obj (op ⦋n⦌ₛ))
      (y : (P'.level (k+1)).obj (op ⦋n+1⦌ₛ)), P'.isSuspension k n x y →
      Q'.isSuspension k' n ((σ' k k' h).app (op ⦋n⦌ₛ) x)
        ((σ' (k+1) (k'+1) (by omega)).app (op ⦋n+1⦌ₛ) y))
    (L : P.stableChains ⟶ P'.stableChains) (G : Q.stableChains ⟶ Q'.stableChains)
    (f : ∀ (k : ℤ) (n : ℕ), (P.level k).obj (op ⦋n⦌ₛ) → (P'.level k).obj (op ⦋n⦌ₛ))
    (g : ∀ (k : ℤ) (n : ℕ), (Q.level k).obj (op ⦋n⦌ₛ) → (Q'.level k).obj (op ⦋n⦌ₛ))
    (hL : ∀ (k : ℤ) (n : ℕ) (j : ℤ) (e : (n:ℤ)-k=j) (x : (P.level k).obj (op ⦋n⦌ₛ)),
      L.f j (P.stableGenerator k n j e x)=P'.stableGenerator k n j e (f k n x))
    (hG : ∀ (k : ℤ) (n : ℕ) (j : ℤ) (e : (n:ℤ)-k=j) (x : (Q.level k).obj (op ⦋n⦌ₛ)),
      G.f j (Q.stableGenerator k n j e x)=Q'.stableGenerator k n j e (g k n x))
    (comm : ∀ (k k' : ℤ) (h : k'+m=k) (n : ℕ) (x : (P.level k).obj (op ⦋n⦌ₛ)),
      g k' n ((σ k k' h).app (op ⦋n⦌ₛ) x)=(σ' k k' h).app (op ⦋n⦌ₛ) (f k n x))
    (j j' : ℤ) (h : j'=j+m) :
    stableShift P Q m σ hb hs j j' h ≫ G.f j'=L.f j ≫ stableShift P' Q' m σ' hb' hs' j j' h := by
  refine P.stableDegree_hom_ext j (fun k n e x => ?_)
  change G.f j' (stableShift P Q m σ hb hs j j' h (P.stableGenerator k n j e x))=
    stableShift P' Q' m σ' hb' hs' j j' h (L.f j (P.stableGenerator k n j e x))
  rw [stableShift_generator P Q m σ hb hs k (k-m) (by omega) n j j' h e (by omega),hG,hL,
    stableShift_generator P' Q' m σ' hb' hs' k (k-m) (by omega) n j j' h e (by omega)]
  exact congrArg (Q'.stableGenerator (k-m) n j' (by omega)) (comm k (k-m) (by omega) n x)

end Novikov.RationalStableSemiSimplicialData

namespace Novikov.Banach

open AdditiveAdjoint RationalStableSemiSimplicialData

variable (R : Type) [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]

abbrev ringData := canonicalProjectiveStableData (singleObjAdjointData R)

def ringShiftLevel (a : ℤ) (ha : Odd a) (k k' : ℤ) (h : k'+2*a=k) :
    (ringData R).level k ⟶ (ringData R).level k' where
  app _ := TypeCat.ofHom (fun A => shiftAd (singleObjAdjointData R).matrixAdjointData
    (complexRingProjectiveImaginary R) A a ha k' h)
  naturality _ _ _ := rfl

theorem ringShiftLevel_base (a : ℤ) (ha : Odd a) (k k' : ℤ) (h : k'+2*a=k) (n : ℕ)
    (A : ((ringData R).level k).obj (op ⦋n⦌ₛ)) (hA : (ringData R).isBase k n A) :
    (ringData R).isBase k' n ((ringShiftLevel R a ha k k' h).app (op ⦋n⦌ₛ) A) := by
  change shiftAdData (singleObjAdjointData R).matrixAdjointData (complexRingProjectiveImaginary R) A.val a k' h=
    zeroProjectiveAdDataAt (singleObjAdjointData R).matrixAdjointData
      (canonicalZeroProjectiveChain (SingleObj R)) k' ⦋n⦌ₛ
  change A.val=zeroProjectiveAdDataAt (singleObjAdjointData R).matrixAdjointData
    (canonicalZeroProjectiveChain (SingleObj R)) k ⦋n⦌ₛ at hA
  rw [hA]
  exact shiftAdData_zero _ _ (canonicalZeroProjectiveChain (SingleObj R)) a rfl k k' h _ rfl

theorem ringShiftLevel_suspension (a : ℤ) (ha : Odd a) (k k' : ℤ) (h : k'+2*a=k) (n : ℕ)
    (A : ((ringData R).level k).obj (op ⦋n⦌ₛ)) (B : ((ringData R).level (k+1)).obj (op ⦋n+1⦌ₛ))
    (hAB : (ringData R).isSuspension k n A B) :
    (ringData R).isSuspension k' n ((ringShiftLevel R a ha k k' h).app (op ⦋n⦌ₛ) A)
      ((ringShiftLevel R a ha (k+1) (k'+1) (by omega)).app (op ⦋n+1⦌ₛ) B) := by
  have hz : IsZero (canonicalZeroProjectiveChain (SingleObj R)) :=
    canonicalZeroProjectiveChain_isZero (SingleObj R)
  change shiftAdData (singleObjAdjointData R).matrixAdjointData (complexRingProjectiveImaginary R) B.val a (k'+1)
      (by omega)=coneAdDataAt (singleObjAdjointData R).matrixAdjointData
    (canonicalZeroProjectiveChain (SingleObj R)) hz
    (shiftAdData (singleObjAdjointData R).matrixAdjointData (complexRingProjectiveImaginary R) A.val a k' h)
  change B.val=coneAdDataAt (singleObjAdjointData R).matrixAdjointData
    (canonicalZeroProjectiveChain (SingleObj R)) hz A.val at hAB
  rw [hAB]
  exact shiftAdData_cone _ _ (canonicalZeroProjectiveChain (SingleObj R)) hz a rfl A.val k' h (by omega)

def ringShift (a : ℤ) (ha : Odd a) (j j' : ℤ) (h : j'=j+2*a) :
    (stableRingChains R).X j ⟶ (stableRingChains R).X j' :=
  stableShift (ringData R) (ringData R) (2*a) (ringShiftLevel R a ha)
    (ringShiftLevel_base R a ha) (ringShiftLevel_suspension R a ha) j j' h

theorem ringShift_d (a : ℤ) (ha : Odd a) (j l j' l' : ℤ) (h : j'=j+2*a) (h' : l'=l+2*a) :
    (stableRingChains R).d j l ≫ ringShift R a ha l l' h'=
      ringShift R a ha j j' h ≫ (stableRingChains R).d j' l' :=
  stableShift_d (ringData R) (ringData R) (2*a) (ringShiftLevel R a ha)
    (ringShiftLevel_base R a ha) (ringShiftLevel_suspension R a ha) j l j' l' h h'

theorem ringShift_cancel (a b : ℤ) (hab : a+b=0) (ha : Odd a) (hb : Odd b) (j j' : ℤ) (h : j'=j+2*a)
    (h' : j=j'+2*b) : ringShift R a ha j j' h ≫ ringShift R b hb j' j h'=𝟙 _ := by
  refine (ringData R).stableDegree_hom_ext j (fun k n e x => ?_)
  change ringShift R b hb j' j h' (ringShift R a ha j j' h ((ringData R).stableGenerator k n j e x))=
    (ringData R).stableGenerator k n j e x
  have first : ringShift R a ha j j' h ((ringData R).stableGenerator k n j e x)=
      (ringData R).stableGenerator (k-2*a) n j' (by omega)
        ((ringShiftLevel R a ha k (k-2*a) (by omega)).app (op ⦋n⦌ₛ) x) :=
    stableShift_generator _ _ _ _ _ _ k (k-2*a) (by omega) n j j' h e (by omega) x
  rw [first]
  refine (stableShift_generator _ _ _ _ _ _ (k-2*a) k (by omega) n j' j h' (by omega) e _).trans ?_
  exact congrArg ((ringData R).stableGenerator k n j e)
    (Subtype.ext (shiftAdData_cancel _ _ x.val a b hab hb (k-2*a) (by omega) (by omega)))

section Natural

variable {R} {S : Type} [Ring S] [Algebra ℂ S] [StarRing S] [StarModule ℂ S] (f : R →⋆ₐ[ℂ] S)

theorem mapShiftData {k : ℤ} {T : SemiSimplexCategory}
    (A : (singleObjAdjointData R).matrixAdjointData.ProjectiveAdData k T) (a k' : ℤ) (h : k'+2*a=k) :
    mapProjectiveAdData (ringFunctor f.toRingHom) (singleObjAdjointData R) (singleObjAdjointData S)
        (ringCompatible f.toRingHom (map_star f))
        (shiftAdData (singleObjAdjointData R).matrixAdjointData (complexRingProjectiveImaginary R) A a k' h)=
      shiftAdData (singleObjAdjointData S).matrixAdjointData (complexRingProjectiveImaginary S)
        (mapProjectiveAdData (ringFunctor f.toRingHom) (singleObjAdjointData R) (singleObjAdjointData S)
          (ringCompatible f.toRingHom (map_star f)) A) a k' h := by
  refine adData_ext _ _ _ rfl (fun E => heq_of_eq ?_)
  have pair (X : ProjectiveChain (C:=Mat_ (SingleObj R))) (r r' : ℤ) (e : r'=r+2*a)
      (p : (singleObjAdjointData R).matrixAdjointData.GradedPairing X r)
      (t : GradingIndex r') :
      mapProjectivePairing (ringFunctor f.toRingHom) (singleObjAdjointData R) (singleObjAdjointData S)
          (ringCompatible f.toRingHom (map_star f))
          (oddShiftPairingTo (singleObjAdjointData R).matrixAdjointData (complexRingProjectiveImaginary R)
            X r r' a e p t)=
        orientationSign (t.val.2-a) • (complexRingProjectiveImaginary S).mulI _ _
          (mapProjectivePairing (ringFunctor f.toRingHom) (singleObjAdjointData R) (singleObjAdjointData S)
            (ringCompatible f.toRingHom (map_star f))
            (p ⟨(t.val.1-a,t.val.2-a),by have ht:=t.property; dsimp at ht ⊢; omega⟩)) := by
    rw [oddShiftPairingTo_apply]
    refine (map_zsmul (mapProjectivePairingHom (ringFunctor f.toRingHom) (singleObjAdjointData R)
      (singleObjAdjointData S) (ringCompatible f.toRingHom (map_star f)) _ _) _ _).trans ?_
    exact congrArg (orientationSign (t.val.2-a) • ·) (complexRingImaginary_mapPairing f _)
  refine Prod.ext (funext fun t => ?_) (funext fun s => funext fun t => ?_)
  · exact pair _ _ _ _ _ t
  · exact pair _ _ _ (by omega) _ t

def mapStage (k : ℤ) (n : ℕ) (x : stageAd (singleObjAdjointData R) k n) :
    stageAd (singleObjAdjointData S) k n :=
  ⟨mapProjectiveAdData (ringFunctor f.toRingHom) (singleObjAdjointData R) (singleObjAdjointData S)
      (ringCompatible f.toRingHom (map_star f)) x.val,
    strictProjectiveAdTransport (ringFunctor f.toRingHom) _ _ (ringCompatible f.toRingHom (map_star f)) x⟩

omit [StarModule ℂ R] [StarModule ℂ S] in
theorem mapStage_generator (k : ℤ) (n : ℕ) (j : ℤ) (e : (n:ℤ)-k=j)
    (x : stageAd (singleObjAdjointData R) k n) :
    (stableRingChainMap f.toRingHom (map_star f)).f j ((ringData R).stableGenerator k n j e x)=
      (ringData S).stableGenerator k n j e (mapStage f k n x) :=
  ringMap_generator f.toRingHom (map_star f) k n j e x (mapStage f k n x) rfl

theorem ringShift_natural (a : ℤ) (ha : Odd a) (j j' : ℤ) (h : j'=j+2*a) :
    ringShift R a ha j j' h ≫ (stableRingChainMap f.toRingHom (map_star f)).f j'=
      (stableRingChainMap f.toRingHom (map_star f)).f j ≫ ringShift S a ha j j' h :=
  stableShift_natural (ringData R) (ringData R) (2*a) (ringShiftLevel R a ha)
    (ringShiftLevel_base R a ha) (ringShiftLevel_suspension R a ha) (ringData S) (ringData S)
    (ringShiftLevel S a ha) (ringShiftLevel_base S a ha) (ringShiftLevel_suspension S a ha)
    (stableRingChainMap f.toRingHom (map_star f)) (stableRingChainMap f.toRingHom (map_star f))
    (mapStage f) (mapStage f) (mapStage_generator f) (mapStage_generator f)
    (fun _ k' h _ x => Subtype.ext (mapShiftData f x.val a k' h)) j j' h

end Natural

section Reduced

universe u

theorem homologyMap_zero_of_cycles {K L : ChainComplex (ModuleCat.{u} ℚ) ℤ} (f : K ⟶ L) (n : ℤ)
    (h : ∀ x : K.X n, K.d n (n-1) x=0 → ∃ v : L.X (n+1), L.d (n+1) n v=f.f n x) :
    homologyMap f n=0 := by
  apply (cancel_epi (K.homologyπ n)).mp
  rw [homologyπ_naturality,comp_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change L.homologyπ n (cyclesMap f n c)=0
  have hx : K.d n (n-1) (K.iCycles n c)=0 := ConcreteCategory.congr_hom (K.iCycles_d n (n-1)) c
  obtain ⟨v,hv⟩ := h _ hx
  have he : cyclesMap f n c=L.toCycles (n+1) n v := by
    apply (ModuleCat.mono_iff_injective (L.iCycles n)).mp inferInstance
    exact (ConcreteCategory.congr_hom (cyclesMap_i f n) c).trans
      (hv.symm.trans (ConcreteCategory.congr_hom (L.toCycles_i (n+1) n) v).symm)
  rw [he]
  exact ConcreteCategory.congr_hom (L.toCycles_comp_homologyπ (n+1) n) v

theorem boundary_of_homologyMap_zero {K L : ChainComplex (ModuleCat.{u} ℚ) ℤ} (f : K ⟶ L) (n : ℤ)
    (h : homologyMap f n=0) {T : ModuleCat.{u} ℚ} (w : T ⟶ K.X n) (hw : w ≫ K.d n (n-1)=0) (t : T) :
    ∃ v : L.X (n+1), L.d (n+1) n v=(w ≫ f.f n) t := by
  have cycle : (w ≫ f.f n) ≫ L.d n (n-1)=0 := by
    rw [Category.assoc,f.comm,← Category.assoc,hw,zero_comp]
  refine homology_boundary L n (w ≫ f.f n) cycle ?_ t
  have he : L.liftCycles (w ≫ f.f n) (n-1) ((ComplexShape.down ℤ).next_eq' (previousChainDegree n)) cycle=
      K.liftCycles w (n-1) ((ComplexShape.down ℤ).next_eq' (previousChainDegree n)) hw ≫ cyclesMap f n :=
    (liftCycles_comp_cyclesMap _ _ _ _ _).symm
  rw [he,Category.assoc,← homologyπ_naturality,h,comp_zero,comp_zero]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem shiftedCofiberCycle {A B : ChainComplex (ModuleCat.{u} ℚ) ℤ} (i : A ⟶ B) {T : ModuleCat.{u} ℚ}
    (n₁ n₂ m₁ : ℤ) (r : (ComplexShape.down ℤ).Rel m₁ (m₁-1)) (s : (ComplexShape.down ℤ).Rel (m₁-1) (m₁-1-1))
    (α : T ⟶ A.X n₁) (β : T ⟶ B.X n₂)
    (φ : A.X n₁ ⟶ A.X (m₁-1)) (ψ : B.X n₂ ⟶ B.X m₁)
    (α' : T ⟶ A.X (n₁-1)) (β' : T ⟶ B.X (n₂-1))
    (φ' : A.X (n₁-1) ⟶ A.X (m₁-1-1)) (ψ' : B.X (n₂-1) ⟶ B.X (m₁-1))
    (hα : α ≫ φ ≫ A.d (m₁-1) (m₁-1-1)=α' ≫ φ') (hα' : α'=0)
    (hi : α ≫ φ ≫ i.f (m₁-1)=β' ≫ ψ') (j : T ⟶ B.X (n₂-1)) (hβ : β ≫ ψ ≫ B.d m₁ (m₁-1)=j ≫ ψ')
    (sum : β'+j=0) :
    ((α ≫ φ) ≫ homotopyCofiber.inlX i (m₁-1) m₁ r+(β ≫ ψ) ≫ homotopyCofiber.inrX i m₁) ≫
      (homotopyCofiber i).d m₁ (m₁-1)=0 := by
  have h₁ : (α ≫ φ) ≫ A.d (m₁-1) (m₁-1-1)=0 := by
    rw [Category.assoc,hα,hα',zero_comp]
  have h₂ : (α ≫ φ) ≫ i.f (m₁-1)+(β ≫ ψ) ≫ B.d m₁ (m₁-1)=0 := by
    rw [Category.assoc,Category.assoc,hi,hβ,← add_comp,sum,zero_comp]
  simp only [homotopyCofiber_d]
  rw [add_comp,Category.assoc (α ≫ φ),Category.assoc (β ≫ ψ),
    homotopyCofiber.inlX_d i m₁ (m₁-1) (m₁-1-1) r s,homotopyCofiber.inrX_d,comp_add,comp_neg,
    ← Category.assoc (α ≫ φ) (A.d _ _),h₁,zero_comp,neg_zero,zero_add,← Category.assoc (α ≫ φ),
    ← Category.assoc (β ≫ ψ),← add_comp,h₂,zero_comp]

theorem cofiberCycle_components {A B : ChainComplex (ModuleCat.{u} ℚ) ℤ} (i : A ⟶ B) {T : ModuleCat.{u} ℚ}
    (n : ℤ) (r : (ComplexShape.down ℤ).Rel n (n-1)) (s : (ComplexShape.down ℤ).Rel (n-1) (n-1-1))
    (w : T ⟶ (homotopyCofiber i).X n) (hw : w ≫ (homotopyCofiber i).d n (n-1)=0) :
    (w ≫ homotopyCofiber.fstX i n (n-1) r) ≫ A.d (n-1) (n-1-1)=0 ∧
      (w ≫ homotopyCofiber.fstX i n (n-1) r) ≫ i.f (n-1)+
        (w ≫ homotopyCofiber.sndX i n) ≫ B.d n (n-1)=0 := by
  constructor
  · have h := congrArg (fun g => w ≫ g) (homotopyCofiber.d_fstX i n (n-1) (n-1-1) r s)
    change w ≫ (homotopyCofiber i).d n (n-1) ≫ homotopyCofiber.fstX i (n-1) (n-1-1) s=
      w ≫ (-(homotopyCofiber.fstX i n (n-1) r ≫ A.d (n-1) (n-1-1))) at h
    rw [← Category.assoc,hw,zero_comp,comp_neg,← Category.assoc] at h
    exact neg_eq_zero.mp h.symm
  · have h := congrArg (fun g => w ≫ g) (homotopyCofiber.d_sndX i n (n-1) r)
    change w ≫ (homotopyCofiber i).d n (n-1) ≫ homotopyCofiber.sndX i (n-1)=
      w ≫ (homotopyCofiber.fstX i n (n-1) r ≫ i.f (n-1)+homotopyCofiber.sndX i n ≫ B.d n (n-1)) at h
    rw [← Category.assoc,hw,zero_comp,comp_add,← Category.assoc,← Category.assoc] at h
    exact h.symm

theorem extensionCofiberMap_components {A B K : ChainComplex (ModuleCat.{u} ℚ) ℤ} (i : A ⟶ B) (q : B ⟶ K)
    (hiq : i ≫ q=0) (j l : ℤ) (hjl : (ComplexShape.down ℤ).Rel j l) :
    (extensionChainCofiberMap i q hiq).f j=homotopyCofiber.sndX i j ≫ q.f j := by
  apply homotopyCofiber.ext_from_X i l j hjl
  · rw [extensionChainCofiberMap_inlX,homotopyCofiber.inlX_sndX_assoc,zero_comp]
  · rw [homotopyCofiber.inrX_sndX_assoc]
    exact congrArg (fun g => g.f j) (extensionChainCofiberMap_inr i q hiq)

theorem shiftedCofiber_image {A B K : ChainComplex (ModuleCat.{u} ℚ) ℤ} (i : A ⟶ B) (q : B ⟶ K)
    (hiq : i ≫ q=0) {T : ModuleCat.{u} ℚ} (m : ℤ) (r : (ComplexShape.down ℤ).Rel m (m-1))
    (a : T ⟶ A.X (m-1)) (b : T ⟶ B.X m) :
    (a ≫ homotopyCofiber.inlX i (m-1) m r+b ≫ homotopyCofiber.inrX i m) ≫
      (extensionChainCofiberMap i q hiq).f m=b ≫ q.f m := by
  have h : homotopyCofiber.inrX i m ≫ (extensionChainCofiberMap i q hiq).f m=q.f m :=
    congrArg (fun g => g.f m) (extensionChainCofiberMap_inr i q hiq)
  rw [add_comp,Category.assoc,Category.assoc,extensionChainCofiberMap_inlX,comp_zero,zero_add,h]

theorem cofiber_homology_transfer {A B K : ChainComplex (ModuleCat.{u} ℚ) ℤ} (i : A ⟶ B) (q : B ⟶ K)
    (hiq : i ≫ q=0) (n m : ℤ)
    (φA : ∀ j j' : ℤ, j'=j+m → (A.X j ⟶ A.X j'))
    (φB : ∀ j j' : ℤ, j'=j+m → (B.X j ⟶ B.X j'))
    (φK : ∀ j j' : ℤ, j'=j+m → (K.X j ⟶ K.X j'))
    (ψ : ∀ j j' : ℤ, j'+m=j → (K.X j ⟶ K.X j'))
    (dA : ∀ (j l j' l' : ℤ) (h : j'=j+m) (h' : l'=l+m), A.d j l ≫ φA l l' h'=φA j j' h ≫ A.d j' l')
    (dB : ∀ (j l j' l' : ℤ) (h : j'=j+m) (h' : l'=l+m), B.d j l ≫ φB l l' h'=φB j j' h ≫ B.d j' l')
    (iφ : ∀ (j j' : ℤ) (h : j'=j+m), φA j j' h ≫ i.f j'=i.f j ≫ φB j j' h)
    (qφ : ∀ (j j' : ℤ) (h : j'=j+m), φB j j' h ≫ q.f j'=q.f j ≫ φK j j' h)
    (dψ : ∀ (j l j' l' : ℤ) (h : j'+m=j) (h' : l'+m=l), K.d j l ≫ ψ l l' h'=ψ j j' h ≫ K.d j' l')
    (cancel : ∀ (j j' : ℤ) (h : j'=j+m), φK j j' h ≫ ψ j' j h.symm=𝟙 _)
    (zero : homologyMap (extensionChainCofiberMap i q hiq) (n+m)=0) :
    homologyMap (extensionChainCofiberMap i q hiq) n=0 := by
  have r₁ : (ComplexShape.down ℤ).Rel n (n-1) := by change n-1+1=n; omega
  have r₂ : (ComplexShape.down ℤ).Rel (n+m) (n+m-1) := by change n+m-1+1=n+m; omega
  have r₃ : (ComplexShape.down ℤ).Rel (n-1) (n-1-1) := by change n-1-1+1=n-1; omega
  have r₄ : (ComplexShape.down ℤ).Rel (n+m-1) (n+m-1-1) := by change n+m-1-1+1=n+m-1; omega
  refine homologyMap_zero_of_cycles _ _ (fun x hx => ?_)
  obtain ⟨w,hw,hwx⟩ : ∃ w : ModuleCat.of ℚ (LinearMap.ker ((homotopyCofiber i).d n (n-1)).hom) ⟶
      (homotopyCofiber i).X n, w ≫ (homotopyCofiber i).d n (n-1)=0 ∧ w ⟨x,hx⟩=x := by
    refine ⟨ModuleCat.ofHom (LinearMap.ker ((homotopyCofiber i).d n (n-1)).hom).subtype,?_,rfl⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    exact y.property
  obtain ⟨hα,hβ⟩ := cofiberCycle_components i n r₁ r₃ w hw
  obtain ⟨α,hαd⟩ : ∃ α, α=w ≫ homotopyCofiber.fstX i n (n-1) r₁ := ⟨_,rfl⟩
  obtain ⟨β,hβd⟩ : ∃ β, β=w ≫ homotopyCofiber.sndX i n := ⟨_,rfl⟩
  rw [← hαd] at hα hβ
  rw [← hβd] at hβ
  let a := α ≫ φA (n-1) (n+m-1) (by omega)
  let b := β ≫ φB n (n+m) rfl
  have hΦ : (a ≫ homotopyCofiber.inlX i (n+m-1) (n+m) r₂+b ≫ homotopyCofiber.inrX i (n+m)) ≫
      (homotopyCofiber i).d (n+m) (n+m-1)=0 :=
    shiftedCofiberCycle i (n-1) n (n+m) r₂ r₄ α β (φA (n-1) (n+m-1) (by omega)) (φB n (n+m) rfl)
      (α ≫ A.d (n-1) (n-1-1)) (α ≫ i.f (n-1)) (φA (n-1-1) (n+m-1-1) (by omega))
      (φB (n-1) (n+m-1) (by omega))
      (by rw [← dA (n-1) (n-1-1) (n+m-1) (n+m-1-1) (by omega) (by omega),Category.assoc]) hα
      (by rw [iφ (n-1) (n+m-1) (by omega),Category.assoc]) (β ≫ B.d n (n-1))
      (by rw [← dB n (n-1) (n+m) (n+m-1) rfl (by omega),Category.assoc]) hβ
  have image : (a ≫ homotopyCofiber.inlX i (n+m-1) (n+m) r₂+b ≫ homotopyCofiber.inrX i (n+m)) ≫
      (extensionChainCofiberMap i q hiq).f (n+m)=
      (w ≫ (extensionChainCofiberMap i q hiq).f n) ≫ φK n (n+m) rfl := by
    have h : w ≫ (extensionChainCofiberMap i q hiq).f n=β ≫ q.f n := by
      rw [extensionCofiberMap_components i q hiq n (n-1) r₁,hβd,Category.assoc]
    rw [shiftedCofiber_image,h]
    change (β ≫ φB n (n+m) rfl) ≫ q.f (n+m)=(β ≫ q.f n) ≫ φK n (n+m) rfl
    rw [Category.assoc,qφ,Category.assoc]
  obtain ⟨v,hv⟩ := boundary_of_homologyMap_zero _ _ zero _ hΦ ⟨x,hx⟩
  refine ⟨ψ (n+m+1) (n+1) (by omega) v,?_⟩
  have back := ConcreteCategory.congr_hom (dψ (n+m+1) (n+m) (n+1) n (by omega) rfl) v
  have h₁ : K.d (n+1) n (ψ (n+m+1) (n+1) (by omega) v)=ψ (n+m) n rfl (K.d (n+m+1) (n+m) v) :=
    back.symm
  have h₂ : ((a ≫ homotopyCofiber.inlX i (n+m-1) (n+m) r₂+b ≫ homotopyCofiber.inrX i (n+m)) ≫
      (extensionChainCofiberMap i q hiq).f (n+m)) ≫ ψ (n+m) n rfl=
      w ≫ (extensionChainCofiberMap i q hiq).f n := by
    rw [image,Category.assoc,cancel,Category.comp_id]
  have h₃ := ConcreteCategory.congr_hom h₂ (⟨x,hx⟩ : LinearMap.ker ((homotopyCofiber i).d n (n-1)).hom)
  exact h₁.trans ((congrArg (ψ (n+m) n rfl) hv).trans
    (h₃.trans (congrArg ((extensionChainCofiberMap i q hiq).f n) hwx)))

def kernelShift {X Y : ChainComplex (ModuleCat.{u} ℚ) ℤ} (a : X ⟶ Y) (j j' : ℤ)
    (φX : X.X j ⟶ X.X j') (φY : Y.X j ⟶ Y.X j') (h : φX ≫ a.f j'=a.f j ≫ φY) :
    (kernel a).X j ⟶ (kernel a).X j' :=
  (KernelFork.IsLimit.lift' (KernelFork.mapIsLimit _ (kernelIsKernel a)
      (eval (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) j')) ((kernel.ι a).f j ≫ φX) (by
    change ((kernel.ι a).f j ≫ φX) ≫ a.f j'=0
    rw [Category.assoc,h,← Category.assoc,← comp_f,kernel.condition,zero_f,zero_comp])).val

theorem kernelShift_ι {X Y : ChainComplex (ModuleCat.{u} ℚ) ℤ} (a : X ⟶ Y) (j j' : ℤ)
    (φX : X.X j ⟶ X.X j') (φY : Y.X j ⟶ Y.X j') (h : φX ≫ a.f j'=a.f j ≫ φY) :
    kernelShift a j j' φX φY h ≫ (kernel.ι a).f j'=(kernel.ι a).f j ≫ φX :=
  (KernelFork.IsLimit.lift' (KernelFork.mapIsLimit _ (kernelIsKernel a)
      (eval (ModuleCat.{u} ℚ) (ComplexShape.down ℤ) j')) ((kernel.ι a).f j ≫ φX) _).property

theorem kernelι_f_cancel {X Y : ChainComplex (ModuleCat.{u} ℚ) ℤ} (a : X ⟶ Y) (j : ℤ) {T : ModuleCat.{u} ℚ}
    (g h : T ⟶ (kernel a).X j) (e : g ≫ (kernel.ι a).f j=h ≫ (kernel.ι a).f j) : g=h :=
  (cancel_mono ((kernel.ι a).f j)).mp e

end Reduced

section Final

open LTheory

variable (A : Type) [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

theorem ringShift_augmentation (a : ℤ) (ha : Odd a) (j j' : ℤ) (h : j'=j+2*a) :
    ringShift (Unitization ℂ A) a ha j j' h ≫ (stableAugmentation A).f j'=
      (stableAugmentation A).f j ≫ ringShift ℂ a ha j j' h :=
  ringShift_natural (projectiveComplexAugmentation A) a ha j j' h

def reducedShift (a : ℤ) (ha : Odd a) (j j' : ℤ) (h : j'=j+2*a) :
    (stableReducedRingChains A).X j ⟶ (stableReducedRingChains A).X j' :=
  kernelShift (stableAugmentation A) j j' (ringShift (Unitization ℂ A) a ha j j' h)
    (ringShift ℂ a ha j j' h) (ringShift_augmentation A a ha j j' h)

theorem reducedShift_ι (a : ℤ) (ha : Odd a) (j j' : ℤ) (h : j'=j+2*a) :
    reducedShift A a ha j j' h ≫ (kernel.ι (stableAugmentation A)).f j'=
      (kernel.ι (stableAugmentation A)).f j ≫ ringShift (Unitization ℂ A) a ha j j' h :=
  kernelShift_ι _ _ _ _ _ _

theorem reducedShift_d (a : ℤ) (ha : Odd a) (j l j' l' : ℤ) (h : j'=j+2*a) (h' : l'=l+2*a) :
    (stableReducedRingChains A).d j l ≫ reducedShift A a ha l l' h'=
      reducedShift A a ha j j' h ≫ (stableReducedRingChains A).d j' l' := by
  refine kernelι_f_cancel (stableAugmentation A) l' _ _ ?_
  rw [Category.assoc,reducedShift_ι,Category.assoc,← (kernel.ι (stableAugmentation A)).comm j' l',
    ← Category.assoc (reducedShift A a ha j j' h),reducedShift_ι,Category.assoc,
    ← (ringShift_d (Unitization ℂ A) a ha j l j' l' h h'),← Category.assoc,
    ← (kernel.ι (stableAugmentation A)).comm j l,Category.assoc]

theorem reducedShift_cancel (a b : ℤ) (hab : a+b=0) (ha : Odd a) (hb : Odd b) (j j' : ℤ) (h : j'=j+2*a)
    (h' : j=j'+2*b) : reducedShift A a ha j j' h ≫ reducedShift A b hb j' j h'=𝟙 _ := by
  refine kernelι_f_cancel (stableAugmentation A) j _ _ ?_
  rw [Category.assoc,reducedShift_ι,← Category.assoc,reducedShift_ι,Category.assoc,
    ringShift_cancel _ a b hab ha hb j j' h h',Category.comp_id,Category.id_comp]

variable {B : Type} [NonUnitalRing B] [StarRing B] [Module ℂ B] [StarModule ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]

theorem reducedShift_natural (f : A →⋆ₙₐ[ℂ] B) (a : ℤ) (ha : Odd a) (j j' : ℤ) (h : j'=j+2*a) :
    reducedShift A a ha j j' h ≫ (stableReducedRingMap f).f j'=
      (stableReducedRingMap f).f j ≫ reducedShift B a ha j j' h := by
  have ι (l : ℤ) : (stableReducedRingMap f).f l ≫ (kernel.ι (stableAugmentation B)).f l=
      (kernel.ι (stableAugmentation A)).f l ≫ (stableUnitizationMap f).f l :=
    congrArg (fun g => g.f l) (reducedStableChainMap_ι (stableAugmentation A) (stableAugmentation B)
      (stableUnitizationMap f) (stableUnitizationMap_augmentation f))
  have natural : ringShift (Unitization ℂ A) a ha j j' h ≫ (stableUnitizationMap f).f j'=
      (stableUnitizationMap f).f j ≫ ringShift (Unitization ℂ B) a ha j j' h :=
    ringShift_natural (Unitization.starMap f) a ha j j' h
  refine kernelι_f_cancel (stableAugmentation B) j' _ _ ?_
  rw [Category.assoc,ι,← Category.assoc,reducedShift_ι,Category.assoc,natural,Category.assoc,
    reducedShift_ι,← Category.assoc,← Category.assoc,ι]

theorem cofiberMap_shift_zero (f : A →⋆ₙₐ[ℂ] B) (a : ℤ) (ha : Odd a) (n : ℤ)
    (zero : homologyMap (stableBanachExtensionCofiberMap f) (n+2*a)=0) :
    homologyMap (stableBanachExtensionCofiberMap f) n=0 := by
  have hb : Odd (-a) := ha.neg
  exact cofiber_homology_transfer (stableReducedRingMap (nonUnitalKernelInclusion f))
    (stableReducedRingMap f) (stableReducedKernel_comp_zero f) n (2*a)
    (fun j j' h => reducedShift (nonUnitalKernel f) a ha j j' h)
    (fun j j' h => reducedShift A a ha j j' h)
    (fun j j' h => reducedShift B a ha j j' h)
    (fun j j' h => reducedShift B (-a) hb j j' (by omega))
    (fun j l j' l' h h' => reducedShift_d (nonUnitalKernel f) a ha j l j' l' h h')
    (fun j l j' l' h h' => reducedShift_d A a ha j l j' l' h h')
    (fun j j' h => reducedShift_natural (nonUnitalKernel f) (nonUnitalKernelInclusion f) a ha j j' h)
    (fun j j' h => reducedShift_natural A f a ha j j' h)
    (fun j l j' l' h h' => reducedShift_d B (-a) hb j l j' l' (by omega) (by omega))
    (fun j j' h => reducedShift_cancel B a (-a) (by omega) ha hb j j' h (by omega))
    zero

theorem stableBanachExtensionCofiberMap_complex_ne_zero (m : ℤ) :
    homologyMap (stableBanachExtensionCofiberMap (pathBoundaryEvaluation (A:=ℂ) {1} 0)) (2*m) ≠ 0 := by
  have base : homologyMap (stableBanachExtensionCofiberMap complexConeEnd) 0 ≠ 0 :=
    stableBanachExtensionCofiberMap_complex_zero_ne_zero
  change homologyMap (stableBanachExtensionCofiberMap complexConeEnd) (2*m) ≠ 0
  have degree (n n' : ℤ) (e : n=n') (h : homologyMap (stableBanachExtensionCofiberMap complexConeEnd) n'=0) :
      homologyMap (stableBanachExtensionCofiberMap complexConeEnd) n=0 := by
    subst e
    exact h
  induction m using Int.induction_on with
  | zero => exact base
  | succ i ih =>
    intro zero
    exact ih (cofiberMap_shift_zero ComplexCone complexConeEnd 1 odd_one (2*(i:ℤ))
      (degree _ (2*((i:ℤ)+1)) (by omega) zero))
  | pred i ih =>
    intro zero
    exact ih (cofiberMap_shift_zero ComplexCone complexConeEnd (-1) odd_neg_one (2*(-(i:ℤ)))
      (degree _ (2*(-(i:ℤ)-1)) (by omega) zero))

end Final

end Novikov.Banach
