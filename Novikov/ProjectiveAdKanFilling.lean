module

public import Novikov.ProjectiveAdGluing
public import Novikov.StageKan

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped Classical Simplicial

namespace Novikov

section LowerSystem

variable {I : Type*} [PartialOrder I] [Fintype I] {V : Type*} [Category V] [Preadditive V]
  [HasFiniteBiproducts V] [IsIdempotentComplete V]
  (F : I ⥤ ChainComplex V ℤ) (latch : ∀ x, AdditiveAdjoint.LowerLatchingSplit F x)

def lowerSetCocone (s : LowerSet I) : Cocone (ObjectProperty.ι (fun x => x ∈ s) ⋙ F) :=
  Classical.choose (AdditiveAdjoint.existsLowerColimit F (𝟭 V) latch (fun x => x ∈ s)
    (fun _ _ h hy => s.lower h hy))

def lowerSetCocone_isColimit (s : LowerSet I) : IsColimit (lowerSetCocone F latch s) :=
  Classical.choice (Classical.choose_spec (AdditiveAdjoint.existsLowerColimit F (𝟭 V) latch
    (fun x => x ∈ s) (fun _ _ h hy => s.lower h hy))).1

abbrev lowerColimit (s : LowerSet I) : ChainComplex V ℤ := (lowerSetCocone F latch s).pt

def lowerLeg (s : LowerSet I) (x : I) : F.obj x ⟶ lowerColimit F latch s :=
  if h : x ∈ s then (lowerSetCocone F latch s).ι.app ⟨x,h⟩ else 0

def lowerInclusion {s t : LowerSet I} (h : s ≤ t) : lowerColimit F latch s ⟶ lowerColimit F latch t :=
  (lowerSetCocone_isColimit F latch s).desc
    (AdditiveAdjoint.restrictLowerCocone F (fun _ hx => h hx) (lowerSetCocone F latch t))

theorem lowerLeg_inclusion {s t : LowerSet I} (h : s ≤ t) {x : I} (hx : x ∈ s) :
    lowerLeg F latch s x ≫ lowerInclusion F latch h = lowerLeg F latch t x := by
  rw [lowerLeg,lowerLeg,dite_eq_left hx,dite_eq_left (show x ∈ t from h hx)]
  exact (lowerSetCocone_isColimit F latch s).fac _ ⟨x,hx⟩

theorem lowerColimit_hom_ext {s : LowerSet I} {Z : ChainComplex V ℤ}
    {f g : lowerColimit F latch s ⟶ Z}
    (h : ∀ x ∈ s, lowerLeg F latch s x ≫ f = lowerLeg F latch s x ≫ g) : f = g := by
  apply (lowerSetCocone_isColimit F latch s).hom_ext
  intro x
  have hx := h x.obj x.property
  rwa [lowerLeg,dite_eq_left x.property] at hx

theorem lowerInclusion_comp {s t u : LowerSet I} (h : s ≤ t) (h' : t ≤ u) :
    lowerInclusion F latch h ≫ lowerInclusion F latch h' = lowerInclusion F latch (h.trans h') := by
  apply lowerColimit_hom_ext
  intro x hx
  rw [← Category.assoc,lowerLeg_inclusion F latch h hx,lowerLeg_inclusion F latch h' (h hx),
    lowerLeg_inclusion F latch (h.trans h') hx]

theorem lowerLeg_map {s : LowerSet I} {x y : I} (h : x ⟶ y) (hy : y ∈ s) :
    F.map h ≫ lowerLeg F latch s y = lowerLeg F latch s x := by
  have hx : x ∈ s := s.lower (leOfHom h) hy
  rw [lowerLeg,lowerLeg,dite_eq_left hx,dite_eq_left hy]
  let a : (⟨x,hx⟩ : ObjectProperty.FullSubcategory (fun z => z ∈ s)) ⟶ ⟨y,hy⟩ :=
    ObjectProperty.homMk h
  exact ((lowerSetCocone F latch s).ι.naturality a).trans (Category.comp_id _)

theorem lowerInclusion_split {s t : LowerSet I} (h : s ≤ t) (i : ℤ) :
    IsSplitMono ((lowerInclusion F latch h).f i) :=
  AdditiveAdjoint.lowerColimitInclusion_split F latch (fun _ _ h hy => s.lower h hy)
    (fun _ _ h hy => t.lower h hy) (fun _ hx => h hx) _ (lowerSetCocone_isColimit F latch s) _
    (lowerSetCocone_isColimit F latch t) i

theorem lowerColimit_isPushout {w s t z : LowerSet I} (hw : w = s ⊓ t) (hz : z = s ⊔ t)
    (h₁ : w ≤ s) (h₂ : w ≤ t) (h₃ : s ≤ z) (h₄ : t ≤ z) :
    ∃ e : lowerInclusion F latch h₁ ≫ lowerInclusion F latch h₃ =
        lowerInclusion F latch h₂ ≫ lowerInclusion F latch h₄,
      Nonempty (IsColimit (PushoutCocone.mk _ _ e)) := by
  have e : lowerInclusion F latch h₁ ≫ lowerInclusion F latch h₃ =
      lowerInclusion F latch h₂ ≫ lowerInclusion F latch h₄ := by
    rw [lowerInclusion_comp,lowerInclusion_comp]
  refine ⟨e,⟨?_⟩⟩
  subst z
  have compat (c : PushoutCocone (lowerInclusion F latch h₁) (lowerInclusion F latch h₂))
      (x : I) (hp : x ∈ s) (hq : x ∈ t) :
      (lowerSetCocone F latch s).ι.app ⟨x,hp⟩ ≫ c.inl =
        (lowerSetCocone F latch t).ι.app ⟨x,hq⟩ ≫ c.inr := by
    have hx : x ∈ w := by
      rw [hw]
      exact LowerSet.mem_inf_iff.2 ⟨hp,hq⟩
    have ha : lowerLeg F latch s x ≫ c.inl = lowerLeg F latch t x ≫ c.inr := by
      rw [← lowerLeg_inclusion F latch h₁ hx,← lowerLeg_inclusion F latch h₂ hx,
        Category.assoc,Category.assoc,c.condition]
    rwa [lowerLeg,lowerLeg,dite_eq_left hp,dite_eq_left hq] at ha
  let D (c : PushoutCocone (lowerInclusion F latch h₁) (lowerInclusion F latch h₂)) :
      Cocone (ObjectProperty.ι (fun x => x ∈ s ⊔ t) ⋙ F) :=
    AdditiveAdjoint.lowerUnionComparisonCocone F (lowerSetCocone F latch s) (lowerSetCocone F latch t)
      (fun _ _ h hy => s.lower h hy) (fun _ _ h hy => t.lower h hy) c.inl c.inr (compat c)
  let m (c : PushoutCocone (lowerInclusion F latch h₁) (lowerInclusion F latch h₂)) :
      lowerColimit F latch (s ⊔ t) ⟶ c.pt := (lowerSetCocone_isColimit F latch (s ⊔ t)).desc (D c)
  have hm (c : PushoutCocone (lowerInclusion F latch h₁) (lowerInclusion F latch h₂))
      (x : I) (hx : x ∈ s ⊔ t) : lowerLeg F latch (s ⊔ t) x ≫ m c =
        AdditiveAdjoint.lowerUnionLeg F (lowerSetCocone F latch s) (lowerSetCocone F latch t)
          c.inl c.inr ⟨x,LowerSet.mem_sup_iff.1 hx⟩ := by
    rw [lowerLeg,dite_eq_left hx]
    exact (lowerSetCocone_isColimit F latch (s ⊔ t)).fac (D c) ⟨x,hx⟩
  have hl (c : PushoutCocone (lowerInclusion F latch h₁) (lowerInclusion F latch h₂)) :
      lowerInclusion F latch h₃ ≫ m c = c.inl := by
    apply lowerColimit_hom_ext
    intro x hx
    rw [← Category.assoc,lowerLeg_inclusion F latch h₃ hx,hm c x (h₃ hx),
      AdditiveAdjoint.lowerUnionLeg_left F _ _ _ _ ⟨x,_⟩ hx,lowerLeg,dite_eq_left hx]
  have hr (c : PushoutCocone (lowerInclusion F latch h₁) (lowerInclusion F latch h₂)) :
      lowerInclusion F latch h₄ ≫ m c = c.inr := by
    apply lowerColimit_hom_ext
    intro x hx
    rw [← Category.assoc,lowerLeg_inclusion F latch h₄ hx,hm c x (h₄ hx),
      AdditiveAdjoint.lowerUnionLeg_right F _ _ _ _ (compat c) ⟨x,_⟩ hx,lowerLeg,dite_eq_left hx]
  refine PushoutCocone.isColimitAux _ m hl hr (fun c a ha => ?_)
  apply lowerColimit_hom_ext
  intro x hx
  rcases LowerSet.mem_sup_iff.1 hx with hx | hx
  · have h₅ : lowerInclusion F latch h₃ ≫ a = c.inl := ha WalkingSpan.left
    rw [← lowerLeg_inclusion F latch h₃ hx,Category.assoc,Category.assoc,h₅,hl]
  · have h₅ : lowerInclusion F latch h₄ ≫ a = c.inr := ha WalkingSpan.right
    rw [← lowerLeg_inclusion F latch h₄ hx,Category.assoc,Category.assoc,h₅,hr]

theorem lowerLeg_principal_isIso (x : I) : IsIso (lowerLeg F latch (LowerSet.Iic x) x) := by
  let c : Cocone (ObjectProperty.ι (fun y => y ∈ LowerSet.Iic x) ⋙ F) :=
    { pt := F.obj x
      ι :=
        { app y := F.map (homOfLE (LowerSet.mem_Iic_iff.1 y.property))
          naturality y z a := by
            change F.map a.hom ≫ F.map (homOfLE (LowerSet.mem_Iic_iff.1 z.property)) =
              F.map (homOfLE (LowerSet.mem_Iic_iff.1 y.property)) ≫ 𝟙 _
            rw [Category.comp_id,← F.map_comp]
            exact congrArg F.map (Subsingleton.elim _ _) } }
  let r := (lowerSetCocone_isColimit F latch (LowerSet.Iic x)).desc c
  have hr (y : I) (hy : y ≤ x) :
      lowerLeg F latch (LowerSet.Iic x) y ≫ r = F.map (homOfLE hy) := by
    rw [lowerLeg,dite_eq_left (LowerSet.mem_Iic_iff.2 hy)]
    exact (lowerSetCocone_isColimit F latch (LowerSet.Iic x)).fac c ⟨y,LowerSet.mem_Iic_iff.2 hy⟩
  refine ⟨⟨r,?_,?_⟩⟩
  · rw [hr x le_rfl]
    exact (congrArg F.map (Subsingleton.elim _ _)).trans (F.map_id x)
  · apply lowerColimit_hom_ext
    intro y hy
    rw [← Category.assoc,hr y (LowerSet.mem_Iic_iff.1 hy),Category.comp_id,
      lowerLeg_map F latch _ (LowerSet.mem_Iic_iff.2 le_rfl)]

end LowerSystem

namespace AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem quasiSymmetricPush_eqToHom_heq {X Y : ProjectiveChain (C:=C)} (h : X = Y) (n : ℤ)
    (p : QuasiSymmetricStructure d X n) : HEq (quasiSymmetricPush d (eqToHom h) n p) p := by
  subst Y
  rw [eqToHom_refl,quasiSymmetricPush_id]

def quasiAtDegree {X : ProjectiveChain (C:=C)} {a : ℤ} (p : QuasiSymmetricStructure d X a) (b : ℤ) :
    QuasiSymmetricStructure d X b :=
  if h : a = b then cast (congrArg (QuasiSymmetricStructure d X) h) p else 0

theorem quasiAtDegree_heq {X : ProjectiveChain (C:=C)} {a b : ℤ} (p : QuasiSymmetricStructure d X a)
    (h : a = b) : HEq (quasiAtDegree d p b) p := by
  rw [quasiAtDegree,dite_eq_left h]
  exact cast_heq _ _

theorem projectiveHornData_ext_heq {k : ℤ} {S : SemiSimplexCategory} {i : Fin (S.len+1)}
    {A B : ProjectiveHornData d k S i} (h : A.chain = B.chain)
    (hp : ∀ E, HEq (A.pairing E) (B.pairing E)) : A = B := by
  rcases A with ⟨F,p⟩
  rcases B with ⟨G,q⟩
  cases h
  have hEq : p = q := funext (fun E => eq_of_heq (hp E))
  cases hEq
  rfl

section RelativeTransport

variable [HasFiniteBiproducts C]

theorem relativeEquivalence_sign {B Y : ProjectiveChain (C:=C)} {f : B ⟶ Y} {n : ℤ}
    (p : RelativeSymmetricStructure d f n)
    (hp : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d p))
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ q : RelativeSymmetricStructure d f n, quasiOfRelative d q = ε • quasiOfRelative d p ∧
      HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d q) := by
  rcases hε with rfl | rfl
  · exact ⟨p,(one_zsmul _).symm,hp⟩
  have h : quasiSymmetricBoundary d Y n (-quasiOfRelative d p) =
      quasiSymmetricPush d f (n-1)
        (quasiOfSymmetric d (negativeSymmetricStructure d p.boundaryStructure)) := by
    change quasiSymmetricDifferential d Y n (-quasiOfRelative d p) = _
    rw [map_neg,quasiOfSymmetric_negative,map_neg]
    exact congrArg Neg.neg (quasiSymmetricBoundary_ofRelative d p)
  let q := relativeOfQuasi d B f n _ _ h
  have hq : relativeStructureChainMap d q = -relativeStructureChainMap d p := by
    apply HomologicalComplex.Hom.ext
    funext i
    change q.relativeComponent d i = -p.relativeComponent d i
    unfold RelativeSymmetricStructure.relativeComponent
    have h₁ : ∀ t, q.boundaryStructure.leading t = -p.boundaryStructure.leading t := fun _ => rfl
    have h₂ : ∀ t, q.leading t = -p.leading t := fun _ => rfl
    simp only [h₁,h₂,comp_neg,smul_neg]
    exact (congrArg₂ (· + ·) (neg_comp _ _) (neg_comp _ _)).trans (neg_add _ _).symm
  obtain ⟨e,he⟩ := hp
  refine ⟨q,?_,negChainHomotopyEquiv e,?_⟩
  · rw [quasiOfRelative_relativeOfQuasi,neg_one_zsmul]
  · change -e.hom = _
    rw [he,hq]

theorem relativeEquivalence_transport {B B' Y Y' : ProjectiveChain (C:=C)} {f : B ⟶ Y}
    {g : B' ⟶ Y'} {n : ℤ} (a : B' ≅ B) (e : Y ≅ Y') (hg : g = a.hom ≫ f ≫ e.hom)
    (p : RelativeSymmetricStructure d f n)
    (hp : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d p)) :
    ∃ q : RelativeSymmetricStructure d g n,
      quasiOfRelative d q = quasiSymmetricPush d e.hom n (quasiOfRelative d p) ∧
      quasiOfSymmetric d q.boundaryStructure =
        quasiSymmetricPush d a.inv (n-1) (quasiOfSymmetric d p.boundaryStructure) ∧
      HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d q) := by
  let b := quasiSymmetricPush d a.inv (n-1) (quasiOfSymmetric d p.boundaryStructure)
  have hb : quasiSymmetricBoundary d B' (n-1) b = 0 := by
    rw [quasiSymmetricBoundary_push,quasiSymmetricBoundary_ofSymmetric,map_zero]
  have hfg : f ≫ e.hom = a.inv ≫ g := by rw [hg,Iso.inv_hom_id_assoc]
  have h : quasiSymmetricBoundary d Y' n (quasiSymmetricPush d e.hom n (quasiOfRelative d p)) =
      quasiSymmetricPush d g (n-1) (quasiOfSymmetric d (symmetricOfQuasi d b hb)) := by
    rw [quasiSymmetricBoundary_push,quasiSymmetricBoundary_ofRelative]
    change _ = quasiSymmetricPush d g (n-1) (quasiSymmetricPush d a.inv (n-1) _)
    rw [← quasiSymmetricPush_comp,← quasiSymmetricPush_comp,hfg]
  let q := relativeOfQuasi d B' g n _ _ h
  have hq : relativeStructureChainMap d q = projectiveDualChainMap d n e.hom ≫
      relativeStructureChainMap d p ≫ chainConeMap a.inv e.hom hfg := by
    apply HomologicalComplex.Hom.ext
    funext i
    have hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    change q.relativeComponent d i = projectiveAdjoint d (e.hom.f (n-i)) ≫
      p.relativeComponent d i ≫ (chainConeMap a.inv e.hom hfg).f i
    have hl := chainConeMap_inl a.inv e.hom hfg hij
    have hr := chainConeMap_inr a.inv e.hom hfg i
    have hadj : projectiveAdjoint d (g.f (n-i)) ≫ projectiveAdjoint d (a.inv.f (n-i)) =
        projectiveAdjoint d (e.hom.f (n-i)) ≫ projectiveAdjoint d (f.f (n-i)) := by
      rw [← projectiveAdjoint_comp,← projectiveAdjoint_comp,← HomologicalComplex.comp_f,
        ← HomologicalComplex.comp_f,hfg]
    unfold RelativeSymmetricStructure.relativeComponent
    simp only [add_comp,comp_add,zsmul_comp,comp_zsmul,Category.assoc,hl,hr]
    congr 1
    · congr 1
      change projectiveAdjoint d (g.f (n-i)) ≫ (projectiveAdjoint d (a.inv.f (n-i)) ≫
        p.boundaryStructure.leading ⟨(n-i,i-1),by dsimp; omega⟩ ≫ a.inv.f (i-1)) ≫
          inlX g (i-1) i hij = _
      simp only [Category.assoc]
      rw [← Category.assoc (projectiveAdjoint d (g.f (n-i))),hadj,Category.assoc]
    · change (projectiveAdjoint d (e.hom.f (n-i)) ≫ p.leading ⟨(n-i,i),by dsimp; omega⟩ ≫
        e.hom.f i) ≫ inrX g i = _
      simp only [Category.assoc]
  obtain ⟨r,hr⟩ := hp
  refine ⟨q,quasiOfRelative_relativeOfQuasi d B' g n _ _ h,rfl,
    (projectiveDualChainHomotopyEquiv d n (HomotopyEquiv.ofIso e)).trans
      (r.trans (chainConeMapHomotopyEquiv (HomotopyEquiv.ofIso a.symm) (HomotopyEquiv.ofIso e) hfg)),?_⟩
  change projectiveDualChainMap d n e.hom ≫ r.hom ≫ chainConeMap a.inv e.hom hfg = _
  rw [hr,hq]

theorem projectiveAdTopPoincare_of_equivalence {k : ℤ} {T : SemiSimplexCategory}
    (B : ProjectiveAdData d k T) (c : Cocone (projectiveAdBoundaryDiagram d B)) (hc : IsColimit c)
    (hb : boundedProjectiveChain c.pt)
    (hs : ∀ i, IsSplitMono ((hc.desc (projectiveAdBoundaryCocone d B)).f i))
    (N : ℤ) (hN : N = (T.len:ℤ)-k)
    (p : RelativeSymmetricStructure d (hc.desc (projectiveAdBoundaryCocone d B)) N)
    (h₁ : HEq (quasiOfSymmetric d p.boundaryStructure) (projectiveAdBoundaryPairing d B c))
    (h₂ : HEq (quasiOfRelative d p) (B.pairing (projectiveAdTop T)))
    (h₃ : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d p)) :
    projectiveAdTopPoincare d B := by
  subst N
  have h : ∀ (M : ℤ) (q : RelativeSymmetricStructure d (hc.desc (projectiveAdBoundaryCocone d B)) M),
      HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d q) →
      relativeSymmetricNondegenerate d q := by
    intro M q hq
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, M = m+1 := ⟨M-1,by omega⟩
    exact relativeNondegenerate_of_relativeEquivalence d (splitChainQuotient _ hs).split q hq
  exact ⟨c,hc,hb,hs,p,eq_of_heq h₁,eq_of_heq h₂,h _ p h₃⟩

end RelativeTransport

section FacetUnions

variable {k : ℤ} {S : SemiSimplexCategory} {i : Fin (S.len+1)}

def hornRange (x : HornFaceOrder S i) : Finset (Fin (S.len+1)) :=
  Finset.univ.map (SemiSimplexCategory.homEquiv x.val.face.hom).toEmbedding

theorem mem_hornRange (x : HornFaceOrder S i) (v : Fin (S.len+1)) :
    v ∈ hornRange x ↔ v ∈ x.val.range := by
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := Finset.mem_map.1 h
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact Finset.mem_map.2 ⟨a,Finset.mem_univ _,ha⟩

theorem hornFaceOrder_le_iff (x y : HornFaceOrder S i) : x ≤ y ↔ hornRange x ⊆ hornRange y := by
  constructor
  · intro h v hv
    exact (mem_hornRange y v).2 (h ((mem_hornRange x v).1 hv))
  · intro h v hv
    exact (mem_hornRange y v).1 (h ((mem_hornRange x v).2 hv))

theorem hornRange_injective : Function.Injective (hornRange (S:=S) (i:=i)) := by
  intro x y h
  exact le_antisymm ((hornFaceOrder_le_iff x y).2 h.subset) ((hornFaceOrder_le_iff y x).2 h.symm.subset)

theorem hornRange_card (x : HornFaceOrder S i) : (hornRange x).card = x.val.face.left.len+1 := by
  rw [hornRange,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem hornRange_subface (x : HornFaceOrder S i) {σ : Finset (Fin (S.len+1))}
    (h : σ ⊆ hornRange x) (hσ : σ.Nonempty) : ∃ y : HornFaceOrder S i, hornRange y = σ := by
  obtain ⟨m,hm⟩ : ∃ m, σ.card = m+1 := ⟨σ.card-1,by have := hσ.card_pos; omega⟩
  let e : Fin (m+1) ↪o Fin (S.len+1) := σ.orderEmbOfFin hm
  let E : Over S := Over.mk (show ⦋m⦌ₛ ⟶ S from SemiSimplexCategory.homEquiv.symm e)
  have he : SemiSimplexCategory.homEquiv E.hom = e := SemiSimplexCategory.homEquiv.apply_symm_apply e
  have hr : Set.range (SemiSimplexCategory.homEquiv E.hom) = σ := by
    rw [he]
    exact σ.range_orderEmbOfFin hm
  have hE : hornFaces S i E := by
    refine hornFaces_downward (simplexOverHomOfRange (F:=x.val.face) ?_) x.property
    rw [hr]
    intro v hv
    exact (mem_hornRange x v).1 (h hv)
  refine ⟨⟨⟨E⟩,hE⟩,?_⟩
  ext v
  rw [mem_hornRange]
  change v ∈ Set.range (SemiSimplexCategory.homEquiv E.hom) ↔ v ∈ σ
  rw [hr]
  exact Finset.mem_coe

theorem hornRange_comp (z : HornFaceOrder S i) {T U : SemiSimplexCategory} (f : T ⟶ U) (g : U ⟶ S)
    (h : z.val.face = Over.mk (f ≫ g)) :
    hornRange z = (Finset.univ.map (SemiSimplexCategory.homEquiv f).toEmbedding).map
      (SemiSimplexCategory.homEquiv g).toEmbedding := by
  have key : ∀ E : Over S, E = Over.mk (f ≫ g) →
      Finset.univ.map (SemiSimplexCategory.homEquiv E.hom).toEmbedding =
        (Finset.univ.map (SemiSimplexCategory.homEquiv f).toEmbedding).map
          (SemiSimplexCategory.homEquiv g).toEmbedding := by
    rintro E rfl
    rw [Finset.map_map]
    congr 1
    apply Function.Embedding.ext
    intro a
    change SemiSimplexCategory.homEquiv (f ≫ g) a =
      SemiSimplexCategory.homEquiv g (SemiSimplexCategory.homEquiv f a)
    rw [SemiSimplexCategory.homEquiv_comp]
    rfl
  exact key _ h

theorem projectiveAdFacet_map (T : SemiSimplexCategory) (h : 0 < T.len) (a : Fin (T.len+1)) :
    Finset.univ.map (SemiSimplexCategory.homEquiv (projectiveAdFacet T h a).obj.hom).toEmbedding =
      Finset.univ.erase a := by
  ext b
  have hr := Set.ext_iff.1 (projectiveAdFacet_range T h a) b
  rw [Finset.mem_erase]
  constructor
  · intro hb
    obtain ⟨c,_,hc⟩ := Finset.mem_map.1 hb
    exact ⟨hr.1 ⟨c,hc⟩,Finset.mem_univ _⟩
  · rintro ⟨hb,_⟩
    obtain ⟨c,hc⟩ := hr.2 hb
    exact Finset.mem_map.2 ⟨c,Finset.mem_univ _,hc⟩

def hornSubface (x : HornFaceOrder S i) (t : Over x.val.face.left) : HornFaceOrder S i :=
  ⟨⟨(Over.map x.val.face.hom).obj t⟩,
    hornFaces_downward (Over.homMk t.hom (by rfl) : (Over.map x.val.face.hom).obj t ⟶ x.val.face)
      x.property⟩

theorem hornSubface_top (x : HornFaceOrder S i) :
    hornSubface x (projectiveAdTop x.val.face.left) = x := by
  apply Subtype.ext
  exact congrArg SimplexFaceOrder.mk
    (congrArg ObjectProperty.FullSubcategory.obj (hornFaceDiagramFunctor_top (hornFaceOrderForget.obj x))).symm

def hornUnion (τ J : Finset (Fin (S.len+1))) : LowerSet (HornFaceOrder S i) :=
  ⟨{x | hornRange x ⊆ τ ∧ ∃ v ∈ J, v ∉ hornRange x},fun x y h ⟨h₁,v,hv,h₂⟩ =>
    ⟨((hornFaceOrder_le_iff y x).1 h).trans h₁,v,hv,fun hy => h₂ ((hornFaceOrder_le_iff y x).1 h hy)⟩⟩

theorem mem_hornUnion (τ J : Finset (Fin (S.len+1))) (x : HornFaceOrder S i) :
    x ∈ hornUnion τ J ↔ hornRange x ⊆ τ ∧ ∃ v ∈ J, v ∉ hornRange x := Iff.rfl

theorem hornUnion_union (τ J K : Finset (Fin (S.len+1))) :
    hornUnion (i:=i) τ (J ∪ K) = hornUnion τ J ⊔ hornUnion τ K := by
  ext x
  change (hornRange x ⊆ τ ∧ ∃ v ∈ J ∪ K, v ∉ hornRange x) ↔
    (hornRange x ⊆ τ ∧ ∃ v ∈ J, v ∉ hornRange x) ∨ (hornRange x ⊆ τ ∧ ∃ v ∈ K, v ∉ hornRange x)
  simp only [Finset.mem_union,or_and_right,exists_or,and_or_left]

theorem hornUnion_erase (τ J : Finset (Fin (S.len+1))) (v : Fin (S.len+1)) :
    hornUnion (i:=i) (τ.erase v) J = hornUnion τ J ⊓ hornUnion τ {v} := by
  ext x
  change (hornRange x ⊆ τ.erase v ∧ ∃ w ∈ J, w ∉ hornRange x) ↔
    (hornRange x ⊆ τ ∧ ∃ w ∈ J, w ∉ hornRange x) ∧ (hornRange x ⊆ τ ∧ ∃ w ∈ ({v} : Finset _), w ∉ hornRange x)
  simp only [Finset.subset_erase,Finset.mem_singleton,exists_eq_left]
  tauto

abbrev hornBoundary (τ J : Finset (Fin (S.len+1))) : LowerSet (HornFaceOrder S i) :=
  hornUnion τ J ⊓ hornUnion τ (τ \ J)

def faceSign (τ : Finset (Fin (S.len+1))) (v : Fin (S.len+1)) : ℤ :=
  orientationSign ((τ.filter (· < v)).card : ℤ)

theorem faceSign_eq (τ : Finset (Fin (S.len+1))) (v : Fin (S.len+1)) :
    faceSign τ v = 1 ∨ faceSign τ v = -1 := by
  unfold faceSign orientationSign
  split_ifs <;> simp

theorem faceSign_sq (τ : Finset (Fin (S.len+1))) (v : Fin (S.len+1)) :
    faceSign τ v * faceSign τ v = 1 := by
  rcases faceSign_eq τ v with h | h <;> rw [h] <;> rfl

theorem faceSign_univ (v : Fin (S.len+1)) : faceSign Finset.univ v = orientationSign (v.val:ℤ) := by
  unfold faceSign
  rw [show Finset.univ.filter (· < v) = Finset.Iio v by ext; simp,Fin.card_Iio]

theorem faceSign_swap (τ : Finset (Fin (S.len+1))) {v w : Fin (S.len+1)} (hv : v ∈ τ) (hw : w ∈ τ)
    (h : v ≠ w) :
    faceSign τ v * faceSign (τ.erase v) w = -(faceSign τ w * faceSign (τ.erase w) v) := by
  have key : ∀ a b : Fin (S.len+1), a ∈ τ → a < b →
      faceSign τ a * faceSign (τ.erase a) b = -(faceSign τ b * faceSign (τ.erase b) a) := by
    intro a b ha hab
    have h₁ : (τ.erase b).filter (· < a) = τ.filter (· < a) := by
      rw [Finset.filter_erase,Finset.erase_eq_of_notMem]
      simp only [Finset.mem_filter,not_and,not_lt]
      exact fun _ => hab.le
    have h₂ : (τ.filter (· < b)).card = ((τ.erase a).filter (· < b)).card+1 := by
      rw [Finset.filter_erase,Finset.card_erase_add_one]
      exact Finset.mem_filter.2 ⟨ha,hab⟩
    have h₃ : faceSign τ b = -faceSign (τ.erase a) b := by
      unfold faceSign
      rw [h₂,Nat.cast_add,Nat.cast_one,orientationSign_succ]
    have h₄ : faceSign (τ.erase b) a = faceSign τ a := by
      unfold faceSign
      rw [h₁]
    rw [h₃,h₄,neg_mul,neg_neg,mul_comm]
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact key v w hv hlt
  · rw [key w v hw hlt,neg_neg]

variable (A : ProjectiveHornData d k S i)

def hornFaceClass (x : HornFaceOrder S i) (n : ℤ) :
    QuasiSymmetricStructure d (A.chain.obj (hornFaceOrderForget.obj x)) n :=
  quasiAtDegree d (A.pairing (hornFaceOrderForget.obj x)) n

variable [HasFiniteBiproducts C] (hA : A.IsHorn d)

abbrev hornColimit (s : LowerSet (HornFaceOrder S i)) : ProjectiveChain (C:=C) :=
  lowerColimit (hornFaceOrderDiagram d A) (hornOrderLatching d A hA) s

abbrev hornLeg (s : LowerSet (HornFaceOrder S i)) (x : HornFaceOrder S i) :
    A.chain.obj (hornFaceOrderForget.obj x) ⟶ hornColimit d A hA s :=
  lowerLeg (hornFaceOrderDiagram d A) (hornOrderLatching d A hA) s x

abbrev hornInclusion {s t : LowerSet (HornFaceOrder S i)} (h : s ≤ t) :
    hornColimit d A hA s ⟶ hornColimit d A hA t :=
  lowerInclusion (hornFaceOrderDiagram d A) (hornOrderLatching d A hA) h

theorem hornInclusion_split {s t : LowerSet (HornFaceOrder S i)} (h : s ≤ t) (j : ℤ) :
    IsSplitMono ((hornInclusion d A hA h).f j) :=
  lowerInclusion_split _ _ h j

theorem hornLeg_split (s : LowerSet (HornFaceOrder S i)) (x : HornFaceOrder S i) (hx : x ∈ s)
    (j : ℤ) : IsSplitMono ((hornLeg d A hA s x).f j) := by
  have h : LowerSet.Iic x ≤ s := fun y hy => s.lower (LowerSet.mem_Iic_iff.1 hy) hx
  have e : hornLeg d A hA (LowerSet.Iic x) x ≫ hornInclusion d A hA h = hornLeg d A hA s x :=
    lowerLeg_inclusion _ _ h (LowerSet.mem_Iic_iff.2 le_rfl)
  rw [← e]
  have hI : IsIso (hornLeg d A hA (LowerSet.Iic x) x) := lowerLeg_principal_isIso _ _ x
  refine chainComponentSplitComp _ _ j ?_ (hornInclusion_split d A hA h j)
  exact ⟨⟨(inv (hornLeg d A hA (LowerSet.Iic x) x)).f j,by
    rw [← HomologicalComplex.comp_f,IsIso.hom_inv_id]
    rfl⟩⟩

include hA in
theorem hornChain_bounded (E : (hornFaces S i).FullSubcategory) :
    boundedProjectiveChain (A.chain.obj E) := by
  have h : boundedProjectiveChain ((A.restrictFace d E).chain.obj (projectiveAdTop E.obj.left)) :=
    (hA E).1 (projectiveAdTop E.obj.left)
  rw [hornFaceDiagramFunctor_top E]
  exact h

theorem hornColimit_bounded (s : LowerSet (HornFaceOrder S i)) :
    boundedProjectiveChain (hornColimit d A hA s) :=
  boundedLowerProjectiveColimit (hornFaceOrderDiagram d A)
    (fun x => hornChain_bounded d A hA (hornFaceOrderForget.obj x))
    (lowerSetCocone _ (hornOrderLatching d A hA) s) (fun j => ⟨mappedLowerCocone_isColimit
      (hornFaceOrderDiagram d A) (𝟭 (Karoubi C)) (hornOrderLatching d A hA)
      (fun _ _ h hy => s.lower h hy) _ (lowerSetCocone_isColimit _ _ s) j⟩)

def hornFaceSum (s : LowerSet (HornFaceOrder S i)) (σ : Finset (Fin (S.len+1))) (n : ℤ) :
    QuasiSymmetricStructure d (hornColimit d A hA s) n :=
  ∑ x ∈ Finset.univ.filter (fun x : HornFaceOrder S i => hornRange x = σ),
    quasiSymmetricPush d (hornLeg d A hA s x) n (hornFaceClass d A x n)

theorem hornFaceSum_single (s : LowerSet (HornFaceOrder S i)) (x : HornFaceOrder S i) (n : ℤ) :
    hornFaceSum d A hA s (hornRange x) n =
      quasiSymmetricPush d (hornLeg d A hA s x) n (hornFaceClass d A x n) := by
  have h : Finset.univ.filter (fun y : HornFaceOrder S i => hornRange y = hornRange x) = {x} := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact hornRange_injective.eq_iff
  rw [hornFaceSum,h,Finset.sum_singleton]

theorem hornFaceSum_empty (s : LowerSet (HornFaceOrder S i)) (n : ℤ) :
    hornFaceSum d A hA s ∅ n = 0 := by
  have h : Finset.univ.filter (fun y : HornFaceOrder S i => hornRange y = ∅) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro y _ hy
    have hc := hornRange_card y
    rw [hy,Finset.card_empty] at hc
    omega
  rw [hornFaceSum,h,Finset.sum_empty]

theorem hornFaceSum_inclusion {s t : LowerSet (HornFaceOrder S i)} (h : s ≤ t)
    (σ : Finset (Fin (S.len+1))) (n : ℤ) (hs : ∀ x : HornFaceOrder S i, hornRange x = σ → x ∈ s) :
    quasiSymmetricPush d (hornInclusion d A hA h) n (hornFaceSum d A hA s σ n) =
      hornFaceSum d A hA t σ n := by
  rw [hornFaceSum,hornFaceSum,map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← quasiSymmetricPush_comp]
  exact congrArg (fun f => quasiSymmetricPush d f n (hornFaceClass d A x n))
    (lowerLeg_inclusion _ _ h (hs x (Finset.mem_filter.1 hx).2))

def hornFacetClass (s : LowerSet (HornFaceOrder S i)) (τ J : Finset (Fin (S.len+1))) (n : ℤ) :
    QuasiSymmetricStructure d (hornColimit d A hA s) n :=
  ∑ v ∈ J, faceSign τ v • hornFaceSum d A hA s (τ.erase v) n

def hornRidgeClass (s : LowerSet (HornFaceOrder S i)) (τ J K : Finset (Fin (S.len+1))) (n : ℤ) :
    QuasiSymmetricStructure d (hornColimit d A hA s) n :=
  ∑ v ∈ J, ∑ w ∈ K, (faceSign τ v * faceSign (τ.erase v) w) •
    hornFaceSum d A hA s ((τ.erase v).erase w) n

theorem hornFacetClass_leading (s : LowerSet (HornFaceOrder S i)) (τ J : Finset (Fin (S.len+1)))
    {n m : ℤ} (h : n = m) (a : GradingIndex n) (b : GradingIndex m) (hab : a.val = b.val) :
    HEq ((hornFacetClass d A hA s τ J n).1 a) ((hornFacetClass d A hA s τ J m).1 b) := by
  subst m
  obtain rfl : a = b := Subtype.ext hab
  rfl

theorem hornFacetClass_inclusion {s t : LowerSet (HornFaceOrder S i)} (h : s ≤ t)
    (τ J : Finset (Fin (S.len+1))) (n : ℤ)
    (hs : ∀ v ∈ J, ∀ x : HornFaceOrder S i, hornRange x = τ.erase v → x ∈ s) :
    quasiSymmetricPush d (hornInclusion d A hA h) n (hornFacetClass d A hA s τ J n) =
      hornFacetClass d A hA t τ J n := by
  rw [hornFacetClass,hornFacetClass,map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [map_zsmul,hornFaceSum_inclusion d A hA h _ n (hs v hv)]

theorem hornRidgeClass_inclusion {s t : LowerSet (HornFaceOrder S i)} (h : s ≤ t)
    (τ J K : Finset (Fin (S.len+1))) (n : ℤ)
    (hs : ∀ v ∈ J, ∀ w ∈ K, ∀ x : HornFaceOrder S i, hornRange x = (τ.erase v).erase w → x ∈ s) :
    quasiSymmetricPush d (hornInclusion d A hA h) n (hornRidgeClass d A hA s τ J K n) =
      hornRidgeClass d A hA t τ J K n := by
  rw [hornRidgeClass,hornRidgeClass,map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [map_zsmul,hornFaceSum_inclusion d A hA h _ n (hs v hv w hw)]

theorem hornBoundaryPairing_eq {T : SemiSimplexCategory} (B : ProjectiveAdData d k T)
    (c : Cocone (projectiveAdBoundaryDiagram d B)) (s : LowerSet (HornFaceOrder S i))
    (g : c.pt ⟶ hornColimit d A hA s) (e : Fin (T.len+1) ↪ Fin (S.len+1))
    (he : ∀ a b : Fin (T.len+1), e a < e b ↔ a < b)
    (hz : ∀ (h : 0 < T.len) (a : Fin (T.len+1)), ∃ z : HornFaceOrder S i,
      hornRange z = (Finset.univ.map e).erase (e a) ∧
      HEq (quasiSymmetricPush d (c.ι.app (projectiveAdFacet T h a) ≫ g) _
          (B.pairing (projectiveAdFacet T h a).obj))
        (quasiSymmetricPush d (hornLeg d A hA s z) _ (A.pairing (hornFaceOrderForget.obj z)))) :
    quasiSymmetricPush d g _ (projectiveAdBoundaryPairing d B c) =
      ∑ w ∈ Finset.univ.map e, faceSign (Finset.univ.map e) w •
        hornFaceSum d A hA s ((Finset.univ.map e).erase w) ((T.len:ℤ)-k-1) := by
  rw [Finset.sum_map]
  by_cases h : 0 < T.len
  · rw [projectiveAdBoundaryPairing,dite_eq_left h,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    have hsign : faceSign (Finset.univ.map e) (e a) = orientationSign (a.val:ℤ) := by
      unfold faceSign
      have hf : (Finset.univ.map e).filter (· < e a) = (Finset.Iio a).map e := by
        ext w
        simp only [Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_Iio]
        constructor
        · rintro ⟨⟨b,rfl⟩,hb⟩
          exact ⟨b,(he b a).1 hb,rfl⟩
        · rintro ⟨b,hb,rfl⟩
          exact ⟨⟨b,rfl⟩,(he b a).2 hb⟩
      rw [hf,Finset.card_map,Fin.card_Iio]
    rw [map_zsmul,hsign]
    apply congrArg (orientationSign (a.val:ℤ) • ·)
    obtain ⟨z,hzr,hzp⟩ := hz h a
    have hlen : (projectiveAdFacet T h a).obj.left.len+1 = T.len := by
      obtain ⟨m⟩ := T
      cases m with
      | zero => exact (Nat.not_lt_zero 0 h).elim
      | succ m => rfl
    have hzlen : z.val.face.left.len+1 = T.len := by
      have hc := hornRange_card z
      rw [hzr,Finset.card_erase_of_mem (Finset.mem_map_of_mem e (Finset.mem_univ a)),
        Finset.card_map,Finset.card_univ,Fintype.card_fin] at hc
      omega
    have hdeg : (z.val.face.left.len:ℤ)-k = (T.len:ℤ)-k-1 := by omega
    have hdeg' : ((projectiveAdFacet T h a).obj.left.len:ℤ)-k = (T.len:ℤ)-k-1 := by omega
    rw [← hzr,hornFaceSum_single]
    apply eq_of_heq
    have h₁ : HEq (quasiSymmetricPush d g _ (projectiveAdBoundaryFacetTerm d B c h a))
        (quasiSymmetricPush d (c.ι.app (projectiveAdFacet T h a) ≫ g) _
          (B.pairing (projectiveAdFacet T h a).obj)) := by
      rw [quasiSymmetricPush_comp]
      exact quasiSymmetricPush_heq d rfl hdeg'.symm HEq.rfl (cast_heq _ _)
    exact h₁.trans (hzp.trans (quasiSymmetricPush_heq d rfl hdeg HEq.rfl
      (quasiAtDegree_heq d _ hdeg).symm))
  · rw [projectiveAdBoundaryPairing,dite_eq_right h,map_zero]
    refine (Finset.sum_eq_zero (fun a _ => ?_)).symm
    have hE : (Finset.univ.map e).erase (e a) = ∅ := by
      rw [← Finset.card_eq_zero,Finset.card_erase_of_mem (Finset.mem_map_of_mem e (Finset.mem_univ a)),
        Finset.card_map,Finset.card_univ,Fintype.card_fin]
      omega
    rw [hE,hornFaceSum_empty,smul_zero]

include hA in
theorem hornFace_isPoincare (x : HornFaceOrder S i) :
    projectiveAdTopPoincare d (A.restrictFace d (hornFaceOrderForget.obj x)) := by
  have h := (hA (hornFaceOrderForget.obj x)).2.2 x.val.face.left (𝟙 _)
  rwa [ProjectiveAdData.restrict_id] at h

theorem hornSubface_boundary_leg (x : HornFaceOrder S i)
    (t : (properSimplexFaces x.val.face.left).FullSubcategory) (s : LowerSet (HornFaceOrder S i))
    (hy : hornSubface x (projectiveAdTop x.val.face.left) ∈ s) :
    (A.restrictFace d (hornFaceOrderForget.obj x)).chain.map (projectiveAdTopInclusion t.obj) ≫
      (show (A.restrictFace d (hornFaceOrderForget.obj x)).chain.obj (projectiveAdTop x.val.face.left) ⟶
        hornColimit d A hA s from hornLeg d A hA s (hornSubface x (projectiveAdTop x.val.face.left))) =
    hornLeg d A hA s (hornSubface x t.obj) := by
  have hle : hornSubface x t.obj ≤ hornSubface x (projectiveAdTop x.val.face.left) :=
    simplexFaceOrder_range_of_hom ((Over.map x.val.face.hom).map (projectiveAdTopInclusion t.obj))
  have hm : (A.restrictFace d (hornFaceOrderForget.obj x)).chain.map (projectiveAdTopInclusion t.obj) =
      (hornFaceOrderDiagram d A).map (homOfLE hle) := by
    change A.chain.map _ = A.chain.map _
    exact congrArg A.chain.map (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
  rw [hm]
  exact lowerLeg_map _ _ (homOfLE hle) hy

theorem hornFaceSum_boundary (s : LowerSet (HornFaceOrder S i)) (x : HornFaceOrder S i) (hx : x ∈ s)
    (n : ℤ) (hn : (x.val.face.left.len:ℤ)-k = n) :
    quasiSymmetricBoundary d (hornColimit d A hA s) n (hornFaceSum d A hA s (hornRange x) n) =
      ∑ w ∈ hornRange x, faceSign (hornRange x) w •
        hornFaceSum d A hA s ((hornRange x).erase w) (n-1) := by
  subst n
  let B := A.restrictFace d (hornFaceOrderForget.obj x)
  let T := x.val.face.left
  let y := hornSubface x (projectiveAdTop T)
  have hyx : y = x := hornSubface_top x
  have hy : y ∈ s := by rwa [hyx]
  let g : (projectiveAdBoundaryCocone d B).pt ⟶ hornColimit d A hA s := hornLeg d A hA s y
  have h₁ : hornFaceSum d A hA s (hornRange x) ((T.len:ℤ)-k) =
      quasiSymmetricPush d g _ (B.pairing (projectiveAdTop T)) := by
    have e : hornRange x = hornRange y := by rw [hyx]
    rw [e,hornFaceSum_single]
    exact congrArg (quasiSymmetricPush d g _) (eq_of_heq (quasiAtDegree_heq d _ rfl))
  rw [h₁]
  refine (quasiSymmetricBoundary_push d _ _ g (B.pairing (projectiveAdTop T))).trans ?_
  refine (congrArg (quasiSymmetricPush d g _)
    (projectiveAdTopPairing_boundary d B (hornFace_isPoincare d A hA x))).trans ?_
  refine hornBoundaryPairing_eq d A hA B (projectiveAdBoundaryCocone d B) s g
    (SemiSimplexCategory.homEquiv x.val.face.hom).toEmbedding
    (fun a b => (SemiSimplexCategory.homEquiv x.val.face.hom).lt_iff_lt) (fun h a => ?_)
  refine ⟨hornSubface x (projectiveAdFacet T h a).obj,?_,?_⟩
  · rw [hornRange_comp (hornSubface x (projectiveAdFacet T h a).obj)
      (projectiveAdFacet T h a).obj.hom x.val.face.hom rfl,projectiveAdFacet_map,Finset.map_erase]
  · have hleg := hornSubface_boundary_leg d A hA x (projectiveAdFacet T h a) s hy
    exact heq_of_eq (congrArg (fun f => quasiSymmetricPush d f _
      (B.pairing (projectiveAdFacet T h a).obj)) hleg)

theorem hornFacetClass_boundary (s : LowerSet (HornFaceOrder S i)) (τ J : Finset (Fin (S.len+1)))
    (hJ : J ⊆ τ) (n : ℤ) (hn : n+2+k = τ.card)
    (hf : ∀ v ∈ J, ∃ x : HornFaceOrder S i, hornRange x = τ.erase v ∧ x ∈ s) :
    quasiSymmetricBoundary d (hornColimit d A hA s) n (hornFacetClass d A hA s τ J n) =
      hornRidgeClass d A hA s τ J (τ \ J) (n-1) := by
  let G (v w : Fin (S.len+1)) := (faceSign τ v * faceSign (τ.erase v) w) •
    hornFaceSum d A hA s ((τ.erase v).erase w) (n-1)
  have h₁ : quasiSymmetricBoundary d (hornColimit d A hA s) n (hornFacetClass d A hA s τ J n) =
      ∑ v ∈ J, ∑ w ∈ τ.erase v, G v w := by
    change quasiSymmetricDifferential d _ n (hornFacetClass d A hA s τ J n) = _
    rw [hornFacetClass,map_sum]
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨x,hx,hxs⟩ := hf v hv
    have hdeg : (x.val.face.left.len:ℤ)-k = n := by
      have hc := hornRange_card x
      rw [hx,Finset.card_erase_of_mem (hJ hv)] at hc
      have := Finset.card_pos.2 ⟨v,hJ hv⟩
      omega
    rw [map_zsmul]
    change faceSign τ v • quasiSymmetricBoundary d _ n (hornFaceSum d A hA s (τ.erase v) n) = _
    rw [← hx,hornFaceSum_boundary d A hA s x hxs n hdeg,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change _ = (faceSign τ v * faceSign (τ.erase v) w) •
      hornFaceSum d A hA s ((τ.erase v).erase w) (n-1)
    rw [smul_smul,hx]
  have h₂ (v : Fin (S.len+1)) (hv : v ∈ J) :
      ∑ w ∈ τ.erase v, G v w = (∑ w ∈ J.erase v, G v w) + ∑ w ∈ τ \ J, G v w := by
    rw [← Finset.sum_union]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext w
      simp only [Finset.mem_erase,Finset.mem_union,Finset.mem_sdiff]
      constructor
      · rintro ⟨h,hw⟩
        by_cases hwJ : w ∈ J
        · exact Or.inl ⟨h,hwJ⟩
        · exact Or.inr ⟨hw,hwJ⟩
      · rintro (⟨h,hw⟩|⟨hw,hwJ⟩)
        · exact ⟨h,hJ hw⟩
        · exact ⟨fun h => hwJ (h ▸ hv),hw⟩
    · rw [Finset.disjoint_left]
      intro w hw hw'
      exact (Finset.mem_sdiff.1 hw').2 (Finset.mem_of_mem_erase hw)
  have h₃ : ∑ v ∈ J, ∑ w ∈ J.erase v, G v w = 0 := by
    have hs : ∑ v ∈ J, ∑ w ∈ J.erase v, G v w = ∑ p ∈ J.offDiag, G p.1 p.2 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij' (fun p _ => (p.1,p.2)) (fun p _ => ⟨p.1,p.2⟩) ?_ ?_
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      · intro p hp
        rw [Finset.mem_sigma,Finset.mem_erase] at hp
        exact Finset.mem_offDiag.2 ⟨hp.1,hp.2.2,Ne.symm hp.2.1⟩
      · intro p hp
        rw [Finset.mem_offDiag] at hp
        exact Finset.mem_sigma.2 ⟨hp.1,Finset.mem_erase.2 ⟨Ne.symm hp.2.2,hp.2.1⟩⟩
    rw [hs]
    refine Finset.sum_involution (fun p _ => p.swap) (fun p hp => ?_) (fun p hp _ h => ?_)
      (fun p hp => ?_) (fun _ _ => Prod.swap_swap _)
    · rw [Finset.mem_offDiag] at hp
      change G p.1 p.2 + G p.2 p.1 = 0
      simp only [G]
      rw [faceSign_swap τ (hJ hp.1) (hJ hp.2.1) hp.2.2,Finset.erase_right_comm (a:=p.1),
        neg_smul,neg_add_cancel]
    · rw [Finset.mem_offDiag] at hp
      exact hp.2.2 (congrArg Prod.snd h)
    · rw [Finset.mem_offDiag] at hp ⊢
      exact ⟨hp.2.1,hp.1,Ne.symm hp.2.2⟩
  rw [h₁,Finset.sum_congr rfl h₂,Finset.sum_add_distrib,h₃,zero_add]
  rfl

def HornPair (w u : LowerSet (HornFaceOrder S i)) (n : ℤ)
    (φ : QuasiSymmetricStructure d (hornColimit d A hA u) n) : Prop :=
  ∀ h : w ≤ u, ∃ r : RelativeSymmetricStructure d (hornInclusion d A hA h) n,
    quasiOfRelative d r = φ ∧
    HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d r)

theorem hornPair_face (τ : Finset (Fin (S.len+1))) (v : Fin (S.len+1)) (hv : v ∈ τ)
    (x : HornFaceOrder S i) (hx : hornRange x = τ.erase v) (n : ℤ) (hn : n+2+k = τ.card) :
    HornPair d A hA (hornBoundary τ {v}) (hornUnion τ {v}) n
      (hornFacetClass d A hA (hornUnion τ {v}) τ {v} n) := by
  intro hle
  have hdeg : (x.val.face.left.len:ℤ)-k = n := by
    have hc := hornRange_card x
    rw [hx,Finset.card_erase_of_mem hv] at hc
    have := Finset.card_pos.2 ⟨v,hv⟩
    omega
  subst n
  have hU : hornUnion τ {v} = LowerSet.Iic x := by
    ext z
    change (hornRange z ⊆ τ ∧ ∃ w ∈ ({v} : Finset _), w ∉ hornRange z) ↔ z ≤ x
    rw [hornFaceOrder_le_iff,hx,Finset.subset_erase]
    simp only [Finset.mem_singleton,exists_eq_left]
  have hBd : (fun z => z ∈ hornBoundary (i:=i) τ {v}) = strictLowerObjects x := by
    funext z
    apply propext
    change (z ∈ hornUnion τ {v} ∧ z ∈ hornUnion τ (τ \ {v})) ↔ z < x
    rw [hU,mem_hornUnion,LowerSet.mem_Iic_iff,lt_iff_le_not_ge,hornFaceOrder_le_iff x z,hx]
    refine and_congr_right (fun hz => ?_)
    have hzr : hornRange z ⊆ τ.erase v := hx ▸ (hornFaceOrder_le_iff z x).1 hz
    constructor
    · rintro ⟨_,w,hw,hwz⟩ h
      exact hwz (h (by rwa [← Finset.sdiff_singleton_eq_erase]))
    · intro h
      obtain ⟨w,hw,hwz⟩ := Finset.not_subset.1 h
      exact ⟨hzr.trans (Finset.erase_subset _ _),w,by rwa [Finset.sdiff_singleton_eq_erase],hwz⟩
  let E := hornFaceOrderForget.obj x
  let B := A.restrictFace d E
  obtain ⟨c,hc,_,_,p,_,hp,hnd⟩ := hornFace_isPoincare d A hA x
  let y := hornSubface x (projectiveAdTop x.val.face.left)
  have hyx : y = x := hornSubface_top x
  have hyU : y ∈ hornUnion (i:=i) τ {v} := by
    rw [hU,hyx]
    exact LowerSet.mem_Iic_iff.2 le_rfl
  have hI : IsIso (hornLeg d A hA (hornUnion τ {v}) y) := by
    have h := lowerLeg_principal_isIso (hornFaceOrderDiagram d A) (hornOrderLatching d A hA) y
    rw [show LowerSet.Iic y = hornUnion τ {v} by rw [hU,hyx]] at h
    exact h
  let e : B.chain.obj (projectiveAdTop x.val.face.left) ≅ hornColimit d A hA (hornUnion τ {v}) :=
    @asIso _ _ _ _ (hornLeg d A hA (hornUnion τ {v}) y) hI
  have hcomp : ∀ (P : ObjectProperty (HornFaceOrder S i)) (_ : P = strictLowerObjects x)
      (l : Cocone (P.ι ⋙ hornFaceOrderDiagram d A)) (_ : IsColimit l),
      ∃ a : l.pt ≅ c.pt, ∀ t : (properSimplexFaces x.val.face.left).FullSubcategory,
        ∃ h : P (hornSubface x t.obj), l.ι.app ⟨hornSubface x t.obj,h⟩ ≫ a.hom = c.ι.app t := by
    intro P hP l hl
    subst P
    let q := hornProperFaceEquiv x
    let K := (strictLowerObjects x).ι ⋙ hornFaceOrderDiagram d A
    let α : q.functor ⋙ K ≅ projectiveAdBoundaryDiagram d B := eqToIso (hornLatchingDiagram_eq d A x)
    let hb := (IsColimit.precomposeInvEquiv α (l.whisker q.functor)).symm (hl.whiskerEquivalence q)
    let a := hb.coconePointUniqueUpToIso hc
    refine ⟨a,fun t => ⟨(q.functor.obj t).property,?_⟩⟩
    have hf := IsColimit.comp_coconePointUniqueUpToIso_hom hb hc t
    have hα : α.inv.app t = 𝟙 _ := by
      change (eqToHom (hornLatchingDiagram_eq d A x).symm).app t = 𝟙 _
      rw [eqToHom_app]
      rfl
    change (α.inv.app t ≫ l.ι.app (q.functor.obj t)) ≫ a.hom = c.ι.app t at hf
    rw [hα] at hf
    exact (congrArg (fun m => m ≫ a.hom) (Category.id_comp _)).symm.trans hf
  obtain ⟨a,ha⟩ := hcomp _ hBd (lowerSetCocone _ (hornOrderLatching d A hA) (hornBoundary τ {v}))
    (lowerSetCocone_isColimit _ _ _)
  have hg : hornInclusion d A hA hle =
      a.hom ≫ hc.desc (projectiveAdBoundaryCocone d B) ≫ e.hom := by
    apply lowerColimit_hom_ext
    intro z hz
    have hzx : z < x := (congrFun hBd z).mp hz
    obtain ⟨t,rfl⟩ : ∃ t : (properSimplexFaces x.val.face.left).FullSubcategory,
        hornSubface x t.obj = z := by
      let q := hornProperFaceEquiv x
      let z' : (strictLowerObjects x).FullSubcategory := ⟨z,hzx⟩
      exact ⟨q.inverse.obj z',
        le_antisymm (leOfHom (q.counitIso.app z').hom.hom) (leOfHom (q.counitIso.app z').inv.hom)⟩
    obtain ⟨h,ht⟩ := ha t
    rw [lowerLeg_inclusion _ _ hle hz]
    have hleg : lowerLeg (hornFaceOrderDiagram d A) (hornOrderLatching d A hA) (hornBoundary τ {v})
        (hornSubface x t.obj) ≫ a.hom = c.ι.app t := by
      rw [lowerLeg,dite_eq_left hz]
      exact ht
    rw [← Category.assoc,hleg]
    exact (hornSubface_boundary_leg d A hA x t (hornUnion τ {v}) hyU).symm.trans
      ((congrArg (fun m => m ≫ e.hom) (hc.fac (projectiveAdBoundaryCocone d B) t).symm).trans
        (Category.assoc _ _ _))
  obtain ⟨q,hq,_,hqe⟩ := relativeEquivalence_transport d a e hg p
    (by
      obtain ⟨r,hr⟩ := hnd.2
      exact ⟨r,HomologicalComplex.Hom.ext (funext hr)⟩)
  obtain ⟨q',hq',hqe'⟩ := relativeEquivalence_sign d q hqe (faceSign τ v) (faceSign_eq τ v)
  refine ⟨q',?_,hqe'⟩
  have hy : τ.erase v = hornRange y := by rw [hyx,hx]
  rw [hq',hq,hp,hornFacetClass,Finset.sum_singleton,hy,hornFaceSum_single]
  exact congrArg (fun z => faceSign τ v • quasiSymmetricPush d (hornLeg d A hA (hornUnion τ {v}) y) _ z)
    (eq_of_heq (quasiAtDegree_heq d (A.pairing (hornFaceOrderForget.obj y)) rfl)).symm

theorem hornPair_glue (a b c : LowerSet (HornFaceOrder S i)) (m : ℤ)
    (φ₁ : QuasiSymmetricStructure d (hornColimit d A hA a) (m+1))
    (φ₂ : QuasiSymmetricStructure d (hornColimit d A hA b) (m+1))
    (ψ : QuasiSymmetricStructure d (hornColimit d A hA (a ⊓ b)) m)
    (h₁ : HornPair d A hA (a ⊓ (b ⊔ c)) a (m+1) φ₁)
    (h₂ : HornPair d A hA (b ⊓ (a ⊔ c)) b (m+1) φ₂)
    (h₃ : HornPair d A hA (a ⊓ b ⊓ c) (a ⊓ b) m ψ)
    (β : GradedPairing d (hornColimit d A hA (a ⊓ c)) m)
    (hβ : ∀ t : GradingIndex m,
      pairingBoundary d (hornColimit d A hA a) (m+1) φ₁.1 ⟨t.val,by have := t.property; omega⟩ =
        pushPairing d (hornInclusion d A hA (inf_le_left : a ⊓ b ≤ a)) m ψ.1 t +
          pushPairing d (hornInclusion d A hA (inf_le_left : a ⊓ c ≤ a)) m β t)
    (φ : QuasiSymmetricStructure d (hornColimit d A hA (a ⊔ b)) (m+1))
    (hφ : φ = quasiSymmetricPush d (hornInclusion d A hA (le_sup_left : a ≤ a ⊔ b)) (m+1) φ₁ +
      quasiSymmetricPush d (hornInclusion d A hA (le_sup_right : b ≤ a ⊔ b)) (m+1) φ₂)
    (bd : QuasiSymmetricStructure d (hornColimit d A hA ((a ⊔ b) ⊓ c)) (m+1-1))
    (hbd : quasiSymmetricBoundary d (hornColimit d A hA (a ⊔ b)) (m+1) φ =
      quasiSymmetricPush d (hornInclusion d A hA (inf_le_left : (a ⊔ b) ⊓ c ≤ a ⊔ b)) (m+1-1) bd) :
    HornPair d A hA ((a ⊔ b) ⊓ c) (a ⊔ b) (m+1) φ := by
  intro hL
  have ιc {s t w : LowerSet (HornFaceOrder S i)} (h : s ≤ t) (h' : t ≤ w) :
      hornInclusion d A hA h ≫ hornInclusion d A hA h' = hornInclusion d A hA (h.trans h') :=
    lowerInclusion_comp _ _ h h'
  have hsplit {s t : LowerSet (HornFaceOrder S i)} (h : s ≤ t) :=
    splitChainQuotient (hornInclusion d A hA h) (hornInclusion_split d A hA h)
  have hzero : quasiSymmetricBoundary d (hornColimit d A hA (a ⊔ b)) (m+1-1)
      (quasiSymmetricBoundary d (hornColimit d A hA (a ⊔ b)) (m+1) φ) = 0 := by
    obtain ⟨r₁,hr₁,_⟩ := h₁ inf_le_left
    obtain ⟨r₂,hr₂,_⟩ := h₂ inf_le_left
    rw [hφ,← hr₁,← hr₂]
    change quasiSymmetricBoundary d _ _ (quasiSymmetricDifferential d _ (m+1) (_ + _)) = 0
    rw [map_add]
    change quasiSymmetricBoundary d _ _ (quasiSymmetricBoundary d _ _ (quasiSymmetricPush d _ _ _) +
      quasiSymmetricBoundary d _ _ (quasiSymmetricPush d _ _ _)) = 0
    rw [quasiSymmetricBoundary_push,quasiSymmetricBoundary_push,quasiSymmetricBoundary_ofRelative,
      quasiSymmetricBoundary_ofRelative]
    change quasiSymmetricDifferential d _ (m+1-1) (_ + _) = 0
    rw [map_add]
    change quasiSymmetricBoundary d _ _ (quasiSymmetricPush d _ _ (quasiSymmetricPush d _ _ _)) +
      quasiSymmetricBoundary d _ _ (quasiSymmetricPush d _ _ (quasiSymmetricPush d _ _ _)) = 0
    simp only [quasiSymmetricBoundary_push,quasiSymmetricBoundary_ofSymmetric,map_zero,add_zero]
  have hc : quasiSymmetricBoundary d (hornColimit d A hA ((a ⊔ b) ⊓ c)) (m+1-1) bd = 0 := by
    apply quasiSymmetricPush_injective_of_split d (hornInclusion d A hA hL)
      (hornInclusion_split d A hA hL)
    rw [← quasiSymmetricBoundary_push,← hbd,map_zero]
    exact hzero
  have hbd' : quasiSymmetricBoundary d (hornColimit d A hA (a ⊔ b)) (m+1) φ =
      quasiSymmetricPush d (hornInclusion d A hA hL) (m+1-1)
        (quasiOfSymmetric d (symmetricOfQuasi d bd hc)) := hbd
  let r := relativeOfQuasi d _ (hornInclusion d A hA hL) (m+1) (symmetricOfQuasi d bd hc) φ hbd'
  have hr : quasiOfRelative d r = φ := quasiOfRelative_relativeOfQuasi d _ _ _ _ _ _
  refine ⟨r,hr,?_⟩
  obtain ⟨r₁,hr₁,he₁⟩ := h₁ inf_le_left
  obtain ⟨r₂,hr₂,he₂⟩ := h₂ inf_le_left
  obtain ⟨s,hs,hes⟩ := h₃ inf_le_left
  have hN₁ : a ⊓ c ≤ a ⊓ (b ⊔ c) := inf_le_inf_left a le_sup_right
  have hUB : a ⊓ b ≤ a ⊓ (b ⊔ c) := inf_le_inf_left a le_sup_left
  have hKU : a ⊓ b ⊓ c ≤ a ⊓ b := inf_le_left
  have hKN : a ⊓ b ⊓ c ≤ a ⊓ c := inf_le_inf_right c inf_le_left
  have hYa : a ≤ a ⊔ b := le_sup_left
  have hYb : b ≤ a ⊔ b := le_sup_right
  have hUa : a ⊓ b ≤ a := inf_le_left
  have hUb : a ⊓ b ≤ b := inf_le_right
  have hNa : a ⊓ c ≤ a := inf_le_left
  have haZ : a ≤ a ⊔ (b ⊓ c) := le_sup_left
  have hLZ : (a ⊔ b) ⊓ c ≤ a ⊔ (b ⊓ c) := by
    rw [inf_sup_right]
    exact sup_le_sup inf_le_left le_rfl
  have hZY : a ⊔ (b ⊓ c) ≤ a ⊔ b := sup_le_sup le_rfl inf_le_left
  have hBZ : b ⊓ (a ⊔ c) ≤ a ⊔ (b ⊓ c) := by
    rw [inf_sup_left]
    exact sup_le_sup inf_le_right le_rfl
  have hNL : a ⊓ c ≤ (a ⊔ b) ⊓ c := inf_le_inf_right c le_sup_left
  obtain ⟨_,⟨PY⟩⟩ := lowerColimit_isPushout (hornFaceOrderDiagram d A) (hornOrderLatching d A hA)
    (w:=a ⊓ b) (s:=a) (t:=b) (z:=a ⊔ b) rfl rfl hUa hUb hYa hYb
  let SU := hsplit hUa
  obtain ⟨qY,hqY,⟨Sy⟩⟩ := splitPushoutRight_quotient SU.split _ PY (hornInclusion_split d A hA hYb)
  change hornInclusion d A hA hYa ≫ qY = SU.projection at hqY
  have eB₁ : a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := inf_sup_left a b c
  have eK : a ⊓ b ⊓ c = (a ⊓ b) ⊓ (a ⊓ c) := by
    rw [inf_inf_inf_comm,inf_idem,← inf_assoc]
  obtain ⟨_,⟨PB⟩⟩ := lowerColimit_isPushout (hornFaceOrderDiagram d A) (hornOrderLatching d A hA)
    (w:=a ⊓ b ⊓ c) (s:=a ⊓ b) (t:=a ⊓ c) (z:=a ⊓ (b ⊔ c)) eK eB₁ hKU hKN hUB hN₁
  let SK := hsplit hKU
  obtain ⟨qB,hqB,⟨SB⟩⟩ := splitPushoutRight_quotient SK.split _ PB (hornInclusion_split d A hA hN₁)
  change hornInclusion d A hA hUB ≫ qB = SK.projection at hqB
  let S₁ := hsplit (inf_le_left : a ⊓ (b ⊔ c) ≤ a)
  let SN := hsplit hNa
  have eN : hornInclusion d A hA hN₁ ≫ hornInclusion d A hA (inf_le_left : a ⊓ (b ⊔ c) ≤ a) =
      hornInclusion d A hA hNa := ιc _ _
  obtain ⟨l,b₁,hl,hb₁,⟨Sv⟩⟩ := splitNestedQuotient SB S₁.split (show DegreewiseSplit (hornInclusion d A hA hN₁ ≫
      hornInclusion d A hA (inf_le_left : a ⊓ (b ⊔ c) ≤ a)) SN.projection by rw [eN]; exact SN.split)
  have eZ : a ⊔ (b ⊓ c) = a ⊔ ((a ⊔ b) ⊓ c) := by
    rw [inf_sup_right,← sup_assoc,sup_eq_left.2 (inf_le_left : a ⊓ c ≤ a)]
  have eNL : a ⊓ c = a ⊓ ((a ⊔ b) ⊓ c) := by
    rw [← inf_assoc,inf_sup_self]
  obtain ⟨_,⟨PZ⟩⟩ := lowerColimit_isPushout (hornFaceOrderDiagram d A) (hornOrderLatching d A hA)
    (w:=a ⊓ c) (s:=a) (t:=(a ⊔ b) ⊓ c) (z:=a ⊔ (b ⊓ c)) eNL eZ hNa hNL haZ hLZ
  obtain ⟨zm,hzm,⟨Sz⟩⟩ := splitPushoutRight_quotient SN.split _ PZ (hornInclusion_split d A hA hLZ)
  change hornInclusion d A hA haZ ≫ zm = SN.projection at hzm
  have eY : a ⊔ b = b ⊔ (a ⊔ (b ⊓ c)) := by
    rw [sup_left_comm,sup_eq_left.2 (inf_le_left : b ⊓ c ≤ b)]
  have eB₂ : b ⊓ (a ⊔ c) = b ⊓ (a ⊔ (b ⊓ c)) := by
    rw [inf_sup_left,inf_sup_left,← inf_assoc,inf_idem]
  obtain ⟨_,⟨PW⟩⟩ := lowerColimit_isPushout (hornFaceOrderDiagram d A) (hornOrderLatching d A hA)
    (w:=b ⊓ (a ⊔ c)) (s:=b) (t:=a ⊔ (b ⊓ c)) (z:=a ⊔ b) eB₂ eY inf_le_left hBZ hYb hZY
  let S₂ := hsplit (inf_le_left : b ⊓ (a ⊔ c) ≤ b)
  obtain ⟨yr,hyr,⟨Sr₂⟩⟩ := splitPushoutRight_quotient S₂.split _ PW (hornInclusion_split d A hA hZY)
  change hornInclusion d A hA hYb ≫ yr = S₂.projection at hyr
  let SL := hsplit hL
  have eL : hornInclusion d A hA hLZ ≫ hornInclusion d A hA hZY = hornInclusion d A hA hL := ιc _ _
  obtain ⟨g,b₂,hg,hb₂,⟨Sr⟩⟩ := splitNestedQuotient Sz Sr₂ (show DegreewiseSplit (hornInclusion d A hA hLZ ≫
      hornInclusion d A hA hZY) SL.projection by rw [eL]; exact SL.split)
  change zm ≫ g = hornInclusion d A hA hZY ≫ SL.projection at hg
  have hp₁ : hornInclusion d A hA hYa ≫ SL.projection = SN.projection ≫ g := by
    have e : hornInclusion d A hA haZ ≫ hornInclusion d A hA hZY = hornInclusion d A hA hYa := ιc _ _
    rw [← e,Category.assoc,← hg,← Category.assoc,hzm]
  have hp₂ : hornInclusion d A hA hYb ≫ SL.projection ≫ b₂ = S₂.projection := by rw [hb₂,hyr]
  have hu : hornInclusion d A hA hUB ≫ hornInclusion d A hA (inf_le_left : a ⊓ (b ⊔ c) ≤ a) =
      hornInclusion d A hA hUa := ιc _ _
  have hv : hornInclusion d A hA hUa ≫ SN.projection = SK.projection ≫ l := by
    rw [← hu,Category.assoc,← hl,← Category.assoc,hqB]
  have hθ : r.leading = pushPairing d (hornInclusion d A hA hYa) (m+1) r₁.leading +
      pushPairing d (hornInclusion d A hA hYb) (m+1) r₂.leading := by
    have h := congrArg Prod.fst (hr.trans hφ)
    rw [← hr₁,← hr₂] at h
    exact h
  have hb (t : GradingIndex m) :
      r₁.boundaryStructure.leading ⟨t.val,by have _ht := t.property; omega⟩ ≫
        (hornInclusion d A hA (inf_le_left : a ⊓ (b ⊔ c) ≤ a) ≫ SN.projection).f t.val.2 =
      pushPairing d (hornInclusion d A hA hUB) m s.leading t ≫
        (hornInclusion d A hA (inf_le_left : a ⊓ (b ⊔ c) ≤ a) ≫ SN.projection).f t.val.2 := by
    let f₁ := hornInclusion d A hA (inf_le_left : a ⊓ (b ⊔ c) ≤ a)
    have hspl : IsSplitMono (f₁.f t.val.1) := hornInclusion_split d A hA _ _
    obtain ⟨ρ,hρ⟩ := hspl.exists_splitMono
    have hepi : projectiveAdjoint d ρ ≫ projectiveAdjoint d (f₁.f t.val.1) = 𝟙 _ := by
      rw [← projectiveAdjoint_comp,hρ,projectiveAdjoint_id]
    have hcancel {Z : Karoubi C} (x y : projectiveDualObj d
          ((hornColimit d A hA (a ⊓ (b ⊔ c))).X t.val.1) ⟶ Z)
        (h : projectiveAdjoint d (f₁.f t.val.1) ≫ x = projectiveAdjoint d (f₁.f t.val.1) ≫ y) :
        x = y := by
      have h' := congrArg (fun w => projectiveAdjoint d ρ ≫ w) h
      simpa only [← Category.assoc,hepi,Category.id_comp] using h'
    apply hcancel
    have h₄ : projectiveAdjoint d (f₁.f t.val.1) ≫
          r₁.boundaryStructure.leading ⟨t.val,by have _ht := t.property; omega⟩ ≫ f₁.f t.val.2 =
        pairingBoundary d (hornColimit d A hA a) (m+1) φ₁.1
          ⟨t.val,by have _ht := t.property; omega⟩ := by
      rw [← hr₁]
      exact (congrFun r₁.leadingBoundary ⟨t.val,by have _ht := t.property; omega⟩).symm
    have h₅ : projectiveAdjoint d (f₁.f t.val.1) ≫
          pushPairing d (hornInclusion d A hA hUB) m s.leading t ≫ f₁.f t.val.2 =
        pushPairing d (hornInclusion d A hA hUa) m ψ.1 t := by
      have hsl : s.leading = ψ.1 := congrArg Prod.fst hs
      rw [← hu,pushPairing_comp,hsl]
      rfl
    have h₆ : pushPairing d (hornInclusion d A hA hNa) m β t ≫ SN.projection.f t.val.2 = 0 := by
      change (projectiveAdjoint d ((hornInclusion d A hA hNa).f t.val.1) ≫ β t ≫
        (hornInclusion d A hA hNa).f t.val.2) ≫ SN.projection.f t.val.2 = 0
      have h0 : (hornInclusion d A hA hNa).f t.val.2 ≫ SN.projection.f t.val.2 = 0 :=
        SN.split.inclusion_projection _
      rw [Category.assoc,Category.assoc,h0,comp_zero,comp_zero]
    change projectiveAdjoint d (f₁.f t.val.1) ≫
        r₁.boundaryStructure.leading ⟨t.val,by have _ht := t.property; omega⟩ ≫
          f₁.f t.val.2 ≫ SN.projection.f t.val.2 =
      projectiveAdjoint d (f₁.f t.val.1) ≫ pushPairing d (hornInclusion d A hA hUB) m s.leading t ≫
          f₁.f t.val.2 ≫ SN.projection.f t.val.2
    have h₇ := congrArg (fun w => w ≫ SN.projection.f t.val.2) (h₄.trans (hβ t))
    have h₈ := congrArg (fun w => w ≫ SN.projection.f t.val.2) h₅
    simp only [add_comp,Category.assoc] at h₇ h₈ h₆
    rw [h₇,h₈,h₆,add_zero]
  have hnd := relativeGluing_nondegenerate d SL.split (Y₁:=hornColimit d A hA a)
    (Y₂:=hornColimit d A hA b) Sy Sr SU.split S₁.split S₂.split SK.split Sv r r₁ r₂ s
    (hornInclusion d A hA hUB) hu hv hb₁ hb he₁ he₂ hes hqY hp₁ hp₂ hθ
  obtain ⟨e,he⟩ := hnd.2
  exact ⟨e,HomologicalComplex.Hom.ext (funext he)⟩

theorem hornPair_facetUnion (J τ : Finset (Fin (S.len+1))) (hJ : J.Nonempty) (hJτ : J ⊆ τ)
    (hne : J ≠ τ) (hf : ∀ v ∈ J, ∃ x : HornFaceOrder S i, hornRange x = τ.erase v)
    (n : ℤ) (hn : n+2+k = τ.card) :
    HornPair d A hA (hornBoundary τ J) (hornUnion τ J) n
      (hornFacetClass d A hA (hornUnion τ J) τ J n) := by
  induction J using Finset.induction_on generalizing τ n with
  | empty => exact (Finset.not_nonempty_empty hJ).elim
  | insert v J hv ih =>
    have hvτ : v ∈ τ := hJτ (Finset.mem_insert_self _ _)
    have hJsub : J ⊆ τ := (Finset.subset_insert _ _).trans hJτ
    obtain ⟨xv,hxv⟩ := hf v (Finset.mem_insert_self _ _)
    rcases J.eq_empty_or_nonempty with rfl | hJne
    · exact hornPair_face d A hA τ v hvτ xv hxv n hn
    obtain ⟨u,huτ,huJ⟩ : ∃ u ∈ τ, u ∉ insert v J := by
      by_contra h
      apply hne
      refine Finset.Subset.antisymm hJτ (fun w hw => ?_)
      by_contra hwJ
      exact h ⟨w,hw,hwJ⟩
    have huv : u ≠ v := fun h => huJ (h ▸ Finset.mem_insert_self _ _)
    have huJ' : u ∉ J := fun h => huJ (Finset.mem_insert_of_mem h)
    have hf' : ∀ w ∈ J, ∃ x : HornFaceOrder S i, hornRange x = τ.erase w :=
      fun w hw => hf w (Finset.mem_insert_of_mem hw)
    have hJev : J ⊆ τ.erase v := fun w hw =>
      Finset.mem_erase.2 ⟨fun h => hv (h ▸ hw),hJsub hw⟩
    have hfv : ∀ w ∈ J, ∃ x : HornFaceOrder S i, hornRange x = (τ.erase v).erase w := by
      intro w hw
      obtain ⟨x,hx⟩ := hf' w hw
      refine hornRange_subface x ?_ ⟨u,Finset.mem_erase.2 ⟨fun h => huJ' (h ▸ hw),
        Finset.mem_erase.2 ⟨huv,huτ⟩⟩⟩
      rw [hx,Finset.erase_right_comm]
      exact Finset.erase_subset _ _
    have hcard : (τ.erase v).card+1 = τ.card := Finset.card_erase_add_one hvτ
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1,by omega⟩
    let K := τ \ insert v J
    let a := hornUnion (i:=i) τ J
    let b := hornUnion (i:=i) τ {v}
    let c := hornUnion (i:=i) τ K
    have eY : hornUnion (i:=i) τ (insert v J) = a ⊔ b := by
      rw [Finset.insert_eq,Finset.union_comm,hornUnion_union]
    have eJ : τ \ J = {v} ∪ K := by
      ext w
      simp only [K,Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton,Finset.mem_insert,not_or]
      constructor
      · rintro ⟨hw,hwJ⟩
        by_cases h : w = v
        · exact Or.inl h
        · exact Or.inr ⟨hw,h,hwJ⟩
      · rintro (rfl|⟨hw,_,hwJ⟩)
        · exact ⟨hvτ,hv⟩
        · exact ⟨hw,hwJ⟩
    have eV : τ \ {v} = J ∪ K := by
      ext w
      simp only [K,Finset.mem_union,Finset.mem_sdiff,Finset.mem_singleton,Finset.mem_insert,not_or]
      constructor
      · rintro ⟨hw,hwv⟩
        by_cases h : w ∈ J
        · exact Or.inl h
        · exact Or.inr ⟨hw,hwv,h⟩
      · rintro (h|⟨hw,hwv,_⟩)
        · exact ⟨hJsub h,fun e => hv (e ▸ h)⟩
        · exact ⟨hw,hwv⟩
    have eA : hornBoundary (i:=i) τ J = a ⊓ (b ⊔ c) := by
      change a ⊓ hornUnion τ (τ \ J) = _
      rw [eJ,hornUnion_union]
    have eB : hornBoundary (i:=i) τ {v} = b ⊓ (a ⊔ c) := by
      change b ⊓ hornUnion τ (τ \ {v}) = _
      rw [eV,hornUnion_union]
    have eU : hornUnion (i:=i) (τ.erase v) J = a ⊓ b := hornUnion_erase _ _ _
    have eK : τ.erase v \ J = K := by
      ext w
      simp only [K,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert,not_or]
      tauto
    have eUK : hornBoundary (i:=i) (τ.erase v) J = a ⊓ b ⊓ c := by
      have e : hornUnion (i:=i) (τ.erase v) K = c ⊓ b := hornUnion_erase _ _ _
      change hornUnion (τ.erase v) J ⊓ hornUnion (τ.erase v) (τ.erase v \ J) = _
      rw [eK,eU,e,inf_comm c b,← inf_assoc,inf_assoc a b b,inf_idem]
    have eL : hornBoundary (i:=i) τ (insert v J) = (a ⊔ b) ⊓ c := by
      change hornUnion τ (insert v J) ⊓ c = _
      rw [eY]
    have h₁ := ih τ hJne hJsub (fun h => huJ' (h ▸ huτ)) hf' (m+1) hn
    rw [eA] at h₁
    have h₂ := hornPair_face d A hA τ v hvτ xv hxv (m+1) hn
    rw [eB] at h₂
    have h₃ := ih (τ.erase v) hJne hJev
      (fun h => huJ' (h ▸ Finset.mem_erase.2 ⟨huv,huτ⟩)) hfv m (by omega)
    rw [eUK,eU] at h₃
    have h₄ : HornPair d A hA (a ⊓ b ⊓ c) (a ⊓ b) m
        ((-faceSign τ v) • hornFacetClass d A hA (a ⊓ b) (τ.erase v) J m) := by
      intro h
      obtain ⟨r,hr,he⟩ := h₃ h
      obtain ⟨r',hr',he'⟩ := relativeEquivalence_sign d r he (-faceSign τ v)
        (by rcases faceSign_eq τ v with h | h <;> simp [h])
      exact ⟨r',hr'.trans (congrArg _ hr),he'⟩
    have hmemA : ∀ w ∈ J, ∀ x : HornFaceOrder S i, hornRange x = τ.erase w → x ∈ a := by
      intro w hw x hx
      refine (mem_hornUnion _ _ _).2 ⟨hx ▸ Finset.erase_subset _ _,w,hw,?_⟩
      rw [hx]
      exact Finset.notMem_erase _ _
    have hmemB : ∀ x : HornFaceOrder S i, hornRange x = τ.erase v → x ∈ b := by
      intro x hx
      refine (mem_hornUnion _ _ _).2 ⟨hx ▸ Finset.erase_subset _ _,v,Finset.mem_singleton_self _,?_⟩
      rw [hx]
      exact Finset.notMem_erase _ _
    have hmemR : ∀ (s : Finset (Fin (S.len+1))) (w z : Fin (S.len+1)), w ∈ s → ∀ x : HornFaceOrder S i,
        hornRange x = (τ.erase w).erase z → x ∈ hornUnion τ s := by
      intro s w z hw x hx
      refine (mem_hornUnion _ _ _).2
        ⟨hx ▸ (Finset.erase_subset _ _).trans (Finset.erase_subset _ _),w,hw,?_⟩
      rw [hx,Finset.erase_right_comm]
      exact Finset.notMem_erase _ _
    have hmemR' : ∀ (s : Finset (Fin (S.len+1))) (w z : Fin (S.len+1)), z ∈ s → ∀ x : HornFaceOrder S i,
        hornRange x = (τ.erase w).erase z → x ∈ hornUnion τ s := by
      intro s w z hz x hx
      rw [Finset.erase_right_comm] at hx
      exact hmemR s z w hz x hx
    have h₂' : HornPair d A hA (b ⊓ (a ⊔ c)) b (m+1)
        (faceSign τ v • hornFaceSum d A hA b (τ.erase v) (m+1)) := by
      have e : hornFacetClass d A hA b τ {v} (m+1) =
          faceSign τ v • hornFaceSum d A hA b (τ.erase v) (m+1) := by
        rw [hornFacetClass,Finset.sum_singleton]
      rw [← e]
      exact h₂
    let β' := hornRidgeClass d A hA (a ⊓ c) τ J K (m+1-1)
    rw [eY,eL]
    refine hornPair_glue d A hA a b c m (hornFacetClass d A hA a τ J (m+1)) _ _ h₁ h₂' h₄
      (fun t => β'.1 ⟨t.val,by have := t.property; omega⟩) (fun t => ?_) _ ?_
      (hornRidgeClass d A hA ((a ⊔ b) ⊓ c) τ (insert v J) K (m+1-1)) ?_
    · have hb := congrArg Prod.fst (hornFacetClass_boundary d A hA a τ J hJsub (m+1) hn
        (fun w hw => by
          obtain ⟨x,hx⟩ := hf' w hw
          exact ⟨x,hx,hmemA w hw x hx⟩))
      have hsum : hornRidgeClass d A hA a τ J (τ \ J) (m+1-1) =
          quasiSymmetricPush d (hornInclusion d A hA (inf_le_left : a ⊓ b ≤ a)) (m+1-1)
            ((-faceSign τ v) • hornFacetClass d A hA (a ⊓ b) (τ.erase v) J (m+1-1)) +
          quasiSymmetricPush d (hornInclusion d A hA (inf_le_left : a ⊓ c ≤ a)) (m+1-1) β' := by
        have hvK : Disjoint ({v} : Finset (Fin (S.len+1))) K := by
          rw [Finset.disjoint_singleton_left]
          exact fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_insert_self _ _)
        have e₁ : hornRidgeClass d A hA a τ J (τ \ J) (m+1-1) =
            hornRidgeClass d A hA a τ J {v} (m+1-1) + hornRidgeClass d A hA a τ J K (m+1-1) := by
          rw [eJ]
          unfold hornRidgeClass
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun w _ => Finset.sum_union hvK)
        have e₂ : hornRidgeClass d A hA a τ J K (m+1-1) =
            quasiSymmetricPush d (hornInclusion d A hA (inf_le_left : a ⊓ c ≤ a)) (m+1-1) β' :=
          (hornRidgeClass_inclusion d A hA _ τ J K _ (fun w hw z hz x hx =>
            LowerSet.mem_inf_iff.2 ⟨hmemR J w z hw x hx,hmemR' K w z hz x hx⟩)).symm
        have e₃ : hornRidgeClass d A hA a τ J {v} (m+1-1) =
            (-faceSign τ v) • hornFacetClass d A hA a (τ.erase v) J (m+1-1) := by
          unfold hornRidgeClass hornFacetClass
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro w hw
          rw [Finset.sum_singleton,smul_smul,faceSign_swap τ (hJsub hw) hvτ (fun h => hv (h ▸ hw)),
            Finset.erase_right_comm,neg_mul]
        have e₄ : quasiSymmetricPush d (hornInclusion d A hA (inf_le_left : a ⊓ b ≤ a)) (m+1-1)
              (hornFacetClass d A hA (a ⊓ b) (τ.erase v) J (m+1-1)) =
            hornFacetClass d A hA a (τ.erase v) J (m+1-1) := by
          refine hornFacetClass_inclusion d A hA _ _ _ _ (fun w hw x hx => ?_)
          exact LowerSet.mem_inf_iff.2 ⟨hmemR J w v hw x (hx.trans Finset.erase_right_comm),
            hmemR' {v} w v (Finset.mem_singleton_self _) x (hx.trans Finset.erase_right_comm)⟩
        rw [e₁,e₂,e₃,map_zsmul,e₄]
      have hlead := congrFun (hb.trans (congrArg Prod.fst hsum)) ⟨t.val,by have := t.property; omega⟩
      refine hlead.trans ?_
      have e : (hornFacetClass d A hA (a ⊓ b) (τ.erase v) J (m+1-1)).1
          ⟨t.val,by have := t.property; omega⟩ =
          (hornFacetClass d A hA (a ⊓ b) (τ.erase v) J m).1 t :=
        eq_of_heq (hornFacetClass_leading d A hA _ _ _ (by omega) _ _ rfl)
      change projectiveAdjoint d ((hornInclusion d A hA (inf_le_left : a ⊓ b ≤ a)).f t.val.1) ≫
          ((-faceSign τ v) • (hornFacetClass d A hA (a ⊓ b) (τ.erase v) J (m+1-1)).1
            ⟨t.val,by have := t.property; omega⟩) ≫
          (hornInclusion d A hA (inf_le_left : a ⊓ b ≤ a)).f t.val.2 +
        pushPairing d (hornInclusion d A hA (inf_le_left : a ⊓ c ≤ a)) (m+1-1) β'.1
          ⟨t.val,by have := t.property; omega⟩ =
        projectiveAdjoint d ((hornInclusion d A hA (inf_le_left : a ⊓ b ≤ a)).f t.val.1) ≫
          ((-faceSign τ v) • (hornFacetClass d A hA (a ⊓ b) (τ.erase v) J m).1 t) ≫
          (hornInclusion d A hA (inf_le_left : a ⊓ b ≤ a)).f t.val.2 +
        pushPairing d (hornInclusion d A hA (inf_le_left : a ⊓ c ≤ a)) m
          (fun t => β'.1 ⟨t.val,by have := t.property; omega⟩) t
      rw [e]
      rfl
    · rw [hornFacetClass_inclusion d A hA _ τ J _ hmemA,map_zsmul,
        hornFaceSum_inclusion d A hA _ _ _ hmemB,hornFacetClass,hornFacetClass,
        Finset.sum_insert hv]
      exact add_comm _ _
    · rw [hornFacetClass_boundary d A hA (a ⊔ b) τ (insert v J) hJτ (m+1) hn (fun w hw => by
        obtain ⟨x,hx⟩ := hf w hw
        refine ⟨x,hx,LowerSet.mem_sup_iff.2 ?_⟩
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact Or.inr (hmemB x hx)
        · exact Or.inl (hmemA w hw x hx))]
      refine (hornRidgeClass_inclusion d A hA _ τ (insert v J) K _ (fun w hw z hz x hx => ?_)).symm
      refine LowerSet.mem_inf_iff.2 ⟨LowerSet.mem_sup_iff.2 ?_,hmemR' K w z hz x hx⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Or.inr (hmemR {w} w z (Finset.mem_singleton_self _) x hx)
      · exact Or.inl (hmemR J w z hw x hx)

end FacetUnions

section Filler

variable [HasFiniteBiproducts C] {k : ℤ} {S : SemiSimplexCategory} {i : Fin (S.len+1)}

private theorem overMap_homEquiv {P Q : SemiSimplexCategory} (g : P ⟶ Q) (u : Over P)
    (w : Fin (u.left.len+1)) : SemiSimplexCategory.homEquiv ((Over.map g).obj u).hom w =
      SemiSimplexCategory.homEquiv g (SemiSimplexCategory.homEquiv u.hom w) := by
  rw [Over.map_obj_hom,SemiSimplexCategory.homEquiv_comp]
  rfl

private abbrev HornExtensionData (W : ProjectiveChain (C:=C)) (n : ℤ) :=
  Σ' (X : ProjectiveChain (C:=C)) (_ : X ⟶ W), QuasiSymmetricStructure d X n

omit [HasFiniteBiproducts C] in
private theorem extensionData_map {W : ProjectiveChain (C:=C)} {n : ℤ}
    {x y : HornExtensionData d W n} (h : x = y) :
    ∃ e : x.1 = y.1, x.2.1 = eqToHom e ≫ y.2.1 ∧ HEq x.2.2 y.2.2 := by
  subst y
  exact ⟨rfl,(Category.id_comp _).symm,HEq.rfl⟩

omit [HasFiniteBiproducts C] in
private theorem splitMono_of_factor {X Y W : ProjectiveChain (C:=C)} (g : X ⟶ Y) (a : X ⟶ W)
    (b : Y ⟶ W) (h : g ≫ b = a) (j : ℤ) (ha : IsSplitMono (a.f j)) : IsSplitMono (g.f j) := by
  obtain ⟨r,hr⟩ := ha.exists_splitMono
  refine ⟨⟨b.f j ≫ r,?_⟩⟩
  rw [← Category.assoc,← HomologicalComplex.comp_f,h,hr]

private theorem horn_surjective_pos (h : 0 < S.len) (A : ProjectiveHornData d k S i)
    (hA : A.IsHorn d) : ∃ B : ProjectiveAd d k S, B.val.toHorn d i = A := by
  let J : Finset (Fin (S.len+1)) := Finset.univ.erase i
  let n : ℤ := (S.len:ℤ)-k-1
  have hJcard : J.card = S.len := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    omega
  have hJne : J.Nonempty := Finset.card_pos.1 (by omega)
  have hJuniv : J ≠ Finset.univ := fun e => Finset.notMem_erase i Finset.univ (by change i ∈ J; rw [e]; exact Finset.mem_univ i)
  have hfacet (v : Fin (S.len+1)) := projectiveAdFacet_map S h v
  have hfaces : ∀ v ∈ J, ∃ x : HornFaceOrder S i, hornRange x = Finset.univ.erase v := by
    intro v hv
    exact ⟨⟨⟨(projectiveAdFacet S h v).obj⟩,hornFaces_facet h (Finset.ne_of_mem_erase hv)⟩,hfacet v⟩
  have hn : n+2+k = (Finset.univ : Finset (Fin (S.len+1))).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  let U := hornUnion (i:=i) Finset.univ J
  let L := hornBoundary (i:=i) Finset.univ J
  have hUall (x : HornFaceOrder S i) : x ∈ U := by
    refine (mem_hornUnion _ _ _).2 ⟨Finset.subset_univ _,?_⟩
    obtain ⟨j,hji,hj⟩ := x.property
    exact ⟨j,Finset.mem_erase.2 ⟨hji,Finset.mem_univ _⟩,fun hx => hj ((mem_hornRange x j).1 hx)⟩
  have hLU : L ≤ U := inf_le_left
  let H := hornColimit d A hA U
  let u : hornColimit d A hA L ⟶ H := hornInclusion d A hA hLU
  let ψ := hornFacetClass d A hA U Finset.univ J n
  obtain ⟨r,hr,hre⟩ := hornPair_facetUnion d A hA J Finset.univ hJne (Finset.subset_univ _) hJuniv
    hfaces n hn hLU
  let SU := splitChainQuotient u (hornInclusion_split d A hA hLU)
  let R := SU.quotient
  let p := SU.projection
  have hHb : boundedProjectiveChain H := hornColimit_bounded d A hA U
  have hRb : boundedProjectiveChain R := by
    obtain ⟨a,b,hz⟩ := hHb
    refine ⟨a,b,fun j hj => (IsZero.iff_id_eq_zero _).2 ?_⟩
    rw [← SU.split.section_projection j,(hz j hj).eq_of_tgt (SU.split.sectionHom j) 0,zero_comp]
  let L₀ : H ⟶ binaryChain R H := projectiveDoubleLeft p
  let R₀ : H ⟶ binaryChain R H := binaryChainInr R H
  let fold := binaryChainSnd R H
  let W := hornCylinder fold
  let κ : binaryChain R H ⟶ W := hornCylinderInclusion fold
  have hκ : ∀ j, IsSplitMono (κ.f j) := hornCylinderInclusion_split fold
  have huL : u ≫ L₀ = u ≫ R₀ := projectiveDouble_condition SU.split
  obtain ⟨q,hq,hqnd⟩ := projectiveDoubleCylinder_relative d SU.split r hre
  have hε : -faceSign Finset.univ i = 1 ∨ -faceSign Finset.univ i = -1 := by
    rcases faceSign_eq Finset.univ i with h | h <;> simp [h]
  obtain ⟨ri,hri,hrie⟩ := relativeEquivalence_sign d r hre _ hε
  let leg (x : HornFaceOrder S i) : A.chain.obj (hornFaceOrderForget.obj x) ⟶ H := hornLeg d A hA U x
  let data (E : Over S) : HornExtensionData d W ((E.left.len:ℤ)-k) :=
    if hE : hornFaces S i E then
      ⟨A.chain.obj ⟨E,hE⟩,leg ⟨⟨E⟩,hE⟩ ≫ L₀ ≫ κ,A.pairing ⟨E,hE⟩⟩
    else if E = projectiveAdTop S then
      ⟨W,𝟙 W,quasiAtDegree d (quasiOfRelative d q) _⟩
    else ⟨H,R₀ ≫ κ,quasiAtDegree d (quasiOfRelative d ri) _⟩
  have dataHorn (E : Over S) (hE : hornFaces S i E) :
      data E = ⟨A.chain.obj ⟨E,hE⟩,leg ⟨⟨E⟩,hE⟩ ≫ L₀ ≫ κ,A.pairing ⟨E,hE⟩⟩ :=
    dite_eq_left hE
  have dataTop (E : Over S) (hE : E = projectiveAdTop S) :
      data E = ⟨W,𝟙 W,quasiAtDegree d (quasiOfRelative d q) _⟩ := by
    have h' : ¬ hornFaces S i E := hE ▸ hornFaces_not_top S i
    exact (dite_eq_right h').trans (ite_eq_left hE)
  let Fc := (projectiveAdFacet S h i).obj
  have hFc : ¬ hornFaces S i Fc := hornFaces_not_missingFacet S h i
  have hFcTop : Fc ≠ projectiveAdTop S := by
    intro e
    have h₁ := (projectiveAdFacet S h i).property
    change Fc.left.len < S.len at h₁
    rw [e] at h₁
    exact Nat.lt_irrefl _ h₁
  have dataFacet (E : Over S) (hE : E = Fc) :
      data E = ⟨H,R₀ ≫ κ,quasiAtDegree d (quasiOfRelative d ri) _⟩ := by
    have h' : ¬ hornFaces S i E := hE ▸ hFc
    have h'' : E ≠ projectiveAdTop S := hE ▸ hFcTop
    exact (dite_eq_right h').trans (ite_eq_right h'')
  have cases (E : Over S) : hornFaces S i E ∨ E = projectiveAdTop S ∨ E = Fc := by
    by_cases hE : hornFaces S i E
    · exact Or.inl hE
    · exact Or.inr ((hornFaces_complement S h i E).1 hE)
  have hsplitL (j : ℤ) : IsSplitMono (L₀.f j) :=
    ⟨⟨fold.f j,congrArg (fun a : H ⟶ H => a.f j) projectiveDoubleLeft_fold⟩⟩
  have hsplitR (j : ℤ) : IsSplitMono (R₀.f j) :=
    ⟨⟨fold.f j,congrArg (fun a : H ⟶ H => a.f j) (binaryChainInr_snd R H)⟩⟩
  have hsplit (E : Over S) (j : ℤ) : IsSplitMono ((data E).2.1.f j) := by
    rcases cases E with hE | hE | hE
    · rw [dataHorn E hE]
      exact chainComponentSplitComp _ _ j
        (hornLeg_split d A hA U ⟨⟨E⟩,hE⟩ (hUall _) j)
        (chainComponentSplitComp _ _ j (hsplitL j) (hκ j))
    · rw [dataTop E hE]
      exact ⟨⟨𝟙 _,Category.id_comp _⟩⟩
    · rw [dataFacet E hE]
      exact chainComponentSplitComp _ _ j (hsplitR j) (hκ j)
  have hmono (E : Over S) : Mono (data E).2.1 :=
    HomologicalComplex.mono_of_mono_f _ (fun j => by
      have := hsplit E j
      infer_instance)
  have hlegbd (x : HornFaceOrder S i) (hx : i ∉ hornRange x) : x ∈ L := by
    refine LowerSet.mem_inf_iff.2 ⟨hUall x,(mem_hornUnion _ _ _).2 ⟨Finset.subset_univ _,i,?_,hx⟩⟩
    exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _,Finset.notMem_erase _ _⟩
  have hbdle (x : HornFaceOrder S i) (hx : x ∈ L) : i ∉ hornRange x := by
    obtain ⟨_,w,hw,hwx⟩ := (mem_hornUnion _ _ _).1 (LowerSet.mem_inf_iff.1 hx).2
    have hwi : w = i := by
      have h₁ := (Finset.mem_sdiff.1 hw).2
      by_contra h₂
      exact h₁ (Finset.mem_erase.2 ⟨h₂,Finset.mem_univ _⟩)
    rwa [hwi] at hwx
  have hglue (x : HornFaceOrder S i) (hx : i ∉ hornRange x) : leg x ≫ L₀ = leg x ≫ R₀ := by
    have e : hornLeg d A hA L x ≫ u = leg x := lowerLeg_inclusion _ _ hLU (hlegbd x hx)
    rw [← e,Category.assoc,Category.assoc,huL]
  have hFcRange (x : HornFaceOrder S i) (f : x.val.face ⟶ Fc) : i ∉ hornRange x := by
    intro hi
    have h₁ : i ∈ Set.range (SemiSimplexCategory.homEquiv Fc.hom) :=
      simplexFaceOrder_range_of_hom f ((mem_hornRange x i).1 hi)
    rw [projectiveAdFacet_range] at h₁
    exact h₁ rfl
  have hwithin (x : HornFaceOrder S i) (hx : i ∉ hornRange x) :
      Set.range (SemiSimplexCategory.homEquiv x.val.face.hom) ⊆
        Set.range (SemiSimplexCategory.homEquiv Fc.hom) := by
    intro w hw
    rw [projectiveAdFacet_range]
    intro hwi
    exact hx ((mem_hornRange x i).2 (Set.mem_singleton_iff.1 hwi ▸ hw))
  have fac (E F : Over S) (f : E ⟶ F) :
      ∃ g : (data E).1 ⟶ (data F).1, g ≫ (data F).2.1 = (data E).2.1 := by
    rcases cases F with hF | hF | hF
    · have hE : hornFaces S i E := hornFaces_downward f hF
      rw [dataHorn E hE,dataHorn F hF]
      let x : HornFaceOrder S i := ⟨⟨E⟩,hE⟩
      let y : HornFaceOrder S i := ⟨⟨F⟩,hF⟩
      have hxy : x ≤ y := simplexFaceOrder_range_of_hom f
      let g : (⟨E,hE⟩ : (hornFaces S i).FullSubcategory) ⟶ ⟨F,hF⟩ := ObjectProperty.homMk f
      refine ⟨A.chain.map g,?_⟩
      have hm : A.chain.map g = (hornFaceOrderDiagram d A).map (homOfLE hxy) :=
        congrArg A.chain.map (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
      have hl : A.chain.map g ≫ leg y = leg x := by
        rw [hm]
        exact lowerLeg_map _ _ (homOfLE hxy) (hUall y)
      change A.chain.map g ≫ leg y ≫ L₀ ≫ κ = leg x ≫ L₀ ≫ κ
      rw [← Category.assoc,hl]
    · rw [dataTop F hF]
      exact ⟨(data E).2.1,Category.comp_id _⟩
    · rcases cases E with hE | hE | hE
      · rw [dataHorn E hE,dataFacet F hF]
        let x : HornFaceOrder S i := ⟨⟨E⟩,hE⟩
        refine ⟨leg x,?_⟩
        change leg x ≫ R₀ ≫ κ = leg x ≫ L₀ ≫ κ
        have hx := hglue x (hFcRange x (f ≫ eqToHom hF))
        rw [← Category.assoc,← hx,Category.assoc]
      · exfalso
        have h₁ := simplexFaceOrder_range_of_hom (f ≫ eqToHom hF)
        have h₂ : i ∈ Set.range (SemiSimplexCategory.homEquiv Fc.hom) := by
          apply h₁
          change i ∈ Set.range (SemiSimplexCategory.homEquiv E.hom)
          rw [hE,semiSimplexOver_top_range]
          exact Set.mem_univ i
        rw [projectiveAdFacet_range] at h₂
        exact h₂ rfl
      · obtain rfl : E = F := hE.trans hF.symm
        exact ⟨𝟙 _,Category.id_comp _⟩
  let chain : Over S ⥤ ProjectiveChain (C:=C) :=
    { obj E := (data E).1
      map f := Classical.choose (fac _ _ f)
      map_id E := by
        have := hmono E
        rw [← cancel_mono (data E).2.1,Category.id_comp]
        exact Classical.choose_spec (fac E E (𝟙 E))
      map_comp {E F G} f g := by
        have := hmono G
        rw [← cancel_mono (data G).2.1,Category.assoc,Classical.choose_spec (fac F G g),
          Classical.choose_spec (fac E F f)]
        exact Classical.choose_spec (fac E G (f ≫ g)) }
  have hchain {E F : Over S} (f : E ⟶ F) : chain.map f ≫ (data F).2.1 = (data E).2.1 :=
    Classical.choose_spec (fac E F f)
  let B : ProjectiveAdData d k S := ⟨chain,fun E => (data E).2.2⟩
  have hobj (E : (hornFaces S i).FullSubcategory) : B.chain.obj E.obj = A.chain.obj E :=
    (extensionData_map d (dataHorn E.obj E.property)).1
  have hBA : B.toHorn d i = A := by
    have hfun : (hornFaces S i).ι ⋙ chain = A.chain := by
      refine CategoryTheory.Functor.ext hobj (fun E F f => ?_)
      have := hmono F.obj
      change chain.map f.hom = eqToHom (hobj E) ≫ A.chain.map f ≫ eqToHom (hobj F).symm
      rw [← cancel_mono (data F.obj).2.1,hchain]
      obtain ⟨eE,hE,_⟩ := extensionData_map d (dataHorn E.obj E.property)
      obtain ⟨eF,hF,_⟩ := extensionData_map d (dataHorn F.obj F.property)
      rw [hE,hF]
      simp only [Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
      let x : HornFaceOrder S i := ⟨⟨E.obj⟩,E.property⟩
      let y : HornFaceOrder S i := ⟨⟨F.obj⟩,F.property⟩
      have hxy : x ≤ y := simplexFaceOrder_range_of_hom f.hom
      have hm : A.chain.map f = (hornFaceOrderDiagram d A).map (homOfLE hxy) :=
        congrArg A.chain.map (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
      have hl : A.chain.map f ≫ leg y = leg x := by
        rw [hm]
        exact lowerLeg_map _ _ (homOfLE hxy) (hUall y)
      change _ = eqToHom _ ≫ A.chain.map f ≫ leg y ≫ L₀ ≫ κ
      rw [← Category.assoc (A.chain.map f),hl]
    exact projectiveHornData_ext_heq d hfun
      (fun E => (extensionData_map d (dataHorn E.obj E.property)).2.2)
  have hbounded (E : Over S) : boundedProjectiveChain (B.chain.obj E) := by
    change boundedProjectiveChain (data E).1
    rcases cases E with hE | hE | hE
    · rw [(extensionData_map d (dataHorn E hE)).1]
      exact hornChain_bounded d A hA ⟨E,hE⟩
    · rw [(extensionData_map d (dataTop E hE)).1]
      exact projectiveDoubleCylinder_bounded SU.split hHb
    · rw [(extensionData_map d (dataFacet E hE)).1]
      exact hHb
  have hmaps (E F : Over S) (f : E ⟶ F) (j : ℤ) : IsSplitMono ((B.chain.map f).f j) :=
    splitMono_of_factor _ _ _ (hchain f) j (hsplit E j)
  have hPtop : projectiveAdTopPoincare d B := by
    have hbf (t : (properSimplexFaces S).FullSubcategory) :
        ∃ g : B.chain.obj t.obj ⟶ binaryChain R H, g ≫ κ = (data t.obj).2.1 := by
      change ∃ g : (data t.obj).1 ⟶ binaryChain R H, g ≫ κ = (data t.obj).2.1
      rcases cases t.obj with hE | hE | hE
      · rw [dataHorn t.obj hE]
        exact ⟨leg ⟨⟨t.obj⟩,hE⟩ ≫ L₀,Category.assoc _ _ _⟩
      · have h₁ := t.property
        change t.obj.left.len < S.len at h₁
        rw [hE] at h₁
        exact (Nat.lt_irrefl _ h₁).elim
      · rw [dataFacet t.obj hE]
        exact ⟨R₀,rfl⟩
    have hκmono : Mono κ := HomologicalComplex.mono_of_mono_f _ (fun j => by
      have := hκ j
      infer_instance)
    let ιc (t : (properSimplexFaces S).FullSubcategory) := Classical.choose (hbf t)
    have hιc (t) : ιc t ≫ κ = (data t.obj).2.1 := Classical.choose_spec (hbf t)
    let c : Cocone (projectiveAdBoundaryDiagram d B) :=
      { pt := binaryChain R H
        ι :=
          { app := ιc
            naturality t t' a := by
              change chain.map a.hom ≫ ιc t' = ιc t ≫ 𝟙 _
              rw [Category.comp_id,← cancel_mono κ,Category.assoc,hιc,hιc,hchain] } }
    have hcH (x : HornFaceOrder S i) :
        ιc ⟨x.val.face,hornFaces_proper x.property⟩ =
          eqToHom (hobj (hornFaceOrderForget.obj x)) ≫ leg x ≫ L₀ := by
      rw [← cancel_mono κ,hιc]
      obtain ⟨e,he,_⟩ := extensionData_map d (dataHorn x.val.face x.property)
      rw [he]
      simp only [Category.assoc]
    let tF : (properSimplexFaces S).FullSubcategory := projectiveAdFacet S h i
    have hFobj : B.chain.obj Fc = H := (extensionData_map d (dataFacet Fc rfl)).1
    have hFm : (data Fc).2.1 = eqToHom hFobj ≫ R₀ ≫ κ :=
      (extensionData_map d (dataFacet Fc rfl)).2.1
    have hcF : ιc tF = eqToHom hFobj ≫ R₀ := by
      rw [← cancel_mono κ,hιc,Category.assoc]
      exact hFm
    have hdesc (s : Cocone (projectiveAdBoundaryDiagram d B)) :
        ∃ m : binaryChain R H ⟶ s.pt,
          (∀ x : HornFaceOrder S i, leg x ≫ L₀ ≫ m = eqToHom (hobj (hornFaceOrderForget.obj x)).symm ≫
            s.ι.app ⟨x.val.face,hornFaces_proper x.property⟩) ∧
          R₀ ≫ m = eqToHom hFobj.symm ≫ s.ι.app tF := by
      let c₁ : Cocone (ObjectProperty.ι (fun x => x ∈ U) ⋙ hornFaceOrderDiagram d A) :=
        { pt := s.pt
          ι :=
            { app x := eqToHom (hobj (hornFaceOrderForget.obj x.obj)).symm ≫
                s.ι.app ⟨x.obj.val.face,hornFaces_proper x.obj.property⟩
              naturality x y a := by
                let t : (properSimplexFaces S).FullSubcategory :=
                  ⟨x.obj.val.face,hornFaces_proper x.obj.property⟩
                let t' : (properSimplexFaces S).FullSubcategory :=
                  ⟨y.obj.val.face,hornFaces_proper y.obj.property⟩
                let b : t ⟶ t' := ObjectProperty.homMk (simplexOverHomOfRange (leOfHom a.hom))
                have hs : chain.map b.hom ≫ s.ι.app t' = s.ι.app t := s.w b
                have hm := CategoryTheory.Functor.congr_hom (congrArg ProjectiveHornData.chain hBA)
                  (hornFaceOrderForget.map a.hom)
                have hm' : chain.map b.hom = eqToHom (hobj (hornFaceOrderForget.obj x.obj)) ≫
                    (hornFaceOrderDiagram d A).map a.hom ≫
                    eqToHom (hobj (hornFaceOrderForget.obj y.obj)).symm :=
                  (congrArg chain.map (semiOver_hom_eq b.hom (hornFaceOrderForget.map a.hom).hom)).trans hm
                refine Eq.trans ?_ (Category.comp_id _).symm
                change (hornFaceOrderDiagram d A).map a.hom ≫
                    eqToHom (hobj (hornFaceOrderForget.obj y.obj)).symm ≫ s.ι.app t' =
                  eqToHom (hobj (hornFaceOrderForget.obj x.obj)).symm ≫ s.ι.app t
                rw [← hs,hm']
                simp only [Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp] } }
      let β : H ⟶ s.pt := (lowerSetCocone_isColimit _ (hornOrderLatching d A hA) U).desc c₁
      have hβ (x : HornFaceOrder S i) : leg x ≫ β =
          eqToHom (hobj (hornFaceOrderForget.obj x)).symm ≫
            s.ι.app ⟨x.val.face,hornFaces_proper x.property⟩ := by
        change lowerLeg (hornFaceOrderDiagram d A) (hornOrderLatching d A hA) U x ≫ β = _
        rw [lowerLeg,dite_eq_left (hUall x)]
        exact (lowerSetCocone_isColimit _ (hornOrderLatching d A hA) U).fac c₁ ⟨x,hUall x⟩
      let γ : H ⟶ s.pt := eqToHom hFobj.symm ≫ s.ι.app tF
      have hag : u ≫ β = u ≫ γ := by
        apply lowerColimit_hom_ext
        intro x hx
        have e : hornLeg d A hA L x ≫ u = leg x := lowerLeg_inclusion _ _ hLU hx
        change hornLeg d A hA L x ≫ u ≫ β = hornLeg d A hA L x ≫ u ≫ γ
        rw [← Category.assoc,← Category.assoc,e,hβ]
        have hi : i ∉ hornRange x := hbdle x hx
        let t : (properSimplexFaces S).FullSubcategory :=
          ⟨x.val.face,hornFaces_proper x.property⟩
        let b : t ⟶ tF := ObjectProperty.homMk (simplexOverHomOfRange (hwithin x hi))
        have hs := s.w b
        change chain.map b.hom ≫ s.ι.app tF = s.ι.app t at hs
        have hm : chain.map b.hom = eqToHom (hobj (hornFaceOrderForget.obj x)) ≫ leg x ≫
            eqToHom hFobj.symm := by
          have := hmono Fc
          have hc : chain.map b.hom ≫ (data Fc).2.1 = (data x.val.face).2.1 := hchain b.hom
          refine (cancel_mono (data Fc).2.1).1 (hc.trans ?_)
          obtain ⟨_,he,_⟩ := extensionData_map d (dataHorn x.val.face x.property)
          rw [he,hFm]
          simp only [Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
          have hx' := hglue x hi
          change eqToHom _ ≫ leg x ≫ L₀ ≫ κ = eqToHom _ ≫ leg x ≫ R₀ ≫ κ
          rw [← Category.assoc (leg x),hx',Category.assoc]
        change _ = leg x ≫ eqToHom hFobj.symm ≫ s.ι.app tF
        rw [← hs,hm]
        simp only [Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
      let PD := projectiveDoubleCocone_isColimit SU.split
      let m : binaryChain R H ⟶ s.pt := PD.desc (PushoutCocone.mk β γ hag)
      have hmL : L₀ ≫ m = β := PD.fac (PushoutCocone.mk β γ hag) WalkingSpan.left
      have hmR : R₀ ≫ m = γ := PD.fac (PushoutCocone.mk β γ hag) WalkingSpan.right
      exact ⟨m,fun x => by rw [hmL,hβ],hmR⟩
    have hfacT (s : Cocone (projectiveAdBoundaryDiagram d B)) (m : binaryChain R H ⟶ s.pt)
        (hL' : ∀ x : HornFaceOrder S i, leg x ≫ L₀ ≫ m =
          eqToHom (hobj (hornFaceOrderForget.obj x)).symm ≫
            s.ι.app ⟨x.val.face,hornFaces_proper x.property⟩)
        (hR' : R₀ ≫ m = eqToHom hFobj.symm ≫ s.ι.app tF)
        (t : (properSimplexFaces S).FullSubcategory) : c.ι.app t ≫ m = s.ι.app t := by
      rcases t with ⟨E,ht⟩
      rcases cases E with hE | hE | hE
      · let x : HornFaceOrder S i := ⟨⟨E⟩,hE⟩
        change ιc ⟨x.val.face,hornFaces_proper x.property⟩ ≫ m =
          s.ι.app ⟨x.val.face,hornFaces_proper x.property⟩
        rw [hcH,Category.assoc,Category.assoc,hL',eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
      · have h₁ := ht
        change E.left.len < S.len at h₁
        rw [hE] at h₁
        exact (Nat.lt_irrefl _ h₁).elim
      · subst E
        change ιc tF ≫ m = s.ι.app tF
        rw [hcF,Category.assoc,hR',eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
    have hc : IsColimit c := by
      refine
        { desc := fun s => Classical.choose (hdesc s)
          fac := fun s t => hfacT s _ (Classical.choose_spec (hdesc s)).1
            (Classical.choose_spec (hdesc s)).2 t
          uniq := fun s m hm => ?_ }
      have h₁ := Classical.choose_spec (hdesc s)
      apply PushoutCocone.IsColimit.hom_ext (projectiveDoubleCocone_isColimit SU.split)
      · change L₀ ≫ m = L₀ ≫ Classical.choose (hdesc s)
        apply lowerColimit_hom_ext
        intro x _
        change leg x ≫ L₀ ≫ m = leg x ≫ L₀ ≫ Classical.choose (hdesc s)
        have h₂ : ιc ⟨x.val.face,hornFaces_proper x.property⟩ ≫ m =
            s.ι.app ⟨x.val.face,hornFaces_proper x.property⟩ := hm _
        rw [h₁.1,← h₂,hcH]
        simp only [Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
      · change R₀ ≫ m = R₀ ≫ Classical.choose (hdesc s)
        have h₂ : ιc tF ≫ m = s.ι.app tF := hm tF
        rw [h₁.2,← h₂,hcF]
        simp only [Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
    have hTobj : B.chain.obj (projectiveAdTop S) = W :=
      (extensionData_map d (dataTop _ rfl)).1
    have hTm : (data (projectiveAdTop S)).2.1 = eqToHom hTobj ≫ 𝟙 W :=
      (extensionData_map d (dataTop _ rfl)).2.1
    have hf : hc.desc (projectiveAdBoundaryCocone d B) =
        (Iso.refl _).hom ≫ κ ≫ (eqToIso hTobj.symm).hom := by
      apply hc.hom_ext
      intro t
      rw [hc.fac]
      change chain.map (projectiveAdTopInclusion t.obj) = ιc t ≫ 𝟙 _ ≫ κ ≫ eqToHom hTobj.symm
      have h₁ := hchain (projectiveAdTopInclusion t.obj)
      rw [hTm,Category.comp_id,← hιc t] at h₁
      rw [Category.id_comp,← Category.assoc,← h₁,Category.assoc,eqToHom_trans,eqToHom_refl]
      exact (Category.comp_id _).symm
    obtain ⟨q₀,hq₀⟩ := hqnd.2
    obtain ⟨p',hp',hpb,hpe⟩ := relativeEquivalence_transport d (Iso.refl _) (eqToIso hTobj.symm) hf q
      ⟨q₀,HomologicalComplex.Hom.ext (funext hq₀)⟩
    have hdeg : n+1 = (S.len:ℤ)-k := by omega
    have hsplitf (j : ℤ) : IsSplitMono ((hc.desc (projectiveAdBoundaryCocone d B)).f j) := by
      rw [hf,Iso.refl_hom,Category.id_comp]
      exact chainComponentSplitComp _ _ j (hκ j)
        ⟨⟨(eqToIso hTobj.symm).inv.f j,
          congrArg (fun a : W ⟶ W => a.f j) (eqToIso hTobj.symm).hom_inv_id⟩⟩
    refine projectiveAdTopPoincare_of_equivalence d B c hc
      (binaryProjectiveChain_bounded hRb hHb) hsplitf (n+1) hdeg p' ?_ ?_ hpe
    · rw [hpb,Iso.refl_inv,quasiSymmetricPush_id,hq]
      have hdouble : HEq (quasiOfSymmetric d
            (projectiveDoubleRelativeStructure d SU.split r).boundaryStructure)
          (projectiveDoublePairing (p:=p) d r) := by
        have hcast : ∀ (m : ℤ) (e : n = m), HEq (quasiOfSymmetric d
            (cast (congrArg (SymmetricStructure d (binaryChain R H)) e)
              (projectiveDoubleBoundary d SU.split r))) (projectiveDoublePairing (p:=p) d r) := by
          intro m e
          subst m
          exact HEq.rfl
        exact hcast (n+1-1) (by omega)
      have hbp : projectiveAdBoundaryPairing d B c =
          quasiSymmetricPush d L₀ n ψ - quasiSymmetricPush d R₀ n ψ := by
        rw [projectiveAdBoundaryPairing,dite_eq_left h]
        have hterm (a : Fin (S.len+1)) (ha : a ≠ i) :
            projectiveAdBoundaryFacetTerm d B c h a =
              quasiSymmetricPush d L₀ n (hornFaceSum d A hA U (Finset.univ.erase a) n) := by
          let x : HornFaceOrder S i := ⟨⟨(projectiveAdFacet S h a).obj⟩,hornFaces_facet h ha⟩
          have hx : hornRange x = Finset.univ.erase a := hfacet a
          have hdx : (x.val.face.left.len:ℤ)-k = n := by
            have h₁ := hornRange_card x
            rw [hx,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,
              Fintype.card_fin] at h₁
            omega
          rw [← hx,hornFaceSum_single,← quasiSymmetricPush_comp]
          apply eq_of_heq
          refine (cast_heq _ _).trans ?_
          have h₁ : c.ι.app (projectiveAdFacet S h a) =
              eqToHom (hobj (hornFaceOrderForget.obj x)) ≫ leg x ≫ L₀ := hcH x
          rw [h₁]
          refine HEq.trans (heq_of_eq (quasiSymmetricPush_comp d _ _ _ _)) ?_
          refine quasiSymmetricPush_heq d rfl hdx HEq.rfl ?_
          refine (quasiSymmetricPush_eqToHom_heq d _ _ _).trans ?_
          exact (extensionData_map d (dataHorn x.val.face x.property)).2.2.trans
            (quasiAtDegree_heq d _ hdx).symm
        have htermi : projectiveAdBoundaryFacetTerm d B c h i =
            quasiSymmetricPush d R₀ n ((-faceSign Finset.univ i) • ψ) := by
          have hdF : (Fc.left.len:ℤ)-k = n := by
            have h₁ : Fc.left.len+1 = S.len := by
              have h₂ := Finset.card_map (s:=Finset.univ)
                (SemiSimplexCategory.homEquiv Fc.hom).toEmbedding
              rw [show Finset.univ.map (SemiSimplexCategory.homEquiv Fc.hom).toEmbedding =
                Finset.univ.erase i from hfacet i,Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_fin] at h₂
              omega
            omega
          change _ = quasiSymmetricPush d R₀ n ((-faceSign Finset.univ i) • ψ)
          rw [show ψ = quasiOfRelative d r from hr.symm,← hri]
          apply eq_of_heq
          refine (cast_heq _ _).trans ?_
          have h₁ : c.ι.app (projectiveAdFacet S h i) = eqToHom hFobj ≫ R₀ := hcF
          rw [h₁]
          refine HEq.trans (heq_of_eq (quasiSymmetricPush_comp d _ _ _ _)) ?_
          refine quasiSymmetricPush_heq d rfl hdF HEq.rfl ?_
          refine (quasiSymmetricPush_eqToHom_heq d _ _ _).trans ?_
          exact (extensionData_map d (dataFacet Fc rfl)).2.2.trans (quasiAtDegree_heq d _ hdF.symm)
        have hsplit' := Finset.sum_erase_add Finset.univ (fun a : Fin (S.len+1) =>
          orientationSign (a.val:ℤ) • projectiveAdBoundaryFacetTerm d B c h a) (Finset.mem_univ i)
        refine hsplit'.symm.trans ?_
        have h₁ : (∑ a ∈ Finset.univ.erase i,
              orientationSign (a.val:ℤ) • projectiveAdBoundaryFacetTerm d B c h a) =
            quasiSymmetricPush d L₀ n ψ := by
          have hsum : ψ = ∑ a ∈ Finset.univ.erase i, faceSign Finset.univ a •
              hornFaceSum d A hA U (Finset.univ.erase a) n := rfl
          rw [hsum,map_sum]
          apply Finset.sum_congr rfl
          intro a ha
          rw [map_zsmul,hterm a (Finset.ne_of_mem_erase ha),faceSign_univ]
        have h₂ : orientationSign (i.val:ℤ) • projectiveAdBoundaryFacetTerm d B c h i =
            -quasiSymmetricPush d R₀ n ψ := by
          rw [htermi,map_zsmul,smul_smul,← faceSign_univ,mul_neg,faceSign_sq,neg_one_zsmul]
        rw [h₁,h₂,← sub_eq_add_neg]
      rw [hbp]
      refine hdouble.trans (heq_of_eq ?_)
      rw [projectiveDoublePairing,hr]
    · rw [hp']
      refine (quasiSymmetricPush_eqToHom_heq d hTobj.symm _ _).trans ?_
      exact ((extensionData_map d (dataTop (projectiveAdTop S) rfl)).2.2.trans
        (quasiAtDegree_heq d _ hdeg)).symm
  have hPfacet : projectiveAdTopPoincare d (B.restrict d Fc.hom) := by
    have hFclen : Fc.left.len+1 = S.len := by
      have h₂ := Finset.card_map (s:=Finset.univ) (SemiSimplexCategory.homEquiv Fc.hom).toEmbedding
      rw [show Finset.univ.map (SemiSimplexCategory.homEquiv Fc.hom).toEmbedding =
        Finset.univ.erase i from hfacet i,Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_fin] at h₂
      omega
    have hdF : (Fc.left.len:ℤ)-k = n := by omega
    have hnoti (t : (properSimplexFaces Fc.left).FullSubcategory) :
        i ∉ Set.range (SemiSimplexCategory.homEquiv ((Over.map Fc.hom).obj t.obj).hom) := by
      intro hi
      have h₁ : i ∈ Set.range (SemiSimplexCategory.homEquiv Fc.hom) :=
        simplexFaceOrder_range_of_hom
          (Over.homMk t.obj.hom (by rfl) : (Over.map Fc.hom).obj t.obj ⟶ Fc) hi
      rw [projectiveAdFacet_range] at h₁
      exact h₁ rfl
    have hhorn (t : (properSimplexFaces Fc.left).FullSubcategory) :
        hornFaces S i ((Over.map Fc.hom).obj t.obj) := by
      rcases cases ((Over.map Fc.hom).obj t.obj) with hE | hE | hE
      · exact hE
      · exfalso
        apply hnoti t
        rw [hE,semiSimplexOver_top_range]
        exact Set.mem_univ i
      · exfalso
        have h₁ := congrArg (fun E : Over S => E.left.len) hE
        change t.obj.left.len = Fc.left.len at h₁
        have h₂ := t.property
        change t.obj.left.len < Fc.left.len at h₂
        omega
    let z (t : (properSimplexFaces Fc.left).FullSubcategory) : HornFaceOrder S i :=
      ⟨⟨(Over.map Fc.hom).obj t.obj⟩,hhorn t⟩
    have hznot (t) : i ∉ hornRange (z t) := fun hi => hnoti t ((mem_hornRange _ _).1 hi)
    have hz (t) : z t ∈ L := hlegbd (z t) (hznot t)
    let Φ : (properSimplexFaces Fc.left).FullSubcategory ⥤
        ObjectProperty.FullSubcategory (fun x => x ∈ L) :=
      { obj t := ⟨z t,hz t⟩
        map a := ObjectProperty.homMk (homOfLE
          (simplexFaceOrder_range_of_hom ((Over.map Fc.hom).map a.hom)))
        map_id _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
        map_comp _ _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _) }
    have hΦfull : Φ.Full := ⟨fun {t t'} a => by
      have h₁ : Set.range (SemiSimplexCategory.homEquiv t.obj.hom) ⊆
          Set.range (SemiSimplexCategory.homEquiv t'.obj.hom) := by
        intro w hw
        have h₂ : SemiSimplexCategory.homEquiv Fc.hom w ∈ (z t').val.range := by
          apply leOfHom a.hom
          obtain ⟨b,hb⟩ := hw
          refine ⟨b,?_⟩
          exact (overMap_homEquiv Fc.hom t.obj b).trans (congrArg (SemiSimplexCategory.homEquiv Fc.hom) hb)
        obtain ⟨b,hb⟩ := h₂
        refine ⟨b,(SemiSimplexCategory.homEquiv Fc.hom).injective ?_⟩
        exact (overMap_homEquiv Fc.hom t'.obj b).symm.trans hb
      exact ⟨ObjectProperty.homMk (simplexOverHomOfRange h₁),
        ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩⟩
    have hΦfaithful : Φ.Faithful := ⟨fun _ => ObjectProperty.hom_ext _ (semiOver_hom_eq _ _)⟩
    have hΦsurj : Φ.EssSurj := ⟨fun x => by
      have hxi : i ∉ hornRange x.obj := hbdle x.obj x.property
      let a : x.obj.val.face ⟶ Fc := simplexOverHomOfRange (hwithin x.obj hxi)
      let t : Over Fc.left := Over.mk a.left
      have ht : (Over.map Fc.hom).obj t = x.obj.val.face := by
        apply semiSimplexOver_eq_of_range_eq
        exact congrArg (fun f => Set.range (SemiSimplexCategory.homEquiv f)) (Over.w a)
      have hproper : properSimplexFaces Fc.left t := by
        obtain ⟨_,w,hw,hwx⟩ := (mem_hornUnion _ _ _).1 (LowerSet.mem_inf_iff.1 x.property).1
        have h₁ : (hornRange x.obj).card < J.card := by
          apply Finset.card_lt_card
          exact ⟨fun b hb => Finset.mem_erase.2 ⟨fun e => hxi (e ▸ hb),Finset.mem_univ _⟩,
            fun h₂ => hwx (h₂ hw)⟩
        rw [hornRange_card,hJcard] at h₁
        change x.obj.val.face.left.len < Fc.left.len
        omega
      refine ⟨⟨t,hproper⟩,⟨eqToIso (ObjectProperty.FullSubcategory.ext (Subtype.ext ?_))⟩⟩
      exact congrArg SimplexFaceOrder.mk ht⟩
    have hΦ : Φ.IsEquivalence := {}
    have hzobj (t : (properSimplexFaces Fc.left).FullSubcategory) :
        (B.restrict d Fc.hom).chain.obj t.obj = A.chain.obj (hornFaceOrderForget.obj (z t)) :=
      hobj (hornFaceOrderForget.obj (z t))
    let α : Φ ⋙ ObjectProperty.ι (fun x => x ∈ L) ⋙ hornFaceOrderDiagram d A ≅
        projectiveAdBoundaryDiagram d (B.restrict d Fc.hom) :=
      NatIso.ofComponents (fun t => eqToIso (hzobj t).symm) (fun {t t'} a => by
        have hm := CategoryTheory.Functor.congr_hom (congrArg ProjectiveHornData.chain hBA)
          (hornFaceOrderForget.map (Φ.map a).hom)
        have hm' : chain.map ((Over.map Fc.hom).map a.hom) =
            eqToHom (hzobj t) ≫ (hornFaceOrderDiagram d A).map (Φ.map a).hom ≫
              eqToHom (hzobj t').symm :=
          (congrArg chain.map (semiOver_hom_eq ((Over.map Fc.hom).map a.hom)
            (hornFaceOrderForget.map (Φ.map a).hom).hom)).trans hm
        change (hornFaceOrderDiagram d A).map (Φ.map a).hom ≫ eqToHom (hzobj t').symm =
          eqToHom (hzobj t).symm ≫ chain.map ((Over.map Fc.hom).map a.hom)
        rw [hm']
        have cancel {P Q R : ProjectiveChain (C:=C)} (p : P = Q) (m : Q ⟶ R) :
            eqToHom p.symm ≫ eqToHom p ≫ m = m := by
          subst p
          rw [eqToHom_refl,Category.id_comp,Category.id_comp]
        exact (cancel (hzobj t) _).symm)
    let l := lowerSetCocone (hornFaceOrderDiagram d A) (hornOrderLatching d A hA) L
    let c : Cocone (projectiveAdBoundaryDiagram d (B.restrict d Fc.hom)) :=
      (Cocone.precompose α.inv).obj (l.whisker Φ)
    have hc : IsColimit c := (IsColimit.precomposeInvEquiv α (l.whisker Φ)).symm
      ((lowerSetCocone_isColimit _ (hornOrderLatching d A hA) L).whiskerEquivalence Φ.asEquivalence)
    have hcleg (t : (properSimplexFaces Fc.left).FullSubcategory) :
        c.ι.app t = eqToHom (hzobj t) ≫ hornLeg d A hA L (z t) := by
      change eqToHom (hzobj t) ≫ l.ι.app ⟨z t,hz t⟩ = eqToHom (hzobj t) ≫
        lowerLeg (hornFaceOrderDiagram d A) (hornOrderLatching d A hA) L (z t)
      rw [lowerLeg,dite_eq_left (hz t)]
    have etop : (Over.map Fc.hom).obj (projectiveAdTop Fc.left) = Fc := by
      apply semiSimplexOver_eq_of_range_eq
      exact congrArg (fun f => Set.range (SemiSimplexCategory.homEquiv f)) (Category.id_comp Fc.hom)
    have hTobj : (B.restrict d Fc.hom).chain.obj (projectiveAdTop Fc.left) = H :=
      (extensionData_map d (dataFacet _ etop)).1
    have hf : hc.desc (projectiveAdBoundaryCocone d (B.restrict d Fc.hom)) =
        (Iso.refl _).hom ≫ u ≫ (eqToIso hTobj.symm).hom := by
      apply hc.hom_ext
      intro t
      rw [hc.fac]
      change chain.map ((Over.map Fc.hom).map (projectiveAdTopInclusion t.obj)) =
        c.ι.app t ≫ 𝟙 _ ≫ u ≫ eqToHom hTobj.symm
      have := hmono ((Over.map Fc.hom).obj (projectiveAdTop Fc.left))
      refine (cancel_mono (data ((Over.map Fc.hom).obj (projectiveAdTop Fc.left))).2.1).1
        ((hchain _).trans ?_)
      have h₁ : eqToHom hTobj.symm ≫ (data ((Over.map Fc.hom).obj (projectiveAdTop Fc.left))).2.1 =
          R₀ ≫ κ := by
        have h₂ : (data ((Over.map Fc.hom).obj (projectiveAdTop Fc.left))).2.1 =
            eqToHom hTobj ≫ R₀ ≫ κ := (extensionData_map d (dataFacet _ etop)).2.1
        rw [h₂,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
      have h₃ : c.ι.app t ≫ u = eqToHom (hzobj t) ≫ leg (z t) := by
        rw [hcleg,Category.assoc]
        exact congrArg (fun m => eqToHom (hzobj t) ≫ m) (lowerLeg_inclusion _ _ hLU (hz t))
      have h₄ : (data ((Over.map Fc.hom).obj t.obj)).2.1 =
          eqToHom (hzobj t) ≫ leg (z t) ≫ L₀ ≫ κ :=
        (extensionData_map d (dataHorn _ (hhorn t))).2.1
      have h₅ : eqToHom (hzobj t) ≫ leg (z t) ≫ L₀ ≫ κ =
          eqToHom (hzobj t) ≫ leg (z t) ≫ R₀ ≫ κ :=
        congrArg (fun m => eqToHom (hzobj t) ≫ m) ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun m => m ≫ κ) (hglue (z t) (hznot t))).trans (Category.assoc _ _ _)))
      have key {P Q R T U : ProjectiveChain (C:=C)} (f : P ⟶ Q) (g : Q ⟶ R) (m : R ⟶ T)
          (l : T ⟶ U) : (f ≫ 𝟙 Q ≫ g ≫ m) ≫ l = (f ≫ g) ≫ m ≫ l := by
        simp only [Category.assoc,Category.id_comp]
      exact h₄.trans (h₅.trans ((key (c.ι.app t) u (eqToHom hTobj.symm)
        (data ((Over.map Fc.hom).obj (projectiveAdTop Fc.left))).2.1).trans
          ((congrArg₂ (· ≫ ·) h₃ h₁).trans (Category.assoc _ _ _))).symm)
    obtain ⟨p',hp',hpb,hpe⟩ := relativeEquivalence_transport d (Iso.refl _) (eqToIso hTobj.symm) hf ri
      hrie
    have hsplitf (j : ℤ) :
        IsSplitMono ((hc.desc (projectiveAdBoundaryCocone d (B.restrict d Fc.hom))).f j) := by
      rw [hf,Iso.refl_hom,Category.id_comp]
      exact chainComponentSplitComp _ _ j (hornInclusion_split d A hA hLU j)
        ⟨⟨(eqToIso hTobj.symm).inv.f j,
          congrArg (fun a : H ⟶ H => a.f j) (eqToIso hTobj.symm).hom_inv_id⟩⟩
    have hQ : quasiOfSymmetric d ri.boundaryStructure =
        ∑ w ∈ J, faceSign J w • hornFaceSum d A hA L (J.erase w) (n-1) := by
      apply quasiSymmetricPush_injective_of_split d u (hornInclusion_split d A hA hLU)
      rw [← quasiSymmetricBoundary_ofRelative,hri,hr,quasiSymmetricBoundary_zsmul,
        hornFacetClass_boundary d A hA U Finset.univ J (Finset.subset_univ _) n hn (fun v hv => by
          obtain ⟨x,hx⟩ := hfaces v hv
          exact ⟨x,hx,hUall x⟩),map_sum]
      unfold hornRidgeClass
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      have hsd : Finset.univ \ J = {i} := by
        ext w
        simp [J]
      have hin : ∀ x : HornFaceOrder S i, hornRange x = J.erase v → x ∈ L := by
        intro x hx
        refine hlegbd x (fun hi => ?_)
        rw [hx] at hi
        exact Finset.notMem_erase i _ (Finset.mem_of_mem_erase hi)
      rw [hsd,Finset.sum_singleton,map_zsmul,hornFaceSum_inclusion d A hA hLU _ _ hin,smul_smul,
        faceSign_swap Finset.univ (Finset.mem_univ v) (Finset.mem_univ i) (Finset.ne_of_mem_erase hv),
        show (Finset.univ.erase v).erase i = J.erase v from Finset.erase_right_comm]
      apply congrArg (· • hornFaceSum d A hA U (J.erase v) (n-1))
      change (-faceSign Finset.univ i) * -(faceSign Finset.univ i * faceSign J v) = faceSign J v
      rw [neg_mul_neg,← mul_assoc,faceSign_sq,one_mul]
    have hP : ∀ m : ℤ, (Fc.left.len:ℤ)-k = m →
        HEq (∑ w ∈ J, faceSign J w • hornFaceSum d A hA L (J.erase w) (m-1))
          (projectiveAdBoundaryPairing d (B.restrict d Fc.hom) c) := by
      intro m hm
      subst m
      let e : Fin (Fc.left.len+1) ↪ Fin (S.len+1) :=
        (SemiSimplexCategory.homEquiv Fc.hom).toEmbedding
      have he : Finset.univ.map e = J := hfacet i
      have hbp := hornBoundaryPairing_eq d A hA (B.restrict d Fc.hom) c L (𝟙 (hornColimit d A hA L)) e
        (fun a b => (SemiSimplexCategory.homEquiv Fc.hom).lt_iff_lt) (fun h' a => by
          let t := projectiveAdFacet Fc.left h' a
          refine ⟨z t,?_,?_⟩
          · rw [hornRange_comp (z t) t.obj.hom Fc.hom rfl,projectiveAdFacet_map,Finset.map_erase]
          · refine (heq_of_eq (congrArg (fun m => quasiSymmetricPush d m ((t.obj.left.len:ℤ)-k)
              ((B.restrict d Fc.hom).pairing t.obj)) ((Category.comp_id _).trans (hcleg t)))).trans ?_
            refine (heq_of_eq (quasiSymmetricPush_comp d _ _ _ _)).trans ?_
            refine quasiSymmetricPush_heq d rfl rfl HEq.rfl ?_
            refine (quasiSymmetricPush_eqToHom_heq d _ _ _).trans ?_
            exact (projectiveAdData_restrict_pairing_heq d B Fc.hom t.obj).trans
              (extensionData_map d (dataHorn ((Over.map Fc.hom).obj t.obj) (hhorn t))).2.2)
      have hbp' := (quasiSymmetricPush_id d _ _ _).symm.trans hbp
      rw [he] at hbp'
      exact heq_of_eq hbp'.symm
    refine projectiveAdTopPoincare_of_equivalence d _ c hc (hornColimit_bounded d A hA L) hsplitf n
      hdF.symm p' ?_ ?_ hpe
    · rw [hpb,Iso.refl_inv,quasiSymmetricPush_id]
      exact (heq_of_eq hQ).trans (hP n hdF)
    · rw [hp']
      refine (quasiSymmetricPush_eqToHom_heq d hTobj.symm _ _).trans ?_
      exact ((projectiveAdData_restrict_pairing_heq d B Fc.hom _).trans
        ((extensionData_map d (dataFacet _ etop)).2.2.trans (quasiAtDegree_heq d _ hdF.symm))).symm
  have hB : B.IsAd d := by
    refine ⟨hbounded,hmaps,fun T e => ?_⟩
    have key : ∀ E : Over S, projectiveAdTopPoincare d (B.restrict d E.hom) := by
      intro E
      rcases cases E with hE | hE | hE
      · have h₁ : B.restrict d E.hom = A.restrictFace d ⟨E,hE⟩ := by
          have h₂ := ProjectiveAdData.toHorn_restrictFace d B (⟨E,hE⟩ : (hornFaces S i).FullSubcategory)
          rw [hBA] at h₂
          exact h₂.symm
        rw [h₁]
        exact hornFace_isPoincare d A hA ⟨⟨E⟩,hE⟩
      · subst E
        change projectiveAdTopPoincare d (B.restrict d (𝟙 S))
        rw [ProjectiveAdData.restrict_id]
        exact hPtop
      · subst E
        exact hPfacet
    exact key (Over.mk e)
  exact ⟨⟨B,hB⟩,hBA⟩

theorem projectiveHornRestriction_surjective (k : ℤ) (S : SemiSimplexCategory) (i : Fin (S.len+1)) :
    Function.Surjective (fun A : ProjectiveAd d k S => projectiveHornRestriction d A i) := by
  intro A
  have h : ∃ B : ProjectiveAd d k S, B.val.toHorn d i = A.val := by
    by_cases h : 0 < S.len
    · exact horn_surjective_pos d h A.val A.property
    have hempty (E : (hornFaces S i).FullSubcategory) : False := by
      obtain ⟨j,hji,_⟩ := E.property
      apply hji
      apply Fin.ext
      have := j.isLt
      have := i.isLt
      omega
    refine ⟨⟨zeroProjectiveAdData d k S,zeroProjectiveAdData_isAd d k S⟩,?_⟩
    exact projectiveHornData_ext_heq d
      (CategoryTheory.Functor.ext (fun E => (hempty E).elim) (fun E => (hempty E).elim))
      (fun E => (hempty E).elim)
  obtain ⟨B,hB⟩ := h
  exact ⟨B,Subtype.ext hB⟩

end Filler

end AdditiveAdjoint

open AdditiveAdjoint

private theorem overFunctor_path {T : SemiSimplexCategory} {D : Type*} [Category D] (K : Over T ⥤ D)
    {X Y Z : D} {P P' Q Q' R : Over T} (hp : P' = P) (hq : Q = Q') (c : P ⟶ R) (a : P' ⟶ Q) (b : Q' ⟶ R)
    (h₀ : X = K.obj P) (h₁ : X = Y) (h₂ : Y = K.obj P') (h₃ : K.obj Q = Z) (h₄ : Z = K.obj Q') :
    eqToHom h₀ ≫ K.map c =
      eqToHom h₁ ≫ eqToHom h₂ ≫ K.map a ≫ eqToHom h₃ ≫ eqToHom h₄ ≫ K.map b := by
  subst hp hq h₁ h₂ h₃
  simp only [eqToHom_refl,Category.id_comp]
  rw [← K.map_comp]
  exact congrArg K.map (semiOver_hom_eq _ _)

theorem stageKan {C : Type} [Category.{0} C] [Preadditive C] (d : AdditiveAdjoint C) (k : ℤ) :
    StageKan d k := by
  intro n i y hy
  let D := d.matrixAdjointData
  have fac (E : (hornFaces ⦋n+1⦌ₛ i).FullSubcategory) :
      ∃ j : Fin (n+2), j ≠ i ∧ ∃ h : E.obj.left ⟶ ⦋n⦌ₛ, h ≫ semiSimplexFace j = E.obj.hom := by
    obtain ⟨j,hji,hj⟩ := E.property
    refine ⟨j,hji,?_⟩
    have h0 : 0 < (⦋n+1⦌ₛ).len := Nat.succ_pos n
    have hsub : Set.range (SemiSimplexCategory.homEquiv E.obj.hom) ⊆
        Set.range (SemiSimplexCategory.homEquiv (projectiveAdFacet ⦋n+1⦌ₛ h0 j).obj.hom) := by
      intro w hw
      rw [projectiveAdFacet_range]
      intro e
      exact hj (Set.mem_singleton_iff.1 e ▸ hw)
    let a := simplexOverHomOfRange (E:=E.obj) (F:=(projectiveAdFacet ⦋n+1⦌ₛ h0 j).obj) hsub
    exact ⟨a.left,Over.w a⟩
  choose j hj h hh using fac
  let Z (E : (hornFaces ⦋n+1⦌ₛ i).FullSubcategory) : ProjectiveAdData D k E.obj.left :=
    (y (j E)).val.restrict D (h E)
  have indep (E : (hornFaces ⦋n+1⦌ₛ i).FullSubcategory) (j' : Fin (n+2)) (hj' : j' ≠ i)
      (g : E.obj.left ⟶ ⦋n⦌ₛ) (hg : g ≫ semiSimplexFace j' = E.obj.hom) :
      (y j').val.restrict D g = Z E :=
    congrArg Subtype.val (hy j' (j E) hj' (hj E) E.obj.left g (h E) (hg.trans (hh E).symm))
  have compat (E F : (hornFaces ⦋n+1⦌ₛ i).FullSubcategory) (u : E.obj.left ⟶ F.obj.left)
      (hu : u ≫ F.obj.hom = E.obj.hom) : Z E = (Z F).restrict D u := by
    rw [ProjectiveAdData.restrict_comp]
    exact (indep E (j F) (hj F) (u ≫ h F) (by rw [Category.assoc,hh,hu])).symm
  have hobj (E F : (hornFaces ⦋n+1⦌ₛ i).FullSubcategory) (u : E.obj.left ⟶ F.obj.left)
      (hu : u ≫ F.obj.hom = E.obj.hom) :
      (Z E).chain.obj (projectiveAdTop E.obj.left) = (Z F).chain.obj (Over.mk u) := by
    rw [compat E F u hu]
    change (Z F).chain.obj (Over.mk (𝟙 _ ≫ u)) = _
    rw [Category.id_comp]
  have hw {E F : (hornFaces ⦋n+1⦌ₛ i).FullSubcategory} (f : E ⟶ F) :
      f.hom.left ≫ F.obj.hom = E.obj.hom := Over.w f.hom
  let chain : (hornFaces ⦋n+1⦌ₛ i).FullSubcategory ⥤ ProjectiveChain (C:=Mat_ C) :=
    { obj E := (Z E).chain.obj (projectiveAdTop E.obj.left)
      map {E F} f := eqToHom (hobj E F f.hom.left (hw f)) ≫
        (Z F).chain.map (projectiveAdTopInclusion (Over.mk f.hom.left))
      map_id E := by
        have hm : (Z E).chain.map (projectiveAdTopInclusion (Over.mk (𝟙 E.obj.left))) = 𝟙 _ :=
          (congrArg (Z E).chain.map (semiOver_hom_eq _ (𝟙 (projectiveAdTop E.obj.left)))).trans
            ((Z E).chain.map_id _)
        change eqToHom _ ≫ (Z E).chain.map (projectiveAdTopInclusion (Over.mk (𝟙 E.obj.left))) = 𝟙 _
        rw [hm,Category.comp_id,eqToHom_refl]
      map_comp {E F G} f g := by
        have hZ := compat F G g.hom.left (hw g)
        have hm := CategoryTheory.Functor.congr_hom (congrArg ProjectiveAdData.chain hZ)
          (projectiveAdTopInclusion (Over.mk f.hom.left))
        change eqToHom _ ≫ (Z G).chain.map (projectiveAdTopInclusion
              (Over.mk (f.hom.left ≫ g.hom.left))) =
          (eqToHom _ ≫ (Z F).chain.map (projectiveAdTopInclusion (Over.mk f.hom.left))) ≫
            eqToHom _ ≫ (Z G).chain.map (projectiveAdTopInclusion (Over.mk g.hom.left))
        rw [hm]
        change _ = (eqToHom _ ≫ (eqToHom _ ≫ (Z G).chain.map ((Over.map g.hom.left).map
          (projectiveAdTopInclusion (Over.mk f.hom.left))) ≫ eqToHom _)) ≫
            eqToHom _ ≫ (Z G).chain.map (projectiveAdTopInclusion (Over.mk g.hom.left))
        simp only [Category.assoc]
        have e : (Over.map g.hom.left).obj (projectiveAdTop F.obj.left) = Over.mk g.hom.left := by
          change Over.mk (𝟙 _ ≫ g.hom.left) = _
          rw [Category.id_comp]
        exact overFunctor_path (Z G).chain rfl e _ _ _ _ _ _ _ _ }
  let A : ProjectiveHornData D k ⦋n+1⦌ₛ i :=
    ⟨chain,fun E => (Z E).pairing (projectiveAdTop E.obj.left)⟩
  have hres (E : (hornFaces ⦋n+1⦌ₛ i).FullSubcategory) : A.restrictFace D E = Z E := by
    have hP (P : Over E.obj.left) : Z ((hornFaceDiagramFunctor E).obj P) = (Z E).restrict D P.hom :=
      compat ((hornFaceDiagramFunctor E).obj P) E P.hom rfl
    have ho (P : Over E.obj.left) : (A.restrictFace D E).chain.obj P = (Z E).chain.obj P :=
      hobj ((hornFaceDiagramFunctor E).obj P) E P.hom rfl
    have hfun : (A.restrictFace D E).chain = (Z E).chain := by
      refine CategoryTheory.Functor.ext ho (fun P Q a => ?_)
      have hm := CategoryTheory.Functor.congr_hom (congrArg ProjectiveAdData.chain
        (hP Q)) (projectiveAdTopInclusion (Over.mk a.left))
      change eqToHom _ ≫ (Z ((hornFaceDiagramFunctor E).obj Q)).chain.map
          (projectiveAdTopInclusion (Over.mk a.left)) =
        eqToHom (ho P) ≫ (Z E).chain.map a ≫ eqToHom (ho Q).symm
      rw [hm]
      change eqToHom _ ≫ eqToHom _ ≫ (Z E).chain.map ((Over.map Q.hom).map
          (projectiveAdTopInclusion (Over.mk a.left))) ≫ eqToHom _ = _
      have e₁ : (Over.map Q.hom).obj (Over.mk a.left) = P := by
        change Over.mk (a.left ≫ Q.hom) = Over.mk P.hom
        rw [Over.w a]
      have e₂ : (Over.map Q.hom).obj (projectiveAdTop Q.left) = Q := by
        change Over.mk (𝟙 _ ≫ Q.hom) = Over.mk Q.hom
        rw [Category.id_comp]
      have hm' : (Z E).chain.map ((Over.map Q.hom).map (projectiveAdTopInclusion (Over.mk a.left))) =
          eqToHom (congrArg (Z E).chain.obj e₁) ≫ (Z E).chain.map a ≫
            eqToHom (congrArg (Z E).chain.obj e₂.symm) := by
        rw [← eqToHom_map (Z E).chain e₁,← eqToHom_map (Z E).chain e₂.symm,← (Z E).chain.map_comp,
          ← (Z E).chain.map_comp]
        exact congrArg (Z E).chain.map (semiOver_hom_eq _ _)
      rw [hm']
      simp only [Category.assoc]
      have collapse {X₀ X₁ X₂ X₃ Y₁ Y₂ Y₃ : ProjectiveChain (C:=Mat_ C)} (m : X₃ ⟶ Y₁)
          (p₁ : X₀ = X₁) (p₂ : X₁ = X₂) (p₃ : X₂ = X₃) (q₁ : Y₁ = Y₂) (q₂ : Y₂ = Y₃) (p : X₀ = X₃)
          (q : Y₁ = Y₃) : eqToHom p₁ ≫ eqToHom p₂ ≫ eqToHom p₃ ≫ m ≫ eqToHom q₁ ≫ eqToHom q₂ =
            eqToHom p ≫ m ≫ eqToHom q := by
        subst p₁ p₂ p₃ q₁ q₂
        simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
      exact collapse _ _ _ _ _ _ _ _
    refine projectiveAdData_ext_heq D hfun (fun P => ?_)
    have h₁ := projectiveAdData_restrict_pairing_heq D (Z E) P.hom (projectiveAdTop P.left)
    have e : (Over.map P.hom).obj (projectiveAdTop P.left) = P := by
      change Over.mk (𝟙 _ ≫ P.hom) = Over.mk P.hom
      rw [Category.id_comp]
    have h₂ : HEq ((Z ((hornFaceDiagramFunctor E).obj P)).pairing (projectiveAdTop P.left))
        (((Z E).restrict D P.hom).pairing (projectiveAdTop P.left)) := by
      have key : ∀ B B' : ProjectiveAdData D k P.left, B = B' →
          HEq (B.pairing (projectiveAdTop P.left)) (B'.pairing (projectiveAdTop P.left)) := by
        rintro B _ rfl
        rfl
      exact key _ _ (hP P)
    exact h₂.trans (h₁.trans (dependentValue_heq (Z E).pairing e))
  have hA : A.IsHorn D := by
    intro E
    rw [hres E]
    exact (projectiveAdRestriction D (h E) (y (j E))).property
  obtain ⟨x,hx⟩ := projectiveHornRestriction_surjective D k ⦋n+1⦌ₛ i ⟨A,hA⟩
  have hxA : x.val.toHorn D i = A := congrArg Subtype.val hx
  refine ⟨x,fun j' hj' => Subtype.ext ?_⟩
  have h0 : 0 < (⦋n+1⦌ₛ).len := Nat.succ_pos n
  let E : (hornFaces ⦋n+1⦌ₛ i).FullSubcategory :=
    ⟨(projectiveAdFacet ⦋n+1⦌ₛ h0 j').obj,hornFaces_facet h0 hj'⟩
  have h₁ := ProjectiveAdData.toHorn_restrictFace D x.val E
  rw [hxA,hres] at h₁
  have h₂ : (y j').val.restrict D (𝟙 _) = Z E :=
    indep E j' hj' (𝟙 _) (Category.id_comp _)
  exact h₁.symm.trans (h₂.symm.trans (ProjectiveAdData.restrict_id D (y j').val))

end Novikov
