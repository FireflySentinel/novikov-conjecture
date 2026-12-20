module

public import Novikov.TransverseAdFaces
public import Novikov.TransverseAdTransfer
public import Novikov.TransverseFilling
public import Novikov.DeltaSingularComparison

@[expose] public section

noncomputable section

open Set Function CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Opposite
  OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped ContDiff Topology Manifold Simplicial BigOperators ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] {d : AdditiveAdjoint C}
  [HasFiniteBiproducts C] {k : ℤ} {S T : SemiSimplexCategory}

omit [HasFiniteBiproducts C] in
theorem chain_map_conj (X : ProjectiveAdData d k T) {U V U' V' : CategoryTheory.Over T} (φ : U ⟶ V)
    (ψ : U' ⟶ V') (h : U = U') (h' : V = V') : X.chain.map φ =
      eqToHom (congrArg X.chain.obj h) ≫ X.chain.map ψ ≫
        eqToHom (congrArg X.chain.obj h').symm := by
  subst h h'
  rw [Subsingleton.elim φ ψ, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

omit [HasFiniteBiproducts C] in
theorem pairing_heq_of_eq (X : ProjectiveAdData d k T) {U V : CategoryTheory.Over T} (h : U = V) :
    HEq (X.pairing U) (X.pairing V) := by
  subst h
  rfl

omit [HasFiniteBiproducts C] in
theorem pairing_data_heq {A B : ProjectiveAdData d k T} (h : A = B) (E : CategoryTheory.Over T) :
    HEq (A.pairing E) (B.pairing E) := by
  subst h
  rfl

theorem overMap_top (g : S ⟶ T) : (Over.map g).obj (projectiveAdTop S) = Over.mk g := by
  change Over.mk (𝟙 S ≫ g) = Over.mk g
  rw [Category.id_comp]

structure ProperFaceAd (d : AdditiveAdjoint C) (k : ℤ) (S : SemiSimplexCategory) where
  face : ∀ E : CategoryTheory.Over S, E.left.len < S.len → ProjectiveAd d k E.left
  compat : ∀ {E F : CategoryTheory.Over S} (f : E ⟶ F) (hE : E.left.len < S.len) (hF : F.left.len < S.len),
    (face E hE).val = (face F hF).val.restrict d f.left

abbrev ProperFaceOrder (S : SemiSimplexCategory) :=
  {x : SimplexFaceOrder S // x.face.left.len < S.len}

instance (S : SemiSimplexCategory) : Fintype (ProperFaceOrder S) :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

abbrev properFaceForget (S : SemiSimplexCategory) :
    ProperFaceOrder S ⥤ (properSimplexFaces S).FullSubcategory where
  obj x := ⟨x.val.face, x.property⟩
  map h := ObjectProperty.homMk (simplexOverHomOfRange (leOfHom h))
  map_id _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
  map_comp _ _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)

def properLowerOrderEquiv (x : ProperFaceOrder S) :
    (strictLowerObjects x.val).FullSubcategory ≌ (strictLowerObjects x).FullSubcategory where
  functor :=
    { obj y := ⟨⟨y.obj, (simplexFaceOrder_lt_length (x := y.obj) (y := x.val) y.property).trans
          x.property⟩, y.property⟩
      map h := ObjectProperty.homMk (homOfLE (leOfHom h.hom))
      map_id _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
      map_comp _ _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _) }
  inverse :=
    { obj y := ⟨y.obj.val, y.property⟩
      map h := ObjectProperty.homMk (homOfLE (leOfHom h.hom))
      map_id _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
      map_comp _ _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _) }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
  functor_unitIso_comp _ := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)

namespace ProperFaceAd

variable (A : ProperFaceAd d k S)

def top (x : (properSimplexFaces S).FullSubcategory) : ProjectiveChain (C := C) :=
  (A.face x.obj x.property).val.chain.obj (projectiveAdTop x.obj.left)

theorem face_obj {x y : (properSimplexFaces S).FullSubcategory} (f : x ⟶ y) (U : CategoryTheory.Over x.obj.left) :
    (A.face x.obj x.property).val.chain.obj U =
      (A.face y.obj y.property).val.chain.obj ((Over.map f.hom.left).obj U) :=
  CategoryTheory.Functor.congr_obj
    (congrArg ProjectiveAdData.chain (A.compat f.hom x.property y.property)) U

theorem face_map {x y : (properSimplexFaces S).FullSubcategory} (f : x ⟶ y) {U V : CategoryTheory.Over x.obj.left}
    (w : U ⟶ V) : (A.face x.obj x.property).val.chain.map w =
      eqToHom (A.face_obj f U) ≫
        (A.face y.obj y.property).val.chain.map ((Over.map f.hom.left).map w) ≫
        eqToHom (A.face_obj f V).symm :=
  CategoryTheory.Functor.congr_hom
    (congrArg ProjectiveAdData.chain (A.compat f.hom x.property y.property)) w

theorem top_eq {x y : (properSimplexFaces S).FullSubcategory} (f : x ⟶ y) :
    A.top x = (A.face y.obj y.property).val.chain.obj (Over.mk f.hom.left) :=
  (A.face_obj f _).trans (congrArg _ (overMap_top _))

def step {x y : (properSimplexFaces S).FullSubcategory} (f : x ⟶ y) : A.top x ⟶ A.top y :=
  eqToHom (A.top_eq f) ≫
    (A.face y.obj y.property).val.chain.map (projectiveAdTopInclusion (Over.mk f.hom.left))

theorem step_face {x y z : (properSimplexFaces S).FullSubcategory} (f : x ⟶ y) (g : y ⟶ z)
    (h : x ⟶ z) (w : Over.mk h.hom.left ⟶ Over.mk g.hom.left) :
    A.step f = eqToHom (A.top_eq h) ≫ (A.face z.obj z.property).val.chain.map w ≫
      eqToHom (A.top_eq g).symm := by
  obtain rfl : h = f ≫ g := ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
  rw [step, A.face_map g, chain_map_conj (A.face z.obj z.property).val
    ((Over.map g.hom.left).map (projectiveAdTopInclusion (Over.mk f.hom.left))) w rfl
    (overMap_top g.hom.left)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact eqToHom_trans_assoc _ _ _

theorem step_f {x y : (properSimplexFaces S).FullSubcategory} (f : x ⟶ y) (j : ℤ)
    (w : CategoryTheory.Over.mk f.hom.left ⟶ projectiveAdTop y.obj.left)
    (e : (A.top x).X j =
      ((A.face y.obj y.property).val.chain.obj (CategoryTheory.Over.mk f.hom.left)).X j) :
    (A.step f).f j = eqToHom e ≫ ((A.face y.obj y.property).val.chain.map w).f j := by
  obtain rfl : w = projectiveAdTopInclusion (CategoryTheory.Over.mk f.hom.left) :=
    Subsingleton.elim _ _
  refine (HomologicalComplex.comp_f _ _ _).trans ?_
  rw [HomologicalComplex.eqToHom_f]
  rfl

def diagram : (properSimplexFaces S).FullSubcategory ⥤ ProjectiveChain (C := C) where
  obj := A.top
  map := A.step
  map_id x := by
    change eqToHom _ ≫ (A.face x.obj x.property).val.chain.map _ = 𝟙 _
    refine (congrArg (fun a => eqToHom _ ≫ (A.face x.obj x.property).val.chain.map a)
      (Subsingleton.elim _ (𝟙 (projectiveAdTop x.obj.left)))).trans ?_
    refine (congrArg (CategoryStruct.comp _) (CategoryTheory.Functor.map_id _ _)).trans ?_
    exact (Category.comp_id _).trans (eqToHom_refl _ _)
  map_comp {x y z} f g := by
    rw [A.step_face f g (f ≫ g) (Over.homMk f.hom.left rfl)]
    change eqToHom _ ≫ (A.face z.obj z.property).val.chain.map _ =
      _ ≫ eqToHom _ ≫ (A.face z.obj z.property).val.chain.map _
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← CategoryTheory.Functor.map_comp]
    exact congrArg (fun a => eqToHom _ ≫ (A.face z.obj z.property).val.chain.map a)
      (Subsingleton.elim _ _)

abbrev faceDiagram : ProperFaceOrder S ⥤ ProjectiveChain (C := C) :=
  properFaceForget S ⋙ A.diagram

def latching (x : ProperFaceOrder S) : LowerLatchingSplit A.faceDiagram x := by
  let B := (A.face x.val.face x.property).val
  let e : (properSimplexFaces x.val.face.left).FullSubcategory ≌
      (strictLowerObjects x).FullSubcategory :=
    (properFaceOverMap x.val.face).asEquivalence.trans (properLowerOrderEquiv x)
  let F := A.faceDiagram
  let J := (strictLowerObjects x).ι ⋙ F
  have hP := (A.face x.val.face x.property).property.2.2 x.val.face.left (𝟙 _)
  rw [ProjectiveAdData.restrict_id] at hP
  unfold projectiveAdTopPoincare at hP
  let c := Classical.choose hP
  let hc := Classical.choose (Classical.choose_spec hP)
  have hs := (Classical.choose_spec (Classical.choose_spec hP)).2.1
  let g (y : (properSimplexFaces x.val.face.left).FullSubcategory) :
      (properFaceForget S).obj (e.functor.obj y).obj ⟶ (properFaceForget S).obj x :=
    ObjectProperty.homMk (Over.homMk y.obj.hom rfl)
  let I : e.functor ⋙ J ≅ projectiveAdBoundaryDiagram d B :=
    NatIso.ofComponents (fun y => eqToIso (A.top_eq (g y))) (fun {y y'} h => by
      change A.step ((properFaceForget S).map (e.functor.map h).hom) ≫ eqToHom (A.top_eq (g y')) =
        eqToHom (A.top_eq (g y)) ≫ B.chain.map h.hom
      refine (congrArg (· ≫ eqToHom (A.top_eq (g y')))
        (A.step_face _ (g y') (g y) h.hom)).trans ?_
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rfl)
  let b := (Cocone.precompose I.hom).obj c
  let hb := (IsColimit.precomposeHomEquiv I c).symm hc
  let a := (Cocone.whiskeringEquivalence e).inverse.obj b
  let ha := IsColimit.ofLeftAdjoint (Cocone.whiskeringEquivalence e).symm.toAdjunction hb
  let t := lowerLatchingCocone F x
  let t' := t.whisker e.functor
  let ha' := ha.whiskerEquivalence e
  have hlegs (y : (properSimplexFaces x.val.face.left).FullSubcategory) :
      t'.ι.app y = I.hom.app y ≫ (projectiveAdBoundaryCocone d B).ι.app y := by
    change A.step ((properFaceForget S).map
      (homOfLE (le_of_lt (e.functor.obj y).property))) =
      eqToHom (A.top_eq (g y)) ≫ B.chain.map (projectiveAdTopInclusion y.obj)
    rw [show (properFaceForget S).map (homOfLE (le_of_lt (e.functor.obj y).property)) = g y from
      ObjectProperty.hom_ext _ (Subsingleton.elim _ _)]
    rfl
  have h₁ : ha'.desc t' = ha.desc t := by
    apply ha'.hom_ext
    intro y
    rw [ha'.fac]
    exact (ha.fac t (e.functor.obj y)).symm
  have h₂ : hb.desc t' = hc.desc (projectiveAdBoundaryCocone d B) := by
    apply hb.hom_ext
    intro y
    rw [hb.fac, hlegs]
    change I.hom.app y ≫ (projectiveAdBoundaryCocone d B).ι.app y =
      (I.hom.app y ≫ c.ι.app y) ≫ hc.desc (projectiveAdBoundaryCocone d B)
    rw [Category.assoc, hc.fac]
  let U := ha'.coconePointUniqueUpToIso hb
  have h₄ : ha.desc t = U.hom ≫ hc.desc (projectiveAdBoundaryCocone d B) :=
    h₁.symm.trans ((IsColimit.coconePointUniqueUpToIso_hom_desc ha' hb).symm.trans
      (congrArg (U.hom ≫ ·) h₂))
  refine ⟨a, ha, fun j => ?_⟩
  rw [h₄]
  have hU : IsSplitMono (U.hom.f j) :=
    ⟨⟨U.inv.f j, congrArg (fun f => f.f j) U.hom_inv_id⟩⟩
  exact chainComponentSplitComp _ _ j hU (hs j)

theorem top_bounded (x : (properSimplexFaces S).FullSubcategory) : boundedProjectiveChain (A.top x) :=
  (A.face x.obj x.property).property.1 _

end ProperFaceAd

end Novikov.AdditiveAdjoint

namespace Novikov

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section LowerZero

variable {I : Type*} [PartialOrder I] [Fintype I] {V : Type*} [Category V] [Preadditive V]
  [HasFiniteBiproducts V] [IsIdempotentComplete V]
  (F : I ⥤ ChainComplex V ℤ) (latch : ∀ x, AdditiveAdjoint.LowerLatchingSplit F x)

theorem lowerColimit_isZero (s : LowerSet I) (j : ℤ) (h : ∀ x, IsZero ((F.obj x).X j)) :
    IsZero ((lowerColimit F latch s).X j) := by
  have hc := AdditiveAdjoint.mappedLowerCocone_isColimit F (𝟭 V) latch
    (fun _ _ h hy => s.lower h hy) _ (lowerSetCocone_isColimit F latch s) j
  apply (IsZero.iff_id_eq_zero _).2
  change 𝟙 (AdditiveAdjoint.mappedLowerCocone F (𝟭 V) j (lowerSetCocone F latch s)).pt = 0
  apply hc.hom_ext
  intro x
  exact (h x.obj).eq_of_src _ _

end LowerZero

variable {q k m n r s p : ℕ} {Y : Type} [TopologicalSpace Y]

theorem eqToHom_comp_eqToHom_eq {𝒞 : Type*} [Category 𝒞] {a b c d e f g : 𝒞} (h₁ : a = b)
    (h₂ : b = c) (h₃ : a = d) (h₄ : d = c) (v : c ⟶ e) (h₅ : e = f) (m : f ⟶ g) (t : e ⟶ g)
    (ht : t = eqToHom h₅ ≫ m) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ v ≫ eqToHom h₅ ≫ m = eqToHom h₃ ≫ (eqToHom h₄ ≫ v) ≫ t := by
  subst h₁ h₂ h₃ h₅ ht
  simp only [eqToHom_refl, Category.id_comp]

theorem projectiveOrientationSign_natCast (a : ℕ) :
    AdditiveAdjoint.orientationSign (a : ℤ) = (-1 : ℤ)^a := by
  unfold AdditiveAdjoint.orientationSign
  simp only [Int.even_coe_nat, neg_one_pow_eq_ite]

theorem eqToHom_comp_comp_eqToHom {𝒞 : Type*} [Category 𝒞] {A B C D F : 𝒞} (p : A = B) (q : B = C)
    (m : C ⟶ D) (r : D = F) (t : A = C) :
    eqToHom p ≫ (eqToHom q ≫ m) ≫ eqToHom r = eqToHom t ≫ m ≫ eqToHom r := by
  subst p q r
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

theorem eqToHom_symm_comp_of {𝒞 : Type*} [Category 𝒞] {A B C D : 𝒞} (p : A = B) (f : B ⟶ C)
    (i : C ⟶ D) (l : A ⟶ D) (h : (eqToHom p ≫ f) ≫ i = l) : eqToHom p.symm ≫ l = f ≫ i := by
  subst h p
  simp only [eqToHom_refl, Category.id_comp]

theorem zeroLabel_eq_comp {m' r' : ℕ} {τ : C(Simplex m, ThomSpace q k Y)}
    {τ' : C(Simplex m', ThomSpace q k Y)} {F : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ} {F' : ⦋r'⦌ₛ ⟶ ⦋m'⦌ₛ}
    (φ : C(zeroSet τ' F', zeroSet τ F))
    (h : ∀ x, τ (simplexFace F (φ x).1) = τ' (simplexFace F' x.1)) :
    zeroLabel τ' F' = (zeroLabel τ F).comp φ := by
  ext x
  have hx := h x
  unfold zeroLabel
  simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply]
  simp only [hx]

theorem push_congr_of_heq {t : ℕ} {Z₁ Z₂ : Set (Simplex s)} {Z : Set (Simplex t)} (hZ : Z₁ = Z₂)
    (β : C(Z₁, Z)) (β' : C(Z₂, Z)) (hβ : ∀ a b, a.1 = b.1 → β a = β' b) (c : Chains ℤ Z₁ p)
    (c' : Chains ℤ Z₂ p) (hc : HEq c c') : push ℤ β p c = push ℤ β' p c' := by
  subst hZ
  obtain rfl : β = β' := ContinuousMap.ext fun a => hβ a a rfl
  obtain rfl := eq_of_heq hc
  rfl

theorem heq_apply_of_val {Z₁ Z₂ : Set (Simplex s)} (hZ : Z₁ = Z₂) (φ : C(Z₁, Z₂))
    (hφ : ∀ y, (φ y).1 = y.1) {f₁ : C(Z₁, Y)} {f₂ : C(Z₂, Y)} (hf : f₁ = f₂.comp φ)
    {A₁ A₂ : Karoubi (PathMatrix Y)} (hA : A₁ = A₂)
    (v₁ : ∀ σ : C(Simplex p, Z₁), pathObj (f₁ (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ A₁)
    (v₂ : ∀ σ : C(Simplex p, Z₂), pathObj (f₂ (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ A₂)
    (hv : HEq v₁ v₂) (σ₁ : C(Simplex p, Z₁)) (σ₂ : C(Simplex p, Z₂))
    (hσ : ∀ a, (σ₁ a).1 = (σ₂ a).1) : HEq (v₁ σ₁) (v₂ σ₂) := by
  subst hZ hA
  obtain rfl : φ = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (hφ y)
  obtain rfl : f₁ = f₂ := hf
  obtain rfl := eq_of_heq hv
  obtain rfl : σ₁ = σ₂ := ContinuousMap.ext fun a => Subtype.ext (hσ a)
  rfl

namespace TransverseAdSimplex

theorem zeroSet_of_restrict {X' : TransverseAdSimplex q k Y s} {X : TransverseAdSimplex q k Y m}
    {G : ⦋s⦌ₛ ⟶ ⦋m⦌ₛ} (h : X' = X.restrict G) :
    zeroSet X'.simplex (𝟙 ⦋s⦌ₛ) = zeroSet X.simplex G := by
  subst h
  exact (zeroSet_comp X.simplex G (𝟙 _)).trans (congrArg (zeroSet X.simplex) (Category.id_comp G))

theorem cycle_of_restrict {t : ℕ} {X' : TransverseAdSimplex q k Y s}
    {X : TransverseAdSimplex q k Y m} {G : ⦋s⦌ₛ ⟶ ⦋m⦌ₛ} (h : X' = X.restrict G)
    {Z : Set (Simplex t)} (β : C(zeroSet X'.simplex (𝟙 ⦋s⦌ₛ), Z))
    (β' : C(zeroSet X.simplex G, Z)) (hβ : ∀ a b, a.1 = b.1 → β a = β' b) (p : ℕ) :
    push ℤ β p (X'.cycle (𝟙 _) p) = push ℤ β' p (X.cycle G p) := by
  refine push_congr_of_heq (zeroSet_of_restrict h) β β' hβ _ _ ?_
  subst h
  exact (restrict_cycle_heq G X (𝟙 _) p).trans (X.cycle_heq (Category.id_comp G) p)

theorem heq_vertex_of_restrict {X' : TransverseAdSimplex q k Y s}
    {X : TransverseAdSimplex q k Y m} {G : ⦋s⦌ₛ ⟶ ⦋m⦌ₛ} (h : X' = X.restrict G) (p : ℕ)
    (τ' : C(Simplex p, zeroSet X'.simplex (𝟙 ⦋s⦌ₛ))) (τ : C(Simplex p, zeroSet X.simplex G))
    (hτ : ∀ a, (τ' a).1 = (τ a).1) : HEq (X'.vertex (𝟙 _) p τ') (X.vertex G p τ) := by
  have hZ := zeroSet_of_restrict h
  let φ : C(zeroSet X'.simplex (𝟙 ⦋s⦌ₛ), zeroSet X.simplex G) :=
    ⟨fun x => ⟨x.1, (Set.ext_iff.mp hZ x.1).mp x.2⟩, continuous_subtype_val.subtype_mk _⟩
  refine heq_apply_of_val hZ φ (fun _ => rfl) (zeroLabel_eq_comp φ fun x => ?_) ?_
    (X'.vertex (𝟙 _) p) (X.vertex G p) ?_ τ' τ hτ
  · subst h
    change X.simplex (simplexFace G x.1) = X.simplex (simplexFace G (simplexFace (𝟙 _) x.1))
    rw [simplexFace_id]
  · subst h
    exact congrArg (fun H => (X.ad.val.chain.obj (CategoryTheory.Over.mk H)).X p)
      (Category.id_comp G)
  · subst h
    exact (restrict_vertex_heq G X (𝟙 _) p).trans (X.vertex_heq (Category.id_comp G) p)

theorem vertex_face (X : TransverseAdSimplex q k Y m) (X' : TransverseAdSimplex q k Y s)
    (G : ⦋s⦌ₛ ⟶ ⦋m⦌ₛ) (hX : X' = X.restrict G) (p : ℕ)
    (τ' : C(Simplex p, zeroSet X'.simplex (𝟙 ⦋s⦌ₛ)))
    (τ₂ : C(Simplex p, zeroSet X.simplex (𝟙 ⦋m⦌ₛ))) (hτ : ∀ a, (τ₂ a).1 = simplexFace G (τ' a).1)
    (w : CategoryTheory.Over.mk G ⟶ CategoryTheory.Over.mk (𝟙 ⦋m⦌ₛ)) (hw : w.left = G)
    (e₁ : pathObj (zeroLabel X.simplex (𝟙 ⦋m⦌ₛ) (τ₂ (FunctionSimplex.stdSimplex.vertex 0))) =
      pathObj (zeroLabel X'.simplex (𝟙 ⦋s⦌ₛ) (τ' (FunctionSimplex.stdSimplex.vertex 0))))
    (e₂ : (X'.ad.val.chain.obj (CategoryTheory.Over.mk (𝟙 ⦋s⦌ₛ))).X p =
      (X.ad.val.chain.obj (CategoryTheory.Over.mk G)).X p) :
    X.vertex (𝟙 _) p τ₂ =
      eqToHom e₁ ≫ X'.vertex (𝟙 _) p τ' ≫ eqToHom e₂ ≫ (X.ad.val.chain.map w).f p := by
  have hZ := zeroSet_of_restrict hX
  let σ : C(Simplex p, zeroSet X.simplex G) :=
    ⟨fun a => ⟨(τ' a).1, (Set.ext_iff.mp hZ _).mp (τ' a).2⟩,
      (continuous_subtype_val.comp τ'.continuous).subtype_mk _⟩
  let φ : C(zeroSet X.simplex G, zeroSet X.simplex (𝟙 ⦋m⦌ₛ)) :=
    ⟨fun x => ⟨simplexFace G x.1, show ThomSpace.height (X.simplex
        (simplexFace (𝟙 _) (simplexFace G x.1))) = 0 by rw [simplexFace_id]; exact x.2⟩,
      ((simplexFace G).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hτ₂ : τ₂ = φ.comp σ := ContinuousMap.ext fun a => Subtype.ext (hτ a)
  subst hτ₂
  have he : pathObj (zeroLabel X.simplex (𝟙 ⦋m⦌ₛ) (φ (σ (FunctionSimplex.stdSimplex.vertex 0)))) =
      pathObj (zeroLabel X.simplex G (σ (FunctionSimplex.stdSimplex.vertex 0))) :=
    congrArg pathObj (DFunLike.congr_fun (zeroLabel_eq_comp (F := 𝟙 ⦋m⦌ₛ) (F' := G)
      (τ := X.simplex) (τ' := X.simplex) φ fun x => by
        change X.simplex (simplexFace (𝟙 _) (simplexFace G x.1)) = X.simplex (simplexFace G x.1)
        rw [simplexFace_id]) _).symm
  have hr := heq_vertex_of_restrict hX p τ' σ fun _ => rfl
  have hsrc := he.symm.trans e₁
  have hv : X.vertex G p σ = eqToHom hsrc ≫ X'.vertex (𝟙 _) p τ' ≫ eqToHom e₂ :=
    (conj_eqToHom_iff_heq _ _ hsrc e₂.symm).mpr hr.symm
  rw [X.vertex_natural_of_eq (𝟙 _) G G (Category.comp_id _) φ (fun _ => rfl) w hw σ he, hv]
  simp only [Category.assoc, eqToHom_trans_assoc]

theorem level_map_op {a b : ℕ} (K : ⦋a⦌ₛ ⟶ ⦋b⦌ₛ) (x : TransverseAdSimplex q k Y b) :
    (level q k Y).map K.op x = x.restrict K :=
  congrArg x.restrict (SemiSimplexCategory.homEquiv.symm_apply_apply K)

theorem boundaryFace_compat {n : ℕ}
    (y : ∀ m (_ : Fin (m+1) ↪o Fin (n+1)), m < n → (level q k Y).obj (op ⦋m⦌ₛ))
    (hy : ∀ (l m : ℕ) (a : Fin (l+1) ↪o Fin (m+1)) (e : Fin (m+1) ↪o Fin (n+1)) (hl : l < n)
      (hm : m < n), y l (a.trans e) hl = sface (level q k Y) a (y m e hm))
    {a b : ℕ} (G : ⦋a⦌ₛ ⟶ ⦋b⦌ₛ) (K : ⦋b⦌ₛ ⟶ ⦋n⦌ₛ) (ha : a < n) (hb : b < n) :
    y a (SemiSimplexCategory.homEquiv (G ≫ K)) ha =
      (y b (SemiSimplexCategory.homEquiv K) hb).restrict G := by
  refine (congrArg (fun e => y a e ha) (SemiSimplexCategory.homEquiv_comp G K)).trans ?_
  refine (hy a b _ _ ha hb).trans ?_
  exact (congrArg (fun H : ⦋a⦌ₛ ⟶ ⦋b⦌ₛ => (level q k Y).map H.op (y b _ hb))
    (SemiSimplexCategory.homEquiv.symm_apply_apply G)).trans (level_map_op G _)

end TransverseAdSimplex

theorem isEmbedding_simplexFace (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) : Topology.IsEmbedding (simplexFace G) := by
  refine (Continuous.isClosedEmbedding (simplexFace G).continuous fun x y h => ?_).isEmbedding
  refine Subtype.ext (funext fun i => ?_)
  rw [← simplexFace_apply_image G x i, ← simplexFace_apply_image G y i, h]

theorem exists_simplexFace_eq (G : ⦋r⦌ₛ ⟶ ⦋m⦌ₛ) (z : Simplex m)
    (h : ∀ b, (∀ i, SemiSimplexCategory.homEquiv G i ≠ b) → z.1 b = 0) :
    ∃ y : Simplex r, simplexFace G y = z := by
  classical
  let e := SemiSimplexCategory.homEquiv G
  have hsum : ∑ i, z.1 (e i) = 1 := by
    have h₁ : ∑ b ∈ Finset.univ.map e.toEmbedding, z.1 b = ∑ b, z.1 b := by
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => h b fun i hi => hb ?_
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩
    rw [Finset.sum_map] at h₁
    exact h₁.trans (FunctionSimplex.stdSimplex.sum_eq_one z)
  refine ⟨⟨fun i => z.1 (e i), fun i => z.2.1 _, hsum⟩, ?_⟩
  refine Subtype.ext (funext fun b => ?_)
  by_cases hb : ∃ i, e i = b
  · obtain ⟨i, rfl⟩ := hb
    exact simplexFace_apply_image G _ i
  · exact (simplexFace_apply_of_notMem G _ b (not_exists.mp hb)).trans
      (h b (not_exists.mp hb)).symm

theorem semiSimplex_hom_self (F : ⦋n⦌ₛ ⟶ ⦋n⦌ₛ) : F = 𝟙 _ := by
  refine SemiSimplexCategory.homEquiv.injective ?_
  rw [DeltaComparison.eq_refl_of_self (SemiSimplexCategory.homEquiv F)]
  rfl

theorem facetMorphism_comp_facetMorphism (i j : Fin (s+2)) (h : j ≤ i) :
    facetMorphism i ≫ facetMorphism j.castSucc = facetMorphism j ≫ facetMorphism i.succ := by
  refine SemiSimplexCategory.homEquiv.injective ?_
  refine DFunLike.ext _ _ fun x => ?_
  exact (DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom
    (SimplexCategory.δ_comp_δ h)) x).symm

theorem semiSimplex_le {a b : ℕ} (G : ⦋a⦌ₛ ⟶ ⦋b⦌ₛ) : a ≤ b := by
  have h := Fintype.card_le_of_injective (fun i => SemiSimplexCategory.homEquiv G i)
    (SemiSimplexCategory.homEquiv G).injective
  simpa using h

theorem over_lt_or_eq_top (U : CategoryTheory.Over ⦋n⦌ₛ) :
    U.left.len < n ∨ U = AdditiveAdjoint.projectiveAdTop ⦋n⦌ₛ := by
  obtain ⟨⟨r⟩, ⟨⟨⟩⟩, F⟩ := U
  change r < n ∨ _
  have hle : r+1 ≤ n+1 := by
    let G : ⦋r⦌ₛ ⟶ ⦋n⦌ₛ := F
    have h := Fintype.card_le_of_injective (fun i => SemiSimplexCategory.homEquiv G i)
      (SemiSimplexCategory.homEquiv G).injective
    simpa using h
  rcases (Nat.le_of_succ_le_succ hle).lt_or_eq with h | h
  · exact Or.inl h
  · subst h
    refine Or.inr ?_
    rw [show F = 𝟙 _ from semiSimplex_hom_self F]
    rfl

def faceSet (τ : C(Simplex n, ThomSpace q k Y)) (F : CategoryTheory.Over ⦋n⦌ₛ) : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)) :=
  {z | ∀ b, (∀ i, SemiSimplexCategory.homEquiv F.hom i ≠ b) → z.1.1 b = 0}

theorem simplexFace_over {E F : CategoryTheory.Over ⦋n⦌ₛ} (g : E ⟶ F) (x : Simplex E.left.len) :
    simplexFace (r := F.left.len) F.hom (simplexFace g.left x) =
      simplexFace (r := E.left.len) E.hom x := by
  rw [← simplexFace_comp]
  exact congrArg (fun H : E.left ⟶ ⦋n⦌ₛ => simplexFace (r := E.left.len) H x)
    (CategoryTheory.Over.w g)

def incl (τ : C(Simplex n, ThomSpace q k Y)) {E F : CategoryTheory.Over ⦋n⦌ₛ} (g : E ⟶ F) :
    C(zeroSet τ E.hom, zeroSet τ F.hom) :=
  ⟨fun x => ⟨simplexFace g.left x.1,
      (congrArg (fun z => ThomSpace.height (τ z)) (simplexFace_over g x.1)).trans x.2⟩,
    Continuous.subtype_mk ((simplexFace g.left).continuous.comp continuous_subtype_val) _⟩

abbrev faceIncl (τ : C(Simplex n, ThomSpace q k Y)) (F : CategoryTheory.Over ⦋n⦌ₛ) :
    C(zeroSet τ F.hom, zeroSet τ (𝟙 ⦋n⦌ₛ)) :=
  incl τ (AdditiveAdjoint.projectiveAdTopInclusion F)

theorem label_incl (τ : C(Simplex n, ThomSpace q k Y)) {E F : CategoryTheory.Over ⦋n⦌ₛ} (g : E ⟶ F) :
    zeroLabel τ E.hom = (zeroLabel τ F.hom).comp (incl τ g) :=
  zeroLabel_eq_comp _ fun x => by
    change τ (simplexFace F.hom (simplexFace g.left x.1)) = τ (simplexFace E.hom x.1)
    rw [simplexFace_over]

theorem exists_faceLift {τ : C(Simplex n, ThomSpace q k Y)} (F : CategoryTheory.Over ⦋n⦌ₛ)
    (σ : C(Simplex p, zeroSet τ (𝟙 ⦋n⦌ₛ))) (h : Set.range σ ⊆ faceSet τ F) :
    ∃ σ' : C(Simplex p, zeroSet τ F.hom), (faceIncl τ F).comp σ' = σ := by
  have hι : Topology.IsEmbedding (faceIncl τ F) :=
    Topology.IsEmbedding.of_comp (faceIncl τ F).continuous continuous_subtype_val
      ((isEmbedding_simplexFace F.hom).comp Topology.IsEmbedding.subtypeVal)
  have hx : ∀ a, ∃ x : zeroSet τ F.hom, faceIncl τ F x = σ a := fun a => by
    obtain ⟨y, hy⟩ := exists_simplexFace_eq (r := F.left.len) F.hom (σ a).1 (h ⟨a, rfl⟩)
    have h0 : ThomSpace.height (τ (simplexFace (𝟙 ⦋n⦌ₛ) (σ a).1)) = 0 := (σ a).2
    rw [simplexFace_id, ← hy] at h0
    exact ⟨⟨y, h0⟩, Subtype.ext hy⟩
  choose x hx using hx
  have hc : Continuous x := by
    rw [hι.continuous_iff, show faceIncl τ F ∘ x = σ from funext hx]
    exact σ.continuous
  exact ⟨⟨x, hc⟩, ContinuousMap.ext hx⟩

def boundarySieve (τ : C(Simplex n, ThomSpace q k Y)) : CoverSieve (zeroSet τ (𝟙 ⦋n⦌ₛ)) :=
  faceSieve (fun x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ => faceSet τ x.val.face) ⊤

theorem boundarySieve_faceIncl (τ : C(Simplex n, ThomSpace q k Y)) {F : CategoryTheory.Over ⦋n⦌ₛ}
    (hF : F.left.len < n) (σ : C(Simplex p, zeroSet τ F.hom)) :
    (boundarySieve τ).mem p ((faceIncl τ F).comp σ) := by
  refine ⟨⟨⟨F⟩, hF⟩, trivial, ?_⟩
  rintro _ ⟨a, rfl⟩ b hb
  exact simplexFace_apply_of_notMem F.hom (σ a).1 b hb

theorem push_mem_supported {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] (f : C(Z, W))
    (S : Set C(Simplex p, W)) (h : ∀ σ : C(Simplex p, Z), f.comp σ ∈ S) (c : Chains ℤ Z p) :
    push ℤ f p c ∈ Finsupp.supported ℤ ℤ S := by
  induction c using Chains.induction with
  | z => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | unit t a =>
    rw [map_smul, push_generator]
    exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℤ 1 (h t))

def ProjectiveModels (q k n : ℕ) (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ τ : C(Simplex n, ThomSpace q k Y), IsTransverseSimplex τ →
    ∃ D : ChainComplex (Karoubi (PathMatrix Y)) ℤ,
      AdditiveAdjoint.boundedProjectiveChain D ∧ (∀ j : ℤ, j < 0 → IsZero (D.X j)) ∧
      Nonempty (HomotopyEquiv
        ((coverChains (zeroLabel τ (𝟙 ⦋n⦌ₛ))).extend naturalChainEmbedding)
        (((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).obj D))

def HasFacetCycles {q k : ℕ} {Y : Type} [TopologicalSpace Y] (n : ℕ)
    (τ : C(Simplex n, ThomSpace q k Y))
    (z : ∀ p : ℕ, Chains ℤ (zeroSet τ (𝟙 ⦋n⦌ₛ)) p) : Prop :=
  match n, τ, z with
  | 0, _, _ => True
  | r+1, τ, z =>
    ∃ zf : ∀ i : Fin (r+2), ∀ p, Chains ℤ (zeroSet τ (facetMorphism i ≫ 𝟙 ⦋r+1⦌ₛ)) p,
      (∀ i p, IsOrientedZeroChain τ (facetMorphism i ≫ 𝟙 ⦋r+1⦌ₛ) p (zf i p)) ∧
      ∀ p, boundary ℤ p (z (p+1)) = ∑ i : Fin (r+2), (-1 : ℤ)^i.val •
        push ℤ (zeroInclusion τ (𝟙 ⦋r+1⦌ₛ) (facetMorphism i)) p (zf i p)

def BoundaryNondegeneracy (q k n : ℕ) (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ (τ : C(Simplex n, ThomSpace q k Y)), IsTransverseSimplex τ →
  ∀ (T : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (vt : ∀ (p : ℕ) (σ : C(Simplex p, zeroSet τ (𝟙 ⦋n⦌ₛ))),
      pathObj (zeroLabel τ (𝟙 ⦋n⦌ₛ) (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ T.X p)
    (hv : IsVertexChain (zeroLabel τ (𝟙 ⦋n⦌ₛ)) T vt),
    IsCoverModel (zeroLabel τ (𝟙 ⦋n⦌ₛ)) T vt →
    AdditiveAdjoint.boundedProjectiveChain T → (∀ j : ℤ, j < 0 → IsZero (T.X j)) →
  ∀ z : ∀ p : ℕ, Chains ℤ (zeroSet τ (𝟙 ⦋n⦌ₛ)) p,
    (∀ p, p+k ≠ n → z p = 0) → (∀ p, IsOrientedZeroChain τ (𝟙 ⦋n⦌ₛ) p (z p)) →
    (∀ p, boundary ℤ p (z (p+1)) ∈
      Finsupp.supported ℤ ℤ {σ | (boundarySieve τ).mem p σ}) →
    HasFacetCycles n τ z →
  ∀ (B : ChainComplex (Karoubi (PathMatrix Y)) ℤ),
    AdditiveAdjoint.boundedProjectiveChain B → (∀ j : ℤ, j < 0 → IsZero (B.X j)) →
  ∀ g : B ⟶ T, (∀ i, IsSplitMono (g.f i)) →
  ∀ Φ : sieveChains (zeroLabel τ (𝟙 ⦋n⦌ₛ)) (boundarySieve τ) ⟶ naturalModule B, QuasiIso Φ →
    Φ ≫ naturalModuleMap g = sieveChainsToCover (zeroLabel τ (𝟙 ⦋n⦌ₛ)) (boundarySieve τ) ≫
      coverChainMap (zeroLabel τ (𝟙 ⦋n⦌ₛ)) T vt hv.1 →
  ∀ s : AdditiveAdjoint.RelativeSymmetricStructure (pathMatrixAdjoint Y) g ((n : ℤ)-k),
    s.leading = averageDiagonal (zeroLabel τ (𝟙 ⦋n⦌ₛ)) T vt ((n : ℤ)-k) z →
    AdditiveAdjoint.relativeSymmetricNondegenerate (pathMatrixAdjoint Y) s

structure FaceSystem (q k n : ℕ) (Y : Type) [TopologicalSpace Y] where
  simplex : C(Simplex n, ThomSpace q k Y)
  transverse : IsTransverseSimplex simplex
  face : ∀ F : CategoryTheory.Over ⦋n⦌ₛ, F.left.len < n → TransverseAdSimplex q k Y F.left.len
  face_simplex : ∀ F h, (face F h).simplex = simplex.comp (simplexFace (r := F.left.len) F.hom)
  compat : ∀ {E F : CategoryTheory.Over ⦋n⦌ₛ} (f : E ⟶ F) (hE : E.left.len < n) (hF : F.left.len < n),
    face E hE = (face F hF).restrict (r := E.left.len) (m := F.left.len) f.left

namespace FaceSystem

variable (W : FaceSystem q k n Y)

def adSystem : AdditiveAdjoint.ProperFaceAd (pathMatrixAdjoint Y) (k : ℤ) ⦋n⦌ₛ where
  face E h := (W.face E h).ad
  compat f hE hF := by
    rw [W.compat f hE hF]
    rfl

theorem face_apply (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) (x : Simplex F.left.len) :
    (W.face F h).simplex x = W.simplex (simplexFace F.hom x) :=
  DFunLike.congr_fun (W.face_simplex F h) x

theorem face_zeroSet (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) :
    zeroSet (W.face F h).simplex (𝟙 ⦋F.left.len⦌ₛ) =
      zeroSet (r := F.left.len) W.simplex F.hom := by
  ext x
  change ThomSpace.height ((W.face F h).simplex (simplexFace (𝟙 _) x)) = 0 ↔
    ThomSpace.height (W.simplex (simplexFace F.hom x)) = 0
  rw [simplexFace_id, W.face_apply]

def up (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) :
    C(zeroSet (W.face F h).simplex (𝟙 ⦋F.left.len⦌ₛ), zeroSet W.simplex F.hom) :=
  ⟨fun x => ⟨x.1, (Set.ext_iff.mp (W.face_zeroSet F h) x.1).mp x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

def down (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) :
    C(zeroSet W.simplex F.hom, zeroSet (W.face F h).simplex (𝟙 ⦋F.left.len⦌ₛ)) :=
  ⟨fun x => ⟨x.1, (Set.ext_iff.mp (W.face_zeroSet F h) x.1).mpr x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem label_down (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) :
    zeroLabel W.simplex F.hom =
      (zeroLabel (W.face F h).simplex (𝟙 ⦋F.left.len⦌ₛ)).comp (W.down F h) :=
  zeroLabel_eq_comp _ fun x => by
    change (W.face F h).simplex (simplexFace (𝟙 _) x.1) = W.simplex (simplexFace F.hom x.1)
    rw [simplexFace_id, W.face_apply]

abbrev chain (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) : ChainComplex (Karoubi (PathMatrix Y)) ℤ :=
  (W.face F h).ad.val.chain.obj (Over.mk (𝟙 ⦋F.left.len⦌ₛ))

def cyc (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) (p : ℕ) : Chains ℤ (zeroSet W.simplex F.hom) p :=
  push ℤ (W.up F h) p ((W.face F h).cycle (𝟙 _) p)

def ver (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) (p : ℕ)
    (σ : C(Simplex p, zeroSet W.simplex F.hom)) :
    pathObj (zeroLabel W.simplex F.hom (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶
      (W.chain F h).X p :=
  eqToHom (congrArg pathObj (DFunLike.congr_fun (W.label_down F h) _)) ≫
    (W.face F h).vertex (𝟙 _) p ((W.down F h).comp σ)

theorem cyc_eq_zero (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) (p : ℕ) (hp : p+k ≠ F.left.len) :
    W.cyc F h p = 0 := by
  rw [cyc, (W.face F h).cycle_eq_zero (𝟙 _) p hp, map_zero]

theorem cyc_oriented (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) (p : ℕ) :
    IsOrientedZeroChain (r := F.left.len) W.simplex F.hom p (W.cyc F h p) := by
  obtain ⟨⟨r⟩, ⟨⟨⟩⟩, H⟩ := F
  intro hr x e ε hx H₁
  change r = p+k at hr
  subst hr
  rw [cyc, ← map_zsmul]
  refine HasLocalClass.of_val (W.face_zeroSet _ h) (W.up _ h) (fun _ => rfl) _ _ _ _
    fun x' e' hx' hxx htarget hsymm happly => ?_
  have hcoords : (fun u => simplexCoordinates (e'.symm u).1) =
      (fun u => simplexCoordinates (e.symm u).1) := funext fun u => by rw [hsymm]
  have hs : ∀ y, (W.face _ h).simplex (simplexFace (𝟙 _) y) =
      W.simplex (simplexFace (r := p+k) (m := n) H y) := fun y => by
    rw [simplexFace_id]
    exact W.face_apply _ h y
  have hpos : IsSignedParametrization (p := p) (W.face _ h).simplex (𝟙 _) x' e' ε := by
    refine ⟨hx', ?_, fun A hA => ?_⟩
    · rw [hcoords, htarget]
      exact H₁.2.1
    · have hvec : coordinateVector (W.face _ h).simplex (𝟙 ⦋p+k⦌ₛ) =
          coordinateVector (r := p+k) W.simplex H :=
        funext fun c => congrArg ThomSpace.vector (hs (coordinatesSimplex c))
      rw [hcoords, happly, hxx, hvec]
      obtain ⟨y, hy⟩ := hA
      exact H₁.2.2 A ⟨y, ((hs x.1).symm.trans (hxx ▸ hy))⟩
  exact (W.face _ h).cycle_oriented (p := p) (𝟙 _) x' e' ε (hxx ▸ hx) hpos

theorem ver_boundary (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) (p : ℕ)
    (σ : C(Simplex (p+1), zeroSet W.simplex F.hom)) :
    W.ver F h (p+1) σ ≫ (W.chain F h).d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge (zeroLabel W.simplex F.hom) σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ W.ver F h p (σ.comp (facet i))) :=
  vertexBoundary_of_val (W.face_zeroSet F h).symm (W.down F h) (fun _ => rfl) (W.label_down F h)
    (K := W.chain F h) ((W.face F h).vertex (𝟙 _)) (W.ver F h) (fun _ _ => rfl)
    ((W.face F h).vertex_boundary (𝟙 _)) p σ

theorem ver_boundary_zero (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n)
    (σ : C(Simplex 0, zeroSet W.simplex F.hom)) : W.ver F h 0 σ ≫ (W.chain F h).d 0 (-1) = 0 :=
  vertexBoundaryZero_of_val (W.down F h) (K := W.chain F h) ((W.face F h).vertex (𝟙 _) 0) σ _
    ((W.face F h).vertex_boundary_zero (𝟙 _))

theorem cover_model (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) :
    IsCoverModel (zeroLabel W.simplex F.hom) (W.chain F h) (W.ver F h) :=
  IsCoverModel.of_val (W.face_zeroSet F h).symm (W.down F h) (fun _ => rfl) (W.label_down F h)
    (K := W.chain F h) (v := (W.face F h).vertex (𝟙 _)) (v' := W.ver F h) (fun _ _ => rfl)
    ((W.face F h).cover_model (𝟙 _))

theorem face_pairing (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) :
    (W.face F h).ad.val.pairing (Over.mk (𝟙 ⦋F.left.len⦌ₛ)) =
      (averageDiagonal (zeroLabel W.simplex F.hom) (W.chain F h) (W.ver F h)
        ((F.left.len : ℤ)-k) (W.cyc F h), 0) :=
  ((W.face F h).ad_pairing (𝟙 _)).trans (congrArg
    (fun a => (AdditiveAdjoint.averageGradedPairing (pathMatrixAdjoint Y)
      (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y))
      (W.chain F h) ((F.left.len : ℤ)-k) a, 0))
    (cycleDiagonal_of_val (W.face_zeroSet F h).symm (W.down F h) (W.up F h) (fun _ => rfl)
      (fun _ => rfl) (W.label_down F h) (K := W.chain F h) (v := (W.face F h).vertex (𝟙 _))
      (v' := W.ver F h) (fun _ _ => rfl) ((F.left.len : ℤ)-k) ((W.face F h).cycle (𝟙 _))).symm)

def faceMap (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) {s : ℕ} (G : ⦋s⦌ₛ ⟶ ⦋F.left.len⦌ₛ)
    (H : ⦋s⦌ₛ ⟶ ⦋n⦌ₛ) (hH : G ≫ (show ⦋F.left.len⦌ₛ ⟶ ⦋n⦌ₛ from F.hom) = H) :
    C(zeroSet (W.face F h).simplex G, zeroSet W.simplex H) :=
  ⟨fun x => ⟨x.1, show ThomSpace.height (W.simplex (simplexFace H x.1)) = 0 by
      have h0 : ThomSpace.height ((W.face F h).simplex (simplexFace G x.1)) = 0 := x.2
      rw [W.face_apply] at h0
      subst hH
      rw [simplexFace_comp]
      exact h0⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem cyc_boundary {s : ℕ} (H : ⦋s+1⦌ₛ ⟶ ⦋n⦌ₛ) (h : s+1 < n) (p : ℕ) (h' : s < n) :
    boundary ℤ p (W.cyc (Over.mk H) h (p+1)) = ∑ i : Fin (s+2), (-1 : ℤ)^i.val •
      push ℤ (zeroInclusion W.simplex H (facetMorphism i)) p
        (W.cyc (Over.mk (facetMorphism i ≫ H)) h' p) := by
  have eq₁ : boundary ℤ p (W.cyc (Over.mk H) h (p+1)) =
      push ℤ (W.up (Over.mk H) h) p
        (boundary ℤ p ((W.face (Over.mk H) h).cycle (𝟙 _) (p+1))) :=
    (push_boundary _ _ _ _).symm
  refine eq₁.trans ?_
  refine (congrArg (push ℤ (W.up (CategoryTheory.Over.mk H) h) p)
    ((W.face (CategoryTheory.Over.mk H) h).cycle_boundary (r := s) (𝟙 _) p)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  refine congrArg _ ?_
  let E : CategoryTheory.Over ⦋n⦌ₛ := Over.mk (facetMorphism i ≫ H)
  let f : E ⟶ Over.mk H := Over.homMk (facetMorphism i) rfl
  let β := (incl W.simplex f).comp
    (W.faceMap (CategoryTheory.Over.mk H) h (facetMorphism i) (facetMorphism i ≫ H) rfl)
  have left : push ℤ (W.up (Over.mk H) h) p (push ℤ
        (zeroInclusion (W.face (Over.mk H) h).simplex (𝟙 _) (facetMorphism i)) p
        ((W.face (Over.mk H) h).cycle (facetMorphism i ≫ 𝟙 _) p)) =
      push ℤ β p ((W.face (Over.mk H) h).cycle (facetMorphism i) p) := by
    rw [push_comp]
    exact (W.face (Over.mk H) h).push_cycle_congr (Category.comp_id _) _ _
      (fun a b hab => Subtype.ext (congrArg (simplexFace (facetMorphism i)) hab)) p
  have right : push ℤ (zeroInclusion W.simplex H (facetMorphism i)) p (W.cyc E h' p) =
      push ℤ β p ((W.face (Over.mk H) h).cycle (facetMorphism i) p) := by
    rw [cyc, push_comp]
    exact TransverseAdSimplex.cycle_of_restrict (W.compat f h' h) _ _
      (fun a b hab => Subtype.ext (congrArg (simplexFace (facetMorphism i)) hab)) p
  exact left.trans right.symm

theorem ver_face {E F : CategoryTheory.Over ⦋n⦌ₛ} (g : E ⟶ F) (hE : E.left.len < n) (hF : F.left.len < n)
    (p : ℕ) (σ : C(Simplex p, zeroSet W.simplex E.hom))
    (he : pathObj (zeroLabel W.simplex F.hom (incl W.simplex g
          (σ (FunctionSimplex.stdSimplex.vertex 0)))) =
        pathObj (zeroLabel W.simplex E.hom (σ (FunctionSimplex.stdSimplex.vertex 0)))) :
    W.ver F hF p ((incl W.simplex g).comp σ) = eqToHom he ≫ W.ver E hE p σ ≫
      (W.adSystem.step (x := ⟨E, hE⟩) (y := ⟨F, hF⟩) (ObjectProperty.homMk g)).f p := by
  let w : CategoryTheory.Over.mk (show ⦋E.left.len⦌ₛ ⟶ ⦋F.left.len⦌ₛ from g.left) ⟶
      CategoryTheory.Over.mk (𝟙 ⦋F.left.len⦌ₛ) :=
    CategoryTheory.Over.homMk g.left (Category.comp_id _)
  have e₁ : pathObj (zeroLabel (W.face F hF).simplex (𝟙 ⦋F.left.len⦌ₛ)
        (((W.down F hF).comp ((incl W.simplex g).comp σ))
          (FunctionSimplex.stdSimplex.vertex 0))) =
      pathObj (zeroLabel (W.face E hE).simplex (𝟙 ⦋E.left.len⦌ₛ)
        (((W.down E hE).comp σ) (FunctionSimplex.stdSimplex.vertex 0))) :=
    (congrArg pathObj (DFunLike.congr_fun (W.label_down F hF) _)).symm.trans
      (he.trans (congrArg pathObj (DFunLike.congr_fun (W.label_down E hE) _)))
  have e₂ : (W.chain E hE).X p =
      ((W.face F hF).ad.val.chain.obj (CategoryTheory.Over.mk
        (show ⦋E.left.len⦌ₛ ⟶ ⦋F.left.len⦌ₛ from g.left))).X p :=
    congrArg (fun K : ChainComplex (Karoubi (PathMatrix Y)) ℤ => K.X p)
      (W.adSystem.top_eq (x := ⟨E, hE⟩) (y := ⟨F, hF⟩) (ObjectProperty.homMk g))
  have h := (W.face F hF).vertex_face (W.face E hE) g.left (W.compat g hE hF) p
    ((W.down E hE).comp σ) ((W.down F hF).comp ((incl W.simplex g).comp σ)) (fun _ => rfl) w rfl
    e₁ e₂
  unfold ver
  rw [h]
  exact eqToHom_comp_eqToHom_eq _ _ _ _ _ e₂ _ _
    (W.adSystem.step_f (x := ⟨E, hE⟩) (y := ⟨F, hF⟩) (ObjectProperty.homMk g) p w e₂)

theorem isZero_chain (F : CategoryTheory.Over ⦋n⦌ₛ) (h : F.left.len < n) (j : ℤ) (hj : j < 0) :
    IsZero ((W.chain F h).X j) :=
  (W.face F h).chain_negative (𝟙 _) j hj

end FaceSystem

namespace FaceSystem

theorem push_cyc_congr (W : FaceSystem q k n Y) {t t' : ℕ} {H H' : ⦋t⦌ₛ ⟶ ⦋n⦌ₛ}
    (h : t < n) (h' : t < n) (e : H = H') {Z : Set (Simplex t')}
    (ψ : C(zeroSet W.simplex H, Z)) (ψ' : C(zeroSet W.simplex H', Z))
    (hψ : ∀ a b, a.1 = b.1 → ψ a = ψ' b) (p : ℕ) :
    push ℤ ψ p (W.cyc (CategoryTheory.Over.mk H) h p) =
      push ℤ ψ' p (W.cyc (CategoryTheory.Over.mk H') h' p) := by
  subst e
  obtain rfl : ψ = ψ' := ContinuousMap.ext fun a => hψ a a rfl
  rfl

variable (W : FaceSystem q k (s+1) Y)

def facetSum (p : ℕ) : Chains ℤ (zeroSet W.simplex (𝟙 ⦋s+1⦌ₛ)) p :=
  ∑ i : Fin (s+2), (-1 : ℤ)^i.val •
    push ℤ (zeroInclusion W.simplex (𝟙 ⦋s+1⦌ₛ) (facetMorphism i)) p
      (W.cyc (CategoryTheory.Over.mk (facetMorphism i ≫ 𝟙 ⦋s+1⦌ₛ)) (Nat.lt_succ_self s) p)

theorem facetSum_eq_zero (p : ℕ) (hp : p+k ≠ s) : W.facetSum p = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [W.cyc_eq_zero _ _ p hp, map_zero, smul_zero]

theorem boundary_facetSum (p : ℕ) : boundary ℤ p (W.facetSum (p+1)) = 0 := by
  by_cases hp : p+1+k = s
  swap
  · rw [W.facetSum_eq_zero _ hp, map_zero]
  obtain ⟨t, rfl⟩ : ∃ t, s = t+1 := ⟨p+k, by omega⟩
  let F : Fin (t+3) → Fin (t+2) → Chains ℤ (zeroSet W.simplex (𝟙 ⦋t+1+1⦌ₛ)) p := fun i j =>
    push ℤ ((zeroInclusion W.simplex (𝟙 ⦋t+1+1⦌ₛ) (facetMorphism i)).comp
        (zeroInclusion W.simplex (facetMorphism i ≫ 𝟙 ⦋t+1+1⦌ₛ) (facetMorphism j))) p
      (W.cyc (CategoryTheory.Over.mk
        (facetMorphism j ≫ facetMorphism i ≫ 𝟙 ⦋t+1+1⦌ₛ)) (by change t < t+1+1; omega) p)
  have h₁ : boundary ℤ p (W.facetSum (p+1)) =
      ∑ i : Fin (t+3), (-1 : ℤ)^i.val • ∑ j : Fin (t+2), (-1 : ℤ)^j.val • F i j := by
    rw [facetSum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    refine congrArg _ ?_
    refine (push_boundary _ _ _ _).symm.trans ?_
    refine (congrArg (push ℤ (zeroInclusion W.simplex (𝟙 ⦋t+1+1⦌ₛ) (facetMorphism i)) p)
      (W.cyc_boundary (facetMorphism i ≫ 𝟙 ⦋t+1+1⦌ₛ) (Nat.lt_succ_self _) p
        (by omega))).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, push_comp]
  rw [h₁]
  refine AlternatingSum.sum_eq_zero ℤ F fun j i h => ?_
  refine W.push_cyc_congr _ _ ?_ _ _ (fun a b hab => Subtype.ext ?_) p
  · rw [← Category.assoc, ← Category.assoc, facetMorphism_comp_facetMorphism i j h]
  · change simplexFace (facetMorphism j.castSucc) (simplexFace (facetMorphism i) a.1) =
      simplexFace (facetMorphism i.succ) (simplexFace (facetMorphism j) b.1)
    rw [← simplexFace_comp, ← simplexFace_comp, facetMorphism_comp_facetMorphism i j h, hab]

theorem facetSum_mem_cycles (p : ℕ) :
    W.facetSum p ∈ (singularComplex ℤ (zeroSet W.simplex (𝟙 ⦋s+1⦌ₛ))).cycles p := by
  cases p with
  | zero => exact trivial
  | succ p => exact W.boundary_facetSum p

theorem facetSum_eq_faceIncl (p : ℕ) : W.facetSum p =
    ∑ i : Fin (s+2), (-1 : ℤ)^i.val •
      push ℤ (faceIncl W.simplex (CategoryTheory.Over.mk (facetMorphism i))) p
        (W.cyc (CategoryTheory.Over.mk (facetMorphism i)) (Nat.lt_succ_self s) p) := by
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  exact W.push_cyc_congr _ _ (Category.comp_id (facetMorphism i)) _ _
    (fun a b hab => Subtype.ext (congrArg (simplexFace (facetMorphism i)) hab)) p

theorem exists_topCycle_succ :
    ∃ z : ∀ p : ℕ, Chains ℤ (zeroSet W.simplex (𝟙 ⦋s+1⦌ₛ)) p,
      (∀ p, p+k ≠ s+1 → z p = 0) ∧
      (∀ p, IsOrientedZeroChain W.simplex (𝟙 ⦋s+1⦌ₛ) p (z p)) ∧
      ∀ p, boundary ℤ p (z (p+1)) = W.facetSum p := by
  have h0 : ∃ c : Chains ℤ (zeroSet W.simplex (𝟙 ⦋s+1⦌ₛ)) 0,
      (0+k ≠ s+1 → c = 0) ∧ IsOrientedZeroChain W.simplex (𝟙 ⦋s+1⦌ₛ) 0 c := by
    by_cases hr : s+1 = 0+k
    · obtain ⟨c, hc⟩ := exists_zeroPointChain W.transverse (𝟙 ⦋s+1⦌ₛ) hr
      exact ⟨c, fun h => absurd hr.symm h, hc⟩
    · exact ⟨0, fun _ => rfl, fun hr' => absurd hr' hr⟩
  have hsucc : ∀ p, ∃ c : Chains ℤ (zeroSet W.simplex (𝟙 ⦋s+1⦌ₛ)) (p+1),
      (p+1+k ≠ s+1 → c = 0) ∧ IsOrientedZeroChain W.simplex (𝟙 ⦋s+1⦌ₛ) (p+1) c ∧
        boundary ℤ p c = W.facetSum p := by
    intro p
    by_cases hr : s = p+k
    · obtain ⟨c, hc, hor⟩ := exists_zeroFilling W.transverse hr (𝟙 ⦋s+1⦌ₛ)
        (fun i => W.cyc (CategoryTheory.Over.mk (facetMorphism i ≫ 𝟙 ⦋s+1⦌ₛ))
          (Nat.lt_succ_self s) p)
        (W.facetSum_mem_cycles p) (fun i => W.cyc_oriented
          (CategoryTheory.Over.mk (facetMorphism i ≫ 𝟙 ⦋s+1⦌ₛ)) (Nat.lt_succ_self s) p)
      exact ⟨c, fun h => absurd (show p+1+k = s+1 by omega) h, hor, hc⟩
    · refine ⟨0, fun _ => rfl, fun hr' => absurd (show s = p+k by omega) hr, ?_⟩
      rw [map_zero, W.facetSum_eq_zero p (Ne.symm hr)]
  obtain ⟨c, hc⟩ := h0
  choose y hy using hsucc
  refine ⟨fun p => match p with
    | 0 => c
    | p+1 => y p, fun p => ?_, fun p => ?_, fun p => (hy p).2.2⟩
  · cases p with
    | zero => exact hc.1
    | succ p => exact (hy p).1
  · cases p with
    | zero => exact hc.2
    | succ p => exact (hy p).2.1

theorem exists_topCycle_zero (W : FaceSystem q k 0 Y) :
    ∃ z : ∀ p : ℕ, Chains ℤ (zeroSet W.simplex (𝟙 ⦋0⦌ₛ)) p,
      (∀ p, p+k ≠ 0 → z p = 0) ∧
      (∀ p, IsOrientedZeroChain W.simplex (𝟙 ⦋0⦌ₛ) p (z p)) ∧
      ∀ p, boundary ℤ p (z (p+1)) = 0 := by
  have h0 : ∃ c : Chains ℤ (zeroSet W.simplex (𝟙 ⦋0⦌ₛ)) 0,
      (0+k ≠ 0 → c = 0) ∧ IsOrientedZeroChain W.simplex (𝟙 ⦋0⦌ₛ) 0 c := by
    by_cases hr : 0 = 0+k
    · obtain ⟨c, hc⟩ := exists_zeroPointChain W.transverse (𝟙 ⦋0⦌ₛ) hr
      exact ⟨c, fun h => absurd hr.symm h, hc⟩
    · exact ⟨0, fun _ => rfl, fun hr' => absurd hr' hr⟩
  obtain ⟨c, hc⟩ := h0
  refine ⟨fun p => match p with
    | 0 => c
    | _+1 => 0, fun p => ?_, fun p => ?_, fun _ => map_zero _⟩
  · cases p with
    | zero => exact hc.1
    | succ p => exact fun _ => rfl
  · cases p with
    | zero => exact hc.2
    | succ p => exact fun hr => absurd hr (by omega)

theorem facet_len (h : 0 < n) (i : Fin (n+1)) :
    (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ h i).obj.left.len + 1 = n := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ s => rfl

def boundarySum (W : FaceSystem q k n Y) (p : ℕ) :
    Chains ℤ (zeroSet W.simplex (𝟙 ⦋n⦌ₛ)) p :=
  if h : 0 < n then
    ∑ i : Fin (n+1), (-1 : ℤ)^i.val •
      push ℤ (faceIncl W.simplex (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ h i).obj) p
        (W.cyc (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ h i).obj
          (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ h i).property p)
  else 0

theorem boundarySum_mem (W : FaceSystem q k n Y) (p : ℕ) :
    W.boundarySum p ∈ Finsupp.supported ℤ ℤ {σ | (boundarySieve W.simplex).mem p σ} := by
  unfold boundarySum
  split
  · rename_i h
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (push_mem_supported _ _ (fun σ => ?_) _)
    exact boundarySieve_faceIncl W.simplex
      (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ h i).property σ
  · exact zero_mem _

theorem exists_topCycle (W : FaceSystem q k n Y) :
    ∃ z : ∀ p : ℕ, Chains ℤ (zeroSet W.simplex (𝟙 ⦋n⦌ₛ)) p,
      (∀ p, p+k ≠ n → z p = 0) ∧ (∀ p, IsOrientedZeroChain W.simplex (𝟙 ⦋n⦌ₛ) p (z p)) ∧
      ∀ p, boundary ℤ p (z (p+1)) = W.boundarySum p := by
  cases n with
  | zero =>
    obtain ⟨z, h₁, h₂, h₃⟩ := W.exists_topCycle_zero
    refine ⟨z, h₁, h₂, fun p => (h₃ p).trans ?_⟩
    unfold boundarySum
    split
    · rename_i h
      exact absurd h (Nat.lt_irrefl 0)
    · rfl
  | succ s =>
    obtain ⟨z, h₁, h₂, h₃⟩ := W.exists_topCycle_succ
    refine ⟨z, h₁, h₂, fun p => ?_⟩
    refine (h₃ p).trans ((W.facetSum_eq_faceIncl p).trans ?_)
    unfold boundarySum
    split
    · rfl
    · rename_i h
      exact absurd (Nat.succ_pos s) h

theorem hasFacetCycles {n : ℕ} (W : FaceSystem q k n Y)
    (z : ∀ p : ℕ, Chains ℤ (zeroSet W.simplex (𝟙 ⦋n⦌ₛ)) p)
    (hz : ∀ p, boundary ℤ p (z (p+1)) = W.boundarySum p) : HasFacetCycles n W.simplex z := by
  cases n with
  | zero => trivial
  | succ s =>
    refine ⟨fun i p => W.cyc (CategoryTheory.Over.mk (facetMorphism i ≫ 𝟙 ⦋s+1⦌ₛ))
      (Nat.lt_succ_self s) p, fun i p => W.cyc_oriented (CategoryTheory.Over.mk (facetMorphism i ≫ 𝟙 ⦋s+1⦌ₛ))
        (Nat.lt_succ_self s) p, fun p => (hz p).trans ?_⟩
    refine Eq.trans ?_ (W.facetSum_eq_faceIncl p).symm
    exact dite_eq_left (Nat.succ_pos s)

end FaceSystem

theorem faceIncl_comp_injective (τ : C(Simplex n, ThomSpace q k Y))
    (F : CategoryTheory.Over ⦋n⦌ₛ) (σ σ' : C(Simplex p, zeroSet τ F.hom))
    (h : (faceIncl τ F).comp σ = (faceIncl τ F).comp σ') : σ = σ' := by
  refine ContinuousMap.ext fun a => Subtype.ext ?_
  exact (isEmbedding_simplexFace (r := F.left.len) F.hom).injective
    (congrArg Subtype.val (DFunLike.congr_fun h a))

theorem label_faceIncl (τ : C(Simplex n, ThomSpace q k Y)) (F : CategoryTheory.Over ⦋n⦌ₛ)
    (x : zeroSet τ F.hom) :
    zeroLabel τ F.hom x = zeroLabel τ (𝟙 ⦋n⦌ₛ) (faceIncl τ F x) :=
  DFunLike.congr_fun (label_incl τ (AdditiveAdjoint.projectiveAdTopInclusion F)) x

theorem faceIncl_incl (τ : C(Simplex n, ThomSpace q k Y)) {E F : CategoryTheory.Over ⦋n⦌ₛ}
    (g : E ⟶ F) : (faceIncl τ F).comp (incl τ g) = faceIncl τ E :=
  ContinuousMap.ext fun x => Subtype.ext (simplexFace_over g x.1)

theorem faceIncl_top (τ : C(Simplex n, ThomSpace q k Y)) (x) :
    faceIncl τ (AdditiveAdjoint.projectiveAdTop ⦋n⦌ₛ) x = x :=
  Subtype.ext (simplexFace_id x.1)

theorem exists_face_inter (τ : C(Simplex n, ThomSpace q k Y))
    (x y : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ) (p : ℕ)
    (σ : C(Simplex p, zeroSet τ (𝟙 ⦋n⦌ₛ))) (hx : Set.range σ ⊆ faceSet τ x.val.face)
    (hy : Set.range σ ⊆ faceSet τ y.val.face) :
    ∃ z, z ≤ x ∧ z ≤ y ∧ Set.range σ ⊆ faceSet τ z.val.face := by
  classical
  let ex : Fin (x.val.face.left.len+1) ↪o Fin (n+1) :=
    SemiSimplexCategory.homEquiv x.val.face.hom
  let ey : Fin (y.val.face.left.len+1) ↪o Fin (n+1) :=
    SemiSimplexCategory.homEquiv y.val.face.hom
  let J : Finset (Fin (n+1)) := Finset.univ.image ex ∩ Finset.univ.image ey
  have hsupp : ∀ a b, b ∉ J → (σ a).1.1 b = 0 := by
    intro a b hb
    rw [Finset.mem_inter, not_and_or] at hb
    rcases hb with hb | hb
    · exact hx ⟨a, rfl⟩ b fun i hi => hb (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    · exact hy ⟨a, rfl⟩ b fun i hi => hb (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have hne : J.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have h₁ := FunctionSimplex.stdSimplex.sum_eq_one
      (σ (FunctionSimplex.stdSimplex.vertex 0)).1
    have h₀ : ∑ b, (σ (FunctionSimplex.stdSimplex.vertex 0)).1.1 b = 0 :=
      Finset.sum_eq_zero fun b _ => hsupp _ b (by rw [he]; exact Finset.notMem_empty b)
    exact zero_ne_one (h₀.symm.trans h₁)
  obtain ⟨m, hm⟩ : ∃ m, J.card = m+1 := ⟨J.card-1, by have := hne.card_pos; omega⟩
  let G : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ := SemiSimplexCategory.homEquiv.symm (J.orderEmbOfFin hm)
  have hrange : ∀ b, b ∈ J ↔ ∃ i, SemiSimplexCategory.homEquiv G i = b := fun b => by
    change b ∈ J ↔ b ∈ Set.range (J.orderEmbOfFin hm)
    rw [Finset.range_orderEmbOfFin]
    rfl
  have hmn : m < n := by
    have h₁ : J.card ≤ (Finset.univ.image ex).card :=
      Finset.card_le_card Finset.inter_subset_left
    have h₂ : (Finset.univ.image ex).card ≤ x.val.face.left.len+1 :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
    have h₃ : x.val.face.left.len < n := x.property
    omega
  refine ⟨⟨⟨CategoryTheory.Over.mk G⟩, hmn⟩, ?_, ?_, ?_⟩
  · change Set.range (SemiSimplexCategory.homEquiv G) ⊆ Set.range ex
    rintro _ ⟨i, rfl⟩
    have h := Finset.mem_inter.mp ((hrange _).mpr ⟨i, rfl⟩)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h.1
    exact ⟨j, hj⟩
  · change Set.range (SemiSimplexCategory.homEquiv G) ⊆ Set.range ey
    rintro _ ⟨i, rfl⟩
    have h := Finset.mem_inter.mp ((hrange _).mpr ⟨i, rfl⟩)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h.2
    exact ⟨j, hj⟩
  · rintro _ ⟨a, rfl⟩ b hb
    refine hsupp a b fun hbJ => ?_
    obtain ⟨i, hi⟩ := (hrange b).mp hbJ
    exact hb i hi

theorem faceSet_mono (τ : C(Simplex n, ThomSpace q k Y)) :
    Monotone fun x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ => faceSet τ x.val.face := by
  intro x y h z hz b hb
  refine hz b fun i hi => ?_
  obtain ⟨j, hj⟩ := (show x.val.range ⊆ y.val.range from h) ⟨i, rfl⟩
  exact hb j (hj.trans hi)

theorem eqToHom_comp_comp {𝒞 : Type*} [Category 𝒞] {a b c d e : 𝒞} (h₁ : a = b) (h₂ : b = c)
    (h₃ : a = c) (v : c ⟶ d) (t : d ⟶ e) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ v ≫ t = (eqToHom h₃ ≫ v) ≫ t := by
  subst h₁ h₂
  simp only [eqToHom_refl, Category.id_comp]

theorem eqToHom_comp_of_square {𝒞 : Type*} [Category 𝒞] {a b c d e : 𝒞} (h₁ : c = a) (h₂ : d = b)
    (m : c ⟶ d) (m' : a ⟶ b) (hm : eqToHom h₁ ≫ m' = m ≫ eqToHom h₂) (h₃ : a = c) (h₄ : b = d)
    (u : d ⟶ e) : eqToHom h₃ ≫ m ≫ u = m' ≫ eqToHom h₄ ≫ u := by
  subst h₁ h₂
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hm
  subst hm
  simp only [eqToHom_refl, Category.id_comp]

theorem eqToHom_cancel {𝒞 : Type*} [Category 𝒞] {a b c d : 𝒞} (h₁ : a = b) (h₂ : b = a)
    (u : a ⟶ c) (m : c ⟶ d) : u ≫ m = eqToHom h₁ ≫ (eqToHom h₂ ≫ u) ≫ m := by
  subst h₁
  simp only [eqToHom_refl, Category.id_comp]

theorem hfunext_of_val {Z₁ Z₂ : Set (Simplex s)} (hZ : Z₁ = Z₂) (φ : C(Z₁, Z₂))
    (hφ : ∀ y, (φ y).1 = y.1) {f₁ : C(Z₁, Y)} {f₂ : C(Z₂, Y)} (hf : f₁ = f₂.comp φ)
    {A₁ A₂ : Karoubi (PathMatrix Y)} (hA : A₁ = A₂)
    (v₁ : ∀ σ : C(Simplex p, Z₁), pathObj (f₁ (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ A₁)
    (v₂ : ∀ σ : C(Simplex p, Z₂), pathObj (f₂ (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ A₂)
    (h : ∀ σ₁ σ₂, (∀ a, (σ₁ a).1 = (σ₂ a).1) → HEq (v₁ σ₁) (v₂ σ₂)) : HEq v₁ v₂ := by
  subst hZ hA
  obtain rfl : φ = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (hφ y)
  obtain rfl : f₁ = f₂ := hf
  exact heq_of_eq (funext fun σ => eq_of_heq (h σ σ fun _ => rfl))

structure FaceData (τ : C(Simplex n, ThomSpace q k Y)) (T : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
    (U : CategoryTheory.Over ⦋n⦌ₛ) where
  chain : ChainComplex (Karoubi (PathMatrix Y)) ℤ
  cycle : ∀ p : ℕ, Chains ℤ (zeroSet τ U.hom) p
  vertex : ∀ (p : ℕ) (σ : C(Simplex p, zeroSet τ U.hom)),
    pathObj (zeroLabel τ U.hom (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ chain.X p
  leg : chain ⟶ T

def FaceData.pairing {τ : C(Simplex n, ThomSpace q k Y)}
    {T : ChainComplex (Karoubi (PathMatrix Y)) ℤ} {U : CategoryTheory.Over ⦋n⦌ₛ}
    (D : FaceData τ T U) : AdditiveAdjoint.QuasiSymmetricStructure (pathMatrixAdjoint Y) D.chain
      ((U.left.len : ℤ)-k) :=
  (averageDiagonal (zeroLabel τ U.hom) D.chain D.vertex ((U.left.len : ℤ)-k) D.cycle, 0)

structure FaceData.IsGood {τ : C(Simplex n, ThomSpace q k Y)}
    {T : ChainComplex (Karoubi (PathMatrix Y)) ℤ} {U : CategoryTheory.Over ⦋n⦌ₛ}
    (D : FaceData τ T U)
    (vt : ∀ (p : ℕ) (σ : C(Simplex p, zeroSet τ (𝟙 ⦋n⦌ₛ))),
      pathObj (zeroLabel τ (𝟙 ⦋n⦌ₛ) (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ T.X p) : Prop where
  bounded : AdditiveAdjoint.boundedProjectiveChain D.chain
  negative : ∀ j : ℤ, j < 0 → IsZero (D.chain.X j)
  cycle_eq_zero : ∀ p, p+k ≠ U.left.len → D.cycle p = 0
  oriented : ∀ p, IsOrientedZeroChain (r := U.left.len) τ U.hom p (D.cycle p)
  vertex_chain : IsVertexChain (zeroLabel τ U.hom) D.chain D.vertex
  cover_model : IsCoverModel (zeroLabel τ U.hom) D.chain D.vertex
  split : ∀ j, IsSplitMono (D.leg.f j)
  vertex_leg : ∀ (p : ℕ) (σ : C(Simplex p, zeroSet τ U.hom))
    (he : pathObj (zeroLabel τ U.hom (σ (FunctionSimplex.stdSimplex.vertex 0))) =
      pathObj (zeroLabel τ (𝟙 ⦋n⦌ₛ)
        (((faceIncl τ U).comp σ) (FunctionSimplex.stdSimplex.vertex 0)))),
    D.vertex p σ ≫ D.leg.f p = eqToHom he ≫ vt p ((faceIncl τ U).comp σ)

namespace FaceSystem

variable (W : FaceSystem q k n Y)

abbrev boundaryColimit : ChainComplex (Karoubi (PathMatrix Y)) ℤ :=
  lowerColimit W.adSystem.faceDiagram W.adSystem.latching ⊤

def v (x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ) (p : ℕ)
    (σ : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ)))
    (h : Set.range σ ⊆ faceSet W.simplex x.val.face) :
    pathObj (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ) (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶
      (W.adSystem.faceDiagram.obj x).X p :=
  eqToHom (congrArg pathObj
    ((congrArg (fun t : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ)) =>
        zeroLabel W.simplex (𝟙 ⦋n⦌ₛ) (t (FunctionSimplex.stdSimplex.vertex 0)))
      (Classical.choose_spec (exists_faceLift x.val.face σ h))).symm.trans
      (label_faceIncl W.simplex x.val.face _).symm)) ≫
    W.ver x.val.face x.property p (Classical.choose (exists_faceLift x.val.face σ h))

theorem v_eq (x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ) (p : ℕ)
    (σ : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ)))
    (h : Set.range σ ⊆ faceSet W.simplex x.val.face)
    (σ' : C(Simplex p, zeroSet W.simplex x.val.face.hom))
    (e : (faceIncl W.simplex x.val.face).comp σ' = σ)
    (he : pathObj (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ) (σ (FunctionSimplex.stdSimplex.vertex 0))) =
      pathObj (zeroLabel W.simplex x.val.face.hom (σ' (FunctionSimplex.stdSimplex.vertex 0)))) :
    W.v x p σ h = eqToHom he ≫ W.ver x.val.face x.property p σ' := by
  have h' : Classical.choose (exists_faceLift x.val.face σ h) = σ' :=
    faceIncl_comp_injective _ _ _ _
      ((Classical.choose_spec (exists_faceLift x.val.face σ h)).trans e.symm)
  subst h'
  rfl

theorem v_natural (x y : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ) (h : x ≤ y) (p : ℕ)
    (σ : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ)))
    (hσ : Set.range σ ⊆ faceSet W.simplex x.val.face)
    (hσ' : Set.range σ ⊆ faceSet W.simplex y.val.face) :
    W.v y p σ hσ' = W.v x p σ hσ ≫ (W.adSystem.faceDiagram.map (homOfLE h)).f p := by
  obtain ⟨σ', rfl⟩ := exists_faceLift x.val.face σ hσ
  let g : x.val.face ⟶ y.val.face := AdditiveAdjoint.simplexOverHomOfRange h
  have e : (faceIncl W.simplex y.val.face).comp ((incl W.simplex g).comp σ') =
      (faceIncl W.simplex x.val.face).comp σ' := by
    rw [← ContinuousMap.comp_assoc, faceIncl_incl]
  have hx := congrArg pathObj (label_faceIncl W.simplex x.val.face
    (σ' (FunctionSimplex.stdSimplex.vertex 0))).symm
  have hy : pathObj (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)
        (((faceIncl W.simplex x.val.face).comp σ') (FunctionSimplex.stdSimplex.vertex 0))) =
      pathObj (zeroLabel W.simplex y.val.face.hom
        (((incl W.simplex g).comp σ') (FunctionSimplex.stdSimplex.vertex 0))) :=
    (congrArg (fun t : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ)) =>
      pathObj (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ) (t (FunctionSimplex.stdSimplex.vertex 0)))) e.symm).trans
      (congrArg pathObj (label_faceIncl W.simplex y.val.face _).symm)
  have he := hy.symm.trans hx
  rw [W.v_eq x p _ hσ σ' rfl hx, W.v_eq y p _ hσ' ((incl W.simplex g).comp σ') e hy,
    W.ver_face g x.property y.property p σ' he]
  exact eqToHom_comp_comp _ _ _ _ _

theorem v_boundary (x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ) (p : ℕ)
    (σ : C(Simplex (p+1), zeroSet W.simplex (𝟙 ⦋n⦌ₛ)))
    (hσ : Set.range σ ⊆ faceSet W.simplex x.val.face) :
    W.v x (p+1) σ hσ ≫ (W.adSystem.faceDiagram.obj x).d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫
            W.v x p (σ.comp (facet i)) ((Set.range_comp_subset_range (facet i) σ).trans hσ)) := by
  obtain ⟨σ', rfl⟩ := exists_faceLift x.val.face σ hσ
  rw [W.v_eq x (p+1) _ hσ σ' rfl (congrArg pathObj (label_faceIncl W.simplex x.val.face
    (σ' (FunctionSimplex.stdSimplex.vertex 0))).symm)]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (CategoryStruct.comp (eqToHom _))
    (W.ver_boundary x.val.face x.property p σ')).trans ?_
  refine (Preadditive.comp_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (Preadditive.comp_zsmul _ _ _).trans (congrArg _ ?_)
  rw [W.v_eq x p (((faceIncl W.simplex x.val.face).comp σ').comp (facet i)) _
    (σ'.comp (facet i)) rfl (congrArg pathObj (label_faceIncl W.simplex x.val.face _).symm)]
  exact eqToHom_comp_of_square _ _ _ _
    (eqToHom_pathHom_singularEdge (faceIncl W.simplex x.val.face)
      (label_incl W.simplex (AdditiveAdjoint.projectiveAdTopInclusion x.val.face)) σ'
      (FunctionSimplex.stdSimplex.vertex 0) (facet i (FunctionSimplex.stdSimplex.vertex 0))
      (congrArg pathObj (label_faceIncl W.simplex x.val.face _))
      (congrArg pathObj (label_faceIncl W.simplex x.val.face _))) _ _ _

theorem quasiIso_base (x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ) :
    QuasiIso (faceComparisonMap (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ))
      (fun x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ => faceSet W.simplex x.val.face)
      (faceSet_mono W.simplex) (exists_face_inter W.simplex) W.adSystem.faceDiagram
      W.adSystem.latching W.v (fun x y h p σ hσ => W.v_natural x y h p σ hσ _) W.v_boundary
      (LowerSet.Iic x)) := by
  have hι : Topology.IsEmbedding (faceIncl W.simplex x.val.face) :=
    Topology.IsEmbedding.of_comp (faceIncl W.simplex x.val.face).continuous
      continuous_subtype_val
      ((isEmbedding_simplexFace (r := x.val.face.left.len) x.val.face.hom).comp
        Topology.IsEmbedding.subtypeVal)
  have hr : Set.range (faceIncl W.simplex x.val.face) = faceSet W.simplex x.val.face := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, rfl⟩ b hb
      exact simplexFace_apply_of_notMem x.val.face.hom y.1 b hb
    · intro z hz
      obtain ⟨y, hy⟩ := exists_simplexFace_eq (r := x.val.face.left.len) x.val.face.hom z.1 hz
      have h0 : ThomSpace.height (W.simplex (simplexFace (𝟙 ⦋n⦌ₛ) z.1)) = 0 := z.2
      rw [simplexFace_id, ← hy] at h0
      exact ⟨⟨y, h0⟩, Subtype.ext hy⟩
  refine quasiIso_faceComparisonMap_principal (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) _ _ _ _ _ _ _ _ x
    (faceIncl W.simplex x.val.face) hι hr (W.isZero_chain x.val.face x.property (-1) (by omega)) ?_
  refine IsCoverModel.of_val (s := x.val.face.left.len) rfl (ContinuousMap.id _) (fun _ => rfl)
    (f := zeroLabel W.simplex x.val.face.hom)
    (label_incl W.simplex (AdditiveAdjoint.projectiveAdTopInclusion x.val.face)).symm
    (K := W.chain x.val.face x.property) (v := W.ver x.val.face x.property) (fun p σ => ?_)
    (W.cover_model x.val.face x.property)
  exact W.v_eq x p _ _ σ rfl _

theorem lowerLeg_split (x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ) (j : ℤ) :
    IsSplitMono ((lowerLeg W.adSystem.faceDiagram W.adSystem.latching ⊤ x).f j) := by
  rw [← lowerLeg_inclusion W.adSystem.faceDiagram W.adSystem.latching
    (le_top : LowerSet.Iic x ≤ ⊤) (LowerSet.mem_Iic_iff.2 le_rfl)]
  have h := lowerLeg_principal_isIso W.adSystem.faceDiagram W.adSystem.latching x
  refine AdditiveAdjoint.chainComponentSplitComp _ _ j ?_
    (lowerInclusion_split W.adSystem.faceDiagram W.adSystem.latching _ j)
  infer_instance

theorem boundaryColimit_bounded : AdditiveAdjoint.boundedProjectiveChain W.boundaryColimit :=
  AdditiveAdjoint.boundedLowerProjectiveColimit W.adSystem.faceDiagram
    (fun x => W.adSystem.top_bounded ((AdditiveAdjoint.properFaceForget ⦋n⦌ₛ).obj x))
    (lowerSetCocone _ W.adSystem.latching ⊤) fun j =>
      ⟨AdditiveAdjoint.mappedLowerCocone_isColimit W.adSystem.faceDiagram (𝟭 _) W.adSystem.latching
        (fun _ _ h hy => (⊤ : LowerSet _).lower h hy) _ (lowerSetCocone_isColimit _ _ ⊤) j⟩

theorem boundaryColimit_negative (j : ℤ) (hj : j < 0) : IsZero (W.boundaryColimit.X j) :=
  lowerColimit_isZero _ _ _ j fun x => W.isZero_chain x.val.face x.property j hj

variable (T : ChainComplex (Karoubi (PathMatrix Y)) ℤ)
  (z : ∀ p : ℕ, Chains ℤ (zeroSet W.simplex (𝟙 ⦋n⦌ₛ)) p)
  (vt : ∀ (p : ℕ) (σ : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ))),
    pathObj (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ) (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ T.X p)
  (ι : W.boundaryColimit ⟶ T)

def properData (U : CategoryTheory.Over ⦋n⦌ₛ) (h : U.left.len < n) : FaceData W.simplex T U where
  chain := W.chain U h
  cycle := W.cyc U h
  vertex := W.ver U h
  leg := lowerLeg W.adSystem.faceDiagram W.adSystem.latching ⊤ ⟨⟨U⟩, h⟩ ≫ ι

def topData : FaceData W.simplex T (AdditiveAdjoint.projectiveAdTop ⦋n⦌ₛ) where
  chain := T
  cycle := z
  vertex := vt
  leg := 𝟙 T

def data (U : CategoryTheory.Over ⦋n⦌ₛ) : FaceData W.simplex T U :=
  if h : U.left.len < n then W.properData T ι U h
  else ((over_lt_or_eq_top U).resolve_left h).symm ▸ W.topData T z vt

theorem data_proper (U : CategoryTheory.Over ⦋n⦌ₛ) (h : U.left.len < n) :
    W.data T z vt ι U = W.properData T ι U h :=
  dite_eq_left h

theorem data_top :
    W.data T z vt ι (AdditiveAdjoint.projectiveAdTop ⦋n⦌ₛ) = W.topData T z vt :=
  dite_eq_right (Nat.lt_irrefl n)

theorem data_good (hT : AdditiveAdjoint.boundedProjectiveChain T)
    (hT0 : ∀ j : ℤ, j < 0 → IsZero (T.X j))
    (hv : IsVertexChain (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) T vt)
    (hmodel : IsCoverModel (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) T vt)
    (hz : ∀ p, p+k ≠ n → z p = 0)
    (hzor : ∀ p, IsOrientedZeroChain W.simplex (𝟙 ⦋n⦌ₛ) p (z p))
    (hι : ∀ j, IsSplitMono (ι.f j))
    (hvt : ∀ (x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ) (p : ℕ)
      (σ : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ)))
      (h : Set.range σ ⊆ faceSet W.simplex x.val.face),
      vt p σ = W.v x p σ h ≫ (lowerLeg W.adSystem.faceDiagram W.adSystem.latching ⊤ x ≫ ι).f p)
    (U : CategoryTheory.Over ⦋n⦌ₛ) : (W.data T z vt ι U).IsGood vt := by
  rcases over_lt_or_eq_top U with h | rfl
  · rw [W.data_proper T z vt ι U h]
    refine
      { bounded := (W.face U h).ad.property.1 _
        negative := W.isZero_chain U h
        cycle_eq_zero := W.cyc_eq_zero U h
        oriented := W.cyc_oriented U h
        vertex_chain := ⟨W.ver_boundary U h, W.ver_boundary_zero U h⟩
        cover_model := W.cover_model U h
        split := fun j => AdditiveAdjoint.chainComponentSplitComp _ _ j (W.lowerLeg_split ⟨⟨U⟩, h⟩ j) (hι j)
        vertex_leg := fun p σ he => ?_ }
    have hrange : Set.range ((faceIncl W.simplex U).comp σ) ⊆ faceSet W.simplex U := by
      rintro _ ⟨a, rfl⟩ b hb
      exact simplexFace_apply_of_notMem U.hom (σ a).1 b hb
    refine Eq.trans ?_ (congrArg (CategoryStruct.comp (eqToHom he))
      (hvt ⟨⟨U⟩, h⟩ p _ hrange)).symm
    rw [W.v_eq ⟨⟨U⟩, h⟩ p _ hrange σ rfl he.symm]
    exact eqToHom_cancel _ _ _ _
  · rw [W.data_top T z vt ι]
    refine
      { bounded := hT
        negative := hT0
        cycle_eq_zero := hz
        oriented := hzor
        vertex_chain := hv
        cover_model := hmodel
        split := fun j => ⟨⟨𝟙 _, Category.id_comp _⟩⟩
        vertex_leg := fun p σ he => ?_ }
    have key : ∀ σ' : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ)), σ' = σ →
        ∀ e : pathObj (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ) (σ (FunctionSimplex.stdSimplex.vertex 0))) =
          pathObj (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ) (σ' (FunctionSimplex.stdSimplex.vertex 0))),
        vt p σ ≫ 𝟙 (T.X p) = eqToHom e ≫ vt p σ' := by
      rintro σ' rfl e
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    exact key _ (ContinuousMap.ext fun a => faceIncl_top W.simplex (σ a)) he

theorem step_leg {x y : (AdditiveAdjoint.properSimplexFaces ⦋n⦌ₛ).FullSubcategory} (g : x ⟶ y) :
    W.adSystem.step g ≫
        lowerLeg W.adSystem.faceDiagram W.adSystem.latching ⊤ ⟨⟨y.obj⟩, y.property⟩ ≫ ι =
      lowerLeg W.adSystem.faceDiagram W.adSystem.latching ⊤ ⟨⟨x.obj⟩, x.property⟩ ≫ ι := by
  let xU : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ := ⟨⟨x.obj⟩, x.property⟩
  let xV : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ := ⟨⟨y.obj⟩, y.property⟩
  have hle : xU ≤ xV := AdditiveAdjoint.simplexFaceOrder_range_of_hom g.hom
  have hstep : W.adSystem.faceDiagram.map (homOfLE hle) = W.adSystem.step g :=
    congrArg (W.adSystem.step (x := x) (y := y))
      (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
  rw [← hstep]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ι)
    (lowerLeg_map W.adSystem.faceDiagram W.adSystem.latching (homOfLE hle) trivial))

theorem exists_face_map (U V : CategoryTheory.Over ⦋n⦌ₛ) (g : U ⟶ V) :
    ∃ m : (W.data T z vt ι U).chain ⟶ (W.data T z vt ι V).chain,
      m ≫ (W.data T z vt ι V).leg = (W.data T z vt ι U).leg := by
  rcases over_lt_or_eq_top V with hV | rfl
  swap
  · rw [W.data_top T z vt ι]
    exact ⟨(W.data T z vt ι U).leg, Category.comp_id _⟩
  have hU : U.left.len < n :=
    lt_of_le_of_lt (semiSimplex_le (show ⦋U.left.len⦌ₛ ⟶ ⦋V.left.len⦌ₛ from g.left)) hV
  rw [W.data_proper T z vt ι U hU, W.data_proper T z vt ι V hV]
  exact ⟨W.adSystem.step (x := ⟨U, hU⟩) (y := ⟨V, hV⟩) (ObjectProperty.homMk g),
    W.step_leg T ι (x := ⟨U, hU⟩) (y := ⟨V, hV⟩) (ObjectProperty.homMk g)⟩

structure Extension where
  chain : ChainComplex (Karoubi (PathMatrix Y)) ℤ
  cycle : ∀ p : ℕ, Chains ℤ (zeroSet W.simplex (𝟙 ⦋n⦌ₛ)) p
  vertex : ∀ (p : ℕ) (σ : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ))),
    pathObj (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ) (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ chain.X p
  incl : W.boundaryColimit ⟶ chain
  bounded : AdditiveAdjoint.boundedProjectiveChain chain
  negative : ∀ j : ℤ, j < 0 → IsZero (chain.X j)
  vertex_chain : IsVertexChain (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) chain vertex
  cover_model : IsCoverModel (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) chain vertex
  cycle_eq_zero : ∀ p, p+k ≠ n → cycle p = 0
  cycle_oriented : ∀ p, IsOrientedZeroChain W.simplex (𝟙 ⦋n⦌ₛ) p (cycle p)
  cycle_boundary : ∀ p, boundary ℤ p (cycle (p+1)) = W.boundarySum p
  incl_split : ∀ j, IsSplitMono (incl.f j)
  vertex_face : ∀ (x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ) (p : ℕ)
    (σ : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ)))
    (h : Set.range σ ⊆ faceSet W.simplex x.val.face),
    vertex p σ = W.v x p σ h ≫ (lowerLeg W.adSystem.faceDiagram W.adSystem.latching ⊤ x ≫ incl).f p

theorem nonempty_extension (hModel : ProjectiveModels q k n Y) : Nonempty W.Extension := by
  obtain ⟨D, hD, hD0, ⟨e⟩⟩ := hModel W.simplex W.transverse
  obtain ⟨ι, vt, hsplit, hvtb, hmodel, hvt⟩ :=
    exists_vertex_extension (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ))
      (fun x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ => faceSet W.simplex x.val.face)
      (faceSet_mono W.simplex) (exists_face_inter W.simplex) W.adSystem.faceDiagram
      W.adSystem.latching W.v (fun x y h p σ hσ => W.v_natural x y h p σ hσ _) W.v_boundary
      W.quasiIso_base W.boundaryColimit_negative D hD0 e
  obtain ⟨z, hz, hzor, hzb⟩ := W.exists_topCycle
  have hcone : ∀ j : ℤ, IsZero (W.boundaryColimit.X (j-1)) → IsZero (W.boundaryColimit.X j) →
      IsZero ((HomologicalComplex.homotopyCofiber (𝟙 W.boundaryColimit)).X j) := fun j h₁ h₂ => by
    have h : (ComplexShape.down ℤ).Rel j (j-1) := by simp
    exact IsZero.of_iso ((biprod_isZero_iff _ _).mpr ⟨h₁, h₂⟩)
      (HomologicalComplex.homotopyCofiber.XIsoBiprod (𝟙 W.boundaryColimit) j (j-1) h)
  have hsum : ∀ j : ℤ, IsZero (D.X j) → IsZero ((HomologicalComplex.homotopyCofiber (𝟙 W.boundaryColimit)).X j) →
      IsZero ((D ⊞ HomologicalComplex.homotopyCofiber (𝟙 W.boundaryColimit)).X j) := fun j h₁ h₂ =>
    IsZero.of_iso ((biprod_isZero_iff _ _).mpr ⟨h₁, h₂⟩)
      (HomologicalComplex.biprodXIso D (HomologicalComplex.homotopyCofiber (𝟙 W.boundaryColimit)) j)
  have hneg : ∀ j : ℤ, j < 0 → IsZero ((D ⊞ HomologicalComplex.homotopyCofiber (𝟙 W.boundaryColimit)).X j) :=
    fun j hj => hsum j (hD0 j hj) (hcone j (W.boundaryColimit_negative _ (by omega))
      (W.boundaryColimit_negative _ hj))
  refine ⟨⟨D ⊞ HomologicalComplex.homotopyCofiber (𝟙 W.boundaryColimit), z, vt, ι, ?_, hneg,
    ⟨hvtb, fun σ => (hneg (-1) (by omega)).eq_of_tgt _ _⟩, hmodel, hz, hzor, hzb, hsplit, hvt⟩⟩
  obtain ⟨a, b, hab⟩ := hD
  obtain ⟨c, c', hcc⟩ := W.boundaryColimit_bounded
  refine ⟨min a c, max b (c'+1), fun j hj => ?_⟩
  exact hsum j (hab j (by omega)) (hcone j (hcc _ (by omega)) (hcc _ (by omega)))

namespace Extension

variable {W} (E : W.Extension)

abbrev face (U : CategoryTheory.Over ⦋n⦌ₛ) : FaceData W.simplex E.chain U :=
  W.data E.chain E.cycle E.vertex E.incl U

theorem good (U : CategoryTheory.Over ⦋n⦌ₛ) : (E.face U).IsGood E.vertex :=
  W.data_good E.chain E.cycle E.vertex E.incl E.bounded E.negative E.vertex_chain E.cover_model
    E.cycle_eq_zero E.cycle_oriented E.incl_split E.vertex_face U

theorem leg_mono (U : CategoryTheory.Over ⦋n⦌ₛ) : Mono (E.face U).leg :=
  HomologicalComplex.mono_of_mono_f _ fun j => by
    have := (E.good U).split j
    infer_instance

def map {U V : CategoryTheory.Over ⦋n⦌ₛ} (g : U ⟶ V) : (E.face U).chain ⟶ (E.face V).chain :=
  Classical.choose (W.exists_face_map E.chain E.cycle E.vertex E.incl U V g)

theorem map_leg {U V : CategoryTheory.Over ⦋n⦌ₛ} (g : U ⟶ V) :
    E.map g ≫ (E.face V).leg = (E.face U).leg :=
  Classical.choose_spec (W.exists_face_map E.chain E.cycle E.vertex E.incl U V g)

def adData : AdditiveAdjoint.ProjectiveAdData (pathMatrixAdjoint Y) (k : ℤ) ⦋n⦌ₛ where
  chain :=
    { obj := fun U => (E.face U).chain
      map := fun g => E.map g
      map_id := fun U => by
        have := E.leg_mono U
        exact (cancel_mono (E.face U).leg).1 ((E.map_leg _).trans (Category.id_comp _).symm)
      map_comp := fun {U V V'} f g => by
        have := E.leg_mono V'
        refine (cancel_mono (E.face V').leg).1 ((E.map_leg _).trans ?_)
        rw [Category.assoc, E.map_leg, E.map_leg] }
  pairing U := (E.face U).pairing

theorem chain_proper (U : CategoryTheory.Over ⦋n⦌ₛ) (h : U.left.len < n) :
    (E.face U).chain = W.chain U h :=
  congrArg FaceData.chain (W.data_proper E.chain E.cycle E.vertex E.incl U h)

theorem map_proper {x y : (AdditiveAdjoint.properSimplexFaces ⦋n⦌ₛ).FullSubcategory} (g : x ⟶ y) :
    E.map g.hom = eqToHom (E.chain_proper x.obj x.property) ≫ W.adSystem.step g ≫
      eqToHom (E.chain_proper y.obj y.property).symm := by
  have key : ∀ (Dx : FaceData W.simplex E.chain x.obj) (Dy : FaceData W.simplex E.chain y.obj)
      (hx : Dx = W.properData E.chain E.incl x.obj x.property)
      (hy : Dy = W.properData E.chain E.incl y.obj y.property) (m : Dx.chain ⟶ Dy.chain),
      m ≫ Dy.leg = Dx.leg → m = eqToHom (congrArg FaceData.chain hx) ≫ W.adSystem.step g ≫
        eqToHom (congrArg FaceData.chain hy).symm := by
    rintro Dx Dy rfl rfl m hm
    have : Mono (W.properData E.chain E.incl y.obj y.property).leg :=
      HomologicalComplex.mono_of_mono_f _ fun j => by
        have := AdditiveAdjoint.chainComponentSplitComp _ _ j
          (W.lowerLeg_split ⟨⟨y.obj⟩, y.property⟩ j) (E.incl_split j)
        change Mono ((lowerLeg W.adSystem.faceDiagram W.adSystem.latching ⊤
          ⟨⟨y.obj⟩, y.property⟩ ≫ E.incl).f j)
        infer_instance
    refine (cancel_mono (W.properData E.chain E.incl y.obj y.property).leg).1 (hm.trans ?_)
    refine (W.step_leg E.chain E.incl g).symm.trans ?_
    exact congrArg (· ≫ (W.properData E.chain E.incl y.obj y.property).leg)
      ((Category.id_comp _).trans (Category.comp_id (W.adSystem.step g))).symm
  exact key _ _ (W.data_proper E.chain E.cycle E.vertex E.incl x.obj x.property)
    (W.data_proper E.chain E.cycle E.vertex E.incl y.obj y.property) _ (E.map_leg g.hom)

theorem pairing_proper (U : CategoryTheory.Over ⦋n⦌ₛ) (h : U.left.len < n) :
    HEq (E.face U).pairing ((W.face U h).ad.val.pairing (CategoryTheory.Over.mk (𝟙 ⦋U.left.len⦌ₛ))) := by
  have key : ∀ D : FaceData W.simplex E.chain U, D = W.properData E.chain E.incl U h →
      HEq D.pairing ((W.face U h).ad.val.pairing (CategoryTheory.Over.mk (𝟙 ⦋U.left.len⦌ₛ))) := by
    rintro D rfl
    exact heq_of_eq (W.face_pairing U h).symm
  exact key _ (W.data_proper E.chain E.cycle E.vertex E.incl U h)

theorem restrict_proper (U : CategoryTheory.Over ⦋n⦌ₛ) (h : U.left.len < n) :
    E.adData.restrict (pathMatrixAdjoint Y) (T := ⦋U.left.len⦌ₛ) U.hom = (W.face U h).ad.val := by
  have hV : ∀ U' : CategoryTheory.Over ⦋U.left.len⦌ₛ, U'.left.len < n := fun U' =>
    lt_of_le_of_lt (semiSimplex_le (show ⦋U'.left.len⦌ₛ ⟶ ⦋U.left.len⦌ₛ from U'.hom)) h
  let V (U' : CategoryTheory.Over ⦋U.left.len⦌ₛ) : CategoryTheory.Over ⦋n⦌ₛ :=
    (CategoryTheory.Over.map (show ⦋U.left.len⦌ₛ ⟶ ⦋n⦌ₛ from U.hom)).obj U'
  let gV (U' : CategoryTheory.Over ⦋U.left.len⦌ₛ) : V U' ⟶ U := CategoryTheory.Over.homMk U'.hom rfl
  have hobj : ∀ U' : CategoryTheory.Over ⦋U.left.len⦌ₛ,
      (E.face (V U')).chain = (W.face U h).ad.val.chain.obj U' := fun U' =>
    (E.chain_proper (V U') (hV U')).trans
      (W.adSystem.top_eq (x := ⟨V U', hV U'⟩) (y := ⟨U, h⟩) (ObjectProperty.homMk (gV U')))
  have htop : (E.face U).chain = (W.face U h).ad.val.chain.obj
      (AdditiveAdjoint.projectiveAdTop ⦋U.left.len⦌ₛ) := E.chain_proper U h
  have hmap : ∀ U' : CategoryTheory.Over ⦋U.left.len⦌ₛ, E.map (gV U') =
      eqToHom (hobj U') ≫
        (W.face U h).ad.val.chain.map (AdditiveAdjoint.projectiveAdTopInclusion U') ≫
        eqToHom htop.symm := fun U' => by
    refine (E.map_proper (x := ⟨V U', hV U'⟩) (y := ⟨U, h⟩)
      (ObjectProperty.homMk (gV U'))).trans ?_
    exact eqToHom_comp_comp_eqToHom _ _ _ _ _
  refine AdditiveAdjoint.projectiveAdData_ext_heq (pathMatrixAdjoint Y)
    (CategoryTheory.Functor.ext hobj fun U₁ U₂ w => ?_) fun U' => ?_
  · change E.map ((CategoryTheory.Over.map (show ⦋U.left.len⦌ₛ ⟶ ⦋n⦌ₛ from U.hom)).map w) =
      eqToHom (hobj U₁) ≫ (W.face U h).ad.val.chain.map w ≫ eqToHom (hobj U₂).symm
    have hcomp : E.map ((CategoryTheory.Over.map (show ⦋U.left.len⦌ₛ ⟶ ⦋n⦌ₛ from U.hom)).map w) ≫
        E.map (gV U₂) = E.map (gV U₁) := by
      exact (E.adData.chain.map_comp ((CategoryTheory.Over.map
          (show ⦋U.left.len⦌ₛ ⟶ ⦋n⦌ₛ from U.hom)).map w) (gV U₂)).symm.trans
        (congrArg E.adData.chain.map (Subsingleton.elim _ (gV U₁)))
    have : Mono (E.map (gV U₂)) := by
      have := E.leg_mono (V U₂)
      exact mono_of_mono_fac (E.map_leg (gV U₂))
    refine (cancel_mono (E.map (gV U₂))).1 (hcomp.trans ?_)
    rw [hmap U₁, hmap U₂]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    refine congrArg (CategoryStruct.comp (eqToHom _)) ?_
    refine Eq.trans (congrArg (· ≫ eqToHom htop.symm) ?_) (Category.assoc _ _ _)
    refine Eq.trans (congrArg _ (Subsingleton.elim _ _))
      ((W.face U h).ad.val.chain.map_comp w (AdditiveAdjoint.projectiveAdTopInclusion U₂))
  · refine (AdditiveAdjoint.projectiveAdData_restrict_pairing_heq (pathMatrixAdjoint Y) E.adData
      (show ⦋U.left.len⦌ₛ ⟶ ⦋n⦌ₛ from U.hom) U').trans ?_
    refine (E.pairing_proper (V U') (hV U')).trans ?_
    have hc : (W.face (V U') (hV U')).ad.val =
        (W.face U h).ad.val.restrict (pathMatrixAdjoint Y) (T := ⦋U'.left.len⦌ₛ) U'.hom := by
      rw [W.compat (gV U') (hV U') h]
      rfl
    refine (AdditiveAdjoint.pairing_data_heq hc _).trans ?_
    refine (AdditiveAdjoint.projectiveAdData_restrict_pairing_heq (pathMatrixAdjoint Y)
      (W.face U h).ad.val (show ⦋U'.left.len⦌ₛ ⟶ ⦋U.left.len⦌ₛ from U'.hom) _).trans ?_
    exact AdditiveAdjoint.pairing_heq_of_eq _ (AdditiveAdjoint.overMap_top _)

theorem map_split {U V : CategoryTheory.Over ⦋n⦌ₛ} (g : U ⟶ V) (j : ℤ) :
    IsSplitMono ((E.map g).f j) := by
  obtain ⟨r⟩ := ((E.good U).split j).exists_splitMono
  refine ⟨⟨(E.face V).leg.f j ≫ r.retraction, ?_⟩⟩
  rw [← Category.assoc, ← HomologicalComplex.comp_f, E.map_leg]
  exact r.id

theorem top_poincare (hNondeg : BoundaryNondegeneracy q k n Y) :
    AdditiveAdjoint.projectiveAdTopPoincare (pathMatrixAdjoint Y) E.adData := by
  let d := pathMatrixAdjoint Y
  let t := AdditiveAdjoint.projectiveAdTop ⦋n⦌ₛ
  have hincl : Mono E.incl := HomologicalComplex.mono_of_mono_f _ fun j => by
    have := E.incl_split j
    infer_instance
  have hleg : ∀ (U : CategoryTheory.Over ⦋n⦌ₛ) (h : U.left.len < n),
      (eqToHom (E.chain_proper U h) ≫
        lowerLeg W.adSystem.faceDiagram W.adSystem.latching ⊤ ⟨⟨U⟩, h⟩) ≫ E.incl =
        (E.face U).leg := fun U h => by
    have key : ∀ (D : FaceData W.simplex E.chain U) (hD : D = W.properData E.chain E.incl U h),
        (eqToHom (congrArg FaceData.chain hD) ≫
          lowerLeg W.adSystem.faceDiagram W.adSystem.latching ⊤ ⟨⟨U⟩, h⟩) ≫ E.incl = D.leg := by
      rintro D rfl
      exact congrArg (· ≫ E.incl) (Category.id_comp (lowerLeg W.adSystem.faceDiagram
        W.adSystem.latching ⊤ ⟨⟨U⟩, h⟩))
    exact key _ (W.data_proper E.chain E.cycle E.vertex E.incl U h)
  let c : Cocone (AdditiveAdjoint.projectiveAdBoundaryDiagram d E.adData) :=
    { pt := W.boundaryColimit
      ι :=
        { app := fun F => eqToHom (E.chain_proper F.obj F.property) ≫
            lowerLeg W.adSystem.faceDiagram W.adSystem.latching ⊤ ⟨⟨F.obj⟩, F.property⟩
          naturality := fun F F' f => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine (cancel_mono E.incl).1 ?_
            exact (Category.assoc _ _ _).trans
              ((congrArg (CategoryStruct.comp (E.map f.hom)) (hleg F'.obj F'.property)).trans
                ((E.map_leg f.hom).trans (hleg F.obj F.property).symm)) } }
  let κ (x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ) :
      W.adSystem.faceDiagram.obj x ⟶ (E.face x.val.face).chain :=
    eqToHom (E.chain_proper x.val.face x.property).symm
  have hκ : ∀ x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ,
      κ x ≫ eqToHom (E.chain_proper x.val.face x.property) = 𝟙 _ := fun x =>
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have hκleg : ∀ x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ, κ x ≫ (E.face x.val.face).leg =
      lowerLeg W.adSystem.faceDiagram W.adSystem.latching ⊤ x ≫ E.incl := fun x =>
    eqToHom_symm_comp_of (E.chain_proper x.val.face x.property) _ E.incl _
      (hleg x.val.face x.property)
  have hlowerLeg : ∀ x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ,
      lowerLeg W.adSystem.faceDiagram W.adSystem.latching ⊤ x =
        (lowerSetCocone W.adSystem.faceDiagram W.adSystem.latching ⊤).ι.app ⟨x, trivial⟩ :=
    fun x => dite_eq_left _
  have hnat : ∀ (x y : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ) (h : x ≤ y),
      W.adSystem.faceDiagram.map (homOfLE h) ≫ κ y =
        κ x ≫ E.map (AdditiveAdjoint.simplexOverHomOfRange h) := fun x y h => by
    have := E.leg_mono y.val.face
    refine (cancel_mono (E.face y.val.face).leg).1 ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (CategoryStruct.comp _) (hκleg y)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ E.incl) (lowerLeg_map W.adSystem.faceDiagram W.adSystem.latching
      (s := ⊤) (homOfLE h) (show y ∈ (⊤ : LowerSet _) from trivial))).trans ?_
    symm
    exact (Category.assoc _ _ _).trans
      ((congrArg (CategoryStruct.comp _) (E.map_leg _)).trans (hκleg x))
  let cs (a : Cocone (AdditiveAdjoint.projectiveAdBoundaryDiagram d E.adData)) :
      Cocone (ObjectProperty.ι (fun x => x ∈ (⊤ : LowerSet (AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ))) ⋙
        W.adSystem.faceDiagram) :=
    { pt := a.pt
      ι :=
        { app := fun x => κ x.obj ≫ a.ι.app ⟨x.obj.val.face, x.obj.property⟩
          naturality := fun x y h => by
            have hle : x.obj ≤ y.obj := leOfHom h.hom
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine (Category.assoc _ _ _).symm.trans ?_
            refine (congrArg (· ≫ a.ι.app ⟨y.obj.val.face, y.obj.property⟩)
              (hnat x.obj y.obj hle)).trans ?_
            refine (Category.assoc _ _ _).trans ?_
            exact congrArg (κ x.obj ≫ ·) (a.w (ObjectProperty.homMk
              (AdditiveAdjoint.simplexOverHomOfRange hle) :
                (⟨x.obj.val.face, x.obj.property⟩ : (AdditiveAdjoint.properSimplexFaces ⦋n⦌ₛ).FullSubcategory) ⟶
                  ⟨y.obj.val.face, y.obj.property⟩)) } }
  have hdesc : ∀ (a : Cocone (AdditiveAdjoint.projectiveAdBoundaryDiagram d E.adData))
      (x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ),
      lowerLeg W.adSystem.faceDiagram W.adSystem.latching ⊤ x ≫
          (lowerSetCocone_isColimit W.adSystem.faceDiagram W.adSystem.latching ⊤).desc (cs a) =
        κ x ≫ a.ι.app ⟨x.val.face, x.property⟩ := fun a x => by
    rw [hlowerLeg]
    exact (lowerSetCocone_isColimit W.adSystem.faceDiagram W.adSystem.latching ⊤).fac (cs a)
      ⟨x, trivial⟩
  have hc : IsColimit c :=
    { desc := fun a =>
        (lowerSetCocone_isColimit W.adSystem.faceDiagram W.adSystem.latching ⊤).desc (cs a)
      fac := fun a F => by
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (CategoryStruct.comp _)
          (hdesc a ⟨⟨F.obj⟩, F.property⟩)).trans ?_
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ a.ι.app F) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
            (Category.id_comp _))
      uniq := fun a m hm => by
        refine lowerColimit_hom_ext W.adSystem.faceDiagram W.adSystem.latching fun x _ => ?_
        refine Eq.trans ?_ (hdesc a x).symm
        refine Eq.trans ?_ (congrArg (κ x ≫ ·) (hm ⟨x.val.face, x.property⟩))
        refine Eq.symm ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) ?_))
        exact (Category.assoc _ _ _).symm.trans ((congrArg
          (· ≫ lowerLeg W.adSystem.faceDiagram W.adSystem.latching ⊤ x) (hκ x)).trans
          (Category.id_comp _)) }
  let f := hc.desc (AdditiveAdjoint.projectiveAdBoundaryCocone d E.adData)
  have hf : ∀ F : (AdditiveAdjoint.properSimplexFaces ⦋n⦌ₛ).FullSubcategory,
      c.ι.app F ≫ f = E.map (AdditiveAdjoint.projectiveAdTopInclusion F.obj) := fun F =>
    hc.fac _ F
  have hfleg : f ≫ (E.face t).leg = E.incl := by
    refine hc.hom_ext fun F => ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (E.face t).leg) (hf F)).trans
      ((E.map_leg _).trans (hleg F.obj F.property).symm))
  have htop : IsIso (E.face t).leg := by
    have key : ∀ D : FaceData W.simplex E.chain t, D = W.topData E.chain E.cycle E.vertex →
        IsIso D.leg := by
      rintro D rfl
      exact inferInstanceAs (IsIso (𝟙 E.chain))
    exact key _ (W.data_top E.chain E.cycle E.vertex E.incl)
  have hfsplit : ∀ j, IsSplitMono (f.f j) := fun j => by
    obtain ⟨r⟩ := (E.incl_split j).exists_splitMono
    refine ⟨⟨(E.face t).leg.f j ≫ r.retraction, ?_⟩⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r.retraction)
      ((HomologicalComplex.comp_f _ _ _).symm.trans (HomologicalComplex.congr_hom hfleg j))).trans r.id)
  have good := E.good t
  have hlegf : ∀ p : ℕ, Mono ((E.face t).leg.f p) := fun p => by
    have := good.split p
    infer_instance
  have hvertex : ∀ (p : ℕ) (σ : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ))),
      (E.face t).vertex p σ ≫ (E.face t).leg.f p = E.vertex p σ := fun p σ => by
    have key : ∀ σ' : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ)), σ' = σ →
        ∀ e : pathObj (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ) (σ (FunctionSimplex.stdSimplex.vertex 0))) =
          pathObj (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ) (σ' (FunctionSimplex.stdSimplex.vertex 0))),
        eqToHom e ≫ E.vertex p σ' = E.vertex p σ := by
      rintro σ' rfl e
      exact Category.id_comp _
    have hσ : (faceIncl W.simplex t).comp σ = σ :=
      ContinuousMap.ext fun a => faceIncl_top W.simplex (σ a)
    exact (good.vertex_leg p σ (congrArg (fun s : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ)) =>
      pathObj (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ) (s (FunctionSimplex.stdSimplex.vertex 0))))
        hσ.symm)).trans (key _ hσ _)
  have hcycle : (E.face t).cycle = E.cycle :=
    congrArg (fun D : FaceData W.simplex E.chain t => D.cycle)
      (W.data_top E.chain E.cycle E.vertex E.incl)
  let X' := (E.face t).chain
  let vt' : ∀ (p : ℕ) (σ : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ))),
      pathObj (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ) (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ X'.X p :=
    (E.face t).vertex
  let N : ℤ := (n : ℤ)-k
  have hv' : IsVertexChain (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) X' vt' := good.vertex_chain
  let φ := averageDiagonal (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) X' vt' N (E.face t).cycle
  let β := averageDiagonal (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) X' vt' (N-1) W.boundarySum
  let ψ := (AdditiveAdjoint.projectiveAdBoundaryPairing d E.adData c).1
  have hbd : AdditiveAdjoint.pairingBoundary d X' N φ = β := by
    refine pairingBoundary_averageDiagonal _ _ _ hv' N _ _ fun p _ => ?_
    rw [hcycle]
    exact E.cycle_boundary p
  have hfacet : ∀ (F : (AdditiveAdjoint.properSimplexFaces ⦋n⦌ₛ).FullSubcategory) (m : ℤ),
      AdditiveAdjoint.pushPairing d f m (AdditiveAdjoint.pushPairing d (c.ι.app F) m
        (averageDiagonal (zeroLabel W.simplex F.obj.hom) (E.face F.obj).chain (E.face F.obj).vertex
          m (E.face F.obj).cycle)) =
      averageDiagonal (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) X' vt' m
        (fun p => push ℤ (faceIncl W.simplex F.obj) p ((E.face F.obj).cycle p)) := by
    intro F m
    refine (AdditiveAdjoint.pushPairing_comp d (c.ι.app F) f m _).symm.trans ?_
    refine (congrArg (fun g : (E.face F.obj).chain ⟶ X' => AdditiveAdjoint.pushPairing d g m
      (averageDiagonal (zeroLabel W.simplex F.obj.hom) (E.face F.obj).chain (E.face F.obj).vertex m
        (E.face F.obj).cycle)) (hf F)).trans ?_
    refine (pushPairing_averageGradedPairing _ m _).trans (congrArg _ ?_)
    refine pushPairing_cycleDiagonal (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) X' vt'
      (faceIncl W.simplex F.obj) (zeroLabel W.simplex F.obj.hom)
      (label_incl W.simplex (AdditiveAdjoint.projectiveAdTopInclusion F.obj))
      (E.face F.obj).chain (E.face F.obj).vertex
      (E.map (AdditiveAdjoint.projectiveAdTopInclusion F.obj)) (fun p σ => ?_) m _
    have := hlegf p
    refine (cancel_mono ((E.face t).leg.f p)).1 ?_
    have he := congrArg pathObj (label_faceIncl W.simplex F.obj
      (σ (FunctionSimplex.stdSimplex.vertex 0)))
    have hw : (E.face F.obj).vertex p σ ≫ (E.face F.obj).leg.f p =
        eqToHom he ≫ E.vertex p ((faceIncl W.simplex F.obj).comp σ) :=
      (E.good F.obj).vertex_leg p σ he
    rw [hvertex, Category.assoc, Category.assoc, ← HomologicalComplex.comp_f, E.map_leg, hw,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hterm : ∀ (a b : ℤ) (hab : a = b) (F : (AdditiveAdjoint.properSimplexFaces ⦋n⦌ₛ).FullSubcategory),
      cast (congrArg (AdditiveAdjoint.QuasiSymmetricStructure d W.boundaryColimit) hab)
        (AdditiveAdjoint.quasiSymmetricPush d (c.ι.app F) a
          (averageDiagonal (zeroLabel W.simplex F.obj.hom) (E.face F.obj).chain
            (E.face F.obj).vertex a (E.face F.obj).cycle, 0)) =
      (AdditiveAdjoint.pushPairing d (c.ι.app F) b
        (averageDiagonal (zeroLabel W.simplex F.obj.hom) (E.face F.obj).chain
          (E.face F.obj).vertex b (E.face F.obj).cycle), 0) := by
    rintro a b rfl F
    exact Prod.ext rfl (funext fun _ => map_zero _)
  have hψ₀ : (AdditiveAdjoint.projectiveAdBoundaryPairing d E.adData c).2 = 0 ∧
      AdditiveAdjoint.pushPairing d f (N-1) ψ = β := by
    by_cases hn : 0 < n
    swap
    · have h₀ : AdditiveAdjoint.projectiveAdBoundaryPairing d E.adData c = 0 := dite_eq_right hn
      have hβ : W.boundarySum = 0 := funext fun p => dite_eq_right hn
      refine ⟨congrArg Prod.snd h₀, ?_⟩
      have hψ : ψ = 0 := congrArg Prod.fst h₀
      rw [hψ, map_zero]
      refine (map_zero ((AdditiveAdjoint.averageGradedPairing d
        (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) X' (N-1)).comp
        (cycleDiagonalHom (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) X' vt' (N-1)))).symm.trans ?_
      exact congrArg (averageDiagonal (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) X' vt' (N-1)) hβ.symm
    · have hlen : ∀ i : Fin (n+1),
          ((AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i).obj.left.len : ℤ)-k = N-1 := fun i => by
        have := facet_len hn i
        change _ = (n : ℤ)-k-1
        omega
      have h₀ : AdditiveAdjoint.projectiveAdBoundaryPairing d E.adData c =
          ∑ i : Fin (n+1), AdditiveAdjoint.orientationSign (i.val : ℤ) •
            (AdditiveAdjoint.pushPairing d (c.ι.app (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i))
              (N-1) (averageDiagonal
                (zeroLabel W.simplex (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i).obj.hom)
                (E.face (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i).obj).chain
                (E.face (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i).obj).vertex (N-1)
                (E.face (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i).obj).cycle), 0) := by
        refine (dite_eq_left hn).trans (Finset.sum_congr rfl fun i _ => ?_)
        exact congrArg _ (hterm _ (N-1) (hlen i) _)
      constructor
      · rw [h₀, Prod.snd_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Prod.smul_snd, smul_zero]
      · have hψ : ψ = ∑ i : Fin (n+1), AdditiveAdjoint.orientationSign (i.val : ℤ) •
            AdditiveAdjoint.pushPairing d (c.ι.app (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i))
              (N-1) (averageDiagonal
                (zeroLabel W.simplex (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i).obj.hom)
                (E.face (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i).obj).chain
                (E.face (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i).obj).vertex (N-1)
                (E.face (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i).obj).cycle) := by
          refine (congrArg Prod.fst h₀).trans ?_
          rw [Prod.fst_sum]
          rfl
        have hβ : W.boundarySum = ∑ i : Fin (n+1), AdditiveAdjoint.orientationSign (i.val : ℤ) •
            (fun p => push ℤ (faceIncl W.simplex (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i).obj) p
              ((E.face (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i).obj).cycle p)) := by
          funext p
          rw [Finset.sum_apply]
          refine (dite_eq_left hn).trans (Finset.sum_congr rfl fun i _ => ?_)
          have hcyc : (E.face (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i).obj).cycle =
              W.cyc (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i).obj
                (AdditiveAdjoint.projectiveAdFacet ⦋n⦌ₛ hn i).property :=
            congrArg (fun D : FaceData W.simplex E.chain _ => D.cycle)
              (W.data_proper E.chain E.cycle E.vertex E.incl _ _)
          rw [Pi.smul_apply, hcyc, projectiveOrientationSign_natCast]
        rw [hψ, map_sum]
        let H := (AdditiveAdjoint.averageGradedPairing d
          (AdditiveAdjoint.karoubiComplexUniqueHalf (C := PathMatrix Y)) X' (N-1)).comp
          (cycleDiagonalHom (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) X' vt' (N-1))
        change _ = H W.boundarySum
        rw [hβ, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, map_zsmul]
        exact congrArg _ (hfacet _ _)
  have hψ : AdditiveAdjoint.gradedTranspose d W.boundaryColimit (N-1) ψ = ψ := by
    refine pushPairing_injective d f hfsplit (N-1) ?_
    rw [← AdditiveAdjoint.pushPairing_transpose, hψ₀.2]
    exact AdditiveAdjoint.averageGradedPairing_transpose _ _ _ _ _
  have hφ : AdditiveAdjoint.gradedTranspose d X' N φ = φ :=
    AdditiveAdjoint.averageGradedPairing_transpose _ _ _ _ _
  have hrel : AdditiveAdjoint.pairingBoundary d X' N φ =
      AdditiveAdjoint.pushPairing d f (N-1) ψ := hbd.trans hψ₀.2.symm
  let s := relativeOfSymmetric d f hfsplit N ψ φ hψ hφ hrel
  let Φ := faceComparisonMap (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ))
    (fun x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ => faceSet W.simplex x.val.face)
    (faceSet_mono W.simplex) (exists_face_inter W.simplex) W.adSystem.faceDiagram
    W.adSystem.latching W.v (fun x y h p σ hσ => W.v_natural x y h p σ hσ _) W.v_boundary ⊤
  have hΦ : QuasiIso Φ :=
    quasiIso_faceComparisonMap _ _ _ _ _ _ _ _ _ W.quasiIso_base ⊤
  have hcompare : Φ ≫ naturalModuleMap f =
      sieveChainsToCover (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) (boundarySieve W.simplex) ≫
        coverChainMap (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) X' vt' hv'.1 := by
    refine HomologicalComplex.hom_ext _ _ fun p => Sigma.hom_ext _ _ fun σ => ?_
    obtain ⟨x, _, hx⟩ := σ.2
    have h₁ : faceVertex (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ))
          (fun x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ => faceSet W.simplex x.val.face)
          W.adSystem.faceDiagram W.adSystem.latching W.v ⊤ p σ.1 σ.2 ≫ f.f p = vt' p σ.1 := by
      have := hlegf p
      refine (cancel_mono ((E.face t).leg.f p)).1 ?_
      refine (Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp _)
        ((HomologicalComplex.comp_f _ _ _).symm.trans
          (HomologicalComplex.congr_hom hfleg (p : ℤ)))).trans ?_)
      refine Eq.trans ?_ (hvertex p σ.1).symm
      refine (congrArg (· ≫ E.incl.f p) (faceVertex_eq (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) _
        (faceSet_mono W.simplex) (exists_face_inter W.simplex) _ _ _
        (fun x y h p σ hσ => W.v_natural x y h p σ hσ _) ⊤ p σ.1 σ.2 x trivial hx)).trans ?_
      exact (Category.assoc _ _ _).trans (E.vertex_face x p σ.1 hx).symm
    have h₂ : sieveInclusion (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) (boundarySieve W.simplex) σ ≫ Φ.f p =
        (pathYoneda Y).map (faceVertex (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ))
          (fun x : AdditiveAdjoint.ProperFaceOrder ⦋n⦌ₛ => faceSet W.simplex x.val.face)
          W.adSystem.faceDiagram W.adSystem.latching W.v ⊤ p σ.1 σ.2) :=
      Sigma.ι_comp_desc _ _
    have h₃ : coverInclusion (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) σ.1 ≫
          coverChainComponent (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) X' vt' p =
        (pathYoneda Y).map (vt' p σ.1) := Sigma.ι_comp_desc _ _
    change sieveInclusion _ _ σ ≫ Φ.f p ≫ (pathYoneda Y).map (f.f p) =
      sieveInclusion _ _ σ ≫ sieveToCover _ _ p ≫ coverChainComponent _ X' vt' p
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pathYoneda Y).map (f.f p)) h₂).trans ?_)
    refine (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg (pathYoneda Y).map h₁).trans ?_)
    exact h₃.symm.trans (congrArg (· ≫ coverChainComponent (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ)) X' vt' p)
      (sieveInclusion_toCover _ _ _).symm)
  refine ⟨c, hc, W.boundaryColimit_bounded, hfsplit, s,
    Prod.ext rfl hψ₀.1.symm, quasiOfRelative_relativeOfSymmetric d f hfsplit N ψ φ hψ hφ hrel, ?_⟩
  exact hNondeg W.simplex W.transverse X' vt' hv' good.cover_model good.bounded good.negative
    (E.face t).cycle good.cycle_eq_zero good.oriented
    (fun p => by rw [hcycle, E.cycle_boundary]; exact W.boundarySum_mem p)
    (W.hasFacetCycles (E.face t).cycle fun p => by rw [hcycle, E.cycle_boundary])
    W.boundaryColimit W.boundaryColimit_bounded W.boundaryColimit_negative f hfsplit Φ hΦ hcompare
    s rfl

theorem isAd (hNondeg : BoundaryNondegeneracy q k n Y) : E.adData.IsAd (pathMatrixAdjoint Y) := by
  refine ⟨fun U => (E.good U).bounded, fun U V g j => E.map_split g j, fun T e => ?_⟩
  by_cases h : T.len < n
  · have hp := (W.face (CategoryTheory.Over.mk e) h).ad.property.2.2 _
      (𝟙 ⦋(CategoryTheory.Over.mk e).left.len⦌ₛ)
    rw [AdditiveAdjoint.ProjectiveAdData.restrict_id] at hp
    change AdditiveAdjoint.projectiveAdTopPoincare _
      (E.adData.restrict (pathMatrixAdjoint Y) (T := T) e)
    rw [show E.adData.restrict (pathMatrixAdjoint Y) (T := T) e =
      (W.face (CategoryTheory.Over.mk e) h).ad.val from E.restrict_proper (CategoryTheory.Over.mk e) h]
    exact hp
  · obtain ⟨t⟩ := T
    obtain rfl : t = n := le_antisymm (semiSimplex_le e) (not_lt.mp h)
    rw [semiSimplex_hom_self e, AdditiveAdjoint.ProjectiveAdData.restrict_id]
    exact E.top_poincare hNondeg

theorem simplex_cycle_boundary {r : ℕ} (F : ⦋r+1⦌ₛ ⟶ ⦋n⦌ₛ) (p : ℕ) :
    boundary ℤ p ((E.face (CategoryTheory.Over.mk F)).cycle (p+1)) =
      ∑ i : Fin (r+2), (-1 : ℤ)^i.val • push ℤ (zeroInclusion W.simplex F (facetMorphism i)) p
        ((E.face (CategoryTheory.Over.mk (facetMorphism i ≫ F))).cycle p) := by
  have hcyc : ∀ (U : CategoryTheory.Over ⦋n⦌ₛ) (h : U.left.len < n), (E.face U).cycle = W.cyc U h :=
    fun U h => congrArg (fun D : FaceData W.simplex E.chain U => D.cycle)
      (W.data_proper E.chain E.cycle E.vertex E.incl U h)
  have hr : r+1 ≤ n := semiSimplex_le F
  have hface : ∀ i : Fin (r+2),
      (CategoryTheory.Over.mk (facetMorphism i ≫ F) : CategoryTheory.Over ⦋n⦌ₛ).left.len < n :=
    fun _ => hr
  rcases hr.lt_or_eq with h | h
  · rw [hcyc (CategoryTheory.Over.mk F) h]
    refine (W.cyc_boundary F h p (by omega)).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [hcyc _ (hface i)]
  · subst h
    rw [semiSimplex_hom_self F]
    have htop : (E.face (CategoryTheory.Over.mk (𝟙 ⦋r+1⦌ₛ))).cycle = E.cycle :=
      congrArg (fun D : FaceData W.simplex E.chain (AdditiveAdjoint.projectiveAdTop ⦋r+1⦌ₛ) => D.cycle)
        (W.data_top E.chain E.cycle E.vertex E.incl)
    rw [htop, E.cycle_boundary]
    refine (dite_eq_left (Nat.succ_pos r)).trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
    rw [hcyc _ (Nat.lt_succ_self r)]
    exact W.push_cyc_congr _ _ (Category.comp_id (facetMorphism i)).symm _ _
      (fun a b hab => Subtype.ext (congrArg (simplexFace (facetMorphism i)) hab)) p

theorem simplex_vertex_natural {r s : ℕ} (F : ⦋r⦌ₛ ⟶ ⦋n⦌ₛ) (G : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ) (p : ℕ)
    (σ : C(Simplex p, zeroSet W.simplex (G ≫ F))) :
    (E.face (CategoryTheory.Over.mk F)).vertex p ((zeroInclusion W.simplex F G).comp σ) =
      eqToHom (congrArg pathObj (zeroLabel_zeroInclusion W.simplex F G _)) ≫
        (E.face (CategoryTheory.Over.mk (G ≫ F))).vertex p σ ≫
          (E.adData.chain.map (CategoryTheory.Over.homMk G :
            CategoryTheory.Over.mk (G ≫ F) ⟶ CategoryTheory.Over.mk F)).f p := by
  have key : ∀ (σ₁ σ₂ : C(Simplex p, zeroSet W.simplex (𝟙 ⦋n⦌ₛ))), σ₁ = σ₂ →
      ∀ {A : Karoubi (PathMatrix Y)}
        (e₁ : A = pathObj (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ) (σ₁ (FunctionSimplex.stdSimplex.vertex 0))))
        (e₂ : A = pathObj (zeroLabel W.simplex (𝟙 ⦋n⦌ₛ) (σ₂ (FunctionSimplex.stdSimplex.vertex 0)))),
        eqToHom e₁ ≫ E.vertex p σ₁ = eqToHom e₂ ≫ E.vertex p σ₂ := by
    rintro σ₁ σ₂ rfl A e₁ e₂
    rfl
  have := E.leg_mono (CategoryTheory.Over.mk F)
  have hmono : Mono ((E.face (CategoryTheory.Over.mk F)).leg.f p) := by
    have := (E.good (CategoryTheory.Over.mk F)).split p
    infer_instance
  refine (cancel_mono ((E.face (CategoryTheory.Over.mk F)).leg.f p)).1 ?_
  have h₁ := (E.good (CategoryTheory.Over.mk F)).vertex_leg p
    ((zeroInclusion W.simplex F G).comp σ) (congrArg pathObj (label_faceIncl W.simplex
      (CategoryTheory.Over.mk F) _))
  have h₂ := (E.good (CategoryTheory.Over.mk (G ≫ F))).vertex_leg p σ
    (congrArg pathObj (label_faceIncl W.simplex (CategoryTheory.Over.mk (G ≫ F)) _))
  have h₃ : (E.adData.chain.map (CategoryTheory.Over.homMk G :
        CategoryTheory.Over.mk (G ≫ F) ⟶ CategoryTheory.Over.mk F)).f p ≫
      (E.face (CategoryTheory.Over.mk F)).leg.f p =
      (E.face (CategoryTheory.Over.mk (G ≫ F))).leg.f p :=
    (HomologicalComplex.comp_f _ _ _).symm.trans
      (HomologicalComplex.congr_hom (E.map_leg (CategoryTheory.Over.homMk G :
        CategoryTheory.Over.mk (G ≫ F) ⟶ CategoryTheory.Over.mk F)) (p : ℤ))
  refine h₁.trans (Eq.symm ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (CategoryStruct.comp (eqToHom _)) ((Category.assoc _ _ _).trans
    ((congrArg (CategoryStruct.comp _) h₃).trans h₂))).trans ?_
  refine (eqToHom_trans_assoc _ _ _).trans (key _ _ ?_ _ _)
  refine ContinuousMap.ext fun a => Subtype.ext ?_
  exact simplexFace_comp G F (σ a).1

def toSimplex (hNondeg : BoundaryNondegeneracy q k n Y) : TransverseAdSimplex q k Y n where
  simplex := W.simplex
  isTransverse := W.transverse
  ad := ⟨E.adData, E.isAd hNondeg⟩
  cycle F p := (E.face (CategoryTheory.Over.mk F)).cycle p
  cycle_eq_zero F p h := (E.good (CategoryTheory.Over.mk F)).cycle_eq_zero p h
  cycle_boundary F p := E.simplex_cycle_boundary F p
  cycle_oriented F x e t hx h := (E.good (CategoryTheory.Over.mk F)).oriented _ rfl x e t hx h
  vertex F p σ := (E.face (CategoryTheory.Over.mk F)).vertex p σ
  vertex_boundary F p σ := (E.good (CategoryTheory.Over.mk F)).vertex_chain.1 p σ
  vertex_boundary_zero F σ := (E.good (CategoryTheory.Over.mk F)).vertex_chain.2 σ
  vertex_natural F G p σ := E.simplex_vertex_natural F G p σ
  cover_model F := (E.good (CategoryTheory.Over.mk F)).cover_model
  chain_negative F j hj := (E.good (CategoryTheory.Over.mk F)).negative j hj
  ad_pairing _ := rfl

theorem restrict_toSimplex_hom (hNondeg : BoundaryNondegeneracy q k n Y) {r : ℕ}
    (G : ⦋r⦌ₛ ⟶ ⦋n⦌ₛ) (h : r < n) :
    (E.toSimplex hNondeg).restrict G = W.face (CategoryTheory.Over.mk G) h := by
  have hlt : ∀ {s : ℕ}, (⦋s⦌ₛ ⟶ ⦋r⦌ₛ) → s < n := fun H =>
    lt_of_le_of_lt (semiSimplex_le H) h
  have hcompat : ∀ {s : ℕ} (H : ⦋s⦌ₛ ⟶ ⦋r⦌ₛ),
      W.face (CategoryTheory.Over.mk (H ≫ G)) (hlt H) = (W.face (CategoryTheory.Over.mk G) h).restrict H := fun H =>
    W.compat (CategoryTheory.Over.homMk H rfl :
      CategoryTheory.Over.mk (H ≫ G) ⟶ CategoryTheory.Over.mk G) (hlt H) h
  symm
  refine TransverseAdSimplex.ext (W.face_simplex (CategoryTheory.Over.mk G) h) ?_ (fun s H p => ?_) (fun s H p => ?_)
  · refine Subtype.ext ?_
    exact (E.restrict_proper (CategoryTheory.Over.mk G) h).symm
  · refine HEq.trans ?_ (TransverseAdSimplex.restrict_cycle_heq G (E.toSimplex hNondeg) H p).symm
    have hcyc : (E.face (CategoryTheory.Over.mk (H ≫ G))).cycle =
        W.cyc (CategoryTheory.Over.mk (H ≫ G)) (hlt H) :=
      congrArg (fun D : FaceData W.simplex E.chain _ => D.cycle)
        (W.data_proper E.chain E.cycle E.vertex E.incl _ _)
    change HEq ((W.face (CategoryTheory.Over.mk G) h).cycle H p) ((E.face (CategoryTheory.Over.mk (H ≫ G))).cycle p)
    rw [hcyc]
    have hZ := TransverseAdSimplex.zeroSet_of_restrict (hcompat H)
    have h₁ : HEq ((W.face (CategoryTheory.Over.mk (H ≫ G)) (hlt H)).cycle (𝟙 ⦋s⦌ₛ) p)
        ((W.face (CategoryTheory.Over.mk G) h).cycle H p) := by
      have key : ∀ X' : TransverseAdSimplex q k Y s, X' = (W.face (CategoryTheory.Over.mk G) h).restrict H →
          HEq (X'.cycle (𝟙 ⦋s⦌ₛ) p) ((W.face (CategoryTheory.Over.mk G) h).cycle H p) := by
        rintro X' rfl
        exact (TransverseAdSimplex.restrict_cycle_heq H (W.face (CategoryTheory.Over.mk G) h) (𝟙 _) p).trans
          ((W.face (CategoryTheory.Over.mk G) h).cycle_heq (Category.id_comp H) p)
      exact key _ (hcompat H)
    have h₂ : HEq (W.cyc (CategoryTheory.Over.mk (H ≫ G)) (hlt H) p)
        ((W.face (CategoryTheory.Over.mk (H ≫ G)) (hlt H)).cycle (𝟙 ⦋s⦌ₛ) p) :=
      TransverseAdSimplex.heq_push_of_val
        (W.face_zeroSet (CategoryTheory.Over.mk (H ≫ G)) (hlt H)) _ (fun _ => rfl) _
    exact (h₂.trans h₁).symm
  · refine HEq.trans ?_ (TransverseAdSimplex.restrict_vertex_heq G (E.toSimplex hNondeg) H p).symm
    change HEq ((W.face (CategoryTheory.Over.mk G) h).vertex H p) ((E.face (CategoryTheory.Over.mk (H ≫ G))).vertex p)
    have hdata : ∀ τ : C(Simplex p, zeroSet W.simplex (H ≫ G)),
        HEq ((E.face (CategoryTheory.Over.mk (H ≫ G))).vertex p τ)
          (W.ver (CategoryTheory.Over.mk (H ≫ G)) (hlt H) p τ) := fun τ => by
      have key : ∀ D : FaceData W.simplex E.chain (CategoryTheory.Over.mk (H ≫ G)),
          D = W.properData E.chain E.incl _ (hlt H) →
          HEq (D.vertex p τ) (W.ver (CategoryTheory.Over.mk (H ≫ G)) (hlt H) p τ) := by
        rintro D rfl
        rfl
      exact key _ (W.data_proper E.chain E.cycle E.vertex E.incl _ _)
    have hZ : zeroSet (W.face (CategoryTheory.Over.mk G) h).simplex H = zeroSet W.simplex (H ≫ G) := by
      rw [W.face_simplex]
      exact zeroSet_comp W.simplex G H
    let φ : C(zeroSet (W.face (CategoryTheory.Over.mk G) h).simplex H, zeroSet W.simplex (H ≫ G)) :=
      ⟨fun x => ⟨x.1, (Set.ext_iff.mp hZ x.1).mp x.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hA : ((W.face (CategoryTheory.Over.mk G) h).ad.val.chain.obj (CategoryTheory.Over.mk H)).X p =
        (E.face (CategoryTheory.Over.mk (H ≫ G))).chain.X p := by
      rw [← E.restrict_proper (CategoryTheory.Over.mk G) h]
      rfl
    refine hfunext_of_val hZ φ (fun _ => rfl) (zeroLabel_eq_comp φ fun x => ?_) hA
      ((W.face (CategoryTheory.Over.mk G) h).vertex H p) ((E.face (CategoryTheory.Over.mk (H ≫ G))).vertex p)
      fun σ₁ σ₂ hσ => ?_
    · exact (W.face_apply (CategoryTheory.Over.mk G) h _).symm.trans rfl |>.symm.trans
        (congrArg W.simplex (simplexFace_comp H G x.1)).symm |>.symm
    · have h₁ : HEq ((W.face (CategoryTheory.Over.mk (H ≫ G)) (hlt H)).vertex (𝟙 ⦋s⦌ₛ) p
            ((W.down (CategoryTheory.Over.mk (H ≫ G)) (hlt H)).comp σ₂))
          ((W.face (CategoryTheory.Over.mk G) h).vertex H p σ₁) :=
        TransverseAdSimplex.heq_vertex_of_restrict (hcompat H) p _ σ₁ fun a => (hσ a).symm
      exact ((hdata σ₂).trans ((eqToHom_comp_heq _ _).trans h₁)).symm

theorem restrict_toSimplex (hNondeg : BoundaryNondegeneracy q k n Y)
    (U : CategoryTheory.Over ⦋n⦌ₛ) (h : U.left.len < n) :
    (E.toSimplex hNondeg).restrict (r := U.left.len) U.hom = W.face U h :=
  E.restrict_toSimplex_hom hNondeg (r := U.left.len) U.hom h

end Extension

theorem exists_filling (W : FaceSystem q k n Y) (hModel : ProjectiveModels q k n Y)
    (hNondeg : BoundaryNondegeneracy q k n Y) :
    ∃ X : TransverseAdSimplex q k Y n, X.simplex = W.simplex ∧
      ∀ (U : CategoryTheory.Over ⦋n⦌ₛ) (h : U.left.len < n),
        X.restrict (r := U.left.len) U.hom = W.face U h := by
  obtain ⟨E⟩ := W.nonempty_extension hModel
  exact ⟨E.toSimplex hNondeg, rfl, E.restrict_toSimplex hNondeg⟩

end FaceSystem

theorem boundaryExtensions_transverseAd (hModel : ∀ n, ProjectiveModels q k n Y)
    (hNondeg : ∀ n, BoundaryNondegeneracy q k n Y) :
    DeltaComparison.BoundaryExtensions (TransverseAdSimplex.level q k Y) fun _ X => X.simplex := by
  intro n τ y hy hπ
  have finish : ∀ σ : C(Simplex n, ThomSpace q k Y), IsTransverseSimplex σ →
      τ.HomotopicRel σ (OAI.Topology.HomotopyGroup.SimplexBoundary.boundary n) →
      (∀ (m : ℕ) (e : Fin (m+1) ↪o Fin (n+1)) (hm : m < n),
        (y m e hm).simplex = σ.comp (orderSimplexMap e)) →
      ∃ x : (TransverseAdSimplex.level q k Y).obj (op ⦋n⦌ₛ),
        (∀ m e hm, sface (TransverseAdSimplex.level q k Y) e x = y m e hm) ∧
          τ.HomotopicRel x.simplex (OAI.Topology.HomotopyGroup.SimplexBoundary.boundary n) := by
    intro σ hσ hrel hface
    let W : FaceSystem q k n Y :=
      { simplex := σ
        transverse := hσ
        face := fun U h => y U.left.len (SemiSimplexCategory.homEquiv
          (show ⦋U.left.len⦌ₛ ⟶ ⦋n⦌ₛ from U.hom)) h
        face_simplex := fun U h => hface _ _ h
        compat := fun {U V} g hU hV =>
          (congrArg (fun K : ⦋U.left.len⦌ₛ ⟶ ⦋n⦌ₛ =>
              y U.left.len (SemiSimplexCategory.homEquiv K) hU)
            (CategoryTheory.Over.w g).symm).trans
          (TransverseAdSimplex.boundaryFace_compat y hy (a := U.left.len) (b := V.left.len)
            g.left V.hom hU hV) }
    obtain ⟨x, hx, hr⟩ := W.exists_filling (hModel n) (hNondeg n)
    refine ⟨x, fun m e hm => ?_, hx ▸ hrel⟩
    refine (TransverseAdSimplex.level_map_op (SemiSimplexCategory.homEquiv.symm e :
      ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) x).trans ((hr (CategoryTheory.Over.mk
        (SemiSimplexCategory.homEquiv.symm e : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ)) hm).trans ?_)
    exact congrArg (fun e' => y m e' hm) (Equiv.apply_symm_apply _ e)
  cases n with
  | zero =>
    obtain ⟨σ, hσ, hrel⟩ := exists_isTransverseSimplex_point τ
    refine finish σ hσ ?_ fun m _ hm => absurd hm (Nat.not_lt_zero m)
    obtain ⟨H⟩ := hrel
    refine ⟨⟨H, fun t x hx => ?_⟩⟩
    obtain ⟨i, hi⟩ := hx
    have h₁ := FunctionSimplex.stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) i, hi] at h₁
    exact absurd h₁ zero_ne_one
  | succ m =>
    have htr : ∀ i : Fin (m+2), IsTransverseSimplex (τ.comp (simplexFace (facetMorphism i))) :=
      fun i => by
        rw [show τ.comp (simplexFace (facetMorphism i)) =
          (y m (Fin.succAboveOrderEmb i) (Nat.lt_succ_self m)).simplex from
          (hπ m (Fin.succAboveOrderEmb i) (Nat.lt_succ_self m)).symm]
        exact (y m (Fin.succAboveOrderEmb i) (Nat.lt_succ_self m)).isTransverse
    obtain ⟨σ, hσ, hrel⟩ := exists_isTransverseSimplex_rel_boundary τ htr
    refine finish σ hσ hrel fun l e hl => (hπ l e hl).trans ?_
    refine ContinuousMap.ext fun x => ?_
    obtain ⟨H⟩ := hrel
    have hb : orderSimplexMap e x ∈ OAI.Topology.HomotopyGroup.SimplexBoundary.boundary (m+1) := by
      obtain ⟨b, hb⟩ : ∃ b : Fin (m+2), ∀ i, e i ≠ b := by
        by_contra h
        push Not at h
        have := Fintype.card_le_of_surjective e h
        simp at this
        omega
      exact ⟨b, simplexFace_apply_of_notMem (SemiSimplexCategory.homEquiv.symm e : ⦋l⦌ₛ ⟶ ⦋m+1⦌ₛ)
        x b hb⟩
    exact (H.eq_fst 1 hb).symm.trans (H.apply_one _)

end Novikov
