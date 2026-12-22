module

public import Novikov.AssemblyReducedSource
public import Novikov.BanachCofiberNatural
public import Novikov.RationalBarCofiber
public import Bost.MeyerNest.KKCone.Rotate

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
open scoped unitInterval

namespace Novikov.Banach

universe u

variable {X Y X' Y' : ChainComplex (ModuleCat.{u} ℚ) ℤ}

variable {Z Z' : ChainComplex (ModuleCat.{u} ℚ) ℤ}

def exactCofiberHomologyIso (i : X ⟶ Y) (q : Y ⟶ Z) (h : i ≫ q=0)
    (hQ : QuasiIso (extensionChainCofiberMap i q h)) (n : ℤ) :
    (homotopyCofiber i).homology n ≅ Z.homology n := by
  let hQ' := hQ
  exact asIso (homologyMap (extensionChainCofiberMap i q h) n)

def exactCofiberBoundary (i : X ⟶ Y) (q : Y ⟶ Z) (h : i ≫ q=0)
    (hQ : QuasiIso (extensionChainCofiberMap i q h)) (n : ℤ) : Z.homology n →+ X.homology (n-1) :=
  (cofiberHomologyBoundary i n).comp (exactCofiberHomologyIso i q h hQ n).inv.hom.toAddMonoidHom

theorem exactCofiberHomologyIso_inr (i : X ⟶ Y) (q : Y ⟶ Z) (h : i ≫ q=0)
    (hQ : QuasiIso (extensionChainCofiberMap i q h)) (n : ℤ) :
    homologyMap (homotopyCofiber.inr i) n ≫ (exactCofiberHomologyIso i q h hQ n).hom = homologyMap q n := by
  change homologyMap (homotopyCofiber.inr i) n ≫ homologyMap (extensionChainCofiberMap i q h) n = _
  rw [← homologyMap_comp,extensionChainCofiberMap_inr]

theorem exactCofiberBoundary_exact (i : X ⟶ Y) (q : Y ⟶ Z) (h : i ≫ q=0)
    (hQ : QuasiIso (extensionChainCofiberMap i q h)) (n : ℤ) :
    Function.Exact (homologyMap q n) (exactCofiberBoundary i q h hQ n) := by
  let e := exactCofiberHomologyIso i q h hQ n
  intro x
  have hx (y : Y.homology n) : e.hom (homologyMap (homotopyCofiber.inr i) n y)=homologyMap q n y :=
    ConcreteCategory.congr_hom (exactCofiberHomologyIso_inr i q h hQ n) y
  constructor
  · intro hδ
    obtain ⟨y,hy⟩ := (cofiberHomology_exact_at_cofiber_boundary i n (e.inv x)).mp hδ
    refine ⟨y,?_⟩
    exact (hx y).symm.trans ((congrArg e.hom hy).trans (Iso.inv_hom_id_apply e x))
  · rintro ⟨y,rfl⟩
    change cofiberHomologyBoundary i n (e.inv (homologyMap q n y))=0
    rw [← hx,Iso.hom_inv_id_apply]
    exact (cofiberHomology_exact_at_cofiber_boundary i n _).mpr ⟨y,rfl⟩

theorem exactCofiberBoundary_exact_next (i : X ⟶ Y) (q : Y ⟶ Z) (h : i ≫ q=0)
    (hQ : QuasiIso (extensionChainCofiberMap i q h)) (n : ℤ) :
    Function.Exact (exactCofiberBoundary i q h hQ n) (homologyMap i (n-1)) := by
  let e := exactCofiberHomologyIso i q h hQ n
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (cofiberHomology_exact_at_shifted_source i n x).mp hx
    refine ⟨e.hom y,?_⟩
    change cofiberHomologyBoundary i n (e.inv (e.hom y))=x
    rwa [Iso.hom_inv_id_apply]
  · rintro ⟨y,rfl⟩
    exact (cofiberHomology_exact_at_shifted_source i n _).mpr ⟨e.inv y,rfl⟩

theorem exactCofiber_exact_middle (i : X ⟶ Y) (q : Y ⟶ Z) (h : i ≫ q=0)
    (hQ : QuasiIso (extensionChainCofiberMap i q h)) (n : ℤ) :
    Function.Exact (homologyMap i n) (homologyMap q n) := by
  let e := exactCofiberHomologyIso i q h hQ n
  intro x
  have hx : e.hom (homologyMap (homotopyCofiber.inr i) n x)=homologyMap q n x :=
    ConcreteCategory.congr_hom (exactCofiberHomologyIso_inr i q h hQ n) x
  rw [← hx]
  refine Iff.trans ?_ (cofiberHomology_exact_at_middle i n x)
  exact ⟨fun h => (ConcreteCategory.bijective_of_isIso e.hom).injective (h.trans (map_zero e.hom.hom).symm),
    fun h => (congrArg e.hom h).trans (map_zero e.hom.hom)⟩

theorem exactCofiberBoundary_bijective (i : X ⟶ Y) (q : Y ⟶ Z) (h : i ≫ q=0)
    (hQ : QuasiIso (extensionChainCofiberMap i q h)) (n : ℤ) (hY : Y.Acyclic) :
    Function.Bijective (exactCofiberBoundary i q h hQ n) := by
  have h₀ : Subsingleton (Y.homology n) := ModuleCat.isZero_iff_subsingleton.mp (hY n).isZero_homology
  have h₁ : Subsingleton (Y.homology (n-1)) :=
    ModuleCat.isZero_iff_subsingleton.mp (hY (n-1)).isZero_homology
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (exactCofiberBoundary_exact i q h hQ n x).mp hx
    rw [Subsingleton.elim y 0,map_zero]
  · intro x
    exact (exactCofiberBoundary_exact_next i q h hQ n x).mp (Subsingleton.elim _ _)

theorem exactCofiberBoundary_natural (i : X ⟶ Y) (q : Y ⟶ Z) (h : i ≫ q=0)
    (i' : X' ⟶ Y') (q' : Y' ⟶ Z') (h' : i' ≫ q'=0)
    (hi : QuasiIso (extensionChainCofiberMap i q h)) (hi' : QuasiIso (extensionChainCofiberMap i' q' h'))
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (hu : u ≫ i'=i ≫ v) (hw : q ≫ w=v ≫ q')
    (n : ℤ) (x : Z.homology n) :
    exactCofiberBoundary i' q' h' hi' n (homologyMap w n x) =
      homologyMap u (n-1) (exactCofiberBoundary i q h hi n x) := by
  let e := exactCofiberHomologyIso i q h hi n
  let e' := exactCofiberHomologyIso i' q' h' hi' n
  let f := extensionChainCofiberSquareMap i i' u v hu
  have hh : homologyMap f n ≫ e'.hom = e.hom ≫ homologyMap w n := by
    change homologyMap f n ≫ homologyMap (extensionChainCofiberMap i' q' h') n =
      homologyMap (extensionChainCofiberMap i q h) n ≫ homologyMap w n
    rw [← homologyMap_comp,← homologyMap_comp,extensionChainCofiberMap_natural i q h i' q' h' u v w hu hw]
  have hm : homologyMap f n (e.inv x)=e'.inv (homologyMap w n x) := by
    apply (ConcreteCategory.bijective_of_isIso e'.hom).injective
    change (homologyMap f n ≫ e'.hom) (e.inv x)=_
    rw [hh]
    change homologyMap w n (e.hom (e.inv x))=e'.hom (e'.inv (homologyMap w n x))
    rw [Iso.inv_hom_id_apply,Iso.inv_hom_id_apply]
  change cofiberHomologyBoundary i' n (e'.inv (homologyMap w n x)) =
    homologyMap u (n-1) (cofiberHomologyBoundary i n (e.inv x))
  rw [← hm]
  exact cofiberHomologyBoundary_natural i i' u v hu n (e.inv x)

end Novikov.Banach

namespace Novikov.KK

open Bost.KK Bost.MeyerNest

variable {G : Type} [Group G] [TopologicalSpace G]

def starSuspension : StarObj.{0} ℂ G ⥤ StarObj.{0} ℂ G where
  obj X := (X : Obj.{0} ℂ G).susp
  map f := f.susp
  map_id _ := EquivHom.ext fun _ => rfl
  map_comp _ _ := EquivHom.ext fun _ => rfl

def strictCoefficientConeMap {A B A' B' : Obj.{0} ℂ G}
    (f : EquivHom A B) (g : EquivHom A' B') (u : EquivHom A A') (v : EquivHom B B')
    (h : u.comp g=f.comp v) : EquivHom (KKCone.obj f) (KKCone.obj g) :=
  KKCone.intoCone g ((KKCone.proj f).comp u) (fun t => (KKCone.eval f t).comp v)
    (fun x => (Factorization.continuous_equivHom v).comp (KKCone.eval_continuous f x))
    (fun x => by change v.toHom ((KKCone.eval f 0).toHom x)=0; rw [KKCone.eval_zero,map_zero])
    (fun x => by
      change v.toHom ((KKCone.eval f 1).toHom x) = g.toHom (u.toHom ((KKCone.proj f).toHom x))
      rw [KKCone.eval_one]
      exact (congrArg (fun k : EquivHom A B' => k.toHom ((KKCone.proj f).toHom x)) h).symm)

theorem strictCoefficientConeMap_proj {A B A' B' : Obj.{0} ℂ G}
    (f : EquivHom A B) (g : EquivHom A' B') (u : EquivHom A A') (v : EquivHom B B')
    (h : u.comp g=f.comp v) :
    (strictCoefficientConeMap f g u v h).comp (KKCone.proj g) = (KKCone.proj f).comp u :=
  EquivHom.ext fun _ => rfl

theorem strictCoefficientConeMap_incl {A B A' B' : Obj.{0} ℂ G}
    (f : EquivHom A B) (g : EquivHom A' B') (u : EquivHom A A') (v : EquivHom B B')
    (h : u.comp g=f.comp v) :
    (KKCone.incl f).comp (strictCoefficientConeMap f g u v h) = v.susp.comp (KKCone.incl g) := by
  apply EquivHom.ext
  intro x
  apply KKCone.ext_obj
  · change u.toHom ((KKCone.proj f).toHom ((KKCone.incl f).toHom x)) =
      (KKCone.proj g).toHom ((KKCone.incl g).toHom (v.susp.toHom x))
    rw [KKCone.proj_incl,KKCone.proj_incl,map_zero]
  · intro t
    change v.toHom ((KKCone.eval f t).toHom ((KKCone.incl f).toHom x)) =
      (KKCone.eval g t).toHom ((KKCone.incl g).toHom (v.susp.toHom x))
    rw [KKCone.eval_incl,KKCone.eval_incl,KKCone.atTime_susp]

structure CoefficientConeExact (F : StarObj.{0} ℂ G ⥤ AssemblyChainComplex) where
  zero : ∀ {A B : Obj.{0} ℂ G} (f : EquivHom A B), F.map (KKCone.incl f) ≫ F.map (KKCone.proj f)=0
  cofiber : ∀ {A B : Obj.{0} ℂ G} (f : EquivHom A B),
    QuasiIso (Banach.extensionChainCofiberMap (F.map (KKCone.incl f)) (F.map (KKCone.proj f)) (zero f))

variable {F : StarObj.{0} ℂ G ⥤ AssemblyChainComplex} (E : CoefficientConeExact F)

def CoefficientConeExact.boundary {A B : Obj.{0} ℂ G} (f : EquivHom A B) (n : ℤ) :
    (F.obj (A : StarObj.{0} ℂ G)).homology n →+
      (F.obj (B.susp : StarObj.{0} ℂ G)).homology (n-1) :=
  Banach.exactCofiberBoundary (F.map (KKCone.incl f)) (F.map (KKCone.proj f)) (E.zero f) (E.cofiber f) n

theorem CoefficientConeExact.boundary_natural {A B A' B' : Obj.{0} ℂ G}
    (f : EquivHom A B) (g : EquivHom A' B') (u : EquivHom A A') (v : EquivHom B B')
    (h : u.comp g=f.comp v) (n : ℤ) (x : (F.obj (A : StarObj.{0} ℂ G)).homology n) :
    E.boundary g n (homologyMap (F.map u) n x) = homologyMap (F.map v.susp) (n-1) (E.boundary f n x) := by
  let k := strictCoefficientConeMap f g u v h
  have hi : F.map v.susp ≫ F.map (KKCone.incl g) = F.map (KKCone.incl f) ≫ F.map k := by
    refine (F.map_comp v.susp (KKCone.incl g)).symm.trans
      (Eq.trans ?_ (F.map_comp (KKCone.incl f) k))
    exact congrArg F.map (strictCoefficientConeMap_incl f g u v h).symm
  have hp : F.map (KKCone.proj f) ≫ F.map u = F.map k ≫ F.map (KKCone.proj g) := by
    refine (F.map_comp (KKCone.proj f) u).symm.trans
      (Eq.trans ?_ (F.map_comp k (KKCone.proj g)))
    exact congrArg F.map (strictCoefficientConeMap_proj f g u v h).symm
  exact Banach.exactCofiberBoundary_natural _ _ _ _ _ _ (E.cofiber f) (E.cofiber g) _ _ _ hi hp n x

theorem CoefficientConeExact.boundary_to_identity {A B : Obj.{0} ℂ G} (f : EquivHom A B) (n : ℤ)
    (x : (F.obj (A : StarObj.{0} ℂ G)).homology n) :
    E.boundary (EquivHom.id B) n (homologyMap (F.map f) n x) = E.boundary f n x := by
  have h := E.boundary_natural f (EquivHom.id B) f (EquivHom.id B) (EquivHom.ext fun _ => rfl) n x
  have he : (EquivHom.id B).susp=EquivHom.id B.susp := EquivHom.ext fun _ => rfl
  rwa [he,show F.map (EquivHom.id B.susp)=𝟙 _ from F.map_id _,homologyMap_id,ConcreteCategory.id_apply] at h

theorem CoefficientConeExact.boundary_from_identity {A B : Obj.{0} ℂ G} (f : EquivHom A B) (n : ℤ)
    (x : (F.obj (A : StarObj.{0} ℂ G)).homology n) :
    E.boundary f n x = homologyMap (F.map f.susp) (n-1) (E.boundary (EquivHom.id A) n x) := by
  have h := E.boundary_natural (EquivHom.id A) f (EquivHom.id A) f (EquivHom.ext fun _ => rfl) n x
  rwa [show F.map (EquivHom.id A)=𝟙 _ from F.map_id _,homologyMap_id,ConcreteCategory.id_apply] at h

variable (hI : ∀ A : Obj.{0} ℂ G, (F.obj (KKCone.obj (EquivHom.id A) : StarObj.{0} ℂ G)).Acyclic)

include E hI in
theorem CoefficientConeExact.boundary_identity_bijective (A : Obj.{0} ℂ G) (n : ℤ) :
    Function.Bijective (E.boundary (EquivHom.id A) n) :=
  Banach.exactCofiberBoundary_bijective _ _ _ (E.cofiber (EquivHom.id A)) n (hI A)

include E hI in
theorem CoefficientConeExact.exact_at_input {A B : Obj.{0} ℂ G} (f : EquivHom A B) (n : ℤ) :
    Function.Exact (homologyMap (F.map (KKCone.proj f)) n) (homologyMap (F.map f) n) := by
  intro x
  have hx : homologyMap (F.map f) n x=0 ↔ E.boundary f n x=0 := by
    rw [← E.boundary_to_identity f n x,← map_zero (E.boundary (EquivHom.id B) n)]
    exact ((E.boundary_identity_bijective hI B n).injective.eq_iff).symm
  exact hx.trans (Banach.exactCofiberBoundary_exact _ _ _ (E.cofiber f) n x)

include E hI in
theorem CoefficientConeExact.exact_at_suspension {A B : Obj.{0} ℂ G} (f : EquivHom A B) (n : ℤ) :
    Function.Exact (homologyMap (F.map f.susp) (n-1)) (homologyMap (F.map (KKCone.incl f)) (n-1)) := by
  intro x
  constructor
  · intro hx
    have h := Banach.exactCofiberBoundary_exact_next _ _ _ (E.cofiber f) n x
    obtain ⟨y,hy⟩ := h.mp hx
    exact ⟨E.boundary (EquivHom.id A) n y,(E.boundary_from_identity f n y).symm.trans hy⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := (E.boundary_identity_bijective hI A n).surjective y
    rw [← E.boundary_from_identity f n z]
    exact (Banach.exactCofiberBoundary_exact_next _ _ _ (E.cofiber f) n _).mpr ⟨z,rfl⟩

abbrev coefficientChainHomology (F : StarObj.{0} ℂ G ⥤ AssemblyChainComplex) (j : ℤ) :
    StarObj.{0} ℂ G ⥤ AddCommGrpCat.{1} := F ⋙ homologyFunctor _ _ j ⋙ forget₂ _ _

def CoefficientConeExact.suspensionBoundaryIso (n : ℤ) :
    coefficientChainHomology F n ≅ starSuspension ⋙ coefficientChainHomology F (n-1) :=
  NatIso.ofComponents
    (fun A => (AddEquiv.ofBijective (E.boundary (EquivHom.id (A : Obj.{0} ℂ G)) n)
      (E.boundary_identity_bijective hI A n)).toAddCommGrpIso) fun {A B} f => by
    ext x
    exact E.boundary_natural (EquivHom.id (A : Obj.{0} ℂ G)) (EquivHom.id (B : Obj.{0} ℂ G)) f f
      (EquivHom.ext fun _ => rfl) n x

def CoefficientConeExact.suspensionHomologyIso (j : ℤ) :
    starSuspension ⋙ coefficientChainHomology F j ≅ coefficientChainHomology F (j+1) :=
  eqToIso (congrArg (fun n => starSuspension ⋙ coefficientChainHomology F n) (by omega : j=j+1-1)) ≪≫
    (E.suspensionBoundaryIso hI (j+1)).symm

include E hI in
theorem CoefficientConeExact.homology_coneExact {A B : Obj.{0} ℂ G} (f : EquivHom A B) (n : ℤ) :
    Function.Exact (homologyMap (F.map f.susp) n) (homologyMap (F.map (KKCone.incl f)) n) ∧
    Function.Exact (homologyMap (F.map (KKCone.incl f)) n) (homologyMap (F.map (KKCone.proj f)) n) ∧
    Function.Exact (homologyMap (F.map (KKCone.proj f)) n) (homologyMap (F.map f) n) := by
  have h := E.exact_at_suspension hI f (n+1)
  have hn : n+1-1=n := by omega
  rw [hn] at h
  exact ⟨h,Banach.exactCofiber_exact_middle _ _ _ (E.cofiber f) n,E.exact_at_input hI f n⟩

theorem CoefficientConeExact.boundary_respects_naturalTransformation
    {D : StarObj.{0} ℂ G ⥤ AssemblyChainComplex} (E' : CoefficientConeExact D) (η : F ⟶ D)
    {A B : Obj.{0} ℂ G} (f : EquivHom A B) (n : ℤ) (x : (F.obj (A : StarObj.{0} ℂ G)).homology n) :
    E'.boundary f n (homologyMap (η.app (A : StarObj.{0} ℂ G)) n x) =
      homologyMap (η.app (B.susp : StarObj.{0} ℂ G)) (n-1) (E.boundary f n x) :=
  Banach.exactCofiberBoundary_natural _ _ _ _ _ _ (E.cofiber f) (E'.cofiber f) _ _ _
    (η.naturality (KKCone.incl f)).symm (η.naturality (KKCone.proj f)) n x

include E hI in
theorem CoefficientConeExact.transformation_quasiIso_susp_iff
    {D : StarObj.{0} ℂ G ⥤ AssemblyChainComplex} (E' : CoefficientConeExact D) (η : F ⟶ D)
    (hI' : ∀ A : Obj.{0} ℂ G, (D.obj (KKCone.obj (EquivHom.id A) : StarObj.{0} ℂ G)).Acyclic)
    (A : Obj.{0} ℂ G) :
    QuasiIso (η.app (A.susp : StarObj.{0} ℂ G)) ↔ QuasiIso (η.app (A : StarObj.{0} ℂ G)) := by
  have hc (n : ℤ) :
      Function.Bijective (homologyMap (η.app (A : StarObj.{0} ℂ G)) n) ↔
        Function.Bijective (homologyMap (η.app (A.susp : StarObj.{0} ℂ G)) (n-1)) := by
    let a := E.boundary (EquivHom.id A) n
    let b := E'.boundary (EquivHom.id A) n
    let f := homologyMap (η.app (A : StarObj.{0} ℂ G)) n
    let g := homologyMap (η.app (A.susp : StarObj.{0} ℂ G)) (n-1)
    have ha : Function.Bijective a := E.boundary_identity_bijective hI A n
    have hb : Function.Bijective b := E'.boundary_identity_bijective hI' A n
    have hh : (b ∘ f) = (g ∘ a) :=
      funext (E.boundary_respects_naturalTransformation E' η (EquivHom.id A) n)
    calc
      Function.Bijective f ↔ Function.Bijective (b ∘ f) := (hb.of_comp_iff' f).symm
      _ ↔ Function.Bijective (g ∘ a) := by rw [hh]
      _ ↔ Function.Bijective g := Function.Bijective.of_comp_iff g ha
  constructor
  · intro h
    have := h
    constructor
    intro n
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ((hc n).mpr (ConcreteCategory.bijective_of_isIso (homologyMap (η.app (A.susp : StarObj.{0} ℂ G)) (n-1))))
  · intro h
    have := h
    constructor
    intro n
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    have hh := (hc (n+1)).mp (ConcreteCategory.bijective_of_isIso
      (homologyMap (η.app (A : StarObj.{0} ℂ G)) (n+1)))
    have hn : n+1-1=n := by omega
    rw [hn] at hh
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hh

section Orbit

variable (valid : StrictProjectiveAdTransport)

theorem rationalBarCoefficientConeExact (O : StarObj.{0} ℂ G ⥤ (Orbit G ⥤ AssemblyChainComplex))
    (hz : ∀ {A B : Obj.{0} ℂ G} (f : EquivHom A B), O.map (KKCone.incl f) ≫ O.map (KKCone.proj f)=0)
    (e : ∀ K : (Orbit.FiniteOrbits G).FullSubcategory,
      CoefficientConeExact (O ⋙ (evaluation _ _).obj K.obj)) :
    CoefficientConeExact (O ⋙ (Functor.whiskeringLeft _ _ _).obj (Orbit.FiniteOrbits G).ι ⋙
      rationalSpectrumBarFunctor) where
  zero f := by
    have h : Functor.whiskerLeft (Orbit.FiniteOrbits G).ι (O.map (KKCone.incl f)) ≫
        Functor.whiskerLeft (Orbit.FiniteOrbits G).ι (O.map (KKCone.proj f))=0 := by
      apply NatTrans.ext
      funext K
      exact congrArg (fun φ => φ.app K.obj) (hz f)
    exact rationalSpectrumBarNatMap_comp_zero _ _ h
  cofiber f := by
    have h : Functor.whiskerLeft (Orbit.FiniteOrbits G).ι (O.map (KKCone.incl f)) ≫
        Functor.whiskerLeft (Orbit.FiniteOrbits G).ι (O.map (KKCone.proj f))=0 := by
      apply NatTrans.ext
      funext K
      exact congrArg (fun φ => φ.app K.obj) (hz f)
    have hq := rationalSpectrumBarCofiberComparison_quasiIso _ _ h (fun K => (e K).cofiber f)
    rw [rationalSpectrumBarCofiberComparison_eq_extension] at hq
    exact hq

theorem reducedAssemblySource_coefficientConeExact
    (e : ∀ K : (Orbit.FiniteOrbits G).FullSubcategory,
      CoefficientConeExact (orbitReducedSpectrumFunctor valid ⋙ (evaluation _ _).obj K.obj)) :
    CoefficientConeExact (reducedAssemblySourceChain (G:=G) valid) :=
  rationalBarCoefficientConeExact (orbitReducedSpectrumFunctor valid)
    (fun f => orbitReducedSpectrumFunctor_map_comp_zero valid (KKCone.incl f) (KKCone.proj f)
      (KKCone.proj_incl f)) e

end Orbit

end Novikov.KK
