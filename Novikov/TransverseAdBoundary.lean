module

public import Novikov.TransverseAdQuasiIso
public import Novikov.TransverseAdExtension
public import Novikov.ProjectiveAdKanFilling
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
  Opposite HomologicalComplex OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.Analysis
open scoped Simplicial

namespace Novikov

instance (Y : Type) [TopologicalSpace Y] : HasBinaryBiproducts (Karoubi (PathMatrix Y)) :=
  hasBinaryBiproducts_of_finite_biproducts _

variable {Y : Type} [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z] (f : C(Z, Y))

structure CoverSieve (Z : Type) [TopologicalSpace Z] where
  mem : ∀ p : ℕ, C(Simplex p, Z) → Prop
  closed : ∀ {p r : ℕ} (θ : Fin (p+1) → Fin (r+1)), Monotone θ → ∀ σ : C(Simplex r, Z),
    mem r σ → mem p (σ.comp (simplexMap θ))

section Sieve

variable (P : CoverSieve Z)

abbrev sieveObj (p : ℕ) : PathModule Y :=
  ∐ fun σ : {σ : C(Simplex p, Z) // P.mem p σ} => coverComponent f σ.1

abbrev sieveInclusion {p : ℕ} (σ : {σ : C(Simplex p, Z) // P.mem p σ}) :
    coverComponent f σ.1 ⟶ sieveObj f P p :=
  Sigma.ι (fun σ : {σ : C(Simplex p, Z) // P.mem p σ} => coverComponent f σ.1) σ

def sieveToCover (p : ℕ) : sieveObj f P p ⟶ coverObj f p :=
  Sigma.desc fun σ => coverInclusion f σ.1

theorem sieveInclusion_toCover {p : ℕ} (σ : {σ : C(Simplex p, Z) // P.mem p σ}) :
    sieveInclusion f P σ ≫ sieveToCover f P p = coverInclusion f σ.1 :=
  Sigma.ι_comp_desc _ _

open scoped Classical in
def coverToSieve (p : ℕ) : coverObj f p ⟶ sieveObj f P p :=
  Sigma.desc fun σ => if h : P.mem p σ then sieveInclusion f P ⟨σ, h⟩ else 0

theorem sieveToCover_coverToSieve (p : ℕ) : sieveToCover f P p ≫ coverToSieve f P p = 𝟙 _ := by
  refine Sigma.hom_ext _ _ fun σ => ?_
  rw [← Category.assoc, sieveInclusion_toCover, Category.comp_id]
  refine (Sigma.ι_comp_desc _ _).trans ?_
  exact dite_eq_left σ.2

instance (p : ℕ) : Mono (sieveToCover f P p) :=
  (IsSplitMono.mk' ⟨coverToSieve f P p, sieveToCover_coverToSieve f P p⟩).mono

def sieveMap {p r : ℕ} (θ : Fin (p+1) → Fin (r+1)) (hθ : Monotone θ) :
    sieveObj f P r ⟶ sieveObj f P p :=
  Sigma.desc fun σ => (pathYoneda Y).map (coverEdge f σ.1 θ) ≫
    sieveInclusion f P ⟨σ.1.comp (simplexMap θ), P.closed θ hθ σ.1 σ.2⟩

theorem sieveMap_toCover {p r : ℕ} (θ : Fin (p+1) → Fin (r+1)) (hθ : Monotone θ) :
    sieveMap f P θ hθ ≫ sieveToCover f P p = sieveToCover f P r ≫ coverMap f θ := by
  refine Sigma.hom_ext _ _ fun σ => ?_
  have h₁ : sieveInclusion f P σ ≫ sieveMap f P θ hθ =
      (pathYoneda Y).map (coverEdge f σ.1 θ) ≫
        sieveInclusion f P ⟨σ.1.comp (simplexMap θ), P.closed θ hθ σ.1 σ.2⟩ :=
    Sigma.ι_comp_desc _ _
  rw [← Category.assoc, ← Category.assoc, h₁, sieveInclusion_toCover, Category.assoc,
    sieveInclusion_toCover, coverInclusion_map]

def sieveSimplicial : SimplicialObject (PathModule Y) where
  obj n := sieveObj f P n.unop.len
  map θ := sieveMap f P θ.unop.toOrderHom θ.unop.toOrderHom.monotone
  map_id n := by
    refine (cancel_mono (sieveToCover f P n.unop.len)).mp ?_
    rw [sieveMap_toCover, Category.id_comp]
    exact (congrArg (sieveToCover f P n.unop.len ≫ ·) (coverMap_id f _)).trans (Category.comp_id _)
  map_comp {a b c} θ η := by
    refine (cancel_mono (sieveToCover f P c.unop.len)).mp ?_
    rw [sieveMap_toCover, Category.assoc, sieveMap_toCover, ← Category.assoc, sieveMap_toCover,
      Category.assoc]
    exact congrArg (sieveToCover f P a.unop.len ≫ ·)
      (coverMap_comp f η.unop.toOrderHom θ.unop.toOrderHom)

def sieveChains : ChainComplex (PathModule Y) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex (PathModule Y)).obj (sieveSimplicial f P)

def sieveChainsToCover : sieveChains f P ⟶ coverChains f :=
  (AlgebraicTopology.alternatingFaceMapComplex (PathModule Y)).map
    ({ app := fun n => sieveToCover f P n.unop.len
       naturality := fun _ _ θ => sieveMap_toCover f P θ.unop.toOrderHom θ.unop.toOrderHom.monotone } :
      sieveSimplicial f P ⟶ coverSimplicial f)

theorem sieveChainsToCover_f (p : ℕ) : (sieveChainsToCover f P).f p = sieveToCover f P p :=
  rfl

def sieveLE {P Q : CoverSieve Z} (h : ∀ p σ, P.mem p σ → Q.mem p σ) (p : ℕ) :
    sieveObj f P p ⟶ sieveObj f Q p :=
  Sigma.desc fun σ => sieveInclusion f Q ⟨σ.1, h p σ.1 σ.2⟩

theorem sieveInclusion_LE {P Q : CoverSieve Z} (h : ∀ p σ, P.mem p σ → Q.mem p σ) {p : ℕ}
    (σ : {σ : C(Simplex p, Z) // P.mem p σ}) :
    sieveInclusion f P σ ≫ sieveLE f h p = sieveInclusion f Q ⟨σ.1, h p σ.1 σ.2⟩ :=
  Sigma.ι_comp_desc _ _

theorem sieveLE_toCover {P Q : CoverSieve Z} (h : ∀ p σ, P.mem p σ → Q.mem p σ) (p : ℕ) :
    sieveLE f h p ≫ sieveToCover f Q p = sieveToCover f P p := by
  refine Sigma.hom_ext _ _ fun σ => ?_
  rw [← Category.assoc, sieveInclusion_LE, sieveInclusion_toCover, sieveInclusion_toCover]

def sieveChainsLE {P Q : CoverSieve Z} (h : ∀ p σ, P.mem p σ → Q.mem p σ) :
    sieveChains f P ⟶ sieveChains f Q where
  f p := sieveLE f h p
  comm' i j _ := by
    have e : ∀ n, sieveLE f h n ≫ (sieveChainsToCover f Q).f n = (sieveChainsToCover f P).f n :=
      sieveLE_toCover f h
    have : Mono ((sieveChainsToCover f Q).f j) := inferInstanceAs (Mono (sieveToCover f Q j))
    refine (cancel_mono ((sieveChainsToCover f Q).f j)).mp ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (sieveLE f h i ≫ ·) ((sieveChainsToCover f Q).comm i j).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (coverChains f).d i j) (e i)).trans ?_)
    refine ((sieveChainsToCover f P).comm i j).trans ?_
    exact (congrArg ((sieveChains f P).d i j ≫ ·) (e j).symm).trans (Category.assoc _ _ _).symm

theorem sieve_isPushout {W P Q R : CoverSieve Z} (hWP : ∀ p σ, W.mem p σ → P.mem p σ)
    (hWQ : ∀ p σ, W.mem p σ → Q.mem p σ) (hPR : ∀ p σ, P.mem p σ → R.mem p σ)
    (hQR : ∀ p σ, Q.mem p σ → R.mem p σ)
    (hinf : ∀ p σ, P.mem p σ → Q.mem p σ → W.mem p σ)
    (hsup : ∀ p σ, R.mem p σ → P.mem p σ ∨ Q.mem p σ) (p : ℕ) :
    IsPushout (sieveLE f hWP p) (sieveLE f hWQ p) (sieveLE f hPR p) (sieveLE f hQR p) := by
  classical
  have w : sieveLE f hWP p ≫ sieveLE f hPR p = sieveLE f hWQ p ≫ sieveLE f hQR p := by
    refine Sigma.hom_ext _ _ fun σ => ?_
    rw [← Category.assoc, ← Category.assoc, sieveInclusion_LE, sieveInclusion_LE,
      sieveInclusion_LE, sieveInclusion_LE]
  have compat (c : PushoutCocone (sieveLE f hWP p) (sieveLE f hWQ p))
      (σ : C(Simplex p, Z)) (h₁ : P.mem p σ) (h₂ : Q.mem p σ) :
      sieveInclusion f P ⟨σ, h₁⟩ ≫ c.inl = sieveInclusion f Q ⟨σ, h₂⟩ ≫ c.inr := by
    have e := congrArg (sieveInclusion f W ⟨σ, hinf p σ h₁ h₂⟩ ≫ ·) c.condition
    simp only [← Category.assoc, sieveInclusion_LE] at e
    exact e
  let desc (c : PushoutCocone (sieveLE f hWP p) (sieveLE f hWQ p)) : sieveObj f R p ⟶ c.pt :=
    Sigma.desc fun σ => if h : P.mem p σ.1 then sieveInclusion f P ⟨σ.1, h⟩ ≫ c.inl
      else sieveInclusion f Q ⟨σ.1, (hsup p σ.1 σ.2).resolve_left h⟩ ≫ c.inr
  have hd (c : PushoutCocone (sieveLE f hWP p) (sieveLE f hWQ p))
      (σ : {σ : C(Simplex p, Z) // R.mem p σ}) : sieveInclusion f R σ ≫ desc c =
        if h : P.mem p σ.1 then sieveInclusion f P ⟨σ.1, h⟩ ≫ c.inl
        else sieveInclusion f Q ⟨σ.1, (hsup p σ.1 σ.2).resolve_left h⟩ ≫ c.inr :=
    Sigma.ι_comp_desc _ _
  have hl (c : PushoutCocone (sieveLE f hWP p) (sieveLE f hWQ p)) :
      sieveLE f hPR p ≫ desc c = c.inl := by
    refine Sigma.hom_ext _ _ fun σ => ?_
    rw [← Category.assoc, sieveInclusion_LE, hd, dite_eq_left σ.2]
  have hr (c : PushoutCocone (sieveLE f hWP p) (sieveLE f hWQ p)) :
      sieveLE f hQR p ≫ desc c = c.inr := by
    refine Sigma.hom_ext _ _ fun σ => ?_
    rw [← Category.assoc, sieveInclusion_LE, hd]
    split
    · next h => exact compat c σ.1 h σ.2
    · rfl
  refine ⟨⟨w⟩, ⟨PushoutCocone.isColimitAux _ desc hl hr fun c m hm => ?_⟩⟩
  refine Sigma.hom_ext _ _ fun σ => ?_
  rw [hd]
  have h₁ : sieveLE f hPR p ≫ m = c.inl := hm WalkingSpan.left
  have h₂ : sieveLE f hQR p ≫ m = c.inr := hm WalkingSpan.right
  split
  · next h => rw [← h₁, ← Category.assoc, sieveInclusion_LE]
  · next h => rw [← h₂, ← Category.assoc, sieveInclusion_LE]

end Sieve

theorem shortExact_of_degreewise_isPushout {A : Type*} [Category A] [Abelian A]
    {W S T P : ChainComplex A ℕ} (a : W ⟶ S) (b : W ⟶ T) (c : S ⟶ P) (d : T ⟶ P)
    (w : a ≫ c = b ≫ d) (ha : ∀ p, Mono (a.f p))
    (h : ∀ p, IsPushout (a.f p) (b.f p) (c.f p) (d.f p)) :
    (ShortComplex.mk (biprod.lift a (-b)) (biprod.desc c d)
      (by rw [biprod.lift_desc, neg_comp, w, add_neg_cancel])).ShortExact := by
  have hP : IsPushout a b c d := by
    refine ⟨⟨w⟩, ⟨PushoutCocone.isColimitAux _ (fun s =>
      { f := fun p => (h p).desc (s.inl.f p) (s.inr.f p)
          (by rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, s.condition])
        comm' := fun i j _ => by
          refine (h i).hom_ext ?_ ?_
          · change c.f i ≫ (h i).desc _ _ _ ≫ s.pt.d i j = c.f i ≫ P.d i j ≫ (h j).desc _ _ _
            rw [(h i).inl_desc_assoc, c.comm_assoc, (h j).inl_desc, s.inl.comm]
          · change d.f i ≫ (h i).desc _ _ _ ≫ s.pt.d i j = d.f i ≫ P.d i j ≫ (h j).desc _ _ _
            rw [(h i).inr_desc_assoc, d.comm_assoc, (h j).inr_desc, s.inr.comm] })
      (fun s => by
        ext p
        exact (h p).inl_desc _ _ _)
      (fun s => by
        ext p
        exact (h p).inr_desc _ _ _)
      (fun s m hm => by
        ext p
        refine (h p).hom_ext ?_ ?_
        · have e : c ≫ m = s.inl := hm WalkingSpan.left
          exact (congrArg (fun k => k.f p) e).trans ((h p).inl_desc _ _ _).symm
        · have e : d ≫ m = s.inr := hm WalkingSpan.right
          exact (congrArg (fun k => k.f p) e).trans ((h p).inr_desc _ _ _).symm)⟩⟩
  have : Mono a := HomologicalComplex.mono_of_mono_f a ha
  have hm : Mono (biprod.lift a (-b)) := by
    have : Mono (biprod.lift a (-b) ≫ biprod.fst) := by
      rw [biprod.lift_fst]
      infer_instance
    exact mono_of_mono (biprod.lift a (-b)) biprod.fst
  exact
    { exact := hP.exact_shortComplex
      mono_f := hm
      epi_g := hP.epi_shortComplex_g }

theorem lowerCocones_isPushout {I D : Type*} [PartialOrder I] [Category* D] (F : I ⥤ D)
    {s t w z : ObjectProperty I} (hs : AdditiveAdjoint.lowerObjectProperty s) (ht : AdditiveAdjoint.lowerObjectProperty t)
    (hws : ∀ x, w x → s x) (hwt : ∀ x, w x → t x) (hsz : ∀ x, s x → z x) (htz : ∀ x, t x → z x)
    (hinf : ∀ x, s x → t x → w x) (hsup : ∀ x, z x → s x ∨ t x)
    (cw : Cocone (w.ι ⋙ F)) (cs : Cocone (s.ι ⋙ F)) (ct : Cocone (t.ι ⋙ F))
    (cz : Cocone (z.ι ⋙ F)) (hw : IsColimit cw) (hs' : IsColimit cs) (ht' : IsColimit ct)
    (hz : IsColimit cz) :
    IsPushout (hw.desc (AdditiveAdjoint.restrictLowerCocone F hws cs))
      (hw.desc (AdditiveAdjoint.restrictLowerCocone F hwt ct))
      (hs'.desc (AdditiveAdjoint.restrictLowerCocone F hsz cz))
      (ht'.desc (AdditiveAdjoint.restrictLowerCocone F htz cz)) := by
  classical
  have comm : hw.desc (AdditiveAdjoint.restrictLowerCocone F hws cs) ≫
        hs'.desc (AdditiveAdjoint.restrictLowerCocone F hsz cz) =
      hw.desc (AdditiveAdjoint.restrictLowerCocone F hwt ct) ≫
        ht'.desc (AdditiveAdjoint.restrictLowerCocone F htz cz) := by
    refine hw.hom_ext fun x => ?_
    rw [hw.fac_assoc, hw.fac_assoc]
    exact (hs'.fac (AdditiveAdjoint.restrictLowerCocone F hsz cz) ⟨x.obj, hws _ x.property⟩).trans
      (ht'.fac (AdditiveAdjoint.restrictLowerCocone F htz cz) ⟨x.obj, hwt _ x.property⟩).symm
  have compat (c : PushoutCocone (hw.desc (AdditiveAdjoint.restrictLowerCocone F hws cs))
        (hw.desc (AdditiveAdjoint.restrictLowerCocone F hwt ct)))
      (x : I) (h₁ : s x) (h₂ : t x) :
      cs.ι.app ⟨x, h₁⟩ ≫ c.inl = ct.ι.app ⟨x, h₂⟩ ≫ c.inr := by
    have e := congrArg (cw.ι.app ⟨x, hinf x h₁ h₂⟩ ≫ ·) c.condition
    simp only [hw.fac_assoc] at e
    exact e
  let leg (c : PushoutCocone (hw.desc (AdditiveAdjoint.restrictLowerCocone F hws cs))
      (hw.desc (AdditiveAdjoint.restrictLowerCocone F hwt ct))) (x : I) (h : s x ∨ t x) :
      F.obj x ⟶ c.pt :=
    if h₁ : s x then cs.ι.app ⟨x, h₁⟩ ≫ c.inl else ct.ι.app ⟨x, h.resolve_left h₁⟩ ≫ c.inr
  have leg_left (c) (x : I) (h : s x ∨ t x) (h₁ : s x) :
      leg c x h = cs.ι.app ⟨x, h₁⟩ ≫ c.inl := dite_eq_left h₁
  have leg_right (c) (x : I) (h : s x ∨ t x) (h₂ : t x) :
      leg c x h = ct.ι.app ⟨x, h₂⟩ ≫ c.inr := by
    by_cases h₁ : s x
    · rw [leg_left c x h h₁]
      exact compat c x h₁ h₂
    · exact dite_eq_right h₁
  let union (c : PushoutCocone (hw.desc (AdditiveAdjoint.restrictLowerCocone F hws cs))
      (hw.desc (AdditiveAdjoint.restrictLowerCocone F hwt ct))) : Cocone (z.ι ⋙ F) :=
    { pt := c.pt
      ι :=
        { app := fun x => leg c x.obj (hsup _ x.property)
          naturality := fun x y g => by
            change F.map g.hom ≫ leg c y.obj (hsup _ y.property) =
              leg c x.obj (hsup _ x.property) ≫ 𝟙 _
            rw [Category.comp_id]
            rcases hsup _ y.property with hy | hy
            · have hx : s x.obj := hs (leOfHom g.hom) hy
              rw [leg_left c _ (Or.inl hy) hy, leg_left c _ (Or.inl hx) hx, ← Category.assoc]
              refine congrArg (· ≫ c.inl) ?_
              exact (cs.ι.naturality (X := ⟨x.obj, hx⟩) (Y := ⟨y.obj, hy⟩)
                (ObjectProperty.homMk g.hom)).trans (Category.comp_id _)
            · have hx : t x.obj := ht (leOfHom g.hom) hy
              rw [leg_right c _ (Or.inr hy) hy, leg_right c _ (Or.inr hx) hx, ← Category.assoc]
              refine congrArg (· ≫ c.inr) ?_
              exact (ct.ι.naturality (X := ⟨x.obj, hx⟩) (Y := ⟨y.obj, hy⟩)
                (ObjectProperty.homMk g.hom)).trans (Category.comp_id _) } }
  have hl (c : PushoutCocone (hw.desc (AdditiveAdjoint.restrictLowerCocone F hws cs))
      (hw.desc (AdditiveAdjoint.restrictLowerCocone F hwt ct))) :
      hs'.desc (AdditiveAdjoint.restrictLowerCocone F hsz cz) ≫ hz.desc (union c) = c.inl := by
    refine hs'.hom_ext fun x => ?_
    rw [hs'.fac_assoc]
    exact (hz.fac (union c) ⟨x.obj, hsz _ x.property⟩).trans (leg_left c _ (Or.inl x.property) x.property)
  have hr (c : PushoutCocone (hw.desc (AdditiveAdjoint.restrictLowerCocone F hws cs))
      (hw.desc (AdditiveAdjoint.restrictLowerCocone F hwt ct))) :
      ht'.desc (AdditiveAdjoint.restrictLowerCocone F htz cz) ≫ hz.desc (union c) = c.inr := by
    refine ht'.hom_ext fun x => ?_
    rw [ht'.fac_assoc]
    exact (hz.fac (union c) ⟨x.obj, htz _ x.property⟩).trans (leg_right c _ (Or.inr x.property) x.property)
  refine ⟨⟨comm⟩, ⟨PushoutCocone.isColimitAux _ (fun c => hz.desc (union c)) hl hr
    fun c m hm => hz.hom_ext fun x => ?_⟩⟩
  refine Eq.trans ?_ (hz.fac (union c) x).symm
  change cz.ι.app x ≫ m = leg c x.obj (hsup _ x.property)
  rcases hsup _ x.property with h | h
  · rw [leg_left c _ (Or.inl h) h]
    have e : hs'.desc (AdditiveAdjoint.restrictLowerCocone F hsz cz) ≫ m = c.inl :=
      hm WalkingSpan.left
    rw [← e, hs'.fac_assoc]
  · rw [leg_right c _ (Or.inr h) h]
    have e : ht'.desc (AdditiveAdjoint.restrictLowerCocone F htz cz) ≫ m = c.inr :=
      hm WalkingSpan.right
    rw [← e, ht'.fac_assoc]

def naturalModuleMap {K L : ChainComplex (Karoubi (PathMatrix Y)) ℤ} (g : K ⟶ L) :
    naturalModule K ⟶ naturalModule L where
  f p := (pathYoneda Y).map (g.f p)
  comm' i j hij := by
    obtain rfl : j+1 = i := hij
    have hd : ∀ M : ChainComplex (Karoubi (PathMatrix Y)) ℤ,
        (naturalModule M).d (j+1) j = (pathYoneda Y).map (M.d ((j+1 : ℕ) : ℤ) j) := fun M =>
      ChainComplex.of_d (fun n : ℕ => (pathYoneda Y).obj (M.X n))
        (fun n : ℕ => (pathYoneda Y).map (M.d ((n+1 : ℕ) : ℤ) n)) j
    rw [hd, hd]
    exact ((pathYoneda Y).map_comp _ _).symm.trans
      ((congrArg (pathYoneda Y).map (g.comm _ _)).trans ((pathYoneda Y).map_comp _ _))

section Faces

variable {I : Type*} [PartialOrder I] [Fintype I] (A : I → Set Z) (hA : Monotone A)
  (hinter : ∀ x y : I, ∀ p (σ : C(Simplex p, Z)), Set.range σ ⊆ A x → Set.range σ ⊆ A y →
    ∃ z, z ≤ x ∧ z ≤ y ∧ Set.range σ ⊆ A z)

def faceSieve (s : LowerSet I) : CoverSieve Z where
  mem _ σ := ∃ x ∈ s, Set.range σ ⊆ A x
  closed θ _ σ := fun ⟨x, hx, h⟩ => ⟨x, hx, (Set.range_comp_subset_range (simplexMap θ) σ).trans h⟩

omit [Fintype I] in
theorem faceSieve_mono {s t : LowerSet I} (h : s ≤ t) (p : ℕ) (σ : C(Simplex p, Z))
    (hσ : (faceSieve A s).mem p σ) : (faceSieve A t).mem p σ :=
  let ⟨x, hx, h'⟩ := hσ
  ⟨x, h hx, h'⟩

variable (K : I ⥤ ChainComplex (Karoubi (PathMatrix Y)) ℤ)
  (latch : ∀ x, AdditiveAdjoint.LowerLatchingSplit K x)
  (v : ∀ (x : I) (p : ℕ) (σ : C(Simplex p, Z)), Set.range σ ⊆ A x →
    (pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ (K.obj x).X p))
  (v_natural : ∀ (x y : I) (h : x ≤ y) (p : ℕ) (σ : C(Simplex p, Z)) (hσ : Set.range σ ⊆ A x),
    v y p σ (hσ.trans (hA h)) = v x p σ hσ ≫ (K.map (homOfLE h)).f p)
  (v_boundary : ∀ (x : I) (p : ℕ) (σ : C(Simplex (p+1), Z)) (hσ : Set.range σ ⊆ A x),
    v x (p+1) σ hσ ≫ (K.obj x).d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫
            v x p (σ.comp (facet i)) ((Set.range_comp_subset_range (facet i) σ).trans hσ)))

def faceVertex (s : LowerSet I) (p : ℕ) (σ : C(Simplex p, Z)) (hσ : (faceSieve A s).mem p σ) :
    pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶ (lowerColimit K latch s).X p :=
  v (Classical.choose hσ) p σ (Classical.choose_spec hσ).2 ≫
    (lowerLeg K latch s (Classical.choose hσ)).f p

include hinter v_natural in
theorem faceVertex_eq (s : LowerSet I) (p : ℕ) (σ : C(Simplex p, Z))
    (hσ : (faceSieve A s).mem p σ) (x : I) (hx : x ∈ s) (h : Set.range σ ⊆ A x) :
    faceVertex f A K latch v s p σ hσ = v x p σ h ≫ (lowerLeg K latch s x).f p := by
  have down : ∀ (y z : I) (hz : z ≤ y) (hy : y ∈ s) (h' : Set.range σ ⊆ A z),
      v y p σ (h'.trans (hA hz)) ≫ (lowerLeg K latch s y).f p =
        v z p σ h' ≫ (lowerLeg K latch s z).f p := fun y z hz hy h' => by
    rw [v_natural z y hz p σ h', Category.assoc, ← HomologicalComplex.comp_f,
      lowerLeg_map K latch (homOfLE hz) hy]
  obtain ⟨hy, h'⟩ := Classical.choose_spec hσ
  obtain ⟨z, hzy, hzx, hz⟩ := hinter _ x p σ h' h
  exact (down _ z hzy hy hz).trans (down x z hzx hx hz).symm

include hA hinter v_natural v_boundary in
theorem faceVertex_boundary (s : LowerSet I) (p : ℕ) (σ : C(Simplex (p+1), Z))
    (hσ : (faceSieve A s).mem (p+1) σ) :
    faceVertex f A K latch v s (p+1) σ hσ ≫ (lowerColimit K latch s).d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫
            faceVertex f A K latch v s p (σ.comp (facet i))
              ((faceSieve A s).closed i.succAbove (Fin.strictMono_succAbove i).monotone σ hσ)) := by
  obtain ⟨x, hx, h⟩ := hσ
  have hf : ∀ i : Fin (p+2), Set.range (σ.comp (facet i)) ⊆ A x := fun i =>
    (Set.range_comp_subset_range (facet i) σ).trans h
  have e₁ := faceVertex_eq f A hA hinter K latch v v_natural s (p+1) σ ⟨x, hx, h⟩ x hx h
  refine (congrArg (· ≫ (lowerColimit K latch s).d ((p+1 : ℕ) : ℤ) p) e₁).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (v x (p+1) σ h ≫ ·)
    ((lowerLeg K latch s x).comm _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (lowerLeg K latch s x).f p)
    (v_boundary x p σ h)).trans ?_)
  refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (Preadditive.zsmul_comp _ _ _).trans (congrArg (fun w => (-1 : ℤ)^i.val • w) ?_)
  refine (Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp
    (pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
      (facet i (FunctionSimplex.stdSimplex.vertex 0))))) ?_)
  exact (faceVertex_eq f A hA hinter K latch v v_natural s p (σ.comp (facet i)) _ x hx (hf i)).symm

include hA hinter v_natural v_boundary in
def faceComparisonMap (s : LowerSet I) :
    sieveChains f (faceSieve A s) ⟶ naturalModule (lowerColimit K latch s) where
  f p := Sigma.desc fun σ => (pathYoneda Y).map (faceVertex f A K latch v s p σ.1 σ.2)
  comm' i j hij := by
    obtain rfl : j+1 = i := hij
    have hd : (naturalModule (lowerColimit K latch s)).d (j+1) j =
        (pathYoneda Y).map ((lowerColimit K latch s).d ((j+1 : ℕ) : ℤ) j) :=
      ChainComplex.of_d (fun n : ℕ => (pathYoneda Y).obj ((lowerColimit K latch s).X n))
        (fun n : ℕ => (pathYoneda Y).map ((lowerColimit K latch s).d ((n+1 : ℕ) : ℤ) n)) j
    have hsd : (sieveChains f (faceSieve A s)).d (j+1) j =
        ∑ i : Fin (j+2), (-1 : ℤ)^i.val •
          sieveMap f (faceSieve A s) i.succAbove (Fin.strictMono_succAbove i).monotone :=
      AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq (sieveSimplicial f (faceSieve A s)) j
    rw [hd, hsd]
    refine Sigma.hom_ext _ _ fun σ => ?_
    have h₁ : sieveInclusion f (faceSieve A s) σ ≫
        (Sigma.desc fun σ : {σ : C(Simplex (j+1), Z) // (faceSieve A s).mem (j+1) σ} =>
          (pathYoneda Y).map (faceVertex f A K latch v s (j+1) σ.1 σ.2)) =
          (pathYoneda Y).map (faceVertex f A K latch v s (j+1) σ.1 σ.2) := Sigma.ι_comp_desc _ _
    refine (congrArg (· ≫ (pathYoneda Y).map ((lowerColimit K latch s).d ((j+1 : ℕ) : ℤ) j)) h₁).trans ?_
    refine ((pathYoneda Y).map_comp _ _).symm.trans ((congrArg (pathYoneda Y).map
      (faceVertex_boundary f A hA hinter K latch v v_natural v_boundary s j σ.1 σ.2)).trans ?_)
    refine ((pathYoneda Y).map_sum _ _).trans ?_
    refine Eq.trans ?_ (congrArg (sieveInclusion f (faceSieve A s) σ ≫ ·)
      (Preadditive.sum_comp _ _ _)).symm
    refine Eq.trans ?_ (Preadditive.comp_sum _ _ _).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (pathYoneda Y).map_zsmul.trans ?_
    refine Eq.trans ?_ (congrArg (sieveInclusion f (faceSieve A s) σ ≫ ·)
      (Preadditive.zsmul_comp _ _ _)).symm
    refine Eq.trans ?_ (Preadditive.comp_zsmul _ _ _).symm
    refine congrArg (fun w => (-1 : ℤ)^i.val • w) (((pathYoneda Y).map_comp _ _).trans ?_)
    have h₂ : sieveInclusion f (faceSieve A s) σ ≫
        sieveMap f (faceSieve A s) i.succAbove (Fin.strictMono_succAbove i).monotone =
          (pathYoneda Y).map (coverEdge f σ.1 i.succAbove) ≫
            sieveInclusion f (faceSieve A s) ⟨σ.1.comp (simplexMap i.succAbove),
              (faceSieve A s).closed i.succAbove (Fin.strictMono_succAbove i).monotone σ.1 σ.2⟩ :=
      Sigma.ι_comp_desc _ _
    have h₃ : sieveInclusion f (faceSieve A s) ⟨σ.1.comp (simplexMap i.succAbove),
        (faceSieve A s).closed i.succAbove (Fin.strictMono_succAbove i).monotone σ.1 σ.2⟩ ≫
          (Sigma.desc fun τ : {τ : C(Simplex j, Z) // (faceSieve A s).mem j τ} =>
            (pathYoneda Y).map (faceVertex f A K latch v s j τ.1 τ.2)) =
        (pathYoneda Y).map (faceVertex f A K latch v s j (σ.1.comp (facet i))
          ((faceSieve A s).closed i.succAbove (Fin.strictMono_succAbove i).monotone σ.1 σ.2)) :=
      Sigma.ι_comp_desc _ _
    refine Eq.symm ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ (Sigma.desc fun τ : {τ : C(Simplex j, Z) // (faceSieve A s).mem j τ} =>
      (pathYoneda Y).map (faceVertex f A K latch v s j τ.1 τ.2))) h₂).trans
        ((Category.assoc _ _ _).trans ?_)
    exact congrArg ((pathYoneda Y).map (coverEdge f σ.1 i.succAbove) ≫ ·) h₃

theorem faceComparisonMap_natural {s t : LowerSet I} (h : s ≤ t) :
    sieveChainsLE f (faceSieve_mono A h) ≫
        faceComparisonMap f A hA hinter K latch v v_natural v_boundary t =
      faceComparisonMap f A hA hinter K latch v v_natural v_boundary s ≫
        naturalModuleMap (lowerInclusion K latch h) := by
  refine HomologicalComplex.hom_ext _ _ fun p => Sigma.hom_ext _ _ fun σ => ?_
  obtain ⟨x, hx, hσ⟩ := σ.2
  have h₁ : ∀ (u : LowerSet I) (τ : {τ : C(Simplex p, Z) // (faceSieve A u).mem p τ}),
      sieveInclusion f (faceSieve A u) τ ≫
        (faceComparisonMap f A hA hinter K latch v v_natural v_boundary u).f p =
          (pathYoneda Y).map (faceVertex f A K latch v u p τ.1 τ.2) := fun u τ =>
    Sigma.ι_comp_desc _ _
  change sieveInclusion f (faceSieve A s) σ ≫ sieveLE f (faceSieve_mono A h) p ≫
      (faceComparisonMap f A hA hinter K latch v v_natural v_boundary t).f p =
    sieveInclusion f (faceSieve A s) σ ≫
      (faceComparisonMap f A hA hinter K latch v v_natural v_boundary s).f p ≫
        (pathYoneda Y).map ((lowerInclusion K latch h).f p)
  refine (Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ (faceComparisonMap f A hA hinter K latch v v_natural v_boundary t).f p)
    (sieveInclusion_LE f (faceSieve_mono A h) σ)).trans ((h₁ t _).trans ?_))
  refine Eq.trans ?_ ((congrArg (· ≫ (pathYoneda Y).map ((lowerInclusion K latch h).f p))
    (h₁ s σ)).symm.trans (Category.assoc _ _ _))
  refine Eq.trans (congrArg (pathYoneda Y).map ?_) ((pathYoneda Y).map_comp _ _)
  have e₁ := faceVertex_eq f A hA hinter K latch v v_natural t p σ.1
    (faceSieve_mono A h p σ.1 σ.2) x (h hx) hσ
  have e₂ := faceVertex_eq f A hA hinter K latch v v_natural s p σ.1 σ.2 x hx hσ
  refine e₁.trans (Eq.trans ?_
    (congrArg (· ≫ (lowerInclusion K latch h).f p) e₂).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (v x p σ.1 hσ ≫ ·)
    ((congrArg (fun k => k.f p) (lowerLeg_inclusion K latch h hx)).symm.trans
      (HomologicalComplex.comp_f _ _ _))

include hA hinter v_natural v_boundary in
theorem quasiIso_faceComparisonMap
    (base : ∀ x : I, QuasiIso (faceComparisonMap f A hA hinter K latch v v_natural v_boundary
      (LowerSet.Iic x))) (s : LowerSet I) :
    QuasiIso (faceComparisonMap f A hA hinter K latch v v_natural v_boundary s) := by
  classical
  generalize hn : (Set.toFinite (s : Set I)).toFinset.card = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
  by_cases hs : (s : Set I).Nonempty
  swap
  · have hempty : ∀ x, x ∉ s := fun x hx => hs ⟨x, hx⟩
    have hC : ∀ p, IsZero ((sieveChains f (faceSieve A s)).X p) := fun p => by
      refine (IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun σ => ?_)
      obtain ⟨x, hx, _⟩ := σ.2
      exact absurd hx (hempty x)
    have hB : ∀ p, IsZero ((naturalModule (lowerColimit K latch s)).X p) := fun p => by
      refine (pathYoneda Y).map_isZero ((IsZero.iff_id_eq_zero _).mpr ?_)
      have hcol := AdditiveAdjoint.mappedLowerCocone_isColimit K (𝟭 _) latch
        (fun _ _ h hy => s.lower h hy) (lowerSetCocone K latch s)
        (lowerSetCocone_isColimit K latch s) (p : ℤ)
      exact hcol.hom_ext fun x => absurd x.property (hempty x.obj)
    have : ∀ p, IsIso ((faceComparisonMap f A hA hinter K latch v v_natural v_boundary s).f p) :=
      fun p => ⟨0, (hC p).eq_of_src _ _, (hB p).eq_of_src _ _⟩
    have := HomologicalComplex.Hom.isIso_of_components
      (faceComparisonMap f A hA hinter K latch v v_natural v_boundary s)
    infer_instance
  obtain ⟨x, hx⟩ := (Set.toFinite (s : Set I)).exists_maximal hs
  let s' : LowerSet I := ⟨(s : Set I) \ {x}, fun a b hba ha =>
    ⟨s.lower hba ha.1, fun hb => ha.2 (le_antisymm (hx.2 ha.1 (hb ▸ hba)) (hb ▸ hba) ▸ rfl)⟩⟩
  let t : LowerSet I := LowerSet.Iic x
  have hs's : s' ≤ s := fun a ha => ha.1
  have hts : t ≤ s := fun a ha => s.lower ha hx.1
  have hsup : s = s' ⊔ t := by
    refine le_antisymm (fun a ha => ?_) (sup_le hs's hts)
    by_cases h : a = x
    · exact LowerSet.mem_sup_iff.2 (Or.inr (h ▸ le_rfl))
    · exact LowerSet.mem_sup_iff.2 (Or.inl ⟨ha, h⟩)
  have hlt : ∀ u : LowerSet I, u ≤ s → x ∉ u →
      (Set.toFinite (u : Set I)).toFinset.card < n := fun u hu hxu => by
    rw [← hn]
    refine Finset.card_lt_card ⟨fun a ha => ?_, fun h => hxu ?_⟩
    · rw [Set.Finite.mem_toFinset] at ha ⊢
      exact hu ha
    · have := h ((Set.toFinite (s : Set I)).mem_toFinset.2 hx.1)
      rwa [Set.Finite.mem_toFinset] at this
  have hx' : x ∉ s' := fun h => h.2 rfl
  have q₁ := ih _ (hlt s' hs's hx') s' rfl
  have q₀ := ih _ (hlt (s' ⊓ t) (inf_le_left.trans hs's) (fun h => hx' h.1)) (s' ⊓ t) rfl
  have q₂ := base x
  have hws : s' ⊓ t ≤ s' := inf_le_left
  have hwt : s' ⊓ t ≤ t := inf_le_right
  have pC : ∀ p, IsPushout (sieveLE f (faceSieve_mono A hws) p)
      (sieveLE f (faceSieve_mono A hwt) p) (sieveLE f (faceSieve_mono A hs's) p)
      (sieveLE f (faceSieve_mono A hts) p) := fun p =>
    sieve_isPushout f _ _ _ _ (fun q σ h₁ h₂ => by
      obtain ⟨a, ha, h₁⟩ := h₁
      obtain ⟨b, hb, h₂⟩ := h₂
      obtain ⟨c, hca, hcb, hc⟩ := hinter a b q σ h₁ h₂
      exact ⟨c, ⟨s'.lower hca ha, t.lower hcb hb⟩, hc⟩) (fun q σ h => by
      obtain ⟨a, ha, h⟩ := h
      rw [hsup] at ha
      rcases LowerSet.mem_sup_iff.1 ha with ha | ha
      · exact Or.inl ⟨a, ha, h⟩
      · exact Or.inr ⟨a, ha, h⟩) p
  have pB : ∀ p : ℕ, IsPushout ((naturalModuleMap (lowerInclusion K latch hws)).f p)
      ((naturalModuleMap (lowerInclusion K latch hwt)).f p)
      ((naturalModuleMap (lowerInclusion K latch hs's)).f p)
      ((naturalModuleMap (lowerInclusion K latch hts)).f p) := fun p => by
    let G := AdditiveAdjoint.mappedLowerFunctor K (pathYoneda Y) (p : ℤ)
    have col : ∀ u : LowerSet I, IsColimit (AdditiveAdjoint.mappedLowerCocone K (pathYoneda Y)
        (p : ℤ) (lowerSetCocone K latch u)) := fun u =>
      AdditiveAdjoint.mappedLowerCocone_isColimit K (pathYoneda Y) latch
        (fun _ _ h hy => u.lower h hy) _ (lowerSetCocone_isColimit K latch u) (p : ℤ)
    have leg : ∀ {u u' : LowerSet I} (h : u ≤ u'),
        (col u).desc (AdditiveAdjoint.restrictLowerCocone G (fun _ hx => h hx)
          (AdditiveAdjoint.mappedLowerCocone K (pathYoneda Y) (p : ℤ) (lowerSetCocone K latch u'))) =
            (pathYoneda Y).map ((lowerInclusion K latch h).f p) := fun {u u'} h => by
      refine (col u).hom_ext fun a => ?_
      rw [(col u).fac]
      change (pathYoneda Y).map (((lowerSetCocone K latch u').ι.app ⟨a.obj, h a.property⟩).f p) =
        (pathYoneda Y).map (((lowerSetCocone K latch u).ι.app a).f p) ≫
          (pathYoneda Y).map ((lowerInclusion K latch h).f p)
      rw [← CategoryTheory.Functor.map_comp, ← HomologicalComplex.comp_f]
      have e : (lowerSetCocone K latch u).ι.app a ≫ lowerInclusion K latch h =
          (lowerSetCocone K latch u').ι.app ⟨a.obj, h a.property⟩ :=
        (lowerSetCocone_isColimit K latch u).fac _ a
      rw [e]
    have h := lowerCocones_isPushout G (s := fun a => a ∈ s') (t := fun a => a ∈ t)
      (w := fun a => a ∈ s' ⊓ t) (z := fun a => a ∈ s)
      (fun _ _ h hy => s'.lower h hy) (fun _ _ h hy => t.lower h hy)
      (fun _ h => hws h) (fun _ h => hwt h) (fun _ h => hs's h) (fun _ h => hts h)
      (fun _ h₁ h₂ => ⟨h₁, h₂⟩)
      (fun a ha => by
        rw [hsup] at ha
        exact LowerSet.mem_sup_iff.1 ha)
      _ _ _ _ (col (s' ⊓ t)) (col s') (col t) (col s)
    rw [leg hws, leg hwt, leg hs's, leg hts] at h
    exact h
  have monoC : ∀ p, Mono ((sieveChainsLE f (faceSieve_mono A hws)).f p) := fun p => by
    have : Mono (sieveLE f (faceSieve_mono A hws) p ≫ sieveToCover f (faceSieve A s') p) := by
      rw [sieveLE_toCover]
      infer_instance
    exact mono_of_mono (sieveLE f (faceSieve_mono A hws) p) (sieveToCover f (faceSieve A s') p)
  have monoB : ∀ p : ℕ, Mono ((naturalModuleMap (lowerInclusion K latch hws)).f p) := fun p => by
    have := lowerInclusion_split K latch hws (p : ℤ)
    exact inferInstanceAs (Mono ((pathYoneda Y).map ((lowerInclusion K latch hws).f p)))
  have eC : sieveChainsLE f (faceSieve_mono A hws) ≫ sieveChainsLE f (faceSieve_mono A hs's) =
      sieveChainsLE f (faceSieve_mono A hwt) ≫ sieveChainsLE f (faceSieve_mono A hts) :=
    HomologicalComplex.hom_ext _ _ fun p => (pC p).w
  have eB : naturalModuleMap (lowerInclusion K latch hws) ≫
        naturalModuleMap (lowerInclusion K latch hs's) =
      naturalModuleMap (lowerInclusion K latch hwt) ≫
        naturalModuleMap (lowerInclusion K latch hts) :=
    HomologicalComplex.hom_ext _ _ fun p => (pB p).w
  have S₁ := shortExact_of_degreewise_isPushout _ _ _ _ eC monoC pC
  have S₂ := shortExact_of_degreewise_isPushout _ _ _ _ eB monoB pB
  let φ₀ := faceComparisonMap f A hA hinter K latch v v_natural v_boundary (s' ⊓ t)
  let φ₁ := faceComparisonMap f A hA hinter K latch v v_natural v_boundary s'
  let φ₂ := faceComparisonMap f A hA hinter K latch v v_natural v_boundary t
  let φ₃ := faceComparisonMap f A hA hinter K latch v v_natural v_boundary s
  have q₁₂ : QuasiIso (biprod.map φ₁ φ₂) := by
    refine (quasiIso_iff _).mpr fun i => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
    have h₁ : IsIso ((homologyFunctor (PathModule Y) (ComplexShape.down ℕ) i).map φ₁) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance
    have h₂ : IsIso ((homologyFunctor (PathModule Y) (ComplexShape.down ℕ) i).map φ₂) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).mp inferInstance
    let H := homologyFunctor (PathModule Y) (ComplexShape.down ℕ) i
    have : PreservesFiniteBiproducts H := Functor.preservesFiniteBiproductsOfAdditive H
    have : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBiproducts H
    have e : H.map (biprod.map φ₁ φ₂) =
        (H.mapBiprod _ _).hom ≫ biprod.map (H.map φ₁) (H.map φ₂) ≫ (H.mapBiprod _ _).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      refine biprod.hom_ext _ _ ?_ ?_
      · simp only [Functor.mapBiprod_hom, Category.assoc, biprod.lift_fst, biprod.map_fst,
          biprod.lift_fst_assoc, ← H.map_comp]
      · simp only [Functor.mapBiprod_hom, Category.assoc, biprod.lift_snd, biprod.map_snd,
          biprod.lift_snd_assoc, ← H.map_comp]
    change IsIso (H.map (biprod.map φ₁ φ₂))
    rw [e]
    have : IsIso (biprod.map (H.map φ₁) (H.map φ₂)) :=
      (biprod.mapIso (asIso (H.map φ₁)) (asIso (H.map φ₂))).isIso_hom
    infer_instance
  let Φ : ShortComplex.mk (biprod.lift (sieveChainsLE f (faceSieve_mono A hws))
        (-sieveChainsLE f (faceSieve_mono A hwt)))
        (biprod.desc (sieveChainsLE f (faceSieve_mono A hs's))
          (sieveChainsLE f (faceSieve_mono A hts)))
        (by rw [biprod.lift_desc, neg_comp, eC, add_neg_cancel]) ⟶
      ShortComplex.mk (biprod.lift (naturalModuleMap (lowerInclusion K latch hws))
        (-naturalModuleMap (lowerInclusion K latch hwt)))
        (biprod.desc (naturalModuleMap (lowerInclusion K latch hs's))
          (naturalModuleMap (lowerInclusion K latch hts)))
        (by rw [biprod.lift_desc, neg_comp, eB, add_neg_cancel]) :=
    { τ₁ := φ₀
      τ₂ := biprod.map φ₁ φ₂
      τ₃ := φ₃
      comm₁₂ := by
        have n₁ := faceComparisonMap_natural f A hA hinter K latch v v_natural v_boundary hws
        have n₂ := faceComparisonMap_natural f A hA hinter K latch v v_natural v_boundary hwt
        refine biprod.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, biprod.map_fst, biprod.lift_fst, biprod.lift_fst_assoc]
          exact n₁.symm
        · simp only [Category.assoc, biprod.map_snd, biprod.lift_snd, biprod.lift_snd_assoc,
            neg_comp, comp_neg]
          exact congrArg Neg.neg n₂.symm
      comm₂₃ := by
        have n₁ := faceComparisonMap_natural f A hA hinter K latch v v_natural v_boundary hs's
        have n₂ := faceComparisonMap_natural f A hA hinter K latch v v_natural v_boundary hts
        refine biprod.hom_ext' _ _ ?_ ?_
        · simp only [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
          exact n₁.symm
        · simp only [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
          exact n₂.symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ Φ S₁ S₂ q₀ q₁₂

include hA hinter v_natural v_boundary in
theorem quasiIso_faceComparisonMap_principal (x : I) {W : Type} [TopologicalSpace W]
    (ι : C(W, Z)) (hι : Topology.IsEmbedding ι) (hr : Set.range ι = A x)
    (hK : IsZero ((K.obj x).X (-1)))
    (model : IsCoverModel (f.comp ι) (K.obj x) fun p σ => v x p (ι.comp σ)
      (hr ▸ Set.range_comp_subset_range σ ι)) :
    QuasiIso (faceComparisonMap f A hA hinter K latch v v_natural v_boundary (LowerSet.Iic x)) := by
  let w : ∀ (p : ℕ) (σ : C(Simplex p, W)),
      pathObj (f (ι (σ (FunctionSimplex.stdSimplex.vertex 0)))) ⟶ (K.obj x).X p :=
    fun p σ => v x p (ι.comp σ) (hr ▸ Set.range_comp_subset_range σ ι)
  have hw : ∀ (p : ℕ) (σ : C(Simplex (p+1), W)), w (p+1) σ ≫ (K.obj x).d (p+1 : ℕ) p =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
        (pathHom (singularEdge (f.comp ι) σ (FunctionSimplex.stdSimplex.vertex 0)
          (facet i (FunctionSimplex.stdSimplex.vertex 0))) ≫ w p (σ.comp (facet i))) :=
    fun p σ => v_boundary x p (ι.comp σ) (hr ▸ Set.range_comp_subset_range σ ι)
  let S := faceSieve A (LowerSet.Iic x)
  have mem : ∀ (p : ℕ) (σ : C(Simplex p, W)), S.mem p (ι.comp σ) := fun p σ =>
    ⟨x, le_rfl, hr ▸ Set.range_comp_subset_range σ ι⟩
  let g : ∀ p, coverObj (f.comp ι) p ⟶ sieveObj f S p := fun p =>
    Sigma.desc fun σ => sieveInclusion f S ⟨ι.comp σ, mem p σ⟩
  have hg : ∀ p (σ : C(Simplex p, W)), coverInclusion (f.comp ι) σ ≫ g p =
      sieveInclusion f S ⟨ι.comp σ, mem p σ⟩ := fun p σ => Sigma.ι_comp_desc _ _
  have gmap : ∀ {p r : ℕ} (θ : Fin (p+1) → Fin (r+1)) (hθ : Monotone θ),
      g r ≫ sieveMap f S θ hθ = coverMap (f.comp ι) θ ≫ g p := fun {p r} θ hθ => by
    refine Sigma.hom_ext _ _ fun σ => ?_
    have h₁ : sieveInclusion f S ⟨ι.comp σ, mem r σ⟩ ≫ sieveMap f S θ hθ =
        (pathYoneda Y).map (coverEdge f (ι.comp σ) θ) ≫ sieveInclusion f S
          ⟨(ι.comp σ).comp (simplexMap θ), S.closed θ hθ _ (mem r σ)⟩ := Sigma.ι_comp_desc _ _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sieveMap f S θ hθ) (hg r σ)).trans
      (h₁.trans (Eq.symm ?_)))
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g p) (coverInclusion_map (f.comp ι) θ σ)).trans
        ((Category.assoc _ _ _).trans ?_))
    exact congrArg ((pathYoneda Y).map (coverEdge (f.comp ι) σ θ) ≫ ·)
      (hg p (σ.comp (simplexMap θ)))
  have lift : ∀ (p : ℕ) (τ : {τ : C(Simplex p, Z) // S.mem p τ}),
      ∃ σ : C(Simplex p, W), ι.comp σ = τ.1 := by
    intro p τ
    have h : ∀ a, τ.1 a ∈ Set.range ι := fun a => by
      obtain ⟨y, hy, h⟩ := τ.2
      rw [hr]
      exact hA (LowerSet.mem_Iic_iff.1 hy) (h ⟨a, rfl⟩)
    choose σ hσ using h
    have hc : Continuous σ := by
      rw [hι.continuous_iff]
      exact (show ι ∘ σ = τ.1 from funext hσ) ▸ τ.1.continuous
    exact ⟨⟨σ, hc⟩, ContinuousMap.ext hσ⟩
  choose l hl using lift
  have linv : ∀ p (σ : C(Simplex p, W)), l p ⟨ι.comp σ, mem p σ⟩ = σ := fun p σ =>
    ContinuousMap.ext fun a => hι.injective (ContinuousMap.congr_fun (hl p _) a)
  have gi : ∀ p, IsIso (g p) := fun p => by
    have inv : ∀ τ : {τ : C(Simplex p, Z) // S.mem p τ},
        ∃ k : coverComponent f τ.1 ⟶ coverObj (f.comp ι) p, k ≫ g p = sieveInclusion f S τ ∧
          ∀ σ (_ : τ.1 = ι.comp σ), HEq k (coverInclusion (f.comp ι) σ) := by
      intro τ
      obtain ⟨σ, hσ⟩ : ∃ σ : C(Simplex p, W), τ = ⟨ι.comp σ, mem p σ⟩ :=
        ⟨l p τ, Subtype.ext (hl p τ).symm⟩
      subst hσ
      refine ⟨coverInclusion (f.comp ι) σ, hg p σ, fun σ' h => ?_⟩
      have e : σ = σ' := ContinuousMap.ext fun a => hι.injective (ContinuousMap.congr_fun h a)
      subst e
      rfl
    choose k hk hk' using inv
    refine ⟨Sigma.desc k, Sigma.hom_ext _ _ fun σ => ?_, Sigma.hom_ext _ _ fun τ => ?_⟩
    · have h₁ : sieveInclusion f S ⟨ι.comp σ, mem p σ⟩ ≫ Sigma.desc k = k ⟨ι.comp σ, mem p σ⟩ :=
        Sigma.ι_comp_desc _ _
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Sigma.desc k) (hg p σ)).trans
        (h₁.trans ?_))
      exact (eq_of_heq (hk' _ σ rfl)).trans (Category.comp_id _).symm
    · have h₁ : sieveInclusion f S τ ≫ Sigma.desc k = k τ := Sigma.ι_comp_desc _ _
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g p) h₁).trans ?_)
      exact (hk τ).trans (Category.comp_id _).symm
  let G : coverChains (f.comp ι) ⟶ sieveChains f S :=
    (AlgebraicTopology.alternatingFaceMapComplex (PathModule Y)).map
      ({ app := fun n => g n.unop.len
         naturality := fun _ _ θ =>
           (gmap θ.unop.toOrderHom θ.unop.toOrderHom.monotone).symm } :
        coverSimplicial (f.comp ι) ⟶ sieveSimplicial f S)
  have hG : ∀ p, IsIso (G.f p) := gi
  have : IsIso G := HomologicalComplex.Hom.isIso_of_components _
  have hleg : IsIso (lowerLeg K latch (LowerSet.Iic x) x) := lowerLeg_principal_isIso K latch x
  have hm : ∀ p : ℤ, IsIso ((lowerLeg K latch (LowerSet.Iic x) x).f p) := fun p => inferInstance
  have hn : IsIso (naturalModuleMap (lowerLeg K latch (LowerSet.Iic x) x)) := by
    have : ∀ p, IsIso ((naturalModuleMap (lowerLeg K latch (LowerSet.Iic x) x)).f p) := fun p => by
      have := hm (p : ℤ)
      exact inferInstanceAs (IsIso ((pathYoneda Y).map _))
    exact HomologicalComplex.Hom.isIso_of_components _
  have e : G ≫ faceComparisonMap f A hA hinter K latch v v_natural v_boundary (LowerSet.Iic x) =
      coverChainMap (f.comp ι) (K.obj x) w hw ≫
        naturalModuleMap (lowerLeg K latch (LowerSet.Iic x) x) := by
    refine HomologicalComplex.hom_ext _ _ fun p => Sigma.hom_ext _ _ fun σ => ?_
    have h₁ : sieveInclusion f S ⟨ι.comp σ, mem p σ⟩ ≫
        (faceComparisonMap f A hA hinter K latch v v_natural v_boundary (LowerSet.Iic x)).f p =
          (pathYoneda Y).map (faceVertex f A K latch v (LowerSet.Iic x) p (ι.comp σ) (mem p σ)) :=
      Sigma.ι_comp_desc _ _
    have h₂ : coverInclusion (f.comp ι) σ ≫ (coverChainMap (f.comp ι) (K.obj x) w hw).f p =
        (pathYoneda Y).map (w p σ) := Sigma.ι_comp_desc _ _
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ (faceComparisonMap f A hA hinter K latch v v_natural v_boundary (LowerSet.Iic x)).f p)
      (hg p σ)).trans (h₁.trans (Eq.symm ?_)))
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ (naturalModuleMap (lowerLeg K latch (LowerSet.Iic x) x)).f p) h₂).trans ?_)
    refine ((pathYoneda Y).map_comp _ _).symm.trans (congrArg (pathYoneda Y).map ?_)
    exact (faceVertex_eq f A hA hinter K latch v v_natural (LowerSet.Iic x) p (ι.comp σ) (mem p σ)
      x le_rfl (hr ▸ Set.range_comp_subset_range σ ι)).symm
  have q := quasiIso_coverChainMap (f.comp ι) (K.obj x) w hw hK model
  have : QuasiIso (G ≫ faceComparisonMap f A hA hinter K latch v v_natural v_boundary
      (LowerSet.Iic x)) := by
    rw [e]
    infer_instance
  exact quasiIso_of_comp_left G _

include hA hinter v_natural v_boundary in
theorem exists_vertex_extension
    (base : ∀ x : I, QuasiIso (faceComparisonMap f A hA hinter K latch v v_natural v_boundary
      (LowerSet.Iic x)))
    (hB : ∀ j : ℤ, j < 0 → IsZero ((lowerColimit K latch ⊤).X j))
    (D : ChainComplex (Karoubi (PathMatrix Y)) ℤ) (hD : ∀ j : ℤ, j < 0 → IsZero (D.X j))
    (e : HomotopyEquiv ((coverChains f).extend naturalChainEmbedding)
      (((pathYoneda Y).mapHomologicalComplex (ComplexShape.down ℤ)).obj D)) :
    ∃ (i : lowerColimit K latch ⊤ ⟶ D ⊞ homotopyCofiber (𝟙 (lowerColimit K latch ⊤)))
      (vt : ∀ (p : ℕ) (σ : C(Simplex p, Z)),
        pathObj (f (σ (FunctionSimplex.stdSimplex.vertex 0))) ⟶
          (D ⊞ homotopyCofiber (𝟙 (lowerColimit K latch ⊤))).X p),
      (∀ j, IsSplitMono (i.f j)) ∧
      (∀ (p : ℕ) (σ : C(Simplex (p+1), Z)),
        vt (p+1) σ ≫ (D ⊞ homotopyCofiber (𝟙 (lowerColimit K latch ⊤))).d (p+1 : ℕ) p =
          ∑ k : Fin (p+2), (-1 : ℤ)^k.val •
            (pathHom (singularEdge f σ (FunctionSimplex.stdSimplex.vertex 0)
              (facet k (FunctionSimplex.stdSimplex.vertex 0))) ≫ vt p (σ.comp (facet k)))) ∧
      IsCoverModel f (D ⊞ homotopyCofiber (𝟙 (lowerColimit K latch ⊤))) vt ∧
      ∀ (x : I) (p : ℕ) (σ : C(Simplex p, Z)) (h : Set.range σ ⊆ A x),
        vt p σ = v x p σ h ≫ (lowerLeg K latch ⊤ x ≫ i).f p := by
  let B := lowerColimit K latch ⊤
  let S := faceSieve A (⊤ : LowerSet I)
  let Φ := faceComparisonMap f A hA hinter K latch v v_natural v_boundary ⊤
  have _ : QuasiIso Φ :=
    quasiIso_faceComparisonMap f A hA hinter K latch v v_natural v_boundary base ⊤
  have proj : ∀ p, Projective ((sieveChains f S).X p) := fun p =>
    inferInstanceAs (Projective (∐ fun σ : {σ : C(Simplex p, Z) // S.mem p σ} =>
      coverComponent f σ.1))
  obtain ⟨v₀, hv₀⟩ := exists_extend_homotopyEquiv B hB (sieveChains f S) proj Φ
  let j := extendMap (sieveChainsToCover f S) naturalChainEmbedding
  have retr : ∀ q : ℤ, ∃ r : ((coverChains f).extend naturalChainEmbedding).X q ⟶
      ((sieveChains f S).extend naturalChainEmbedding).X q, j.f q ≫ r = 𝟙 _ := by
    intro q
    by_cases hq : q < 0
    · refine ⟨0, IsZero.eq_of_src ?_ _ _⟩
      exact (sieveChains f S).isZero_extend_X naturalChainEmbedding q fun n h => by
        rw [naturalChainEmbedding_apply] at h
        omega
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hq)
      have hn : naturalChainEmbedding.f n = (n : ℤ) := naturalChainEmbedding_apply n
      refine ⟨((coverChains f).extendXIso naturalChainEmbedding hn).hom ≫ coverToSieve f S n ≫
        ((sieveChains f S).extendXIso naturalChainEmbedding hn).inv, ?_⟩
      have h₁ : j.f n = ((sieveChains f S).extendXIso naturalChainEmbedding hn).hom ≫
          sieveToCover f S n ≫ ((coverChains f).extendXIso naturalChainEmbedding hn).inv :=
        extendMap_f _ _ hn
      rw [h₁, Category.assoc]
      erw [Category.assoc, Iso.inv_hom_id_assoc]
      exact (congrArg (CategoryStruct.comp _) ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun w => CategoryStruct.comp w
          ((sieveChains f S).extendXIso naturalChainEmbedding hn).inv)
          (sieveToCover_coverToSieve f S n)).trans (Category.id_comp _)))).trans
          (Iso.hom_inv_id _)
  choose r hr using retr
  obtain ⟨i, s, hs, u, hu⟩ := exists_model_extension (pathYoneda Y) j r hr v₀ e
  let D' := D ⊞ homotopyCofiber (𝟙 B)
  have hcone : ∀ q : ℤ, q < 0 → IsZero ((homotopyCofiber (𝟙 B)).X q) := fun q hq => by
    have h : (ComplexShape.down ℤ).Rel q (q-1) := by simp
    exact IsZero.of_iso ((biprod_isZero_iff _ _).mpr ⟨hB (q-1) (by omega), hB q hq⟩)
      (homotopyCofiber.XIsoBiprod (𝟙 B) q (q-1) h)
  have hD' : ∀ q : ℤ, q < 0 → IsZero (D'.X q) := fun q hq =>
    IsZero.of_iso ((biprod_isZero_iff _ _).mpr ⟨hD q hq, hcone q hq⟩)
      (HomologicalComplex.biprodXIso D (homotopyCofiber (𝟙 B)) q)
  let φ : coverChains f ⟶ naturalModule D' :=
    { f := fun n => ((coverChains f).extendXIso naturalChainEmbedding
        (naturalChainEmbedding_apply n)).inv ≫ u.hom.f n
      comm' := fun a b hab => by
        obtain rfl : b+1 = a := hab
        have hd : (naturalModule D').d (b+1) b = (pathYoneda Y).map (D'.d ((b+1 : ℕ) : ℤ) b) :=
          ChainComplex.of_d (fun n : ℕ => (pathYoneda Y).obj (D'.X n))
            (fun n : ℕ => (pathYoneda Y).map (D'.d ((n+1 : ℕ) : ℤ) n)) b
        have h₁ := u.hom.comm ((b+1 : ℕ) : ℤ) (b : ℤ)
        rw [(coverChains f).extend_d_eq naturalChainEmbedding
          (naturalChainEmbedding_apply (b+1)) (naturalChainEmbedding_apply b)] at h₁
        rw [hd]
        refine (Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp _) h₁).trans ?_)
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
        rfl }
  have hφ : u.hom = extendMap φ naturalChainEmbedding ≫ naturalModuleExtend D' hD' := by
    refine HomologicalComplex.hom_ext _ _ fun q => ?_
    by_cases hq : q < 0
    · exact IsZero.eq_of_src ((coverChains f).isZero_extend_X naturalChainEmbedding q fun n h => by
        rw [naturalChainEmbedding_apply] at h
        omega) _ _
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hq)
      have hn : naturalChainEmbedding.f n = (n : ℤ) := naturalChainEmbedding_apply n
      have h₁ : (extendMap φ naturalChainEmbedding).f n =
          ((coverChains f).extendXIso naturalChainEmbedding hn).hom ≫ φ.f n ≫
            ((naturalModule D').extendXIso naturalChainEmbedding hn).inv := extendMap_f _ _ hn
      have h₂ : (naturalModuleExtend D' hD').f n =
          ((naturalModule D').extendXIso naturalChainEmbedding hn).hom := rfl
      rw [HomologicalComplex.comp_f, h₁, h₂]
      erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact ((Iso.hom_inv_id_assoc _ _).symm)
  have hqu : QuasiIso u.hom := u.quasiIso_hom
  have _ := isIso_naturalModuleExtend D' hD'
  have hqφ : QuasiIso φ := by
    rw [hφ] at hqu
    have := quasiIso_of_comp_right (extendMap φ naturalChainEmbedding) (naturalModuleExtend D' hD')
    exact (HomologicalComplex.quasiIso_extendMap_iff _ _).mp this
  refine ⟨i, chainMapVertex f D' φ, fun q => IsSplitMono.mk' ⟨s q, hs q⟩,
    chainMapVertex_boundary f D' φ,
    isCoverModel_chainMapVertex f D' φ (hD' (-1) (by omega)), fun x p σ h => ?_⟩
  have mem : S.mem p σ := ⟨x, trivial, h⟩
  have hn : naturalChainEmbedding.f p = (p : ℤ) := naturalChainEmbedding_apply p
  have h₁ : sieveToCover f S p ≫ φ.f p = Φ.f p ≫ (pathYoneda Y).map (i.f p) := by
    have h₂ : j.f p ≫ u.hom.f p = v₀.hom.f p ≫ (pathYoneda Y).map (i.f p) :=
      congrArg (fun k => k.f (p : ℤ)) hu
    have h₃ : j.f p = ((sieveChains f S).extendXIso naturalChainEmbedding hn).hom ≫
        sieveToCover f S p ≫ ((coverChains f).extendXIso naturalChainEmbedding hn).inv :=
      extendMap_f _ _ hn
    have h₄ : v₀.hom.f p = ((sieveChains f S).extendXIso naturalChainEmbedding hn).hom ≫
        Φ.f p := by
      rw [hv₀, HomologicalComplex.comp_f, extendMap_f _ _ hn]
      have h₅ : (naturalModuleExtend B hB).f p =
          ((naturalModule B).extendXIso naturalChainEmbedding hn).hom := rfl
      rw [h₅]
      erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl
    rw [h₃, h₄] at h₂
    erw [Category.assoc, Category.assoc, Category.assoc] at h₂
    exact (Iso.cancel_iso_hom_left _ _ _).mp h₂
  refine (pathYoneda Y).map_injective ?_
  rw [map_chainMapVertex, ← sieveInclusion_toCover f S ⟨σ, mem⟩]
  have h₆ : sieveInclusion f S ⟨σ, mem⟩ ≫ Φ.f p =
      (pathYoneda Y).map (faceVertex f A K latch v ⊤ p σ mem) := Sigma.ι_comp_desc _ _
  refine (Category.assoc _ _ _).trans ((congrArg (sieveInclusion f S ⟨σ, mem⟩ ≫ ·) h₁).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pathYoneda Y).map (i.f p)) h₆).trans
      (((pathYoneda Y).map_comp _ _).symm.trans (congrArg (pathYoneda Y).map ?_)))))
  rw [faceVertex_eq f A hA hinter K latch v v_natural ⊤ p σ mem x trivial h]
  exact Category.assoc _ _ _

end Faces

end Novikov
