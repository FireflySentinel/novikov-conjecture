module

public import Novikov.HomotopySphere.OddSurgery.Comparison
public import Novikov.HomotopySphere.SumDefinition
public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

@[expose] public section

noncomputable section

open Set Function Topology CategoryTheory CategoryTheory.Limits
open OAI.Topology.SingularHomology
open scoped unitInterval

namespace Novikov.HomotopySphere

universe u

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem relativeMap_comp (f : C(X, Y)) (g : C(Y, Z)) (U : Set X) (V : Set Y) (W : Set Z)
    (hf : MapsTo f U V) (hg : MapsTo g V W) (n : ℕ) (a : Relative.Homology ℤ U n) :
    (Relative.inducedMap ℤ V W g hg).homologyMap n
        ((Relative.inducedMap ℤ U V f hf).homologyMap n a) =
      (Relative.inducedMap ℤ U W (g.comp f) (hg.comp hf)).homologyMap n a := by
  have e : (Relative.inducedMap ℤ V W g hg).comp (Relative.inducedMap ℤ U V f hf) =
      Relative.inducedMap ℤ U W (g.comp f) (hg.comp hf) := by
    refine ChainMap.ext (funext fun m => LinearMap.ext fun b => ?_)
    obtain ⟨c, rfl⟩ := (Chains.supportedComplex ℤ U).shortExact.surjective m b
    refine congrArg ((Chains.supportedComplex ℤ W).projection.f m) ?_
    change Chains.push ℤ g m (Chains.push ℤ f m c) = Chains.push ℤ (g.comp f) m c
    exact (DFunLike.congr_fun (congrFun (congrArg ChainMap.f
      (OAI.Topology.SingularHomology.inducedMap_comp ℤ f g)) m) c).symm
  rw [← e, ChainMap.homologyMap_comp]
  rfl

theorem relativeMap_projection (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V) (n : ℕ)
    (a : OAI.Topology.SingularHomology.Homology ℤ X n) :
    (Relative.inducedMap ℤ U V f hf).homologyMap n
        ((Chains.supportedComplex ℤ U).projection.homologyMap n a) =
      (Chains.supportedComplex ℤ V).projection.homologyMap n (Homology.map ℤ f n a) := by
  obtain ⟨c, h, rfl⟩ := (singularComplex ℤ X).exists_representative n a
  rfl

theorem quasiIso_middle {R : Type*} [CommRing R]
    {A B C A' B' C' : OAI.Topology.SingularHomology.Complex R} {f : ChainMap A B} {g : ChainMap B C}
    {f' : ChainMap A' B'} {g' : ChainMap B' C'} (s : ShortExact f g) (t : ShortExact f' g')
    {a : ChainMap A A'} {b : ChainMap B B'} {c : ChainMap C C'} (k : f'.comp a = b.comp f)
    (l : g'.comp b = c.comp g) (ha : a.QuasiIso) (hc : c.QuasiIso) : b.QuasiIso := by
  intro n
  cases n with
  | zero =>
    have z₁ : Surjective (g.homologyMap 0) := s.surjective_zero
    have z₂ : Surjective (g'.homologyMap 0) := t.surjective_zero
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (s.connecting 0) (f.homologyMap 0) (g.homologyMap 0) (0 : C.Homology 0 →ₗ[R] PUnit.{1})
      (t.connecting 0) (f'.homologyMap 0) (g'.homologyMap 0) (0 : C'.Homology 0 →ₗ[R] PUnit.{1})
      (c.homologyMap 1) (a.homologyMap 0) (b.homologyMap 0) (c.homologyMap 0) LinearMap.id
      (s.connecting_natural t k l 0) (ChainMap.homologyMap_comm k 0)
      (ChainMap.homologyMap_comm l 0) (LinearMap.ext fun _ => rfl) (s.exact_left 0) (s.exact_middle 0)
      (fun x => ⟨fun _ => z₁ x, fun _ => rfl⟩) (t.exact_left 0) (t.exact_middle 0)
      (fun x => ⟨fun _ => z₂ x, fun _ => rfl⟩) (hc 1).2 (ha 0) (hc 0)
      (fun _ _ _ => rfl)
  | succ n =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (s.connecting (n + 1)) (f.homologyMap (n + 1)) (g.homologyMap (n + 1)) (s.connecting n)
      (t.connecting (n + 1)) (f'.homologyMap (n + 1)) (g'.homologyMap (n + 1)) (t.connecting n)
      (c.homologyMap (n + 2)) (a.homologyMap (n + 1)) (b.homologyMap (n + 1))
      (c.homologyMap (n + 1)) (a.homologyMap n) (s.connecting_natural t k l (n + 1))
      (ChainMap.homologyMap_comm k (n + 1)) (ChainMap.homologyMap_comm l (n + 1))
      (s.connecting_natural t k l n) (s.exact_left (n + 1)) (s.exact_middle (n + 1))
      (s.exact_right n) (t.exact_left (n + 1)) (t.exact_middle (n + 1)) (t.exact_right n)
      (hc (n + 2)).2 (ha (n + 1)) (hc (n + 1)) (ha n).1

theorem quasiIso_of_relative (f : C(X, Y)) (U : Set X) (V : Set Y) (hf : MapsTo f U V)
    (hr : (inducedMap ℤ (Relative.restrictMap U V f hf)).QuasiIso)
    (hp : (Relative.inducedMap ℤ U V f hf).QuasiIso) : (inducedMap ℤ f).QuasiIso := by
  have ha : (Subcomplex.restrictMap (f := inducedMap ℤ f) (A := Chains.supportedComplex ℤ U)
      (F := Chains.supportedComplex ℤ V) (Chains.push_supportedIn ℤ f hf)).QuasiIso := by
    intro n
    set A := Subcomplex.restrictMap (f := inducedMap ℤ f) (A := Chains.supportedComplex ℤ U)
      (F := Chains.supportedComplex ℤ V) (Chains.push_supportedIn ℤ f hf)
    have H : (A.homologyMap n).comp ((Chains.subspaceMap ℤ U).homologyMap n) =
        ((Chains.subspaceMap ℤ V).homologyMap n).comp
          ((inducedMap ℤ (Relative.restrictMap U V f hf)).homologyMap n) :=
      ChainMap.homologyMap_comm (Relative.restrictMap_comm ..) _
    have q : Bijective ((A.homologyMap n).comp ((Chains.subspaceMap ℤ U).homologyMap n)) := by
      rw [H]
      exact (Chains.quasiIso_subspaceMap ℤ V n).comp (hr n)
    constructor
    · intro x y h
      obtain ⟨x, rfl⟩ := (Chains.quasiIso_subspaceMap ℤ U n).2 x
      obtain ⟨y, rfl⟩ := (Chains.quasiIso_subspaceMap ℤ U n).2 y
      exact congrArg _ (q.1 h)
    · intro x
      obtain ⟨y, rfl⟩ := q.2 x
      exact ⟨(Chains.subspaceMap ℤ U).homologyMap n y, rfl⟩
  exact quasiIso_middle (Chains.supportedComplex ℤ U).shortExact
    (Chains.supportedComplex ℤ V).shortExact (Subcomplex.inclusion_restrictMap _)
    (Subcomplex.projection_quotientMap (f := inducedMap ℤ f) (A := Chains.supportedComplex ℤ U)
      (F := Chains.supportedComplex ℤ V) (Chains.push_supportedIn ℤ f hf)) ha hp

theorem quasiIso_projectionPair (b₀ : X) :
    (Relative.inducedMap ℤ (({b₀} : Set X) ×ˢ (univ : Set I))ᶜ ({b₀}ᶜ : Set X)
      (ContinuousMap.fst : C(X × I, X)) (fun _ hp h => hp ⟨h, mem_univ _⟩)).QuasiIso := by
  refine Relative.quasiIso_of_pair ℤ _ _ _ _ ?_ ?_
  · refine Homology.quasiIso_of_homotopy_inverse ℤ _
      (⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩ : C(X, X × I))
      ⟨{ toFun := fun p => (p.2.1, p.1 * p.2.2)
         continuous_toFun := by fun_prop
         map_zero_left := fun p => Prod.ext rfl (zero_mul p.2)
         map_one_left := fun p => Prod.ext rfl (one_mul p.2) }⟩
      (ContinuousMap.Homotopic.refl _)
  · have hm : ∀ x : ({b₀}ᶜ : Set X),
        ((x.1, 0) : X × I) ∈ (({b₀} : Set X) ×ˢ (univ : Set I))ᶜ := fun x h => x.2 h.1
    refine Homology.quasiIso_of_homotopy_inverse ℤ _
      (⟨fun x => ⟨(x.1, 0), hm x⟩,
        (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩ :
        C(({b₀}ᶜ : Set X), ((({b₀} : Set X) ×ˢ (univ : Set I))ᶜ : Set (X × I))))
      ⟨{ toFun := fun p => ⟨(p.2.1.1, p.1 * p.2.1.2), fun h => p.2.2 ⟨h.1, mem_univ _⟩⟩
         continuous_toFun := by fun_prop
         map_zero_left := fun p => Subtype.ext (Prod.ext rfl (zero_mul p.1.2))
         map_one_left := fun p => Subtype.ext (Prod.ext rfl (one_mul p.1.2)) }⟩
      (ContinuousMap.Homotopic.refl _)

theorem exists_arcRelativeMaps [T2Space Y] (τ : C(X × I, Y)) (hτ : IsOpenEmbedding τ) (b₀ : X) :
    let A : Set Y := τ '' (({b₀} : Set X) ×ˢ (univ : Set I))
    ∀ (h : ∀ s : I, MapsTo (τ.comp ⟨fun x => (x, s), by fun_prop⟩) ({b₀}ᶜ : Set X) Aᶜ)
      (s : I), (Relative.inducedMap ℤ _ _ (τ.comp ⟨fun x => (x, s), by fun_prop⟩) (h s)).QuasiIso ∧
      ∀ (s' : I) (n : ℕ) (a : Relative.Homology ℤ ({b₀}ᶜ : Set X) n),
        (Relative.inducedMap ℤ _ _ (τ.comp ⟨fun x => (x, s), by fun_prop⟩) (h s)).homologyMap n a =
          (Relative.inducedMap ℤ _ _ (τ.comp ⟨fun x => (x, s'), by fun_prop⟩)
            (h s')).homologyMap n a := by
  intro A h s
  have hA : IsClosed A := ((isCompact_singleton.prod isCompact_univ).image τ.continuous).isClosed
  set i : I → C(X, X × I) := fun t => ⟨fun x => (x, t), by fun_prop⟩ with hi
  set D : Set (X × I) := (({b₀} : Set X) ×ˢ (univ : Set I))ᶜ with hD
  have hiD : ∀ t, MapsTo (i t) ({b₀}ᶜ : Set X) D := fun t x hx hc => hx hc.1
  have hτD : MapsTo τ D Aᶜ := fun p hp ⟨q, hq, e⟩ => hp (hτ.injective e ▸ hq)
  have hpre : τ ⁻¹' Aᶜ = D := by
    ext p
    exact not_congr (hτ.injective.mem_set_image)
  have hex : (Relative.inducedMap ℤ D Aᶜ τ hτD).QuasiIso := by
    have k := Relative.excision ℤ τ (V := Aᶜ) hA.isOpen_compl hτ (by
      refine eq_univ_of_forall fun y => ?_
      by_cases hy : y ∈ A
      · obtain ⟨p, -, e⟩ := hy
        exact Or.inl ⟨p, e⟩
      · exact Or.inr hy)
    have key : ∀ (D' : Set (X × I)), D' = τ ⁻¹' Aᶜ → ∀ hm : MapsTo τ D' Aᶜ,
        (Relative.inducedMap ℤ D' Aᶜ τ hm).QuasiIso := by
      rintro D' rfl hm
      exact k
    exact key D hpre.symm hτD
  have hpr := quasiIso_projectionPair (X := X) b₀
  have hfstD : MapsTo (ContinuousMap.fst : C(X × I, X)) D ({b₀}ᶜ : Set X) :=
    fun _ hp h => hp ⟨h, mem_univ _⟩
  obtain ⟨pr, hprd⟩ : ∃ pr : ChainMap (Relative.complex ℤ D) (Relative.complex ℤ ({b₀}ᶜ : Set X)),
      pr = Relative.inducedMap ℤ D ({b₀}ᶜ : Set X) (ContinuousMap.fst : C(X × I, X)) hfstD :=
    ⟨_, rfl⟩
  replace hpr : pr.QuasiIso := hprd ▸ hpr
  have hinv : ∀ (t : I) (n : ℕ) (a : Relative.Homology ℤ ({b₀}ᶜ : Set X) n),
      pr.homologyMap n ((Relative.inducedMap ℤ _ D (i t) (hiD t)).homologyMap n a) = a := by
    intro t n a
    rw [hprd, relativeMap_comp]
    have e : (Relative.inducedMap ℤ ({b₀}ᶜ : Set X) ({b₀}ᶜ : Set X)
        ((ContinuousMap.fst : C(X × I, X)).comp (i t))
        (show MapsTo ((ContinuousMap.fst : C(X × I, X)).comp (i t)) ({b₀}ᶜ : Set X)
          ({b₀}ᶜ : Set X) from fun _ hx => hx)) =
        ChainMap.id (Relative.complex ℤ ({b₀}ᶜ : Set X)) := by
      refine ChainMap.ext (funext fun m => LinearMap.ext fun c => ?_)
      obtain ⟨d, rfl⟩ := (Chains.supportedComplex ℤ ({b₀}ᶜ : Set X)).shortExact.surjective m c
      refine congrArg ((Chains.supportedComplex ℤ ({b₀}ᶜ : Set X)).projection.f m) ?_
      have e' : (ContinuousMap.fst : C(X × I, X)).comp (i t) = ContinuousMap.id X := rfl
      change Chains.push ℤ ((ContinuousMap.fst : C(X × I, X)).comp (i t)) m d = d
      rw [e']
      exact DFunLike.congr_fun (congrFun (congrArg ChainMap.f
        (OAI.Topology.SingularHomology.inducedMap_id ℤ X)) m) d
    rw [e, ChainMap.homologyMap_id]
    rfl
  have hfac : ∀ (t : I) (n : ℕ) (a : Relative.Homology ℤ ({b₀}ᶜ : Set X) n),
      (Relative.inducedMap ℤ _ _ (τ.comp (i t)) (h t)).homologyMap n a =
        (Relative.inducedMap ℤ D Aᶜ τ hτD).homologyMap n
          ((Relative.inducedMap ℤ _ D (i t) (hiD t)).homologyMap n a) := fun t n a =>
    (relativeMap_comp (i t) τ _ D Aᶜ (hiD t) hτD n a).symm
  have hibij : ∀ (t : I) (n : ℕ),
      Bijective ((Relative.inducedMap ℤ _ D (i t) (hiD t)).homologyMap n) := by
    intro t n
    refine ⟨fun a b e => ?_, fun c => ⟨pr.homologyMap n c, (hpr n).1 (hinv t n _)⟩⟩
    rw [← hinv t n a, ← hinv t n b, e]
  refine ⟨fun n => ?_, fun s' n a => ?_⟩
  · have e : ⇑((Relative.inducedMap ℤ _ _ (τ.comp (i s)) (h s)).homologyMap n) =
        (Relative.inducedMap ℤ D Aᶜ τ hτD).homologyMap n ∘
          (Relative.inducedMap ℤ _ D (i s) (hiD s)).homologyMap n := funext (hfac s n)
    change Bijective ((Relative.inducedMap ℤ _ _ (τ.comp (i s)) (h s)).homologyMap n)
    rw [e]
    exact (hex n).comp (hibij s n)
  · change (Relative.inducedMap ℤ _ _ (τ.comp (i s)) (h s)).homologyMap n a =
      (Relative.inducedMap ℤ _ _ (τ.comp (i s')) (h s')).homologyMap n a
    rw [hfac, hfac]
    refine congrArg _ ((hpr n).1 ?_)
    rw [hinv, hinv]

open OddSurgery (modelOf modelMap chainModelMap chainIso chainIso_natural modelHomologyEquiv
  modelHomologyEquiv_class modelClass modelClass_natural modelClass_surjective
  ker_modelShortComplex modelShortComplex homologyEquiv)

theorem modelHomologyEquiv_map {A B : OAI.Topology.SingularHomology.Complex.{u} ℤ} (f : ChainMap A B) (n : ℕ)
    (a : (modelOf A).homology n) :
    modelHomologyEquiv B n (HomologicalComplex.homologyMap (modelMap f) n a) =
      f.homologyMap n (modelHomologyEquiv A n a) := by
  obtain ⟨z, rfl⟩ := modelClass_surjective A n a
  have hz : f.f n z.1 ∈ LinearMap.ker (modelShortComplex B n).g.hom := by
    rw [ker_modelShortComplex]
    exact f.maps_cycles (ker_modelShortComplex A n ▸ z.2)
  rw [modelClass_natural f z hz, modelHomologyEquiv_class, modelHomologyEquiv_class]
  rfl

theorem modelMap_comp {A B C : OAI.Topology.SingularHomology.Complex.{u} ℤ} (f : ChainMap A B) (g : ChainMap B C) :
    modelMap (g.comp f) = modelMap f ≫ modelMap g :=
  HomologicalComplex.hom_ext _ _ fun _ => rfl

def relativeModelShortComplex (U : Set X) : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (modelMap (inducedMap ℤ (Chains.inclusion U)))
    (modelMap (Chains.supportedComplex ℤ U).projection) (by
      refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      change (Chains.supportedIn ℤ U n).mkQ (Chains.push ℤ (Chains.inclusion U) n z) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Chains.push_inclusion_mem ℤ U z))

theorem shortExact_relativeModel (U : Set X) : (relativeModelShortComplex U).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range (Chains.push ℤ (Chains.inclusion U) n) =
      LinearMap.ker (Chains.supportedIn ℤ U n).mkQ
    rw [Chains.range_push_inclusion, Submodule.ker_mkQ]
  · exact (ModuleCat.mono_iff_injective _).mpr
      (Chains.injective_push ℤ (Chains.inclusion U) Subtype.val_injective n)
  · exact (ModuleCat.epi_iff_surjective _).mpr (Chains.supportedIn ℤ U n).mkQ_surjective

def relativeModelCokernelIso (U : Set X) :
    cokernel (modelMap (inducedMap ℤ (Chains.inclusion U))) ≅ modelOf (Relative.complex ℤ U) :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
    (shortExact_relativeModel U).gIsCokernel

theorem relativeModelCokernelIso_π (U : Set X) :
    cokernel.π (modelMap (inducedMap ℤ (Chains.inclusion U))) ≫ (relativeModelCokernelIso U).hom =
      modelMap (Chains.supportedComplex ℤ U).projection :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
    (shortExact_relativeModel U).gIsCokernel WalkingParallelPair.one

def localChainIso (X : TopCat.{u}) (x : X) :
    localIntegralChainComplex X x ≅ modelOf (Relative.complex ℤ ({x}ᶜ : Set X)) :=
  cokernel.mapIso _ _ (chainIso (TopCat.of ({x}ᶜ : Set X))) (chainIso X)
      (chainIso_natural (puncturedSpaceInclusion X x)) ≪≫
    relativeModelCokernelIso ({x}ᶜ : Set X)

theorem localChainIso_π (X : TopCat.{u}) (x : X) :
    cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x)) ≫
        (localChainIso X x).hom =
      (chainIso X).hom ≫ modelMap (Chains.supportedComplex ℤ ({x}ᶜ : Set X)).projection := by
  let f := integralSingularChainFunctor.map (puncturedSpaceInclusion X x)
  let g := modelMap (inducedMap ℤ (Chains.inclusion ({x}ᶜ : Set X)))
  let p := chainIso (TopCat.of ({x}ᶜ : Set X))
  let q := chainIso X
  have hn : f ≫ q.hom = p.hom ≫ g := chainIso_natural (puncturedSpaceInclusion X x)
  let β := cokernel.mapIso f g p q hn
  change cokernel.π f ≫ (β.hom ≫ (relativeModelCokernelIso ({x}ᶜ : Set X)).hom) = _
  have hw : f ≫ (q.hom ≫ cokernel.π g) = 0 := by
    rw [← Category.assoc, hn, Category.assoc, cokernel.condition, comp_zero]
  have hb : β.hom = cokernel.desc f (q.hom ≫ cokernel.π g) hw := rfl
  rw [hb, cokernel.π_desc_assoc, Category.assoc]
  exact congrArg (fun t => q.hom ≫ t) (relativeModelCokernelIso_π ({x}ᶜ : Set X))

def localRelativeEquiv (X : TopCat.{u}) (x : X) (n : ℕ) :
    localIntegralHomology X x n ≃ₗ[ℤ] Relative.Homology ℤ ({x}ᶜ : Set X) n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).mapIso
    (localChainIso X x)).toLinearEquiv.trans
      (modelHomologyEquiv (Relative.complex ℤ ({x}ᶜ : Set X)) n)

theorem localRelativeEquiv_projection (X : TopCat.{u}) (x : X) (n : ℕ)
    (a : integralHomology X n) :
    localRelativeEquiv X x n (localIntegralHomologyMap X x n a) =
      (Chains.supportedComplex ℤ ({x}ᶜ : Set X)).projection.homologyMap n
        (homologyEquiv X n a) := by
  have k' := (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
      (cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x)))
      (localChainIso X x).hom n) a).symm.trans
    ((ConcreteCategory.congr_hom (congrArg (fun q => HomologicalComplex.homologyMap q n)
      (localChainIso_π X x)) a).trans
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp (chainIso X).hom
        (modelMap (Chains.supportedComplex ℤ ({x}ᶜ : Set X)).projection) n) a))
  refine Eq.trans ?_ (modelHomologyEquiv_map
    (Chains.supportedComplex ℤ ({x}ᶜ : Set X)).projection n
    (HomologicalComplex.homologyMap (chainIso X).hom n a))
  exact congrArg (modelHomologyEquiv (Relative.complex ℤ ({x}ᶜ : Set X)) n) k'

theorem localRelativeEquiv_map (X Y : TopCat.{u}) (f : X ⟶ Y) (hf : Injective f) (x : X) (n : ℕ)
    (hm : MapsTo f.hom ({x}ᶜ : Set X) ({f x}ᶜ : Set Y)) (a : localIntegralHomology X x n) :
    localRelativeEquiv Y (f x) n (injectiveLocalHomologyMap f hf x n a) =
      (Relative.inducedMap ℤ ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) f.hom hm).homologyMap n
        (localRelativeEquiv X x n a) := by
  have key : cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion Y (f x)))
        (integralSingularChainFunctor.map (puncturedMap f hf x))
        (integralSingularChainFunctor.map f)
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) ≫ (localChainIso Y (f x)).hom =
      (localChainIso X x).hom ≫
        modelMap (Relative.inducedMap ℤ ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) f.hom hm) := by
    refine (cancel_epi (cokernel.π _)).mp ?_
    refine Eq.trans (cokernel.π_desc_assoc _ _ _ _) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg _ (localChainIso_π Y (f x))) ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (localChainIso_π X x)).symm
    rw [← Category.assoc, chainIso_natural, Category.assoc, Category.assoc]
    refine congrArg ((chainIso X).hom ≫ ·) ?_
    change modelMap (inducedMap ℤ f.hom) ≫
        modelMap (Chains.supportedComplex ℤ ({f x}ᶜ : Set Y)).projection =
      modelMap (Chains.supportedComplex ℤ ({x}ᶜ : Set X)).projection ≫ _
    rw [← modelMap_comp, ← modelMap_comp]
    exact congrArg modelMap (Subcomplex.projection_quotientMap
      (Chains.push_supportedIn ℤ f.hom hm))
  have k' := (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
      (cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion Y (f x)))
        (integralSingularChainFunctor.map (puncturedMap f hf x))
        (integralSingularChainFunctor.map f)
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl))
      (localChainIso Y (f x)).hom n) a).symm.trans
    ((ConcreteCategory.congr_hom (congrArg (fun q => HomologicalComplex.homologyMap q n) key)
      a).trans (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
        (localChainIso X x).hom (modelMap
          (Relative.inducedMap ℤ ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) f.hom hm)) n) a))
  refine Eq.trans ?_ (modelHomologyEquiv_map
    (Relative.inducedMap ℤ ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) f.hom hm) n
    (HomologicalComplex.homologyMap (localChainIso X x).hom n a))
  exact congrArg (modelHomologyEquiv (Relative.complex ℤ ({f x}ᶜ : Set Y)) n) k'

end Novikov.HomotopySphere
