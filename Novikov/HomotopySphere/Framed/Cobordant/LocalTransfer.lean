module

public import Novikov.HomotopySphere.SumDefinition
public import Novikov.HomotopySphere.Framed.Universe
public import Novikov.CollaredFundamentalClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Function
open OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.HomotopySphere

universe u

theorem localHomologyCongr_injectiveMap {X X' : TopCat.{u}} {Z Z' : TopCat.{0}} (e : X ≃ₜ Z)
    (e' : X' ≃ₜ Z') (f : X ⟶ X') (hf : Injective f) (g : Z ⟶ Z') (hg : Injective g)
    (h : ∀ x, e' (f x) = g (e x)) (x : X) (z : Z) (hx : e x = z) (z' : Z') (hz : e' (f x) = z')
    (hz' : g z = z') (n : ℕ) (a : localIntegralHomology X x n) :
    localHomologyCongr e' (f x) z' hz n (injectiveLocalHomologyMap f hf x n a) =
      (HomologicalComplex.homologyMap (cokernel.map
        (integralSingularChainFunctor.map (puncturedSpaceInclusion Z z))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion Z' z'))
        (integralSingularChainFunctor.map (TopCat.ofHom
          (⟨fun w => ⟨g w.1, fun hw => w.2 (hg (hw.trans hz'.symm))⟩,
            (g.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
              C(({z}ᶜ : Set Z), ({z'}ᶜ : Set Z')))))
        (integralSingularChainFunctor.map g)
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)) n).hom
        (localHomologyCongr e x z hx n a) := by
  refine (localTransfer e x z hx).homology_natural (localTransfer e' (f x) z' hz) _ _
    (fun i b => ?_) n a
  have hs : Surjective ((cokernel.π (integralSingularChainFunctor.map
      (puncturedSpaceInclusion X x))).f i) :=
    cokernel_f_surjective (integralSingularChainFunctor.map (puncturedSpaceInclusion X x)) i
  obtain ⟨c, rfl⟩ := hs b
  have h1 := (exists_localTransfer e x z hx).choose_spec i c
  have h2 := (exists_localTransfer e' (f x) z' hz).choose_spec i
    ((integralSingularChainFunctor.map f).f i c)
  have h3 := singularTransfer_natural e e' f g h i c
  change (localTransfer e x z hx).equiv i _ = _ at h1
  change (localTransfer e' (f x) z' hz).equiv i _ = _ at h2
  rw [h1]
  refine (congrArg _ ?_).trans (h2.trans ?_)
  · have k : cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x)) ≫
        cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
          (integralSingularChainFunctor.map (puncturedSpaceInclusion X' (f x)))
          (integralSingularChainFunctor.map (puncturedMap f hf x))
          (integralSingularChainFunctor.map f)
          (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) =
        integralSingularChainFunctor.map f ≫ cokernel.π (integralSingularChainFunctor.map
          (puncturedSpaceInclusion X' (f x))) := cokernel.π_desc _ _ _
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom k i) c
  · have k : cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion Z z)) ≫
        cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion Z z))
          (integralSingularChainFunctor.map (puncturedSpaceInclusion Z' z'))
          (integralSingularChainFunctor.map (TopCat.ofHom
            (⟨fun w => ⟨g w.1, fun hw => w.2 (hg (hw.trans hz'.symm))⟩,
              (g.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
                C(({z}ᶜ : Set Z), ({z'}ᶜ : Set Z')))))
          (integralSingularChainFunctor.map g)
          (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) =
        integralSingularChainFunctor.map g ≫ cokernel.π (integralSingularChainFunctor.map
          (puncturedSpaceInclusion Z' z')) := cokernel.π_desc _ _ _
    rw [h3]
    exact (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom k i)
      ((singularTransfer e).equiv i c)).symm

theorem integralLocalHomologyEquiv_map {Z Z' : TopCat.{0}} (g : Z ⟶ Z') (hg : Injective g)
    (z : Z) (z' : Z') (hz' : g z = z') (hm : MapsTo g.hom ({z}ᶜ : Set Z) ({z'}ᶜ : Set Z'))
    (n : ℕ) (a : localIntegralHomology Z z n) :
    integralLocalHomologyEquiv Z' z' n ((HomologicalComplex.homologyMap (cokernel.map
        (integralSingularChainFunctor.map (puncturedSpaceInclusion Z z))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion Z' z'))
        (integralSingularChainFunctor.map (TopCat.ofHom
          (⟨fun w => ⟨g w.1, fun hw => w.2 (hg (hw.trans hz'.symm))⟩,
            (g.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
              C(({z}ᶜ : Set Z), ({z'}ᶜ : Set Z')))))
        (integralSingularChainFunctor.map g)
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)) n).hom a) =
      (Relative.inducedMap ℤ ({z}ᶜ : Set Z) ({z'}ᶜ : Set Z') g.hom hm).homologyMap n
        (integralLocalHomologyEquiv Z z n a) := by
  set φ := cokernel.map
    (integralSingularChainFunctor.map (puncturedSpaceInclusion Z z))
    (integralSingularChainFunctor.map (puncturedSpaceInclusion Z' z'))
    (integralSingularChainFunctor.map (TopCat.ofHom
      (⟨fun w => ⟨g w.1, fun hw => w.2 (hg (hw.trans hz'.symm))⟩,
        (g.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
          C(({z}ᶜ : Set Z), ({z'}ᶜ : Set Z')))))
    (integralSingularChainFunctor.map g)
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) with hφ
  set ψ := oaiIntegralChainMap (Relative.inducedMap ℤ ({z}ᶜ : Set Z) ({z'}ᶜ : Set Z') g.hom hm)
    with hψ
  have key : φ ≫ (integralLocalChainOAI_iso Z' z').hom = (integralLocalChainOAI_iso Z z).hom ≫ ψ := by
    refine (cancel_epi (cokernel.π (integralSingularChainFunctor.map
      (puncturedSpaceInclusion Z z)))).1 ?_
    have k : cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion Z z)) ≫ φ =
        integralSingularChainFunctor.map g ≫ cokernel.π (integralSingularChainFunctor.map
          (puncturedSpaceInclusion Z' z')) := cokernel.π_desc _ _ _
    have p : oaiIntegralRelativeProjection Z ({z}ᶜ : Set Z) ≫ ψ =
        oaiIntegralChainMap (inducedMap ℤ g.hom) ≫
          oaiIntegralRelativeProjection Z' ({z'}ᶜ : Set Z') := by
      ext i : 1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      rfl
    have q₁ := integralLocalChainOAI_iso_projection Z z
    have q₂ := integralLocalChainOAI_iso_projection Z' z'
    have nat := integralSingularOAI_iso_natural g
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (integralLocalChainOAI_iso Z' z').hom) k).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (integralSingularChainFunctor.map g ≫ ·) q₂).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ oaiIntegralRelativeProjection Z' ({z'}ᶜ : Set Z')) nat).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((integralSingularOAI_iso Z).hom ≫ ·) p.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ ψ) q₁.symm).trans ?_
    exact Category.assoc _ _ _
  have h : HomologicalComplex.homologyMap φ n ≫
        HomologicalComplex.homologyMap (integralLocalChainOAI_iso Z' z').hom n =
      HomologicalComplex.homologyMap (integralLocalChainOAI_iso Z z).hom n ≫
        HomologicalComplex.homologyMap ψ n :=
    (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
      ((congrArg (fun f => HomologicalComplex.homologyMap f n) key).trans
        (HomologicalComplex.homologyMap_comp _ _ _))
  have h' := ConcreteCategory.congr_hom h a
  exact (congrArg (oaiIntegralHomologyEquiv (Relative.complex ℤ ({z'}ᶜ : Set Z')) n) h').trans
    (oaiIntegralHomologyEquiv_natural (Relative.inducedMap ℤ ({z}ᶜ : Set Z) ({z'}ᶜ : Set Z')
      g.hom hm) n _)

def relativeTransfer {X : TopCat.{u}} {Z : TopCat.{0}} (e : X ≃ₜ Z) (x : X) (z : Z)
    (h : e x = z) (n : ℕ) :
    localIntegralHomology X x n ≃+ Relative.Homology ℤ ({z}ᶜ : Set Z) n :=
  (localHomologyCongr e x z h n).trans (integralLocalHomologyEquiv Z z n).toAddEquiv

theorem relativeTransfer_injective {X X' : TopCat.{u}} {Z Z' : TopCat.{0}} (e : X ≃ₜ Z)
    (e' : X' ≃ₜ Z') (f : X ⟶ X') (hf : Injective f) (g : Z ⟶ Z') (hg : Injective g)
    (h : ∀ x, e' (f x) = g (e x)) (x : X) (z : Z) (hx : e x = z) (z' : Z') (hz : e' (f x) = z')
    (hz' : g z = z') (hm : MapsTo g.hom ({z}ᶜ : Set Z) ({z'}ᶜ : Set Z')) (n : ℕ)
    (a : localIntegralHomology X x n) :
    relativeTransfer e' (f x) z' hz n (injectiveLocalHomologyMap f hf x n a) =
      (Relative.inducedMap ℤ ({z}ᶜ : Set Z) ({z'}ᶜ : Set Z') g.hom hm).homologyMap n
        (relativeTransfer e x z hx n a) := by
  change integralLocalHomologyEquiv Z' z' n (localHomologyCongr e' (f x) z' hz n _) = _
  rw [localHomologyCongr_injectiveMap e e' f hf g hg h x z hx z' hz hz' n a]
  exact integralLocalHomologyEquiv_map g hg z z' hz' hm n _

theorem relativeTransfer_toLocal {X : TopCat.{u}} {Z : TopCat.{0}} (e : X ≃ₜ Z) (x : X) (z : Z)
    (h : e x = z) (n : ℕ) (a : integralHomology X n) :
    relativeTransfer e x z h n (localIntegralHomologyMap X x n a) =
      (Chains.supportedComplex ℤ ({z}ᶜ : Set Z)).projection.homologyMap n
        (integralAbsoluteHomologyEquiv Z n (integralHomologyCongr e n a)) := by
  change integralLocalHomologyEquiv Z z n (localHomologyCongr e x z h n _) = _
  rw [localHomologyCongr_toLocal, integralLocalHomologyEquiv_projection]

end Novikov.HomotopySphere
