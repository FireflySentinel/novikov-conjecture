module

public import Novikov.HomotopySphere.Framed.Orientation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Topology TopologicalSpace
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.HomotopySphere

universe u

theorem injectiveLocalHomologyMap_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Injective f) (hg : Injective g) (h : Injective (f ≫ g)) (x : X) (n : ℕ)
    (a : localIntegralHomology X x n) :
    injectiveLocalHomologyMap g hg (f x) n (injectiveLocalHomologyMap f hf x n a) =
      injectiveLocalHomologyMap (f ≫ g) h x n a := by
  have key : cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion Y (f x)))
        (integralSingularChainFunctor.map (puncturedMap f hf x))
        (integralSingularChainFunctor.map f)
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) ≫
      cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion Y (f x)))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion Z (g (f x))))
        (integralSingularChainFunctor.map (puncturedMap g hg (f x)))
        (integralSingularChainFunctor.map g)
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) =
      cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion Z ((f ≫ g) x)))
        (integralSingularChainFunctor.map (puncturedMap (f ≫ g) h x))
        (integralSingularChainFunctor.map (f ≫ g))
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) := by
    refine (cancel_epi (cokernel.π _)).mp ?_
    refine Eq.trans (cokernel.π_desc_assoc _ _ _ _) ?_
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg _ (cokernel.π_desc _ _ _)) ?_
    refine Eq.trans ?_ (cokernel.π_desc _ _ _).symm
    rw [Functor.map_comp, Category.assoc]
    rfl
  have e := congrArg (fun q => HomologicalComplex.homologyMap q n) key
  simp only [HomologicalComplex.homologyMap_comp] at e
  exact ConcreteCategory.congr_hom e a

theorem injectiveLocalHomologyMap_heq {X Y : TopCat.{u}} {f g : X ⟶ Y} (e : f = g)
    (hf : Injective f) (hg : Injective g) (x : X) (n : ℕ) (a : localIntegralHomology X x n) :
    HEq (injectiveLocalHomologyMap f hf x n a) (injectiveLocalHomologyMap g hg x n a) := by
  subst e
  rfl

theorem injective_localHomologyMap_opens {X : TopCat.{u}} [T2Space X] [Small.{0} X]
    (U : Opens X) (j : TopCat.of U ⟶ X) (hj : ∀ z, j z = z.1) (hi : Injective j) (x : U) (n : ℕ) :
    Injective (injectiveLocalHomologyMap j hi x n) := by
  let _ : TopologicalSpace (Shrink.{0} X) :=
    TopologicalSpace.induced (equivShrink X).symm X.str
  let e : X ≃ₜ Shrink.{0} X :=
    (Equiv.toHomeomorphOfIsInducing (equivShrink X).symm ⟨rfl⟩).symm
  have : T2Space (Shrink.{0} X) := e.t2Space
  set U0 : Set (Shrink.{0} X) := e '' (U : Set X) with hU0
  have hU0o : IsOpen U0 := e.isOpenMap _ U.2
  let e' : TopCat.of U ≃ₜ TopCat.of U0 := e.image (U : Set X)
  set j0 : TopCat.of U0 ⟶ TopCat.of (Shrink.{0} X) :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hj0
  have hj0i : Injective j0 := Subtype.val_injective
  intro a b hab
  set y : TopCat.of U0 := e' x with hy
  have nat : ∀ c : localIntegralHomology (TopCat.of U) x n,
      localHomologyCongr (X := X) (Y := TopCat.of (Shrink.{0} X)) e (j x) (j0 y)
        (by rw [hj]; rfl) n (injectiveLocalHomologyMap j hi x n c) =
      injectiveLocalHomologyMap j0 hj0i y n (localHomologyCongr e' x y rfl n c) := fun c =>
    localHomologyCongr_injective (X' := X) (Y' := TopCat.of (Shrink.{0} X)) e' e j j0 hi hj0i
      (fun z => by
        change e (j z) = (e' z).1
        rw [hj]
        rfl) x y rfl (j x) (j0 y) rfl rfl (by rw [hj]; rfl) n c _ _ HEq.rfl HEq.rfl
  have h0 : Injective (injectiveLocalHomologyMap j0 hj0i y n) := by
    intro p q hpq
    set i := LocalExcision.Cycles.localExcisionHomologyIso (TopCat.of (Shrink.{0} X)) U0 y.1 y.2
      hU0o n with hi0
    have hp := realLocalEquiv_symm_injective j0 hj0i y (j0 y) rfl n p _ HEq.rfl
    have hq := realLocalEquiv_symm_injective j0 hj0i y (j0 y) rfl n q _ HEq.rfl
    rw [hpq] at hp
    have h1 := hp.symm.trans hq
    have h2 : (realLocalEquiv (TopCat.of U0) y n).symm p =
        (realLocalEquiv (TopCat.of U0) y n).symm q := by
      have hinj : Injective i.hom := i.toLinearEquiv.injective
      exact hinj h1
    exact (realLocalEquiv (TopCat.of U0) y n).symm.injective h2
  have h := congrArg (localHomologyCongr (X := X) (Y := TopCat.of (Shrink.{0} X)) e (j x) (j0 y)
    (by rw [hj]; rfl) n) hab
  rw [nat, nat] at h
  exact (localHomologyCongr e' x y rfl n).injective (h0 h)

variable {n : ℕ}

theorem isPositiveChart_of_preservesOrientation (M₁ M : OrientedHomotopySphere.{u} n)
    (old : OpenPartialHomeomorph M₁.space M.space) (U : Opens M₁.space)
    (hU : (U : Set M₁.space) = old.source) (f : U → M.space) (hf : ∀ z, f z = old z.1)
    (hfe : IsOpenEmbedding f) (hor : ∀ z : U, PreservesOrientationAt M₁ M U f hfe z)
    (φ : OpenPartialHomeomorph M₁.space (Fin n → ℝ)) (hφU : φ.source ⊆ old.source)
    (hφ : IsPositiveChart M₁ φ) : IsPositiveChart M (old.symm.trans φ) := by
  set ψ := old.symm.trans φ with hψ
  have hsrc : ∀ w : M.space, w ∈ ψ.source ↔ w ∈ old.target ∧ old.symm w ∈ φ.source :=
    fun w => Iff.rfl
  rintro ⟨w, hw⟩
  obtain ⟨hwt, hwφ⟩ := (hsrc w).mp hw
  obtain ⟨x, hx, rfl⟩ : ∃ x, x ∈ φ.source ∧ old x = w :=
    ⟨old.symm w, hwφ, old.right_inv hwt⟩
  have hxo : x ∈ old.source := hφU hx
  have hxU : x ∈ U := by
    change x ∈ (U : Set M₁.space)
    rwa [hU]
  obtain ⟨c, hc1, hc2⟩ := hφ ⟨x, hx⟩
  set S : Opens M₁.space := ⟨φ.source, φ.open_source⟩ with hS
  set S' : Opens M.space := ⟨ψ.source, ψ.open_source⟩ with hS'
  have hmem : ∀ v : S, old v.1 ∈ ψ.source := fun v =>
    ⟨old.map_source (hφU v.2), by
      change old.symm (old v.1) ∈ φ.source
      rw [old.left_inv (hφU v.2)]
      exact v.2⟩
  set e : TopCat.of S ⟶ TopCat.of S' := TopCat.ofHom ⟨fun v => ⟨old v.1, hmem v⟩,
    ((old.continuousOn.comp_continuous continuous_subtype_val
      fun v => hφU v.2).subtype_mk _)⟩ with he
  have hei : Injective e := fun a b h =>
    Subtype.ext (old.injOn (hφU a.2) (hφU b.2) (congrArg Subtype.val h))
  set jS : TopCat.of S ⟶ M₁.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hjS
  have hjSi : Injective jS := Subtype.val_injective
  set jS' : TopCat.of S' ⟶ M.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hjS'
  have hjS'i : Injective jS' := Subtype.val_injective
  set jU : TopCat.of U ⟶ M₁.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hjU
  have hjUi : Injective jU := Subtype.val_injective
  set F : TopCat.of U ⟶ M.space := TopCat.ofHom ⟨f, hfe.continuous⟩ with hF
  have hFi : Injective F := hfe.injective
  have hSU : ∀ v : S, v.1 ∈ U := fun v => by
    change v.1 ∈ (U : Set M₁.space)
    rw [hU]
    exact hφU v.2
  set ι : TopCat.of S ⟶ TopCat.of U := TopCat.ofHom ⟨fun v => ⟨v.1, hSU v⟩,
    continuous_subtype_val.subtype_mk _⟩ with hι
  have hιi : Injective ι := fun a b h => Subtype.ext (congrArg (fun q : U => q.1) h)
  obtain ⟨d, hd1, hd2⟩ := hor ⟨x, hxU⟩
  have hs : Small.{0} M₁.space := inferInstance
  have h1 : injectiveLocalHomologyMap ι hιi ⟨x, hx⟩ n c = d := by
    refine injective_localHomologyMap_opens U jU (fun _ => rfl) hjUi ⟨x, hxU⟩ n ?_
    refine Eq.trans ?_ hd1.symm
    exact (injectiveLocalHomologyMap_comp ι jU hιi hjUi hjSi ⟨x, hx⟩ n c).trans hc1
  have h2 : injectiveLocalHomologyMap jS' hjS'i (e ⟨x, hx⟩) n
      (injectiveLocalHomologyMap e hei ⟨x, hx⟩ n c) =
      localIntegralHomologyMap M.space (old x) n M.fundamentalClass := by
    have hfx : f ⟨x, hxU⟩ = old x := hf _
    have a1 := injectiveLocalHomologyMap_comp e jS' hei hjS'i
      (show Injective (e ≫ jS') from hjS'i.comp hei) ⟨x, hx⟩ n c
    have a2 := injectiveLocalHomologyMap_comp ι F hιi hFi
      (show Injective (ι ≫ F) from hFi.comp hιi) ⟨x, hx⟩ n c
    have a3 : ι ≫ F = e ≫ jS' := TopCat.hom_ext (ContinuousMap.ext fun v => hf _)
    have a4 := injectiveLocalHomologyMap_heq a3 (hFi.comp hιi) (hjS'i.comp hei) ⟨x, hx⟩ n c
    have a5 : HEq (injectiveLocalHomologyMap F hFi (ι ⟨x, hx⟩) n
        (injectiveLocalHomologyMap ι hιi ⟨x, hx⟩ n c))
        (localIntegralHomologyMap M.space (old x) n M.fundamentalClass) := by
      rw [h1]
      refine (heq_of_eq hd2).trans ?_
      change HEq (localIntegralHomologyMap M.space (f ⟨x, hxU⟩) n M.fundamentalClass) _
      rw [hfx]
    exact eq_of_heq ((heq_of_eq a1).trans (a4.symm.trans ((heq_of_eq a2).symm.trans a5)))
  refine ⟨injectiveLocalHomologyMap e hei ⟨x, hx⟩ n c, h2, ?_⟩
  refine HEq.trans ?_ hc2
  set h' : TopCat.of S' ⟶ TopCat.of (ULift.{u} (Fin n → ℝ)) := TopCat.ofHom
    ⟨fun v => ULift.up (ψ v.1 - ψ (old x)), continuous_uliftUp.comp
      ((ψ.continuousOn.comp_continuous continuous_subtype_val fun v => v.2).sub
        continuous_const)⟩ with hh'
  have hh'i : Injective h' := fun a b h => Subtype.ext (ψ.injOn a.2 b.2
    (sub_left_injective (congrArg ULift.down h)))
  set h0 : TopCat.of S ⟶ TopCat.of (ULift.{u} (Fin n → ℝ)) := TopCat.ofHom
    ⟨fun v => ULift.up (φ v.1 - φ x), continuous_uliftUp.comp
      ((φ.continuousOn.comp_continuous continuous_subtype_val fun v => v.2).sub
        continuous_const)⟩ with hh0
  have hh0i : Injective h0 := fun a b h => Subtype.ext (φ.injOn a.2 b.2
    (sub_left_injective (congrArg ULift.down h)))
  have b1 := injectiveLocalHomologyMap_comp e h' hei hh'i
    (show Injective (e ≫ h') from hh'i.comp hei) ⟨x, hx⟩ n c
  have b2 : e ≫ h' = h0 := by
    refine TopCat.hom_ext (ContinuousMap.ext fun v => ?_)
    change ULift.up (φ (old.symm (old v.1)) - φ (old.symm (old x))) = ULift.up (φ v.1 - φ x)
    rw [old.left_inv (hφU v.2), old.left_inv hxo]
  exact (heq_of_eq b1).trans (injectiveLocalHomologyMap_heq b2 (hh'i.comp hei) hh0i ⟨x, hx⟩ n c)

end Novikov.HomotopySphere
