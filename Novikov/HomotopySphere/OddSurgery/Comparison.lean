module

public import Novikov.IntegralSingularComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Simplicial

namespace Novikov.HomotopySphere.OddSurgery

open OAI.Topology.SingularHomology

universe u

variable {R : Type} [CommRing R]

def simplexEquiv (X : TopCat.{u}) (n : ℕ) :
    (TopCat.toSSet.obj X) _⦋n⦌ ≃ SingularSimplex X n :=
  (X.toSSetObjEquiv (op ⦋n⦌)).trans
    ((singularFunctionSimplexHomeomorph n).continuousMapCongr (Homeomorph.refl X))

lemma simplexEquiv_face (X : TopCat.{u}) (n : ℕ) (i : Fin (n + 2))
    (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    simplexEquiv X n ((TopCat.toSSet.obj X).δ i s) =
      (simplexEquiv X (n + 1) s).comp (facet i) := by
  apply ContinuousMap.ext
  intro t
  obtain ⟨t, rfl⟩ := (singularFunctionSimplexHomeomorph n).surjective t
  change X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i s)
      ((singularFunctionSimplexHomeomorph n).symm (singularFunctionSimplexHomeomorph n t)) =
    X.toSSetObjEquiv _ s ((singularFunctionSimplexHomeomorph (n + 1)).symm
      (facet i (singularFunctionSimplexHomeomorph n t)))
  rw [Homeomorph.symm_apply_apply, TopCat.toSSetObjEquiv_δ_apply,
    ← singularFunctionSimplexHomeomorph_face, Homeomorph.symm_apply_apply]

def modelOf (A : Complex.{u} R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (A.M n)) (fun n => ModuleCat.ofHom (A.d n)) fun n => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact A.d_sq n x

lemma modelOf_d (A : Complex.{u} R) (n : ℕ) :
    (modelOf A).d (n + 1) n = ModuleCat.ofHom (A.d n) := by
  simp [modelOf]

abbrev chainModel (X : Type u) [TopologicalSpace X] : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  modelOf (singularComplex ℤ X)

def toModel (X : TopCat.{u}) (n : ℕ) :
    (integralSingularChainFunctor.obj X).X n ⟶ ModuleCat.of ℤ (Chains ℤ X n) :=
  Sigma.desc fun s : (TopCat.toSSet.obj X) _⦋n⦌ =>
    ModuleCat.ofHom ((Finsupp.lsingle (simplexEquiv X n s)).comp ULift.moduleEquiv.toLinearMap)

def ofModel (X : TopCat.{u}) (n : ℕ) :
    ModuleCat.of ℤ (Chains ℤ X n) ⟶ (integralSingularChainFunctor.obj X).X n :=
  ModuleCat.ofHom (Finsupp.linearCombination ℤ fun s : SingularSimplex X n =>
    (TopCat.toSSet.obj X).ιChainComplex ((simplexEquiv X n).symm s)
      (R := integralCoefficient) (ULift.up 1))

lemma toModel_ι_apply (X : TopCat.{u}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) (a : ℤ) :
    toModel X n ((TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient) (ULift.up a)) =
      Finsupp.single (simplexEquiv X n s) a :=
  ConcreteCategory.congr_hom (show
    (TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient) ≫ toModel X n =
      ModuleCat.ofHom ((Finsupp.lsingle (simplexEquiv X n s)).comp
        ULift.moduleEquiv.toLinearMap) from Sigma.ι_comp_desc _ _) (ULift.up a)

lemma ofModel_single (X : TopCat.{u}) (n : ℕ) (s : SingularSimplex X n) (a : ℤ) :
    ofModel X n (Finsupp.single s a) = (TopCat.toSSet.obj X).ιChainComplex
      ((simplexEquiv X n).symm s) (R := integralCoefficient) (ULift.up a) := by
  change Finsupp.linearCombination ℤ (fun t : SingularSimplex X n =>
    (TopCat.toSSet.obj X).ιChainComplex ((simplexEquiv X n).symm t)
      (R := integralCoefficient) (ULift.up 1)) (Finsupp.single s a) = _
  rw [Finsupp.linearCombination_single]
  let f := ((TopCat.toSSet.obj X).ιChainComplex ((simplexEquiv X n).symm s)
    (R := integralCoefficient)).hom
  have h : a • (ULift.up (1 : ℤ) : ULift.{u} ℤ) = ULift.up a := ULift.ext (by simp)
  exact (f.map_smul a (ULift.up 1)).symm.trans (congrArg f h)

def degreeIso (X : TopCat.{u}) (n : ℕ) :
    (integralSingularChainFunctor.obj X).X n ≅ ModuleCat.of ℤ (Chains ℤ X n) where
  hom := toModel X n
  inv := ofModel X n
  hom_inv_id := by
    apply SSet.chainComplex_hom_ext
    intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a⟩
    change ofModel X n (toModel X n
      ((TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient) (ULift.up a))) =
      (TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient) (ULift.up a)
    rw [toModel_ι_apply, ofModel_single, Equiv.symm_apply_apply]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change toModel X n (ofModel X n c) = c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd =>
      exact ((toModel X n).hom.map_add _ _ ▸ congrArg (toModel X n)
        ((ofModel X n).hom.map_add c d)).trans (congrArg₂ (· + ·) hc hd)
    | single s a =>
      rw [ofModel_single, toModel_ι_apply, Equiv.apply_symm_apply]

lemma toModel_boundary (X : TopCat.{u}) (n : ℕ) :
    toModel X (n + 1) ≫ ModuleCat.ofHom (Chains.boundary ℤ n) =
      (integralSingularChainFunctor.obj X).d (n + 1) n ≫ toModel X n := by
  apply SSet.chainComplex_hom_ext
  intro s
  change ((TopCat.toSSet.obj X).ιChainComplex s ≫ toModel X (n + 1)) ≫
    ModuleCat.ofHom (Chains.boundary ℤ n) =
    ((TopCat.toSSet.obj X).ιChainComplex s ≫
      ((TopCat.toSSet.obj X).chainComplex integralCoefficient).d (n + 1) n) ≫ toModel X n
  rw [show (TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient) ≫ toModel X (n + 1) =
      ModuleCat.ofHom ((Finsupp.lsingle (simplexEquiv X (n + 1) s)).comp
        ULift.moduleEquiv.toLinearMap) from Sigma.ι_comp_desc _ _, SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a⟩
  change Chains.boundary ℤ n (Finsupp.single (simplexEquiv X (n + 1) s) a) = _
  rw [show (Finsupp.single (simplexEquiv X (n + 1) s) a : Chains ℤ X (n + 1)) =
      a • Chains.generator (simplexEquiv X (n + 1) s) by simp [Chains.generator]]
  rw [map_smul, Chains.boundary_generator]
  simp only [Finset.smul_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  change a • ((-1 : ℤ) ^ i.val •
      Chains.generator ((simplexEquiv X (n + 1) s).comp (facet i))) =
    (-1 : ℤ) ^ i.val • toModel X n ((TopCat.toSSet.obj X).ιChainComplex
      ((TopCat.toSSet.obj X).δ i s) (R := integralCoefficient) (ULift.up a))
  rw [toModel_ι_apply, simplexEquiv_face, smul_comm]
  simp [Chains.generator]

def chainIso (X : TopCat.{u}) : integralSingularChainFunctor.obj X ≅ chainModel X :=
  HomologicalComplex.Hom.isoOfComponents (degreeIso X) (by
    intro i j hij
    obtain rfl : i = j + 1 := by simpa [eq_comm] using hij
    rw [modelOf_d]
    exact toModel_boundary X j)

def modelMap {A B : Complex.{u} R} (f : ChainMap A B) : modelOf A ⟶ modelOf B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (f.f n)) (by
    intro n
    simp only [modelOf, ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (f.comm n x).symm)

abbrev chainModelMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    chainModel X ⟶ chainModel Y :=
  modelMap (inducedMap ℤ f)

lemma chainIso_natural {X Y : TopCat.{u}} (f : X ⟶ Y) :
    integralSingularChainFunctor.map f ≫ (chainIso Y).hom =
      (chainIso X).hom ≫ chainModelMap f.hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply SSet.chainComplex_hom_ext
  intro s
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a⟩
  change toModel Y n
      ((SSet.chainComplexMap (TopCat.toSSet.map f) integralCoefficient).f n
        ((TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient) (ULift.up a))) =
    Chains.push ℤ f.hom n (toModel X n
      ((TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient) (ULift.up a)))
  have hs := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj X)
    (TopCat.toSSet.obj Y) (TopCat.toSSet.map f) s (R := integralCoefficient)) (ULift.up a)
  rw [show (SSet.chainComplexMap (TopCat.toSSet.map f) integralCoefficient).f n
      ((TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient) (ULift.up a)) =
    (TopCat.toSSet.obj Y).ιChainComplex ((TopCat.toSSet.map f).app _ s)
      (R := integralCoefficient) (ULift.up a) from hs]
  rw [toModel_ι_apply, toModel_ι_apply,
    show simplexEquiv Y n ((TopCat.toSSet.map f).app _ s) = f.hom.comp (simplexEquiv X n s) from
      ContinuousMap.ext fun t => rfl]
  simp [Chains.push, Chains.linearExtend, Chains.generator]

variable (A B : Complex.{u} R) (n : ℕ)

abbrev modelShortComplex : ShortComplex (ModuleCat.{u} R) := (modelOf A).sc' (n + 1) n (n - 1)

lemma ker_modelShortComplex :
    LinearMap.ker (modelShortComplex A n).g.hom = A.cycles n := by
  cases n with
  | zero =>
    change LinearMap.ker ((modelOf A).d 0 0).hom = ⊤
    rw [HomologicalComplex.shape _ 0 0 (by simp), ModuleCat.hom_zero, LinearMap.ker_zero]
  | succ n =>
    change LinearMap.ker ((modelOf A).d (n + 1) n).hom = LinearMap.ker (A.d n)
    rw [modelOf_d]
    rfl

def cyclesEquiv : LinearMap.ker (modelShortComplex A n).g.hom ≃ₗ[R] A.cycles n :=
  LinearEquiv.ofEq _ _ (ker_modelShortComplex A n)

lemma map_range_modelShortComplex :
    (LinearMap.range (modelShortComplex A n).moduleCatToCycles).map
      (cyclesEquiv A n).toLinearMap =
      A.boundariesInCycles n := by
  have h (y : A.M (n + 1)) : (modelOf A).d (n + 1) n y = A.d n y := by
    rw [modelOf_d]
    rfl
  ext z
  constructor
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, (h y).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨(modelShortComplex A n).moduleCatToCycles y, ⟨y, rfl⟩, ?_⟩
    apply Subtype.ext
    exact (h y).trans hy

abbrev modelIso' : (modelOf A).homology n ≅ (modelShortComplex A n).homology :=
  ShortComplex.homologyMapIso ((modelOf A).isoSc' (c := ComplexShape.down ℕ)
    (n + 1) n (n - 1) (by simp) (by cases n <;> simp))

def modelHomologyEquiv : (modelOf A).homology n ≃ₗ[R] A.Homology n :=
  (modelIso' A n).toLinearEquiv.trans
    ((modelShortComplex A n).moduleCatHomologyIso.toLinearEquiv.trans
      (Submodule.Quotient.equiv _ _ (cyclesEquiv A n)
        (map_range_modelShortComplex A n)))

def modelClass : LinearMap.ker (modelShortComplex A n).g.hom →ₗ[R] (modelOf A).homology n :=
  (modelIso' A n).inv.hom.comp
    ((modelShortComplex A n).moduleCatHomologyIso.inv.hom.comp
      (LinearMap.range (modelShortComplex A n).moduleCatToCycles).mkQ)

lemma modelClass_surjective : Function.Surjective (modelClass A n) :=
  (modelIso' A n).toLinearEquiv.symm.surjective.comp
    ((modelShortComplex A n).moduleCatHomologyIso.toLinearEquiv.symm.surjective.comp
      (Submodule.mkQ_surjective _))

lemma modelHomologyEquiv_class (z : LinearMap.ker (modelShortComplex A n).g.hom) :
    modelHomologyEquiv A n (modelClass A n z) =
      A.cycleClass z.1 (ker_modelShortComplex A n ▸ z.2) := by
  let e := modelIso' A n
  let e' := (modelShortComplex A n).moduleCatHomologyIso
  let q := (LinearMap.range (modelShortComplex A n).moduleCatToCycles).mkQ z
  have h₁ : e.hom (e.inv (e'.inv q)) = e'.inv q := ConcreteCategory.congr_hom e.inv_hom_id _
  have h₂ : e'.hom (e'.inv q) = q := ConcreteCategory.congr_hom e'.inv_hom_id _
  change Submodule.Quotient.equiv _ _ (cyclesEquiv A n)
    (map_range_modelShortComplex A n) (e'.hom (e.hom (e.inv (e'.inv q)))) = _
  rw [h₁, h₂]
  rfl

variable {A B n}

set_option backward.isDefEq.respectTransparency false in
lemma modelClass_natural (f : ChainMap A B) (z : LinearMap.ker (modelShortComplex A n).g.hom)
    (h : f.f n z.1 ∈ LinearMap.ker (modelShortComplex B n).g.hom) :
    HomologicalComplex.homologyMap (modelMap f) n (modelClass A n z) =
      modelClass B n ⟨f.f n z.1, h⟩ := by
  let φ : modelShortComplex A n ⟶ modelShortComplex B n :=
    (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) (ComplexShape.down ℕ)
      (n + 1) n (n - 1)).map (modelMap f)
  let eX := modelIso' A n
  let eY := modelIso' B n
  have hn : HomologicalComplex.homologyMap (modelMap f) n ≫ eY.hom =
      eX.hom ≫ ShortComplex.homologyMap φ := by
    have h := (HomologicalComplex.natIsoSc' (ModuleCat.{u} R) (ComplexShape.down ℕ)
      (n + 1) n (n - 1) (by simp) (by cases n <;> simp)).hom.naturality (modelMap f)
    have h' := congrArg (ShortComplex.homologyFunctor (ModuleCat.{u} R)).map h
    simp only [Functor.map_comp] at h'
    exact h'
  have hc : (modelShortComplex A n).moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ =
      ModuleCat.ofHom (φ.τ₂.hom.restrict fun w hw => by
        change (modelShortComplex B n).g.hom (φ.τ₂.hom w) = 0
        have hf := ConcreteCategory.congr_hom φ.comm₂₃ w
        change (modelShortComplex B n).g.hom (φ.τ₂.hom w) =
          φ.τ₃.hom ((modelShortComplex A n).g.hom w) at hf
        rw [LinearMap.mem_ker.mp hw, map_zero] at hf
        exact hf) ≫ (modelShortComplex B n).moduleCatCyclesIso.inv := by
    rw [← cancel_mono (modelShortComplex B n).iCycles]
    simp only [Category.assoc, ShortComplex.cyclesMap_i,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc,
      ShortComplex.moduleCatCyclesIso_inv_iCycles]
    rfl
  have hπ : (modelShortComplex A n).moduleCatCyclesIso.inv ≫ (modelShortComplex A n).homologyπ ≫
      ShortComplex.homologyMap φ =
      ModuleCat.ofHom (φ.τ₂.hom.restrict fun w hw => by
        change (modelShortComplex B n).g.hom (φ.τ₂.hom w) = 0
        have hf := ConcreteCategory.congr_hom φ.comm₂₃ w
        change (modelShortComplex B n).g.hom (φ.τ₂.hom w) =
          φ.τ₃.hom ((modelShortComplex A n).g.hom w) at hf
        rw [LinearMap.mem_ker.mp hw, map_zero] at hf
        exact hf) ≫ (modelShortComplex B n).moduleCatCyclesIso.inv ≫
        (modelShortComplex B n).homologyπ := by
    rw [ShortComplex.homologyπ_naturality, ← Category.assoc, hc, Category.assoc]
  apply eY.toLinearEquiv.injective
  have h₁ := ConcreteCategory.congr_hom hn (modelClass A n z)
  have h₂ : eX.hom (modelClass A n z) = (modelShortComplex A n).moduleCatHomologyIso.inv
      ((LinearMap.range (modelShortComplex A n).moduleCatToCycles).mkQ z) :=
    ConcreteCategory.congr_hom eX.inv_hom_id _
  have h₃ : eY.hom (modelClass B n ⟨f.f n z.1, h⟩) =
      (modelShortComplex B n).moduleCatHomologyIso.inv
        ((LinearMap.range (modelShortComplex B n).moduleCatToCycles).mkQ
          ⟨f.f n z.1, h⟩) :=
    ConcreteCategory.congr_hom eY.inv_hom_id _
  change eY.hom (HomologicalComplex.homologyMap (modelMap f) n (modelClass A n z)) =
    eY.hom (modelClass B n ⟨f.f n z.1, h⟩)
  change eY.hom (HomologicalComplex.homologyMap (modelMap f) n (modelClass A n z)) =
    ShortComplex.homologyMap φ (eX.hom (modelClass A n z)) at h₁
  rw [h₁, h₂, h₃]
  exact ConcreteCategory.congr_hom hπ z

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
def homologyEquiv (n : ℕ) : integralHomology (TopCat.of X) n ≃ₗ[ℤ] Homology ℤ X n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).mapIso
    (chainIso (TopCat.of X))).toLinearEquiv.trans (modelHomologyEquiv (singularComplex ℤ X) n)

lemma homologyEquiv_natural (f : C(X, Y)) (n : ℕ) (a : integralHomology (TopCat.of X) n) :
    homologyEquiv Y n (integralHomologyMap (TopCat.ofHom f) n a) =
      Homology.map ℤ f n (homologyEquiv X n a) := by
  have hc := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (chainIso_natural (TopCat.ofHom f))
  simp only [HomologicalComplex.homologyMap_comp] at hc
  have ha := ConcreteCategory.congr_hom hc a
  change modelHomologyEquiv (singularComplex ℤ Y) n
      (HomologicalComplex.homologyMap (chainIso (TopCat.of Y)).hom n
        (HomologicalComplex.homologyMap (integralSingularChainFunctor.map (TopCat.ofHom f)) n a)) =
    Homology.map ℤ f n (modelHomologyEquiv (singularComplex ℤ X) n
      (HomologicalComplex.homologyMap (chainIso (TopCat.of X)).hom n a))
  change HomologicalComplex.homologyMap (chainIso (TopCat.of Y)).hom n
      (HomologicalComplex.homologyMap (integralSingularChainFunctor.map (TopCat.ofHom f)) n a) =
    HomologicalComplex.homologyMap (chainModelMap f) n
      (HomologicalComplex.homologyMap (chainIso (TopCat.of X)).hom n a) at ha
  rw [ha]
  obtain ⟨z, hz⟩ := modelClass_surjective (singularComplex ℤ X) n
    (HomologicalComplex.homologyMap (chainIso (TopCat.of X)).hom n a)
  rw [← hz]
  have hz' : (inducedMap ℤ f).f n z.1 ∈
      LinearMap.ker (modelShortComplex (singularComplex ℤ Y) n).g.hom := by
    rw [ker_modelShortComplex]
    exact (inducedMap ℤ f).maps_cycles (ker_modelShortComplex (singularComplex ℤ X) n ▸ z.2)
  rw [modelClass_natural (inducedMap ℤ f) z hz', modelHomologyEquiv_class,
    modelHomologyEquiv_class]
  rfl

end Novikov.HomotopySphere.OddSurgery
