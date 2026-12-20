module

public import Novikov.UniversalTopPontryagin
public import Novikov.SimplicialKunnethNaturality
public import Novikov.SimplicialCohomologyNaturality
public import Novikov.RelativeSubspaceTransition
public import Novikov.IntegralRelativeCrossProduct
public import Novikov.SmallSingularChains
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex TensorProduct
open scoped Simplicial Matrix

namespace Novikov.PontryaginDef

def freeHomologyMap {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) :
    (freeSimplicialComplex S).homology n →ₗ[ℚ] (freeSimplicialComplex T).homology n :=
  (HomologicalComplex.homologyMap (freeSimplicialComplexMap f) n).hom

theorem freeHomologyMap_comp_apply {S T U : SSet.{0}} (f : S ⟶ T) (g : T ⟶ U) (n : ℕ)
    (x : (freeSimplicialComplex S).homology n) :
    freeHomologyMap (f ≫ g) n x=freeHomologyMap g n (freeHomologyMap f n x) := by
  unfold freeHomologyMap
  rw [freeSimplicialComplexMap_comp,HomologicalComplex.homologyMap_comp]
  rfl

theorem freeHomologyMap_id_apply (S : SSet.{0}) (n : ℕ) (x : (freeSimplicialComplex S).homology n) :
    freeHomologyMap (𝟙 S) n x=x := by
  unfold freeHomologyMap
  rw [freeSimplicialComplexMap_identity,HomologicalComplex.homologyMap_id]
  rfl

theorem freeHomologyMap_homotopy {S T : SSet.{0}} {f g : S ⟶ T} (H : SSet.Homotopy f g) (n : ℕ) :
    freeHomologyMap f n=freeHomologyMap g n := by
  have h (u : S ⟶ T) : HomologicalComplex.homologyMap (freeSimplicialComplexMap u) n =
      HomologicalComplex.homologyMap (simpChainFreeComplexIso S).inv n ≫
        HomologicalComplex.homologyMap (SSet.chainComplexMap u rationalCoefficient.{0}) n ≫
          HomologicalComplex.homologyMap (simpChainFreeComplexIso T).hom n := by
    rw [←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp]
    congr 1
    rw [simpChainFreeComplexIso_natural,Iso.inv_hom_id_assoc]
  have hh : HomologicalComplex.homologyMap (SSet.chainComplexMap f rationalCoefficient.{0}) n =
      HomologicalComplex.homologyMap (SSet.chainComplexMap g rationalCoefficient.{0}) n :=
    H.congr_homologyMap rationalCoefficient.{0} n
  unfold freeHomologyMap
  rw [h f,h g,hh]

theorem freeHomology_sequence_surjective (F : ℕ → SSet.{0}) (f : ∀ d, F d ⟶ F (d+1))
    (hf : ∀ d (q : ℕ), Function.Injective (fun a : (F d) _⦋q⦌ => (f d).app _ a)) (q : ℕ)
    (z : (freeSimplicialComplex (colimit (Functor.ofSequence f))).homology q) :
    ∃ (d : ℕ) (x : (freeSimplicialComplex (F d)).homology q),
      freeHomologyMap (colimit.ι (Functor.ofSequence f) d) q x=z := by
  let K := Functor.ofSequence f
  have hstage (p : ℕ) (a : (colimit K) _⦋p⦌) :
      ∃ (d : ℕ) (b : (F d) _⦋p⦌), (colimit.ι K d).app _ b=a := by
    let E := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋p⦌)
    exact Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves E (colimit.isColimit K)) a
  have hmap (p d e : ℕ) (g : d ⟶ e) :
      Function.Injective (fun a : (K.obj d) _⦋p⦌ => (K.map g).app _ a) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (leOfHom g)
    subst e
    induction k with
    | zero =>
      have hg : g=𝟙 d := Subsingleton.elim _ _
      intro a b h
      rw [hg,K.map_id] at h
      exact h
    | succ k ih =>
      let g₁ : d ⟶ d+k := homOfLE (Nat.le_add_right d k)
      let g₂ : d+k ⟶ d+k+1 := homOfLE (Nat.le_add_right (d+k) 1)
      have hg : g=g₁ ≫ g₂ := Subsingleton.elim _ _
      have hs : K.map g₂=f (d+k) := Functor.ofSequence_map_homOfLE_succ _ _
      intro a b h
      rw [hg,K.map_comp,hs] at h
      exact ih g₁ (hf _ _ h)
  have hinj (p d : ℕ) : Function.Injective (fun a : (F d) _⦋p⦌ => (colimit.ι K d).app _ a) := by
    let E := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋p⦌)
    let hc := isColimitOfPreserves E (colimit.isColimit K)
    intro a b hab
    obtain ⟨e,g,h⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc a b).mp hab
    exact hmap p d e g h
  have htransport (p d e : ℕ) (g : d ⟶ e) (a : freeSimplicialChain (F d) p) :
      freeSimplicialMap (colimit.ι K e) p (freeSimplicialMap (K.map g) p a)=
        freeSimplicialMap (colimit.ι K d) p a := by
    exact (freeSimplicialMap_comp (K.map g) (colimit.ι K e) p a).symm.trans
      (congrArg (fun m : K.obj d ⟶ colimit K => freeSimplicialMap m p a) (colimit.w K g))
  have hchain (p : ℕ) (c : freeSimplicialChain (colimit K) p) :
      ∃ (d : ℕ) (a : freeSimplicialChain (F d) p), freeSimplicialMap (colimit.ι K d) p a=c := by
    induction c using Finsupp.induction_linear with
    | zero => exact ⟨0,0,map_zero _⟩
    | single x c =>
      obtain ⟨d,y,rfl⟩ := hstage p x
      exact ⟨d,Finsupp.single y c,freeSimplicialMap_single _ _ _ _⟩
    | add a b ha hb =>
      obtain ⟨d,x,rfl⟩ := ha
      obtain ⟨e,y,rfl⟩ := hb
      let g₁ : d ⟶ max d e := homOfLE (le_max_left _ _)
      let g₂ : e ⟶ max d e := homOfLE (le_max_right _ _)
      let x' : freeSimplicialChain (F (max d e)) p := freeSimplicialMap (K.map g₁) p x
      let y' : freeSimplicialChain (F (max d e)) p := freeSimplicialMap (K.map g₂) p y
      exact ⟨max d e,x'+y',(map_add (freeSimplicialMap (colimit.ι K (max d e)) p) x' y').trans
        (congrArg₂ (·+·) (htransport p _ _ g₁ x) (htransport p _ _ g₂ y))⟩
  obtain ⟨w,rfl⟩ := chainClass_surjective (freeSimplicialComplex (colimit K)) q z
  obtain ⟨d,x,hx⟩ := hchain q w.val
  let C := freeSimplicialComplex (F d)
  let D := freeSimplicialComplex (colimit K)
  let G := freeSimplicialComplexMap (colimit.ι K d)
  have hG : G.f q x=w.val := hx
  have hw : D.d q (q-1) w.val=0 := LinearMap.mem_ker.mp w.property
  have hchaininj : Function.Injective (freeSimplicialMap (colimit.ι K d) (q-1)) := by
    intro a b h
    have he (c : freeSimplicialChain (F d) (q-1)) : freeSimplicialMap (colimit.ι K d) (q-1) c=
        Finsupp.mapDomain (fun s : (F d) _⦋q-1⦌ => (colimit.ι K d).app _ s) c :=
      freeSimplicialMap_eq_mapDomain _ _ _
    exact Finsupp.mapDomain_injective (hinj (q-1) d) ((he a).symm.trans (h.trans (he b)))
  have hxc : (chainDegreeShortComplex C q).g.hom x=0 := by
    change C.d q (q-1) x=0
    apply hchaininj
    change G.f (q-1) (C.d q (q-1) x)=G.f (q-1) 0
    rw [map_zero]
    have he := ConcreteCategory.congr_hom (G.comm q (q-1)) x
    change D.d q (q-1) (G.f q x)=G.f (q-1) (C.d q (q-1) x) at he
    exact he.symm.trans ((congrArg (fun z => D.d q (q-1) z) hG).trans hw)
  let u : LinearMap.ker (chainDegreeShortComplex C q).g.hom := ⟨x,LinearMap.mem_ker.mpr hxc⟩
  refine ⟨d,chainClass C q u,?_⟩
  change HomologicalComplex.homologyMap G q (chainClass C q u)=_
  exact (chainClass_natural G q u).trans (congrArg (chainClass D q) (Subtype.ext hG))

theorem simplicialCycleMap_class {S T : SSet.{0}} (f : S ⟶ T) (p : ℕ) (a : simplicialCycles S p) :
    chainClass (freeSimplicialComplex T) p (simplicialCycleMap f p a)=
      freeHomologyMap f p (chainClass (freeSimplicialComplex S) p a) := by
  unfold simplicialCycleMap freeHomologyMap
  exact (chainClass_natural (freeSimplicialComplexMap f) p a).symm

theorem singleObj_functor_ext {J : Type*} [Category J] {G : Type*} [Monoid G] {F F' : J ⥤ SingleObj G}
    (h : ∀ (i j : J) (u : i ⟶ j), (show G from F.map u)=(show G from F'.map u)) : F=F' := by
  have e (a b : SingleObj G) (hab : a=b) : (eqToHom hab : a ⟶ b)=(show a ⟶ b from (1 : G)) := by
    cases hab
    rfl
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j u => ?_)
  simp only [e]
  change (show G from F.map u)=1*(show G from F'.map u)*1
  rw [one_mul,mul_one]
  exact h i j u

section Classifying

variable {A A' B B' : Type} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B]
  [TopologicalSpace B'] [Monoid A] [Monoid A'] [Monoid B] [Monoid B']
  [ContinuousMul A] [ContinuousMul A'] [ContinuousMul B] [ContinuousMul B']

abbrev monoidClassifying (A : Type) [TopologicalSpace A] [Monoid A] [ContinuousMul A] : SSet.{0} :=
  simplicialMonoidClassifyingSpace (singularTopologicalMonoid A)

def monoidClassifyingMap (f : A →ₜ* B) : monoidClassifying A ⟶ monoidClassifying B :=
  simplicialMonoidClassifyingSpace_map (singularTopologicalMonoid_map f.toMonoidHom f.continuous_toFun)

theorem monoidClassifyingMap_comp (f : A →ₜ* A') (g : A' →ₜ* B) :
    monoidClassifyingMap (g.comp f)=monoidClassifyingMap f ≫ monoidClassifyingMap g := by
  unfold monoidClassifyingMap
  rw [←simplicialMonoidClassifyingSpace_map_comp,←singularTopologicalMonoid_map_comp]
  rfl

theorem monoidClassifyingMap_id : monoidClassifyingMap (ContinuousMonoidHom.id A)=𝟙 _ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

abbrev classifyingSimplex (A : Type) [TopologicalSpace A] [Monoid A] [ContinuousMul A]
    (n : SimplexCategory) := ComposableArrows (SingleObj C(SimplexWeight n,A)) n.len

def asClassifyingSimplex {n : SimplexCategory} (x : (monoidClassifying A).obj (op n)) :
    classifyingSimplex A n :=
  x

def trivialClassifyingSimplex (A : Type) [TopologicalSpace A] [Monoid A] [ContinuousMul A]
    (n : SimplexCategory) : (monoidClassifying A).obj (op n) :=
  show classifyingSimplex A n from (Functor.const (Fin (n.len+1))).obj (SingleObj.star _)

theorem monoidClassifyingMap_one_app (n : SimplexCategory) (x : (monoidClassifying A).obj (op n)) :
    (monoidClassifyingMap (1 : A →ₜ* B)).app (op n) x=trivialClassifyingSimplex B n := by
  change (_ : classifyingSimplex B n)=(Functor.const (Fin (n.len+1))).obj (SingleObj.star _)
  refine singleObj_functor_ext (fun i j u => ?_)
  rfl

theorem trivialClassifyingSimplex_face (n : ℕ) (i : Fin (n+2)) :
    (monoidClassifying A).δ i (trivialClassifyingSimplex A ⦋n+1⦌)=trivialClassifyingSimplex A ⦋n⦌ := by
  change (_ : classifyingSimplex A ⦋n⦌)=(Functor.const (Fin (n+1))).obj (SingleObj.star _)
  refine singleObj_functor_ext (fun i j u => ?_)
  rfl

theorem classifyingSimplex_vertex (x : (monoidClassifying A).obj (op ⦋0⦌)) :
    x=trivialClassifyingSimplex A ⦋0⦌ := by
  change (asClassifyingSimplex x : classifyingSimplex A ⦋0⦌)=(Functor.const (Fin 1)).obj (SingleObj.star _)
  refine singleObj_functor_ext (fun i j u => ?_)
  have h : i=j := Subsingleton.elim (α:=Fin 1) i j
  subst j
  have hu : u=𝟙 i := Subsingleton.elim _ _
  rw [hu,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  rfl

theorem monoidClassifyingMap_vertex (f g : A →ₜ* B) (n : ℕ) (hn : n=0)
    (x : (freeSimplicialComplex (monoidClassifying A)).homology n) :
    freeHomologyMap (monoidClassifyingMap f) n x=freeHomologyMap (monoidClassifyingMap g) n x := by
  subst n
  obtain ⟨w,rfl⟩ := chainClass_surjective (freeSimplicialComplex (monoidClassifying A)) 0 x
  rw [←simplicialCycleMap_class,←simplicialCycleMap_class]
  congr 1
  apply Subtype.ext
  change freeSimplicialMap (monoidClassifyingMap f) 0 w.1=freeSimplicialMap (monoidClassifyingMap g) 0 w.1
  have h : (fun c : freeSimplicialChain (monoidClassifying A) 0 => freeSimplicialMap (monoidClassifyingMap f) 0 c)=
      (fun c => freeSimplicialMap (monoidClassifyingMap g) 0 c) := by
    funext c
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | single s r =>
      rw [freeSimplicialMap_single,freeSimplicialMap_single,
        classifyingSimplex_vertex ((monoidClassifyingMap f).app _ s),
        classifyingSimplex_vertex ((monoidClassifyingMap g).app _ s)]
  exact congrFun h w.1

theorem monoidClassifyingMap_one_chain (n : ℕ) (w : freeSimplicialChain (monoidClassifying A) n) :
    ∃ s : ℚ, freeSimplicialMap (monoidClassifyingMap (1 : A →ₜ* B)) n w=
      Finsupp.single (trivialClassifyingSimplex B ⦋n⦌) s := by
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0,by rw [map_zero,Finsupp.single_zero]⟩
  | add a b ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    exact ⟨s+t,by rw [map_add,hs,ht,Finsupp.single_add]⟩
  | single x r =>
    refine ⟨r,?_⟩
    rw [freeSimplicialMap_single,monoidClassifyingMap_one_app]

theorem monoidClassifyingMap_one_succ (n : ℕ)
    (x : (freeSimplicialComplex (monoidClassifying A)).homology (n+1)) :
    freeHomologyMap (monoidClassifyingMap (1 : A →ₜ* B)) (n+1) x=0 := by
  obtain ⟨w,rfl⟩ := chainClass_surjective (freeSimplicialComplex (monoidClassifying A)) (n+1) x
  rw [←simplicialCycleMap_class,chainClass_zero_iff_boundary]
  obtain ⟨s,hs⟩ := monoidClassifyingMap_one_chain (A:=A) (B:=B) (n+1) w.1
  have hz : freeSimplicialBoundary (monoidClassifying B) n
      (freeSimplicialMap (monoidClassifyingMap (1 : A →ₜ* B)) (n+1) w.1)=0 := by
    have h := LinearMap.mem_ker.mp (simplicialCycleMap (monoidClassifyingMap (1 : A →ₜ* B)) (n+1) w).2
    change (freeSimplicialComplex (monoidClassifying B)).d (n+1) n
      (freeSimplicialMap (monoidClassifyingMap (1 : A →ₜ* B)) (n+1) w.1)=0 at h
    rw [freeSimplicialComplex_d] at h
    exact h
  rw [hs,freeSimplicialBoundary_single] at hz
  simp only [trivialClassifyingSimplex_face] at hz
  rw [←Finset.sum_smul,Fin.sum_neg_one_pow] at hz
  by_cases hn : Even n
  · refine ⟨Finsupp.single (trivialClassifyingSimplex B ⦋n+2⦌) s,?_⟩
    change (freeSimplicialComplex (monoidClassifying B)).d (n+2) (n+1)
      (Finsupp.single (trivialClassifyingSimplex B ⦋n+2⦌) s)=
        freeSimplicialMap (monoidClassifyingMap (1 : A →ₜ* B)) (n+1) w.1
    rw [freeSimplicialComplex_d,hs]
    change freeSimplicialBoundary (monoidClassifying B) (n+1)
      (Finsupp.single (trivialClassifyingSimplex B ⦋n+2⦌) s)=_
    rw [freeSimplicialBoundary_single]
    simp only [trivialClassifyingSimplex_face]
    have ho : ¬Even (n+1+2) := by
      rw [Nat.even_iff] at hn ⊢
      omega
    rw [←Finset.sum_smul,Fin.sum_neg_one_pow,ite_eq_right ho,one_smul]
  · have he : ¬Even (n+2) := by
      rw [Nat.even_iff] at hn ⊢
      omega
    rw [ite_eq_right he,one_smul,Finsupp.single_eq_zero] at hz
    refine ⟨0,?_⟩
    rw [map_zero]
    change (0 : freeSimplicialChain (monoidClassifying B) (n+1))=
      freeSimplicialMap (monoidClassifyingMap (1 : A →ₜ* B)) (n+1) w.1
    rw [hs,hz,Finsupp.single_zero]

def classifyingPairing (A A' : Type) [TopologicalSpace A] [TopologicalSpace A'] [Monoid A] [Monoid A']
    [ContinuousMul A] [ContinuousMul A'] (n : SimplexCategory) :
    SingleObj C(SimplexWeight n,A) × SingleObj C(SimplexWeight n,A') ⥤ SingleObj C(SimplexWeight n,A×A') where
  obj _ := SingleObj.star _
  map u := ContinuousMap.prodMk (show C(SimplexWeight n,A) from u.1) (show C(SimplexWeight n,A') from u.2)
  map_id _ := rfl
  map_comp _ _ := rfl

def classifyingProduct (A A' : Type) [TopologicalSpace A] [TopologicalSpace A'] [Monoid A] [Monoid A']
    [ContinuousMul A] [ContinuousMul A'] :
    simplicialProduct (monoidClassifying A) (monoidClassifying A') ⟶ monoidClassifying (A×A') where
  app n := TypeCat.ofHom fun x =>
    show classifyingSimplex (A×A') n.unop from
      CategoryTheory.Functor.prod' (asClassifyingSimplex x.1) (asClassifyingSimplex x.2) ⋙
        classifyingPairing A A' n.unop
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

def classifyingSum (σ : A × A' →ₜ* B) :
    simplicialProduct (monoidClassifying A) (monoidClassifying A') ⟶ monoidClassifying B :=
  classifyingProduct A A' ≫ monoidClassifyingMap σ

def classifyingDiagonal (S : SSet.{0}) : S ⟶ simplicialProduct S S where
  app _ := TypeCat.ofHom fun x => (x,x)
  naturality _ _ _ := rfl

theorem classifyingSum_diagonal {A₀ : Type} [TopologicalSpace A₀] [Monoid A₀] [ContinuousMul A₀]
    (f : A₀ →ₜ* A) (g : A₀ →ₜ* A') (σ : A × A' →ₜ* B) :
    classifyingDiagonal _ ≫ simplicialProductMap (monoidClassifyingMap f) (monoidClassifyingMap g) ≫
      classifyingSum σ=monoidClassifyingMap (σ.comp (f.prod g)) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

theorem classifyingSum_productMap {A₀ A₀' : Type} [TopologicalSpace A₀] [Monoid A₀] [ContinuousMul A₀]
    [TopologicalSpace A₀'] [Monoid A₀'] [ContinuousMul A₀']
    (f : A₀ →ₜ* A) (g : A₀' →ₜ* A') (σ : A × A' →ₜ* B) :
    simplicialProductMap (monoidClassifyingMap f) (monoidClassifyingMap g) ≫ classifyingSum σ=
      classifyingSum (σ.comp (f.prodMap g)) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

theorem classifyingSum_map (σ : A × A' →ₜ* B) (h : B →ₜ* B') :
    classifyingSum σ ≫ monoidClassifyingMap h=classifyingSum (h.comp σ) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

def classifyingProductHomology (f g : A →ₜ* A) (n : ℕ) :=
  freeHomologyMap (simplicialProductMap (monoidClassifyingMap f) (monoidClassifyingMap g)) n

theorem classifyingProductHomology_comp (f g f' g' : A →ₜ* A) (n : ℕ) (z) :
    classifyingProductHomology f' g' n (classifyingProductHomology f g n z)=
      classifyingProductHomology (f'.comp f) (g'.comp g) n z := by
  unfold classifyingProductHomology
  rw [←freeHomologyMap_comp_apply,monoidClassifyingMap_comp,monoidClassifyingMap_comp]
  rfl

theorem simplicialPureCrossClass_congr {S T : SSet.{0}} (n p q : ℕ) (h : p+q=n)
    (a a' : simplicialCycles S p) (b b' : simplicialCycles T q)
    (ha : chainClass (freeSimplicialComplex S) p a=chainClass (freeSimplicialComplex S) p a')
    (hb : chainClass (freeSimplicialComplex T) q b=chainClass (freeSimplicialComplex T) q b') :
    simplicialPureCrossClass n p q h a b=simplicialPureCrossClass n p q h a' b' := by
  apply (simplicialKunnethEquiv S T n).injective
  rw [simplicialKunneth_pure,simplicialKunneth_pure,ha,hb]

theorem classifyingReducedCross_induction (n : ℕ)
    (P : (freeSimplicialComplex (simplicialProduct (monoidClassifying A) (monoidClassifying A))).homology (n+1) → Prop)
    (h0 : P 0) (ha : ∀ a b, P a → P b → P (a+b))
    (hp : ∀ p q (h : p+q=n+1) (a : simplicialCycles (monoidClassifying A) p)
      (b : simplicialCycles (monoidClassifying A) q), 0<p → 0<q → P (simplicialPureCrossClass (n+1) p q h a b))
    (z : (freeSimplicialComplex (simplicialProduct (monoidClassifying A) (monoidClassifying A))).homology (n+1)) :
    P (z-classifyingProductHomology (ContinuousMonoidHom.id A) 1 (n+1) z-
      classifyingProductHomology 1 (ContinuousMonoidHom.id A) (n+1) z+
      classifyingProductHomology 1 (ContinuousMonoidHom.id A) (n+1)
        (classifyingProductHomology (ContinuousMonoidHom.id A) 1 (n+1) z)) := by
  let E₁ := classifyingProductHomology (1 : A →ₜ* A) (ContinuousMonoidHom.id A) (n+1)
  let E₂ := classifyingProductHomology (ContinuousMonoidHom.id A) (1 : A →ₜ* A) (n+1)
  change P (z-E₂ z-E₁ z+E₁ (E₂ z))
  refine simplicialPureCrossClass_induction (S:=monoidClassifying A) (T:=monoidClassifying A) (n+1)
    (fun z => P (z-E₂ z-E₁ z+E₁ (E₂ z))) ?_ ?_ ?_ z
  · simpa only [map_zero,sub_zero,add_zero] using h0
  · intro a b hA hB
    have he : (a+b)-E₂ (a+b)-E₁ (a+b)+E₁ (E₂ (a+b))=
        (a-E₂ a-E₁ a+E₁ (E₂ a))+(b-E₂ b-E₁ b+E₁ (E₂ b)) := by
      simp only [map_add]
      abel
    rw [he]
    exact ha _ _ hA hB
  · intro p q h a b
    let e := monoidClassifyingMap (1 : A →ₜ* A)
    let i := monoidClassifyingMap (ContinuousMonoidHom.id A)
    have hi (r : ℕ) (c : simplicialCycles (monoidClassifying A) r) :
        chainClass _ r (simplicialCycleMap i r c)=chainClass _ r c := by
      rw [simplicialCycleMap_class]
      change freeHomologyMap (monoidClassifyingMap (ContinuousMonoidHom.id A)) r _=_
      rw [monoidClassifyingMap_id,freeHomologyMap_id_apply]
    have h₁ (r s : ℕ) (hrs : r+s=n+1) (c : simplicialCycles (monoidClassifying A) r)
        (d : simplicialCycles (monoidClassifying A) s) :
        E₁ (simplicialPureCrossClass (n+1) r s hrs c d)=
          simplicialPureCrossClass (n+1) r s hrs (simplicialCycleMap e r c) d :=
      (simplicialPureCrossClass_natural e i (n+1) r s hrs c d).trans
        (simplicialPureCrossClass_congr _ _ _ _ _ _ _ _ rfl (hi s d))
    have h₂ (r s : ℕ) (hrs : r+s=n+1) (c : simplicialCycles (monoidClassifying A) r)
        (d : simplicialCycles (monoidClassifying A) s) :
        E₂ (simplicialPureCrossClass (n+1) r s hrs c d)=
          simplicialPureCrossClass (n+1) r s hrs c (simplicialCycleMap e s d) :=
      (simplicialPureCrossClass_natural i e (n+1) r s hrs c d).trans
        (simplicialPureCrossClass_congr _ _ _ _ _ _ _ _ (hi r c) rfl)
    have hz (r : ℕ) (hr : r=0) (c : simplicialCycles (monoidClassifying A) r) :
        chainClass _ r (simplicialCycleMap e r c)=chainClass _ r c := by
      rw [simplicialCycleMap_class]
      change freeHomologyMap (monoidClassifyingMap (1 : A →ₜ* A)) r _=_
      rw [monoidClassifyingMap_vertex (1 : A →ₜ* A) (ContinuousMonoidHom.id A) r hr,
        monoidClassifyingMap_id,freeHomologyMap_id_apply]
    by_cases hq : q=0
    · have he : E₂ (simplicialPureCrossClass (n+1) p q h a b)=simplicialPureCrossClass (n+1) p q h a b :=
        (h₂ p q h a b).trans (simplicialPureCrossClass_congr _ _ _ _ _ _ _ _ rfl (hz q hq b))
      rw [he,sub_self,zero_sub,neg_add_cancel]
      exact h0
    · by_cases hp0 : p=0
      · have he : ∀ d : simplicialCycles (monoidClassifying A) q,
            E₁ (simplicialPureCrossClass (n+1) p q h a d)=simplicialPureCrossClass (n+1) p q h a d :=
          fun d => (h₁ p q h a d).trans (simplicialPureCrossClass_congr _ _ _ _ _ _ _ _ (hz p hp0 a) rfl)
        have he' : E₁ (E₂ (simplicialPureCrossClass (n+1) p q h a b))=
            E₂ (simplicialPureCrossClass (n+1) p q h a b) := by
          rw [h₂]
          exact he _
        rw [he',he b]
        have hc (c d : (freeSimplicialComplex (simplicialProduct (monoidClassifying A)
            (monoidClassifying A))).homology (n+1)) : c-d-c+d=0 := by abel
        rw [hc]
        exact h0
      · have hv (r : ℕ) (hr : 0<r) (c : simplicialCycles (monoidClassifying A) r) :
            chainClass _ r (simplicialCycleMap e r c)=0 := by
          obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
          rw [simplicialCycleMap_class]
          exact monoidClassifyingMap_one_succ k _
        have hz₁ (c : simplicialCycles (monoidClassifying A) p) (d : simplicialCycles (monoidClassifying A) q)
            (hc : chainClass _ p c=0) : simplicialPureCrossClass (n+1) p q h c d=0 := by
          apply (simplicialKunnethEquiv (monoidClassifying A) (monoidClassifying A) (n+1)).injective
          rw [simplicialKunneth_pure,hc,TensorProduct.zero_tmul,map_zero,map_zero]
        have hz₂ (c : simplicialCycles (monoidClassifying A) p) (d : simplicialCycles (monoidClassifying A) q)
            (hd : chainClass _ q d=0) : simplicialPureCrossClass (n+1) p q h c d=0 := by
          apply (simplicialKunnethEquiv (monoidClassifying A) (monoidClassifying A) (n+1)).injective
          rw [simplicialKunneth_pure,hd,TensorProduct.tmul_zero,map_zero,map_zero]
        have e₁ : E₁ (simplicialPureCrossClass (n+1) p q h a b)=0 := by
          rw [h₁]
          exact hz₁ _ _ (hv p (Nat.pos_of_ne_zero hp0) a)
        have e₂ : E₂ (simplicialPureCrossClass (n+1) p q h a b)=0 := by
          rw [h₂]
          exact hz₂ _ _ (hv q (Nat.pos_of_ne_zero hq) b)
        rw [e₁,e₂,map_zero,sub_zero,sub_zero,add_zero]
        exact hp p q h a b (Nat.pos_of_ne_zero hp0) (Nat.pos_of_ne_zero hq)

theorem classifyingSum_addition (σ : A × A →ₜ* B) (n : ℕ)
    (x : (freeSimplicialComplex (monoidClassifying A)).homology (n+1)) :
    let z := freeHomologyMap (classifyingDiagonal (monoidClassifying A)) (n+1) x
    freeHomologyMap (classifyingSum σ) (n+1)
      (z-classifyingProductHomology (ContinuousMonoidHom.id A) 1 (n+1) z-
        classifyingProductHomology 1 (ContinuousMonoidHom.id A) (n+1) z+
        classifyingProductHomology 1 (ContinuousMonoidHom.id A) (n+1)
          (classifyingProductHomology (ContinuousMonoidHom.id A) 1 (n+1) z))=
      freeHomologyMap (monoidClassifyingMap (σ.comp (ContinuousMonoidHom.diag A))) (n+1) x-
        freeHomologyMap (monoidClassifyingMap (σ.comp (ContinuousMonoidHom.inl A A))) (n+1) x-
        freeHomologyMap (monoidClassifyingMap (σ.comp (ContinuousMonoidHom.inr A A))) (n+1) x := by
  intro z
  have h (f g : A →ₜ* A) : freeHomologyMap (classifyingSum σ) (n+1) (classifyingProductHomology f g (n+1) z)=
      freeHomologyMap (monoidClassifyingMap (σ.comp (f.prod g))) (n+1) x := by
    unfold classifyingProductHomology z
    rw [←freeHomologyMap_comp_apply,←freeHomologyMap_comp_apply,classifyingSum_diagonal]
  have hz : z=classifyingProductHomology (ContinuousMonoidHom.id A) (ContinuousMonoidHom.id A) (n+1) z := by
    unfold classifyingProductHomology
    have he : simplicialProductMap (monoidClassifyingMap (ContinuousMonoidHom.id A))
        (monoidClassifyingMap (ContinuousMonoidHom.id A))=
          𝟙 (simplicialProduct (monoidClassifying A) (monoidClassifying A)) := by
      rw [monoidClassifyingMap_id]
      rfl
    rw [he,freeHomologyMap_id_apply]
  have hd : freeHomologyMap (classifyingSum σ) (n+1) z=
      freeHomologyMap (monoidClassifyingMap (σ.comp (ContinuousMonoidHom.diag A))) (n+1) x :=
    (congrArg (freeHomologyMap (classifyingSum σ) (n+1)) hz).trans (h _ _)
  have hl : (ContinuousMonoidHom.id A).prod (1 : A →ₜ* A)=ContinuousMonoidHom.inl A A := rfl
  have hr : (1 : A →ₜ* A).prod (ContinuousMonoidHom.id A)=ContinuousMonoidHom.inr A A := rfl
  have h11 : ((1 : A →ₜ* A).comp (ContinuousMonoidHom.id A)).prod
      ((ContinuousMonoidHom.id A).comp (1 : A →ₜ* A))=(1 : A →ₜ* A×A) := rfl
  have hσ : σ.comp (1 : A →ₜ* A×A)=(1 : A →ₜ* B) := ContinuousMonoidHom.ext fun _ => map_one σ
  rw [map_add,map_sub,map_sub,classifyingProductHomology_comp,hd,h,h,h,h11,hσ,hl,hr,
    monoidClassifyingMap_one_succ,add_zero]

section Conjugation

variable (f g : A →ₜ* B) (b b' : B)

def conjugationWeight (m : SimplexCategory) (c : B) (k : Fin 2) : C(SimplexWeight m,B) :=
  ContinuousMap.const _ (if k=0 then 1 else c)

def conjugationSimplex (hb : b*b'=1) (hb' : b'*b=1) (m : SimplexCategory)
    (x : classifyingSimplex A m) (t : Fin (m.len+1) →o Fin 2) : classifyingSimplex B m where
  obj _ := SingleObj.star _
  map {i j} u := show C(SimplexWeight m,B) from
    conjugationWeight m b (t j) *
      (⟨f,f.continuous_toFun⟩ : C(A,B)).comp (show C(SimplexWeight m,A) from x.map u) *
      conjugationWeight m b' (t i)
  map_id i := by
    change conjugationWeight m b (t i) *
      (⟨f,f.continuous_toFun⟩ : C(A,B)).comp (show C(SimplexWeight m,A) from x.map (𝟙 i)) *
      conjugationWeight m b' (t i)=(1 : C(SimplexWeight m,B))
    have hx : (show C(SimplexWeight m,A) from x.map (𝟙 i))=1 := x.map_id i
    rw [hx]
    apply ContinuousMap.ext
    intro z
    change (if t i=0 then 1 else b)*f 1*(if t i=0 then 1 else b')=1
    rw [map_one,mul_one]
    split_ifs
    · rw [mul_one]
    · exact hb
  map_comp {i j k} u v := by
    change conjugationWeight m b (t k) *
      (⟨f,f.continuous_toFun⟩ : C(A,B)).comp (show C(SimplexWeight m,A) from x.map (u ≫ v)) *
      conjugationWeight m b' (t i)=
      (conjugationWeight m b (t k) *
        (⟨f,f.continuous_toFun⟩ : C(A,B)).comp (show C(SimplexWeight m,A) from x.map v) *
        conjugationWeight m b' (t j)) *
      (conjugationWeight m b (t j) *
        (⟨f,f.continuous_toFun⟩ : C(A,B)).comp (show C(SimplexWeight m,A) from x.map u) *
        conjugationWeight m b' (t i))
    have hx : (show C(SimplexWeight m,A) from x.map (u ≫ v))=
        (show C(SimplexWeight m,A) from x.map v)*(show C(SimplexWeight m,A) from x.map u) := x.map_comp u v
    rw [hx]
    apply ContinuousMap.ext
    intro z
    have hc : (if t j=0 then (1:B) else b')*(if t j=0 then 1 else b)=1 := by
      split_ifs
      · rw [mul_one]
      · exact hb'
    change (if t k=0 then 1 else b)*f ((show C(SimplexWeight m,A) from x.map v) z *
        (show C(SimplexWeight m,A) from x.map u) z)*(if t i=0 then 1 else b')=
      ((if t k=0 then 1 else b)*f ((show C(SimplexWeight m,A) from x.map v) z)*(if t j=0 then 1 else b'))*
      ((if t j=0 then 1 else b)*f ((show C(SimplexWeight m,A) from x.map u) z)*(if t i=0 then 1 else b'))
    rw [map_mul]
    simp only [mul_assoc]
    rw [←mul_assoc (if t j=0 then (1:B) else b') (if t j=0 then 1 else b),hc,one_mul]

def conjugationHomotopy (hb : b*b'=1) (hb' : b'*b=1) (h : ∀ a, g a=b*f a*b') :
    SSet.Homotopy (monoidClassifyingMap f) (monoidClassifyingMap g) where
  h :=
    { app := fun Δ => TypeCat.ofHom fun p =>
        show classifyingSimplex B Δ.unop from
          conjugationSimplex f b b' hb hb' Δ.unop (asClassifyingSimplex p.1)
            (SSet.stdSimplex.asOrderHom p.2)
      naturality := fun _ _ _ => by
        apply ConcreteCategory.hom_ext
        intro p
        refine singleObj_functor_ext (fun i j u => ?_)
        rfl }
  h₀ := by
    apply NatTrans.ext
    funext Δ
    apply ConcreteCategory.hom_ext
    intro x
    refine singleObj_functor_ext (fun i j u => ?_)
    let y : C(SimplexWeight Δ.unop,A) := (asClassifyingSimplex x).map u
    change ContinuousMap.const _ (1:B) * (⟨f,f.continuous_toFun⟩ : C(A,B)).comp y *
      ContinuousMap.const _ (1:B)=(⟨f,f.continuous_toFun⟩ : C(A,B)).comp y
    apply ContinuousMap.ext
    intro z
    change 1*f (y z)*1=f (y z)
    rw [one_mul,mul_one]
  h₁ := by
    apply NatTrans.ext
    funext Δ
    apply ConcreteCategory.hom_ext
    intro x
    refine singleObj_functor_ext (fun i j u => ?_)
    let y : C(SimplexWeight Δ.unop,A) := (asClassifyingSimplex x).map u
    change ContinuousMap.const _ b * (⟨f,f.continuous_toFun⟩ : C(A,B)).comp y *
      ContinuousMap.const _ b'=(⟨g,g.continuous_toFun⟩ : C(A,B)).comp y
    apply ContinuousMap.ext
    intro z
    change b*f (y z)*b'=g (y z)
    exact (h _).symm
  rel := by
    ext Δ p
    exact False.elim p.1.property

end Conjugation

end Classifying

abbrev OrthogonalMatrices (d : ℕ) := Matrix.orthogonalGroup (Fin d) ℝ

abbrev UnitaryMatrices (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

theorem orthogonalClassifying_permutation {A : Type} [TopologicalSpace A] [Monoid A] [ContinuousMul A]
    {N : ℕ} (f g : A →ₜ* OrthogonalMatrices N) (π : Fin N ≃ Fin N)
    (h : ∀ a i j, (g a).val i j=(f a).val (π i) (π j)) (n : ℕ) :
    freeHomologyMap (monoidClassifyingMap f) n=freeHomologyMap (monoidClassifyingMap g) n := by
  let P : Matrix (Fin N) (Fin N) ℝ := (1 : Matrix (Fin N) (Fin N) ℝ).submatrix π id
  let Q : Matrix (Fin N) (Fin N) ℝ := (1 : Matrix (Fin N) (Fin N) ℝ).submatrix id π
  have hPQ : P*Q=1 := by
    exact (Matrix.submatrix_mul_equiv (1 : Matrix (Fin N) (Fin N) ℝ) 1 π (Equiv.refl _) π).trans
      (by rw [Matrix.one_mul,Matrix.submatrix_one_equiv])
  have hQP : Q*P=1 := by
    exact (Matrix.submatrix_mul_equiv (1 : Matrix (Fin N) (Fin N) ℝ) 1 id π id).trans
      (by rw [Matrix.one_mul,Matrix.submatrix_id_id])
  have hPt : P.transpose=Q := by
    change ((1 : Matrix (Fin N) (Fin N) ℝ).submatrix π id).transpose=Q
    rw [Matrix.transpose_submatrix,Matrix.transpose_one]
  have hQt : Q.transpose=P := by
    rw [←hPt,Matrix.transpose_transpose]
  have hP : P ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mpr
    change P*P.transpose=1
    rw [hPt,hPQ]
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mpr
    change Q*Q.transpose=1
    rw [hQt,hQP]
  apply freeHomologyMap_homotopy
  refine conjugationHomotopy f g ⟨P,hP⟩ ⟨Q,hQ⟩ (Subtype.ext hPQ) (Subtype.ext hQP) (fun a => ?_)
  apply Subtype.ext
  change (g a).val=P*(f a).val*Q
  have h₁ : P*(f a).val=(f a).val.submatrix π id :=
    (Matrix.submatrix_mul_equiv (1 : Matrix (Fin N) (Fin N) ℝ) (f a).val π (Equiv.refl _) id).trans
      (by rw [Matrix.one_mul])
  have h₂ : (f a).val.submatrix π id*Q=(f a).val.submatrix π π :=
    (Matrix.submatrix_mul_equiv (f a).val (1 : Matrix (Fin N) (Fin N) ℝ) π (Equiv.refl _) π).trans
      (by rw [Matrix.mul_one])
  rw [h₁,h₂]
  ext i j
  exact h a i j

def matrixBlockSum (d e : ℕ) : OrthogonalMatrices d × OrthogonalMatrices e →ₜ* OrthogonalMatrices (d+e) where
  toFun z := ⟨(Matrix.fromBlocks z.1.val 0 0 z.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,by
    apply (Matrix.mem_orthogonalGroup_iff (Fin (d+e)) ℝ).mpr
    have h₁ : z.1.val*z.1.val.transpose=1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp z.1.property
    have h₂ : z.2.val*z.2.val.transpose=1 := (Matrix.mem_orthogonalGroup_iff (Fin e) ℝ).mp z.2.property
    change (Matrix.fromBlocks z.1.val 0 0 z.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      ((Matrix.fromBlocks z.1.val 0 0 z.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).transpose=1
    rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,h₁,h₂,
      Matrix.fromBlocks_one,Matrix.submatrix_one_equiv]⟩
  map_one' := by
    apply Subtype.ext
    change (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 (1 : Matrix (Fin e) (Fin e) ℝ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm=1
    rw [Matrix.fromBlocks_one,Matrix.submatrix_one_equiv]
  map_mul' z w := by
    apply Subtype.ext
    change (Matrix.fromBlocks (z.1.val*w.1.val) 0 0 (z.2.val*w.2.val)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm=
      (Matrix.fromBlocks z.1.val 0 0 z.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
        (Matrix.fromBlocks w.1.val 0 0 w.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    rw [Matrix.submatrix_mul_equiv,Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (Continuous.matrix_fromBlocks (continuous_subtype_val.comp continuous_fst) continuous_const
      continuous_const (continuous_subtype_val.comp continuous_snd)).matrix_submatrix _ _

def unitaryBlockSum (d e : ℕ) : UnitaryMatrices d × UnitaryMatrices e →ₜ* UnitaryMatrices (d+e) where
  toFun z := ⟨(Matrix.fromBlocks z.1.val 0 0 z.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,by
    apply Matrix.mem_unitaryGroup_iff.mpr
    have h₁ : z.1.val*z.1.val.conjTranspose=1 := Matrix.mem_unitaryGroup_iff.mp z.1.property
    have h₂ : z.2.val*z.2.val.conjTranspose=1 := Matrix.mem_unitaryGroup_iff.mp z.2.property
    change (Matrix.fromBlocks z.1.val 0 0 z.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      ((Matrix.fromBlocks z.1.val 0 0 z.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).conjTranspose=1
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,h₁,h₂,
      Matrix.fromBlocks_one,Matrix.submatrix_one_equiv]⟩
  map_one' := by
    apply Subtype.ext
    change (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 (1 : Matrix (Fin e) (Fin e) ℂ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm=1
    rw [Matrix.fromBlocks_one,Matrix.submatrix_one_equiv]
  map_mul' z w := by
    apply Subtype.ext
    change (Matrix.fromBlocks (z.1.val*w.1.val) 0 0 (z.2.val*w.2.val)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm=
      (Matrix.fromBlocks z.1.val 0 0 z.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
        (Matrix.fromBlocks w.1.val 0 0 w.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    rw [Matrix.submatrix_mul_equiv,Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (Continuous.matrix_fromBlocks (continuous_subtype_val.comp continuous_fst) continuous_const
      continuous_const (continuous_subtype_val.comp continuous_snd)).matrix_submatrix _ _

theorem matrixBlockSum_val {d e : ℕ} (a : OrthogonalMatrices d) (b : OrthogonalMatrices e)
    (i j : Fin (d+e)) : (matrixBlockSum d e (a,b)).val i j=
      if h : i.val<d ∧ j.val<d then a.val ⟨i.val,h.1⟩ ⟨j.val,h.2⟩
      else if h : d≤ i.val ∧ d≤ j.val then b.val ⟨i.val-d,by omega⟩ ⟨j.val-d,by omega⟩ else 0 := by
  change Matrix.fromBlocks a.val 0 0 b.val (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)=_
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_castAdd,
        dite_eq_left (show (Fin.castAdd e i).val<d ∧ (Fin.castAdd e j).val<d from ⟨i.isLt,j.isLt⟩)]
      rfl
    | right j =>
      rw [finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,dite_eq_right,dite_eq_right]
      · rfl
      · simp only [Fin.val_castAdd,Fin.val_natAdd]
        omega
      · simp only [Fin.val_castAdd,Fin.val_natAdd]
        omega
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [finSumFinEquiv_symm_apply_natAdd,finSumFinEquiv_symm_apply_castAdd,dite_eq_right,dite_eq_right]
      · rfl
      · simp only [Fin.val_castAdd,Fin.val_natAdd]
        omega
      · simp only [Fin.val_castAdd,Fin.val_natAdd]
        omega
    | right j =>
      rw [finSumFinEquiv_symm_apply_natAdd,finSumFinEquiv_symm_apply_natAdd,dite_eq_right,dite_eq_left]
      · exact congrArg₂ b.val (Fin.ext (Nat.add_sub_cancel_left d i.val).symm)
          (Fin.ext (Nat.add_sub_cancel_left d j.val).symm)
      · simp only [Fin.val_natAdd]
        omega
      · simp only [Fin.val_natAdd]
        omega

theorem unitaryBlockSum_val {d e : ℕ} (a : UnitaryMatrices d) (b : UnitaryMatrices e)
    (i j : Fin (d+e)) : (unitaryBlockSum d e (a,b)).val i j=
      if h : i.val<d ∧ j.val<d then a.val ⟨i.val,h.1⟩ ⟨j.val,h.2⟩
      else if h : d≤ i.val ∧ d≤ j.val then b.val ⟨i.val-d,by omega⟩ ⟨j.val-d,by omega⟩ else 0 := by
  change Matrix.fromBlocks a.val 0 0 b.val (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)=_
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_castAdd,
        dite_eq_left (show (Fin.castAdd e i).val<d ∧ (Fin.castAdd e j).val<d from ⟨i.isLt,j.isLt⟩)]
      rfl
    | right j =>
      rw [finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,dite_eq_right,dite_eq_right]
      · rfl
      · simp only [Fin.val_castAdd,Fin.val_natAdd]
        omega
      · simp only [Fin.val_castAdd,Fin.val_natAdd]
        omega
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [finSumFinEquiv_symm_apply_natAdd,finSumFinEquiv_symm_apply_castAdd,dite_eq_right,dite_eq_right]
      · rfl
      · simp only [Fin.val_castAdd,Fin.val_natAdd]
        omega
      · simp only [Fin.val_castAdd,Fin.val_natAdd]
        omega
    | right j =>
      rw [finSumFinEquiv_symm_apply_natAdd,finSumFinEquiv_symm_apply_natAdd,dite_eq_right,dite_eq_left]
      · exact congrArg₂ b.val (Fin.ext (Nat.add_sub_cancel_left d i.val).symm)
          (Fin.ext (Nat.add_sub_cancel_left d j.val).symm)
      · simp only [Fin.val_natAdd]
        omega
      · simp only [Fin.val_natAdd]
        omega

def orthogonalCongr {N M : ℕ} (h : N=M) : OrthogonalMatrices N →ₜ* OrthogonalMatrices M := by
  subst h
  exact ContinuousMonoidHom.id _

theorem orthogonalCongr_val {N M : ℕ} (h : N=M) (a : OrthogonalMatrices N) (i j : Fin M) :
    (orthogonalCongr h a).val i j=a.val (Fin.cast h.symm i) (Fin.cast h.symm j) := by
  subst h
  rfl

def unitaryCongr {N M : ℕ} (h : N=M) : UnitaryMatrices N →ₜ* UnitaryMatrices M := by
  subst h
  exact ContinuousMonoidHom.id _

theorem unitaryCongr_val {N M : ℕ} (h : N=M) (a : UnitaryMatrices N) (i j : Fin M) :
    (unitaryCongr h a).val i j=a.val (Fin.cast h.symm i) (Fin.cast h.symm j) := by
  subst h
  rfl

def orthogonalInclude (d N : ℕ) (h : d≤ N) : OrthogonalMatrices d →ₜ* OrthogonalMatrices N :=
  (orthogonalCongr (Nat.add_sub_cancel' h)).comp
    ((matrixBlockSum d (N-d)).comp (ContinuousMonoidHom.inl _ _))

def unitaryInclude (d N : ℕ) (h : d≤ N) : UnitaryMatrices d →ₜ* UnitaryMatrices N :=
  (unitaryCongr (Nat.add_sub_cancel' h)).comp
    ((unitaryBlockSum d (N-d)).comp (ContinuousMonoidHom.inl _ _))

theorem orthogonalInclude_val {d N : ℕ} (h : d≤ N) (a : OrthogonalMatrices d) (i j : Fin N) :
    (orthogonalInclude d N h a).val i j=
      if hh : i.val<d ∧ j.val<d then a.val ⟨i.val,hh.1⟩ ⟨j.val,hh.2⟩
      else if i.val=j.val then 1 else 0 := by
  change (orthogonalCongr _ (matrixBlockSum d (N-d) (a,1))).val i j=_
  rw [orthogonalCongr_val,matrixBlockSum_val]
  simp only [Fin.val_cast]
  by_cases hh : i.val<d ∧ j.val<d
  · rw [dite_eq_left hh,dite_eq_left hh]
  · rw [dite_eq_right hh,dite_eq_right hh]
    by_cases h₂ : d≤ i.val ∧ d≤ j.val
    · rw [dite_eq_left h₂]
      change (1 : Matrix (Fin (N-d)) (Fin (N-d)) ℝ) _ _=_
      rw [Matrix.one_apply]
      refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
      rw [Fin.ext_iff]
      change i.val-d=j.val-d ↔ i.val=j.val
      omega
    · rw [dite_eq_right h₂,ite_eq_right]
      omega

theorem unitaryInclude_val {d N : ℕ} (h : d≤ N) (a : UnitaryMatrices d) (i j : Fin N) :
    (unitaryInclude d N h a).val i j=
      if hh : i.val<d ∧ j.val<d then a.val ⟨i.val,hh.1⟩ ⟨j.val,hh.2⟩
      else if i.val=j.val then 1 else 0 := by
  change (unitaryCongr _ (unitaryBlockSum d (N-d) (a,1))).val i j=_
  rw [unitaryCongr_val,unitaryBlockSum_val]
  simp only [Fin.val_cast]
  by_cases hh : i.val<d ∧ j.val<d
  · rw [dite_eq_left hh,dite_eq_left hh]
  · rw [dite_eq_right hh,dite_eq_right hh]
    by_cases h₂ : d≤ i.val ∧ d≤ j.val
    · rw [dite_eq_left h₂]
      change (1 : Matrix (Fin (N-d)) (Fin (N-d)) ℂ) _ _=_
      rw [Matrix.one_apply]
      refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
      rw [Fin.ext_iff]
      change i.val-d=j.val-d ↔ i.val=j.val
      omega
    · rw [dite_eq_right h₂,ite_eq_right]
      omega

theorem orthogonalInclude_comp {d N M : ℕ} (h : d≤ N) (h' : N≤ M) :
    (orthogonalInclude N M h').comp (orthogonalInclude d N h)=orthogonalInclude d M (h.trans h') := by
  apply ContinuousMonoidHom.ext
  intro a
  apply Subtype.ext
  ext i j
  change (orthogonalInclude N M h' (orthogonalInclude d N h a)).val i j=_
  simp only [orthogonalInclude_val]
  split_ifs <;> first | rfl | omega

theorem matrixBlockSum_one_mulVec (n : ℕ) (a : OrthogonalMatrices n) (v : Fin (n+1) → ℝ) :
    (matrixBlockSum n 1 (a,1)).val *ᵥ v=Fin.snoc (a.val *ᵥ Fin.init v) (v (Fin.last n)) := by
  funext j
  change (∑ k, Matrix.fromBlocks a.val 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (finSumFinEquiv.symm j) (finSumFinEquiv.symm k)*v k)=_
  rw [Fin.sum_univ_castSucc]
  cases j using Fin.lastCases with
  | last => simp [finSumFinEquiv_symm_apply_castSucc,finSumFinEquiv_symm_last]
  | cast j => simp [finSumFinEquiv_symm_apply_castSucc,finSumFinEquiv_symm_last,Matrix.mulVec,dotProduct,Fin.init]

def orthogonalMatrixStage (d : ℕ) : monoidClassifying (OrthogonalMatrices d) ⟶
    stableOrthogonalBundleClassifyingSimplicialSet :=
  simplicialMonoidClassifyingSpace_map (singularOrthogonalFiberHomeomorphisms_matrices d).inv ≫
    colimit.ι (Functor.ofSequence orthogonalBundleClassifying_stabilize) d

theorem orthogonalMatrixStage_step (n : ℕ) :
    monoidClassifyingMap ((matrixBlockSum n 1).comp (ContinuousMonoidHom.inl _ _)) ≫
      orthogonalMatrixStage (n+1)=orthogonalMatrixStage n := by
  let s := (matrixBlockSum n 1).comp (ContinuousMonoidHom.inl (OrthogonalMatrices n) (OrthogonalMatrices 1))
  let K := Functor.ofSequence orthogonalBundleClassifying_stabilize
  let u := (singularOrthogonalFiberHomeomorphisms_matrices n).inv
  let v := (singularOrthogonalFiberHomeomorphisms_matrices (n+1)).inv
  have hs : singularTopologicalMonoid_map s.toMonoidHom s.continuous_toFun ≫ v=
      u ≫ singularOrthogonalFiberHomeomorphisms_stabilize n := by
    apply NatTrans.ext
    funext q
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    let f' : C(SimplexWeight q.unop,OrthogonalMatrices n) := f
    change (z.1,(matrixBlockSum n 1 (f' z.1,1)).val *ᵥ z.2)=
      (z.1,Fin.snoc ((f' z.1).val *ᵥ Fin.init z.2) (z.2 (Fin.last n)))
    exact Prod.ext rfl (matrixBlockSum_one_mulVec n (f' z.1) z.2)
  have hw : orthogonalBundleClassifying_stabilize n ≫ colimit.ι K (n+1)=colimit.ι K n := by
    let g : n ⟶ n+1 := homOfLE (Nat.le_add_right n 1)
    have h : K.map g=orthogonalBundleClassifying_stabilize n := Functor.ofSequence_map_homOfLE_succ _ _
    exact (congrArg (fun a => a ≫ colimit.ι K (n+1)) h.symm).trans (colimit.w K g)
  have hm : monoidClassifyingMap s ≫ simplicialMonoidClassifyingSpace_map v=
      simplicialMonoidClassifyingSpace_map u ≫ orthogonalBundleClassifying_stabilize n :=
    (simplicialMonoidClassifyingSpace_map_comp _ _).symm.trans
      ((congrArg simplicialMonoidClassifyingSpace_map hs).trans
        (simplicialMonoidClassifyingSpace_map_comp _ _))
  change monoidClassifyingMap s ≫ simplicialMonoidClassifyingSpace_map v ≫ colimit.ι K (n+1)=
    simplicialMonoidClassifyingSpace_map u ≫ colimit.ι K n
  calc
    _ = (monoidClassifyingMap s ≫ simplicialMonoidClassifyingSpace_map v) ≫ colimit.ι K (n+1) :=
      (Category.assoc _ _ _).symm
    _ = (simplicialMonoidClassifyingSpace_map u ≫ orthogonalBundleClassifying_stabilize n) ≫
        colimit.ι K (n+1) := congrArg (fun t => t ≫ colimit.ι K (n+1)) hm
    _ = simplicialMonoidClassifyingSpace_map u ≫ (orthogonalBundleClassifying_stabilize n ≫
        colimit.ι K (n+1)) := Category.assoc _ _ _
    _ = _ := congrArg (fun t => simplicialMonoidClassifyingSpace_map u ≫ t) hw

theorem orthogonalMatrixStage_congr {N M : ℕ} (h : N=M) :
    monoidClassifyingMap (orthogonalCongr h) ≫ orthogonalMatrixStage M=orthogonalMatrixStage N := by
  subst h
  change monoidClassifyingMap (ContinuousMonoidHom.id _) ≫ orthogonalMatrixStage N=_
  rw [monoidClassifyingMap_id,Category.id_comp]

theorem orthogonalMatrixStage_sum (d k : ℕ) :
    monoidClassifyingMap ((matrixBlockSum d k).comp (ContinuousMonoidHom.inl _ _)) ≫
      orthogonalMatrixStage (d+k)=orthogonalMatrixStage d := by
  induction k with
  | zero =>
    have h : (matrixBlockSum d 0).comp (ContinuousMonoidHom.inl _ _)=
        ContinuousMonoidHom.id (OrthogonalMatrices d) := by
      apply ContinuousMonoidHom.ext
      intro a
      apply Subtype.ext
      ext i j
      change (matrixBlockSum d 0 (a,1)).val i j=a.val i j
      rw [matrixBlockSum_val,dite_eq_left (show i.val<d ∧ j.val<d from ⟨i.isLt,j.isLt⟩)]
      rfl
    rw [h,monoidClassifyingMap_id]
    exact Category.id_comp _
  | succ k ih =>
    have h : (matrixBlockSum d (k+1)).comp (ContinuousMonoidHom.inl _ _)=
        ((matrixBlockSum (d+k) 1).comp (ContinuousMonoidHom.inl _ _)).comp
          ((matrixBlockSum d k).comp (ContinuousMonoidHom.inl _ _)) := by
      apply ContinuousMonoidHom.ext
      intro a
      apply Subtype.ext
      ext i j
      change (matrixBlockSum d (k+1) (a,1)).val i j=
        (matrixBlockSum (d+k) 1 (matrixBlockSum d k (a,1),1)).val i j
      have h1 (m : ℕ) (x y : Fin m) : (1 : OrthogonalMatrices m).val x y=if x.val=y.val then 1 else 0 := by
        change (1 : Matrix (Fin m) (Fin m) ℝ) x y=_
        rw [Matrix.one_apply]
        exact ite_congr (propext Fin.ext_iff) (fun _ => rfl) (fun _ => rfl)
      have hi : i.val<d+k+1 := i.isLt
      have hj : j.val<d+k+1 := j.isLt
      simp only [matrixBlockSum_val,h1]
      split_ifs <;> first | rfl | omega
    rw [h,monoidClassifyingMap_comp,Category.assoc]
    exact (congrArg (fun t => monoidClassifyingMap _ ≫ t) (orthogonalMatrixStage_step (d+k))).trans ih

theorem orthogonalMatrixStage_include (d N : ℕ) (h : d≤ N) :
    monoidClassifyingMap (orthogonalInclude d N h) ≫ orthogonalMatrixStage N=orthogonalMatrixStage d := by
  unfold orthogonalInclude
  rw [monoidClassifyingMap_comp,Category.assoc,orthogonalMatrixStage_congr]
  exact orthogonalMatrixStage_sum d (N-d)

def unitaryRealificationMatrix (m : ℕ) (a : UnitaryMatrices m) : OrthogonalMatrices (2*m) :=
  OrthogonalFiberHomeomorphism.matrixFamily
    (unitaryRealificationFiber (ContinuousMap.const PUnit.{1} a)) PUnit.unit

theorem unitaryRealificationMatrix_mulVec (m : ℕ) (a : UnitaryMatrices m) (v : Fiber (2*m)) :
    (unitaryRealificationMatrix m a).val *ᵥ v=unitaryRealifiedAction a v := by
  change LinearMap.toMatrix' (OrthogonalFiberHomeomorphism.fiberLinearEquiv
    (unitaryRealificationFiber (ContinuousMap.const PUnit.{1} a)) PUnit.unit).toLinearMap *ᵥ v=_
  rw [LinearMap.toMatrix'_mulVec]
  rfl

def realPlaneEntry (z : ℂ) (b c : ℕ) : ℝ :=
  if b=c then z.re else if b=0 then -z.im else z.im

theorem unitaryRealificationMatrix_val (m : ℕ) (a : UnitaryMatrices m) (p q : Fin (2*m)) :
    (unitaryRealificationMatrix m a).val p q=
      realPlaneEntry (a.val ⟨p.val/2,by omega⟩ ⟨q.val/2,by omega⟩) (p.val%2) (q.val%2) := by
  have hs (r : Fin (2*m)) : r=realCoordinate (⟨r.val/2,by omega⟩ : Fin m) (⟨r.val%2,by omega⟩ : Fin 2) := by
    apply Fin.ext
    change r.val=r.val%2+2*(r.val/2)
    exact (Nat.mod_add_div _ _).symm
  have hr (j k : Fin m) (b c : Fin 2) : realCoordinate j b=realCoordinate k c ↔ j=k ∧ b=c := by
    constructor
    · intro h
      exact Prod.mk.inj (finProdFinEquiv.injective (Fin.cast_injective _ h))
    · rintro ⟨rfl,rfl⟩
      rfl
  have key (i k : Fin m) (b c : Fin 2) :
      (unitaryRealificationMatrix m a).val (realCoordinate i b) (realCoordinate k c)=
        realPlaneEntry (a.val i k) b.val c.val := by
    let v : Fiber (2*m) := Pi.single (realCoordinate k c) 1
    have h : (unitaryRealificationMatrix m a).val (realCoordinate i b) (realCoordinate k c)=
        unitaryRealifiedAction a v (realCoordinate i b) := by
      rw [←unitaryRealificationMatrix_mulVec,Matrix.mulVec_single_one]
      rfl
    let z := (complexTorusRealHomeomorph m).symm v
    have hz : z=Pi.single k (if c=0 then 1 else Complex.I) := by
      funext j
      have hre : (z j).re=v (realCoordinate j 0) := by
        change (planeComplexVector v j).re=_
        simp [planeComplexVector]
      have him : (z j).im=v (realCoordinate j 1) := by
        change (planeComplexVector v j).im=_
        simp [planeComplexVector]
      apply Complex.ext
      · rw [hre]
        by_cases hj : j=k
        · subst j
          fin_cases c <;> simp [v,hr]
        · simp [v,hr,hj]
      · rw [him]
        by_cases hj : j=k
        · subst j
          fin_cases c <;> simp [v,hr]
        · simp [v,hr,hj]
    rw [h]
    change complexTorusRealCoordinates (a.val *ᵥ z) (realCoordinate i b)=_
    rw [complexTorusRealCoordinates_apply,hz]
    have he (w : ℂ) : (a.val *ᵥ Pi.single k w) i=a.val i k*w := by
      change a.val i ⬝ᵥ Pi.single k w=_
      rw [dotProduct_single]
    rw [he]
    fin_cases b <;> fin_cases c <;> simp [realPlaneEntry]
  conv_lhs => rw [hs p,hs q]
  exact key _ _ _ _

def unitaryRealificationHom (m : ℕ) : UnitaryMatrices m →ₜ* OrthogonalMatrices (2*m) where
  toFun := unitaryRealificationMatrix m
  map_one' := by
    apply Subtype.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change (unitaryRealificationMatrix m 1).val *ᵥ v=(1 : Matrix (Fin (2*m)) (Fin (2*m)) ℝ) *ᵥ v
    rw [unitaryRealificationMatrix_mulVec,unitaryRealifiedAction_one,Matrix.one_mulVec]
  map_mul' a b := by
    apply Subtype.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change (unitaryRealificationMatrix m (a*b)).val *ᵥ v=
      ((unitaryRealificationMatrix m a).val*(unitaryRealificationMatrix m b).val) *ᵥ v
    rw [←Matrix.mulVec_mulVec]
    simp only [unitaryRealificationMatrix_mulVec]
    exact unitaryRealifiedAction_mul a b v
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro p q
    have h (a : UnitaryMatrices m) : (unitaryRealificationMatrix m a).val p q=
        unitaryRealifiedAction a (Pi.single q 1) p := by
      rw [←unitaryRealificationMatrix_mulVec,Matrix.mulVec_single_one]
      rfl
    change Continuous fun a : UnitaryMatrices m => (unitaryRealificationMatrix m a).val p q
    simp only [h]
    exact (continuous_apply p).comp ((unitaryRealifiedAction_continuous m).comp
      (continuous_id.prodMk continuous_const))

def unitaryRealificationDouble (m : ℕ) : UnitaryMatrices m →ₜ* OrthogonalMatrices (m+m) :=
  (orthogonalCongr (two_mul m)).comp (unitaryRealificationHom m)

theorem unitaryRealificationDouble_val (m : ℕ) (a : UnitaryMatrices m) (p q : Fin (m+m)) :
    (unitaryRealificationDouble m a).val p q=
      realPlaneEntry (a.val ⟨p.val/2,by omega⟩ ⟨q.val/2,by omega⟩) (p.val%2) (q.val%2) := by
  change (orthogonalCongr (two_mul m) (unitaryRealificationMatrix m a)).val p q=_
  rw [orthogonalCongr_val,unitaryRealificationMatrix_val]
  rfl

theorem unitaryRealificationDouble_stage (m : ℕ) :
    monoidClassifyingMap (unitaryRealificationDouble m) ≫ orthogonalMatrixStage (m+m)=
      colimit.ι (Functor.ofSequence unitaryBundleClassifying_stabilize) m ≫
        stableUnitaryRealificationClassifying := by
  have h : colimit.ι (Functor.ofSequence unitaryBundleClassifying_stabilize) m ≫
      stableUnitaryRealificationClassifying=unitaryToStableOrthogonalClassifying m := by
    unfold stableUnitaryRealificationClassifying
    exact colimit.ι_desc _ m
  rw [h]
  unfold unitaryRealificationDouble
  rw [monoidClassifyingMap_comp,Category.assoc,orthogonalMatrixStage_congr]
  have hr : singularTopologicalMonoid_map (unitaryRealificationHom m).toMonoidHom
      (unitaryRealificationHom m).continuous_toFun ≫
        (singularOrthogonalFiberHomeomorphisms_matrices (2*m)).inv=unitaryRealificationSingular m := by
    apply NatTrans.ext
    funext q
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    let f' : C(SimplexWeight q.unop,UnitaryMatrices m) := f
    change (z.1,(unitaryRealificationMatrix m (f' z.1)).val *ᵥ z.2)=
      (z.1,unitaryRealifiedAction (f' z.1) z.2)
    exact Prod.ext rfl (unitaryRealificationMatrix_mulVec m (f' z.1) z.2)
  have hm : monoidClassifyingMap (unitaryRealificationHom m) ≫
      simplicialMonoidClassifyingSpace_map (singularOrthogonalFiberHomeomorphisms_matrices (2*m)).inv=
        unitaryRealificationClassifying m :=
    (simplicialMonoidClassifyingSpace_map_comp _ _).symm.trans
      (congrArg simplicialMonoidClassifyingSpace_map hr)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun t => t ≫ colimit.ι (Functor.ofSequence orthogonalBundleClassifying_stabilize) (2*m)) hm)

theorem unitaryRealificationDouble_include (m M : ℕ) (h : m≤ M) :
    (unitaryRealificationDouble M).comp (unitaryInclude m M h)=
      (orthogonalInclude (m+m) (M+M) (Nat.add_le_add h h)).comp (unitaryRealificationDouble m) := by
  apply ContinuousMonoidHom.ext
  intro a
  apply Subtype.ext
  ext p q
  change (unitaryRealificationDouble M (unitaryInclude m M h a)).val p q=
    (orthogonalInclude (m+m) (M+M) (Nat.add_le_add h h) (unitaryRealificationDouble m a)).val p q
  rw [unitaryRealificationDouble_val,unitaryInclude_val,orthogonalInclude_val]
  by_cases hh : p.val<m+m ∧ q.val<m+m
  · have h₂ : p.val/2<m ∧ q.val/2<m := by omega
    rw [dite_eq_left h₂,dite_eq_left hh,unitaryRealificationDouble_val]
  · have h₂ : ¬(p.val/2<m ∧ q.val/2<m) := by omega
    rw [dite_eq_right h₂,dite_eq_right hh]
    by_cases he : p.val=q.val
    · rw [ite_eq_left he,ite_eq_left (show p.val/2=q.val/2 by omega)]
      unfold realPlaneEntry
      rw [ite_eq_left (show p.val%2=q.val%2 by omega),Complex.one_re]
    · rw [ite_eq_right he]
      unfold realPlaneEntry
      by_cases hd : p.val/2=q.val/2
      · have hm : p.val%2≠q.val%2 := by omega
        rw [ite_eq_left hd,ite_eq_right hm]
        simp
      · rw [ite_eq_right hd]
        simp

theorem unitaryRealificationDouble_sum (m : ℕ) :
    (unitaryRealificationDouble (m+m)).comp (unitaryBlockSum m m)=
      (matrixBlockSum (m+m) (m+m)).comp
        ((unitaryRealificationDouble m).prodMap (unitaryRealificationDouble m)) := by
  apply ContinuousMonoidHom.ext
  intro z
  apply Subtype.ext
  ext p q
  change (unitaryRealificationDouble (m+m) (unitaryBlockSum m m (z.1,z.2))).val p q=
    (matrixBlockSum (m+m) (m+m) (unitaryRealificationDouble m z.1,unitaryRealificationDouble m z.2)).val p q
  rw [unitaryRealificationDouble_val,unitaryBlockSum_val,matrixBlockSum_val]
  by_cases h₁ : p.val<m+m ∧ q.val<m+m
  · have h₂ : p.val/2<m ∧ q.val/2<m := by omega
    rw [dite_eq_left h₂,dite_eq_left h₁,unitaryRealificationDouble_val]
  · have h₂ : ¬(p.val/2<m ∧ q.val/2<m) := by omega
    rw [dite_eq_right h₂,dite_eq_right h₁]
    by_cases h₃ : m+m≤ p.val ∧ m+m≤ q.val
    · have h₄ : m≤ p.val/2 ∧ m≤ q.val/2 := by omega
      rw [dite_eq_left h₄,dite_eq_left h₃,unitaryRealificationDouble_val]
      have hp : (p.val-(m+m))%2=p.val%2 := by omega
      have hq : (q.val-(m+m))%2=q.val%2 := by omega
      simp only [hp,hq]
      congr 2; exact congrArg₂ (fun a b => z.2.val a b) (Fin.ext (by dsimp only; omega))
        (Fin.ext (by dsimp only; omega))
    · have h₄ : ¬(m≤ p.val/2 ∧ m≤ q.val/2) := by omega
      rw [dite_eq_right h₄,dite_eq_right h₃]
      simp [realPlaneEntry]

def orthogonalComplexificationHom (d : ℕ) : OrthogonalMatrices d →ₜ* UnitaryMatrices d where
  toMonoidHom := orthogonalComplexification d
  continuous_toFun := orthogonalComplexification_continuous d

theorem complexification_realification_homology (d n : ℕ)
    (x : (freeSimplicialComplex (monoidClassifying (OrthogonalMatrices d))).homology n) :
    freeHomologyMap (monoidClassifyingMap (unitaryRealificationDouble d)) n
      (freeHomologyMap (monoidClassifyingMap (orthogonalComplexificationHom d)) n x)=
    freeHomologyMap (monoidClassifyingMap
      ((matrixBlockSum d d).comp (ContinuousMonoidHom.diag _))) n x := by
  let π : Fin (d+d) ≃ Fin (d+d) :=
    ((((finCongr ((two_mul d).symm.trans (Nat.mul_comm 2 d))).trans
      (finProdFinEquiv (m:=d) (n:=2)).symm).trans (Equiv.prodComm _ _)).trans
        (finProdFinEquiv (m:=2) (n:=d))).trans (finCongr (two_mul d))
  have hπ (p : Fin (d+d)) : (π p).val=p.val/2+d*(p.val%2) := rfl
  rw [←freeHomologyMap_comp_apply,←monoidClassifyingMap_comp]
  refine congrFun (congrArg DFunLike.coe (orthogonalClassifying_permutation _ _ π (fun a i j => ?_) n)).symm x
  change (unitaryRealificationDouble d (orthogonalComplexification d a)).val i j=
    (matrixBlockSum d d (a,a)).val (π i) (π j)
  rw [unitaryRealificationDouble_val,matrixBlockSum_val]
  have hi : i.val/2<d := by omega
  have hj : j.val/2<d := by omega
  have he (r s : Fin d) : (orthogonalComplexification d a).val r s=(a.val r s : ℂ) := rfl
  rw [he]
  have hav (r r' u u' : Fin d) (h₁ : r.val=r'.val) (h₂ : u.val=u'.val) :
      (a.val r u : ℝ)=a.val r' u' := by
    rw [Fin.ext h₁,Fin.ext h₂]
  have hr (p : Fin (d+d)) (hp : p.val%2=0) : (π p).val=p.val/2 := by
    rw [hπ,hp,Nat.mul_zero,Nat.add_zero]
  have hs (p : Fin (d+d)) (hp : p.val%2=1) : (π p).val=p.val/2+d := by
    rw [hπ,hp,Nat.mul_one]
  rcases Nat.mod_two_eq_zero_or_one i.val with h₁|h₁ <;>
    rcases Nat.mod_two_eq_zero_or_one j.val with h₂|h₂
  · have h₃ : (π i).val<d ∧ (π j).val<d := by rw [hr i h₁,hr j h₂]; exact ⟨hi,hj⟩
    rw [dite_eq_left h₃]
    simp only [realPlaneEntry,h₁,h₂,ite_true,Complex.ofReal_re]
    exact hav _ _ _ _ (hr i h₁).symm (hr j h₂).symm
  · have h₃ : ¬((π i).val<d ∧ (π j).val<d) := by rw [hr i h₁,hs j h₂]; omega
    have h₄ : ¬(d≤ (π i).val ∧ d≤ (π j).val) := by rw [hr i h₁,hs j h₂]; omega
    rw [dite_eq_right h₃,dite_eq_right h₄]
    simp [realPlaneEntry,h₁,h₂]
  · have h₃ : ¬((π i).val<d ∧ (π j).val<d) := by rw [hs i h₁,hr j h₂]; omega
    have h₄ : ¬(d≤ (π i).val ∧ d≤ (π j).val) := by rw [hs i h₁,hr j h₂]; omega
    rw [dite_eq_right h₃,dite_eq_right h₄]
    simp [realPlaneEntry,h₁,h₂]
  · have h₃ : ¬((π i).val<d ∧ (π j).val<d) := by rw [hs i h₁,hs j h₂]; omega
    have h₄ : d≤ (π i).val ∧ d≤ (π j).val := by rw [hs i h₁,hs j h₂]; omega
    rw [dite_eq_right h₃,dite_eq_left h₄]
    simp only [realPlaneEntry,h₁,h₂,ite_true,Complex.ofReal_re]
    refine hav _ _ _ _ ?_ ?_
    · change i.val/2=(π i).val-d
      rw [hs i h₁]
      omega
    · change j.val/2=(π j).val-d
      rw [hs j h₂]
      omega

theorem matrixBlockSum_swap_homology (d n : ℕ)
    (x : (freeSimplicialComplex (monoidClassifying (OrthogonalMatrices d))).homology n) :
    freeHomologyMap (monoidClassifyingMap ((matrixBlockSum d d).comp (ContinuousMonoidHom.inr _ _))) n x=
      freeHomologyMap (monoidClassifyingMap ((matrixBlockSum d d).comp (ContinuousMonoidHom.inl _ _))) n x := by
  let π : Fin (d+d) ≃ Fin (d+d) := finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  refine congrFun (congrArg DFunLike.coe (orthogonalClassifying_permutation _ _ π (fun a i j => ?_) n)).symm x
  have hπ (p : Fin (d+d)) : finSumFinEquiv.symm (π p)=(finSumFinEquiv.symm p).swap :=
    finSumFinEquiv.symm_apply_apply _
  change Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 a.val
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)=
    Matrix.fromBlocks a.val 0 0 (1 : Matrix (Fin d) (Fin d) ℝ)
      (finSumFinEquiv.symm (π i)) (finSumFinEquiv.symm (π j))
  rw [hπ,hπ]
  rcases finSumFinEquiv.symm i with r|r <;> rcases finSumFinEquiv.symm j with s|s <;> rfl

theorem matrixBlockSum_include_homology (d M : ℕ) (h : d≤ M) (h₂ : d+d≤ M) (n : ℕ)
    (z : (freeSimplicialComplex (simplicialProduct (monoidClassifying (OrthogonalMatrices d))
      (monoidClassifying (OrthogonalMatrices d)))).homology n) :
    freeHomologyMap (monoidClassifyingMap (orthogonalInclude (d+d) (M+M) (Nat.add_le_add h h))) n
      (freeHomologyMap (classifyingSum (matrixBlockSum d d)) n z)=
    freeHomologyMap (classifyingSum (matrixBlockSum M M)) n
      (freeHomologyMap (simplicialProductMap (monoidClassifyingMap (orthogonalInclude d M h))
        (monoidClassifyingMap (orthogonalInclude d M h))) n z) := by
  let f := (orthogonalInclude (d+d) (M+M) (Nat.add_le_add h h)).comp (matrixBlockSum d d)
  let g := (matrixBlockSum M M).comp ((orthogonalInclude d M h).prodMap (orthogonalInclude d M h))
  let τ : Fin (M+M) → Fin (M+M) := fun i =>
    if h₁ : d≤ i.val ∧ i.val<d+d then ⟨i.val-d+M,by omega⟩
    else if h₂ : M≤ i.val ∧ i.val<M+d then ⟨i.val-M+d,by omega⟩
    else i
  have hτv (i : Fin (M+M)) : (τ i).val=
      if d≤ i.val ∧ i.val<d+d then i.val-d+M
      else if M≤ i.val ∧ i.val<M+d then i.val-M+d else i.val := by
    dsimp only [τ]
    split_ifs <;> rfl
  have hτ : Function.Involutive τ := by
    intro i
    apply Fin.ext
    rw [hτv,hτv]
    split_ifs <;> omega
  let π : Fin (M+M) ≃ Fin (M+M) := hτ.toPerm τ
  have hperm (a : OrthogonalMatrices d × OrthogonalMatrices d) (i j : Fin (M+M)) :
      (g a).val i j=(f a).val (π i) (π j) := by
    change (matrixBlockSum M M (orthogonalInclude d M h a.1,orthogonalInclude d M h a.2)).val i j=
      (orthogonalInclude (d+d) (M+M) (Nat.add_le_add h h) (matrixBlockSum d d (a.1,a.2))).val (τ i) (τ j)
    have hi := i.isLt
    have hj := j.isLt
    have hav₁ (x y x' y' : Fin d) (e₁ : x.val=x'.val) (e₂ : y.val=y'.val) : a.1.val x y=a.1.val x' y' := by
      rw [Fin.ext e₁,Fin.ext e₂]
    have hav₂ (x y x' y' : Fin d) (e₁ : x.val=x'.val) (e₂ : y.val=y'.val) : a.2.val x y=a.2.val x' y' := by
      rw [Fin.ext e₁,Fin.ext e₂]
    have h1 (k : ℕ) (x y : Fin k) : (1 : OrthogonalMatrices k).val x y=if x.val=y.val then 1 else 0 := by
      change (1 : Matrix (Fin k) (Fin k) ℝ) x y=_
      rw [Matrix.one_apply]
      exact ite_congr (propext Fin.ext_iff) (fun _ => rfl) (fun _ => rfl)
    have hg : (matrixBlockSum M M (orthogonalInclude d M h a.1,orthogonalInclude d M h a.2)).val i j=
        if hh : i.val<d ∧ j.val<d then a.1.val ⟨i.val,hh.1⟩ ⟨j.val,hh.2⟩
        else if hh : (M≤ i.val ∧ i.val<M+d) ∧ (M≤ j.val ∧ j.val<M+d) then
          a.2.val ⟨i.val-M,by omega⟩ ⟨j.val-M,by omega⟩
        else if i.val=j.val then 1 else 0 := by
      rw [matrixBlockSum_val]
      simp only [orthogonalInclude_val]
      split_ifs <;> first
        | rfl
        | omega
    have hcase (x : Fin (M+M)) : (x.val<d ∧ (τ x).val=x.val) ∨
        ((M≤ x.val ∧ x.val<M+d) ∧ (τ x).val=x.val-M+d) ∨
        (¬x.val<d ∧ ¬(M≤ x.val ∧ x.val<M+d) ∧ d+d≤ (τ x).val) := by
      have hx := hτv x
      split_ifs at hx <;> omega
    have hτinj : (τ i).val=(τ j).val ↔ i.val=j.val := by
      constructor
      · intro e
        exact congrArg Fin.val (hτ.injective (Fin.ext e))
      · intro e
        rw [Fin.ext e]
    have hci := hcase i
    have hcj := hcase j
    rw [hg,orthogonalInclude_val]
    generalize τ i=u at hci hτinj ⊢
    generalize τ j=v at hcj hτinj ⊢
    simp only [matrixBlockSum_val]
    split_ifs <;> first
      | rfl
      | omega
      | exact hav₁ _ _ _ _ (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))
      | exact hav₂ _ _ _ _ (by dsimp only; omega) (by dsimp only; omega)
  have he := orthogonalClassifying_permutation f g π hperm n
  have hs : classifyingSum (matrixBlockSum d d) ≫
      monoidClassifyingMap (orthogonalInclude (d+d) (M+M) (Nat.add_le_add h h))=
        classifyingProduct _ _ ≫ monoidClassifyingMap f := by
    rw [classifyingSum_map]
    rfl
  have ht : simplicialProductMap (monoidClassifyingMap (orthogonalInclude d M h))
      (monoidClassifyingMap (orthogonalInclude d M h)) ≫ classifyingSum (matrixBlockSum M M)=
        classifyingProduct _ _ ≫ monoidClassifyingMap g := by
    rw [classifyingSum_productMap]
    rfl
  rw [←freeHomologyMap_comp_apply,←freeHomologyMap_comp_apply,hs,ht,freeHomologyMap_comp_apply,
    freeHomologyMap_comp_apply,he]

def OrthogonalFromUnitary (d n M : ℕ)
    (x : (freeSimplicialComplex (monoidClassifying (OrthogonalMatrices d))).homology n) : Prop :=
  ∃ (h : d≤ M+M) (y : (freeSimplicialComplex (monoidClassifying (UnitaryMatrices M))).homology n),
    freeHomologyMap (monoidClassifyingMap (orthogonalInclude d (M+M) h)) n x=
      freeHomologyMap (monoidClassifyingMap (unitaryRealificationDouble M)) n y

theorem OrthogonalFromUnitary.mono {d n M M' : ℕ}
    {x : (freeSimplicialComplex (monoidClassifying (OrthogonalMatrices d))).homology n}
    (hx : OrthogonalFromUnitary d n M x) (hM : M≤ M') : OrthogonalFromUnitary d n M' x := by
  obtain ⟨h,y,he⟩ := hx
  let hh := Nat.add_le_add hM hM
  refine ⟨h.trans hh,freeHomologyMap (monoidClassifyingMap (unitaryInclude M M' hM)) n y,?_⟩
  rw [←freeHomologyMap_comp_apply,←monoidClassifyingMap_comp,unitaryRealificationDouble_include,
    monoidClassifyingMap_comp,freeHomologyMap_comp_apply,←he,←freeHomologyMap_comp_apply,
    ←monoidClassifyingMap_comp,orthogonalInclude_comp]

theorem orthogonalMatrix_homology_from_unitary (n : ℕ) :
    ∀ (d : ℕ) (x : (freeSimplicialComplex (monoidClassifying (OrthogonalMatrices d))).homology n),
      ∃ M, OrthogonalFromUnitary d n M x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d x
    cases n with
    | zero =>
      refine ⟨d,le_rfl.trans (Nat.le_add_right d d),
        freeHomologyMap (monoidClassifyingMap (orthogonalComplexificationHom d)) 0 x,?_⟩
      rw [complexification_realification_homology]
      exact monoidClassifyingMap_vertex _ _ 0 rfl x
    | succ n =>
      let A := OrthogonalMatrices d
      let B := monoidClassifying (OrthogonalMatrices d)
      let σ := matrixBlockSum d d
      let z := freeHomologyMap (classifyingDiagonal B) (n+1) x
      let w := z-classifyingProductHomology (ContinuousMonoidHom.id A) 1 (n+1) z-
        classifyingProductHomology 1 (ContinuousMonoidHom.id A) (n+1) z+
        classifyingProductHomology 1 (ContinuousMonoidHom.id A) (n+1)
          (classifyingProductHomology (ContinuousMonoidHom.id A) 1 (n+1) z)
      have hw : ∃ M, OrthogonalFromUnitary (d+d) (n+1) M
          (freeHomologyMap (classifyingSum σ) (n+1) w) := by
        refine classifyingReducedCross_induction (A:=OrthogonalMatrices d) n
          (fun u => ∃ M, OrthogonalFromUnitary (d+d) (n+1) M
            (freeHomologyMap (classifyingSum (matrixBlockSum d d)) (n+1) u)) ?_ ?_ ?_ z
        · refine ⟨d,le_rfl,0,?_⟩
          rw [map_zero,map_zero,map_zero]
        · rintro a b ⟨M,ha⟩ ⟨M',hb⟩
          obtain ⟨h₁,y₁,e₁⟩ := ha.mono (le_max_left M M')
          obtain ⟨h₂,y₂,e₂⟩ := hb.mono (le_max_right M M')
          refine ⟨max M M',h₁,y₁+y₂,?_⟩
          rw [map_add,map_add,map_add,e₁,e₂]
        · intro p q h a b hp hq
          obtain ⟨M₁,h₁⟩ := ih p (by omega) d (chainClass _ p a)
          obtain ⟨M₂,h₂⟩ := ih q (by omega) d (chainClass _ q b)
          let M := max d (max M₁ M₂)
          have hdM : d≤ M := le_max_left _ _
          obtain ⟨_,y₁,e₁⟩ := h₁.mono (show M₁≤ M from (le_max_left _ _).trans (le_max_right _ _))
          obtain ⟨_,y₂,e₂⟩ := h₂.mono (show M₂≤ M from (le_max_right _ _).trans (le_max_right _ _))
          obtain ⟨c₁,hc₁⟩ := chainClass_surjective (freeSimplicialComplex (monoidClassifying (UnitaryMatrices M))) p y₁
          obtain ⟨c₂,hc₂⟩ := chainClass_surjective (freeSimplicialComplex (monoidClassifying (UnitaryMatrices M))) q y₂
          have hdMM : d≤ M+M := hdM.trans (Nat.le_add_right M M)
          refine ⟨M+M,Nat.add_le_add hdMM hdMM,
            freeHomologyMap (classifyingSum (unitaryBlockSum M M)) (n+1)
              (simplicialPureCrossClass (n+1) p q h c₁ c₂),?_⟩
          rw [matrixBlockSum_include_homology d (M+M) hdMM (Nat.add_le_add hdM hdM)]
          have hc : freeHomologyMap (simplicialProductMap
                (monoidClassifyingMap (orthogonalInclude d (M+M) hdMM))
                (monoidClassifyingMap (orthogonalInclude d (M+M) hdMM))) (n+1)
                (simplicialPureCrossClass (n+1) p q h a b)=
              freeHomologyMap (simplicialProductMap (monoidClassifyingMap (unitaryRealificationDouble M))
                (monoidClassifyingMap (unitaryRealificationDouble M))) (n+1)
                (simplicialPureCrossClass (n+1) p q h c₁ c₂) := by
            refine (simplicialPureCrossClass_natural _ _ (n+1) p q h a b).trans
              ((simplicialPureCrossClass_congr _ _ _ _ _ _ _ _ ?_ ?_).trans
                (simplicialPureCrossClass_natural _ _ (n+1) p q h c₁ c₂).symm)
            · rw [simplicialCycleMap_class,simplicialCycleMap_class,hc₁]
              exact e₁
            · rw [simplicialCycleMap_class,simplicialCycleMap_class,hc₂]
              exact e₂
          rw [hc]
          have hs : simplicialProductMap (monoidClassifyingMap (unitaryRealificationDouble M))
                (monoidClassifyingMap (unitaryRealificationDouble M)) ≫
                  classifyingSum (matrixBlockSum (M+M) (M+M))=
              classifyingSum (unitaryBlockSum M M) ≫
                monoidClassifyingMap (unitaryRealificationDouble (M+M)) := by
            rw [classifyingSum_productMap,classifyingSum_map,unitaryRealificationDouble_sum]
          rw [←freeHomologyMap_comp_apply,hs,freeHomologyMap_comp_apply]
      obtain ⟨M₀,h₀⟩ := hw
      let M := max d M₀
      have hdM : d≤ M := le_max_left _ _
      obtain ⟨_,y,ey⟩ := h₀.mono (le_max_right d M₀)
      let MM := M+M
      have hdd : d+d≤ MM+MM := by
        change d+d≤(M+M)+(M+M)
        omega
      have hd : d≤ MM+MM := (Nat.le_add_right d d).trans hdd
      have hdM' : d≤ MM := hdM.trans (Nat.le_add_right M M)
      let J := freeHomologyMap (monoidClassifyingMap (orthogonalInclude (d+d) (MM+MM) hdd)) (n+1)
      let k := freeHomologyMap (monoidClassifyingMap (orthogonalComplexificationHom d)) (n+1) x
      let k' := freeHomologyMap (monoidClassifyingMap (unitaryInclude d MM hdM')) (n+1) k
      let y' := freeHomologyMap (monoidClassifyingMap (unitaryInclude M MM (Nat.le_add_right M M))) (n+1) y
      have hy : J (freeHomologyMap (classifyingSum σ) (n+1) w)=
          freeHomologyMap (monoidClassifyingMap (unitaryRealificationDouble MM)) (n+1) y' := by
        have hMM : M+M≤ MM+MM := by
          change M+M≤ (M+M)+(M+M)
          omega
        have e₁ : freeHomologyMap (monoidClassifyingMap (unitaryRealificationDouble MM)) (n+1) y'=
            freeHomologyMap (monoidClassifyingMap (orthogonalInclude (M+M) (MM+MM) hMM)) (n+1)
              (freeHomologyMap (monoidClassifyingMap (unitaryRealificationDouble M)) (n+1) y) := by
          change freeHomologyMap (monoidClassifyingMap (unitaryRealificationDouble MM)) (n+1)
            (freeHomologyMap (monoidClassifyingMap (unitaryInclude M MM (Nat.le_add_right M M))) (n+1) y)=_
          rw [←freeHomologyMap_comp_apply,←monoidClassifyingMap_comp,unitaryRealificationDouble_include,
            monoidClassifyingMap_comp,freeHomologyMap_comp_apply]
        have e₂ : freeHomologyMap (monoidClassifyingMap (orthogonalInclude (M+M) (MM+MM) hMM)) (n+1)
            (freeHomologyMap (monoidClassifyingMap (unitaryRealificationDouble M)) (n+1) y)=
              J (freeHomologyMap (classifyingSum σ) (n+1) w) := by
          rw [←ey,←freeHomologyMap_comp_apply,←monoidClassifyingMap_comp,orthogonalInclude_comp]
        exact (e₁.trans e₂).symm
      have hk : J (freeHomologyMap (monoidClassifyingMap
            (σ.comp (ContinuousMonoidHom.diag _))) (n+1) x)=
          freeHomologyMap (monoidClassifyingMap (unitaryRealificationDouble MM)) (n+1) k' := by
        rw [←complexification_realification_homology]
        change J (freeHomologyMap (monoidClassifyingMap (unitaryRealificationDouble d)) (n+1) k)=_
        change freeHomologyMap (monoidClassifyingMap (orthogonalInclude (d+d) (MM+MM) hdd)) (n+1)
          (freeHomologyMap (monoidClassifyingMap (unitaryRealificationDouble d)) (n+1) k)=_
        rw [show k'=freeHomologyMap (monoidClassifyingMap (unitaryInclude d MM hdM')) (n+1) k from rfl,
          ←freeHomologyMap_comp_apply (monoidClassifyingMap (unitaryRealificationDouble d)),
          ←monoidClassifyingMap_comp,←freeHomologyMap_comp_apply (monoidClassifyingMap (unitaryInclude d MM hdM')),
          ←monoidClassifyingMap_comp,unitaryRealificationDouble_include]
      have hi : J (freeHomologyMap (monoidClassifyingMap
            (σ.comp (ContinuousMonoidHom.inl _ _))) (n+1) x)=
          freeHomologyMap (monoidClassifyingMap (orthogonalInclude d (MM+MM) hd)) (n+1) x := by
        have he : σ.comp (ContinuousMonoidHom.inl _ _)=orthogonalInclude d (d+d) (Nat.le_add_right d d) := by
          apply ContinuousMonoidHom.ext
          intro a
          apply Subtype.ext
          ext i j
          change (matrixBlockSum d d (a,1)).val i j=(orthogonalInclude d (d+d) _ a).val i j
          rw [matrixBlockSum_val,orthogonalInclude_val]
          by_cases h₁ : i.val<d ∧ j.val<d
          · rw [dite_eq_left h₁,dite_eq_left h₁]
          · rw [dite_eq_right h₁,dite_eq_right h₁]
            by_cases h₂ : d≤ i.val ∧ d≤ j.val
            · rw [dite_eq_left h₂]
              change (1 : Matrix (Fin d) (Fin d) ℝ) _ _=_
              rw [Matrix.one_apply]
              refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
              rw [Fin.ext_iff]
              change i.val-d=j.val-d ↔ i.val=j.val
              omega
            · have hi := i.isLt
              have hj := j.isLt
              rw [dite_eq_right h₂,ite_eq_right]
              omega
        change freeHomologyMap (monoidClassifyingMap (orthogonalInclude (d+d) (MM+MM) hdd)) (n+1) _=_
        rw [he,←freeHomologyMap_comp_apply,←monoidClassifyingMap_comp,orthogonalInclude_comp]
      have hadd := classifyingSum_addition σ n x
      change freeHomologyMap (classifyingSum σ) (n+1) w=_ at hadd
      rw [matrixBlockSum_swap_homology d (n+1) x] at hadd
      have hJ := congrArg J hadd
      rw [map_sub,map_sub,hy,hk,hi] at hJ
      refine ⟨MM,hd,(2:ℚ)⁻¹ • (k'-y'),?_⟩
      rw [map_smul,map_sub,hJ]
      have h2 (u v : (freeSimplicialComplex (monoidClassifying (OrthogonalMatrices (MM+MM)))).homology (n+1)) :
          v=(2:ℚ)⁻¹ • (u-(u-v-v)) := by
        have he : u-(u-v-v)=(2:ℚ) • v := by
          rw [two_smul]
          abel
        rw [he,inv_smul_smul₀ (two_ne_zero' ℚ)]
      exact h2 _ _

theorem stableUnitaryRealification_homology_surjective (n : ℕ) :
    Function.Surjective (freeHomologyMap stableUnitaryRealificationClassifying n) := by
  intro z
  have hinj (d q : ℕ) : Function.Injective (fun a : (orthogonalBundleClassifyingSimplicialSet d) _⦋q⦌ =>
      (orthogonalBundleClassifying_stabilize d).app _ a) := by
    intro a b h
    let s : SingleObj (OrthogonalFiberHomeomorphism (SimplexWeight ⦋q⦌) d) ⥤
        SingleObj (OrthogonalFiberHomeomorphism (SimplexWeight ⦋q⦌) (d+1)) :=
      SingleObj.mapHom _ _ (OrthogonalFiberHomeomorphism.stabilize (X:=SimplexWeight ⦋q⦌) d)
    have hs : Function.Injective
        (OrthogonalFiberHomeomorphism.stabilize (X:=SimplexWeight ⦋q⦌) d) := by
      intro e f he
      apply Subtype.ext
      apply Subtype.ext
      apply Homeomorph.ext
      intro w
      have hh := congrArg (fun k : OrthogonalFiberHomeomorphism (SimplexWeight ⦋q⦌) (d+1) =>
        k.val.val (w.1,Fin.snoc w.2 0)) he
      change ((e.val.val (w.1,Fin.init (Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) w.2 0))).1,
          Fin.snoc (α:=fun _ : Fin (d+1) => ℝ)
            (e.val.val (w.1,Fin.init (Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) w.2 0))).2
            (Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) w.2 0 (Fin.last d)))=
        ((f.val.val (w.1,Fin.init (Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) w.2 0))).1,
          Fin.snoc (α:=fun _ : Fin (d+1) => ℝ)
            (f.val.val (w.1,Fin.init (Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) w.2 0))).2
            (Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) w.2 0 (Fin.last d))) at hh
      rw [Fin.init_snoc (α:=fun _ : Fin (d+1) => ℝ)] at hh
      have h₁ := congrArg Prod.fst hh
      have h₂ := congrArg (fun v : Fin (d+1) → ℝ => Fin.init v) (congrArg Prod.snd hh)
      simp only [Fin.init_snoc] at h₂
      exact Prod.ext h₁ h₂
    let a' : ComposableArrows (SingleObj (OrthogonalFiberHomeomorphism (SimplexWeight ⦋q⦌) d)) q := a
    let b' : ComposableArrows (SingleObj (OrthogonalFiberHomeomorphism (SimplexWeight ⦋q⦌) d)) q := b
    have hh : a' ⋙ s=b' ⋙ s := h
    change a'=b'
    refine singleObj_functor_ext (fun i j u => ?_)
    apply hs
    exact eq_of_heq (by
      have h₁ : HEq ((a' ⋙ s).map u) ((b' ⋙ s).map u) := by rw [hh]
      exact h₁)
  obtain ⟨d,x,hx⟩ := freeHomology_sequence_surjective orthogonalBundleClassifyingSimplicialSet
    orthogonalBundleClassifying_stabilize hinj n z
  let e := singularOrthogonalFiberHomeomorphisms_matrices d
  let x' : (freeSimplicialComplex (monoidClassifying (OrthogonalMatrices d))).homology n :=
    freeHomologyMap (simplicialMonoidClassifyingSpace_map e.hom) n x
  have hx' : freeHomologyMap (orthogonalMatrixStage d) n x'=z := by
    have he : simplicialMonoidClassifyingSpace_map e.hom ≫ orthogonalMatrixStage d=
        colimit.ι (Functor.ofSequence orthogonalBundleClassifying_stabilize) d := by
      have h : simplicialMonoidClassifyingSpace_map e.hom ≫ simplicialMonoidClassifyingSpace_map e.inv=
          𝟙 (orthogonalBundleClassifyingSimplicialSet d) := by
        refine (simplicialMonoidClassifyingSpace_map_comp _ _).symm.trans ?_
        rw [e.hom_inv_id]
        apply NatTrans.ext
        funext m
        apply ConcreteCategory.hom_ext
        intro s
        rfl
      unfold orthogonalMatrixStage
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun t => t ≫ colimit.ι (Functor.ofSequence orthogonalBundleClassifying_stabilize) d) h).trans
          (Category.id_comp _))
    exact (freeHomologyMap_comp_apply (simplicialMonoidClassifyingSpace_map e.hom) (orthogonalMatrixStage d)
      n x).symm.trans ((congrArg (fun t => freeHomologyMap t n x) he).trans hx)
  obtain ⟨M,h,y,hy⟩ := orthogonalMatrix_homology_from_unitary n d x'
  refine ⟨freeHomologyMap (colimit.ι (Functor.ofSequence unitaryBundleClassifying_stabilize) M) n y,?_⟩
  exact (freeHomologyMap_comp_apply _ _ n y).symm.trans
    ((congrArg (fun t => freeHomologyMap t n y) (unitaryRealificationDouble_stage M).symm).trans
      ((freeHomologyMap_comp_apply _ _ n y).trans
        ((congrArg (freeHomologyMap (orthogonalMatrixStage (M+M)) n) hy.symm).trans
          ((freeHomologyMap_comp_apply _ _ n x').symm.trans
            ((congrArg (fun t => freeHomologyMap t n x')
              (orthogonalMatrixStage_include d (M+M) h)).trans hx')))))

theorem stableOrthogonal_torus_detection_of_unitary (n : ℕ)
    (unitaryDetection : Function.Injective
      (fun a : simplicialFreeCohomology stableUnitaryBundleClassifyingSimplicialSet n =>
        fun r => simplicialClassPullback (torusStableUnitaryClassifying r) n a)) :
    Function.Injective (fun a : simplicialFreeCohomology stableOrthogonalBundleClassifyingSimplicialSet n =>
      fun r => simplicialClassPullback (torusStableOrthogonalClassifying r) n a) := by
  intro a b h
  have hinj : Function.Injective (simplicialClassPullback stableUnitaryRealificationClassifying n) := by
    intro u v huv
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := stableUnitaryRealification_homology_surjective n z
    have he := LinearMap.congr_fun huv y
    rw [simplicialClassPullback_apply_homology,simplicialClassPullback_apply_homology] at he
    exact he
  apply hinj
  apply unitaryDetection
  funext r
  have hf (c : simplicialFreeCohomology stableOrthogonalBundleClassifyingSimplicialSet n) :
      simplicialClassPullback (torusStableUnitaryClassifying r) n
        (simplicialClassPullback stableUnitaryRealificationClassifying n c)=
          simplicialClassPullback (torusStableOrthogonalClassifying r) n c :=
    (simplicialClassPullback_comp _ _ n c).trans
      (congrArg (fun t => simplicialClassPullback t n c) (torusStableOrthogonalClassifying_realification r))
  exact (hf a).trans ((congrFun h r).trans (hf b).symm)

end Novikov.PontryaginDef
