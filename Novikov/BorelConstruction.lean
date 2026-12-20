module

public import Novikov.CarriedChains
public import Novikov.EuclideanLocalHomology
public import Novikov.SingularHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial

namespace Novikov.PontryaginDef

section Bar

variable {A : Type} [TopologicalSpace A] [Monoid A] [ContinuousMul A]

def barArrow {q : SimplexCategory} (x : (monoidClassifying A).obj (op q)) (i j : Fin (q.len+1)) (h : i≤j) :
    C(SimplexWeight q,A) :=
  show C(SimplexWeight q,A) from (asClassifyingSimplex x).map (homOfLE h)

theorem barArrow_self {q : SimplexCategory} (x : (monoidClassifying A).obj (op q)) (i : Fin (q.len+1)) :
    barArrow x i i le_rfl=1 := by
  change (show C(SimplexWeight q,A) from (asClassifyingSimplex x).map (𝟙 i))=1
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem barArrow_comp {q : SimplexCategory} (x : (monoidClassifying A).obj (op q))
    (i j k : Fin (q.len+1)) (hij : i≤j) (hjk : j≤k) :
    barArrow x i k (hij.trans hjk)=barArrow x j k hjk*barArrow x i j hij := by
  change (show C(SimplexWeight q,A) from (asClassifyingSimplex x).map (homOfLE hij ≫ homOfLE hjk))=_
  rw [CategoryTheory.Functor.map_comp]
  rfl

theorem barArrow_trivial (q : SimplexCategory) (i j : Fin (q.len+1)) (h : i≤j) :
    barArrow (trivialClassifyingSimplex A q) i j h=1 :=
  rfl

theorem barArrow_face {a q : SimplexCategory} (σ : (monoidClassifying A).obj (op a)) (θ : q ⟶ a)
    (i j : Fin (q.len+1)) (h : i≤j) (t : SimplexWeight q) :
    barArrow (A := A) ((monoidClassifying A).map θ.op σ) i j h t=
      barArrow σ (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom.monotone h) (simplexWeightsMap θ t) :=
  rfl

theorem monoidClassifying_map_trivial {q r : SimplexCategoryᵒᵖ} (θ : q ⟶ r) :
    (monoidClassifying A).map θ (trivialClassifyingSimplex A q.unop)=trivialClassifyingSimplex A r.unop := by
  change (_ : classifyingSimplex A r.unop)=(Functor.const (Fin (r.unop.len+1))).obj (SingleObj.star _)
  refine singleObj_functor_ext (fun i j u => ?_)
  rfl

end Bar

section Product

variable (K : SSet.{0}) (a : SimplexCategory)

def simplicialProductVertex (x : K.Elements) :
    (fiberObject (simplicialProductSnd (SSet.stdSimplex.{0}.obj a) K) x) _⦋0⦌ :=
  ⟨(SimplexCategory.const ⦋0⦌ x.obj.unop 0,
    (SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const ⦋0⦌ a 0),
      K.map (SimplexCategory.const ⦋0⦌ x.obj.unop 0).op x.val)),rfl⟩

theorem simplicialProduct_fiber_ext (x : K.Elements) {q : SimplexCategoryᵒᵖ}
    (u v : (fiberObject (simplicialProductSnd (SSet.stdSimplex.{0}.obj a) K) x).obj q)
    (h₁ : u.1.1=v.1.1) (h₂ : u.1.2.1=v.1.2.1) : u=v := by
  apply Subtype.ext
  refine Prod.ext h₁ (Prod.ext h₂ ?_)
  have hu : u.1.2.2=K.map u.1.1.op x.val := u.2
  have hv : v.1.2.2=K.map v.1.1.op x.val := v.2
  rw [hu,hv,h₁]

theorem simplicialProduct_fiber_contraction (x : K.Elements) :
    SimplicialContraction (fiberObject (simplicialProductSnd (SSet.stdSimplex.{0}.obj a) K) x) := by
  refine ⟨simplicialProductVertex K a x,⟨
    { h :=
        { app := fun Δ => TypeCat.ofHom fun z =>
            ⟨(standardSimplexContractionSimplex z.1.1.1 (SSet.stdSimplex.asOrderHom z.2),
              (SSet.stdSimplex.objEquiv.{0}.symm (standardSimplexContractionSimplex
                  (SSet.stdSimplex.objEquiv.{0} z.1.1.2.1) (SSet.stdSimplex.asOrderHom z.2)),
                K.map (standardSimplexContractionSimplex z.1.1.1
                  (SSet.stdSimplex.asOrderHom z.2)).op x.val)),rfl⟩
          naturality := fun _ _ _ => by
            apply ConcreteCategory.hom_ext
            intro z
            refine simplicialProduct_fiber_ext K a x _ _ ?_ ?_
            · apply SimplexCategory.Hom.ext
              apply OrderHom.ext
              funext j
              rfl
            · apply SSet.stdSimplex.objEquiv.{0}.injective
              apply SimplexCategory.Hom.ext
              apply OrderHom.ext
              funext j
              rfl }
      h₀ := by
        apply NatTrans.ext
        funext Δ
        apply ConcreteCategory.hom_ext
        intro z
        refine simplicialProduct_fiber_ext K a x _ _ ?_ ?_
        · apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext j
          rfl
        · apply SSet.stdSimplex.objEquiv.{0}.injective
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext j
          rfl
      h₁ := by
        apply NatTrans.ext
        funext Δ
        apply ConcreteCategory.hom_ext
        intro z
        refine simplicialProduct_fiber_ext K a x _ _ ?_ ?_
        · apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext j
          rfl
        · apply SSet.stdSimplex.objEquiv.{0}.injective
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext j
          rfl
      rel := by
        ext Δ p
        exact False.elim p.1.property }⟩⟩

theorem simplicialProductSnd_homology_bijective (k : ℕ) :
    Function.Bijective (freeHomologyMap (simplicialProductSnd (SSet.stdSimplex.{0}.obj a) K) k) :=
  freeHomologyMap_bijective_of_contractible_fibers _ (simplicialProduct_fiber_contraction K a) k

end Product

section Borel

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (F : Type) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

abbrev borelFiber : SSet.{0} := TopCat.toSSet.obj (TopCat.of F)

variable {F}

def borelValue {q : SimplexCategoryᵒᵖ} (s : (borelFiber F).obj q) : C(SimplexWeight q.unop,F) :=
  TopCat.toSSetObjEquiv (TopCat.of F) q s

def borelSimplex {q : SimplexCategoryᵒᵖ} (s : C(SimplexWeight q.unop,F)) : (borelFiber F).obj q :=
  (TopCat.toSSetObjEquiv (TopCat.of F) q).symm s

theorem borelValue_borelSimplex {q : SimplexCategoryᵒᵖ} (s : C(SimplexWeight q.unop,F)) :
    borelValue (borelSimplex s)=s :=
  (TopCat.toSSetObjEquiv (TopCat.of F) q).apply_symm_apply s

theorem borelSimplex_borelValue {q : SimplexCategoryᵒᵖ} (s : (borelFiber F).obj q) :
    borelSimplex (borelValue s)=s :=
  (TopCat.toSSetObjEquiv (TopCat.of F) q).symm_apply_apply s

theorem borelValue_map {q r : SimplexCategoryᵒᵖ} (φ : q ⟶ r) (s : (borelFiber F).obj q) :
    borelValue ((borelFiber F).map φ s)=(borelValue s).comp (simplexWeightsMap φ.unop) :=
  rfl

theorem borelValue_injective {q : SimplexCategoryᵒᵖ} {s t : (borelFiber F).obj q}
    (h : borelValue s=borelValue t) : s=t :=
  (TopCat.toSSetObjEquiv (TopCat.of F) q).injective h

theorem borelSimplex_map {q r : SimplexCategoryᵒᵖ} (φ : q ⟶ r) (s : C(SimplexWeight q.unop,F)) :
    (borelFiber F).map φ (borelSimplex s)=borelSimplex (s.comp (simplexWeightsMap φ.unop)) := by
  apply borelValue_injective
  rw [borelValue_map,borelValue_borelSimplex,borelValue_borelSimplex]

variable {G}

def borelTwist {X : Type*} [TopologicalSpace X] (g : C(X,G)) (s : C(X,F)) : C(X,F) :=
  ⟨fun t => g t • s t,g.continuous.smul s.continuous⟩

omit [IsTopologicalGroup G] in
theorem borelTwist_one {X : Type*} [TopologicalSpace X] (s : C(X,F)) : borelTwist (1 : C(X,G)) s=s :=
  ContinuousMap.ext fun t => one_smul G (s t)

theorem borelTwist_mul {X : Type*} [TopologicalSpace X] (g h : C(X,G)) (s : C(X,F)) :
    borelTwist g (borelTwist h s)=borelTwist (g*h) s :=
  ContinuousMap.ext fun t => (mul_smul (g t) (h t) (s t)).symm

omit [IsTopologicalGroup G] in
theorem borelTwist_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X,G)) (s : C(X,F))
    (ρ : C(Y,X)) : (borelTwist g s).comp ρ=borelTwist (g.comp ρ) (s.comp ρ) :=
  rfl

def borelChartTwist {a q : SimplexCategory} (σ : (monoidClassifying G).obj (op a)) (θ : q ⟶ a) :
    C(SimplexWeight q,G) :=
  (barArrow σ 0 (θ.toOrderHom 0) (Fin.zero_le _)).comp (simplexWeightsMap θ)

theorem borelChartTwist_comp {a b q : SimplexCategory} (σ : (monoidClassifying G).obj (op a)) (θ : b ⟶ a)
    (ψ : q ⟶ b) :
    borelChartTwist σ (ψ ≫ θ)=
      borelChartTwist ((monoidClassifying G).map θ.op σ) ψ*(borelChartTwist σ θ).comp (simplexWeightsMap ψ) := by
  apply ContinuousMap.ext
  intro t
  change barArrow σ 0 (θ.toOrderHom (ψ.toOrderHom 0)) (Fin.zero_le _) (simplexWeightsMap (ψ ≫ θ) t)=
    barArrow σ (θ.toOrderHom 0) (θ.toOrderHom (ψ.toOrderHom 0)) (θ.toOrderHom.monotone (Fin.zero_le _))
        (simplexWeightsMap θ (simplexWeightsMap ψ t))*
      barArrow σ 0 (θ.toOrderHom 0) (Fin.zero_le _) (simplexWeightsMap θ (simplexWeightsMap ψ t))
  rw [simplexWeightsMap_comp,ContinuousMap.comp_apply,←ContinuousMap.mul_apply,←barArrow_comp]

theorem borelChartTwist_id {a : SimplexCategory} (σ : (monoidClassifying G).obj (op a)) :
    borelChartTwist σ (𝟙 a)=1 := by
  apply ContinuousMap.ext
  intro t
  change barArrow σ 0 0 (Fin.zero_le _) (simplexWeightsMap (𝟙 a) t)=1
  rw [barArrow_self,ContinuousMap.one_apply]

theorem borelChartTwist_trivial {a q : SimplexCategory} (θ : q ⟶ a) :
    borelChartTwist (trivialClassifyingSimplex G a) θ=1 := by
  apply ContinuousMap.ext
  intro t
  change barArrow (trivialClassifyingSimplex G a) 0 (θ.toOrderHom 0) (Fin.zero_le _)
    (simplexWeightsMap θ t)=1
  rw [barArrow_trivial,ContinuousMap.one_apply]

variable (G F)

def borelSpace : SSet.{0} where
  obj q := (monoidClassifying G).obj q × C(SimplexWeight q.unop,F)
  map θ := TypeCat.ofHom fun z => ((monoidClassifying G).map θ z.1,
    borelTwist (borelChartTwist z.1 θ.unop) (z.2.comp (simplexWeightsMap θ.unop)))
  map_id q := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Prod.ext (ConcreteCategory.congr_hom ((monoidClassifying G).map_id q) z.1) ?_
    change borelTwist (borelChartTwist z.1 (𝟙 q.unop)) (z.2.comp (simplexWeightsMap (𝟙 q.unop)))=z.2
    rw [borelChartTwist_id,borelTwist_one,simplexWeightsMap_id,ContinuousMap.comp_id]
  map_comp {q r s} θ θ' := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Prod.ext (ConcreteCategory.congr_hom ((monoidClassifying G).map_comp θ θ') z.1) ?_
    change borelTwist (borelChartTwist z.1 (θ'.unop ≫ θ.unop))
        (z.2.comp (simplexWeightsMap (θ'.unop ≫ θ.unop)))=
      borelTwist (borelChartTwist ((monoidClassifying G).map θ.unop.op z.1) θ'.unop)
        ((borelTwist (borelChartTwist z.1 θ.unop) (z.2.comp (simplexWeightsMap θ.unop))).comp
          (simplexWeightsMap θ'.unop))
    rw [borelChartTwist_comp,←borelTwist_mul,simplexWeightsMap_comp]
    rfl

def borelProjection : borelSpace G F ⟶ monoidClassifying G where
  app _ := TypeCat.ofHom Prod.fst
  naturality _ _ _ := rfl

def borelFiberInclusion : borelFiber F ⟶ borelSpace G F where
  app q := TypeCat.ofHom fun s => (trivialClassifyingSimplex G q.unop,borelValue s)
  naturality q r θ := by
    apply ConcreteCategory.hom_ext
    intro s
    refine Prod.ext (monoidClassifying_map_trivial θ).symm ?_
    change borelValue ((borelFiber F).map θ s)=
      borelTwist (borelChartTwist (trivialClassifyingSimplex G q.unop) θ.unop)
        ((borelValue s).comp (simplexWeightsMap θ.unop))
    rw [borelChartTwist_trivial,borelTwist_one,borelValue_map]

abbrev borelProduct (a : SimplexCategory) : SSet.{0} :=
  simplicialProduct (SSet.stdSimplex.{0}.obj a) (borelFiber F)

variable {G F}

def borelChart {a : SimplexCategory} (σ : (monoidClassifying G).obj (op a)) :
    borelProduct F a ⟶ borelSpace G F where
  app q := TypeCat.ofHom fun z => ((monoidClassifying G).map (SSet.stdSimplex.objEquiv.{0} z.1).op σ,
    borelTwist (borelChartTwist σ (SSet.stdSimplex.objEquiv.{0} z.1)) (borelValue z.2))
  naturality q r φ := by
    apply ConcreteCategory.hom_ext
    intro z
    let θ : q.unop ⟶ a := SSet.stdSimplex.objEquiv.{0} z.1
    refine Prod.ext ?_ ?_
    · change (monoidClassifying G).map (φ.unop ≫ θ).op σ=
        (monoidClassifying G).map φ ((monoidClassifying G).map θ.op σ)
      rw [show (φ.unop ≫ θ).op=θ.op ≫ φ from rfl,Functor.map_comp]
      rfl
    · change borelTwist (borelChartTwist σ (φ.unop ≫ θ)) (borelValue ((borelFiber F).map φ z.2))=
        borelTwist (borelChartTwist ((monoidClassifying G).map θ.op σ) φ.unop)
          ((borelTwist (borelChartTwist σ θ) (borelValue z.2)).comp (simplexWeightsMap φ.unop))
      rw [borelChartTwist_comp,←borelTwist_mul,borelValue_map]
      rfl

def borelTransitionFun {a b : SimplexCategory} (σ : (monoidClassifying G).obj (op a)) (θ : b ⟶ a)
    {q : SimplexCategoryᵒᵖ} (z : (borelProduct F b).obj q) : (borelProduct F a).obj q :=
  (SSet.stdSimplex.objEquiv.{0}.symm (SSet.stdSimplex.objEquiv.{0} z.1 ≫ θ),
    borelSimplex (borelTwist ((borelChartTwist σ θ).comp
      (simplexWeightsMap (SSet.stdSimplex.objEquiv.{0} z.1)))⁻¹ (borelValue z.2)))

theorem borelTransitionFun_natural {a b : SimplexCategory} (σ : (monoidClassifying G).obj (op a))
    (θ : b ⟶ a) {q r : SimplexCategoryᵒᵖ} (φ : q ⟶ r) (z : (borelProduct F b).obj q) :
    borelTransitionFun σ θ ((borelProduct F b).map φ z)=
      (borelProduct F a).map φ (borelTransitionFun σ θ z) := by
  refine Prod.ext ?_ ?_
  · change SSet.stdSimplex.objEquiv.{0}.symm ((φ.unop ≫ SSet.stdSimplex.objEquiv.{0} z.1) ≫ θ)=
      SSet.stdSimplex.objEquiv.{0}.symm (φ.unop ≫ SSet.stdSimplex.objEquiv.{0} z.1 ≫ θ)
    rw [Category.assoc]
  · change borelSimplex (borelTwist
        ((borelChartTwist σ θ).comp (simplexWeightsMap (φ.unop ≫ SSet.stdSimplex.objEquiv.{0} z.1)))⁻¹
        (borelValue ((borelFiber F).map φ z.2)))=
      (borelFiber F).map φ (borelSimplex (borelTwist
        ((borelChartTwist σ θ).comp (simplexWeightsMap (SSet.stdSimplex.objEquiv.{0} z.1)))⁻¹
        (borelValue z.2)))
    rw [borelSimplex_map,borelValue_map,simplexWeightsMap_comp,borelTwist_comp]
    rfl

def borelTransition {a b : SimplexCategory} (σ : (monoidClassifying G).obj (op a)) (θ : b ⟶ a) :
    borelProduct F b ⟶ borelProduct F a where
  app _ := TypeCat.ofHom (borelTransitionFun σ θ)
  naturality _ _ φ := by
    apply ConcreteCategory.hom_ext
    intro z
    exact borelTransitionFun_natural σ θ φ z

theorem borelTransition_fiber {a b : SimplexCategory} (σ : (monoidClassifying G).obj (op a)) (θ : b ⟶ a)
    {q : SimplexCategoryᵒᵖ} (z : (borelProduct F b).obj q) :
    borelValue ((borelTransition σ θ).app q z).2=
      borelTwist ((borelChartTwist σ θ).comp (simplexWeightsMap (SSet.stdSimplex.objEquiv.{0} z.1)))⁻¹
        (borelValue z.2) :=
  borelValue_borelSimplex _

theorem borelTransition_value {a b : SimplexCategory} (σ : (monoidClassifying G).obj (op a)) (θ : b ⟶ a)
    {q : SimplexCategoryᵒᵖ} (z : (borelProduct F b).obj q) (t : SimplexWeight q.unop) :
    borelValue ((borelTransition σ θ).app q z).2 t=
      (barArrow σ 0 (θ.toOrderHom 0) (Fin.zero_le _)
        (simplexWeightsMap θ (simplexWeightsMap (SSet.stdSimplex.objEquiv.{0} z.1) t)))⁻¹ • borelValue z.2 t :=
  congrArg (fun f : C(SimplexWeight q.unop,F) => f t) (borelTransition_fiber σ θ z)

theorem borelTransition_chart {a b : SimplexCategory} (σ : (monoidClassifying G).obj (op a)) (θ : b ⟶ a) :
    borelTransition (F := F) σ θ ≫ borelChart σ=borelChart ((monoidClassifying G).map θ.op σ) := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro z
  let ψ : q.unop ⟶ b := SSet.stdSimplex.objEquiv.{0} z.1
  refine Prod.ext ?_ ?_
  · change (monoidClassifying G).map (ψ ≫ θ).op σ=
      (monoidClassifying G).map ψ.op ((monoidClassifying G).map θ.op σ)
    rw [show (ψ ≫ θ).op=θ.op ≫ ψ.op from rfl,Functor.map_comp]
    rfl
  · change borelTwist (borelChartTwist σ (ψ ≫ θ)) (borelValue ((borelTransition σ θ).app q z).2)=
      borelTwist (borelChartTwist ((monoidClassifying G).map θ.op σ) ψ) (borelValue z.2)
    rw [borelTransition_fiber,borelTwist_mul,borelChartTwist_comp,mul_inv_cancel_right]

theorem borelTransition_id {a : SimplexCategory} (σ : (monoidClassifying G).obj (op a)) :
    borelTransition (F := F) σ (𝟙 a)=𝟙 _ := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro z
  refine Prod.ext ?_ ?_
  · change SSet.stdSimplex.objEquiv.{0}.symm (SSet.stdSimplex.objEquiv.{0} z.1 ≫ 𝟙 a)=z.1
    rw [Category.comp_id,Equiv.symm_apply_apply]
  apply borelValue_injective
  change borelValue ((borelTransition σ (𝟙 a)).app q z).2=borelValue z.2
  rw [borelTransition_fiber,borelChartTwist_id]
  exact (congrArg (fun g : C(SimplexWeight q.unop,G) => borelTwist g (borelValue z.2)) inv_one).trans
    (borelTwist_one _)

theorem borelTransition_comp {a b c : SimplexCategory} (σ : (monoidClassifying G).obj (op a)) (θ : b ⟶ a)
    (θ' : c ⟶ b) :
    borelTransition (F := F) ((monoidClassifying G).map θ.op σ) θ' ≫ borelTransition σ θ=
      borelTransition σ (θ' ≫ θ) := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro z
  refine Prod.ext ?_ ?_
  · change SSet.stdSimplex.objEquiv.{0}.symm (SSet.stdSimplex.objEquiv.{0}
        (SSet.stdSimplex.objEquiv.{0}.symm (SSet.stdSimplex.objEquiv.{0} z.1 ≫ θ')) ≫ θ)=
      SSet.stdSimplex.objEquiv.{0}.symm (SSet.stdSimplex.objEquiv.{0} z.1 ≫ θ' ≫ θ)
    rw [Equiv.apply_symm_apply,Category.assoc]
  apply borelValue_injective
  let ψ : q.unop ⟶ c := SSet.stdSimplex.objEquiv.{0} z.1
  change borelValue ((borelTransition σ θ).app q
      ((borelTransition ((monoidClassifying G).map θ.op σ) θ').app q z)).2=
    borelValue ((borelTransition σ (θ' ≫ θ)).app q z).2
  rw [borelTransition_fiber σ (θ' ≫ θ),borelTransition_fiber σ θ,borelTransition_fiber,borelTwist_mul]
  refine congrArg (fun g => borelTwist g (borelValue z.2)) ?_
  have h : (SSet.stdSimplex.objEquiv.{0} ((borelTransition (F := F)
      ((monoidClassifying G).map θ.op σ) θ').app q z).1)=ψ ≫ θ' := Equiv.apply_symm_apply _ _
  rw [h,borelChartTwist_comp σ θ θ',ContinuousMap.mul_comp,mul_inv_rev,ContinuousMap.comp_assoc,
    simplexWeightsMap_comp]

variable (G F)

def borelFiberFunctor : (monoidClassifying G).Elementsᵒᵖ ⥤ SSet.{0} where
  obj x := borelProduct F x.unop.obj.unop
  map {x y} u := borelTransition y.unop.val u.unop.hom.unop
  map_id x := borelTransition_id _
  map_comp {x y z} u w := by
    have h : y.unop.val=(monoidClassifying G).map w.unop.hom z.unop.val := w.unop.map_val.symm
    change borelTransition z.unop.val (u.unop.hom.unop ≫ w.unop.hom.unop)=
      borelTransition y.unop.val u.unop.hom.unop ≫ borelTransition z.unop.val w.unop.hom.unop
    rw [h]
    exact (borelTransition_comp _ _ _).symm

def borelVertexInclusion (a : SimplexCategory) : borelFiber F ⟶ borelProduct F a where
  app q := TypeCat.ofHom fun s =>
    (SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const q.unop a 0),s)
  naturality q r φ := by
    apply ConcreteCategory.hom_ext
    intro s
    refine Prod.ext ?_ rfl
    apply SSet.stdSimplex.objEquiv.{0}.injective
    rfl

variable {G F}

theorem borelVertexInclusion_chart (σ : (monoidClassifying G).obj (op ⦋0⦌)) :
    borelVertexInclusion F ⦋0⦌ ≫ borelChart σ=borelFiberInclusion G F := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro s
  have hσ : σ=trivialClassifyingSimplex G ⦋0⦌ := classifyingSimplex_vertex σ
  subst hσ
  refine Prod.ext (monoidClassifying_map_trivial (SimplexCategory.const q.unop ⦋0⦌ 0).op) ?_
  change borelTwist (borelChartTwist (trivialClassifyingSimplex G ⦋0⦌)
    (SimplexCategory.const q.unop ⦋0⦌ 0)) (borelValue s)=borelValue s
  rw [borelChartTwist_trivial]
  exact borelTwist_one _

def borelActionMap (g : G) : TopCat.of F ⟶ TopCat.of F :=
  TopCat.ofHom ⟨fun p => g • p,continuous_const_smul g⟩

omit [IsTopologicalGroup G] in
theorem borelActionMap_homology [PathConnectedSpace G] (g : G) (k : ℕ)
    (x : (freeSimplicialComplex (borelFiber F)).homology k) :
    freeHomologyMap (TopCat.toSSet.map (borelActionMap (F := F) g)) k x=x := by
  let γ := (PathConnectedSpace.joined 1 g).somePath
  have h : rationalHomologyMap (𝟙 (TopCat.of F)) k=rationalHomologyMap (borelActionMap (F := F) g) k := by
    refine rationalHomologyMap_homotopy
      { toFun := fun z => γ z.1 • z.2
        continuous_toFun := (γ.continuous.comp continuous_fst).smul continuous_snd
        map_zero_left := fun p => by
          change γ 0 • p=p
          rw [γ.source,one_smul]
        map_one_left := fun p => by
          change γ 1 • p=g • p
          rw [γ.target] } k
  have hn := ConcreteCategory.congr_hom (freeSingularHomologyIso_natural (borelActionMap (F := F) g) k) x
  change (freeSingularHomologyIso (TopCat.of F) k).hom
      (freeHomologyMap (TopCat.toSSet.map (borelActionMap g)) k x)=
    rationalHomologyMap (borelActionMap g) k ((freeSingularHomologyIso (TopCat.of F) k).hom x) at hn
  rw [←h,rationalHomologyMap_id] at hn
  exact (freeSingularHomologyIso (TopCat.of F) k).toLinearEquiv.injective hn

end Borel

section Frames

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

def borelTarget {q : SimplexCategoryᵒᵖ} (y : (borelSpace G F).obj q) (i : Fin (q.unop.len+1)) :
    C(SimplexWeight q.unop,F) :=
  borelTwist (barArrow (A := G) y.1 0 i (Fin.zero_le _)) y.2

theorem borelTarget_map {q r : SimplexCategoryᵒᵖ} (θ : q ⟶ r) (y : (borelSpace G F).obj q)
    (i : Fin (r.unop.len+1)) :
    borelTarget ((borelSpace G F).map θ y) i=
      (borelTarget y (θ.unop.toOrderHom i)).comp (simplexWeightsMap θ.unop) := by
  apply ContinuousMap.ext
  intro t
  let u := simplexWeightsMap θ.unop t
  let x : (monoidClassifying G).obj (op q.unop) := y.1
  change barArrow x (θ.unop.toOrderHom 0) (θ.unop.toOrderHom i)
      (θ.unop.toOrderHom.monotone (Fin.zero_le _)) u •
      (barArrow x 0 (θ.unop.toOrderHom 0) (Fin.zero_le _) u • y.2 u)=
    barArrow x 0 (θ.unop.toOrderHom i) (Fin.zero_le _) u • y.2 u
  rw [←mul_smul,←ContinuousMap.mul_apply,←barArrow_comp]

variable (G) in
def borelFrames (p₀ : F) : SSet.{0} where
  obj q := {z : (borelSpace G F).obj q × (Fin (q.unop.len+1) → C(SimplexWeight q.unop,G)) //
    ∀ i t, z.2 i t • p₀=borelTarget z.1 i t}
  map {q r} θ := TypeCat.ofHom fun z => ⟨((borelSpace G F).map θ z.val.1,
      fun i => (z.val.2 (θ.unop.toOrderHom i)).comp (simplexWeightsMap θ.unop)),fun i t => by
    rw [borelTarget_map]
    exact z.property _ _⟩
  map_id q := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    refine Prod.ext (ConcreteCategory.congr_hom ((borelSpace G F).map_id q) z.val.1) ?_
    funext i
    change (z.val.2 i).comp (simplexWeightsMap (𝟙 q.unop))=z.val.2 i
    rw [simplexWeightsMap_id,ContinuousMap.comp_id]
  map_comp {q r s} θ θ' := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    refine Prod.ext (ConcreteCategory.congr_hom ((borelSpace G F).map_comp θ θ') z.val.1) ?_
    funext i
    change (z.val.2 (θ.unop.toOrderHom (θ'.unop.toOrderHom i))).comp (simplexWeightsMap (θ'.unop ≫ θ.unop))=
      ((z.val.2 (θ.unop.toOrderHom (θ'.unop.toOrderHom i))).comp (simplexWeightsMap θ.unop)).comp
        (simplexWeightsMap θ'.unop)
    rw [simplexWeightsMap_comp,ContinuousMap.comp_assoc]

def borelFramesProjection (p₀ : F) : borelFrames G p₀ ⟶ borelSpace G F where
  app _ := TypeCat.ofHom fun z => z.val.1
  naturality _ _ _ := rfl

def gaugeFrame {X : Type*} [TopologicalSpace X] (u v w : C(X,G)) (k : Fin 2) : C(X,G) :=
  u*(if k=0 then 1 else v⁻¹*w)

theorem gaugeFrame_zero {X : Type*} [TopologicalSpace X] (u v w : C(X,G)) : gaugeFrame u v w 0=u := by
  rw [gaugeFrame,ite_eq_left rfl,mul_one]

theorem gaugeFrame_one {X : Type*} [TopologicalSpace X] (v w : C(X,G)) : gaugeFrame v v w 1=w := by
  rw [gaugeFrame,ite_eq_right one_ne_zero,mul_inv_cancel_left]

theorem gaugeFrame_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (u v w : C(X,G)) (k : Fin 2)
    (ρ : C(Y,X)) : (gaugeFrame u v w k).comp ρ=gaugeFrame (u.comp ρ) (v.comp ρ) (w.comp ρ) k := by
  unfold gaugeFrame
  split_ifs <;> rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace F] [ContinuousSMul G F] in
theorem inv_mul_smul_of_smul_eq {g h : G} {p : F} (hgh : g • p=h • p) : (g⁻¹*h) • p=p := by
  rw [mul_smul,←hgh,inv_smul_smul]

omit [TopologicalSpace F] [ContinuousSMul G F] in
theorem gaugeFrame_smul {X : Type*} [TopologicalSpace X] (u v w : C(X,G)) (k : Fin 2) (p : F) (t : X)
    (h : v t • p=w t • p) : gaugeFrame u v w k t • p=u t • p := by
  unfold gaugeFrame
  split_ifs
  · rw [mul_one]
  · change (u t*((v t)⁻¹*w t)) • p=_
    rw [mul_smul,inv_mul_smul_of_smul_eq h]

theorem borelFrames_fiber_contraction (p₀ : F)
    (hlift : ∀ (k : ℕ) (T : C(SimplexWeight ⦋k⦌,F)), ∃ a : C(SimplexWeight ⦋k⦌,G), ∀ t, a t • p₀=T t)
    (x : (borelSpace G F).Elements) :
    SimplicialContraction (fiberObject (borelFramesProjection (G := G) p₀) x) := by
  let p : SimplexCategory := x.obj.unop
  let y : (borelSpace G F).obj (op p) := x.val
  have hex (j : Fin (p.len+1)) : ∃ b : C(SimplexWeight p,G), ∀ t, b t • p₀=borelTarget y j t :=
    hlift p.len (borelTarget y j)
  choose b hb using hex
  let E (q : SimplexCategory) (θ : q ⟶ p) (i : Fin (q.len+1)) : C(SimplexWeight q,G) :=
    (b (θ.toOrderHom i)).comp (simplexWeightsMap θ)
  have hE (q : SimplexCategory) (θ : q ⟶ p) (i : Fin (q.len+1)) (t : SimplexWeight q) :
      E q θ i t • p₀=borelTarget ((borelSpace G F).map θ.op y) i t := by
    rw [borelTarget_map]
    exact hb _ _
  let point (q : SimplexCategoryᵒᵖ) (θ : q.unop ⟶ p)
      (a : Fin (q.unop.len+1) → C(SimplexWeight q.unop,G))
      (ha : ∀ i t, a i t • p₀=borelTarget ((borelSpace G F).map θ.op y) i t) :
      (fiberObject (borelFramesProjection (G := G) p₀) x).obj q :=
    ⟨(θ,⟨((borelSpace G F).map θ.op y,a),ha⟩),rfl⟩
  have hfiber (q : SimplexCategoryᵒᵖ) (w : (fiberObject (borelFramesProjection (G := G) p₀) x).obj q)
      (i : Fin (q.unop.len+1)) (t : SimplexWeight q.unop) :
      w.val.2.val.2 i t • p₀=borelTarget ((borelSpace G F).map w.val.1.op y) i t := by
    have h : w.val.2.val.1=(borelSpace G F).map w.val.1.op y := w.property
    rw [←h]
    exact w.val.2.property i t
  let θ₀ : ⦋0⦌ ⟶ p := SimplexCategory.const ⦋0⦌ p 0
  let v : (fiberObject (borelFramesProjection (G := G) p₀) x) _⦋0⦌ :=
    point (op ⦋0⦌) θ₀ (E ⦋0⦌ θ₀) (hE ⦋0⦌ θ₀)
  let H (q : SimplexCategoryᵒᵖ) (w : (fiberObject (borelFramesProjection (G := G) p₀) x).obj q)
      (e : Fin (q.unop.len+1) →o Fin 2) : (fiberObject (borelFramesProjection (G := G) p₀) x).obj q :=
    let θ' := standardSimplexContractionSimplex w.val.1 e
    point q θ' (fun i => gaugeFrame (E q.unop θ' i) (E q.unop w.val.1 i) (w.val.2.val.2 i) (e i))
      (fun i t => by
        rw [gaugeFrame_smul]
        · exact hE _ _ _ _
        · exact (hE _ _ _ _).trans (hfiber q w i t).symm)
  refine ⟨v,⟨
    { h :=
        { app := fun q => TypeCat.ofHom fun z => H q z.1 (SSet.stdSimplex.asOrderHom z.2)
          naturality := fun q r g => by
            apply ConcreteCategory.hom_ext
            intro z
            apply Subtype.ext
            let θ : q.unop ⟶ p := z.1.val.1
            let e : Fin (q.unop.len+1) →o Fin 2 := SSet.stdSimplex.asOrderHom z.2
            let θ' := standardSimplexContractionSimplex θ e
            have hθ : standardSimplexContractionSimplex (g.unop ≫ θ) (e.comp g.unop.toOrderHom)=g.unop ≫ θ' := by
              apply SimplexCategory.Hom.ext
              apply OrderHom.ext
              funext j
              rfl
            have hc (i : Fin (r.unop.len+1)) :
                E r.unop (g.unop ≫ θ) i=(E q.unop θ (g.unop.toOrderHom i)).comp (simplexWeightsMap g.unop) := by
              dsimp only [E]
              rw [simplexWeightsMap_comp,←ContinuousMap.comp_assoc]
              rfl
            have hc' (i : Fin (r.unop.len+1)) :
                E r.unop (g.unop ≫ θ') i=(E q.unop θ' (g.unop.toOrderHom i)).comp (simplexWeightsMap g.unop) := by
              dsimp only [E]
              rw [simplexWeightsMap_comp,←ContinuousMap.comp_assoc]
              rfl
            refine Prod.ext hθ (Subtype.ext (Prod.ext ?_ ?_))
            · change (borelSpace G F).map (standardSimplexContractionSimplex (g.unop ≫ θ)
                  (e.comp g.unop.toOrderHom)).op y=
                (borelSpace G F).map g ((borelSpace G F).map θ'.op y)
              rw [hθ,show (g.unop ≫ θ').op=θ'.op ≫ g from rfl,Functor.map_comp]
              rfl
            · funext i
              change gaugeFrame (E r.unop (standardSimplexContractionSimplex (g.unop ≫ θ)
                    (e.comp g.unop.toOrderHom)) i) (E r.unop (g.unop ≫ θ) i)
                  ((z.1.val.2.val.2 (g.unop.toOrderHom i)).comp (simplexWeightsMap g.unop))
                  (e (g.unop.toOrderHom i))=
                (gaugeFrame (E q.unop θ' (g.unop.toOrderHom i)) (E q.unop θ (g.unop.toOrderHom i))
                  (z.1.val.2.val.2 (g.unop.toOrderHom i)) (e (g.unop.toOrderHom i))).comp
                    (simplexWeightsMap g.unop)
              rw [hθ,hc,hc',gaugeFrame_comp] }
      h₀ := by
        apply NatTrans.ext
        funext q
        apply ConcreteCategory.hom_ext
        intro w
        apply Subtype.ext
        let c : q.unop ⟶ ⦋0⦌ := SimplexCategory.const q.unop ⦋0⦌ 0
        let e : Fin (q.unop.len+1) →o Fin 2 := ⟨fun _ => 0,monotone_const⟩
        have hθ : standardSimplexContractionSimplex w.val.1 e=c ≫ θ₀ := by
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext j
          rfl
        refine Prod.ext hθ (Subtype.ext (Prod.ext ?_ ?_))
        · change (borelSpace G F).map (standardSimplexContractionSimplex w.val.1 e).op y=
            (borelSpace G F).map c.op ((borelSpace G F).map θ₀.op y)
          rw [hθ,show (c ≫ θ₀).op=θ₀.op ≫ c.op from rfl,Functor.map_comp]
          rfl
        · funext i
          change gaugeFrame (E q.unop (standardSimplexContractionSimplex w.val.1 e) i)
              (E q.unop w.val.1 i) (w.val.2.val.2 i) 0=
            (E ⦋0⦌ θ₀ (c.toOrderHom i)).comp (simplexWeightsMap c)
          rw [gaugeFrame_zero,hθ]
          dsimp only [E]
          rw [simplexWeightsMap_comp,←ContinuousMap.comp_assoc]
          rfl
      h₁ := by
        apply NatTrans.ext
        funext q
        apply ConcreteCategory.hom_ext
        intro w
        apply Subtype.ext
        let e : Fin (q.unop.len+1) →o Fin 2 := ⟨fun _ => 1,monotone_const⟩
        have hθ : standardSimplexContractionSimplex w.val.1 e=w.val.1 := by
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext j
          rfl
        refine Prod.ext hθ (Subtype.ext (Prod.ext ?_ ?_))
        · change (borelSpace G F).map (standardSimplexContractionSimplex w.val.1 e).op y=w.val.2.val.1
          rw [hθ]
          exact w.property.symm
        · funext i
          change gaugeFrame (E q.unop (standardSimplexContractionSimplex w.val.1 e) i)
              (E q.unop w.val.1 i) (w.val.2.val.2 i) 1=w.val.2.val.2 i
          rw [hθ,gaugeFrame_one]
      rel := by
        ext q z
        exact False.elim z.1.property }⟩⟩

def stabilizerInclusion (p₀ : F) : MulAction.stabilizer G p₀ →ₜ* G where
  toMonoidHom := (MulAction.stabilizer G p₀).subtype
  continuous_toFun := continuous_subtype_val

def gaugeSimplex {q : SimplexCategory} (x : (monoidClassifying G).obj (op q))
    (c : Fin (q.len+1) → C(SimplexWeight q,G)) : classifyingSimplex G q where
  obj _ := SingleObj.star _
  map {i j} f := (c j)⁻¹*barArrow x i j (leOfHom f)*c i
  map_id i := by
    change (c i)⁻¹*barArrow x i i le_rfl*c i=1
    rw [barArrow_self,mul_one,inv_mul_cancel]
  map_comp {i j k} u w := by
    change (c k)⁻¹*barArrow x i k (leOfHom (u ≫ w))*c i=
      ((c k)⁻¹*barArrow x j k (leOfHom w)*c j)*((c j)⁻¹*barArrow x i j (leOfHom u)*c i)
    rw [barArrow_comp x i j k (leOfHom u) (leOfHom w)]
    simp only [mul_assoc,mul_inv_cancel_left]

theorem gaugeSimplex_one {q : SimplexCategory} (x : (monoidClassifying G).obj (op q)) :
    gaugeSimplex x (fun _ => 1)=asClassifyingSimplex x := by
  refine singleObj_functor_ext (fun i j u => ?_)
  change (1 : C(SimplexWeight q,G))⁻¹*barArrow x i j (leOfHom u)*1=barArrow x i j (leOfHom u)
  rw [inv_one,one_mul,mul_one]

theorem borelFrames_arrow_stabilizes {p₀ : F} {q : SimplexCategoryᵒᵖ} (z : (borelFrames G p₀).obj q)
    (i j : Fin (q.unop.len+1)) (h : i≤j) (t : SimplexWeight q.unop) :
    ((z.val.2 j)⁻¹*barArrow (A := G) z.val.1.1 i j h*z.val.2 i) t∈MulAction.stabilizer G p₀ := by
  let x : (monoidClassifying G).obj (op q.unop) := z.val.1.1
  change ((z.val.2 j t)⁻¹*barArrow x i j h t*z.val.2 i t) • p₀=p₀
  rw [mul_assoc]
  refine inv_mul_smul_of_smul_eq ?_
  rw [mul_smul,z.property j t,z.property i t]
  change barArrow x 0 j (Fin.zero_le _) t • z.val.1.2 t=
    barArrow x i j h t • (barArrow x 0 i (Fin.zero_le _) t • z.val.1.2 t)
  rw [←mul_smul,←ContinuousMap.mul_apply,←barArrow_comp]

def borelFramesArrow {p₀ : F} {q : SimplexCategoryᵒᵖ} (z : (borelFrames G p₀).obj q)
    (i j : Fin (q.unop.len+1)) (h : i≤j) : C(SimplexWeight q.unop,MulAction.stabilizer G p₀) :=
  ⟨fun t => ⟨((z.val.2 j)⁻¹*barArrow (A := G) z.val.1.1 i j h*z.val.2 i) t,
      borelFrames_arrow_stabilizes z i j h t⟩,
    (ContinuousMap.continuous _).subtype_mk _⟩

def borelFramesRetraction (p₀ : F) : borelFrames G p₀ ⟶ monoidClassifying (MulAction.stabilizer G p₀) where
  app q := TypeCat.ofHom fun z =>
    show classifyingSimplex (MulAction.stabilizer G p₀) q.unop from
      { obj := fun _ => SingleObj.star _
        map := fun {i j} f => borelFramesArrow z i j (leOfHom f)
        map_id := fun i => by
          change borelFramesArrow z i i le_rfl=1
          apply ContinuousMap.ext
          intro t
          apply Subtype.ext
          change ((z.val.2 i)⁻¹*barArrow (A := G) z.val.1.1 i i le_rfl*z.val.2 i) t=1
          rw [barArrow_self,mul_one,inv_mul_cancel]
          rfl
        map_comp := fun {i j k} u w => by
          change borelFramesArrow z i k (leOfHom (u ≫ w))=
            borelFramesArrow z j k (leOfHom w)*borelFramesArrow z i j (leOfHom u)
          apply ContinuousMap.ext
          intro t
          apply Subtype.ext
          let x : (monoidClassifying G).obj (op q.unop) := z.val.1.1
          change ((z.val.2 k)⁻¹*barArrow x i k (leOfHom (u ≫ w))*z.val.2 i) t=
            (((z.val.2 k)⁻¹*barArrow x j k (leOfHom w)*z.val.2 j)*
              ((z.val.2 j)⁻¹*barArrow x i j (leOfHom u)*z.val.2 i)) t
          rw [barArrow_comp x i j k (leOfHom u) (leOfHom w)]
          simp only [mul_assoc,mul_inv_cancel_left] }
  naturality q r θ := by
    apply ConcreteCategory.hom_ext
    intro z
    refine singleObj_functor_ext (fun i j u => ?_)
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    rfl

def borelStabilizerArrow {p₀ : F} {q : SimplexCategory}
    (y : (monoidClassifying (MulAction.stabilizer G p₀)).obj (op q)) :
    (monoidClassifying G).obj (op q) :=
  (monoidClassifyingMap (stabilizerInclusion (G := G) p₀)).app (op q) y

def borelFramesSection (p₀ : F) : monoidClassifying (MulAction.stabilizer G p₀) ⟶ borelFrames G p₀ where
  app q := TypeCat.ofHom fun y => ⟨((borelStabilizerArrow y,ContinuousMap.const _ p₀),fun _ => 1),
    fun i t => by
      change (1 : G) • p₀=(barArrow (A := MulAction.stabilizer G p₀) y 0 i (Fin.zero_le _) t).val • p₀
      rw [one_smul]
      exact (barArrow (A := MulAction.stabilizer G p₀) y 0 i (Fin.zero_le _) t).property.symm⟩
  naturality q r θ := by
    apply ConcreteCategory.hom_ext
    intro y
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · exact ConcreteCategory.congr_hom ((monoidClassifyingMap (stabilizerInclusion (G := G) p₀)).naturality θ) y
    · apply ContinuousMap.ext
      intro t
      exact (barArrow (A := MulAction.stabilizer G p₀) y 0 (θ.unop.toOrderHom 0) (Fin.zero_le _)
        (simplexWeightsMap θ.unop t)).property.symm

theorem borelFramesSection_retraction (p₀ : F) :
    borelFramesSection (G := G) p₀ ≫ borelFramesRetraction p₀=𝟙 _ := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro y
  refine singleObj_functor_ext (fun i j u => ?_)
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change (1 : G)⁻¹*(barArrow (A := MulAction.stabilizer G p₀) y i j (leOfHom u) t).val*1=
    (barArrow (A := MulAction.stabilizer G p₀) y i j (leOfHom u) t).val
  rw [inv_one,one_mul,mul_one]

def borelGauge {p₀ : F} {q : SimplexCategoryᵒᵖ} (z : (borelFrames G p₀).obj q)
    (e : Fin (q.unop.len+1) →o Fin 2) (i : Fin (q.unop.len+1)) : C(SimplexWeight q.unop,G) :=
  if e i=0 then 1 else z.val.2 i

theorem borelGauge_arrow {p₀ : F} {q : SimplexCategoryᵒᵖ} (z : (borelFrames G p₀).obj q)
    (e : Fin (q.unop.len+1) →o Fin 2) (i : Fin (q.unop.len+1)) (t : SimplexWeight q.unop) :
    barArrow (A := G) (gaugeSimplex z.val.1.1 (borelGauge z e)) 0 i (Fin.zero_le _) t=
      (borelGauge z e i t)⁻¹*barArrow (A := G) z.val.1.1 0 i (Fin.zero_le _) t*borelGauge z e 0 t :=
  rfl

def borelGaugeSimplex {p₀ : F} {q : SimplexCategoryᵒᵖ} (z : (borelFrames G p₀).obj q)
    (e : Fin (q.unop.len+1) →o Fin 2) : (borelFrames G p₀).obj q :=
  ⟨((gaugeSimplex z.val.1.1 (borelGauge z e),borelTwist (borelGauge z e 0)⁻¹ z.val.1.2),
      fun i => (borelGauge z e i)⁻¹*z.val.2 i),fun i t => by
    change ((borelGauge z e i t)⁻¹*z.val.2 i t) • p₀=
      ((borelGauge z e i t)⁻¹*barArrow (A := G) z.val.1.1 0 i (Fin.zero_le _) t*borelGauge z e 0 t) •
        ((borelGauge z e 0 t)⁻¹ • z.val.1.2 t)
    rw [mul_smul,mul_smul,mul_smul,smul_inv_smul,z.property i t]
    rfl⟩

theorem borelGaugeSimplex_map {p₀ : F} {q r : SimplexCategoryᵒᵖ} (θ : q ⟶ r)
    (z : (borelFrames G p₀).obj q) (e : Fin (q.unop.len+1) →o Fin 2) :
    borelGaugeSimplex ((borelFrames G p₀).map θ z) (e.comp θ.unop.toOrderHom)=
      (borelFrames G p₀).map θ (borelGaugeSimplex z e) := by
  have hc (i : Fin (r.unop.len+1)) :
      borelGauge ((borelFrames G p₀).map θ z) (e.comp θ.unop.toOrderHom) i=
        (borelGauge z e (θ.unop.toOrderHom i)).comp (simplexWeightsMap θ.unop) := by
    unfold borelGauge
    change (if e (θ.unop.toOrderHom i)=0 then 1 else
      (z.val.2 (θ.unop.toOrderHom i)).comp (simplexWeightsMap θ.unop))=_
    split_ifs <;> rfl
  apply Subtype.ext
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · refine singleObj_functor_ext (fun i j u => ?_)
    change (borelGauge ((borelFrames G p₀).map θ z) (e.comp θ.unop.toOrderHom) j)⁻¹*
        barArrow (A := G) ((monoidClassifying G).map θ z.val.1.1) i j (leOfHom u)*
        borelGauge ((borelFrames G p₀).map θ z) (e.comp θ.unop.toOrderHom) i=
      ((borelGauge z e (θ.unop.toOrderHom j))⁻¹*
        barArrow (A := G) z.val.1.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j)
          (θ.unop.toOrderHom.monotone (leOfHom u))*
        borelGauge z e (θ.unop.toOrderHom i)).comp (simplexWeightsMap θ.unop)
    rw [hc,hc]
    rfl
  · apply ContinuousMap.ext
    intro t
    let u := simplexWeightsMap θ.unop t
    let x : (monoidClassifying G).obj (op q.unop) := z.val.1.1
    change (borelGauge ((borelFrames G p₀).map θ z) (e.comp θ.unop.toOrderHom) 0 t)⁻¹ •
        (barArrow x 0 (θ.unop.toOrderHom 0) (Fin.zero_le _) u • z.val.1.2 u)=
      ((borelGauge z e (θ.unop.toOrderHom 0) u)⁻¹*barArrow x 0 (θ.unop.toOrderHom 0) (Fin.zero_le _) u*
        borelGauge z e 0 u) • ((borelGauge z e 0 u)⁻¹ • z.val.1.2 u)
    rw [hc,mul_smul,mul_smul,smul_inv_smul]
    rfl
  · funext i
    change (borelGauge ((borelFrames G p₀).map θ z) (e.comp θ.unop.toOrderHom) i)⁻¹*
        (z.val.2 (θ.unop.toOrderHom i)).comp (simplexWeightsMap θ.unop)=
      ((borelGauge z e (θ.unop.toOrderHom i))⁻¹*z.val.2 (θ.unop.toOrderHom i)).comp
        (simplexWeightsMap θ.unop)
    rw [hc]
    rfl

def borelFramesHomotopy (p₀ : F) :
    SSet.Homotopy (𝟙 (borelFrames G p₀)) (borelFramesRetraction p₀ ≫ borelFramesSection p₀) where
  h :=
    { app := fun q => TypeCat.ofHom fun z => borelGaugeSimplex z.1 (SSet.stdSimplex.asOrderHom z.2)
      naturality := fun q r θ => by
        apply ConcreteCategory.hom_ext
        intro z
        exact borelGaugeSimplex_map θ z.1 (SSet.stdSimplex.asOrderHom z.2) }
  h₀ := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro z
    let e : Fin (q.unop.len+1) →o Fin 2 := ⟨fun _ => 0,monotone_const⟩
    have hc : borelGauge z e=fun _ => 1 := funext fun i => ite_eq_left rfl
    change borelGaugeSimplex z e=z
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change gaugeSimplex z.val.1.1 (borelGauge z e)=z.val.1.1
      rw [hc]
      exact gaugeSimplex_one _
    · change borelTwist (borelGauge z e 0)⁻¹ z.val.1.2=z.val.1.2
      rw [hc]
      exact (congrArg (fun g : C(SimplexWeight q.unop,G) => borelTwist g z.val.1.2) inv_one).trans
        (borelTwist_one _)
    · change (fun i => (borelGauge z e i)⁻¹*z.val.2 i)=z.val.2
      rw [hc]
      funext i
      change (1 : C(SimplexWeight q.unop,G))⁻¹*z.val.2 i=z.val.2 i
      rw [inv_one,one_mul]
  h₁ := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro z
    let e : Fin (q.unop.len+1) →o Fin 2 := ⟨fun _ => 1,monotone_const⟩
    have hc : borelGauge z e=z.val.2 := funext fun i => ite_eq_right one_ne_zero
    change borelGaugeSimplex z e=
      (borelFramesSection p₀).app q ((borelFramesRetraction p₀).app q z)
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change gaugeSimplex z.val.1.1 (borelGauge z e)=_
      rw [hc]
      refine singleObj_functor_ext (fun i j u => ?_)
      rfl
    · change borelTwist (borelGauge z e 0)⁻¹ z.val.1.2=ContinuousMap.const _ p₀
      rw [hc]
      apply ContinuousMap.ext
      intro t
      change (z.val.2 0 t)⁻¹ • z.val.1.2 t=p₀
      rw [inv_smul_eq_iff,z.property 0 t]
      change z.val.1.2 t=barArrow (A := G) z.val.1.1 0 0 (Fin.zero_le _) t • z.val.1.2 t
      rw [barArrow_self,ContinuousMap.one_apply,one_smul]
    · change (fun i => (borelGauge z e i)⁻¹*z.val.2 i)=fun _ => 1
      rw [hc]
      exact funext fun i => inv_mul_cancel _
  rel := by
    ext q z
    exact False.elim z.1.property

def borelStabilizerMap (p₀ : F) : monoidClassifying (MulAction.stabilizer G p₀) ⟶ borelSpace G F :=
  borelFramesSection p₀ ≫ borelFramesProjection p₀

theorem borelStabilizerMap_projection (p₀ : F) :
    borelStabilizerMap (G := G) p₀ ≫ borelProjection G F=
      monoidClassifyingMap (stabilizerInclusion (G := G) p₀) :=
  rfl

theorem borelStabilizerMap_homology_bijective (p₀ : F)
    (hlift : ∀ (k : ℕ) (T : C(SimplexWeight ⦋k⦌,F)), ∃ a : C(SimplexWeight ⦋k⦌,G), ∀ t, a t • p₀=T t)
    (n : ℕ) : Function.Bijective (freeHomologyMap (borelStabilizerMap (G := G) p₀) n) := by
  have hr : Function.Bijective (freeHomologyMap (borelFramesProjection (G := G) p₀) n) :=
    freeHomologyMap_bijective_of_contractible_fibers _ (borelFrames_fiber_contraction p₀ hlift) n
  have h₁ (y : (freeSimplicialComplex (monoidClassifying (MulAction.stabilizer G p₀))).homology n) :
      freeHomologyMap (borelFramesRetraction (G := G) p₀) n
        (freeHomologyMap (borelFramesSection (G := G) p₀) n y)=y := by
    rw [←freeHomologyMap_comp_apply,borelFramesSection_retraction,freeHomologyMap_id_apply]
  have h₂ (z : (freeSimplicialComplex (borelFrames G p₀)).homology n) :
      freeHomologyMap (borelFramesSection (G := G) p₀) n
        (freeHomologyMap (borelFramesRetraction (G := G) p₀) n z)=z := by
    rw [←freeHomologyMap_comp_apply,←freeHomologyMap_homotopy (borelFramesHomotopy p₀),
      freeHomologyMap_id_apply]
  have hs : Function.Bijective (freeHomologyMap (borelFramesSection (G := G) p₀) n) :=
    ⟨Function.LeftInverse.injective h₁,Function.RightInverse.surjective h₂⟩
  have h : ⇑(freeHomologyMap (borelStabilizerMap (G := G) p₀) n)=
      freeHomologyMap (borelFramesProjection (G := G) p₀) n ∘ freeHomologyMap (borelFramesSection p₀) n :=
    funext fun y => freeHomologyMap_comp_apply _ _ _ _
  rw [h]
  exact hr.comp hs

end Frames

end Novikov.PontryaginDef
