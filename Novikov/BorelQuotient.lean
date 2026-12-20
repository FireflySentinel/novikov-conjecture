module

public import Novikov.BorelConstruction

@[expose] public section

noncomputable section

namespace Novikov.PontryaginDef

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
variable {B : Type} [TopologicalSpace B] (π : C(F,B)) (hπ : ∀ (g : G) (x : F), π (g • x)=π x)

def borelQuotientMap : borelSpace G F ⟶ borelFiber B where
  app q := TypeCat.ofHom fun y => borelSimplex (π.comp y.2)
  naturality q r θ := by
    apply ConcreteCategory.hom_ext
    intro y
    apply borelValue_injective
    change borelValue (borelSimplex (π.comp (borelTwist (borelChartTwist (G := G) y.1 θ.unop)
        (y.2.comp (simplexWeightsMap θ.unop)))))=
      borelValue ((borelFiber B).map θ (borelSimplex (π.comp y.2)))
    rw [borelValue_borelSimplex,borelValue_map,borelValue_borelSimplex]
    exact ContinuousMap.ext fun t => hπ _ _

def borelTrivialPoint {p q : SimplexCategory} (ℓ : C(SimplexWeight p,F)) (θ : q ⟶ p)
    (g : Fin (q.len+1) → C(SimplexWeight q,G)) : (borelSpace G F).obj (op q) :=
  (gaugeSimplex (trivialClassifyingSimplex G q) (fun i => (g i)⁻¹),borelTwist (g 0) (ℓ.comp (simplexWeightsMap θ)))

omit [ContinuousSMul G F] [MulAction G F] in
theorem borelTrivialPoint_arrow {q : SimplexCategory} (g : Fin (q.len+1) → C(SimplexWeight q,G))
    (i j : Fin (q.len+1)) (h : i≤j) :
    barArrow (A := G) (gaugeSimplex (trivialClassifyingSimplex G q) (fun i => (g i)⁻¹)) i j h=g j*(g i)⁻¹ := by
  change ((g j)⁻¹)⁻¹*barArrow (A := G) (trivialClassifyingSimplex G q) i j h*(g i)⁻¹=_
  rw [barArrow_trivial,inv_inv,mul_one]

theorem borelTrivialPoint_target {p q : SimplexCategory} (ℓ : C(SimplexWeight p,F)) (θ : q ⟶ p)
    (g : Fin (q.len+1) → C(SimplexWeight q,G)) (i : Fin (q.len+1)) :
    borelTarget (q := op q) (borelTrivialPoint ℓ θ g) i=borelTwist (g i) (ℓ.comp (simplexWeightsMap θ)) := by
  change borelTwist (barArrow (A := G) (gaugeSimplex (trivialClassifyingSimplex G q) (fun i => (g i)⁻¹)) 0 i
    (Fin.zero_le _)) (borelTwist (g 0) (ℓ.comp (simplexWeightsMap θ)))=_
  rw [borelTrivialPoint_arrow,borelTwist_mul,inv_mul_cancel_right]

theorem borelTrivialPoint_map {p q r : SimplexCategory} (ℓ : C(SimplexWeight p,F)) (θ : q ⟶ p)
    (g : Fin (q.len+1) → C(SimplexWeight q,G)) (ρ : r ⟶ q) :
    (borelSpace G F).map ρ.op (borelTrivialPoint ℓ θ g)=
      borelTrivialPoint ℓ (ρ ≫ θ) (fun i => (g (ρ.toOrderHom i)).comp (simplexWeightsMap ρ)) := by
  refine Prod.ext ?_ ?_
  · refine singleObj_functor_ext (fun i j u => ?_)
    rfl
  · change borelTwist (borelChartTwist (G := G) (gaugeSimplex (trivialClassifyingSimplex G q) (fun i => (g i)⁻¹)) ρ)
        ((borelTwist (g 0) (ℓ.comp (simplexWeightsMap θ))).comp (simplexWeightsMap ρ))=
      borelTwist ((g (ρ.toOrderHom 0)).comp (simplexWeightsMap ρ)) (ℓ.comp (simplexWeightsMap (ρ ≫ θ)))
    have h : borelChartTwist (G := G) (gaugeSimplex (trivialClassifyingSimplex G q) (fun i => (g i)⁻¹)) ρ=
        (g (ρ.toOrderHom 0)*(g 0)⁻¹).comp (simplexWeightsMap ρ) := by
      change (barArrow (A := G) (gaugeSimplex (trivialClassifyingSimplex G q) (fun i => (g i)⁻¹)) 0
        (ρ.toOrderHom 0) (Fin.zero_le _)).comp (simplexWeightsMap ρ)=_
      rw [borelTrivialPoint_arrow]
    rw [h,simplexWeightsMap_comp,←ContinuousMap.comp_assoc]
    refine ContinuousMap.ext fun t => ?_
    let u := simplexWeightsMap ρ t
    change (g (ρ.toOrderHom 0) u*(g 0 u)⁻¹) • (g 0 u • ℓ (simplexWeightsMap θ u))=
      g (ρ.toOrderHom 0) u • ℓ (simplexWeightsMap θ u)
    rw [←mul_smul,inv_mul_cancel_right]

theorem borelQuotient_fiber_contraction (δ : C({x : F × F // π x.1=π x.2},G))
    (hδ : ∀ x, δ x • x.val.1=x.val.2) (hfree : ∀ (g : G) (x : F), g • x=x → g=1)
    (hlift : ∀ (k : ℕ) (σ : C(SimplexWeight ⦋k⦌,B)), ∃ s : C(SimplexWeight ⦋k⦌,F), π.comp s=σ)
    (x : (borelFiber B).Elements) :
    SimplicialContraction (fiberObject (borelQuotientMap (G := G) π hπ) x) := by
  let p : SimplexCategory := x.obj.unop
  let σ : C(SimplexWeight p,B) := borelValue x.val
  obtain ⟨ℓ,hℓ⟩ := hlift p.len σ
  change C(SimplexWeight p,F) at ℓ
  have hℓ' (t : SimplexWeight p) : π (ℓ t)=σ t := DFunLike.congr_fun hℓ t
  have hcancel (g h : G) (y : F) (e : g • y=h • y) : g=h := by
    have h₁ : (h⁻¹*g) • y=y := by rw [mul_smul,e,inv_smul_smul]
    exact (inv_mul_eq_one.mp (hfree _ _ h₁)).symm
  have hbase {q : SimplexCategory} (θ : q ⟶ p) (g : Fin (q.len+1) → C(SimplexWeight q,G)) :
      (borelQuotientMap (G := G) π hπ).app (op q) (borelTrivialPoint ℓ θ g)=(borelFiber B).map θ.op x.val := by
    apply borelValue_injective
    change borelValue (borelSimplex (π.comp (borelTwist (g 0) (ℓ.comp (simplexWeightsMap θ)))))=
      borelValue ((borelFiber B).map θ.op x.val)
    rw [borelValue_borelSimplex,borelValue_map]
    exact ContinuousMap.ext fun t => (hπ _ _).trans (hℓ' _)
  let point (q : SimplexCategory) (θ : q ⟶ p) (g : Fin (q.len+1) → C(SimplexWeight q,G)) :
      (fiberObject (borelQuotientMap (G := G) π hπ) x).obj (op q) :=
    ⟨(θ,borelTrivialPoint ℓ θ g),hbase θ g⟩
  have hw (q : SimplexCategoryᵒᵖ) (w : (fiberObject (borelQuotientMap (G := G) π hπ) x).obj q)
      (i : Fin (q.unop.len+1)) (t : SimplexWeight q.unop) :
      π (ℓ (simplexWeightsMap w.val.1 t))=π (borelTarget w.val.2 i t) := by
    have h₁ : π.comp w.val.2.2=σ.comp (simplexWeightsMap w.val.1) := by
      have h₂ := congrArg borelValue w.property
      change borelValue (borelSimplex (π.comp w.val.2.2))=borelValue ((borelFiber B).map w.val.1.op x.val) at h₂
      rwa [borelValue_borelSimplex,borelValue_map] at h₂
    refine (hℓ' _).trans ?_
    refine (DFunLike.congr_fun h₁ t).symm.trans ?_
    exact (hπ _ _).symm
  let coord (q : SimplexCategoryᵒᵖ) (w : (fiberObject (borelQuotientMap (G := G) π hπ) x).obj q)
      (i : Fin (q.unop.len+1)) : C(SimplexWeight q.unop,G) :=
    ⟨fun t => δ ⟨(ℓ (simplexWeightsMap w.val.1 t),borelTarget w.val.2 i t),hw q w i t⟩,
      δ.continuous.comp (((ℓ.continuous.comp (simplexWeightsMap w.val.1).continuous).prodMk
        (borelTarget w.val.2 i).continuous).subtype_mk _)⟩
  have hcoord (q : SimplexCategoryᵒᵖ) (w : (fiberObject (borelQuotientMap (G := G) π hπ) x).obj q)
      (i : Fin (q.unop.len+1)) (t : SimplexWeight q.unop) :
      coord q w i t • ℓ (simplexWeightsMap w.val.1 t)=borelTarget w.val.2 i t :=
    hδ ⟨(ℓ (simplexWeightsMap w.val.1 t),borelTarget w.val.2 i t),hw q w i t⟩
  have hrec (q : SimplexCategoryᵒᵖ) (w : (fiberObject (borelQuotientMap (G := G) π hπ) x).obj q) :
      borelTrivialPoint ℓ w.val.1 (coord q w)=w.val.2 := by
    refine Prod.ext ?_ ?_
    · refine singleObj_functor_ext (fun i j u => ?_)
      change barArrow (A := G) (gaugeSimplex (trivialClassifyingSimplex G q.unop) (fun i => (coord q w i)⁻¹))
        i j (leOfHom u)=barArrow (A := G) w.val.2.1 i j (leOfHom u)
      rw [borelTrivialPoint_arrow]
      refine (eq_mul_inv_of_mul_eq ?_).symm
      refine ContinuousMap.ext fun t => hcancel _ _ (ℓ (simplexWeightsMap w.val.1 t)) ?_
      change (barArrow (A := G) w.val.2.1 i j (leOfHom u) t*coord q w i t) • ℓ (simplexWeightsMap w.val.1 t)=
        coord q w j t • ℓ (simplexWeightsMap w.val.1 t)
      rw [mul_smul,hcoord,hcoord]
      change barArrow (A := G) w.val.2.1 i j (leOfHom u) t •
          (barArrow (A := G) w.val.2.1 0 i (Fin.zero_le _) t • w.val.2.2 t)=
        barArrow (A := G) w.val.2.1 0 j (Fin.zero_le _) t • w.val.2.2 t
      rw [←mul_smul,←ContinuousMap.mul_apply,←barArrow_comp]
    · refine ContinuousMap.ext fun t => ?_
      change coord q w 0 t • ℓ (simplexWeightsMap w.val.1 t)=w.val.2.2 t
      rw [hcoord]
      change barArrow (A := G) w.val.2.1 0 0 (Fin.zero_le _) t • w.val.2.2 t=w.val.2.2 t
      rw [barArrow_self,ContinuousMap.one_apply,one_smul]
  have huniq (q : SimplexCategory) (θ : q ⟶ p) (g : Fin (q.len+1) → C(SimplexWeight q,G))
      (i : Fin (q.len+1)) : coord (op q) (point q θ g) i=g i := by
    refine ContinuousMap.ext fun t => hcancel _ _ (ℓ (simplexWeightsMap θ t)) ?_
    refine (hcoord (op q) (point q θ g) i t).trans ?_
    exact DFunLike.congr_fun (borelTrivialPoint_target ℓ θ g i) t
  have hext (q : SimplexCategoryᵒᵖ) (w w' : (fiberObject (borelQuotientMap (G := G) π hπ) x).obj q)
      (h₁ : w.val.1=w'.val.1) (h₂ : w.val.2=w'.val.2) : w=w' :=
    Subtype.ext (Prod.ext h₁ h₂)
  have hmap (q r : SimplexCategoryᵒᵖ) (ρ : q ⟶ r) (w : (fiberObject (borelQuotientMap (G := G) π hπ) x).obj q)
      (i : Fin (r.unop.len+1)) :
      coord r ((fiberObject (borelQuotientMap (G := G) π hπ) x).map ρ w) i=
        (coord q w (ρ.unop.toOrderHom i)).comp (simplexWeightsMap ρ.unop) := by
    have h : (fiberObject (borelQuotientMap (G := G) π hπ) x).map ρ w=
        point r.unop (ρ.unop ≫ w.val.1)
          (fun i => (coord q w (ρ.unop.toOrderHom i)).comp (simplexWeightsMap ρ.unop)) := by
      refine hext _ _ _ rfl ?_
      change (borelSpace G F).map ρ w.val.2=_
      conv_lhs => rw [←hrec q w]
      exact borelTrivialPoint_map ℓ w.val.1 (coord q w) ρ.unop
    rw [h]
    exact huniq _ _ _ i
  let θ₀ : ⦋0⦌ ⟶ p := SimplexCategory.const ⦋0⦌ p 0
  let v : (fiberObject (borelQuotientMap (G := G) π hπ) x) _⦋0⦌ := point ⦋0⦌ θ₀ (fun _ => 1)
  let H (q : SimplexCategoryᵒᵖ) (w : (fiberObject (borelQuotientMap (G := G) π hπ) x).obj q)
      (e : Fin (q.unop.len+1) →o Fin 2) : (fiberObject (borelQuotientMap (G := G) π hπ) x).obj q :=
    point q.unop (standardSimplexContractionSimplex w.val.1 e) (fun i => if e i=0 then 1 else coord q w i)
  refine ⟨v,⟨
    { h :=
        { app := fun q => TypeCat.ofHom fun z => H q z.1 (SSet.stdSimplex.asOrderHom z.2)
          naturality := fun q r ρ => by
            apply ConcreteCategory.hom_ext
            intro z
            let θ : q.unop ⟶ p := z.1.val.1
            let e : Fin (q.unop.len+1) →o Fin 2 := SSet.stdSimplex.asOrderHom z.2
            have hθ : standardSimplexContractionSimplex (ρ.unop ≫ θ) (e.comp ρ.unop.toOrderHom)=
                ρ.unop ≫ standardSimplexContractionSimplex θ e := by
              apply SimplexCategory.Hom.ext
              apply OrderHom.ext
              funext j
              rfl
            refine hext _ _ _ hθ ?_
            change borelTrivialPoint ℓ (standardSimplexContractionSimplex (ρ.unop ≫ θ) (e.comp ρ.unop.toOrderHom))
                (fun i => if e (ρ.unop.toOrderHom i)=0 then 1 else
                  coord r ((fiberObject (borelQuotientMap (G := G) π hπ) x).map ρ z.1) i)=
              (borelSpace G F).map ρ (borelTrivialPoint ℓ (standardSimplexContractionSimplex θ e)
                (fun i => if e i=0 then 1 else coord q z.1 i))
            refine Eq.trans ?_ (borelTrivialPoint_map ℓ (standardSimplexContractionSimplex θ e)
              (fun i => if e i=0 then 1 else coord q z.1 i) ρ.unop).symm
            rw [hθ]
            refine congrArg _ (funext fun i => ?_)
            rw [hmap]
            split_ifs
            · exact (ContinuousMap.one_comp _).symm
            · rfl }
      h₀ := by
        apply NatTrans.ext
        funext q
        apply ConcreteCategory.hom_ext
        intro w
        let c : q.unop ⟶ ⦋0⦌ := SimplexCategory.const q.unop ⦋0⦌ 0
        let e : Fin (q.unop.len+1) →o Fin 2 := ⟨fun _ => 0,monotone_const⟩
        have hθ : standardSimplexContractionSimplex w.val.1 e=c ≫ θ₀ := by
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext j
          rfl
        refine hext _ _ _ hθ ?_
        change borelTrivialPoint ℓ (standardSimplexContractionSimplex w.val.1 e) (fun _ => 1)=
          (borelSpace G F).map c.op (borelTrivialPoint ℓ θ₀ (fun _ => 1))
        rw [borelTrivialPoint_map,hθ]
        exact congrArg _ (funext fun _ => (ContinuousMap.one_comp _).symm)
      h₁ := by
        apply NatTrans.ext
        funext q
        apply ConcreteCategory.hom_ext
        intro w
        let e : Fin (q.unop.len+1) →o Fin 2 := ⟨fun _ => 1,monotone_const⟩
        have hθ : standardSimplexContractionSimplex w.val.1 e=w.val.1 := by
          apply SimplexCategory.Hom.ext
          apply OrderHom.ext
          funext j
          rfl
        refine hext _ _ _ hθ ?_
        change borelTrivialPoint ℓ (standardSimplexContractionSimplex w.val.1 e) (coord q w)=w.val.2
        rw [hθ]
        exact hrec q w
      rel := by
        ext q z
        exact False.elim z.1.property }⟩⟩

theorem borelQuotient_homology_bijective (δ : C({x : F × F // π x.1=π x.2},G))
    (hδ : ∀ x, δ x • x.val.1=x.val.2) (hfree : ∀ (g : G) (x : F), g • x=x → g=1)
    (hlift : ∀ (k : ℕ) (σ : C(SimplexWeight ⦋k⦌,B)), ∃ s : C(SimplexWeight ⦋k⦌,F), π.comp s=σ) (n : ℕ) :
    Function.Bijective (freeHomologyMap (borelQuotientMap (G := G) π hπ) n) :=
  freeHomologyMap_bijective_of_contractible_fibers _
    (borelQuotient_fiber_contraction π hπ δ hδ hfree hlift) n

end Novikov.PontryaginDef
