module

public import Novikov.BorelConstruction
public import Novikov.SimplicialEvenCohomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial

namespace Novikov.PontryaginDef

theorem borel_boundary_retract {S T : SSet.{0}} (φ : S ⟶ T) (ψ : T ⟶ S) (h : ψ ≫ φ=𝟙 T) (j : ℕ)
    (w : freeSimplicialChain T j) (x : freeSimplicialChain S (j+1))
    (hx : (freeSimplicialComplex S).d (j+1) j x=freeSimplicialMap ψ j w) :
    (freeSimplicialComplex T).d (j+1) j (freeSimplicialMap φ (j+1) x)=w := by
  have hx' : freeSimplicialBoundary S j x=freeSimplicialMap ψ j w := by
    rw [freeSimplicialComplex_d] at hx
    exact hx
  rw [freeSimplicialComplex_d]
  change freeSimplicialBoundary T j (freeSimplicialMap φ (j+1) x)=w
  rw [freeSimplicialMap_boundary,hx',←freeSimplicialMap_comp,h,freeSimplicialMap_id_apply]

theorem freeSimplicial_vertex_cycle (S : SSet.{0}) (w : (freeSimplicialComplex S).X 0) :
    w∈LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) 0).g.hom := by
  apply LinearMap.mem_ker.mpr
  change (freeSimplicialComplex S).d 0 _ w=0
  rw [(freeSimplicialComplex S).shape 0 _ (by simp)]
  rfl

section Fiber

variable {F : Type} [TopologicalSpace F]

theorem borelFiber_vertices [PathConnectedSpace F] (a b : (borelFiber F) _⦋0⦌) :
    ∃ c : (freeSimplicialComplex (borelFiber F)).X 1, (freeSimplicialComplex (borelFiber F)).d 1 0 c=
      (Finsupp.single a 1-Finsupp.single b 1 : freeSimplicialChain (borelFiber F) 0) := by
  let P := TopCat.of PUnit.{1}
  let u : (TopCat.toSSet.obj P) _⦋0⦌ := (TopCat.toSSetObjEquiv P (op ⦋0⦌)).symm (ContinuousMap.const _ PUnit.unit)
  let pa : F := borelValue a default
  let pb : F := borelValue b default
  let f : P ⟶ TopCat.of F := TopCat.ofHom (ContinuousMap.const PUnit.{1} pa)
  let g : P ⟶ TopCat.of F := TopCat.ofHom (ContinuousMap.const PUnit.{1} pb)
  let γ := (PathConnectedSpace.joined pa pb).somePath
  have h : rationalHomologyMap f 0=rationalHomologyMap g 0 := by
    refine rationalHomologyMap_homotopy
      { toFun := fun z => γ z.1
        continuous_toFun := γ.continuous.comp continuous_fst
        map_zero_left := fun _ => γ.source
        map_one_left := fun _ => γ.target } 0
  have h' (x : (freeSimplicialComplex (TopCat.toSSet.obj P)).homology 0) :
      freeHomologyMap (TopCat.toSSet.map f) 0 x=freeHomologyMap (TopCat.toSSet.map g) 0 x := by
    have hf := ConcreteCategory.congr_hom (freeSingularHomologyIso_natural f 0) x
    have hg := ConcreteCategory.congr_hom (freeSingularHomologyIso_natural g 0) x
    change (freeSingularHomologyIso (TopCat.of F) 0).hom (freeHomologyMap (TopCat.toSSet.map f) 0 x)=
      rationalHomologyMap f 0 ((freeSingularHomologyIso P 0).hom x) at hf
    change (freeSingularHomologyIso (TopCat.of F) 0).hom (freeHomologyMap (TopCat.toSSet.map g) 0 x)=
      rationalHomologyMap g 0 ((freeSingularHomologyIso P 0).hom x) at hg
    apply (freeSingularHomologyIso (TopCat.of F) 0).toLinearEquiv.injective
    change (freeSingularHomologyIso (TopCat.of F) 0).hom _=(freeSingularHomologyIso (TopCat.of F) 0).hom _
    rw [hf,hg,h]
  have ha : (TopCat.toSSet.map f).app (op ⦋0⦌) u=a := by
    apply borelValue_injective
    apply ContinuousMap.ext
    intro t
    exact congrArg (borelValue a) (Subsingleton.elim (α := SimplexWeight ⦋0⦌) default t)
  have hb : (TopCat.toSSet.map g).app (op ⦋0⦌) u=b := by
    apply borelValue_injective
    apply ContinuousMap.ext
    intro t
    exact congrArg (borelValue b) (Subsingleton.elim (α := SimplexWeight ⦋0⦌) default t)
  let w : simplicialCycles (TopCat.toSSet.obj P) 0 :=
    ⟨(Finsupp.single u 1 : freeSimplicialChain (TopCat.toSSet.obj P) 0),freeSimplicial_vertex_cycle _ _⟩
  have hw := h' (chainClass _ 0 w)
  rw [←simplicialCycleMap_class,←simplicialCycleMap_class,chainClass_eq_iff_boundary] at hw
  obtain ⟨c,hc⟩ := hw
  refine ⟨c,hc.trans ?_⟩
  change freeSimplicialMap (TopCat.toSSet.map f) 0 (Finsupp.single u 1)-
    freeSimplicialMap (TopCat.toSSet.map g) 0 (Finsupp.single u 1)=_
  rw [freeSimplicialMap_single,freeSimplicialMap_single,ha,hb]

theorem borelProduct_vertices [PathConnectedSpace F] (a : SimplexCategory) (u v : (borelProduct F a) _⦋0⦌) :
    ∃ c : (freeSimplicialComplex (borelProduct F a)).X 1, (freeSimplicialComplex (borelProduct F a)).d 1 0 c=
      (Finsupp.single u 1-Finsupp.single v 1 : freeSimplicialChain (borelProduct F a) 0) := by
  let π := simplicialProductSnd (SSet.stdSimplex.{0}.obj a) (borelFiber F)
  let x : simplicialCycles (borelProduct F a) 0 :=
    ⟨(Finsupp.single u 1 : freeSimplicialChain (borelProduct F a) 0),freeSimplicial_vertex_cycle _ _⟩
  let y : simplicialCycles (borelProduct F a) 0 :=
    ⟨(Finsupp.single v 1 : freeSimplicialChain (borelProduct F a) 0),freeSimplicial_vertex_cycle _ _⟩
  have h : chainClass (freeSimplicialComplex (borelProduct F a)) 0 x=
      chainClass (freeSimplicialComplex (borelProduct F a)) 0 y := by
    apply (simplicialProductSnd_homology_bijective (borelFiber F) a 0).1
    rw [←simplicialCycleMap_class,←simplicialCycleMap_class,chainClass_eq_iff_boundary]
    obtain ⟨c,hc⟩ := borelFiber_vertices (π.app _ u) (π.app _ v)
    refine ⟨c,hc.trans ?_⟩
    change _=freeSimplicialMap π 0 (Finsupp.single u 1)-freeSimplicialMap π 0 (Finsupp.single v 1)
    rw [freeSimplicialMap_single,freeSimplicialMap_single]
  exact (chainClass_eq_iff_boundary _ _ x y).mp h

theorem borelProduct_boundary (a : SimplexCategory) (j : ℕ)
    (h : IsZero ((freeSimplicialComplex (borelFiber F)).homology j))
    (w : (freeSimplicialComplex (borelProduct F a)).X j)
    (hw : (freeSimplicialComplex (borelProduct F a)).d j (j-1) w=0) :
    ∃ b : (freeSimplicialComplex (borelProduct F a)).X (j+1),
      (freeSimplicialComplex (borelProduct F a)).d (j+1) j b=w := by
  let u : simplicialCycles (borelProduct F a) j := ⟨w,LinearMap.mem_ker.mpr hw⟩
  have hu : chainClass (freeSimplicialComplex (borelProduct F a)) j u=0 := by
    apply (simplicialProductSnd_homology_bijective (borelFiber F) a j).1
    have : Subsingleton ((freeSimplicialComplex (borelFiber F)).homology j) :=
      ModuleCat.subsingleton_of_isZero h
    exact Subsingleton.elim _ _
  exact (chainClass_zero_iff_boundary _ _ u).mp hu

end Fiber

section Acyclic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

def borelFiberLift {E P T : SSet.{0}} (f : E ⟶ P) (x : P.Elements)
    (α : ∀ n : SimplexCategoryᵒᵖ, T.obj n → (n.unop ⟶ x.obj.unop)) (β : T ⟶ E)
    (hα : ∀ (n m : SimplexCategoryᵒᵖ) (g : n ⟶ m) (t : T.obj n), α m (T.map g t)=g.unop ≫ α n t)
    (h : ∀ (n : SimplexCategoryᵒᵖ) (t : T.obj n), f.app n (β.app n t)=P.map (α n t).op x.val) :
    T ⟶ fiberObject f x where
  app n := TypeCat.ofHom fun t => ⟨(α n t,β.app n t),h n t⟩
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro t
    refine Subtype.ext (Prod.ext (hα n m g t) ?_)
    change β.app m (T.map g t)=E.map g (β.app n t)
    exact NatTrans.naturality_apply β g t

def borelFiberChart (x : (monoidClassifying G).Elements) :
    borelProduct F x.obj.unop ⟶ fiberObject (borelProjection G F) x :=
  borelFiberLift (borelProjection G F) x (fun _ z => SSet.stdSimplex.objEquiv.{0} z.1) (borelChart x.val)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl)

def borelFiberCoordinatesFun (x : (monoidClassifying G).Elements) {q : SimplexCategoryᵒᵖ}
    (w : (fiberObject (borelProjection G F) x).obj q) : (borelProduct F x.obj.unop).obj q :=
  (SSet.stdSimplex.objEquiv.{0}.symm w.val.1,
    borelSimplex (borelTwist (borelChartTwist x.val w.val.1)⁻¹ w.val.2.2))

def borelFiberCoordinates (x : (monoidClassifying G).Elements) :
    fiberObject (borelProjection G F) x ⟶ borelProduct F x.obj.unop where
  app _ := TypeCat.ofHom (borelFiberCoordinatesFun x)
  naturality q r g := by
    apply ConcreteCategory.hom_ext
    intro w
    refine Prod.ext rfl ?_
    apply borelValue_injective
    let e : (borelSpace G F).obj q := w.val.2
    let u : q.unop ⟶ x.obj.unop := w.val.1
    have he : e.1=(monoidClassifying G).map u.op x.val := w.property
    change borelValue (borelSimplex (borelTwist (borelChartTwist x.val (g.unop ≫ u))⁻¹
        ((borelSpace G F).map g e).2))=
      borelValue ((borelFiber F).map g (borelSimplex (borelTwist (borelChartTwist x.val u)⁻¹ e.2)))
    rw [borelSimplex_map,borelValue_borelSimplex,borelValue_borelSimplex]
    change borelTwist (borelChartTwist x.val (g.unop ≫ u))⁻¹
        (borelTwist (borelChartTwist e.1 g.unop) (e.2.comp (simplexWeightsMap g.unop)))=
      (borelTwist (borelChartTwist x.val u)⁻¹ e.2).comp (simplexWeightsMap g.unop)
    rw [borelTwist_comp,borelTwist_mul,borelChartTwist_comp x.val u g.unop,←he,mul_inv_rev,
      inv_mul_cancel_right]
    rfl

theorem borelFiberCoordinates_chart (x : (monoidClassifying G).Elements) :
    borelFiberCoordinates (F := F) x ≫ borelFiberChart x=𝟙 _ := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro w
  apply Subtype.ext
  let e : (borelSpace G F).obj q := w.val.2
  let u : q.unop ⟶ x.obj.unop := w.val.1
  have he : e.1=(monoidClassifying G).map u.op x.val := w.property
  refine Prod.ext rfl (Prod.ext he.symm ?_)
  change borelTwist (borelChartTwist x.val u)
      (borelValue (borelSimplex (borelTwist (borelChartTwist x.val u)⁻¹ e.2)))=e.2
  rw [borelValue_borelSimplex,borelTwist_mul,mul_inv_cancel,borelTwist_one]

theorem borelProjection_homology_bijective [PathConnectedSpace F] (N n : ℕ) (hn : n<N)
    (hvan : ∀ j, j+1<N → IsZero ((freeSimplicialComplex (borelFiber F)).homology (j+1))) :
    Function.Bijective (freeHomologyMap (borelProjection G F) n) := by
  let p : F := Classical.choice PathConnectedSpace.nonempty
  let c₀ : (borelFiber F) _⦋0⦌ := borelSimplex (ContinuousMap.const _ p)
  refine freeHomologyMap_bijective_of_acyclic_fibers _ N n hn
    (fun x => (borelFiberChart x).app _ ((borelVertexInclusion F x.obj.unop).app _ c₀))
    (fun x a b => ?_) (fun x j hj w hw => ?_)
  · obtain ⟨c,hc⟩ := borelProduct_vertices (F := F) x.obj.unop
      ((borelFiberCoordinates x).app _ a) ((borelFiberCoordinates x).app _ b)
    refine ⟨freeSimplicialMap (borelFiberChart x) 1 c,
      borel_boundary_retract _ _ (borelFiberCoordinates_chart x) 0 _ c (hc.trans ?_)⟩
    change _=freeSimplicialMap (borelFiberCoordinates x) 0 (Finsupp.single a 1-Finsupp.single b 1)
    rw [map_sub,freeSimplicialMap_single,freeSimplicialMap_single]
  · have hw' : (freeSimplicialComplex (borelProduct F x.obj.unop)).d (j+1) j
        (freeSimplicialMap (borelFiberCoordinates x) (j+1) w)=0 := by
      have h := ConcreteCategory.congr_hom
        ((freeSimplicialComplexMap (borelFiberCoordinates (F := F) x)).comm (j+1) j) w
      change (freeSimplicialComplex (borelProduct F x.obj.unop)).d (j+1) j
          (freeSimplicialMap (borelFiberCoordinates x) (j+1) w)=
        freeSimplicialMap (borelFiberCoordinates x) j
          ((freeSimplicialComplex (fiberObject (borelProjection G F) x)).d (j+1) j w) at h
      rw [h,hw]
      exact map_zero _
    obtain ⟨b,hb⟩ := borelProduct_boundary x.obj.unop (j+1) (hvan j hj) _ hw'
    exact ⟨_,borel_boundary_retract _ _ (borelFiberCoordinates_chart x) (j+1) w b hb⟩

end Acyclic

section Euler

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PathConnectedSpace G]
variable {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

theorem borelTransition_snd_homology {a b : SimplexCategory} (σ : (monoidClassifying G).obj (op a))
    (θ : b ⟶ a) (k : ℕ) (y : (freeSimplicialComplex (borelProduct F b)).homology k) :
    freeHomologyMap (simplicialProductSnd (SSet.stdSimplex.{0}.obj a) (borelFiber F)) k
        (freeHomologyMap (borelTransition σ θ) k y)=
      freeHomologyMap (simplicialProductSnd (SSet.stdSimplex.{0}.obj b) (borelFiber F)) k y := by
  have h₁ : borelVertexInclusion F b ≫ simplicialProductSnd (SSet.stdSimplex.{0}.obj b) (borelFiber F)=𝟙 _ :=
    rfl
  let g : G := barArrow σ 0 (θ.toOrderHom 0) (Fin.zero_le _)
    (simplexWeightsMap θ (simplexWeightsMap (SimplexCategory.const ⦋0⦌ b 0) default))
  have h₂ : borelVertexInclusion F b ≫ borelTransition σ θ ≫
      simplicialProductSnd (SSet.stdSimplex.{0}.obj a) (borelFiber F)=
        TopCat.toSSet.map (borelActionMap (F := F) g⁻¹) := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro s
    apply borelValue_injective
    apply ContinuousMap.ext
    intro t
    change borelValue ((borelTransition σ θ).app q ((borelVertexInclusion F b).app q s)).2 t=
      g⁻¹ • borelValue s t
    rw [borelTransition_value]
    have ht : simplexWeightsMap (SSet.stdSimplex.objEquiv.{0} ((borelVertexInclusion F b).app q s).1) t=
        simplexWeightsMap (SimplexCategory.const ⦋0⦌ b 0) default := by
      change simplexWeightsMap (SimplexCategory.const q.unop ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ b 0) t=_
      rw [simplexWeightsMap_comp,ContinuousMap.comp_apply]
      exact congrArg _ (Subsingleton.elim (α := SimplexWeight ⦋0⦌) _ _)
    exact congrArg (fun w => (barArrow σ 0 (θ.toOrderHom 0) (Fin.zero_le _) (simplexWeightsMap θ w))⁻¹ •
      borelValue s t) ht
  obtain ⟨x,rfl⟩ : ∃ x, freeHomologyMap (borelVertexInclusion F b) k x=y := by
    refine ⟨freeHomologyMap (simplicialProductSnd (SSet.stdSimplex.{0}.obj b) (borelFiber F)) k y,?_⟩
    apply (simplicialProductSnd_homology_bijective (borelFiber F) b k).1
    rw [←freeHomologyMap_comp_apply,h₁,freeHomologyMap_id_apply]
  rw [←freeHomologyMap_comp_apply,←freeHomologyMap_comp_apply,h₂,borelActionMap_homology,
    ←freeHomologyMap_comp_apply,h₁,freeHomologyMap_id_apply]

abbrev borelCarried (G F : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] :=
  borelFiberFunctor G F ⋙ freeSimplicialFunctor

omit [PathConnectedSpace G] in
theorem borel_cycle_of_equation {S : SSet.{0}} (A : S.Elementsᵒᵖ ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (U : ∀ p (σ : S _⦋p⦌), (carriedChains S A σ).X p) (p : ℕ)
    (h : ∀ σ : S _⦋p+1⦌, (carriedChains S A σ).d (p+1) p (U (p+1) σ)=carriedBoundary S A p p (U p) σ)
    (σ : S _⦋p+2⦌) :
    (carriedChains S A σ).d (p+1) p (carriedBoundary S A (p+1) (p+1) (U (p+1)) σ)=0 := by
  rw [carriedBoundary_d]
  have he : (fun τ : S _⦋p+1⦌ => (carriedChains S A τ).d (p+1) p (U (p+1) τ))=
      fun τ => carriedBoundary S A p p (U p) τ := funext h
  rw [he,carriedBoundary_boundary]

variable (F) in
def borelEval {N : ℕ} (c : simplicialCochains (borelFiber F) N) (a : SimplexCategory) :
    freeSimplicialChain (borelProduct F a) N →ₗ[ℚ] ℚ :=
  (simplicialFreeEval c).comp
    (freeSimplicialMap (simplicialProductSnd (SSet.stdSimplex.{0}.obj a) (borelFiber F)) N)

omit [PathConnectedSpace G] in
theorem borelEval_boundary {N : ℕ} (c : simplicialCochains (borelFiber F) N) (hc : simplicialCoboundary c=0)
    (a : SimplexCategory) (w : freeSimplicialChain (borelProduct F a) (N+1)) :
    borelEval F c a ((freeSimplicialComplex (borelProduct F a)).d (N+1) N w)=0 := by
  rw [freeSimplicialComplex_d]
  change simplicialFreeEval c (freeSimplicialMap _ N (freeSimplicialBoundary (borelProduct F a) N w))=0
  rw [←freeSimplicialMap_boundary]
  exact simplicialFreeEval_boundary c hc _

omit [PathConnectedSpace G] in
theorem borelEval_cycle {N : ℕ} (c : simplicialCochains (borelFiber F) N) (hc : simplicialCoboundary c=0)
    (a : SimplexCategory) (u : simplicialCycles (borelProduct F a) N) :
    borelEval F c a u.1=simplicialFreeCohomologyClass c
      (freeHomologyMap (simplicialProductSnd (SSet.stdSimplex.{0}.obj a) (borelFiber F)) N
        (chainClass (freeSimplicialComplex (borelProduct F a)) N u)) := by
  rw [←simplicialCycleMap_class,simplicialFreeCohomologyClass_eval c hc]
  rfl

theorem borelEval_transition {k : ℕ} (c : simplicialCochains (borelFiber F) (k+1))
    (hc : simplicialCoboundary c=0) {a b : SimplexCategory} (σ : (monoidClassifying G).obj (op a))
    (θ : b ⟶ a) (w : (freeSimplicialComplex (borelProduct F b)).X (k+1))
    (hw : (freeSimplicialComplex (borelProduct F b)).d (k+1) k w=0) :
    borelEval F c a (freeSimplicialMap (borelTransition σ θ) (k+1) w)=borelEval F c b w := by
  let u : simplicialCycles (borelProduct F b) (k+1) := ⟨w,LinearMap.mem_ker.mpr hw⟩
  refine (borelEval_cycle c hc a (simplicialCycleMap (borelTransition σ θ) (k+1) u)).trans ?_
  rw [simplicialCycleMap_class,borelTransition_snd_homology]
  exact (borelEval_cycle c hc b u).symm

abbrev borelPulled (F : Type) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    {S : SSet.{0}} (g : S ⟶ monoidClassifying G) :=
  (NatTrans.mapElements g).op ⋙ borelCarried G F

theorem borelEval_coboundary {k : ℕ} (c : simplicialCochains (borelFiber F) (k+1))
    (hc : simplicialCoboundary c=0) {S : SSet.{0}} (g : S ⟶ monoidClassifying G) (n : ℕ)
    (M : ∀ τ : S _⦋n⦌, (carriedChains S (borelPulled F g) τ).X (k+1))
    (hM : ∀ τ, (carriedChains S (borelPulled F g) τ).d (k+1) k (M τ)=0) (σ : S _⦋n+1⦌) :
    simplicialCoboundary (S := S) (n := n) (fun τ => borelEval F c ⦋n⦌ (M τ)) σ=
      borelEval F c ⦋n+1⦌ (carriedBoundary S (borelPulled F g) n (k+1) M σ) := by
  change ∑ i : Fin (n+2), (-1 : ℚ)^i.val*borelEval F c ⦋n⦌ (M (S.δ i σ))=_
  unfold carriedBoundary
  refine Eq.trans ?_ (map_sum (borelEval F c ⦋n+1⦌) _ _).symm
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Eq.trans ?_ (map_smul (borelEval F c ⦋n+1⦌) _ _).symm
  exact congrArg ((-1 : ℚ)^i.val*·)
    (borelEval_transition c hc (g.app _ σ) (SimplexCategory.δ i) (M (S.δ i σ)) (hM _)).symm

omit [PathConnectedSpace G] in
theorem borel_pull_boundary {S : SSet.{0}} (g : S ⟶ monoidClassifying G) (p q : ℕ)
    (Y : ∀ τ : (monoidClassifying G) _⦋p⦌, (carriedChains (monoidClassifying G) (borelCarried G F) τ).X q)
    (σ : S _⦋p+1⦌) :
    carriedBoundary S (borelPulled F g) p q (fun τ => Y (g.app _ τ)) σ=
      carriedBoundary (monoidClassifying G) (borelCarried G F) p q Y (g.app _ σ) := by
  unfold carriedBoundary
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let w : carriedElement (monoidClassifying G) (g.app (op ⦋p+1⦌) σ) ⟶
      carriedElement (monoidClassifying G) (g.app (op ⦋p⦌) (S.δ i σ)) :=
    (NatTrans.mapElements g).map (carriedFace S σ (SimplexCategory.δ i))
  exact congrArg (fun t : (carriedChains (monoidClassifying G) (borelCarried G F) (g.app _ σ)).X q =>
      (-1 : ℚ)^i.val • t)
    (carriedMap_independent (monoidClassifying G) (borelCarried G F) w
      (carriedFace (monoidClassifying G) (g.app _ σ) (SimplexCategory.δ i)) rfl q Y)

theorem carriedBoundary_sub (S : SSet.{0}) (A : S.Elementsᵒᵖ ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ) (p q : ℕ)
    (U V : ∀ τ : S _⦋p⦌, (carriedChains S A τ).X q) (σ : S _⦋p+1⦌) :
    carriedBoundary S A p q (fun τ => U τ-V τ) σ=carriedBoundary S A p q U σ-carriedBoundary S A p q V σ := by
  unfold carriedBoundary
  rw [←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ =>
    (congrArg _ (map_sub (carriedPush S A σ (SimplexCategory.δ i) q) _ _)).trans (smul_sub _ _ _))

theorem borel_sub_equation (S : SSet.{0}) (A : S.Elementsᵒᵖ ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ) (p : ℕ)
    (U V : ∀ q (τ : S _⦋q⦌), (carriedChains S A τ).X q)
    (hU : ∀ σ : S _⦋p+1⦌, (carriedChains S A σ).d (p+1) p (U (p+1) σ)=carriedBoundary S A p p (U p) σ)
    (hV : ∀ σ : S _⦋p+1⦌, (carriedChains S A σ).d (p+1) p (V (p+1) σ)=carriedBoundary S A p p (V p) σ)
    (σ : S _⦋p+1⦌) :
    (carriedChains S A σ).d (p+1) p (U (p+1) σ-V (p+1) σ)=
      carriedBoundary S A p p (fun τ => U p τ-V p τ) σ := by
  rw [carriedBoundary_sub]
  refine (map_sub ((carriedChains S A σ).d (p+1) p).hom _ _).trans ?_
  exact congrArg₂ (fun a b : (carriedChains S A σ).X p => a-b) (hU σ) (hV σ)

omit [PathConnectedSpace G] in
theorem borel_section_equation {S : SSet.{0}} (g : S ⟶ monoidClassifying G) (q : ℕ)
    (y : ∀ q, S _⦋q⦌ → (borelFiber F) _⦋q⦌)
    (hy : ∀ (σ : S _⦋q+1⦌) (i : Fin (q+2)) (t : SimplexWeight ⦋q⦌),
      (barArrow (g.app (op ⦋q+1⦌) σ) 0 ((SimplexCategory.δ i).toOrderHom 0) (Fin.zero_le _)
        (simplexWeightsMap (SimplexCategory.δ i) t))⁻¹ • borelValue (y q (S.δ i σ)) t=
          borelValue (y (q+1) σ) (simplexWeightsMap (SimplexCategory.δ i) t))
    (σ : S _⦋q+1⦌) :
    (carriedChains S (borelPulled F g) σ).d (q+1) q
        (Finsupp.single (α := (borelProduct F ⦋q+1⦌) _⦋q+1⦌)
          (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋q+1⦌),y (q+1) σ) (1 : ℚ))=
      carriedBoundary S (borelPulled F g) q q (fun τ =>
        (Finsupp.single (α := (borelProduct F ⦋q⦌) _⦋q⦌)
          (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋q⦌),y q τ) (1 : ℚ))) σ := by
  let Y (q : ℕ) (τ : S _⦋q⦌) : (borelProduct F ⦋q⦌) _⦋q⦌ := (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋q⦌),y q τ)
  have h (i : Fin (q+2)) : (borelTransition (g.app _ σ) (SimplexCategory.δ i)).app _ (Y q (S.δ i σ))=
      (borelProduct F ⦋q+1⦌).δ i (Y (q+1) σ) := by
    refine Prod.ext ?_ ?_
    · change SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋q⦌ ≫ SimplexCategory.δ i)=
        (SSet.stdSimplex.{0}.obj ⦋q+1⦌).δ i (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋q+1⦌))
      rw [Category.id_comp]
      apply SSet.stdSimplex.objEquiv.{0}.injective
      rw [Equiv.apply_symm_apply]
      rfl
    · apply borelValue_injective
      apply ContinuousMap.ext
      intro t
      change borelValue ((borelTransition (g.app _ σ) (SimplexCategory.δ i)).app _ (Y q (S.δ i σ))).2 t=
        borelValue ((borelFiber F).map (SimplexCategory.δ i).op (y (q+1) σ)) t
      rw [borelTransition_value]
      have ht : simplexWeightsMap (SSet.stdSimplex.objEquiv.{0} (Y q (S.δ i σ)).1) t=t := by
        change simplexWeightsMap (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋q⦌))) t=t
        rw [Equiv.apply_symm_apply,simplexWeightsMap_id,ContinuousMap.id_apply]
      rw [ht]
      have hm : borelValue ((borelFiber F).map (SimplexCategory.δ i).op (y (q+1) σ)) t=
          borelValue (y (q+1) σ) (simplexWeightsMap (SimplexCategory.δ i) t) := by
        rw [←borelSimplex_borelValue (y (q+1) σ),borelSimplex_map,borelValue_borelSimplex,
          borelSimplex_borelValue]
        rfl
      rw [hm]
      exact hy σ i t
  change (freeSimplicialComplex (borelProduct F ⦋q+1⦌)).d (q+1) q (Finsupp.single (Y (q+1) σ) 1)=_
  rw [freeSimplicialComplex_d]
  refine (freeSimplicialBoundary_single (borelProduct F ⦋q+1⦌) q (Y (q+1) σ) 1).trans ?_
  unfold carriedBoundary
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine congrArg (fun t : freeSimplicialChain (borelProduct F ⦋q+1⦌) q => (-1 : ℚ)^i.val • t) ?_
  exact ((freeSimplicialMap_single _ _ _ _).trans
    (congrArg (fun m => Finsupp.single m (1 : ℚ)) (h i))).symm

omit [PathConnectedSpace G] in
theorem borel_difference [PathConnectedSpace F] {k : ℕ}
    (hvan : ∀ j, j+1<k+1 → IsZero ((freeSimplicialComplex (borelFiber F)).homology (j+1)))
    {S : SSet.{0}} (g : S ⟶ monoidClassifying G)
    (D : ∀ p (σ : S _⦋p⦌), (carriedChains S (borelPulled F g) σ).X p)
    (hD₀ : ∀ σ : S _⦋0⦌, ∃ u v : (borelProduct F ⦋0⦌) _⦋0⦌,
      D 0 σ=(Finsupp.single u 1-Finsupp.single v 1 : freeSimplicialChain (borelProduct F ⦋0⦌) 0))
    (hD : ∀ p, p<k+1 → ∀ σ : S _⦋p+1⦌,
      (carriedChains S (borelPulled F g) σ).d (p+1) p (D (p+1) σ)=
        carriedBoundary S (borelPulled F g) p p (D p) σ) :
    ∃ K : ∀ p (σ : S _⦋p⦌), (carriedChains S (borelPulled F g) σ).X (p+1),
      ∀ σ : S _⦋k+1⦌, (carriedChains S (borelPulled F g) σ).d (k+1) k
        (D (k+1) σ-carriedBoundary S (borelPulled F g) k (k+1) (K k) σ)=0 := by
  have start (σ : S _⦋0⦌) : ∃ b : (carriedChains S (borelPulled F g) σ).X 1,
      (carriedChains S (borelPulled F g) σ).d 1 0 b=D 0 σ := by
    obtain ⟨u,v,huv⟩ := hD₀ σ
    obtain ⟨b,hb⟩ := borelProduct_vertices (F := F) ⦋0⦌ u v
    exact ⟨b,hb.trans huv.symm⟩
  choose K₀ hK₀ using start
  obtain ⟨K,hK0,hK⟩ := carried_solve_bounded S (borelPulled F g) (fun p => p+1) (-1) k
    (fun p σ => D (p+1) σ) K₀
    (fun hk σ => by
      apply borelProduct_boundary ⦋1⦌ 1 (hvan 0 (by omega))
      change (carriedChains S (borelPulled F g) σ).d 1 0
        (D 1 σ+(-1 : ℚ) • carriedBoundary S (borelPulled F g) 0 1 K₀ σ)=0
      rw [map_add,map_smul,carriedBoundary_d,hD 0 (by omega)]
      have he : (fun τ : S _⦋0⦌ => (carriedChains S (borelPulled F g) τ).d 1 0 (K₀ τ))=D 0 := funext hK₀
      rw [he,neg_one_smul,add_neg_cancel])
    (fun p hp σ => by
      change (carriedChains S (borelPulled F g) σ).d (p+2) (p+1) (D (p+2) σ)+
        (-1 : ℚ) • carriedBoundary S (borelPulled F g) (p+1) (p+1) (D (p+1)) σ=0
      rw [hD (p+1) (by omega),neg_one_smul,add_neg_cancel])
    (fun p hp σ z hz => borelProduct_boundary ⦋p+2⦌ (p+2) (hvan (p+1) (by omega)) z hz)
  have hdK (p : ℕ) (hp : p≤k) (σ : S _⦋p+1⦌) :
      carriedBoundary S (borelPulled F g) p p
          (fun τ => (carriedChains S (borelPulled F g) τ).d (p+1) p (K p τ)) σ=
        carriedBoundary S (borelPulled F g) p p (D p) σ := by
    cases p with
    | zero =>
      refine congrArg (fun Y => carriedBoundary S (borelPulled F g) 0 0 Y σ) (funext fun τ => ?_)
      exact (congrArg ((carriedChains S (borelPulled F g) τ).d 1 0) (congrFun hK0 τ)).trans (hK₀ τ)
    | succ j =>
      have he : (fun τ : S _⦋j+1⦌ => (carriedChains S (borelPulled F g) τ).d (j+2) (j+1) (K (j+1) τ))=
          fun τ => D (j+1) τ+(-1 : ℚ) • carriedBoundary S (borelPulled F g) j (j+1) (K j) τ :=
        funext fun τ => hK j (by omega) τ
      rw [he,carriedBoundary_add S (borelPulled F g) (j+1) (j+1) (D (j+1))
          (fun τ => (-1 : ℚ) • carriedBoundary S (borelPulled F g) j (j+1) (K j) τ),
        carriedBoundary_smul S (borelPulled F g) (j+1) (j+1) (-1)
          (fun τ => carriedBoundary S (borelPulled F g) j (j+1) (K j) τ),
        carriedBoundary_boundary,smul_zero,add_zero]
  refine ⟨K,fun σ => ?_⟩
  rw [map_sub,hD k (Nat.lt_succ_self k),carriedBoundary_d,hdK k le_rfl,sub_self]

variable (F) in
def borelObstruction {k : ℕ} (c : simplicialCochains (borelFiber F) (k+1))
    (X : ∀ p (σ : (monoidClassifying G) _⦋p⦌), (carriedChains (monoidClassifying G) (borelCarried G F) σ).X p) :
    simplicialCochains (monoidClassifying G) (k+2) := fun σ =>
  borelEval F c ⦋k+2⦌
    (carriedBoundary (monoidClassifying G) (borelCarried G F) (k+1) (k+1) (X (k+1)) σ)

structure BorelLift (F : Type) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (n : ℕ) where
  chain : ∀ p (σ : (monoidClassifying G) _⦋p⦌),
    (carriedChains (monoidClassifying G) (borelCarried G F) σ).X p
  vertex : ∀ σ, ∃ v : (borelProduct F ⦋0⦌) _⦋0⦌,
    chain 0 σ=(Finsupp.single v 1 : freeSimplicialChain (borelProduct F ⦋0⦌) 0)
  equation : ∀ p, p<n → ∀ σ : (monoidClassifying G) _⦋p+1⦌,
    (carriedChains (monoidClassifying G) (borelCarried G F) σ).d (p+1) p (chain (p+1) σ)=
      carriedBoundary (monoidClassifying G) (borelCarried G F) p p (chain p) σ

omit [PathConnectedSpace G] in
theorem borel_lift_exists [PathConnectedSpace F] (k : ℕ)
    (hvan : ∀ j, j+1<k+1 → IsZero ((freeSimplicialComplex (borelFiber F)).homology (j+1))) :
    Nonempty (BorelLift (G := G) F (k+1)) := by
  let B := monoidClassifying G
  let A := borelCarried G F
  let p₀ : F := Classical.choice PathConnectedSpace.nonempty
  let v₀ : (borelProduct F ⦋0⦌) _⦋0⦌ :=
    (borelVertexInclusion F ⦋0⦌).app _ (borelSimplex (ContinuousMap.const _ p₀))
  let x₀ (σ : B _⦋0⦌) : (carriedChains B A σ).X 0 :=
    (Finsupp.single v₀ 1 : freeSimplicialChain (borelProduct F ⦋0⦌) 0)
  obtain ⟨X,hX₀,hX⟩ := carried_solve_bounded B A (fun p => p) 1 (k+1) (fun _ _ => 0) x₀
    (fun _ σ => by
      obtain ⟨b,hb⟩ := borelProduct_vertices (F := F) ⦋1⦌
        ((borelTransition σ (SimplexCategory.δ 0)).app _ v₀) ((borelTransition σ (SimplexCategory.δ 1)).app _ v₀)
      have e : (0 : (carriedChains B A σ).X 0)+(1 : ℚ) • carriedBoundary B A 0 0 x₀ σ=
          carriedBoundary B A 0 0 x₀ σ := by
        rw [one_smul]
        exact zero_add _
      refine ⟨b,hb.trans (Eq.trans ?_ e.symm)⟩
      change _=∑ i : Fin 2, (-1 : ℚ)^i.val • freeSimplicialMap (borelTransition σ (SimplexCategory.δ i)) 0
        (Finsupp.single v₀ 1)
      rw [Fin.sum_univ_two,freeSimplicialMap_single,freeSimplicialMap_single]
      change _=(-1 : ℚ)^0 • _+(-1 : ℚ)^1 • _
      rw [pow_zero,pow_one,one_smul,neg_one_smul,←sub_eq_add_neg])
    (fun p _ σ => by
      have h0 : carriedBoundary B A (p+1) p (fun _ => 0) σ=0 := by
        unfold carriedBoundary
        exact Finset.sum_eq_zero (fun i _ =>
          (congrArg _ (map_zero (carriedPush B A σ (SimplexCategory.δ i) p))).trans (smul_zero _))
      change (carriedChains B A σ).d (p+1) p 0+(1 : ℚ) • carriedBoundary B A (p+1) p (fun _ => 0) σ=0
      rw [h0,smul_zero,add_zero]
      exact map_zero _)
    (fun p hp σ w hw => borelProduct_boundary ⦋p+2⦌ (p+1) (hvan p (by omega)) w hw)
  refine ⟨⟨X,fun σ => ⟨v₀,congrFun hX₀ σ⟩,fun p hp σ => ?_⟩⟩
  refine (hX p hp σ).trans ?_
  rw [one_smul]
  exact zero_add _

omit [PathConnectedSpace G] in
theorem borel_lift_top {k : ℕ} (L : BorelLift (G := G) F (k+1))
    (σ : (monoidClassifying G) _⦋k+2⦌) :
    (carriedChains (monoidClassifying G) (borelCarried G F) σ).d (k+1) k
      (carriedBoundary (monoidClassifying G) (borelCarried G F) (k+1) (k+1) (L.chain (k+1)) σ)=0 :=
  borel_cycle_of_equation _ L.chain k (L.equation k (Nat.lt_succ_self k)) σ

theorem borelObstruction_cocycle {k : ℕ} (c : simplicialCochains (borelFiber F) (k+1))
    (hc : simplicialCoboundary c=0) (L : BorelLift (G := G) F (k+1)) :
    simplicialCoboundary (borelObstruction F c L.chain)=0 := by
  funext σ
  have h := borelEval_coboundary c hc (𝟙 (monoidClassifying G)) (k+2)
    (fun τ => carriedBoundary (monoidClassifying G) (borelCarried G F) (k+1) (k+1) (L.chain (k+1)) τ)
    (borel_lift_top L) σ
  refine h.trans ?_
  have h0 : carriedBoundary (monoidClassifying G) (borelCarried G F) (k+2) (k+1)
      (fun τ => carriedBoundary (monoidClassifying G) (borelCarried G F) (k+1) (k+1) (L.chain (k+1)) τ) σ=0 :=
    carriedBoundary_boundary _ _ _ _ _ _
  exact (congrArg (borelEval F c ⦋k+3⦌) h0).trans (map_zero _)

theorem borelObstruction_pullback [PathConnectedSpace F] {k : ℕ}
    (hvan : ∀ j, j+1<k+1 → IsZero ((freeSimplicialComplex (borelFiber F)).homology (j+1)))
    (c : simplicialCochains (borelFiber F) (k+1)) (hc : simplicialCoboundary c=0)
    (L : BorelLift (G := G) F (k+1))
    (G' : Type) [TopologicalSpace G'] [Monoid G'] [ContinuousMul G'] (ρ : G' →ₜ* G) (p : F)
    (hp : ∀ g, ρ g • p=p) :
    ∃ η : simplicialCochains (monoidClassifying G') (k+1),
      cochainPullback (monoidClassifyingMap ρ) (borelObstruction F c L.chain)=simplicialCoboundary η := by
  let B' := monoidClassifying G'
  let f : B' ⟶ monoidClassifying G := monoidClassifyingMap ρ
  let A' := borelPulled F f
  let X₁ (q : ℕ) (σ : B' _⦋q⦌) : (carriedChains B' A' σ).X q := L.chain q (f.app _ σ)
  let y (q : ℕ) (_ : B' _⦋q⦌) : (borelFiber F) _⦋q⦌ := borelSimplex (ContinuousMap.const _ p)
  let Z (q : ℕ) (σ : B' _⦋q⦌) : (carriedChains B' A' σ).X q :=
    (Finsupp.single (α := (borelProduct F ⦋q⦌) _⦋q⦌)
      (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋q⦌),y q σ) (1 : ℚ))
  have hX₁ (q : ℕ) (hq : q<k+1) (σ : B' _⦋q+1⦌) :
      (carriedChains B' A' σ).d (q+1) q (X₁ (q+1) σ)=carriedBoundary B' A' q q (X₁ q) σ :=
    (L.equation q hq (f.app _ σ)).trans (borel_pull_boundary f q q (L.chain q) σ).symm
  have hZ (q : ℕ) (σ : B' _⦋q+1⦌) :
      (carriedChains B' A' σ).d (q+1) q (Z (q+1) σ)=carriedBoundary B' A' q q (Z q) σ := by
    refine borel_section_equation f q y (fun σ i t => ?_) σ
    dsimp only [y]
    rw [borelValue_borelSimplex,borelValue_borelSimplex,ContinuousMap.const_apply,ContinuousMap.const_apply,
      inv_smul_eq_iff]
    exact (hp _).symm
  obtain ⟨K,hK⟩ := borel_difference hvan f (fun q σ => X₁ q σ-Z q σ) (fun σ => by
    obtain ⟨v,hv⟩ := L.vertex (f.app _ σ)
    exact ⟨v,(SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌),y 0 σ),
      congrArg (fun a : freeSimplicialChain (borelProduct F ⦋0⦌) 0 => a-Finsupp.single _ 1) hv⟩)
    (fun q hq σ => borel_sub_equation B' A' q X₁ Z (hX₁ q hq) (hZ q) σ)
  let M (σ : B' _⦋k+1⦌) : (carriedChains B' A' σ).X (k+1) :=
    X₁ (k+1) σ-Z (k+1) σ-carriedBoundary B' A' k (k+1) (K k) σ
  refine ⟨fun σ => borelEval F c ⦋k+1⦌ (M σ),?_⟩
  funext σ
  refine Eq.symm ((borelEval_coboundary c hc f (k+1) M hK σ).trans ?_)
  have h₂ : carriedBoundary B' A' (k+1) (k+1) M σ=
      carriedBoundary B' A' (k+1) (k+1) (X₁ (k+1)) σ-carriedBoundary B' A' (k+1) (k+1) (Z (k+1)) σ := by
    refine (carriedBoundary_sub B' A' (k+1) (k+1) (fun τ => X₁ (k+1) τ-Z (k+1) τ)
      (fun τ => carriedBoundary B' A' k (k+1) (K k) τ) σ).trans ?_
    rw [carriedBoundary_boundary,sub_zero]
    exact carriedBoundary_sub B' A' (k+1) (k+1) (X₁ (k+1)) (Z (k+1)) σ
  have h₃ : borelEval F c ⦋k+2⦌ (carriedBoundary B' A' (k+1) (k+1) (Z (k+1)) σ)=0 := by
    rw [←hZ (k+1) σ]
    exact borelEval_boundary c hc ⦋k+2⦌ _
  have h₄ : borelEval F c ⦋k+2⦌ (carriedBoundary B' A' (k+1) (k+1) (X₁ (k+1)) σ)=
      borelObstruction F c L.chain (f.app _ σ) :=
    congrArg (borelEval F c ⦋k+2⦌) (borel_pull_boundary f (k+1) (k+1) (L.chain (k+1)) σ)
  refine (congrArg (borelEval F c ⦋k+2⦌) h₂).trans ((map_sub (borelEval F c ⦋k+2⦌) _ _).trans ?_)
  refine (congrArg₂ (fun a b : ℚ => a-b) h₄ h₃).trans ?_
  exact sub_zero _

theorem borel_lift_extend [PathConnectedSpace F] {k : ℕ} (c : simplicialCochains (borelFiber F) (k+1))
    (hc : simplicialCoboundary c=0)
    (z : simplicialCycles (borelFiber F) (k+1))
    (hz : simplicialFreeEval c z.1=1)
    (hspan : ∀ x : (freeSimplicialComplex (borelFiber F)).homology (k+1),
      x=simplicialFreeCohomologyClass c x • chainClass (freeSimplicialComplex (borelFiber F)) (k+1) z)
    (L : BorelLift (G := G) F (k+1)) (η : simplicialCochains (monoidClassifying G) (k+1))
    (hη : borelObstruction F c L.chain=simplicialCoboundary η) :
    Nonempty (BorelLift (G := G) F (k+2)) := by
  let B := monoidClassifying G
  let A := borelCarried G F
  have hzcycle : freeSimplicialBoundary (borelFiber F) k z.1=0 := by
    have h := LinearMap.mem_ker.mp z.2
    change (freeSimplicialComplex (borelFiber F)).d (k+1) k z.1=0 at h
    rw [freeSimplicialComplex_d] at h
    exact h
  let ζ (a : SimplexCategory) : freeSimplicialChain (borelProduct F a) (k+1) :=
    freeSimplicialMap (borelVertexInclusion F a) (k+1) z.1
  have hζ (a : SimplexCategory) : (freeSimplicialComplex (borelProduct F a)).d (k+1) k (ζ a)=0 := by
    rw [freeSimplicialComplex_d]
    exact (freeSimplicialMap_boundary _ k z.1).trans ((congrArg _ hzcycle).trans (map_zero _))
  have hζ1 (a : SimplexCategory) : borelEval F c a (ζ a)=1 := by
    have h₁ : borelVertexInclusion F a ≫
        simplicialProductSnd (SSet.stdSimplex.{0}.obj a) (borelFiber F)=𝟙 _ := rfl
    have h₂ : freeSimplicialMap (simplicialProductSnd (SSet.stdSimplex.{0}.obj a) (borelFiber F)) (k+1)
        (ζ a)=z.1 :=
      (freeSimplicialMap_comp _ _ _ _).symm.trans
        ((congrArg (fun f => freeSimplicialMap f (k+1) z.1) h₁).trans (freeSimplicialMap_id_apply _ _ _))
    exact (congrArg (simplicialFreeEval c) h₂).trans hz
  let e (τ : B _⦋k+1⦌) : (carriedChains B A τ).X (k+1) := η τ • ζ ⦋k+1⦌
  let W := Function.update L.chain (k+1) (fun τ => L.chain (k+1) τ-e τ)
  have hWlow (q : ℕ) (hq : q<k+1) : W q=L.chain q := Function.update_of_ne (by omega) _ _
  have hWtop : W (k+1)=fun τ => L.chain (k+1) τ-e τ := Function.update_self _ _ _
  have he (τ : B _⦋k+1⦌) : (carriedChains B A τ).d (k+1) k (e τ)=0 := by
    change (freeSimplicialComplex (borelProduct F ⦋k+1⦌)).d (k+1) k
      (η τ • (show (freeSimplicialComplex (borelProduct F ⦋k+1⦌)).X (k+1) from ζ ⦋k+1⦌))=0
    rw [map_smul,hζ,smul_zero]
  have hW (q : ℕ) (hq : q<k+1) (σ : B _⦋q+1⦌) :
      (carriedChains B A σ).d (q+1) q (W (q+1) σ)=carriedBoundary B A q q (W q) σ := by
    rw [hWlow q hq]
    by_cases h : q+1<k+1
    · rw [hWlow (q+1) h]
      exact L.equation q hq σ
    · obtain rfl : q=k := by omega
      rw [hWtop]
      refine (map_sub ((carriedChains B A σ).d (q+1) q).hom _ _).trans ?_
      exact (congrArg₂ (fun a b : (carriedChains B A σ).X q => a-b) (L.equation q hq σ) (he σ)).trans
        (sub_zero _)
  have hWcycle (σ : B _⦋k+2⦌) :
      (carriedChains B A σ).d (k+1) k (carriedBoundary B A (k+1) (k+1) (W (k+1)) σ)=0 :=
    borel_cycle_of_equation A W k (hW k (Nat.lt_succ_self k)) σ
  have hWzero (σ : B _⦋k+2⦌) : borelEval F c ⦋k+2⦌ (carriedBoundary B A (k+1) (k+1) (W (k+1)) σ)=0 := by
    have h₂ : carriedBoundary B A (k+1) (k+1) (W (k+1)) σ=
        carriedBoundary B A (k+1) (k+1) (L.chain (k+1)) σ-carriedBoundary B A (k+1) (k+1) e σ := by
      rw [hWtop]
      exact carriedBoundary_sub B A (k+1) (k+1) (L.chain (k+1)) e σ
    have h₃ : borelEval F c ⦋k+2⦌ (carriedBoundary B A (k+1) (k+1) e σ)=simplicialCoboundary η σ := by
      have h := borelEval_coboundary c hc (𝟙 B) (k+1) e he σ
      refine h.symm.trans ?_
      refine congrArg (fun w : simplicialCochains B (k+1) => simplicialCoboundary w σ) (funext fun τ => ?_)
      refine (map_smul (borelEval F c ⦋k+1⦌) _ _).trans ?_
      exact (congrArg (η τ*·) (hζ1 _)).trans (mul_one _)
    refine (congrArg (borelEval F c ⦋k+2⦌) h₂).trans ((map_sub (borelEval F c ⦋k+2⦌) _ _).trans ?_)
    refine (congrArg₂ (fun a b : ℚ => a-b) (congrFun hη σ) h₃).trans ?_
    exact sub_self _
  have htop (σ : B _⦋k+2⦌) : ∃ b : (carriedChains B A σ).X (k+2),
      (carriedChains B A σ).d (k+2) (k+1) b=carriedBoundary B A (k+1) (k+1) (W (k+1)) σ := by
    let u : simplicialCycles (borelProduct F ⦋k+2⦌) (k+1) :=
      ⟨carriedBoundary B A (k+1) (k+1) (W (k+1)) σ,LinearMap.mem_ker.mpr (hWcycle σ)⟩
    apply (chainClass_zero_iff_boundary _ _ u).mp
    apply (simplicialProductSnd_homology_bijective (borelFiber F) ⦋k+2⦌ (k+1)).1
    rw [map_zero,hspan (freeHomologyMap _ _ (chainClass _ _ u)),←borelEval_cycle c hc ⦋k+2⦌ u]
    have h : borelEval F c ⦋k+2⦌ u.1=0 := hWzero σ
    rw [h,zero_smul]
  choose top htop using htop
  let V := Function.update W (k+2) top
  have hVlow (q : ℕ) (hq : q<k+2) : V q=W q := Function.update_of_ne (by omega) _ _
  have hVtop : V (k+2)=top := Function.update_self _ _ _
  refine ⟨⟨V,fun σ => ?_,fun q hq σ => ?_⟩⟩
  · rw [hVlow 0 (by omega),hWlow 0 (by omega)]
    exact L.vertex σ
  · rw [hVlow q hq]
    by_cases h : q+1<k+2
    · rw [hVlow (q+1) h]
      exact hW q (by omega) σ
    · obtain rfl : q=k+1 := by omega
      rw [hVtop]
      exact htop σ

omit [PathConnectedSpace G] in
theorem borelTotal_section [PathConnectedSpace F] (q : ℕ)
    (σ : (borelSpace G F) _⦋q+1⦌) (i : Fin (q+2)) (t : SimplexWeight ⦋q⦌) :
    (barArrow ((borelProjection G F).app (op ⦋q+1⦌) σ) 0 ((SimplexCategory.δ i).toOrderHom 0) (Fin.zero_le _)
        (simplexWeightsMap (SimplexCategory.δ i) t))⁻¹ • ((borelSpace G F).δ i σ).2 t=
      σ.2 (simplexWeightsMap (SimplexCategory.δ i) t) := by
  rw [inv_smul_eq_iff]
  rfl

variable (G F) in
def borelTautological (q : ℕ) (τ : (borelSpace G F) _⦋q⦌) :
    (carriedChains (borelSpace G F) (borelPulled F (borelProjection G F)) τ).X q :=
  (Finsupp.single (α := (borelProduct F ⦋q⦌) _⦋q⦌)
    (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋q⦌),borelSimplex τ.2) (1 : ℚ))

omit [PathConnectedSpace G] in
theorem borelTautological_equation [PathConnectedSpace F] (q : ℕ) (τ : (borelSpace G F) _⦋q+1⦌) :
    (carriedChains (borelSpace G F) (borelPulled F (borelProjection G F)) τ).d (q+1) q
        (borelTautological G F (q+1) τ)=
      carriedBoundary (borelSpace G F) (borelPulled F (borelProjection G F)) q q (borelTautological G F q) τ := by
  refine borel_section_equation (borelProjection G F) q (fun q τ => borelSimplex τ.2) (fun σ i t => ?_) τ
  have hv (n : ℕ) (w : SimplexWeight ⦋n⦌) (τ : (borelSpace G F) _⦋n⦌) :
      borelValue (borelSimplex (q := op ⦋n⦌) τ.2) w=τ.2 w :=
    congrArg (fun m : C(SimplexWeight ⦋n⦌,F) => m w) (borelValue_borelSimplex _)
  rw [hv q t ((borelSpace G F).δ i σ),hv (q+1) (simplexWeightsMap (SimplexCategory.δ i) t) σ]
  exact borelTotal_section q σ i t

def borelDefect {k : ℕ} (L : BorelLift (G := G) F (k+2))
    (K : ∀ p (τ : (borelSpace G F) _⦋p⦌),
      (carriedChains (borelSpace G F) (borelPulled F (borelProjection G F)) τ).X (p+1))
    (τ : (borelSpace G F) _⦋k+1⦌) :
    (carriedChains (borelSpace G F) (borelPulled F (borelProjection G F)) τ).X (k+1) :=
  borelTautological G F (k+1) τ-
    (show (carriedChains (borelSpace G F) (borelPulled F (borelProjection G F)) τ).X (k+1) from
      L.chain (k+1) ((borelProjection G F).app _ τ))-
    carriedBoundary (borelSpace G F) (borelPulled F (borelProjection G F)) k (k+1) (K k) τ

theorem borelDefect_cocycle [PathConnectedSpace F] {k : ℕ} (c : simplicialCochains (borelFiber F) (k+1))
    (hc : simplicialCoboundary c=0) (L : BorelLift (G := G) F (k+2))
    (K : ∀ p (τ : (borelSpace G F) _⦋p⦌),
      (carriedChains (borelSpace G F) (borelPulled F (borelProjection G F)) τ).X (p+1))
    (hK : ∀ τ : (borelSpace G F) _⦋k+1⦌,
      (carriedChains (borelSpace G F) (borelPulled F (borelProjection G F)) τ).d (k+1) k (borelDefect L K τ)=0) :
    simplicialCoboundary (S := borelSpace G F) (n := k+1) (fun τ => borelEval F c ⦋k+1⦌ (borelDefect L K τ))=0 := by
  funext τ
  let E := borelSpace G F
  let π := borelProjection G F
  let A' := borelPulled F π
  let Y := borelTautological G F
  let V (q : ℕ) (τ : E _⦋q⦌) : (carriedChains E A' τ).X q := L.chain q (π.app _ τ)
  have hV : (carriedChains E A' τ).d (k+2) (k+1) (V (k+2) τ)=carriedBoundary E A' (k+1) (k+1) (V (k+1)) τ :=
    (L.equation (k+1) (by omega) (π.app _ τ)).trans (borel_pull_boundary π (k+1) (k+1) (L.chain (k+1)) τ).symm
  refine (borelEval_coboundary c hc π (k+1) (borelDefect L K) hK τ).trans ?_
  have h₂ : carriedBoundary E A' (k+1) (k+1) (borelDefect L K) τ=
      carriedBoundary E A' (k+1) (k+1) (Y (k+1)) τ-carriedBoundary E A' (k+1) (k+1) (V (k+1)) τ := by
    refine (carriedBoundary_sub E A' (k+1) (k+1) (fun τ => Y (k+1) τ-V (k+1) τ)
      (fun τ => carriedBoundary E A' k (k+1) (K k) τ) τ).trans ?_
    rw [carriedBoundary_boundary,sub_zero]
    exact carriedBoundary_sub E A' (k+1) (k+1) (Y (k+1)) (V (k+1)) τ
  have h₃ : borelEval F c ⦋k+2⦌ (carriedBoundary E A' (k+1) (k+1) (Y (k+1)) τ)=0 := by
    rw [←borelTautological_equation (k+1) τ]
    exact borelEval_boundary c hc ⦋k+2⦌ _
  have h₄ : borelEval F c ⦋k+2⦌ (carriedBoundary E A' (k+1) (k+1) (V (k+1)) τ)=0 := by
    rw [←hV]
    exact borelEval_boundary c hc ⦋k+2⦌ _
  refine (congrArg (borelEval F c ⦋k+2⦌) h₂).trans ((map_sub (borelEval F c ⦋k+2⦌) _ _).trans ?_)
  refine (congrArg₂ (fun a b : ℚ => a-b) h₃ h₄).trans ?_
  exact sub_self _

variable (F) in
def borelFiberPart (n q : ℕ)
    (x : (freeSimplicialComplex (borelProduct F ⦋n⦌)).X q) : freeSimplicialChain (borelFiber F) q :=
  freeSimplicialMap (simplicialProductSnd (SSet.stdSimplex.{0}.obj ⦋n⦌) (borelFiber F)) q x

omit [PathConnectedSpace G] in
theorem borelFiberPart_boundary {n : ℕ} (k : ℕ)
    (Y : ∀ τ : (borelSpace G F) _⦋n⦌,
      (carriedChains (borelSpace G F) (borelPulled F (borelProjection G F)) τ).X (k+1))
    (t : (borelSpace G F) _⦋n+1⦌) :
    borelFiberPart F (n+1) (k+1)
        (carriedBoundary (borelSpace G F) (borelPulled F (borelProjection G F)) n (k+1) Y t)=
      ∑ i : Fin (n+2), (-1 : ℚ)^i.val • borelFiberPart F (n+1) (k+1)
        (carriedPush (borelSpace G F) (borelPulled F (borelProjection G F)) t (SimplexCategory.δ i) (k+1)
          (Y ((borelSpace G F).δ i t))) := by
  unfold carriedBoundary borelFiberPart
  refine (map_sum (freeSimplicialMap (simplicialProductSnd (SSet.stdSimplex.{0}.obj ⦋n+1⦌) (borelFiber F)) (k+1))
    _ _).trans (Finset.sum_congr rfl (fun i _ => ?_))
  exact map_smul (freeSimplicialMap (simplicialProductSnd (SSet.stdSimplex.{0}.obj ⦋n+1⦌) (borelFiber F)) (k+1))
    _ _

omit [PathConnectedSpace G] in
theorem borelTransition_trivial_snd {a b : SimplexCategory} (θ : b ⟶ a) :
    borelTransition (F := F) (trivialClassifyingSimplex G a) θ ≫
        simplicialProductSnd (SSet.stdSimplex.{0}.obj a) (borelFiber F)=
      simplicialProductSnd (SSet.stdSimplex.{0}.obj b) (borelFiber F) := by
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro w
  apply borelValue_injective
  change borelValue ((borelTransition (trivialClassifyingSimplex G a) θ).app q w).2=borelValue w.2
  rw [borelTransition_fiber,borelChartTwist_trivial]
  exact (congrArg (fun g : C(SimplexWeight q.unop,G) => borelTwist g (borelValue w.2)) inv_one).trans
    (borelTwist_one _)

omit [PathConnectedSpace G] in
theorem borelFiberPart_push {n : ℕ} (q : ℕ) (t : (borelSpace G F) _⦋n+1⦌) (i : Fin (n+2))
    (ht : (borelProjection G F).app (op ⦋n+1⦌) t=trivialClassifyingSimplex G ⦋n+1⦌)
    (x : (freeSimplicialComplex (borelProduct F ⦋n⦌)).X q) :
    borelFiberPart F (n+1) q
        (carriedPush (borelSpace G F) (borelPulled F (borelProjection G F)) t (SimplexCategory.δ i) q x)=
      borelFiberPart F n q x := by
  have h : borelTransition (F := F) ((borelProjection G F).app (op ⦋n+1⦌) t) (SimplexCategory.δ i) ≫
      simplicialProductSnd (SSet.stdSimplex.{0}.obj ⦋n+1⦌) (borelFiber F)=
        simplicialProductSnd (SSet.stdSimplex.{0}.obj ⦋n⦌) (borelFiber F) := by
    rw [ht]
    exact borelTransition_trivial_snd _
  change freeSimplicialMap (simplicialProductSnd (SSet.stdSimplex.{0}.obj ⦋n+1⦌) (borelFiber F)) q
      (freeSimplicialMap (borelTransition ((borelProjection G F).app (op ⦋n+1⦌) t) (SimplexCategory.δ i)) q x)=
    freeSimplicialMap (simplicialProductSnd (SSet.stdSimplex.{0}.obj ⦋n⦌) (borelFiber F)) q x
  exact (freeSimplicialMap_comp _ _ _ _).symm.trans (congrArg (fun f => freeSimplicialMap f q x) h)

omit [PathConnectedSpace G] in
theorem borelDefect_face {k : ℕ} (K : ∀ p (τ : (borelSpace G F) _⦋p⦌),
      (carriedChains (borelSpace G F) (borelPulled F (borelProjection G F)) τ).X (p+1))
    (t : (borelSpace G F) _⦋k+1⦌)
    (ht : (borelProjection G F).app (op ⦋k+1⦌) t=trivialClassifyingSimplex G ⦋k+1⦌) :
    borelFiberPart F (k+1) (k+1)
        (carriedBoundary (borelSpace G F) (borelPulled F (borelProjection G F)) k (k+1) (K k) t)=
      ∑ i : Fin (k+2), (-1 : ℚ)^i.val • borelFiberPart F k (k+1) (K k ((borelSpace G F).δ i t)) := by
  refine (borelFiberPart_boundary k (K k) t).trans (Finset.sum_congr rfl (fun i _ => ?_))
  exact congrArg (fun a : freeSimplicialChain (borelFiber F) (k+1) => (-1 : ℚ)^i.val • a)
    (borelFiberPart_push (k+1) t i ht _)

theorem borel_sum_faces {S T : SSet.{0}} (ι : S ⟶ T) (k : ℕ) {M : Type} [AddCommGroup M] [Module ℚ M]
    (g : T _⦋k⦌ → M) (s : S _⦋k+1⦌) :
    ∑ i : Fin (k+2), (-1 : ℚ)^i.val • g (T.δ i (ι.app _ s))=
      Finsupp.linearCombination ℚ (fun r : S _⦋k⦌ => g (ι.app _ r))
        (freeSimplicialBoundary S k (Finsupp.single s 1)) := by
  rw [freeSimplicialBoundary_single,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul,Finsupp.linearCombination_single,one_smul]
  have h : T.δ i (ι.app _ s)=ι.app _ (S.δ i s) := (NatTrans.naturality_apply ι (SimplexCategory.δ i).op s).symm
  rw [h]

theorem borel_total_cocycle [PathConnectedSpace F] {k : ℕ}
    (hvan : ∀ j, j+1<k+1 → IsZero ((freeSimplicialComplex (borelFiber F)).homology (j+1)))
    (c : simplicialCochains (borelFiber F) (k+1)) (hc : simplicialCoboundary c=0)
    (L : BorelLift (G := G) F (k+2)) :
    ∃ (h : simplicialCochains (borelSpace G F) (k+1))
      (m : freeSimplicialChain (borelFiber F) (k+1))
      (κ : (borelFiber F) _⦋k⦌ → freeSimplicialChain (borelFiber F) (k+1)),
      simplicialCoboundary h=0 ∧ ∀ s : (borelFiber F) _⦋k+1⦌,
        h ((borelFiberInclusion G F).app _ s)=simplicialFreeEval c (Finsupp.single s 1-m-
          Finsupp.linearCombination ℚ κ (freeSimplicialBoundary (borelFiber F) k (Finsupp.single s 1))) := by
  let E := borelSpace G F
  let π := borelProjection G F
  let A' := borelPulled F π
  let Y := borelTautological G F
  let V (q : ℕ) (τ : E _⦋q⦌) : (carriedChains E A' τ).X q := L.chain q (π.app _ τ)
  have hV (q : ℕ) (hq : q<k+2) (τ : E _⦋q+1⦌) :
      (carriedChains E A' τ).d (q+1) q (V (q+1) τ)=carriedBoundary E A' q q (V q) τ :=
    (L.equation q hq (π.app _ τ)).trans (borel_pull_boundary π q q (L.chain q) τ).symm
  obtain ⟨K,hK⟩ := borel_difference hvan π (fun q τ => Y q τ-V q τ) (fun τ => by
    obtain ⟨v,hv⟩ := L.vertex (π.app _ τ)
    exact ⟨(SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌),borelSimplex τ.2),v,
      congrArg (fun a : freeSimplicialChain (borelProduct F ⦋0⦌) 0 => Finsupp.single _ 1-a) hv⟩)
    (fun q hq τ => borel_sub_equation E A' q Y V (borelTautological_equation q) (hV q (by omega)) τ)
  let σ₀ : (monoidClassifying G) _⦋k+1⦌ := trivialClassifyingSimplex G ⦋k+1⦌
  let sndmap := freeSimplicialMap (simplicialProductSnd (SSet.stdSimplex.{0}.obj ⦋k+1⦌) (borelFiber F)) (k+1)
  refine ⟨fun τ => borelEval F c ⦋k+1⦌ (borelDefect L K τ),sndmap (L.chain (k+1) σ₀),
    fun r => borelFiberPart F k (k+1) (K k ((borelFiberInclusion G F).app _ r)),
    borelDefect_cocycle c hc L K hK,fun s => ?_⟩
  let t : E _⦋k+1⦌ := (borelFiberInclusion G F).app _ s
  change simplicialFreeEval c (sndmap (borelDefect L K t))=_
  refine congrArg (simplicialFreeEval c) ?_
  have h₁ : sndmap (Y (k+1) t)=Finsupp.single s 1 := by
    refine (freeSimplicialMap_single _ _ _ _).trans (congrArg (fun a => Finsupp.single a (1 : ℚ)) ?_)
    exact borelSimplex_borelValue s
  have h₂ : sndmap (V (k+1) t)=sndmap (L.chain (k+1) σ₀) := rfl
  refine (map_sub sndmap _ _).trans (congrArg₂ (fun a b : freeSimplicialChain (borelFiber F) (k+1) => a-b)
    ?_ ((borelDefect_face K t rfl).trans
      (borel_sum_faces (borelFiberInclusion G F) k
        (fun τ => borelFiberPart F k (k+1) (K k τ)) s)))
  exact (map_sub sndmap _ _).trans (congrArg₂ (fun a b => a-b) h₁ h₂)

theorem borel_fiber_class_ne_zero [PathConnectedSpace F] {k : ℕ} (hodd : Odd (k+1))
    (hvan : ∀ j, j+1<k+1 → IsZero ((freeSimplicialComplex (borelFiber F)).homology (j+1)))
    (c : simplicialCochains (borelFiber F) (k+1)) (hc : simplicialCoboundary c=0)
    (z : simplicialCycles (borelFiber F) (k+1)) (hz : simplicialFreeEval c z.1=1)
    (L : BorelLift (G := G) F (k+2)) :
    freeHomologyMap (borelFiberInclusion G F) (k+1)
      (chainClass (freeSimplicialComplex (borelFiber F)) (k+1) z)≠0 := by
  intro hzero
  obtain ⟨h,m,κ,hh,hval⟩ := borel_total_cocycle hvan c hc L
  let ι := borelFiberInclusion G F
  let p₀ : F := Classical.choice PathConnectedSpace.nonempty
  let dot : (borelFiber F) _⦋k+1⦌ := borelSimplex (ContinuousMap.const _ p₀)
  let dot' : (borelFiber F) _⦋k+2⦌ := borelSimplex (ContinuousMap.const _ p₀)
  let one : simplicialCochains (borelFiber F) (k+1) := fun _ => 1
  have heven : Even (k+2) := by
    obtain ⟨m,hm⟩ := hodd
    exact ⟨m+1,by omega⟩
  have face (i : Fin (k+3)) : (borelFiber F).δ i dot'=dot := borelSimplex_map _ _
  have hdot : freeSimplicialBoundary (borelFiber F) (k+1) (Finsupp.single dot' 1)=Finsupp.single dot 1 := by
    rw [freeSimplicialBoundary_single]
    simp only [face]
    rw [←Finset.sum_smul,Fin.sum_neg_one_pow,ite_eq_right,one_smul]
    rw [Nat.even_add_one,not_not]
    exact heven
  have hsum (w : freeSimplicialChain (borelFiber F) (k+1)) :
      simplicialFreeEval h (freeSimplicialMap ι (k+1) w)=
        simplicialFreeEval c (w-simplicialFreeEval one w • m-
          Finsupp.linearCombination ℚ κ (freeSimplicialBoundary (borelFiber F) k w)) := by
    induction w using Finsupp.induction_linear with
    | zero => simp only [map_zero,zero_smul,sub_zero]
    | add a b ha hb =>
      rw [map_add,map_add,ha,hb,←map_add]
      refine congrArg (simplicialFreeEval c) ?_
      rw [map_add,map_add,map_add,add_smul]
      abel
    | single s r =>
      have hs : (Finsupp.single s r : freeSimplicialChain (borelFiber F) (k+1))=r • Finsupp.single s 1 := by
        rw [Finsupp.smul_single_one]
      have h₁ : simplicialFreeEval h (freeSimplicialMap ι (k+1) (Finsupp.single s 1))=
          h (ι.app _ s) := by
        rw [freeSimplicialMap_single,simplicialFreeEval_single,one_mul]
      have h₂ : simplicialFreeEval one (Finsupp.single s (1 : ℚ) :
          freeSimplicialChain (borelFiber F) (k+1))=1 := by
        rw [simplicialFreeEval_single,one_mul]
      have h₃ : simplicialFreeEval h (freeSimplicialMap ι (k+1) (Finsupp.single s 1))=
          simplicialFreeEval c (Finsupp.single s 1-simplicialFreeEval one (Finsupp.single s 1) • m-
            Finsupp.linearCombination ℚ κ (freeSimplicialBoundary (borelFiber F) k (Finsupp.single s 1))) := by
        rw [h₁,h₂,one_smul]
        exact hval s
      rw [hs]
      simp only [map_smul,smul_assoc,←smul_sub]
      rw [h₃]
  let z₀ : freeSimplicialChain (borelFiber F) (k+1) := z.1
  let a := simplicialFreeEval one z₀
  let z' : freeSimplicialChain (borelFiber F) (k+1) := z₀-a • Finsupp.single dot 1
  have hzcycle : freeSimplicialBoundary (borelFiber F) k z₀=0 := by
    have h := LinearMap.mem_ker.mp z.2
    change (freeSimplicialComplex (borelFiber F)).d (k+1) k z.1=0 at h
    rw [freeSimplicialComplex_d] at h
    exact h
  have hz₀ : simplicialFreeEval c z₀=1 := hz
  have hz'b : freeSimplicialBoundary (borelFiber F) k z'=0 := by
    have h0 : freeSimplicialBoundary (borelFiber F) k (Finsupp.single dot 1)=0 := by
      rw [←hdot,freeSimplicialBoundary_sq_zero]
    change freeSimplicialBoundary (borelFiber F) k (z₀-a • Finsupp.single dot 1)=0
    rw [map_sub,map_smul,hzcycle,h0,smul_zero,sub_zero]
  have hz'a : simplicialFreeEval one z'=0 := by
    have h1 : simplicialFreeEval one (Finsupp.single dot (1 : ℚ) :
        freeSimplicialChain (borelFiber F) (k+1))=1 := by
      rw [simplicialFreeEval_single,one_mul]
    change simplicialFreeEval one (z₀-a • Finsupp.single dot 1)=0
    rw [map_sub,map_smul,h1,smul_eq_mul,mul_one,sub_self]
  have hz'c : simplicialFreeEval c z'=1 := by
    change simplicialFreeEval c (z₀-a • Finsupp.single dot 1)=1
    rw [map_sub,map_smul,←hdot,simplicialFreeEval_boundary c hc,smul_zero,sub_zero,hz₀]
  have hzz : freeSimplicialMap ι (k+1) z.1=freeSimplicialMap ι (k+1) z'+
      freeSimplicialBoundary (borelSpace G F) (k+1)
        (a • freeSimplicialMap ι (k+2) (Finsupp.single dot' 1)) := by
    rw [map_smul,freeSimplicialMap_boundary,hdot,←map_smul,←map_add]
    exact congrArg _ (sub_add_cancel _ _).symm
  have heval : simplicialFreeEval h (freeSimplicialMap ι (k+1) z.1)=1 := by
    rw [hzz,map_add,simplicialFreeEval_boundary h hh,add_zero,hsum,hz'a,zero_smul,sub_zero,hz'b,map_zero,
      sub_zero,hz'c]
  have hb : chainClass (freeSimplicialComplex (borelSpace G F)) (k+1) (simplicialCycleMap ι (k+1) z)=0 := by
    rw [simplicialCycleMap_class]
    exact hzero
  obtain ⟨b,hb⟩ := (chainClass_zero_iff_boundary _ _ _).mp hb
  change (freeSimplicialComplex (borelSpace G F)).d (k+2) (k+1) b=freeSimplicialMap ι (k+1) z.1 at hb
  rw [freeSimplicialComplex_d] at hb
  change freeSimplicialBoundary (borelSpace G F) (k+1) b=freeSimplicialMap ι (k+1) z.1 at hb
  have h₁ := (congrArg (simplicialFreeEval h) hb).trans heval
  exact zero_ne_one ((simplicialFreeEval_boundary h hh b).symm.trans h₁)

theorem exists_borelEuler [PathConnectedSpace F] (N : ℕ) (hN : Odd N)
    (hvan : ∀ j, j+1<N → IsZero ((freeSimplicialComplex (borelFiber F)).homology (j+1)))
    (z : simplicialCycles (borelFiber F) N)
    (φ : Module.Dual ℚ ((freeSimplicialComplex (borelFiber F)).homology N))
    (hz : φ (chainClass (freeSimplicialComplex (borelFiber F)) N z)=1)
    (hspan : ∀ x, x=φ x • chainClass (freeSimplicialComplex (borelFiber F)) N z) :
    ∃ e : simplicialFreeCohomology (monoidClassifying G) (N+1),
      (∀ (G' : Type) [TopologicalSpace G'] [Monoid G'] [ContinuousMul G'] (ρ : G' →ₜ* G) (p : F),
        (∀ g, ρ g • p=p) → ∀ x, e (freeHomologyMap (monoidClassifyingMap ρ) (N+1) x)=0) ∧
      (e=0 → freeHomologyMap (borelFiberInclusion G F) N
        (chainClass (freeSimplicialComplex (borelFiber F)) N z)≠0) := by
  obtain ⟨k,rfl⟩ : ∃ k, N=k+1 := ⟨N-1,by
    obtain ⟨m,hm⟩ := hN
    omega⟩
  let c := simplicialCohomologyRepresentative φ
  have hc : simplicialCoboundary c=0 := simplicialCohomologyRepresentative_cocycle φ
  have hcφ : simplicialFreeCohomologyClass c=φ := simplicialFreeCohomologyClass_representative φ
  have hzc : simplicialFreeEval c z.1=1 := by
    rw [←simplicialFreeCohomologyClass_eval c hc,hcφ,hz]
  have hspan' (x : (freeSimplicialComplex (borelFiber F)).homology (k+1)) :
      x=simplicialFreeCohomologyClass c x • chainClass (freeSimplicialComplex (borelFiber F)) (k+1) z := by
    rw [hcφ]
    exact hspan x
  obtain ⟨L⟩ := borel_lift_exists (G := G) (F := F) k hvan
  have hθ := borelObstruction_cocycle c hc L
  refine ⟨simplicialFreeCohomologyClass (borelObstruction F c L.chain),?_,?_⟩
  · intro G' _ _ _ ρ p hp x
    obtain ⟨η,hη⟩ := borelObstruction_pullback hvan c hc L G' ρ p hp
    obtain ⟨u,rfl⟩ := chainClass_surjective (freeSimplicialComplex (monoidClassifying G')) (k+2) x
    rw [←simplicialCycleMap_class,simplicialFreeCohomologyClass_eval _ hθ]
    have hpull (w : freeSimplicialChain (monoidClassifying G') (k+2)) :
        simplicialFreeEval (borelObstruction F c L.chain) (freeSimplicialMap (monoidClassifyingMap ρ) (k+2) w)=
          simplicialFreeEval (cochainPullback (monoidClassifyingMap ρ) (borelObstruction F c L.chain)) w := by
      induction w using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add,ha,hb]
      | single s r =>
        rw [freeSimplicialMap_single,simplicialFreeEval_single,simplicialFreeEval_single]
        rfl
    refine (hpull u.1).trans ?_
    rw [←simplicialFreeCohomologyClass_eval _ (cochainPullback_cocycle _ _ hθ),hη,simplicialClass_coboundary]
    rfl
  · intro he
    obtain ⟨η,hη'⟩ := simplicialRepresentative_difference _ hθ
    have hη : borelObstruction F c L.chain=simplicialCoboundary η := by
      rw [←hη',he]
      have h0 : simplicialCohomologyRepresentative
          (0 : simplicialFreeCohomology (monoidClassifying G) (k+2))=0 := rfl
      rw [h0,sub_zero]
    obtain ⟨L'⟩ := borel_lift_extend c hc z hzc hspan' L η hη
    exact borel_fiber_class_ne_zero hN hvan c hc z hzc L'

end Euler

end Novikov.PontryaginDef
