module

public import OAI.CategoryTheory.Thomason.Gray.GrayMappingInterchangeEvaluation
public import OAI.CategoryTheory.Thomason.Simplicial.FixedInternalPathMaps
public import OAI.CategoryTheory.Thomason.Simplicial.HomotopyFiberPathEquivalence
public import OAI.CategoryTheory.Thomason.Simplicial.KanContractedFamilyLifting
public import OAI.CategoryTheory.Thomason.Simplicial.KanFiberComponentTransport
public import OAI.CategoryTheory.Thomason.Simplicial.KanRealizedEdgeComposition
public import OAI.CategoryTheory.Thomason.Simplicial.RealizationSubcomplexSemantics
public import OAI.CategoryTheory.Thomason.Simplicial.SingularKanComplex
public import OAI.CategoryTheory.Thomason.Simplicial.SingularPathSpaceAdjunction
public import OAI.CategoryTheory.Thomason.Simplicial.SubdivisionFaceImages
public import OAI.CategoryTheory.Thomason.Simplicial.TopologicalDeformationTransport
public import OAI.CategoryTheory.Thomason.Simplicial.TruncationQuotientComposition

@[expose] public section

namespace OAI

section

namespace Thomason.Construction.RealizedCube

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SSet.modelCategoryQuillen
open scoped Simplicial

noncomputable section

theorem finite_kan_cube_family_lift {A K E B : SSet.{0}} [K.Finite]
    (i : A ⟶ K) [Mono i] (p : E ⟶ B) [HomotopicalAlgebra.Fibration p]
    (n : ℕ) (f : K ⟶ E) (h : A ⊗ (obj n) ⟶ E)
    (b : K ⊗ (obj n) ⟶ B)
    (h₀ : productChosenVertex A (initialVertex n) ≫ h = i ≫ f)
    (hb : h ≫ p = i ▷ (obj n) ≫ b)
    (hf : f ≫ p = productChosenVertex K (initialVertex n) ≫ b) :
    ∃ (S : E.Subcomplex) (_ : SSet.Finite S.toSSet)
      (eS : K ⊗ (obj n) ⟶ S.toSSet)
      (fS : K ⟶ S.toSSet) (hS : A ⊗ (obj n) ⟶ S.toSSet),
      fS ≫ S.ι = f ∧ hS ≫ S.ι = h ∧
      productChosenVertex K (initialVertex n) ≫ eS = fS ∧
      i ▷ (obj n) ≫ eS = hS ∧ eS ≫ S.ι ≫ p = b := by
  obtain ⟨e, he₀, hei, hep⟩ := exists_kan_contracted_family_lift i p (initialVertex n) (initialContraction n)
    (initialContraction_stationary n) f h b h₀ hb hf
  have : (obj n).Finite := realizedCube_finite n
  let S := SSet.Subcomplex.range e
  let eS := SSet.Subcomplex.toRange e
  let fS := productChosenVertex K (initialVertex n) ≫ eS
  let hS := i ▷ (obj n) ≫ eS
  refine ⟨S, inferInstance, eS, fS, hS, ?_, ?_, rfl, rfl, ?_⟩
  · dsimp only [fS]
    rw [Category.assoc, SSet.Subcomplex.toRange_ι, he₀]
  · dsimp only [hS]
    rw [Category.assoc, SSet.Subcomplex.toRange_ι, hei]
  · rw [← Category.assoc, SSet.Subcomplex.toRange_ι, hep]

end

end Thomason.Construction.RealizedCube

end

section

namespace Thomason.Construction

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

noncomputable section

theorem realizedHomotopy_over {E F B : SSet.{0}} (p : E ⟶ B) (q : F ⟶ B)
    {f g : E ⟶ F} (H : SSet.Homotopy f g)
    (hH : H.h ≫ q = fst E Δ[1] ≫ p)
    (t : unitInterval) (x : SSet.toTop.obj E) :
    (SSet.toTop.map q).hom (RealizedCylinder.homotopy H (t,x)) =
      (SSet.toTop.map p).hom x := by
  rw [realizedHomotopy_apply]
  change (SSet.toTop.map H.h ≫ SSet.toTop.map q).hom
    ((RealizedCylinder.comparison E).hom (x,t)) = _
  rw [← SSet.toTop.map_comp, hH, SSet.toTop.map_comp]
  change (SSet.toTop.map p).hom ((SSet.toTop.map (fst E Δ[1])).hom
    ((RealizedCylinder.comparison E).hom (x,t))) = _
  rw [RealizedCylinder.comparison_first]

theorem realizedFiberMap_weak {E F B : SSet.{0}} (p : E ⟶ B) (q : F ⟶ B)
    (f : E ⟶ F) (g : F ⟶ E) (hf : f ≫ q = p) (hg : g ≫ p = q)
    (H : SSet.Homotopy (𝟙 E) (f ≫ g)) (K : SSet.Homotopy (𝟙 F) (g ≫ f))
    (hH : H.h ≫ p = fst E Δ[1] ≫ p)
    (hK : K.h ≫ q = fst F Δ[1] ≫ q) (b : SSet.toTop.obj B) :
    topologicalWeakEquivalences (continuousFiberMap (SSet.toTop.map p) (SSet.toTop.map q)
      b (SSet.toTop.map f) (by rw [← SSet.toTop.map_comp, hf])) := by
  let H' : (ContinuousMap.id (SSet.toTop.obj E)).Homotopy
      ((SSet.toTop.map g).hom.comp (SSet.toTop.map f).hom) := (RealizedCylinder.homotopy H).cast
    (by rw [SSet.toTop.map_id]; rfl) (by rw [SSet.toTop.map_comp]; rfl)
  let K' : (ContinuousMap.id (SSet.toTop.obj F)).Homotopy
      ((SSet.toTop.map f).hom.comp (SSet.toTop.map g).hom) := (RealizedCylinder.homotopy K).cast
    (by rw [SSet.toTop.map_id]; rfl) (by rw [SSet.toTop.map_comp]; rfl)
  exact continuousFiberMap_weak_of_over_equivalence _ _ b
    (SSet.toTop.map f) (SSet.toTop.map g)
    (by rw [← SSet.toTop.map_comp, hf]) (by rw [← SSet.toTop.map_comp, hg])
    H' K' (realizedHomotopy_over p p H hH) (realizedHomotopy_over q q K hK)

end

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

noncomputable section

def intervalEdge : SSet.Edge (initialSimplexVertex 1) (finalSimplexVertex 1) :=
  SSet.Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
    (by
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      apply DFunLike.ext
      intro j
      fin_cases j
      rfl)
    (by
      apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      apply DFunLike.ext
      intro j
      fin_cases j
      rfl)

theorem intervalEdge_time (t : unitInterval) :
    PrismBarycentric.realizationTime.hom (RealizationPrism.edgePath intervalEdge t) = t := by
  change PrismBarycentric.realizationTime.hom
    (RealizationPrism.simplexPoint (Δ[1] : SSet.{0})
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) (Convexity.StdSimplex.homeomorphI.symm t)) = t
  change PrismBarycentric.realizationTime.hom
    ((RealizationPrism.leg (Δ[1] : SSet.{0})
      (CostructuredArrow.mk (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 _))))).hom
      (ULift.up (Convexity.StdSimplex.homeomorphI.symm t))) = t
  rw [Equiv.symm_apply_apply]
  exact (PrismBarycentric.realizationTime_base _).trans
    (Convexity.StdSimplex.homeomorphI.apply_symm_apply t)

theorem realizationTime_injective : Function.Injective PrismBarycentric.realizationTime.hom := by
  intro x y h
  apply (SimplexCategory.mk 1).toTopHomeo.injective
  apply Convexity.StdSimplex.homeomorphI.injective
  exact h

theorem realizedCylinder_second {K : SSet.{0}} (x : SSet.toTop.obj K) (t : unitInterval) :
    (SSet.toTop.map (snd K (Δ[1] : SSet.{0}))).hom ((RealizedCylinder.comparison K).hom (x,t)) =
      RealizationPrism.edgePath intervalEdge t := by
  apply realizationTime_injective
  rw [RealizedCylinder.comparison_time, intervalEdge_time]

def realizedIntervalPath {B : SSet.{0}} (g : (Δ[1] : SSet.{0}) ⟶ B) :
    Path (RealizationPrism.vertexPoint B (g.app _ (initialSimplexVertex 1)))
      (RealizationPrism.vertexPoint B (g.app _ (finalSimplexVertex 1))) :=
  ((RealizationPrism.edgePath intervalEdge).map (SSet.toTop.map g).hom.continuous).cast
    (RealizationPrism.map_vertexPoint g _).symm (RealizationPrism.map_vertexPoint g _).symm

theorem realized_interval_homotopy_projection {K E B : SSet.{0}}
    (p : E ⟶ B) (g : (Δ[1] : SSet.{0}) ⟶ B) {f h : K ⟶ E}
    (H : SSet.Homotopy f h) (hH : H.h ≫ p = snd K Δ[1] ≫ g)
    (t : unitInterval) (x : SSet.toTop.obj K) :
    (SSet.toTop.map p).hom (RealizedCylinder.homotopy H (t,x)) = realizedIntervalPath g t := by
  rw [realizedHomotopy_apply]
  change (SSet.toTop.map H.h ≫ SSet.toTop.map p).hom
      ((RealizedCylinder.comparison K).hom (x,t)) = _
  rw [← SSet.toTop.map_comp, hH, SSet.toTop.map_comp]
  change (SSet.toTop.map g).hom
    ((SSet.toTop.map (snd K Δ[1])).hom ((RealizedCylinder.comparison K).hom (x,t))) = _
  rw [realizedCylinder_second]
  rfl

end

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory
open SSet.modelCategoryQuillen
open scoped Simplicial

noncomputable section

theorem realizedPointFiber_projection {E B : SSet.{0}} (p : E ⟶ B) (b : B _⦋0⦌)
    (z : SSet.toTop.obj (simplicialPointFiber p b).toSSet) :
    (SSet.toTop.map p).hom ((SSet.toTop.map (simplicialPointFiber p b).ι).hom z) =
      RealizationPrism.vertexPoint B b := by
  have h := congrArg (fun f => f.hom z) (SSet.toTop.congr_map (simplicialPointFiber_ι_comp p b))
  rw [SSet.toTop.map_comp] at h
  exact h.trans (RealizationPrism.realization_const b z)

def realizedPointFiberComparison {E B : SSet.{0}} (p : E ⟶ B) (b : B _⦋0⦌) :
    SSet.toTop.obj (simplicialPointFiber p b).toSSet ⟶
      continuousHomotopyFiber (SSet.toTop.map p) (RealizationPrism.vertexPoint B b) :=
  TopCat.ofHom {
    toFun z := ⟨⟨((SSet.toTop.map (simplicialPointFiber p b).ι).hom z,
      ContinuousMap.const _ (RealizationPrism.vertexPoint B b)),
      (realizedPointFiber_projection p b z).symm⟩, rfl⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact (SSet.toTop.map (simplicialPointFiber p b).ι).hom.continuous.prodMk continuous_const }

@[reassoc]
theorem realizedPointFiberComparison_retraction {E B : SSet.{0}} (p : E ⟶ B)
    (b : B _⦋0⦌) :
    realizedPointFiberComparison p b ≫
      continuousHomotopyFiberRetraction (SSet.toTop.map p) (RealizationPrism.vertexPoint B b) =
        SSet.toTop.map (simplicialPointFiber p b).ι := rfl

theorem kan_simplex_realizedPointFiberComparison_weak {E : SSet.{0}} (n : ℕ)
    (p : E ⟶ (Δ[n] : SSet.{0})) [HomotopicalAlgebra.Fibration p]
    (b : (Δ[n] : SSet.{0}) _⦋0⦌) :
    topologicalWeakEquivalences (realizedPointFiberComparison p b) := by
  have hr : topologicalWeakEquivalences
      (continuousHomotopyFiberRetraction (SSet.toTop.map p)
        (RealizationPrism.vertexPoint (Δ[n] : SSet.{0}) b)) :=
    homotopyEquiv_isWeakHomotopyEquivalence
      (simplexHomotopyFiberEquiv n (SSet.toTop.map p) _)
  apply topologicalWeakEquivalences.of_postcomp _ _ hr
  rw [realizedPointFiberComparison_retraction]
  exact kan_simplex_anyFiber_weak n p b

end

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory
open SSet.modelCategoryQuillen
open scoped Simplicial

noncomputable section

def realizedFiberAlongInterval {E B : SSet.{0}} (p : E ⟶ B)
    (g : (Δ[1] : SSet.{0}) ⟶ B) :
    SSet.toTop.obj (simplicialPointFiber p (g.app _ (initialSimplexVertex 1))).toSSet ⟶
      continuousHomotopyFiber (SSet.toTop.map p)
        (RealizationPrism.vertexPoint B (g.app _ (finalSimplexVertex 1))) :=
  homotopyFiberFromPath (SSet.toTop.map p)
    (SSet.toTop.map (simplicialPointFiber p (g.app _ (initialSimplexVertex 1))).ι)
    (realizedIntervalPath g) (realizedPointFiber_projection p _)

theorem kan_transport_homotopy_fiber {E B : SSet.{0}} (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] (g : (Δ[1] : SSet.{0}) ⟶ B) :
    ∃ t : (simplicialPointFiber p (g.app _ (initialSimplexVertex 1))).toSSet ⟶
        (simplicialPointFiber p (g.app _ (finalSimplexVertex 1))).toSSet,
      realizationWeakEquivalences t ∧
      Nonempty ((realizedFiberAlongInterval p g).hom.Homotopy
        (SSet.toTop.map t ≫ realizedPointFiberComparison p (g.app _ (finalSimplexVertex 1))).hom) := by
  obtain ⟨t, ht, H, hH⟩ := kan_interval_fiber_transport p g
  let R := RealizedCylinder.homotopy H
  have hR (s : unitInterval)
      (a : SSet.toTop.obj (simplicialPointFiber p (g.app _ (initialSimplexVertex 1))).toSSet) :
      (SSet.toTop.map p).hom (R (s,a)) = realizedIntervalPath g s :=
    realized_interval_homotopy_projection p g H hH s a
  let T := homotopyFiberLiftedPath (SSet.toTop.map p) R (realizedIntervalPath g) hR
  have he : homotopyFiberFromPath (SSet.toTop.map p)
      (SSet.toTop.map (t ≫ (simplicialPointFiber p (g.app _ (finalSimplexVertex 1))).ι))
      (Path.refl (RealizationPrism.vertexPoint B (g.app _ (finalSimplexVertex 1))))
      (fun a => (congrArg (SSet.toTop.map p).hom (R.apply_one a)).symm.trans
        ((hR 1 a).trans (realizedIntervalPath g).target)) =
      SSet.toTop.map t ≫ realizedPointFiberComparison p (g.app _ (finalSimplexVertex 1)) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change (SSet.toTop.map (t ≫ _)).hom z = _
      rw [SSet.toTop.map_comp]
      rfl
    · rfl
  refine ⟨t, ht, ⟨T.cast ?_ (congrArg TopCat.Hom.hom he)⟩⟩
  rfl

theorem kan_transport_homotopy_fiber_weak_iff {E B : SSet.{0}} (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] (g : (Δ[1] : SSet.{0}) ⟶ B) :
    topologicalWeakEquivalences (realizedFiberAlongInterval p g) ↔
      topologicalWeakEquivalences
        (realizedPointFiberComparison p (g.app _ (finalSimplexVertex 1))) := by
  obtain ⟨t, ht, ⟨H⟩⟩ := kan_transport_homotopy_fiber p g
  exact (isWeakHomotopyEquivalence_homotopy_iff H).trans
    (topologicalWeakEquivalences.precomp_iff _ _ ht)

end

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory
open SSet.modelCategoryQuillen
open scoped Simplicial

noncomputable section

def homotopyFiberFromPathHomotopy {A E B : TopCat.{0}} (p : E ⟶ B) (f : A ⟶ E)
    {x y : B} {γ δ : Path x y} (H : γ.Homotopy δ) (hf : ∀ a, p.hom (f.hom a) = x) :
    (homotopyFiberFromPath p f γ hf).hom.Homotopy
      (homotopyFiberFromPath p f δ hf).hom where
  toFun z := ⟨⟨(f.hom z.2, (H.eval z.1).toContinuousMap),
    (H.eval z.1).source.trans (hf z.2).symm⟩, (H.eval z.1).target⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.prodMk (by fun_prop)
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : (unitInterval × A) × unitInterval => H (z.1.1,z.2))
    fun_prop
  map_zero_left a := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (by rfl) ?_
    exact congrArg Path.toContinuousMap H.eval_zero
  map_one_left a := by
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (by rfl) ?_
    exact congrArg Path.toContinuousMap H.eval_one

theorem realizedFiberAlongInterval_append {E B : SSet.{0}} (p : E ⟶ B)
    (g : (Δ[1] : SSet.{0}) ⟶ B) :
    Nonempty ((realizedPointFiberComparison p (g.app _ (initialSimplexVertex 1)) ≫
      homotopyFiberPathTransport (SSet.toTop.map p) (realizedIntervalPath g)).hom.Homotopy
      (realizedFiberAlongInterval p g).hom) := by
  let x := RealizationPrism.vertexPoint B (g.app _ (initialSimplexVertex 1))
  let γ := realizedIntervalPath g
  have U : ((Path.refl x).trans γ).Homotopy γ := Path.Homotopy.reflTrans γ
  let H := homotopyFiberFromPathHomotopy (SSet.toTop.map p)
    (SSet.toTop.map (simplicialPointFiber p (g.app _ (initialSimplexVertex 1))).ι)
    U (realizedPointFiber_projection p _)
  refine ⟨H.cast ?_ rfl⟩
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext (by rfl) ?_
  rfl

theorem kan_fiber_comparison_weak_iff_of_interval {E B : SSet.{0}} (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] (g : (Δ[1] : SSet.{0}) ⟶ B) :
    topologicalWeakEquivalences
      (realizedPointFiberComparison p (g.app _ (initialSimplexVertex 1))) ↔
    topologicalWeakEquivalences
      (realizedPointFiberComparison p (g.app _ (finalSimplexVertex 1))) := by
  obtain ⟨H⟩ := realizedFiberAlongInterval_append p g
  have hγ := homotopyFiberPathTransport_weak (SSet.toTop.map p) (realizedIntervalPath g)
  exact (topologicalWeakEquivalences.postcomp_iff _ _ hγ).symm.trans
    ((isWeakHomotopyEquivalence_homotopy_iff H).trans
      (kan_transport_homotopy_fiber_weak_iff p g))

theorem kan_fiber_comparison_weak_iff_of_edge {E B : SSet.{0}} (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] {x y : B _⦋0⦌} (e : SSet.Edge x y) :
    topologicalWeakEquivalences (realizedPointFiberComparison p x) ↔
      topologicalWeakEquivalences (realizedPointFiberComparison p y) := by
  let g : (Δ[1] : SSet.{0}) ⟶ B := SSet.yonedaEquiv.symm e.edge
  have hi : g.app _ (initialSimplexVertex 1) = x := by
    dsimp only [g, initialSimplexVertex]
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    have hv : RealizationPrism.vertexOperator (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) := by
      apply SimplexCategory.Hom.ext
      apply DFunLike.ext
      intro j
      fin_cases j
      rfl
    rw [hv]
    exact e.src_eq
  have ht : g.app _ (finalSimplexVertex 1) = y := by
    dsimp only [g, finalSimplexVertex]
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    have hv : RealizationPrism.vertexOperator (Fin.last 1) = SimplexCategory.δ (0 : Fin 2) := by
      apply SimplexCategory.Hom.ext
      apply DFunLike.ext
      intro j
      fin_cases j
      rfl
    rw [hv]
    exact e.tgt_eq
  have h := kan_fiber_comparison_weak_iff_of_interval p g
  rw [hi, ht] at h
  exact h

theorem kan_fiber_comparison_weak_iff_of_realization_path {E B : SSet.{0}} (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] {x y : B _⦋0⦌}
    (h : Path (RealizationPrism.vertexPoint B x) (RealizationPrism.vertexPoint B y)) :
    topologicalWeakEquivalences (realizedPointFiberComparison p x) ↔
      topologicalWeakEquivalences (realizedPointFiberComparison p y) := by
  have hz := RealizationPrism.edge_zigzag_of_realization_path h
  clear h
  induction hz with
  | rel a b h => exact kan_fiber_comparison_weak_iff_of_edge p (Classical.choice h)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory
open SSet.modelCategoryQuillen
open scoped Simplicial

noncomputable section

theorem realizedVertexSubcomplex_range (B : SSet.{0}) (b : B _⦋0⦌) :
    Set.range (SSet.toTop.map (SSet.Subcomplex.ofSimplex b).ι).hom =
      {RealizationPrism.vertexPoint B b} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    rw [SSet.Subcomplex.ofSimplex_ι, RealizationPrism.realization_const]
    exact Set.mem_singleton _
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    let a : (SSet.Subcomplex.ofSimplex b).toSSet _⦋0⦌ :=
      ⟨b, SSet.Subcomplex.mem_ofSimplex_obj b⟩
    refine ⟨RealizationPrism.vertexPoint _ a, ?_⟩
    exact RealizationPrism.map_vertexPoint _ a

def realizedPointFiberHomeomorph {E B : SSet.{0}} (p : E ⟶ B) (b : B _⦋0⦌) :
    SSet.toTop.obj (simplicialPointFiber p b).toSSet ≃ₜ
      {x : SSet.toTop.obj E // (SSet.toTop.map p).hom x = RealizationPrism.vertexPoint B b} :=
  (RealizationPrism.preimageHomeomorph p (SSet.Subcomplex.ofSimplex b)).trans
    (Homeomorph.setCongr (by
      ext x
      rw [Set.mem_preimage, realizedVertexSubcomplex_range, Set.mem_singleton_iff]
      rfl))

theorem realizedPointFiberHomeomorph_val {E B : SSet.{0}} (p : E ⟶ B) (b : B _⦋0⦌)
    (x : SSet.toTop.obj (simplicialPointFiber p b).toSSet) :
    (realizedPointFiberHomeomorph p b x).val =
      (SSet.toTop.map (simplicialPointFiber p b).ι).hom x := rfl

def continuousPointFiberComparison {X Y : TopCat.{0}} (p : X ⟶ Y) (b : Y) :
    TopCat.of {x : X // p.hom x = b} ⟶ continuousHomotopyFiber p b :=
  TopCat.ofHom {
    toFun x := ⟨⟨(x.val, ContinuousMap.const _ b), x.property.symm⟩, rfl⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact continuous_subtype_val.prodMk continuous_const }

theorem realizedPointFiberComparison_homeomorph {E B : SSet.{0}} (p : E ⟶ B)
    (b : B _⦋0⦌) :
    (TopCat.isoOfHomeo (realizedPointFiberHomeomorph p b)).hom ≫
      continuousPointFiberComparison (SSet.toTop.map p) (RealizationPrism.vertexPoint B b) =
        realizedPointFiberComparison p b := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  rfl

theorem kan_simplex_continuousPointFiberComparison_weak {E : SSet.{0}} (n : ℕ)
    (p : E ⟶ (Δ[n] : SSet.{0})) [HomotopicalAlgebra.Fibration p]
    (b : (Δ[n] : SSet.{0}) _⦋0⦌) :
    topologicalWeakEquivalences
      (continuousPointFiberComparison (SSet.toTop.map p) (RealizationPrism.vertexPoint _ b)) := by
  apply (topologicalWeakEquivalences.cancel_left_of_respectsIso
    (TopCat.isoOfHomeo (realizedPointFiberHomeomorph p b)).hom _).mp
  rw [realizedPointFiberComparison_homeomorph]
  exact kan_simplex_realizedPointFiberComparison_weak n p b

end

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory

noncomputable section

@[reassoc] theorem continuousPointFiberComparison_naturality {X Y A B : TopCat.{0}}
    (p : X ⟶ A) (q : Y ⟶ B) (f : X ⟶ Y) (g : A ⟶ B)
    (h : f ≫ q = p ≫ g) (b : A) :
    continuousFiberBaseChangeMap p q f g h b ≫
        continuousPointFiberComparison q (g.hom b) =
      continuousPointFiberComparison p b ≫ continuousHomotopyFiberMap p q f g h b := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply ContinuousMap.ext
    intro t
    rfl

theorem continuousFiberBaseChange_weak_iff_homotopyFiberMap {X Y A B : TopCat.{0}}
    (p : X ⟶ A) (q : Y ⟶ B) (f : X ⟶ Y) (g : A ⟶ B)
    (h : f ≫ q = p ≫ g) (b : A)
    (hp : topologicalWeakEquivalences (continuousPointFiberComparison p b))
    (hq : topologicalWeakEquivalences (continuousPointFiberComparison q (g.hom b))) :
    topologicalWeakEquivalences (continuousFiberBaseChangeMap p q f g h b) ↔
      topologicalWeakEquivalences (continuousHomotopyFiberMap p q f g h b) := by
  have he := congrArg
    (fun k : continuousFiber p b ⟶ continuousHomotopyFiber q (g.hom b) =>
      topologicalWeakEquivalences k)
    (continuousPointFiberComparison_naturality p q f g h b)
  constructor
  · intro hf
    apply topologicalWeakEquivalences.of_precomp _ _ hp
    exact he.mp (topologicalWeakEquivalences.comp_mem _ _ hf hq)
  · intro hf
    apply topologicalWeakEquivalences.of_postcomp _ _ hq
    exact he.mpr (topologicalWeakEquivalences.comp_mem _ _ hp hf)

end

end Thomason.Construction

end

section

namespace Thomason.Construction.RealizedCube

open CategoryTheory CategoryTheory.Limits
open SSet.modelCategoryQuillen
open scoped Simplicial

noncomputable section

theorem kan_realizedPointFiberComparison_weak {E : SSet.{0}} (n : ℕ)
    (p : E ⟶ obj n) [HomotopicalAlgebra.Fibration p] (b : (obj n) _⦋0⦌) :
    topologicalWeakEquivalences (realizedPointFiberComparison p b) := by
  have hr : topologicalWeakEquivalences
      (continuousHomotopyFiberRetraction (SSet.toTop.map p)
        (RealizationPrism.vertexPoint (obj n) b)) :=
    homotopyEquiv_isWeakHomotopyEquivalence (homotopyFiberEquiv n (SSet.toTop.map p) _)
  apply topologicalWeakEquivalences.of_postcomp _ _ hr
  rw [realizedPointFiberComparison_retraction]
  exact kan_any_fiber_weak n p b

theorem kan_continuousPointFiberComparison_weak {E : SSet.{0}} (n : ℕ)
    (p : E ⟶ obj n) [HomotopicalAlgebra.Fibration p] (b : (obj n) _⦋0⦌) :
    topologicalWeakEquivalences
      (continuousPointFiberComparison (SSet.toTop.map p) (RealizationPrism.vertexPoint _ b)) := by
  apply (topologicalWeakEquivalences.cancel_left_of_respectsIso
    (TopCat.isoOfHomeo (realizedPointFiberHomeomorph p b)).hom _).mp
  rw [realizedPointFiberComparison_homeomorph]
  exact kan_realizedPointFiberComparison_weak n p b

theorem kan_baseChange_weak {E : SSet.{0}} (n m : ℕ)
    (p : E ⟶ obj n) [HomotopicalAlgebra.Fibration p] (g : obj m ⟶ obj n) :
    realizationWeakEquivalences (pullback.fst p g) := by
  have : HomotopicalAlgebra.Fibration (pullback.snd p g) := kan_pullback_snd_fibration p g
  have hi : realizationWeakEquivalences (pointFiberToPullback p g (finalVertex m)) := by
    rw [← simplicialPointFiberBaseChangeIso_hom_ι]
    exact realizationWeakEquivalences.comp_mem _ _
      (realizationWeakEquivalences.of_isIso _) (kan_any_fiber_weak m _ _)
  apply realizationWeakEquivalences.of_precomp (pointFiberToPullback p g (finalVertex m)) _ hi
  rw [pointFiberToPullback_fst]
  exact kan_any_fiber_weak n p _

def homotopyFiberMap {E : SSet.{0}} (n m : ℕ)
    (p : E ⟶ obj n) (g : obj m ⟶ obj n) (b : SSet.toTop.obj (obj m)) :
    continuousHomotopyFiber (SSet.toTop.map (pullback.snd p g)) b ⟶
      continuousHomotopyFiber (SSet.toTop.map p) ((SSet.toTop.map g).hom b) :=
  continuousHomotopyFiberMap _ _ (SSet.toTop.map (pullback.fst p g)) (SSet.toTop.map g)
    (by rw [← SSet.toTop.map_comp, pullback.condition, SSet.toTop.map_comp]) b

theorem homotopyFiberMap_weak {E : SSet.{0}} (n m : ℕ)
    (p : E ⟶ obj n) [HomotopicalAlgebra.Fibration p] (g : obj m ⟶ obj n)
    (b : SSet.toTop.obj (obj m)) :
    topologicalWeakEquivalences (homotopyFiberMap n m p g b) := by
  apply continuousHomotopyFiberMap_weak
  · exact homotopyEquiv_isWeakHomotopyEquivalence (homotopyFiberEquiv m _ _)
  · exact homotopyEquiv_isWeakHomotopyEquivalence (homotopyFiberEquiv n _ _)
  · exact kan_baseChange_weak n m p g

end

end Thomason.Construction.RealizedCube

end

section

namespace Thomason.Construction.RealizedCube

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SSet.modelCategoryQuillen
open scoped Simplicial

noncomputable section

theorem realizedProductCubeFiberInclusion_weak (F : SSet.{0}) (n : ℕ)
    (b : SSet.toTop.obj (obj n)) :
    topologicalWeakEquivalences (continuousFiberInclusion
      (SSet.toTop.map (snd F (obj n))) b) := by
  have := realizationProductComparison_cube_isIso F n
  exact continuousFiberInclusion_weak_of_iso _
    (continuousProductProjection (SSet.toTop.obj F) (SSet.toTop.obj (obj n))) b
    (asIso (realizationProductComparison F (obj n))) rfl
    (homotopyEquiv_isWeakHomotopyEquivalence
      (continuousProductFiberEquiv _ _ b (pointInterpolation n)
        (pointInterpolation_zero n) (pointInterpolation_one n)))

theorem kan_cube_continuousFiberInclusion_weak {E : SSet.{0}} (n : ℕ)
    (p : E ⟶ (obj n)) [HomotopicalAlgebra.Fibration p]
    (b : SSet.toTop.obj (obj n)) :
    topologicalWeakEquivalences (continuousFiberInclusion (SSet.toTop.map p) b) := by
  obtain ⟨q, s, hq, hs, _, _, H, T, hH, hT⟩ := kan_contracted_base_trivialization (initialVertex n) (initialContraction n)
    (initialContraction_stationary n) p
  let F := (simplicialPointFiber p (initialVertex n)).toSSet
  have hqW := (simplicial_homotopy_inverse_weak_pair q s H T).1
  have hqF := realizedFiberMap_weak p (snd F (obj n)) q s hq hs H T hH hT b
  have hprod := realizedProductCubeFiberInclusion_weak F n b
  apply topologicalWeakEquivalences.of_postcomp _ (SSet.toTop.map q) hqW
  rw [← continuousFiberMap_inclusion (SSet.toTop.map p)
    (SSet.toTop.map (snd F (obj n))) b (SSet.toTop.map q)
    (by rw [← SSet.toTop.map_comp, hq])]
  exact topologicalWeakEquivalences.comp_mem _ _ hqF hprod

theorem kan_cube_allPointFiberComparison_weak {E : SSet.{0}} (n : ℕ)
    (p : E ⟶ (obj n)) [HomotopicalAlgebra.Fibration p]
    (b : SSet.toTop.obj (obj n)) :
    topologicalWeakEquivalences (continuousPointFiberComparison (SSet.toTop.map p) b) := by
  have hr : topologicalWeakEquivalences
      (continuousHomotopyFiberRetraction (SSet.toTop.map p) b) :=
    homotopyEquiv_isWeakHomotopyEquivalence (homotopyFiberEquiv n _ b)
  apply topologicalWeakEquivalences.of_postcomp _ _ hr
  exact kan_cube_continuousFiberInclusion_weak n p b

end

end Thomason.Construction.RealizedCube

end

section

namespace Thomason.Construction.RealizedCube

open CategoryTheory CategoryTheory.Limits
open SSet.modelCategoryQuillen
open scoped Simplicial

noncomputable section

theorem kan_cube_continuousFiberBaseChange_weak {E : SSet.{0}} (n m : ℕ)
    (p : E ⟶ (obj n)) [HomotopicalAlgebra.Fibration p]
    (g : (obj m) ⟶ obj n) (b : SSet.toTop.obj (obj m)) :
    topologicalWeakEquivalences (continuousFiberBaseChangeMap
      (SSet.toTop.map (pullback.snd p g)) (SSet.toTop.map p)
      (SSet.toTop.map (pullback.fst p g)) (SSet.toTop.map g)
      (by rw [← SSet.toTop.map_comp, pullback.condition, SSet.toTop.map_comp]) b) := by
  have : HomotopicalAlgebra.Fibration (pullback.snd p g) := kan_pullback_snd_fibration p g
  exact continuousFiberBaseChangeMap_weak _ _ _ _ _ b
    (kan_baseChange_weak n m p g)
    (kan_cube_continuousFiberInclusion_weak m (pullback.snd p g) b)
    (kan_cube_continuousFiberInclusion_weak n p _)

end

end Thomason.Construction.RealizedCube

end

section

namespace Thomason.Construction

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SSet.modelCategoryQuillen
open scoped Simplicial

noncomputable section

def continuousProductFiberHomeomorph (X B : TopCat.{0}) (b : B) :
    continuousFiber (continuousProductProjection X B) b ≃ₜ X where
  toFun z := z.val.1
  invFun x := ⟨(x, b), rfl⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl z.property.symm
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

theorem realizedFiniteContractedProductFiberInclusion_weak
    (F B : SSet.{0}) [B.Finite] (v : B _⦋0⦌)
    (C : SSet.Homotopy (SSet.const v) (𝟙 B))
    (hC : ∀ L : SSet.{0}, (SSet.const (X := L) v) ▷ Δ[1] ≫ C.h =
      fst L Δ[1] ≫ SSet.const v)
    (b : SSet.toTop.obj B) :
    topologicalWeakEquivalences (continuousFiberInclusion
      (SSet.toTop.map (snd F B)) b) := by
  let := realizationProductComparison_finite_isIso F B
  have hj := anodyne_realization_weak (productChosenVertex F v)
    (productChosenVertex_anodyne F v C hC)
  have hfst : realizationWeakEquivalences (fst F B) := by
    apply realizationWeakEquivalences.of_precomp (productChosenVertex F v) _ hj
    rw [show productChosenVertex F v ≫ fst F B = 𝟙 F from lift_fst _ _]
    exact realizationWeakEquivalences.id_mem F
  let π : TopCat.of (SSet.toTop.obj F × SSet.toTop.obj B) ⟶ SSet.toTop.obj F :=
    TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  have hπ : topologicalWeakEquivalences π := by
    apply topologicalWeakEquivalences.of_precomp (realizationProductComparison F B) π
      (topologicalWeakEquivalences.of_isIso _)
    exact hfst
  have hι : topologicalWeakEquivalences (continuousFiberInclusion
      (continuousProductProjection (SSet.toTop.obj F) (SSet.toTop.obj B)) b) := by
    apply topologicalWeakEquivalences.of_postcomp _ π hπ
    exact homotopyEquiv_isWeakHomotopyEquivalence
      (continuousProductFiberHomeomorph (SSet.toTop.obj F) (SSet.toTop.obj B) b).toHomotopyEquiv
  exact continuousFiberInclusion_weak_of_iso _
    (continuousProductProjection (SSet.toTop.obj F) (SSet.toTop.obj B)) b
    (asIso (realizationProductComparison F B)) rfl hι

theorem kan_finite_contracted_continuousFiberInclusion_weak
    {E B : SSet.{0}} [B.Finite] (v : B _⦋0⦌)
    (C : SSet.Homotopy (SSet.const v) (𝟙 B))
    (hC : ∀ L : SSet.{0}, (SSet.const (X := L) v) ▷ Δ[1] ≫ C.h =
      fst L Δ[1] ≫ SSet.const v)
    (p : E ⟶ B) [HomotopicalAlgebra.Fibration p] (b : SSet.toTop.obj B) :
    topologicalWeakEquivalences (continuousFiberInclusion (SSet.toTop.map p) b) := by
  obtain ⟨q, s, hq, hs, _, _, H, T, hH, hT⟩ :=
    kan_contracted_base_trivialization v C hC p
  let F := (simplicialPointFiber p v).toSSet
  have hqW := (simplicial_homotopy_inverse_weak_pair q s H T).1
  have hqF := realizedFiberMap_weak p (snd F B) q s hq hs H T hH hT b
  have hprod := realizedFiniteContractedProductFiberInclusion_weak F B v C hC b
  apply topologicalWeakEquivalences.of_postcomp _ (SSet.toTop.map q) hqW
  rw [← continuousFiberMap_inclusion (SSet.toTop.map p)
    (SSet.toTop.map (snd F B)) b (SSet.toTop.map q)
    (by rw [← SSet.toTop.map_comp, hq])]
  exact topologicalWeakEquivalences.comp_mem _ _ hqF hprod

theorem kan_finite_contracted_simplicialFiberInclusion_weak
    {E B : SSet.{0}} [B.Finite] (v : B _⦋0⦌)
    (C : SSet.Homotopy (SSet.const v) (𝟙 B))
    (hC : ∀ L : SSet.{0}, (SSet.const (X := L) v) ▷ Δ[1] ≫ C.h =
      fst L Δ[1] ≫ SSet.const v)
    (p : E ⟶ B) [HomotopicalAlgebra.Fibration p] (b : B _⦋0⦌) :
    realizationWeakEquivalences (simplicialPointFiber p b).ι := by
  have h := kan_finite_contracted_continuousFiberInclusion_weak v C hC p
    (RealizationPrism.vertexPoint B b)
  exact topologicalWeakEquivalences.comp_mem
    (TopCat.isoOfHomeo (realizedPointFiberHomeomorph p b)).hom
    (continuousFiberInclusion (SSet.toTop.map p) (RealizationPrism.vertexPoint B b))
    (topologicalWeakEquivalences.of_isIso _) h

end

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open SSet.modelCategoryQuillen
open scoped Simplicial

noncomputable section

theorem kan_finite_contracted_baseChange_weak
    {E B D : SSet.{0}} [B.Finite] [D.Finite]
    (v : B _⦋0⦌) (w : D _⦋0⦌)
    (C : SSet.Homotopy (SSet.const v) (𝟙 B))
    (T : SSet.Homotopy (SSet.const w) (𝟙 D))
    (hC : ∀ L : SSet.{0}, (SSet.const (X := L) v) ▷ Δ[1] ≫ C.h =
      fst L Δ[1] ≫ SSet.const v)
    (hT : ∀ L : SSet.{0}, (SSet.const (X := L) w) ▷ Δ[1] ≫ T.h =
      fst L Δ[1] ≫ SSet.const w)
    (p : E ⟶ B) [HomotopicalAlgebra.Fibration p] (g : D ⟶ B) :
    realizationWeakEquivalences (pullback.fst p g) := by
  have : HomotopicalAlgebra.Fibration (pullback.snd p g) :=
    kan_pullback_snd_fibration p g
  have hsource := kan_finite_contracted_simplicialFiberInclusion_weak w T hT
    (pullback.snd p g) w
  have htarget := kan_finite_contracted_simplicialFiberInclusion_weak v C hC p
    (g.app _ w)
  have he : realizationWeakEquivalences (pointFiberToPullback p g w) := by
    rw [← simplicialPointFiberBaseChangeIso_hom_ι]
    exact realizationWeakEquivalences.comp_mem _ _
      (realizationWeakEquivalences.of_isIso _) hsource
  apply realizationWeakEquivalences.of_precomp (pointFiberToPullback p g w) _ he
  rw [pointFiberToPullback_fst]
  exact htarget

theorem kan_finite_contracted_continuousFiberBaseChange_weak
    {E B D : SSet.{0}} [B.Finite] [D.Finite]
    (v : B _⦋0⦌) (w : D _⦋0⦌)
    (C : SSet.Homotopy (SSet.const v) (𝟙 B))
    (T : SSet.Homotopy (SSet.const w) (𝟙 D))
    (hC : ∀ L : SSet.{0}, (SSet.const (X := L) v) ▷ Δ[1] ≫ C.h =
      fst L Δ[1] ≫ SSet.const v)
    (hT : ∀ L : SSet.{0}, (SSet.const (X := L) w) ▷ Δ[1] ≫ T.h =
      fst L Δ[1] ≫ SSet.const w)
    (p : E ⟶ B) [HomotopicalAlgebra.Fibration p] (g : D ⟶ B)
    (b : SSet.toTop.obj D) :
    topologicalWeakEquivalences (continuousFiberBaseChangeMap
      (SSet.toTop.map (pullback.snd p g)) (SSet.toTop.map p)
      (SSet.toTop.map (pullback.fst p g)) (SSet.toTop.map g)
      (by rw [← SSet.toTop.map_comp, pullback.condition, SSet.toTop.map_comp]) b) := by
  have : HomotopicalAlgebra.Fibration (pullback.snd p g) :=
    kan_pullback_snd_fibration p g
  exact continuousFiberBaseChangeMap_weak _ _ _ _ _ b
    (kan_finite_contracted_baseChange_weak v w C T hC hT p g)
    (kan_finite_contracted_continuousFiberInclusion_weak w T hT (pullback.snd p g) b)
    (kan_finite_contracted_continuousFiberInclusion_weak v C hC p _)

end

end Thomason.Construction

end

section

namespace Thomason.Construction

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SSet.modelCategoryQuillen
open scoped Simplicial

noncomputable section

theorem realizedProductSimplexFiberInclusion_weak (F : SSet.{0}) (n : ℕ)
    (b : SSet.toTop.obj (Δ[n] : SSet.{0})) :
    topologicalWeakEquivalences (continuousFiberInclusion
      (SSet.toTop.map (snd F (Δ[n] : SSet.{0}))) b) := by
  have := realizationProductComparison_simplex_isIso F n
  exact continuousFiberInclusion_weak_of_iso _
    (continuousProductProjection (SSet.toTop.obj F) (SSet.toTop.obj (Δ[n] : SSet.{0}))) b
    (asIso (realizationProductComparison F (Δ[n] : SSet.{0}))) rfl
    (continuousProductSimplexFiberInclusion_weak _ n b)

theorem kan_simplex_continuousFiberInclusion_weak {E : SSet.{0}} (n : ℕ)
    (p : E ⟶ (Δ[n] : SSet.{0})) [HomotopicalAlgebra.Fibration p]
    (b : SSet.toTop.obj (Δ[n] : SSet.{0})) :
    topologicalWeakEquivalences (continuousFiberInclusion (SSet.toTop.map p) b) := by
  obtain ⟨q, s, hq, hs, _, _, H, T, hH, hT⟩ := kan_simplex_fibrewise_trivialization n p
  let F := (simplicialPointFiber p (initialSimplexVertex n)).toSSet
  have hqW := (simplicial_homotopy_inverse_weak_pair q s H T).1
  have hqF := realizedFiberMap_weak p (snd F (Δ[n] : SSet.{0})) q s hq hs H T hH hT b
  have hprod := realizedProductSimplexFiberInclusion_weak F n b
  apply topologicalWeakEquivalences.of_postcomp _ (SSet.toTop.map q) hqW
  rw [← continuousFiberMap_inclusion (SSet.toTop.map p)
    (SSet.toTop.map (snd F (Δ[n] : SSet.{0}))) b (SSet.toTop.map q)
    (by rw [← SSet.toTop.map_comp, hq])]
  exact topologicalWeakEquivalences.comp_mem _ _ hqF hprod

theorem kan_simplex_allPointFiberComparison_weak {E : SSet.{0}} (n : ℕ)
    (p : E ⟶ (Δ[n] : SSet.{0})) [HomotopicalAlgebra.Fibration p]
    (b : SSet.toTop.obj (Δ[n] : SSet.{0})) :
    topologicalWeakEquivalences (continuousPointFiberComparison (SSet.toTop.map p) b) := by
  have hr : topologicalWeakEquivalences
      (continuousHomotopyFiberRetraction (SSet.toTop.map p) b) :=
    homotopyEquiv_isWeakHomotopyEquivalence (simplexHomotopyFiberEquiv n _ b)
  apply topologicalWeakEquivalences.of_postcomp _ _ hr
  exact kan_simplex_continuousFiberInclusion_weak n p b

end

end Thomason.Construction

end

end OAI
