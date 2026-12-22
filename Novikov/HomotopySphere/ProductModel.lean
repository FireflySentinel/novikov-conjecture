module

public import Novikov.SmoothCobordism.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold)

variable {n : ℕ}

def timeCoordinate (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ => t

theorem timeCoordinate_apply_zero (v : EuclideanSpace ℝ (Fin 1)) : timeCoordinate (v 0) = v := by
  ext i
  rw [Subsingleton.elim i 0]
  rfl

def halfSpaceProdHomeomorph (n : ℕ) :
    ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1) ≃ₜ ManifoldHalfSpace (n + 1) :=
  show ((Fin n → ℝ) × EuclideanHalfSpace 1) ≃ₜ ManifoldHalfSpace (n + 1) from
  { toFun := fun p => ⟨Fin.cons (p.2.1 0) p.1, fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact p.2.2⟩
    invFun := fun q => (Fin.tail q.1, ⟨timeCoordinate (q.1 0), q.2 0 rfl⟩)
    left_inv := fun p => Prod.ext (by rfl) (Subtype.ext (timeCoordinate_apply_zero _))
    right_inv := fun q => Subtype.ext (Fin.cons_self_tail q.1)
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.finCons (A := fun _ => ℝ) ?_
        (continuous_fst : Continuous fun p : (Fin n → ℝ) × EuclideanHalfSpace 1 => p.1)) _
      exact (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
    continuous_invFun := by
      refine Continuous.prodMk (continuous_pi fun i =>
        (continuous_apply i.succ).comp continuous_subtype_val) (Continuous.subtype_mk ?_ _)
      exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ => (continuous_apply 0).comp continuous_subtype_val) }

def vectorProdLinearEquiv (n : ℕ) :
    ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.cons (p.2 0) p.1
      map_add' := fun p q => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c p => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      invFun := fun v => (Fin.tail v, timeCoordinate (v 0))
      left_inv := fun p => Prod.ext (by rfl) (timeCoordinate_apply_zero _)
      right_inv := fun v => Fin.cons_self_tail v }

theorem manifoldModel_halfSpaceProdHomeomorph
    (p : ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) :
    manifoldModel (n + 1) (halfSpaceProdHomeomorph n p) =
      vectorProdLinearEquiv n ((closedModel n).prod (𝓡∂ 1) p) :=
  rfl

theorem range_manifoldModel_succ (n : ℕ) :
    range (manifoldModel (n + 1)) =
      vectorProdLinearEquiv n '' range ((closedModel n).prod (𝓡∂ 1)) := by
  rw [← range_comp, ← (halfSpaceProdHomeomorph n).surjective.range_comp (manifoldModel (n + 1))]
  rfl

theorem manifoldModel_symm_vectorProdLinearEquiv {w : (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)}
    (hw : w ∈ range ((closedModel n).prod (𝓡∂ 1))) :
    (manifoldModel (n + 1)).symm (vectorProdLinearEquiv n w) =
      halfSpaceProdHomeomorph n (((closedModel n).prod (𝓡∂ 1)).symm w) := by
  obtain ⟨p, rfl⟩ := hw
  rw [← manifoldModel_halfSpaceProdHomeomorph, ModelWithCorners.left_inv,
    ModelWithCorners.left_inv]

section Product

variable (M : Type u) [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

@[implicit_reducible]
def productChartedSpaceHalfSpace : ChartedSpace (ManifoldHalfSpace (n + 1)) (M × I) where
  atlas := (fun e : OpenPartialHomeomorph (M × I) (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) =>
    e.transHomeomorph (halfSpaceProdHomeomorph n)) ''
      atlas (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) (M × I)
  chartAt x := (chartAt (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) x).transHomeomorph
    (halfSpaceProdHomeomorph n)
  mem_chart_source x := mem_chart_source (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) x
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas _ x)

theorem isManifold_productHalfSpace [IsManifold (closedModel n) ∞ M] :
    letI := productChartedSpaceHalfSpace (n := n) M
    IsManifold (manifoldModel (n + 1)) ∞ (M × I) := by
  let := productChartedSpaceHalfSpace (n := n) M
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨a, ha, rfl⟩ := he
  obtain ⟨b, hb, rfl⟩ := he'
  have hab := HasGroupoid.compatible (G := contDiffGroupoid ∞ ((closedModel n).prod (𝓡∂ 1))) ha hb
  have h := hab.1
  have hmaps : MapsTo (vectorProdLinearEquiv n).symm
      ((manifoldModel (n + 1)).symm ⁻¹'
          ((a.transHomeomorph (halfSpaceProdHomeomorph n)).symm ≫ₕ
            b.transHomeomorph (halfSpaceProdHomeomorph n)).source ∩
        range (manifoldModel (n + 1)))
      (((closedModel n).prod (𝓡∂ 1)).symm ⁻¹' (a.symm ≫ₕ b).source ∩
        range ((closedModel n).prod (𝓡∂ 1))) := by
    rintro v ⟨hv, hr⟩
    rw [range_manifoldModel_succ] at hr
    obtain ⟨w, hw, rfl⟩ := hr
    rw [ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨?_, hw⟩
    rw [mem_preimage, manifoldModel_symm_vectorProdLinearEquiv hw] at hv
    obtain ⟨h₁, h₂⟩ := hv
    refine ⟨?_, ?_⟩
    · simpa using h₁
    · simpa using h₂
  refine ((vectorProdLinearEquiv n).contDiff.comp_contDiffOn
    (h.comp (vectorProdLinearEquiv n).symm.contDiff.contDiffOn hmaps)).congr fun v hv => ?_
  obtain ⟨_, hr⟩ := hv
  rw [range_manifoldModel_succ] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  simp only [comp_apply, ContinuousLinearEquiv.symm_apply_apply,
    manifoldModel_symm_vectorProdLinearEquiv hw]
  change manifoldModel (n + 1) (halfSpaceProdHomeomorph n (b (a.symm
    ((halfSpaceProdHomeomorph n).symm (halfSpaceProdHomeomorph n
      (((closedModel n).prod (𝓡∂ 1)).symm w)))))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

def productCompactManifold [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [IsManifold (closedModel n) ∞ M] : CompactManifold.{u} (manifoldModel (n + 1)) where
  carrier := M × I
  charts := productChartedSpaceHalfSpace M
  smooth := isManifold_productHalfSpace M

def productEnd [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [IsManifold (closedModel n) ∞ M] (t : I) (x : M) :
    (productCompactManifold (n := n) M).carrier :=
  (x, t)

theorem isSmoothEmbedding_productEnd [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [IsManifold (closedModel n) ∞ M] (t : I) (φ : OpenPartialHomeomorph I (EuclideanHalfSpace 1))
    (hφ : chartAt (EuclideanHalfSpace 1) t = φ) (h0 : (φ t).1 0 = 0) :
    Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞
      (productEnd (n := n) M t) := by
  let := productChartedSpaceHalfSpace (n := n) M
  have := isManifold_productHalfSpace (n := n) M
  change Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞
    fun x : M => ((x, t) : M × I)
  refine ⟨?_, isEmbedding_prodMkLeft t⟩
  refine Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (by fun_prop)
    ((ContinuousLinearEquiv.prodComm ℝ (Fin n → ℝ) ℝ).trans
      (LinearEquiv.toContinuousLinearEquiv (Fin.consLinearEquiv ℝ fun _ : Fin (n + 1) => ℝ)))
    (chartAt (Fin n → ℝ) x) (chartAt (ManifoldHalfSpace (n + 1)) ((x, t) : M × I))
    (mem_chart_source _ x) (mem_chart_source (ManifoldHalfSpace (n + 1)) _)
    (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas _) fun w hw => ?_
  have hw' : w ∈ (chartAt (Fin n → ℝ) x).target := by
    simpa [OpenPartialHomeomorph.extend_target] using hw
  change manifoldModel (n + 1) (halfSpaceProdHomeomorph n
    (chartAt (Fin n → ℝ) x ((chartAt (Fin n → ℝ) x).symm w),
      chartAt (EuclideanHalfSpace 1) t t)) = Fin.cons 0 w
  rw [(chartAt (Fin n → ℝ) x).right_inv hw', hφ]
  change Fin.cons ((φ t).1 0) w = (Fin.cons 0 w : Fin (n + 1) → ℝ)
  rw [h0]

theorem boundary_productCompactManifold [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [IsManifold (closedModel n) ∞ M] :
    (manifoldModel (n + 1)).boundary (productCompactManifold (n := n) M) =
      (univ : Set M) ×ˢ ({⊥, ⊤} : Set I) := by
  refine Eq.trans ?_ (boundary_product (closedModel n) (M := M) (x := (0 : ℝ)) (y := 1))
  refine Set.ext fun p : M × I => ?_
  change manifoldModel (n + 1) (halfSpaceProdHomeomorph n
      (chartAt (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) p p)) ∈
        frontier (range (manifoldModel (n + 1))) ↔
    (closedModel n).prod (𝓡∂ 1) (chartAt (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) p p) ∈
      frontier (range ((closedModel n).prod (𝓡∂ 1)))
  rw [range_manifoldModel_succ, manifoldModel_halfSpaceProdHomeomorph]
  have h := (vectorProdLinearEquiv n).toHomeomorph.image_frontier
    (range ((closedModel n).prod (𝓡∂ 1)))
  change vectorProdLinearEquiv n '' _ = frontier (vectorProdLinearEquiv n '' _) at h
  rw [← h]
  exact (vectorProdLinearEquiv n).injective.mem_set_image

end Product

def endHomotopyEquiv (M : Type u) [TopologicalSpace M] (t : I) :
    ContinuousMap.HomotopyEquiv M (M × I) where
  toFun := ⟨fun x => (x, t), by fun_prop⟩
  invFun := ⟨Prod.fst, continuous_fst⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := ⟨{
    toFun := fun z => (z.2.1, ⟨(1 - (z.1 : ℝ)) * (t : ℝ) + (z.1 : ℝ) * (z.2.2 : ℝ),
      convex_Icc (0 : ℝ) 1 t.2 z.2.2.2 (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel 1 _)⟩)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => Prod.ext rfl (Subtype.ext (by simp))
    map_one_left := fun x => Prod.ext rfl (Subtype.ext (by simp)) }⟩

end Novikov.HomotopySphere
