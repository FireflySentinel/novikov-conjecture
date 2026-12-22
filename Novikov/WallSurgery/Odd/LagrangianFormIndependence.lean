module

public import Novikov.WallSurgery.Odd.LagrangianFormCoefficient
public import Novikov.WallSurgery.Odd.LagrangianEvenNumberCover

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover EquivariantChains toEquivariant
  single_smul_chains)
open Novikov.SmoothCobordism (HandleSphere)

universe u

section Layer

variable {T X : Type u} [TopologicalSpace T] [TopologicalSpace X] {Z : Type*} [TopologicalSpace Z]
  {S : Type} [TopologicalSpace S]

def layerCochain (c : C(S, X)) (hc : IsEmbedding c) (pr : C(S, Z)) {k : ℕ}
    (μ : Cochain ℤ Z k) : Chains ℤ X k →ₗ[ℤ] ℤ := by
  classical
  exact linearExtend fun σ =>
    if h : ∀ t, σ t ∈ range c then
      μ (generator (pr.comp ((⟨hc.toHomeomorph.symm, hc.toHomeomorph.symm.continuous⟩ :
        C(range c, S)).comp ⟨fun t => ⟨σ t, h t⟩, σ.continuous.subtype_mk _⟩)))
    else 0

theorem layerCochain_generator_of_notMem {c : C(S, X)} {hc : IsEmbedding c} {pr : C(S, Z)}
    {k : ℕ} {μ : Cochain ℤ Z k} {σ : SingularSimplex X k} (h : ¬∀ t, σ t ∈ range c) :
    layerCochain c hc pr μ (generator σ) = 0 := by
  classical
  unfold layerCochain
  rw [linearExtend_generator]
  exact dite_eq_right h

theorem layerCochain_push {c : C(S, X)} {hc : IsEmbedding c} {pr : C(S, Z)} {k : ℕ}
    {μ : Cochain ℤ Z k} (w : Chains ℤ S k) :
    layerCochain c hc pr μ (push ℤ c k w) = μ (push ℤ pr k w) := by
  classical
  refine LinearMap.congr_fun (show (layerCochain c hc pr μ).comp (push ℤ c k) =
    μ.comp (push ℤ pr k) from hom_ext fun τ => ?_) w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, push_generator, push_generator]
  unfold layerCochain
  rw [linearExtend_generator]
  refine (dite_eq_left (fun t => mem_range_self (τ t))).trans ?_
  refine congrArg (fun a => μ (generator (pr.comp a))) (ContinuousMap.ext fun t => ?_)
  change hc.toHomeomorph.symm ⟨c (τ t), _⟩ = τ t
  exact hc.toHomeomorph.symm_apply_apply (τ t)

theorem layerCochain_eq_zero_of_disjoint {c : C(S, X)} {hc : IsEmbedding c} {pr : C(S, Z)}
    {k : ℕ} {μ : Cochain ℤ Z k} {B : Set X} (hB : Disjoint B (range c)) {x : Chains ℤ X k}
    (hx : x ∈ supportedIn ℤ B k) : layerCochain c hc pr μ x = 0 := by
  have h : supportedIn ℤ B k ≤ LinearMap.ker (layerCochain c hc pr μ) := by
    refine supported_le fun σ hσ => ?_
    exact layerCochain_generator_of_notMem fun h =>
      Set.disjoint_left.1 hB (hσ (vertex 0)) (h (vertex 0))
  exact h hx

theorem layerCochain_boundary {c : C(S, X)} {hc : IsEmbedding c} {pr : C(S, Z)}
    {k : ℕ} {μ : Cochain ℤ Z k} (hμ : μ ∘ₗ boundary ℤ k = 0) {B O : Set X} (hO : IsOpen O)
    (hcl : IsClosed (range c)) (hBO : B ∩ O = range c)
    {x : Chains ℤ X (k + 1)} (hx : x ∈ supportedIn ℤ B (k + 1)) :
    layerCochain c hc pr μ (boundary ℤ k x) = 0 := by
  have h : supportedIn ℤ B (k + 1) ≤
      LinearMap.ker ((layerCochain c hc pr μ).comp (boundary ℤ k)) := by
    refine supported_le fun σ hσ => ?_
    change layerCochain c hc pr μ (boundary ℤ k (generator σ)) = 0
    have hclopen : IsClopen (σ ⁻¹' range c) := by
      refine ⟨hcl.preimage σ.continuous, ?_⟩
      have e : σ ⁻¹' range c = σ ⁻¹' O := by
        ext t
        constructor
        · intro ht
          exact (hBO.symm.subset ht).2
        · intro ht
          exact hBO.subset ⟨hσ t, ht⟩
      rw [e]
      exact hO.preimage σ.continuous
    have : ContractibleSpace (Simplex (k + 1)) :=
      (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ _).contractibleSpace
        ⟨_, (vertex 0 : Simplex (k + 1)).2⟩
    rcases isClopen_iff.1 hclopen with h0 | h1
    · rw [boundary_generator, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, layerCochain_generator_of_notMem, smul_zero]
      intro h
      have h' : facet i (vertex 0 : Simplex k) ∈ σ ⁻¹' range c := h (vertex 0)
      rw [h0] at h'
      exact h'
    · have hall : ∀ t, σ t ∈ range c := fun t => (h1.symm ▸ mem_univ t : t ∈ σ ⁻¹' range c)
      let τ : SingularSimplex S (k + 1) :=
        (⟨hc.toHomeomorph.symm, hc.toHomeomorph.symm.continuous⟩ : C(range c, S)).comp
          ⟨fun t => ⟨σ t, hall t⟩, σ.continuous.subtype_mk _⟩
      have e : generator σ = push ℤ c (k + 1) (generator τ) := by
        rw [push_generator]
        refine congrArg generator (ContinuousMap.ext fun t => ?_)
        exact (congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply ⟨σ t, hall t⟩)).symm
      rw [e, ← push_boundary, layerCochain_push, push_boundary]
      exact LinearMap.congr_fun hμ _
  exact h hx

end Layer

section Tubes

variable {d m : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * (m + 2) + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]

local notation "π" => Multiplicative (Fin d → ℤ)

local notation "R" => MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ
  (m + 2) z) (f : ι → FramedTube U P.map (m + 2))

omit [T2Space Y] [Fintype ι] in
theorem exists_layer_neighbourhood (hf : P.IsTubeSystem f) (i₀ : ι) (h₀ : π) :
    ∃ O : Set (Cover U P.map), IsOpen O ∧
      (boundaryCover P ∪ layerSet P f) ∩ O =
        range ((translate π h₀).comp (tubeTorusMap P f i₀)) ∧
      Disjoint (boundaryCover P) (range ((translate π h₀).comp (tubeTorusMap P f i₀))) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hbd : ∀ (i : ι) (p : HandleSphere (m + 2 + 1) × EuclideanSpace ℝ (Fin (m + 2 + 1)))
      (g : π), g • f i p ∉ boundaryCover P := fun i p g h =>
    tubeInBase_notMem_boundary (hf := hf) i p h
  refine ⟨tubeSheets P f '' {q | q.1.1 = (i₀, h₀)}, ?_, ?_, ?_⟩
  · exact (isOpenEmbedding_tubeSheets hf).isOpenMap _
      ((isOpen_discrete {(i₀, h₀)}).preimage (continuous_fst.comp continuous_fst))
  · refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, ⟨⟨⟨⟨i, g⟩, s⟩, v⟩, hq, rfl⟩⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hq
      change i = i₀ at h1
      change g = h₀ at h2
      subst i g
      change h₀ • f i₀ (s, v) ∈ _
      rcases hx with hx | hx
      · exact (hbd i₀ (s, v) h₀ hx).elim
      obtain ⟨j, ⟨s', v'⟩, ⟨-, hv'⟩, e⟩ := mem_iUnion.1 hx
      have e' : tubeInBase P f j (s', v') = tubeInBase P f i₀ (s, v) := e
      have hij : j = i₀ := by
        by_contra hne
        exact (hf.disjoint hne).le_bot ⟨⟨(s', v'), e'⟩, mem_range_self (s, v)⟩
      subst hij
      have hp : (s', v') = (s, v) := (hf.framed j).isSmoothOpenEmbedding.isOpenEmbedding.injective e'
      have h2 : v' = v := (Prod.ext_iff.1 hp).2
      have hv : v ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1 := h2 ▸ hv'
      exact ⟨(s, ⟨v, hv⟩), rfl⟩
    · rintro x ⟨t, rfl⟩
      exact ⟨Or.inr (smul_tubeTorusMap_mem_layerSet P f i₀ h₀ t),
        ⟨(((i₀, h₀), t.1), t.2.1), rfl, rfl⟩⟩
  · refine Set.disjoint_left.2 ?_
    rintro x hx ⟨t, rfl⟩
    exact hbd i₀ (torusIncl (m + 2) t) h₀ hx

omit [T2Space Y] [Fintype ι] in
theorem layerCochain_smul_tube (hf : P.IsTubeSystem f) (i₀ i : ι) (h₀ : π)
    (hc : IsEmbedding ((translate π h₀).comp (tubeTorusMap P f i₀)))
    {Z : Type*} [TopologicalSpace Z] (pr : C(TubeTorus (m + 2), Z)) (μ : Cochain ℤ Z (m + 2))
    (w : Chains ℤ (TubeTorus (m + 2)) (m + 2)) (a : R) [DecidableEq ι] :
    layerCochain _ hc pr μ ((toEquivariant π (Cover U P.map) (m + 2)).symm
        (a • toEquivariant π (Cover U P.map) (m + 2) (push ℤ (tubeTorusMap P f i) (m + 2) w))) =
      if i = i₀ then a.coeff h₀ * μ (push ℤ pr (m + 2) w) else 0 := by
  classical
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [zero_smul, map_zero, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_mul,
      ite_self]
  | add a b ha hb =>
    rw [add_smul, map_add, map_add, ha, hb, MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
    split_ifs
    · rfl
    · rw [add_zero]
  | single g r =>
    rw [single_smul_chains, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, map_zsmul,
      push_comp, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : i = i₀ ∧ g = h₀
    · obtain ⟨rfl, rfl⟩ := h
      rw [layerCochain_push, ite_eq_left rfl, ite_eq_left rfl, smul_eq_mul]
    · have h0 : layerCochain _ hc pr μ
          (push ℤ ((translate π g).comp (tubeTorusMap P f i)) (m + 2) w) = 0 := by
        refine layerCochain_eq_zero_of_disjoint
          (B := range ((translate π g).comp (tubeTorusMap P f i))) ?_
          (push_supportedIn ℤ _ (A := univ) (fun t _ => mem_range_self t) _ (mem_supportedIn_univ _))
        refine Set.disjoint_left.2 ?_
        rintro x ⟨t, rfl⟩ ⟨t', e⟩
        let : TopologicalSpace ι := ⊥
        have : DiscreteTopology ι := ⟨rfl⟩
        have e' : tubeSheets P f (((i₀, h₀), t'.1), t'.2.1) = tubeSheets P f (((i, g), t.1), t.2.1) :=
          e
        have h' := injective_tubeSheets hf e'
        exact h ⟨(congrArg (fun q => q.1.1.1) h').symm, (congrArg (fun q => q.1.1.2) h').symm⟩
      rw [h0, smul_zero]
      split_ifs with h1 h2
      · exact (h ⟨h1, h2⟩).elim
      · rw [zero_mul]
      · rfl

theorem eq_zero_of_layer_relation (hf : P.IsTubeSystem f) (y y' : ι → R)
    (b : Chains ℤ (Cover U P.map) (m + 2)) (hb : b ∈ supportedIn ℤ (boundaryCover P) (m + 2))
    (v : Chains ℤ (Cover U P.map) (m + 2 + 1))
    (hv : v ∈ supportedIn ℤ (boundaryCover P ∪ layerSet P f) (m + 2 + 1))
    (e : (toEquivariant π (Cover U P.map) (m + 2)).symm
        ((∑ i, y i • meridianChain P f i) + ∑ i, y' i • parallelChain P f i) =
      b + boundary ℤ (m + 2) v) : y = 0 ∧ y' = 0 := by
  classical
  obtain ⟨μ, hμ, hμ1⟩ := exists_sphere_cocycle m
  have : T2Space (Cover U P.map) := t2Space_coverTotal P.map
  have key : ∀ (i₀ : ι) (h₀ : π) (pr : C(TubeTorus (m + 2), HandleSphere (m + 2 + 1))),
      (y i₀).coeff h₀ * μ (push ℤ pr (m + 2) (torusMeridianChain (m + 2))) +
        (y' i₀).coeff h₀ * μ (push ℤ pr (m + 2) (torusParallelChain (m + 2))) = 0 := by
    intro i₀ h₀ pr
    have : CompactSpace (HandleSphere (m + 2 + 1)) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    set c := (translate π h₀).comp (tubeTorusMap P f i₀) with hcdef
    have hinj : Injective c := by
      intro t t' h
      have h1 : h₀ • f i₀ (torusIncl (m + 2) t) = h₀ • f i₀ (torusIncl (m + 2) t') := h
      have h3 := congrArg (fun x : Cover U P.map => x.1.1) (MulAction.injective h₀ h1)
      have h2 := (hf.framed i₀).isSmoothOpenEmbedding.isOpenEmbedding.injective h3
      exact Prod.ext (congrArg (fun q => q.1) h2) (Subtype.ext (congrArg (fun q => q.2) h2))
    have hc := c.continuous.isClosedEmbedding hinj
    obtain ⟨O, hO, hBO, hdisj⟩ := exists_layer_neighbourhood P f hf i₀ h₀
    have hsub : range c ⊆ boundaryCover P ∪ layerSet P f := by
      rintro x ⟨t, rfl⟩
      exact Or.inr (smul_tubeTorusMap_mem_layerSet P f i₀ h₀ t)
    have h := congrArg (layerCochain c hc.isEmbedding pr μ) e
    rw [map_add (layerCochain c hc.isEmbedding pr μ) b,
      layerCochain_eq_zero_of_disjoint hdisj hb,
      layerCochain_boundary hμ hO hc.isClosed_range hBO hv, add_zero,
      map_add (toEquivariant π (Cover U P.map) (m + 2)).symm, map_sum, map_sum, map_add,
      map_sum, map_sum] at h
    have hM : ∀ i, meridianChain P f i = toEquivariant π (Cover U P.map) (m + 2)
        (push ℤ (tubeTorusMap P f i) (m + 2) (torusMeridianChain (m + 2))) := fun i => by
      rw [push_tubeTorusMap_meridian, AddEquiv.apply_symm_apply]
    have hP : ∀ i, parallelChain P f i = toEquivariant π (Cover U P.map) (m + 2)
        (push ℤ (tubeTorusMap P f i) (m + 2) (torusParallelChain (m + 2))) := fun i => by
      rw [push_tubeTorusMap_parallel, AddEquiv.apply_symm_apply]
    have h1 : ∀ i, layerCochain c hc.isEmbedding pr μ
        ((toEquivariant π (Cover U P.map) (m + 2)).symm (y i • meridianChain P f i)) =
        if i = i₀ then (y i).coeff h₀ * μ (push ℤ pr (m + 2) (torusMeridianChain (m + 2)))
          else 0 := fun i => by
      rw [hM]
      exact layerCochain_smul_tube P f hf i₀ i h₀ hc.isEmbedding pr μ _ (y i)
    have h2 : ∀ i, layerCochain c hc.isEmbedding pr μ
        ((toEquivariant π (Cover U P.map) (m + 2)).symm (y' i • parallelChain P f i)) =
        if i = i₀ then (y' i).coeff h₀ * μ (push ℤ pr (m + 2) (torusParallelChain (m + 2)))
          else 0 := fun i => by
      rw [hP]
      exact layerCochain_smul_tube P f hf i₀ i h₀ hc.isEmbedding pr μ _ (y' i)
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h2 i,
      Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      ite_eq_left (Finset.mem_univ _)] at h
    exact h
  have hk : 1 ≤ m + 2 := by omega
  let pr₁ : C(TubeTorus (m + 2), HandleSphere (m + 2 + 1)) := ContinuousMap.fst
  let pr₂ : C(TubeTorus (m + 2), HandleSphere (m + 2 + 1)) := ContinuousMap.snd
  have hself : ∀ (g : C(HandleSphere (m + 2 + 1), TubeTorus (m + 2)))
      (pr : C(TubeTorus (m + 2), HandleSphere (m + 2 + 1))), pr.comp g = ContinuousMap.id _ →
      μ (push ℤ pr (m + 2) (push ℤ g (m + 2) (sphereChain (m + 2)))) = 1 := fun g pr h => by
    rw [push_comp, h, push_id]
    exact hμ1
  have hconst : ∀ (g : C(HandleSphere (m + 2 + 1), TubeTorus (m + 2)))
      (pr : C(TubeTorus (m + 2), HandleSphere (m + 2 + 1))),
      pr.comp g = ContinuousMap.const _ (basePoint (m + 2)) →
      μ (push ℤ pr (m + 2) (push ℤ g (m + 2) (sphereChain (m + 2)))) = 0 := fun g pr h => by
    rw [push_comp, h]
    exact cochain_push_const_sphereChain hk μ hμ _
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
    have h := key i g pr₂
    rw [show μ (push ℤ pr₂ (m + 2) (torusMeridianChain (m + 2))) = 1 from
        hself (torusMeridian (m + 2)) pr₂ rfl,
      show μ (push ℤ pr₂ (m + 2) (torusParallelChain (m + 2))) = 0 from
        hconst (torusParallel (m + 2)) pr₂ rfl, mul_one, mul_zero, add_zero] at h
    exact h
  · refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
    have h := key i g pr₁
    rw [show μ (push ℤ pr₁ (m + 2) (torusMeridianChain (m + 2))) = 0 from
        hconst (torusMeridian (m + 2)) pr₁ rfl,
      show μ (push ℤ pr₁ (m + 2) (torusParallelChain (m + 2))) = 1 from
        hself (torusParallel (m + 2)) pr₁ rfl, mul_one, mul_zero, zero_add] at h
    exact h

end Tubes

end Novikov.WallSurgery.Odd
