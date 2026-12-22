module

public import Novikov.WallSurgery.Odd.LagrangianCellsSheets
public import Novikov.WallSurgery.Odd.LagrangianCellsFront

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover EquivariantChains toEquivariant chainBoundary
  chainPush inversion)
open Novikov.SmoothCobordism (HandleSphere)

universe u

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U A ξ k z)
  (f : ι → FramedTube U P.map k)

local notation "π" => Multiplicative (Fin d → ℤ)

local notation "R" => MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))

def coverOffInclusion (C : Set P.manifold) : C(Cover U (offMap P.map C), Cover U P.map) :=
  ⟨fun p => ⟨(p.1.1.1, p.1.2), p.2⟩,
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

theorem isEmbedding_coverOffInclusion (C : Set P.manifold) :
    IsEmbedding (coverOffInclusion P C) := by
  have h₁ : IsEmbedding fun p : Cover U (offMap P.map C) => (p.1.1.1, p.1.2) :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
  have h₂ : Continuous fun q : Cover U P.map => (q.1.1, q.1.2) := continuous_subtype_val
  exact IsEmbedding.of_comp (coverOffInclusion P C).continuous h₂ h₁

omit [Fintype ι] in
theorem image_coverOffInclusion :
    coverOffInclusion P (coreUnion f) '' univ = coreOff P f := by
  rw [image_univ]
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨q, rfl⟩
    exact q.1.1.2
  · exact ⟨⟨(⟨p.1.1, hp⟩, p.1.2), p.2⟩, rfl⟩

variable {P f}

def relationSphere (hf : P.IsTubeSystem f) (t : ι ⊕ ι) :
    C(HandleSphere (k + 1), Cover U (offMap P.map (coreUnion f))) :=
  liftOff (coreUnion f) (boundarySpheres f t) (hf.boundary_notMem t)

def relationChain (hf : P.IsTubeSystem f) (y : ι ⊕ ι → R) :
    Chains ℤ (Cover U (offMap P.map (coreUnion f))) k :=
  ∑ t, (toEquivariant π (Cover U (offMap P.map (coreUnion f))) k).symm
    (y t • toEquivariant π (Cover U (offMap P.map (coreUnion f))) k
      (push ℤ (relationSphere hf t) k (sphereChain k)))

theorem mem_relations_iff_relationChain (hf : P.IsTubeSystem f)
    (x : ι ⊕ ι → OrientedGroupRing (1 : π →* ℤˣ)) (y : ι ⊕ ι → R)
    (hy : ∀ t, inversion (1 : π →* ℤˣ) (y t) = op (x t)) :
    x ∈ hf.relations ↔ ∃ w : Chains ℤ (Cover U (offMap P.map (coreUnion f))) (k + 1),
      boundary ℤ k w = relationChain hf y := by
  have hsph : ∀ t, push ℤ (relationSphere hf t) k (sphereChain k) ∈
      (singularComplex ℤ (Cover U (offMap P.map (coreUnion f)))).cycles k := fun t =>
    (inducedMap ℤ (relationSphere hf t)).maps_cycles (sphereChain_spec k).1
  choose hcyc hclass using fun t => cycleClass_smul_cover (y t) (hsph t) _ rfl
  have hc : relationChain hf y ∈
      (singularComplex ℤ (Cover U (offMap P.map (coreUnion f)))).cycles k :=
    Submodule.sum_mem _ fun t _ => hcyc t
  have h : (singularComplex ℤ (Cover U (offMap P.map (coreUnion f)))).cycleClass _ hc =
      ∑ t, op (x t) • (sphereImage (relationSphere hf t) :
        Homology ℤ (Cover U (offMap P.map (coreUnion f))) k) := by
    have e₁ : (⟨relationChain hf y, hc⟩ :
        (singularComplex ℤ (Cover U (offMap P.map (coreUnion f)))).cycles k) =
        ∑ t, ⟨_, hcyc t⟩ := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    refine (congrArg ((singularComplex ℤ (Cover U (offMap P.map (coreUnion f)))).quotientMap k)
      e₁).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun t _ => ?_))
    refine (hclass t).trans ?_
    rw [hy t]
    exact congrArg _ (map_sphereClass_eq_cycleClass (relationSphere hf t)).symm
  refine Iff.trans ?_
    ((singularComplex ℤ (Cover U (offMap P.map (coreUnion f)))).cycleClass_eq_zero_iff hc)
  rw [h]
  exact Iff.rfl

omit [Fintype ι] in
theorem push_relationSphere (hf : P.IsTubeSystem f) (y : ι ⊕ ι → R) (t : ι ⊕ ι) :
    push ℤ (coverOffInclusion P (coreUnion f)) k
      ((toEquivariant π (Cover U (offMap P.map (coreUnion f))) k).symm
        (y t • toEquivariant π (Cover U (offMap P.map (coreUnion f))) k
          (push ℤ (relationSphere hf t) k (sphereChain k)))) =
      (toEquivariant π (Cover U P.map) k).symm
        (y t • toEquivariant π (Cover U P.map) k
          (push ℤ (boundarySpheres f t) k (sphereChain k))) := by
  have heq : ∀ (g : π) p, coverOffInclusion P (coreUnion f) (g • p) =
      g • coverOffInclusion P (coreUnion f) p := fun _ _ => rfl
  refine ((chainPush (coverOffInclusion P (coreUnion f)) heq k).map_smul (y t)
    (toEquivariant π (Cover U (offMap P.map (coreUnion f))) k
      (push ℤ (relationSphere hf t) k (sphereChain k)))).trans ?_
  change y t • toEquivariant π (Cover U P.map) k
    (push ℤ (coverOffInclusion P (coreUnion f)) k
      (push ℤ (relationSphere hf t) k (sphereChain k))) = _
  rw [push_comp]
  rfl

theorem push_relationChain (hf : P.IsTubeSystem f) (y : ι ⊕ ι → R) :
    push ℤ (coverOffInclusion P (coreUnion f)) k (relationChain hf y) =
      (toEquivariant π (Cover U P.map) k).symm
        ((∑ i, y (.inl i) • meridianChain P f i) + ∑ i, y (.inr i) • parallelChain P f i) := by
  have h₂ : ∀ i, toEquivariant π (Cover U P.map) k
      (push ℤ (boundarySpheres f (.inl i)) k (sphereChain k)) = meridianChain P f i := by
    intro i
    change _ = toEquivariant π (Cover U P.map) k
      (push ℤ (f i) k (push ℤ (meridian k) k (sphereChain k)))
    rw [push_comp]
    rfl
  have h₃ : ∀ i, toEquivariant π (Cover U P.map) k
      (push ℤ (boundarySpheres f (.inr i)) k (sphereChain k)) = parallelChain P f i := by
    intro i
    change _ = toEquivariant π (Cover U P.map) k
      (push ℤ (f i) k (push ℤ (parallel k) k (sphereChain k)))
    rw [push_comp]
    rfl
  rw [relationChain, map_sum, Finset.sum_congr rfl fun t _ => push_relationSphere hf y t,
    ← map_sum, Fintype.sum_sum_type]
  simp only [h₂, h₃]

theorem mem_relations_iff_mem_tubeRelations (hf : P.IsTubeSystem f)
    (x : ι ⊕ ι → OrientedGroupRing (1 : π →* ℤˣ)) :
    x ∈ hf.relations ↔
      (fun t => (inversion (1 : π →* ℤˣ)).symm (op (x t))) ∈ tubeRelations P f := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let y : ι ⊕ ι → R := fun t => (inversion (1 : π →* ℤˣ)).symm (op (x t))
  have hext : (∑ i, y (.inl i) • meridianChain P f i) +
      (∑ i, y (.inr i) • parallelChain P f i) ∈ exteriorChains P f k :=
    add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (meridianChain_mem P f hf i))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (parallelChain_mem P f hf i))
  rw [mem_relations_iff_relationChain hf x y
    fun t => (inversion (1 : π →* ℤˣ)).apply_symm_apply _]
  constructor
  · rintro ⟨w₀, hw₀⟩
    let s₀ := push ℤ (coverOffInclusion P (coreUnion f)) (k + 1) w₀
    have hs₀ : s₀ ∈ supportedIn ℤ (coreOff P f) (k + 1) :=
      push_supportedIn ℤ (coverOffInclusion P (coreUnion f)) (A := univ)
        (fun p _ => image_coverOffInclusion P f ▸ mem_image_of_mem _ (mem_univ p)) _
        (mem_supportedIn_univ _)
    have hbs : boundary ℤ k s₀ = (toEquivariant π (Cover U P.map) k).symm
        ((∑ i, y (.inl i) • meridianChain P f i) + ∑ i, y (.inr i) • parallelChain P f i) := by
      rw [← push_relationChain hf, ← hw₀]
      exact (push_boundary ℤ (coverOffInclusion P (coreUnion f)) k _).symm
    obtain ⟨e₀, he₀, w, hw⟩ := exists_exterior_of_coreOff hf hs₀ (hbs ▸ hext)
    refine ⟨toEquivariant π (Cover U P.map) (k + 1) e₀, he₀, ?_⟩
    change _ = toEquivariant π (Cover U P.map) k (boundary ℤ k e₀)
    have h₁ := congrArg (boundary ℤ k) hw
    rw [map_add, show boundary ℤ k (boundary ℤ (k + 1) w) = 0 from
      (singularComplex ℤ _).d_sq k w, add_zero, hbs] at h₁
    exact h₁
  · rintro ⟨s, hs, hsum⟩
    have hs' : (show Chains ℤ (Cover U P.map) (k + 1) from s) ∈
        supportedIn ℤ (coverOffInclusion P (coreUnion f) '' univ) (k + 1) := by
      rw [image_coverOffInclusion]
      exact supportedComplex_mono exteriorCover_subset_coreOff (k + 1) hs
    rw [← map_supportedIn ℤ _ (isEmbedding_coverOffInclusion P (coreUnion f)).isInducing] at hs'
    obtain ⟨w₀, -, hw₀⟩ := hs'
    refine ⟨w₀, push_injective (coverOffInclusion P (coreUnion f))
      (isEmbedding_coverOffInclusion P (coreUnion f)).injective k ?_⟩
    rw [push_boundary, hw₀, push_relationChain hf]
    exact hsum.symm

end Novikov.WallSurgery.Odd
