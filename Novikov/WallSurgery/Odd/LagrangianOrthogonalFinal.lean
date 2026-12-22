module

public import Novikov.WallSurgery.Odd.LagrangianOrthogonalFunctional
public import Novikov.WallSurgery.Odd.LagrangianOrthogonalDual

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair EquivariantChains
  toEquivariant chainBoundary chainPush ChainSurjective coneModule coneBoundary chainCycles
  twistedCap equivariantCochainMap underlyingCochain cocyclePullback surgeryKernel)

universe u

section

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]
  [DecidableEq ι]

local notation "π" => Multiplicative (Fin d → ℤ)

local notation "R" => MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ k z)
  (f : ι → FramedTube U P.map k)

omit [RelCWComplex.Finite (univ : Set Y)] in
theorem orthogonal_mem_tubeRelations (hk : 2 ≤ k)
    (hX : IsPoincarePair (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) (2 * k) z)
    (hP : IsConnectedMap k P.map) (hf : P.IsTubeSystem f)
    (D : SequenceData (Cover.map U P.map) (coverMap_smul P) (exteriorCover P f)
      (smul_mem_exteriorCover P f) ι k)
    (hcore : D.core = coreChain P f) (hmeridian : D.meridian = meridianChain P f)
    (hparallel : D.parallel = parallelChain P f) (hdisc : D.disc = discTubeChain P f)
    (hcollar : D.collar = collarTubeChain P f)
    (y : ι ⊕ ι → MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)))
    (hy : ∀ x ∈ tubeRelations P f, chainPairing k x y = 0) : y ∈ tubeRelations P f := by
  classical
  have hrel : tubeRelations P f = D.relations := by
    refine Submodule.ext fun x => ?_
    change (∃ s ∈ exteriorChains P f (k + 1), _ = chainBoundary k s) ↔
      (∃ s ∈ exteriorChains P f (k + 1), _ = chainBoundary k s)
    rw [hmeridian, hparallel]
  have hfreeU := U.eq_one_of_smul_eq
  have hfreeC : ∀ (g : π) (x : Cover U P.map), g • x = x → g = 1 := fun g x e =>
    hfreeU g x.1.2 (congrArg (fun y : Cover U P.map => y.1.2) e)
  obtain ⟨⟨p, q, ⟨F⟩⟩, hext⟩ := D.exists_coefficients hfreeC hfreeU
  have hE : ∀ j : Fin q, ∃ E : (ι ⊕ ι → R) →ₗ[R] R, ∀ x : D.relations, E x.1 = F (x, 0) j :=
    fun j => by
      obtain ⟨α, β, h⟩ := hext (LinearMap.proj j ∘ₗ F.toLinearMap ∘ₗ LinearMap.inl R _ _)
      refine ⟨∑ i, α i • LinearMap.proj (Sum.inl i) + ∑ i, β i • LinearMap.proj (Sum.inr i),
        fun x => ?_⟩
      rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
      exact (h x).symm
  choose E hE using hE
  let r : (ι ⊕ ι → R) →ₗ[R] D.relations :=
    LinearMap.fst R _ _ ∘ₗ F.symm.toLinearMap ∘ₗ LinearMap.pi E
  have hr : ∀ x : D.relations, r x.1 = x := fun x => by
    have e : LinearMap.pi E x.1 = F (x, 0) := funext fun j => hE j x
    change (F.symm (LinearMap.pi E x.1)).1 = x
    rw [e, F.symm_apply_apply]
  have key : ∀ h : (ι ⊕ ι → R) →ₗ[R] R, (∀ x ∈ tubeRelations P f, h x = 0) → h y = 0 := by
    intro h hh
    rcases isEmpty_or_nonempty ι with hι | hι
    · rw [show y = 0 from funext fun t => t.elim (fun i => (hι.false i).elim)
        (fun i => (hι.false i).elim), map_zero]
    obtain ⟨c, hc, h1, -⟩ := exists_tubeCoefficient P f hk hf
    obtain ⟨a, b, hb, hab, haB, hbA, hv⟩ := exists_exterior_functional P f hk hP hf D hcore
      hparallel hdisc hcollar h hh
    obtain ⟨α, hα1, hα2, hα3⟩ := exists_cochain_of_exterior_functional P f hk hX hf D hcore a b
      hb hab (fun c' hc' => by
        obtain ⟨c₀, hc₀⟩ := exists_push_incl (Cover.isQuotientCoveringMap_base U P.map)
          ((manifoldModel (2 * k + 1)).boundary P.manifold) hc'
        exact haB c₀ c' hc₀.symm) (fun c' hc' => by
        obtain ⟨c₀, hc₀⟩ := exists_push_incl U.isQuotientCoveringMap (A : Set Y) hc'
        have e : chainPush targetSheetInclusion targetSheetInclusion_smul (k + 1) c₀ = c' := hc₀
        rw [← e]
        exact hbA c₀)
    have hαM : α (boundaryCombination P f y) = h y := by
      obtain ⟨m, w, hm, hw, ha⟩ := hv y
      rw [← hm, hα3 m w (by rw [hw, hm]), ha, add_sub_cancel_right]
    have h0 := hy _ (h1 α hα1 hα2)
    rw [chainPairing_tubeCoefficient] at h0
    change ((-1) ^ k * c) • α (boundaryCombination P f y) = 0 at h0
    rw [hαM] at h0
    exact (smul_eq_zero.1 h0).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hc hι))
  have e : (r y).1 = y := by
    funext t
    have h1 := key (LinearMap.proj t ∘ₗ (LinearMap.id - D.relations.subtype ∘ₗ r)) (fun x hx => by
      have hx' : x ∈ D.relations := hrel ▸ hx
      change (x - (r x).1) t = 0
      rw [show r x = ⟨x, hx'⟩ from hr ⟨x, hx'⟩, sub_self]
      rfl)
    change (y - (r y).1) t = 0 at h1
    exact (sub_eq_zero.1 h1).symm
  rw [hrel, ← e]
  exact (r y).2

end

end Novikov.WallSurgery.Odd
