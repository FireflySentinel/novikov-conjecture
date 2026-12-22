module

public import Novikov.WallSurgery.Odd.DegreeSurjective
public import Novikov.WallSurgery.Odd.LagrangianKernel
public import Novikov.WallSurgery.Even.HomotopyEquivalence

@[expose] public section

noncomputable section

open Set Function Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair deckAction IsCapDuality
  chainInjective_of_injective injective_of_injective_relative cohomologyPullback cocyclePullback
  coneModule coneBoundary coneBoundary_boundary chainCycles chainCycles_le_range_of_degree
  chainPush chainBoundary cocycle_coboundary_of_exact_below toEquivariant EquivariantChains
  underlyingCochain underlyingCochain_equivariant equivariantCochainMap
  projective_equivariantChains cohomologyPullback_class homologyMap_cap_absolute
  injective_and_surjective_of_section isCapDuality_of_isFundamentalChain ChainSurjective
  ChainInjective boundaryMap quasiIso_boundaryMap_of_homotopyEquiv
  surjective_homology_of_chainSurjective injective_homology_of_chainInjective
  exists_homotopyEquiv_of_simplyConnected_cover twistRelations)

universe u

section Vanishing

variable {r : ℕ} (w : Multiplicative (Fin r → ℤ) →* ℤˣ) {Y M : Type u} [TopologicalSpace Y]
  [TopologicalSpace M] (U : UniversalCover (Multiplicative (Fin r → ℤ)) Y) (φ : C(M, Y))

theorem bijective_coverMap_of_odd_duality (k : ℕ) (hk : 1 ≤ k) {B : Set (Cover U φ)}
    {B' : Set U.space} (hfB : MapsTo (Cover.map U φ) B B')
    (hB' : ∀ g : Multiplicative (Fin r → ℤ),
      MapsTo (translate (Multiplicative (Fin r → ℤ)) g) B' B')
    {zM : Chains ℤ (Cover U φ) (2 * k + 1)} {z : Chains ℤ U.space (2 * k + 1)}
    (hM : IsCapDuality w B (2 * k + 1) zM) (hX : IsCapDuality w B' (2 * k + 1) z)
    (hz : push ℤ (Cover.map U φ) (2 * k + 1) zM - z ∈
      LinearMap.range (boundary ℤ (2 * k + 1)) ⊔ supportedIn ℤ B' (2 * k + 1) ⊔
        twistRelations w (2 * k + 1))
    (hbd : (boundaryMap (Cover.map U φ) hfB).QuasiIso)
    (hlow : ∀ n ≤ k, ∀ x, (inducedMap ℤ (Cover.map U φ)).homologyMap n x = 0 → x = 0) :
    ∀ n, Bijective (Homology.map ℤ (Cover.map U φ) n) := by
  have hf : ∀ (g : Multiplicative (Fin r → ℤ)) (x : Cover U φ),
      Cover.map U φ (g • x) = g • Cover.map U φ x := fun _ _ => rfl
  obtain ⟨hs, hi, -, -⟩ := kernel_vanishing_of_odd_duality w U φ k hfB hB' hM hX hz hbd
    (fun n hn => hlow n (by omega)) hf
  have habs : ∀ p q, p + q = 2 * k + 1 →
      Surjective ((Relative.inducedMap ℤ B B' (Cover.map U φ) hfB).homologyMap p) ∧
      (Surjective (cohomologyPullback (Cover.map U φ) hf (mapsTo_empty _ (∅ : Set U.space)) q) →
        ∀ x, (Relative.inducedMap ℤ B B' (Cover.map U φ) hfB).homologyMap p x = 0 → x = 0) := by
    intro p q h
    obtain ⟨D, hD⟩ := hM.absolute p q h
    obtain ⟨D', hD'⟩ := hX.absolute p q h
    have key : ∀ u, (Relative.inducedMap ℤ B B' (Cover.map U φ) hfB).homologyMap p
        (D (cohomologyPullback (Cover.map U φ) hf (mapsTo_empty _ (∅ : Set U.space)) q u)) =
          D' u := by
      intro u
      obtain ⟨ψ, rfl⟩ := Submodule.mkQ_surjective _ u
      obtain ⟨hc, e⟩ := hD (cocyclePullback (Cover.map U φ) hf (mapsTo_empty _ _) q ψ)
      obtain ⟨hc', e'⟩ := hD' ψ
      exact (congrArg _ e).trans ((homologyMap_cap_absolute w (Cover.map U φ) hf hfB hz hB' p q h
        ψ hc hc').trans e'.symm)
    have h3 := injective_and_surjective_of_section D D' _ _ key
    refine ⟨h3.2.1, fun hsur x hx => ?_⟩
    obtain ⟨v, hv⟩ := hsur (D.symm x)
    have hx' : x = D (cohomologyPullback (Cover.map U φ) hf (mapsTo_empty _ _) q v) := by
      rw [hv, D.apply_symm_apply]
    have h0 : v = 0 := D'.injective (by rw [← key, ← hx', hx, map_zero])
    rw [hx', h0, map_zero, map_zero]
  have hsurj : Surjective (cohomologyPullback (Cover.map U φ) hf
      (mapsTo_empty _ (∅ : Set U.space)) k) := by
    intro u
    obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ u
    have hα0 : α.1 ∘ₗ boundary ℤ k = 0 := α.2.2
    have hfreeU := U.eq_one_of_smul_eq
    have hfreeC : ∀ (g : Multiplicative (Fin r → ℤ)) (x : Cover U φ), g • x = x → g = 1 :=
      fun g x h => hfreeU g x.1.2 (congrArg (fun y : Cover U φ => y.1.2) h)
    have hP : ∀ i, Module.Projective (MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)))
        (coneModule (Multiplicative (Fin r → ℤ)) (Cover U φ) U.space i) := by
      intro i
      cases i with
      | zero => exact projective_equivariantChains hfreeU 0
      | succ i =>
        have := projective_equivariantChains (π := Multiplicative (Fin r → ℤ)) hfreeC i
        have := projective_equivariantChains (π := Multiplicative (Fin r → ℤ)) hfreeU (i + 1)
        exact inferInstanceAs (Module.Projective (MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)))
          (EquivariantChains (Multiplicative (Fin r → ℤ)) (Cover U φ) i ×
            EquivariantChains (Multiplicative (Fin r → ℤ)) U.space (i + 1)))
    set d := coneBoundary (π := Multiplicative (Fin r → ℤ)) (Cover.map U φ) hf with hd
    have hexact : ∀ i < k + 2, chainCycles d i ≤ LinearMap.range (d i) := fun i hi' =>
      chainCycles_le_range_of_degree _ hf i hs fun n hn =>
        chainInjective_of_injective _ n (hlow n (by omega))
    set a := equivariantCochainMap α.1 α.2.1.1 with ha
    have hcone : ∃ t : coneModule (Multiplicative (Fin r → ℤ)) (Cover U φ) U.space (k + 1)
        →ₗ[MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ))]
          MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)),
        (∀ (x : EquivariantChains (Multiplicative (Fin r → ℤ)) (Cover U φ) k)
          (y : EquivariantChains (Multiplicative (Fin r → ℤ)) U.space (k + 1)),
            t (x, y) = a x) :=
      ⟨(a ∘ₗ LinearMap.fst _ (EquivariantChains (Multiplicative (Fin r → ℤ)) (Cover U φ) k)
        (EquivariantChains (Multiplicative (Fin r → ℤ)) U.space (k + 1)) :
          EquivariantChains (Multiplicative (Fin r → ℤ)) (Cover U φ) k ×
            EquivariantChains (Multiplicative (Fin r → ℤ)) U.space (k + 1) →ₗ[_] _),
        fun _ _ => rfl⟩
    obtain ⟨t, ht⟩ := hcone
    have htc : t ∘ₗ d (k + 1) = 0 := by
      refine LinearMap.ext fun ⟨x, y⟩ => ?_
      change t (-(chainBoundary k x), chainPush (Cover.map U φ) hf (k + 1) x +
        chainBoundary (k + 1) y) = 0
      rw [ht, map_neg]
      exact neg_eq_zero.2 (LinearMap.congr_fun hα0
        ((toEquivariant (Multiplicative (Fin r → ℤ)) (Cover U φ) (k + 1)).symm x))
    obtain ⟨g, hg⟩ := cocycle_coboundary_of_exact_below d (coneBoundary_boundary _ hf) hexact k
      (by omega) t htc
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    change EquivariantChains (Multiplicative (Fin r → ℤ)) (Cover U φ) m ×
      EquivariantChains (Multiplicative (Fin r → ℤ)) U.space (m + 1)
        →ₗ[MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ))] _ at g
    set g₁ := g ∘ₗ LinearMap.inl _ _ _ with hg₁
    set g₂ := g ∘ₗ LinearMap.inr _ _ _ with hg₂
    have hsplit : ∀ x y, g (x, y) = g₁ x + g₂ y := fun x y => by
      change g (x, y) = g (x, 0) + g (0, y)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h : ∀ x y, g₁ (-(chainBoundary m x)) +
        g₂ (chainPush (Cover.map U φ) hf (m + 1) x + chainBoundary (m + 1) y) = a x :=
      fun x y => (hsplit _ _).symm.trans ((LinearMap.congr_fun hg (x, y)).trans (ht x y))
    have hδc : underlyingCochain g₂ ∘ₗ boundary ℤ (m + 1) = 0 := by
      refine LinearMap.ext fun y => ?_
      have h0 := h 0 (toEquivariant (Multiplicative (Fin r → ℤ)) U.space (m + 2) y)
      rw [map_zero, neg_zero, map_zero, zero_add, map_zero, zero_add, map_zero] at h0
      exact h0
    have hδ0 : ∀ c ∈ supportedIn ℤ (∅ : Set U.space) (m + 1), underlyingCochain g₂ c = 0 := by
      intro c hc
      have h0 : supportedIn ℤ (∅ : Set U.space) (m + 1) ≤ ⊥ :=
        supported_le fun σs hσ => (hσ (vertex 0)).elim
      rw [(Submodule.mem_bot ℤ).1 (h0 hc), map_zero]
    refine ⟨equivariantClass ℤ (Multiplicative (Fin r → ℤ))
      ⟨underlyingCochain g₂, ⟨underlyingCochain_equivariant g₂, hδ0⟩, hδc⟩, ?_⟩
    refine (cohomologyPullback_class _ hf _ (m + 1) _).trans ((Submodule.Quotient.eq _).2 ?_)
    change underlyingCochain g₂ ∘ₗ push ℤ (Cover.map U φ) (m + 1) - α.1 ∈
      equivariantCoboundaries ℤ (Multiplicative (Fin r → ℤ)) (∅ : Set (Cover U φ)) (m + 1)
    rw [← neg_sub]
    refine neg_mem ⟨-underlyingCochain g₁, ⟨?_, fun c hc => ?_⟩, ?_⟩
    · intro g' c
      rw [LinearMap.neg_apply, LinearMap.neg_apply, underlyingCochain_equivariant g₁, mul_neg]
    · have h0 : supportedIn ℤ (∅ : Set (Cover U φ)) m ≤ ⊥ :=
        supported_le fun σs hσ => (hσ (vertex 0)).elim
      rw [(Submodule.mem_bot ℤ).1 (h0 hc), map_zero]
    · refine LinearMap.ext fun x => ?_
      have h0 := h (toEquivariant (Multiplicative (Fin r → ℤ)) (Cover U φ) (m + 1) x) 0
      rw [map_zero, add_zero, map_neg] at h0
      change -(g₁ (chainBoundary m (toEquivariant _ (Cover U φ) (m + 1) x))) =
        α.1 x - g₂ (chainPush (Cover.map U φ) hf (m + 1) (toEquivariant _ (Cover U φ) (m + 1) x))
      exact eq_sub_of_add_eq h0
  intro n
  have hsn := surjective_homology_of_chainSurjective (Cover.map U φ) n (hs n)
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, hsn⟩
  by_cases hn : n ≤ k
  · exact hlow n hn x hx
  refine injective_homology_of_chainInjective (Cover.map U φ) n ?_ x hx
  by_cases hn' : n = k + 1
  · subst hn'
    refine chainInjective_of_injective _ (k + 1) (injective_of_injective_relative (Cover.map U φ)
      hfB hbd (k + 1) ((habs (k + 1) k (by omega)).2 hsurj) (habs (k + 2) (k - 1) (by omega)).1)
  · exact hi n (by omega) hn'

end Vanishing

section Equivalence

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

theorem exists_homotopyEquiv_of_injective_homology (hk : 1 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    (hsc : SimplyConnectedSpace (Cover U P.map))
    (hlow : ∀ n ≤ k, ∀ x : Homology ℤ (Cover U P.map) n,
      Homology.map ℤ (Cover.map U P.map) n x = 0 → x = 0) :
    ∃ e : ContinuousMap.HomotopyEquiv P.manifold Y, ⇑e.toFun = P.map := by
  have hb := Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base U P.map
  obtain ⟨B₀, ⟨β⟩⟩ := Normal.exists_boundaryManifold P.manifold
  have hcol : IsCollaredManifold (2 * k)
      ((manifoldModel (2 * k + 1)).boundary P.manifold) := by
    rw [← β.range_eq]
    exact isCollaredManifold_range_boundaryParametrization β
  have hfund := isFundamentalChain_push_chain_odd hk P
  have hM := isCapDuality_of_isFundamentalChain P.manifold (Cover.base U P.map) hb
    P.degreeOne.chain hfund (subsingleton_above ℤ hcol hfund hb)
  have hfB : MapsTo (Cover.map U P.map)
      (Cover.base U P.map ⁻¹' (manifoldModel (2 * k + 1)).boundary P.manifold)
      (U.proj ⁻¹' (A : Set Y)) := fun x hx => by
    change U.proj x.1.2 ∈ (A : Set Y)
    rw [← x.2]
    exact P.degreeOne.maps_boundary hx
  have hbd : (boundaryMap (Cover.map U P.map) hfB).QuasiIso := by
    obtain ⟨h, hh⟩ := P.degreeOne.boundary_equiv
    exact quasiIso_boundaryMap_of_homotopyEquiv U P.map _ _ h hh _
  refine exists_homotopyEquiv_of_simplyConnected_cover (k := 2 * k) U P.manifold P.map hsc
    (bijective_coverMap_of_odd_duality w U P.map k hk hfB
      (fun g x hx => by
        change U.proj (g • x) ∈ (A : Set Y)
        rw [U.proj_smul]
        exact hx)
      hM hX.toIsDualityPair.isCapDuality P.degreeOne.push_chain hbd hlow)

end Equivalence

end Novikov.WallSurgery.Odd
