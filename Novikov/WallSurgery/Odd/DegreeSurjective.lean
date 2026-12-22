module

public import Novikov.WallSurgery.Even.Inputs
public import Novikov.WallSurgery.Odd.Defs
public import Mathlib.Topology.Instances.Shrink

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair IsCapDuality
  isCapDuality_of_isFundamentalChain homologyMap_cap_relative cocyclePullback
  cohomologyPullback injective_and_surjective_of_section twistRelations
  isLocalGenerator_push_of_sum isLocalGenerator_chart)

universe u v

section Surjective

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
  [RelCWComplex.Finite (univ : Set Y)] {A : RelCWComplex.Subcomplex (univ : Set Y)}
  {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y} {z : Chains ℤ U.space (2 * k + 1)}
  {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem isFundamentalChain_push_chain_odd (hk : 1 ≤ k)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) :
    IsFundamentalChain ((manifoldModel (2 * k + 1)).boundary P.manifold) (2 * k)
      (push ℤ (Cover.base U P.map) (2 * k + 1) P.degreeOne.chain) := by
  have hf := Even.Cover.isQuotientCoveringMap_base U P.map
  set q := Cover.base U P.map with hq
  have htw : ∀ c ∈ twistRelations (E := Cover U P.map) w (2 * k),
      push ℤ q (2 * k) c = 0 := by
    intro c hc
    refine Submodule.span_induction (p := fun y _ => push ℤ q (2 * k) y = 0) ?_ (map_zero _)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx => by rw [map_smul, hx, smul_zero]) hc
    rintro _ ⟨⟨g, c₀⟩, rfl⟩
    have e : q.comp (translate (Multiplicative (Fin d → ℤ)) g) = q := rfl
    rw [map_sub, map_zsmul, push_comp, e, MonoidHom.one_apply, Units.val_one, one_smul, sub_self]
  have hbd : boundary ℤ (2 * k) (push ℤ q (2 * k + 1) P.degreeOne.chain) ∈
      supportedIn ℤ ((manifoldModel (2 * k + 1)).boundary P.manifold) (2 * k) := by
    rw [← push_boundary]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 P.degreeOne.boundary_chain
    rw [← hab, map_add, htw b hb, add_zero]
    exact push_supportedIn ℤ q (mapsTo_preimage _ _) _ ha
  refine ⟨hbd, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := hf.surjective x
  have hxi : (manifoldModel (2 * k + 1)).IsInteriorPoint (q y) :=
    ((manifoldModel (2 * k + 1)).isInteriorPoint_or_isBoundaryPoint (q y)).resolve_right hx
  obtain ⟨τ, ⟨s, hs, hτ⟩, hcen, hsum⟩ := P.degreeOne.isOrientationChain y hxi
  have hfib : ∀ a, q (τ a) = q y → τ a = y := by
    intro a ha
    refine hcen a ?_
    have h := (hτ a).2
    rw [show (τ a).1.1 = y.1.1 from ha, left_eq_add, smul_eq_zero] at h
    exact (ContinuousLinearEquiv.refl ℝ _).map_eq_zero_iff.1 (h.resolve_left hs.ne')
  refine isLocalGenerator_push_of_sum hf P.degreeOne.chain τ y
    (P.degreeOne.orientation.sign y) ?_ hfib ?_ ?_
  · exact (Subcomplex.projection_mem_cycles _).2
      (supportedComplex_mono (subset_compl_singleton_iff.2 hx) _ hbd)
  · exact isLocalGenerator_chart (manifoldModel (2 * k + 1)) (by omega)
      (ContinuousLinearEquiv.refl ℝ _) hxi (q.comp τ) hs hτ
  · filter_upwards [hsum] with S hS
    simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using hS

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem surjective_homology_coverMap_odd (hk : 1 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (p q : ℕ) (h : p + q = 2 * k + 1) :
    Surjective (Homology.map ℤ (Cover.map U P.map) p) := by
  have hq := Even.Cover.isQuotientCoveringMap_base U P.map
  choose s hs using hq.surjective
  have : Small.{u} (Cover U P.map) := by
    refine small_of_surjective
      (f := fun p : P.manifold × Multiplicative (Fin d → ℤ) => p.2 • s p.1) fun x => ?_
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (hs (Cover.base U P.map x)).symm
    exact ⟨(_, g), hg⟩
  let e : Shrink.{u} (Cover U P.map) ≃ₜ Cover U P.map := (Shrink.homeomorph.{u} _).symm
  have he : ∀ (g : Multiplicative (Fin d → ℤ)) (x : Shrink.{u} (Cover U P.map)),
      e (g • x) = g • e x := fun g x => equivShrink_symm_smul g x
  have : ContinuousConstSMul (Multiplicative (Fin d → ℤ)) (Shrink.{u} (Cover U P.map)) :=
    ⟨fun g => e.symm.continuous.comp ((continuous_const_smul g).comp e.continuous)⟩
  let ec : C(Shrink.{u} (Cover U P.map), Cover U P.map) := ⟨e, e.continuous⟩
  let es : C(Cover U P.map, Shrink.{u} (Cover U P.map)) := ⟨e.symm, e.symm.continuous⟩
  let b : C(Shrink.{u} (Cover U P.map), P.manifold) := (Cover.base U P.map).comp ec
  have hb : IsQuotientCoveringMap b (Multiplicative (Fin d → ℤ)) :=
    { toIsQuotientMap := hq.toIsQuotientMap.comp e.isQuotientMap
      continuous_const_smul := continuous_const_smul
      apply_eq_iff_mem_orbit := fun {a c} =>
        hq.apply_eq_iff_mem_orbit.trans
          ⟨fun ⟨g, hg⟩ => ⟨g, e.injective ((he g c).trans hg)⟩,
            fun ⟨g, hg⟩ => ⟨g, (he g c).symm.trans (congrArg e hg)⟩⟩
      disjoint := fun x => by
        obtain ⟨V, hV, h⟩ := hq.disjoint (e x)
        refine ⟨e ⁻¹' V, e.continuous.continuousAt.preimage_mem_nhds hV, fun g hg => h g ?_⟩
        obtain ⟨_, ⟨y, hy, rfl⟩, hz⟩ := hg
        refine ⟨g • e y, ⟨e y, hy, rfl⟩, ?_⟩
        rw [← he]
        exact hz }
  obtain ⟨zE, hzE⟩ : ∃ zE, zE = push ℤ es (2 * k + 1) P.degreeOne.chain := ⟨_, rfl⟩
  have hpush : ∀ {Z : Type v} [TopologicalSpace Z] (g : C(Cover U P.map, Z)),
      push ℤ (g.comp ec) (2 * k + 1) zE = push ℤ g (2 * k + 1) P.degreeOne.chain := by
    intro Z _ g
    rw [hzE, push_comp]
    exact congrArg (fun m => push ℤ m (2 * k + 1) P.degreeOne.chain)
      (ContinuousMap.ext fun x => congrArg g (e.apply_symm_apply x))
  have hbz : push ℤ b (2 * k + 1) zE =
      push ℤ (Cover.base U P.map) (2 * k + 1) P.degreeOne.chain := by
    rw [hzE, push_comp]
    exact congrArg (fun m => push ℤ m (2 * k + 1) P.degreeOne.chain)
      (ContinuousMap.ext fun x => congrArg (Cover.base U P.map) (e.apply_symm_apply x))
  have hfund : IsFundamentalChain ((manifoldModel (2 * k + 1)).boundary P.manifold) (2 * k)
      (push ℤ b (2 * k + 1) zE) := by
    rw [hbz]
    exact isFundamentalChain_push_chain_odd hk P
  obtain ⟨B₀, ⟨β⟩⟩ := Normal.exists_boundaryManifold P.manifold
  have hcol : IsCollaredManifold (2 * k)
      ((manifoldModel (2 * k + 1)).boundary P.manifold) := by
    rw [← β.range_eq]
    exact isCollaredManifold_range_boundaryParametrization β
  have hM := isCapDuality_of_isFundamentalChain P.manifold b hb zE hfund
    (subsingleton_above ℤ hcol hfund hb)
  have hY := hX.toIsDualityPair.isCapDuality
  let f : C(Shrink.{u} (Cover U P.map), U.space) := (Cover.map U P.map).comp ec
  have hf : ∀ (g : Multiplicative (Fin d → ℤ)) x, f (g • x) = g • f x := fun g x => by
    change Cover.map U P.map (e (g • x)) = g • Cover.map U P.map (e x)
    rw [he]
    rfl
  have hfB : MapsTo f (b ⁻¹' (manifoldModel (2 * k + 1)).boundary P.manifold)
      (U.proj ⁻¹' (A : Set Y)) := fun x hx => by
    change U.proj (e x).1.2 ∈ (A : Set Y)
    rw [← (e x).2]
    exact P.degreeOne.maps_boundary hx
  have hz : push ℤ f (2 * k + 1) zE - z ∈ LinearMap.range (boundary ℤ (2 * k + 1)) ⊔
      supportedIn ℤ (U.proj ⁻¹' (A : Set Y)) (2 * k + 1) ⊔ twistRelations w (2 * k + 1) := by
    rw [hpush]
    exact P.degreeOne.push_chain
  have hs' : Surjective ((inducedMap ℤ f).homologyMap p) := by
    obtain ⟨D, hD⟩ := hM.relative p q h
    obtain ⟨D', hD'⟩ := hY.relative p q h
    refine (injective_and_surjective_of_section D D' (cohomologyPullback f hf hfB q)
      ((inducedMap ℤ f).homologyMap p) fun u => ?_).2.1
    obtain ⟨ψ, rfl⟩ := Submodule.mkQ_surjective _ u
    obtain ⟨hc, e₁⟩ := hD (cocyclePullback f hf hfB q ψ)
    obtain ⟨hc', e₂⟩ := hD' ψ
    exact (congrArg _ e₁).trans
      ((homologyMap_cap_relative w f hf hfB hz p q h ψ hc hc').trans e₂.symm)
  intro y
  obtain ⟨x, hx⟩ := hs' y
  refine ⟨Homology.map ℤ ec p x, ?_⟩
  exact (LinearMap.congr_fun (Homology.map_comp ℤ ec (Cover.map U P.map) p) x).symm.trans hx

end Surjective

end Novikov.WallSurgery.Odd
