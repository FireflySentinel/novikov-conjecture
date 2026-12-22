module

public import Novikov.WallSurgery.Even.CoverEquivalence
public import Novikov.WallSurgery.Even.Duality
public import Novikov.WallSurgery.Even.Fundamental
public import Novikov.LefschetzDuality.Vanishing
public import Novikov.Fibering.Whitehead.Connected
public import Novikov.Fibering.Finiteness.Homology

@[expose] public section

noncomputable section

open Set Function Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Even

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal

universe u

section

variable {r j : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
  [RelCWComplex.Finite (univ : Set Y)] {A : RelCWComplex.Subcomplex (univ : Set Y)}
  {U : UniversalCover (Multiplicative (Fin r → ℤ)) Y} {z : Chains ℤ U.space (j + 1 + j + 1)}
  {ξ : ProjectionBundle Y}

local notation "𝟏" => (1 : Multiplicative (Fin r → ℤ) →* ℤˣ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem isFundamentalChain_push_chain (P : DegreeOneNormalMap.{u} 𝟏 U (A : Set Y) ξ j z) :
    IsFundamentalChain ((manifoldModel (j + 1 + j + 1)).boundary P.manifold) (j + 1 + j)
      (push ℤ (Cover.base U P.map) (j + 1 + j + 1) P.degreeOne.chain) := by
  have hf := Cover.isQuotientCoveringMap_base U P.map
  set q := Cover.base U P.map with hq
  have htw : ∀ c ∈ twistRelations (E := Cover U P.map) 𝟏 (j + 1 + j),
      push ℤ q (j + 1 + j) c = 0 := by
    intro c hc
    refine Submodule.span_induction (p := fun y _ => push ℤ q (j + 1 + j) y = 0) ?_ (map_zero _)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx => by rw [map_smul, hx, smul_zero]) hc
    rintro _ ⟨⟨g, d⟩, rfl⟩
    have e : q.comp (translate (Multiplicative (Fin r → ℤ)) g) = q := rfl
    rw [map_sub, map_zsmul, push_comp, e, MonoidHom.one_apply, Units.val_one, one_smul, sub_self]
  have hbd : boundary ℤ (j + 1 + j) (push ℤ q (j + 1 + j + 1) P.degreeOne.chain) ∈
      supportedIn ℤ ((manifoldModel (j + 1 + j + 1)).boundary P.manifold) (j + 1 + j) := by
    rw [← push_boundary]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 P.degreeOne.boundary_chain
    rw [← hab, map_add, htw b hb, add_zero]
    exact push_supportedIn ℤ q (mapsTo_preimage _ _) _ ha
  refine ⟨hbd, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := hf.surjective x
  have hxi : (manifoldModel (j + 1 + j + 1)).IsInteriorPoint (q y) :=
    ((manifoldModel (j + 1 + j + 1)).isInteriorPoint_or_isBoundaryPoint (q y)).resolve_right hx
  obtain ⟨σ, ⟨s, hs, hσ⟩, hcen, hsum⟩ := P.degreeOne.isOrientationChain y hxi
  have hfib : ∀ a, q (σ a) = q y → σ a = y := by
    intro a ha
    refine hcen a ?_
    have h := (hσ a).2
    rw [show (σ a).1.1 = y.1.1 from ha, left_eq_add, smul_eq_zero] at h
    exact (ContinuousLinearEquiv.refl ℝ _).map_eq_zero_iff.1 (h.resolve_left hs.ne')
  refine isLocalGenerator_push_of_sum hf P.degreeOne.chain σ y
    (P.degreeOne.orientation.sign y) ?_ hfib ?_ ?_
  · exact (Subcomplex.projection_mem_cycles _).2
      (supportedComplex_mono (subset_compl_singleton_iff.2 hx) _ hbd)
  · exact isLocalGenerator_chart (manifoldModel (j + 1 + j + 1)) (by omega)
      (ContinuousLinearEquiv.refl ℝ _) hxi (q.comp σ) hs hσ
  · filter_upwards [hsum] with S hS
    simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using hS

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem vanishing_above_dimension (P : DegreeOneNormalMap.{u} 𝟏 U (A : Set Y) ξ j z) :
    ∀ p, j + 1 + j + 1 < p → Subsingleton (Homology ℤ (Cover U P.map) p) ∧
      Subsingleton (Relative.Homology ℤ
        (Cover.base U P.map ⁻¹' (manifoldModel (j + 1 + j + 1)).boundary P.manifold) p) ∧
      Subsingleton (EquivariantCohomology ℤ (Multiplicative (Fin r → ℤ))
        (∅ : Set (Cover U P.map)) p) ∧
      Subsingleton (EquivariantCohomology ℤ (Multiplicative (Fin r → ℤ))
        (Cover.base U P.map ⁻¹' (manifoldModel (j + 1 + j + 1)).boundary P.manifold) p) := by
  intro p hp
  obtain ⟨B, ⟨β⟩⟩ := Normal.exists_boundaryManifold P.manifold
  have hcol : IsCollaredManifold (j + 1 + j)
      ((manifoldModel (j + 1 + j + 1)).boundary P.manifold) := by
    rw [← β.range_eq]
    exact isCollaredManifold_range_boundaryParametrization β
  exact subsingleton_above ℤ hcol (isFundamentalChain_push_chain P)
    (Cover.isQuotientCoveringMap_base U P.map) p hp

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem isCapDuality_cover (P : DegreeOneNormalMap.{u} 𝟏 U (A : Set Y) ξ j z) :
    IsCapDuality 𝟏
      (Cover.base U P.map ⁻¹' (manifoldModel (j + 1 + j + 1)).boundary P.manifold)
      (j + 1 + (j + 1)) P.degreeOne.chain :=
  isCapDuality_of_isFundamentalChain P.manifold (Cover.base U P.map)
    (Cover.isQuotientCoveringMap_base U P.map) P.degreeOne.chain
    (isFundamentalChain_push_chain P) (vanishing_above_dimension P)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem mapsTo_boundary_cover (P : DegreeOneNormalMap.{u} 𝟏 U (A : Set Y) ξ j z) :
    MapsTo (Cover.map U P.map)
      (Cover.base U P.map ⁻¹' (manifoldModel (j + 1 + j + 1)).boundary P.manifold)
      (U.proj ⁻¹' (A : Set Y)) := fun x hx => by
  change U.proj x.1.2 ∈ (A : Set Y)
  rw [← x.2]
  exact P.degreeOne.maps_boundary hx

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem quasiIso_boundaryMap (P : DegreeOneNormalMap.{u} 𝟏 U (A : Set Y) ξ j z) :
    (boundaryMap (Cover.map U P.map) (mapsTo_boundary_cover P)).QuasiIso := by
  obtain ⟨h, hh⟩ := P.degreeOne.boundary_equiv
  exact quasiIso_boundaryMap_of_homotopyEquiv U P.map _ _ h hh _

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem homology_injective_of_isConnectedMap (P : DegreeOneNormalMap.{u} 𝟏 U (A : Set Y) ξ j z) (hP : IsConnectedMap (j + 1) P.map) :
    ∀ n < j + 1, ∀ x, (inducedMap ℤ (Cover.map U P.map)).homologyMap n x = 0 → x = 0 :=
  Novikov.Fibering.Whitehead.homology_injective_of_connectedMap U P.map j hP

theorem finite_of_single_smul {π : Type} [Monoid π] {B : Type*} [Ring B] {H : Type*}
    [AddCommGroup H] [Module (MonoidAlgebra ℤ π) H] [Module B H] (b : π → B)
    (h : ∀ (g : π) (n : ℤ) (y : H),
      (MonoidAlgebra.single g n : MonoidAlgebra ℤ π) • y = n • b g • y)
    (hfin : Module.Finite (MonoidAlgebra ℤ π) H) : Module.Finite B H := by
  obtain ⟨t, ht⟩ := hfin.fg_top
  refine ⟨⟨t, eq_top_iff.2 fun x _ => ?_⟩⟩
  have hx : x ∈ Submodule.span (MonoidAlgebra ℤ π) (t : Set H) := ht ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span B (t : Set H))
    (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun a b _ _ ha hb => Submodule.add_mem _ ha hb) (fun a y _ hy => ?_) hx
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [zero_smul]
    exact Submodule.zero_mem _
  | add a c ha hc =>
    rw [add_smul]
    exact Submodule.add_mem _ ha hc
  | single g n =>
    rw [h]
    exact zsmul_mem (Submodule.smul_mem _ _ hy) n

theorem op_single_smul_coverHomology {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type*}
    [TopologicalSpace Y] {M : Type*} [TopologicalSpace M] {U : UniversalCover π Y} {φ : C(M, Y)}
    {k : ℕ} (g : π) (y : Homology ℤ (Cover U φ) k) :
    (MulOpposite.op (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g 1) :
      OrientedGroupRing w)) • y = deckAction U φ k g⁻¹ y := by
  change (MonoidAlgebra.lift ℤ (Module.End ℤ (Homology ℤ (Cover U φ) k))ᵐᵒᵖ π _
    (MonoidAlgebra.single g 1)).unop y = _
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

theorem single_smul_coverHomology {π : Type} [Group π] {Y : Type u} [TopologicalSpace Y]
    {M : Type u} [TopologicalSpace M] (U : UniversalCover π Y) (φ : C(M, Y)) (k : ℕ) (g : π)
    (n : ℤ) (y : Homology ℤ (Cover U φ) k) :
    (MonoidAlgebra.single g n : MonoidAlgebra ℤ π) • y = n • deckAction U φ k g y := by
  change MonoidAlgebra.lift ℤ (Module.End ℤ (Homology ℤ (Cover U φ) k)) π
    (Novikov.Fibering.Finiteness.coverHomologyRepresentation π (Cover U φ) k)
      (MonoidAlgebra.single g n) y = _
  rw [MonoidAlgebra.lift_single]
  rfl

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem finite_surgeryKernel (P : DegreeOneNormalMap.{u} 𝟏 U (A : Set Y) ξ j z) :
    Module.Finite (OrientedGroupRing 𝟏)ᵐᵒᵖ (surgeryKernel 𝟏 U P.map (j + 1)) := by
  have := (Novikov.WhiteheadGroup.regular_freeAbelian r).noetherian
  have hfin := Novikov.Fibering.Finiteness.finite_coverHomology_noetherian
    (k := j + 1 + j) P.manifold (Cover.isQuotientCoveringMap_base U P.map) (j + 1)
  have : IsNoetherianRing (OrientedGroupRing 𝟏)ᵐᵒᵖ :=
    isNoetherianRing_of_ringEquiv _ (inversion 𝟏)
  have : Module.Finite (OrientedGroupRing 𝟏)ᵐᵒᵖ (Homology ℤ (Cover U P.map) (j + 1)) := by
    refine finite_of_single_smul (π := Multiplicative (Fin r → ℤ))
      (fun g => (MulOpposite.op (OrientedGroupRing.toGroupRing.symm
        (MonoidAlgebra.single g⁻¹ 1)) : (OrientedGroupRing 𝟏)ᵐᵒᵖ)) (fun g n y => ?_) hfin
    rw [op_single_smul_coverHomology, inv_inv]
    exact single_smul_coverHomology U P.map (j + 1) g n y
  exact Module.Finite.of_injective
    (surgeryKernel 𝟏 U P.map (j + 1)).subtype (Submodule.injective_subtype _)

end

end Novikov.WallSurgery.Even
