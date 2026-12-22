module

public import Novikov.WallSurgery.Even.Inputs
public import Novikov.WallSurgery.Odd.Defs
public import Mathlib.Topology.Instances.Shrink

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair inversion
  finite_of_single_smul op_single_smul_coverHomology)

universe u v

section Obstruction

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι κ : Type} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem finite_surgeryKernel_odd (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) :
    Module.Finite Λᵐᵒᵖ (surgeryKernel w U P.map k) := by
  have := (Novikov.WhiteheadGroup.regular_freeAbelian d).noetherian
  have hq := Cover.isQuotientCoveringMap_base U P.map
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
  let p : C(Shrink.{u} (Cover U P.map), P.manifold) := (Cover.base U P.map).comp ec
  have hp : IsQuotientCoveringMap p (Multiplicative (Fin d → ℤ)) :=
    { toIsQuotientMap := hq.toIsQuotientMap.comp e.isQuotientMap
      continuous_const_smul := continuous_const_smul
      apply_eq_iff_mem_orbit := fun {a b} =>
        hq.apply_eq_iff_mem_orbit.trans
          ⟨fun ⟨g, hg⟩ => ⟨g, e.injective ((he g b).trans hg)⟩,
            fun ⟨g, hg⟩ => ⟨g, (he g b).symm.trans (congrArg e hg)⟩⟩
      disjoint := fun x => by
        obtain ⟨V, hV, h⟩ := hq.disjoint (e x)
        refine ⟨e ⁻¹' V, e.continuous.continuousAt.preimage_mem_nhds hV, fun g hg => h g ?_⟩
        obtain ⟨_, ⟨y, hy, rfl⟩, hz⟩ := hg
        refine ⟨g • e y, ⟨e y, hy, rfl⟩, ?_⟩
        rw [← he]
        exact hz }
  have hfin := Novikov.Fibering.Finiteness.finite_coverHomology_noetherian
    (k := 2 * k) P.manifold hp k
  let f := (inducedMap ℤ ec).homologyMap k
  let f' := (inducedMap ℤ (⟨e.symm, e.symm.continuous⟩ :
    C(Cover U P.map, Shrink.{u} (Cover U P.map)))).homologyMap k
  have hff : ∀ y, f (f' y) = y := by
    intro y
    have h : ec.comp ⟨e.symm, e.symm.continuous⟩ = ContinuousMap.id _ :=
      ContinuousMap.ext e.apply_symm_apply
    have h' := congrArg (fun φ => (inducedMap ℤ φ).homologyMap k y) h
    simp only [inducedMap_comp, ChainMap.homologyMap_comp, inducedMap_id,
      ChainMap.homologyMap_id] at h'
    exact h'
  have key : ∀ (g : Multiplicative (Fin d → ℤ)) (n : ℤ)
      (y : Homology ℤ (Shrink.{u} (Cover U P.map)) k),
      f ((MonoidAlgebra.single g n : MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))) • y) =
        n • (op (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g⁻¹ 1)) : Λᵐᵒᵖ) •
          f y := by
    intro g n y
    have h1 : (MonoidAlgebra.single g n : MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ))) • y =
        n • Novikov.Fibering.Finiteness.coverHomologyRepresentation
          (Multiplicative (Fin d → ℤ)) (Shrink.{u} (Cover U P.map)) k g y := by
      change MonoidAlgebra.lift ℤ (Module.End ℤ (Homology ℤ (Shrink.{u} (Cover U P.map)) k))
        (Multiplicative (Fin d → ℤ))
        (Novikov.Fibering.Finiteness.coverHomologyRepresentation
          (Multiplicative (Fin d → ℤ)) (Shrink.{u} (Cover U P.map)) k)
        (MonoidAlgebra.single g n) y = _
      rw [MonoidAlgebra.lift_single]
      rfl
    rw [h1, map_zsmul, op_single_smul_coverHomology, inv_inv]
    refine congrArg (n • ·) ?_
    have h2 : ec.comp (translate _ g) = (translate _ g).comp ec := ContinuousMap.ext (he g)
    have h3 := congrArg (fun φ => (inducedMap ℤ φ).homologyMap k y) h2
    simp only [inducedMap_comp, ChainMap.homologyMap_comp] at h3
    exact h3
  have : IsNoetherianRing Λᵐᵒᵖ := isNoetherianRing_of_ringEquiv _ (inversion w)
  have : Module.Finite Λᵐᵒᵖ (Homology ℤ (Cover U P.map) k) := by
    classical
    obtain ⟨t, ht⟩ := hfin.fg_top
    refine ⟨⟨t.image f, eq_top_iff.2 fun y _ => ?_⟩⟩
    rw [Finset.coe_image, ← hff y]
    have hx : f' y ∈ Submodule.span (MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)))
        (t : Set (Homology ℤ (Shrink.{u} (Cover U P.map)) k)) := ht ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun z _ => f z ∈ Submodule.span Λᵐᵒᵖ (f '' t))
      (fun z hz => Submodule.subset_span (mem_image_of_mem f hz))
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a c _ _ ha hc => by rw [map_add]; exact Submodule.add_mem _ ha hc)
      (fun a z _ hz => ?_) hx
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      rw [zero_smul, map_zero]
      exact Submodule.zero_mem _
    | add a c ha hc =>
      rw [add_smul, map_add]
      exact Submodule.add_mem _ ha hc
    | single g n =>
      rw [key]
      exact zsmul_mem (Submodule.smul_mem _ _ hz) n
  exact Module.Finite.of_injective (surgeryKernel w U P.map k).subtype
    (Submodule.injective_subtype _)

end Obstruction

end Novikov.WallSurgery.Odd
