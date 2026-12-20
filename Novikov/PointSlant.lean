module

public import Novikov.BorelTransverseSlant
public import Mathlib.Algebra.Homology.SingleHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped Simplicial Classical

namespace Novikov

open RationalStableSemiSimplicialData

theorem thomProjection_homology_injective {q r : ℕ} {Y : Type} [TopologicalSpace Y] (d : ℤ) (hd : 0 ≤ d) :
    Function.Injective (homologyMap (ThomSpace.thomProjection (q:=q) (r:=r) (Y:=Y)) d) := by
  let k : ℤ := ((r+2 : ℕ):ℤ)
  have sp := (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    ((ThomSpace.thomSplit_quasiIso (q:=q) (r:=r) (Y:=Y)).quasiIsoAt d)
  refine (injective_iff_map_eq_zero (homologyMap
    (ThomSpace.thomProjection (q:=q) (r:=r) (Y:=Y)) d).hom).mpr fun a ha => ?_
  change homologyMap (ThomSpace.thomProjection (q:=q) (r:=r)) d a = 0 at ha
  have hc : Subsingleton ((shiftedSingular k PUnit).homology d) :=
    shiftedSingular_homology_subsingleton k PUnit d (by simp only [k]; omega)
  have hc0 : homologyMap (ThomSpace.thomCollapse q r Y) d = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α :=
      (shiftedSingular k PUnit).homology d) _ _)
  have h0 : homologyMap (biprod.lift (ThomSpace.thomProjection (q:=q) (r:=r) (Y:=Y))
      (ThomSpace.thomCollapse q r Y)) d a = 0 := by
    have e₁ : homologyMap (biprod.lift (ThomSpace.thomProjection (q:=q) (r:=r) (Y:=Y))
          (ThomSpace.thomCollapse q r Y)) d =
        homologyMap (ThomSpace.thomProjection (q:=q) (r:=r)) d ≫
            homologyMap (biprod.inl : _ ⟶ oaiShifted k
              (ThomSpace.relativeComplex q r Y) ⊞ shiftedSingular k PUnit) d +
          homologyMap (ThomSpace.thomCollapse q r Y) d ≫
            homologyMap (biprod.inr : _ ⟶ oaiShifted k
              (ThomSpace.relativeComplex q r Y) ⊞ shiftedSingular k PUnit) d := by
      rw [← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add]
      exact congrArg (fun t => homologyMap t d) biprod.lift_eq
    rw [e₁, hc0, zero_comp, add_zero, ConcreteCategory.comp_apply, ha, map_zero]
  exact (ConcreteCategory.bijective_of_isIso (homologyMap (biprod.lift
    (ThomSpace.thomProjection (q:=q) (r:=r) (Y:=Y))
    (ThomSpace.thomCollapse q r Y)) d)).1 (h0.trans (map_zero _).symm)

theorem exists_homology_functional (C : ChainComplex (ModuleCat.{1} ℚ) ℤ) (n : ℤ)
    (e : C.homology n) (he : e ≠ 0) (A : ModuleCat.{1} ℚ) (g : A) :
    ∃ μ : C ⟶ (single (ModuleCat.{1} ℚ) (ComplexShape.down ℤ) n).obj A,
      homologyMap μ n e = (singleObjHomologySelfIso (ComplexShape.down ℤ) n A).inv g := by
  obtain ⟨σ, hσ⟩ : ∃ σ : C.homology n →ₗ[ℚ] ℚ, σ e ≠ 0 := by
    by_contra h
    push Not at h
    exact he ((Module.forall_dual_apply_eq_zero_iff ℚ e).mp h)
  let τ : C.homology n →ₗ[ℚ] A := ((σ e)⁻¹ • σ).smulRight g
  have hτ : τ e = g := by
    change ((σ e)⁻¹ * σ e) • g = g
    rw [inv_mul_cancel₀ hσ, one_smul]
  have hi : Function.Injective (C.iCycles n).hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  obtain ⟨ρ, hρ⟩ := (C.iCycles n).hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let τ' : C.homology n ⟶ A := ModuleCat.ofHom τ
  let ρ' : C.X n ⟶ C.cycles n := ModuleCat.ofHom ρ
  have hρ' : C.iCycles n ≫ ρ' = 𝟙 _ := ModuleCat.hom_ext hρ
  let φ : C.X n ⟶ A := ρ' ≫ C.homologyπ n ≫ τ'
  have hφ : C.iCycles n ≫ φ = C.homologyπ n ≫ τ' := by
    change C.iCycles n ≫ ρ' ≫ C.homologyπ n ≫ τ' = _
    rw [← Category.assoc, hρ', Category.id_comp]
  have hd (i : ℤ) (_ : (ComplexShape.down ℤ).Rel i n) : C.d i n ≫ φ = 0 := by
    rw [← C.toCycles_i i n, Category.assoc, hφ, ← Category.assoc, C.toCycles_comp_homologyπ, zero_comp]
  refine ⟨mkHomToSingle φ hd, ?_⟩
  have h : homologyMap (mkHomToSingle φ hd) n =
      τ' ≫ (singleObjHomologySelfIso (ComplexShape.down ℤ) n A).inv := by
    have h₁ : cyclesMap (mkHomToSingle φ hd) n =
        (C.iCycles n ≫ φ) ≫ (singleObjCyclesSelfIso (ComplexShape.down ℤ) n A).inv := by
      rw [← cancel_mono (((single (ModuleCat.{1} ℚ) (ComplexShape.down ℤ) n).obj A).iCycles n),
        cyclesMap_i, Category.assoc (C.iCycles n ≫ φ), singleObjCyclesSelfIso_inv_iCycles,
        mkHomToSingle_f]
      simp only [φ, Category.assoc]
    rw [← cancel_epi (C.homologyπ n), homologyπ_naturality, h₁, hφ, Category.assoc, Category.assoc,
      singleObjCyclesSelfIso_inv_homologyπ]
  rw [h, ConcreteCategory.comp_apply]
  exact congrArg _ hτ

theorem exists_pointComparisonSlant (G : Type) [Group G] {q r : ℕ} (F : FiberClass r) (m : ℕ)
    (l : C(OAI.Topology.SingularHomology.Simplex m, OrientedPlane q (r+2)) → ℚ)
    (hl : ∀ s : C(OAI.Topology.SingularHomology.Simplex (m+1), OrientedPlane q (r+2)),
      ∑ i ∈ Finset.range (m+2), (-1:ℚ)^i * l (singularAct (skipFace m i) s) = 0)
    (hPUnit : QuasiIso (shiftedSetChainMap (transverseAdSimplexMap q (r+2) PUnit) ((r+2 : ℕ):ℤ)))
    {ι : Type} [Fintype ι]
    (x : ι → (transverseAdChains q (r+2) PUnit).homology ((m:ℤ) - 0))
    (w : ι → (shiftedSingular 0 (OrientedPlane q (r+2) × PUnit)).homology ((m:ℤ) - 0))
    (hw : ∀ I, homologyMap (ThomSpace.thomChain F) ((m:ℤ) - 0) (w I) =
      homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) PUnit)
        ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) ((m:ℤ) - 0) (x I))
    (hspan : Submodule.span ℚ (Set.range w) = ⊤)
    (t : ℚ) (e : (algebraicTransportProjectiveChains G G).homology ((m:ℤ) - 0)) (he : e ≠ 0)
    (hcomparison : ∀ I, homologyMap (transverseAdPointComparison G q (r+2)) ((m:ℤ) - 0) (x I) = t • e)
    (g : (slantTarget m 0).homology ((m:ℤ) - 0))
    (hslant : ∀ I, homologyMap (borelSlicePoint 0 m l hl) ((m:ℤ) - 0) (w I) = t • g) :
    ∃ μ : algebraicTransportProjectiveChains G G ⟶ slantTarget m 0,
      ∀ (z : (transverseAdChains q (r+2) PUnit).homology ((m:ℤ) - 0))
        (w' : (shiftedSingular 0 (OrientedPlane q (r+2) × PUnit)).homology ((m:ℤ) - 0)),
        homologyMap (ThomSpace.thomChain F) ((m:ℤ) - 0) w' =
          homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) PUnit)
            ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) ((m:ℤ) - 0) z →
        homologyMap (transverseAdPointComparison G q (r+2) ≫ μ) ((m:ℤ) - 0) z =
          homologyMap (borelSlicePoint 0 m l hl) ((m:ℤ) - 0) w' := by
  let A : ModuleCat.{1} ℚ := ModuleCat.of ℚ (ULift.{1} ℚ)
  let E := singleObjHomologySelfIso (ComplexShape.down ℤ) ((m:ℤ) - (0:ℕ)) A
  obtain ⟨μ, hμ⟩ := exists_homology_functional (algebraicTransportProjectiveChains G G) ((m:ℤ) - (0:ℕ))
    e he A (E.hom g)
  have hμe : homologyMap μ ((m:ℤ) - (0:ℕ)) e = g :=
    hμ.trans (ConcreteCategory.congr_hom E.hom_inv_id g)
  refine ⟨μ, fun z w' h => ?_⟩
  let f := homologyMap (shiftedSetChainMap (transverseAdSimplexMap q (r+2) PUnit)
    ((r+2 : ℕ):ℤ) ≫ ThomSpace.thomProjection) ((m:ℤ) - 0)
  have hf : Function.Injective f := by
    have h₁ := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hPUnit.quasiIsoAt ((m:ℤ) - 0))
    have h₂ := (ConcreteCategory.bijective_of_isIso (homologyMap (shiftedSetChainMap
      (transverseAdSimplexMap q (r+2) PUnit) ((r+2 : ℕ):ℤ)) ((m:ℤ) - 0))).1
    intro a b hab
    refine h₂ (thomProjection_homology_injective (q:=q) (r:=r) (Y:=PUnit) ((m:ℤ) - 0) (by omega) ?_)
    change f a = f b at hab
    simpa only [f, homologyMap_comp, ConcreteCategory.comp_apply] using hab
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    (show w' ∈ Submodule.span ℚ (Set.range w) from hspan ▸ Submodule.mem_top)
  have hz : z = ∑ I, c I • x I := by
    refine hf (h.symm.trans ?_)
    change homologyMap (ThomSpace.thomChain F) ((m:ℤ) - 0) w' = f (∑ I, c I • x I)
    rw [← hc]
    refine (map_sum (homologyMap (ThomSpace.thomChain F) ((m:ℤ) - 0)).hom _ _).trans
      (Eq.trans ?_ (map_sum f.hom _ _).symm)
    refine Finset.sum_congr rfl fun I _ => ?_
    refine (map_smul (homologyMap (ThomSpace.thomChain F) ((m:ℤ) - 0)).hom _ _).trans
      (Eq.trans ?_ (map_smul f.hom _ _).symm)
    exact congrArg (c I • ·) (hw I)
  rw [homologyMap_comp, ConcreteCategory.comp_apply, hz, ← hc]
  refine (congrArg (homologyMap μ ((m:ℤ) - 0))
    (map_sum (homologyMap (transverseAdPointComparison G q (r+2)) ((m:ℤ) - 0)).hom _ _)).trans ?_
  refine (map_sum (homologyMap μ ((m:ℤ) - 0)).hom _ _).trans
    (Eq.trans ?_ (map_sum (homologyMap (borelSlicePoint 0 m l hl) ((m:ℤ) - 0)).hom _ _).symm)
  refine Finset.sum_congr rfl fun I _ => ?_
  refine Eq.trans ?_ (map_smul (homologyMap (borelSlicePoint 0 m l hl) ((m:ℤ) - 0)).hom _ _).symm
  refine (congrArg (homologyMap μ ((m:ℤ) - 0))
    (map_smul (homologyMap (transverseAdPointComparison G q (r+2)) ((m:ℤ) - 0)).hom _ _)).trans ?_
  refine (map_smul (homologyMap μ ((m:ℤ) - 0)).hom _ _).trans (congrArg (c I • ·) ?_)
  refine Eq.trans ?_ (hslant I).symm
  refine (congrArg (homologyMap μ ((m:ℤ) - 0)) (hcomparison I)).trans ?_
  refine (map_smul (homologyMap μ ((m:ℤ) - 0)).hom _ _).trans (congrArg (t • ·) hμe)

end Novikov
