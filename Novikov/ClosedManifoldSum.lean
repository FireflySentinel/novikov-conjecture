module

public import Novikov.CollaredFundamentalClass
public import Novikov.IntegralLocalHomologyComparison
public import Novikov.IntegralSingularComparison

@[expose] public section

noncomputable section

open Set CategoryTheory OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Classical

namespace Novikov

attribute [local instance] ClosedOrientedManifold.charts

variable {d : ℕ} (M N : ClosedOrientedManifold.{0} d)

abbrev sumSpace : TopCat.{0} := TopCat.of (M.space ⊕ N.space)

def sumLeft : M.space ⟶ sumSpace M N := TopCat.ofHom ⟨Sum.inl, continuous_inl⟩

def sumRight : N.space ⟶ sumSpace M N := TopCat.ofHom ⟨Sum.inr, continuous_inr⟩

def sumFundamentalClass : integralHomology (sumSpace M N) d :=
  integralHomologyMap (sumLeft M N) d M.fundamentalClass +
    integralHomologyMap (sumRight M N) d N.fundamentalClass

theorem localOrientation_summand {Z : TopCat.{0}} [T1Space Z] (P : ClosedOrientedManifold.{0} d)
    (ι : P.space ⟶ Z) (hι : Topology.IsOpenEmbedding ι) (c : integralHomology Z d)
    (a : P.space)
    (hc : (Chains.supportedComplex ℤ ({ι a}ᶜ : Set Z)).projection.homologyMap d
        (integralAbsoluteHomologyEquiv Z d c) =
      (Chains.supportedComplex ℤ ({ι a}ᶜ : Set Z)).projection.homologyMap d
        (integralAbsoluteHomologyEquiv Z d (integralHomologyMap ι d P.fundamentalClass))) :
    ∃ e : localIntegralHomology Z (ι a) d ≃ₗ[ℤ] ℤ,
      e (localIntegralHomologyMap Z (ι a) d c) = 1 := by
  have := P.hausdorff
  obtain ⟨eP, heP⟩ := P.localOrientation a
  have hmaps : MapsTo ι.hom ({a}ᶜ : Set P.space) ({ι a}ᶜ : Set Z) :=
    fun _ h e => h (hι.injective e)
  have hq : (Relative.inducedMap ℤ ({a}ᶜ : Set P.space) ({ι a}ᶜ : Set Z) ι.hom hmaps).QuasiIso := by
    refine relativeExcision_of_preimage ι.hom ?_ hmaps isOpen_compl_singleton hι ?_
    · ext x
      exact ⟨fun h e => h (hι.injective e), fun h e => h (congrArg ι e)⟩
    · refine eq_univ_of_forall fun z => ?_
      by_cases hz : z = ι a
      · exact Or.inl ⟨a, hz.symm⟩
      · exact Or.inr hz
  let E := LinearEquiv.ofBijective
    ((Relative.inducedMap ℤ ({a}ᶜ : Set P.space) ({ι a}ᶜ : Set Z) ι.hom hmaps).homologyMap d) (hq d)
  refine ⟨(integralLocalHomologyEquiv Z (ι a) d).trans
    (E.symm.trans ((integralLocalHomologyEquiv P.space a d).symm.trans eP)), ?_⟩
  have h : integralLocalHomologyEquiv Z (ι a) d (localIntegralHomologyMap Z (ι a) d c) =
      E (integralLocalHomologyEquiv P.space a d
        (localIntegralHomologyMap P.space a d P.fundamentalClass)) := by
    change _ = (Relative.inducedMap ℤ ({a}ᶜ : Set P.space) ({ι a}ᶜ : Set Z) ι.hom hmaps).homologyMap d
      (integralLocalHomologyEquiv P.space a d
        (localIntegralHomologyMap P.space a d P.fundamentalClass))
    rw [integralLocalHomologyEquiv_projection, integralLocalHomologyEquiv_projection, hc,
      integralAbsoluteHomologyEquiv_push]
    obtain ⟨z, hz, h⟩ := (singularComplex ℤ P.space).exists_representative d
      (integralAbsoluteHomologyEquiv P.space d P.fundamentalClass)
    rw [← h, ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass,
      ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass]
    rfl
  change eP ((integralLocalHomologyEquiv P.space a d).symm
    (E.symm (integralLocalHomologyEquiv Z (ι a) d (localIntegralHomologyMap Z (ι a) d c)))) = 1
  rw [h, E.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact heP

theorem projection_push_eq_zero {X Z : TopCat.{0}} (g : X ⟶ Z) (n : ℕ) (z₀ : Z)
    (hg : ∀ x, g x ≠ z₀) (a : integralHomology X n) :
    (Chains.supportedComplex ℤ ({z₀}ᶜ : Set Z)).projection.homologyMap n
      (integralAbsoluteHomologyEquiv Z n (integralHomologyMap g n a)) = 0 := by
  rw [integralAbsoluteHomologyEquiv_push]
  obtain ⟨z, hz, h⟩ := (singularComplex ℤ X).exists_representative n
    (integralAbsoluteHomologyEquiv X n a)
  rw [← h, ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass]
  have h0 : (Chains.supportedComplex ℤ ({z₀}ᶜ : Set Z)).projection.f n
      ((inducedMap ℤ g.hom).f n z) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    exact Chains.push_supportedIn ℤ g.hom (A := univ) (U := ({z₀}ᶜ : Set Z)) (fun x _ => hg x) n
      (Chains.mem_supportedIn_univ _)
  refine Eq.trans ?_ (map_zero ((Relative.complex ℤ ({z₀}ᶜ : Set Z)).quotientMap n))
  exact congrArg _ (Subtype.ext h0)

def sumClosedManifold : ClosedOrientedManifold.{0} d where
  space := sumSpace M N
  hausdorff := by
    have := M.hausdorff
    have := N.hausdorff
    exact inferInstanceAs (T2Space (M.space ⊕ N.space))
  compact := by
    have := M.compact
    have := N.compact
    exact inferInstanceAs (CompactSpace (M.space ⊕ N.space))
  secondCountable := by
    have := M.secondCountable
    have := N.secondCountable
    exact inferInstanceAs (SecondCountableTopology (M.space ⊕ N.space))
  charts := inferInstanceAs (ChartedSpace (Fin d → ℝ) (M.space ⊕ N.space))
  fundamentalClass := sumFundamentalClass M N
  localOrientation := by
    have := M.hausdorff
    have := N.hausdorff
    have : T2Space (sumSpace M N) := inferInstanceAs (T2Space (M.space ⊕ N.space))
    rintro (a | b)
    · refine localOrientation_summand M (sumLeft M N) Topology.IsOpenEmbedding.inl
        (sumFundamentalClass M N) a ?_
      have h := projection_push_eq_zero (sumRight M N) d (sumLeft M N a)
        (fun x => Sum.inr_ne_inl) N.fundamentalClass
      unfold sumFundamentalClass
      rw [map_add, map_add, h, add_zero]
    · refine localOrientation_summand N (sumRight M N) Topology.IsOpenEmbedding.inr
        (sumFundamentalClass M N) b ?_
      have h := projection_push_eq_zero (sumLeft M N) d (sumRight M N b)
        (fun x => Sum.inl_ne_inr) M.fundamentalClass
      unfold sumFundamentalClass
      rw [map_add, map_add, h, zero_add]

theorem sum_rationalFundamentalClass :
    (sumClosedManifold M N).rationalFundamentalClass =
      rationalHomologyMap (sumLeft M N) d M.rationalFundamentalClass +
        rationalHomologyMap (sumRight M N) d N.rationalFundamentalClass := by
  change integralToRationalHomology (sumSpace M N) d (sumFundamentalClass M N) = _
  unfold sumFundamentalClass
  rw [map_add]
  exact congrArg₂ (· + ·)
    (ConcreteCategory.congr_hom (integralToRationalHomology_natural (sumLeft M N) d)
      M.fundamentalClass).symm
    (ConcreteCategory.congr_hom (integralToRationalHomology_natural (sumRight M N) d)
      N.fundamentalClass).symm

end Novikov
