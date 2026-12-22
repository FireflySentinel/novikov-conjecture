module

public import Novikov.SmoothBoundaryLClass
public import NovikovDefinitions.SmoothHirzebruchClass
public import Novikov.CollaredBoundaryClass
public import Novikov.IntegralLocalHomologyComparison

@[expose] public section

noncomputable section

open CategoryTheory Set
open OAI.Topology.SingularHomology

namespace Novikov

open ManifoldCollar

structure TopologicalFilling {d : ℕ} {Y : TopCat.{0}} {ι : Type} [Fintype ι]
    (M : ι → ClosedOrientedManifold.{0} d) (ε : ι → ℤ) (f : ∀ i, (M i).space ⟶ Y) where
  total : TopCat.{0}
  hausdorff : T2Space total
  compact : CompactSpace total
  secondCountable : SecondCountableTopology total
  boundary : Set total
  charts : ChartedSpace (Fin (d + 1) → ℝ) (↥(boundaryᶜ))
  collar : ManifoldCollar total boundary
  boundaryIso : (Σ i, (M i).space) ≃ₜ boundary
  cycle : CollaredFundamentalCycle (W := total) (A := boundary) d
  edgeChain : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of boundary)) (d + 1)
  edge_fundamental :
    ∑ i, ε i • freeSimplicialMap (TopCat.toSSet.map (TopCat.ofHom
        (⟨fun x => boundaryIso ⟨i, x⟩, boundaryIso.continuous.comp continuous_sigmaMk⟩ :
          C((M i).space, boundary)))) d (M i).fundamentalFreeCycle =
      oaiIntegralChainToRationalFree (TopCat.of boundary) d cycle.edge +
        freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of boundary)) d edgeChain
  map : total ⟶ Y
  map_boundary : ∀ (i : ι) (x : (M i).space), map (boundaryIso ⟨i, x⟩).val = f i x

attribute [instance] TopologicalFilling.hausdorff TopologicalFilling.compact
  TopologicalFilling.secondCountable TopologicalFilling.charts

def closedOrientedManifoldOfCycle (d : ℕ) (Z : Type) [TopologicalSpace Z] [T2Space Z]
    [CompactSpace Z] [SecondCountableTopology Z] [ChartedSpace (Fin d → ℝ) Z]
    (m : Chains ℤ Z d) (hm : m ∈ (singularComplex ℤ Z).cycles d)
    (hm₁ : ∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set Z) d ≃ₗ[ℤ] ℤ,
      e (pointClass d m hm x) = 1) :
    ClosedOrientedManifold.{0} d where
  space := TopCat.of Z
  hausdorff := inferInstanceAs (T2Space Z)
  compact := inferInstanceAs (CompactSpace Z)
  secondCountable := inferInstanceAs (SecondCountableTopology Z)
  charts := inferInstanceAs (ChartedSpace (Fin d → ℝ) Z)
  fundamentalClass := (integralAbsoluteHomologyEquiv (TopCat.of Z) d).symm
    ((singularComplex ℤ Z).cycleClass m hm)
  localOrientation x := by
    obtain ⟨e, he⟩ := hm₁ x
    refine ⟨(integralLocalHomologyEquiv (TopCat.of Z) x d).trans e, ?_⟩
    have h := integralLocalHomologyEquiv_projection (TopCat.of Z) x d
      ((integralAbsoluteHomologyEquiv (TopCat.of Z) d).symm
        ((singularComplex ℤ Z).cycleClass m hm))
    rw [LinearEquiv.apply_symm_apply] at h
    change e (integralLocalHomologyEquiv (TopCat.of Z) x d _) = 1
    rw [h]
    exact he

theorem exists_boundary_fundamentalFreeCycle (n : ℕ) (M : ClosedOrientedManifold.{0} (n + 1))
    (c : Chains ℤ M.space (n + 1)) (hc : Chains.boundary ℤ n c = 0)
    (h : integralAbsoluteHomologyEquiv M.space (n + 1) M.fundamentalClass =
      (singularComplex ℤ M.space).cycleClass c
        ((singularComplex ℤ M.space).mem_cycles_succ n c |>.mpr hc)) :
    ∃ b : freeSimplicialChain (TopCat.toSSet.obj M.space) (n + 1 + 1),
      freeSimplicialBoundary _ (n + 1) b =
        M.fundamentalFreeCycle - oaiIntegralChainToRationalFree M.space (n + 1) c := by
  let X := M.space
  let S := TopCat.toSSet.obj X
  let z := rationalHomologyRepresentative X (n + 1) M.rationalFundamentalClass
  have hz : chainClass (rationalSingularChainFunctor.obj X) (n + 1) z =
      M.rationalFundamentalClass := rationalHomologyClass_representative X (n + 1) _
  let F := (simpChainFreeComplexIso S).hom
  let W := shortComplexCycleMap ((HomologicalComplex.shortComplexFunctor' _ _ (n + 1 + 1) (n + 1)
    (n + 1 - 1)).map F) z
  have hn := chainClass_natural F (n + 1) z
  have hcl := oaiIntegralChainToRationalFree_class X n c hc
  dsimp only at hcl
  have e : (integralAbsoluteHomologyEquiv X (n + 1)).symm
      ((singularComplex ℤ X).cycleClass c
        ((singularComplex ℤ X).mem_cycles_succ n c |>.mpr hc)) = M.fundamentalClass := by
    rw [← h, LinearEquiv.symm_apply_apply]
  rw [e] at hcl
  change HomologicalComplex.homologyMap F (n + 1)
    (chainClass (rationalSingularChainFunctor.obj X) (n + 1) z) =
      chainClass (freeSimplicialComplex S) (n + 1) W at hn
  rw [hz] at hn
  have hb := (chainClass_eq_iff_boundary (freeSimplicialComplex S) (n + 1) _ _).mp
    (hn.symm.trans hcl.symm)
  obtain ⟨b, hb⟩ := hb
  refine ⟨b, ?_⟩
  rw [freeSimplicialComplex_d] at hb
  exact hb

theorem nonempty_topologicalFilling_of_collared (n : ℕ) {Y : TopCat.{0}} {k : ℕ}
    (M N : ClosedOrientedManifold.{0} (n + 1)) (f : M.space ⟶ Y) (g : N.space ⟶ Y)
    (W : TopCat.{0}) [T2Space W] [CompactSpace W] [SecondCountableTopology W] (A : Set W)
    [ChartedSpace (Fin (n + 1 + 1) → ℝ) (↥(Aᶜ))] (collar : ManifoldCollar W A)
    (β : (Σ i : Fin k ⊕ Unit, (Sum.elim (fun _ => M) (fun _ => N) i).space) ≃ₜ A)
    (D : CollaredFundamentalCycle (W := W) (A := A) (n + 1))
    (cM : Chains ℤ M.space (n + 1)) (hcM : Chains.boundary ℤ n cM = 0)
    (hM : integralAbsoluteHomologyEquiv M.space (n + 1) M.fundamentalClass =
      (singularComplex ℤ M.space).cycleClass cM
        ((singularComplex ℤ M.space).mem_cycles_succ n cM |>.mpr hcM))
    (cN : Chains ℤ N.space (n + 1)) (hcN : Chains.boundary ℤ n cN = 0)
    (hN : integralAbsoluteHomologyEquiv N.space (n + 1) N.fundamentalClass =
      (singularComplex ℤ N.space).cycleClass cN
        ((singularComplex ℤ N.space).mem_cycles_succ n cN |>.mpr hcN))
    (b : Chains ℤ A (n + 1 + 1))
    (hD : D.edge =
      ∑ j : Fin k, Chains.push ℤ
          (⟨fun x => β ⟨.inl j, x⟩, β.continuous.comp continuous_sigmaMk⟩ : C(M.space, A))
          (n + 1) cM -
        Chains.push ℤ
          (⟨fun x => β ⟨.inr (), x⟩, β.continuous.comp continuous_sigmaMk⟩ : C(N.space, A))
          (n + 1) cN + Chains.boundary ℤ (n + 1) b)
    (F : W ⟶ Y) (hFM : ∀ (j : Fin k) (x : M.space), F (β ⟨.inl j, x⟩).val = f x)
    (hFN : ∀ x : N.space, F (β ⟨.inr (), x⟩).val = g x) :
    Nonempty (TopologicalFilling (Y := Y) (ι := Fin k ⊕ Unit)
      (Sum.elim (fun _ => M) fun _ => N) (Sum.elim (fun _ => 1) fun _ => -1)
      (fun i => match i with
        | Sum.inl _ => f
        | Sum.inr _ => g)) := by
  obtain ⟨bM, hbM⟩ := exists_boundary_fundamentalFreeCycle n M cM hcM hM
  obtain ⟨bN, hbN⟩ := exists_boundary_fundamentalFreeCycle n N cN hcN hN
  let iM (j : Fin k) : M.space ⟶ TopCat.of A :=
    TopCat.ofHom ⟨fun x => β ⟨.inl j, x⟩, β.continuous.comp continuous_sigmaMk⟩
  let iN : N.space ⟶ TopCat.of A :=
    TopCat.ofHom ⟨fun x => β ⟨.inr (), x⟩, β.continuous.comp continuous_sigmaMk⟩
  have hbd {S T : SSet.{0}} (a : S ⟶ T) (m : ℕ) (c : freeSimplicialChain S (m + 1)) :
      freeSimplicialBoundary T m (freeSimplicialMap a (m + 1) c) =
        freeSimplicialMap a m (freeSimplicialBoundary S m c) := by
    have h := ConcreteCategory.congr_hom ((freeSimplicialComplexMap a).comm (m + 1) m) c
    change (freeSimplicialComplex T).d (m + 1) m (freeSimplicialMap a (m + 1) c) =
      freeSimplicialMap a m ((freeSimplicialComplex S).d (m + 1) m c) at h
    rwa [freeSimplicialComplex_d, freeSimplicialComplex_d] at h
  refine ⟨{ total := W
            hausdorff := inferInstance
            compact := inferInstance
            secondCountable := inferInstance
            boundary := A
            charts := inferInstance
            collar := collar
            boundaryIso := β
            cycle := D
            edgeChain :=
              ∑ j : Fin k, freeSimplicialMap (TopCat.toSSet.map (iM j)) (n + 1 + 1) bM -
                freeSimplicialMap (TopCat.toSSet.map iN) (n + 1 + 1) bN -
                oaiIntegralChainToRationalFree (TopCat.of A) (n + 1 + 1) b
            edge_fundamental := ?_
            map := F
            map_boundary := ?_ }⟩
  · have eM (j : Fin k) : freeSimplicialMap (TopCat.toSSet.map (iM j)) (n + 1)
        M.fundamentalFreeCycle =
        oaiIntegralChainToRationalFree (TopCat.of A) (n + 1)
            (Chains.push ℤ (iM j).hom (n + 1) cM) +
          freeSimplicialBoundary _ (n + 1)
            (freeSimplicialMap (TopCat.toSSet.map (iM j)) (n + 1 + 1) bM) := by
      rw [oaiIntegralChainToRationalFree_map, hbd, hbM, map_sub, add_sub_cancel]
    have eN : freeSimplicialMap (TopCat.toSSet.map iN) (n + 1) N.fundamentalFreeCycle =
        oaiIntegralChainToRationalFree (TopCat.of A) (n + 1)
            (Chains.push ℤ iN.hom (n + 1) cN) +
          freeSimplicialBoundary _ (n + 1)
            (freeSimplicialMap (TopCat.toSSet.map iN) (n + 1 + 1) bN) := by
      rw [oaiIntegralChainToRationalFree_map, hbd, hbN, map_sub, add_sub_cancel]
    rw [Fintype.sum_sum_type]
    change (∑ j : Fin k, (1 : ℤ) • freeSimplicialMap (TopCat.toSSet.map (iM j)) (n + 1)
        M.fundamentalFreeCycle) +
      (∑ _ : Unit, (-1 : ℤ) • freeSimplicialMap (TopCat.toSSet.map iN) (n + 1)
        N.fundamentalFreeCycle) = _
    rw [hD]
    change _ = oaiIntegralChainToRationalFree (TopCat.of A) (n + 1)
        (∑ j : Fin k, Chains.push ℤ (iM j).hom (n + 1) cM -
          Chains.push ℤ iN.hom (n + 1) cN + Chains.boundary ℤ (n + 1) b) + _
    simp only [one_smul, neg_one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_unit]
    have eb : freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of A)) (n + 1)
        (oaiIntegralChainToRationalFree (TopCat.of A) (n + 1 + 1) b) =
          oaiIntegralChainToRationalFree (TopCat.of A) (n + 1)
            (Chains.boundary ℤ (n + 1) b) :=
      oaiIntegralChainToRationalFree_boundary (TopCat.of A) (n + 1) b
    simp only [eM, eN, map_sub, map_add, map_sum, Finset.sum_add_distrib, eb]
    abel
  · rintro (j | ⟨⟩) x
    · exact hFM j x
    · exact hFN x

end Novikov
