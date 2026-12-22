module

public import Novikov.TopologicalBordism.Assembly
public import Novikov.TopologicalBordism.ThomReduction
public import Novikov.ManifoldPoincareDuality

@[expose] public section

noncomputable section

open CategoryTheory Set Topology
open Novikov.PontryaginDef
open scoped unitInterval Topology.Homotopy

namespace Novikov

theorem exists_smooth_bordant_multiple (G : Type) [Group G] (d : ℕ) (hd : 4 ≤ d)
    (M : ClosedOrientedManifold.{0} d) (f : M.space ⟶ classifyingSpace G) :
    ∃ (k : ℕ) (_ : 0 < k) (N : ClosedOrientedManifold.{0} d)
      (_ : PontryaginDef.IsSmoothAtlas N) (g : N.space ⟶ classifyingSpace G),
      Nonempty (TopologicalFilling (Y := classifyingSpace G) (ι := Fin k ⊕ Unit)
        (Sum.elim (fun _ => M) fun _ => N) (Sum.elim (fun _ => 1) fun _ => -1)
        (fun i => match i with
          | Sum.inl _ => f
          | Sum.inr _ => g)) := by
  refine exists_filling_of_thom d hd G M f fun k φ₀ => ?_
  have := M.hausdorff
  have := M.compact
  have hfin (i : ℕ) : Module.Finite ℚ
      ((freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of M.space))).homology i) := by
    have : Module.Finite ℚ (rationalHomology M.space i) := M.rationalHomology_finiteDimensional i
    exact Module.Finite.equiv (freeSingularHomologyIso M.space i).toLinearEquiv.symm
  obtain ⟨s₁, hs₁⟩ := exists_stable_plane_classifying d k M.space hfin φ₀
  refine ⟨max s₁ (d + 2), fun s hs => ?_⟩
  intro γ R hR hγ g hg hfac
  have hq' : (k + s) + (d + 1) = (k + s) + (d + 1) := rfl
  obtain ⟨gB, h, hhp, hsec, hpos⟩ := exists_tautological_classifyingMap hq'
  have hhom := hs₁ s (le_trans (le_max_left _ _) hs) ((k + s) + (d + 1)) (by omega) hq' gB h hhp
    hsec hpos
  let x₀ : classifyingSpace G :=
    (realizationModelIso (groupNerve G)).inv.hom (borelBasePoint G)
  let lab : C(M.space ⊕ PUnit.{1}, classifyingSpace G) :=
    ⟨Sum.elim f.hom fun _ => x₀, f.hom.continuous.sumElim continuous_const⟩
  have hlab : IsClosed (Set.ofPred fun p : classifyingSpace G × (M.space ⊕ PUnit.{1}) =>
      p.1 = lab p.2) :=
    exists_compact_graph (T := nerve (SingleObj G)) lab
  let inl : C(M.space, M.space ⊕ PUnit.{1}) := ⟨Sum.inl, continuous_inl⟩
  let gS := (orientedBaseStabilizeIter k s).comp φ₀
  let γY := (thomLabelMap ((orientedUniversalTwist (k + s)).universalMicrobundle.comap gS) inl
    (isClosed_graph_of_t2 inl)).comp γ
  have hγY (y : Fin (d + (k + s)) → ℝ) (hy : R ≤ ‖y‖) :
      γY y = MicrobundleThomSpace.infinity _ :=
    congrArg (thomLabelValue ((orientedUniversalTwist (k + s)).universalMicrobundle.comap gS) inl)
      (hγ y hy)
  have hfac' (y : Fin (d + (k + s)) → ℝ) : g y = thomLabelValue
      (orientedUniversalTwist (k + s)).universalMicrobundle lab
      (thomPullbackMap (orientedUniversalTwist (k + s)).universalMicrobundle gS
        (M.space ⊕ PUnit.{1}) (γY y)) := by
    refine (hfac y).trans ?_
    change Option.map _ (γ y) = thomLabelValue _ lab (thomPullbackMap _ gS _
      (thomLabelValue _ inl (γ y)))
    cases γ y with
    | none => rfl
    | some w => rfl
  obtain ⟨N, hN, ι, c', hι, hbase, hzero, hfib, hloop⟩ := exists_smooth_thom_loop d
    (d + (k + s)) (k + s) ((k + s) + (d + 1)) (d + 1) rfl (le_trans (le_trans (le_max_right _ _) hs)
      (Nat.le_add_left s k)) hq' M.space (classifyingSpace G) gS gB h hhp hsec hhom lab hlab γY R
    hR hγY g hg hfac'
  exact ⟨N, hN, (k + s) + (d + 1), M.space ⊕ PUnit.{1}, inferInstance, ⟨Sum.inr PUnit.unit⟩, ι,
    lab, c', hι, hbase, hzero, hfib, hloop⟩

end Novikov
