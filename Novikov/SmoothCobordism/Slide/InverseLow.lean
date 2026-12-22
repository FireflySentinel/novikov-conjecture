module

public import Novikov.SmoothCobordism.Slide.InverseLowCore

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s α β : ℕ}
  {x : c.total} {f : c.MorseFunction} {ξ : f.GradientLikeField}

theorem low_side (m : Marking ξ q s α β x) [ConnectedSpace c.total] {g : c.MorseFunction}
    (η : g.GradientLikeField) (hηξ : η.toFun = ξ.toFun)
    (hgc : g.criticalPoints = f.criticalPoints) (glow : ∀ j, g (m.low j) = 1 / 4)
    (ghigh : ∀ i, g (m.high i) = 3 / 4)
    (hcritv : ∀ y ∈ g.criticalPoints, (y ∈ range m.low ∧ g y = 1 / 4) ∨
      (y ∈ range m.high ∧ g y = 3 / 4) ∨
      ∃ l, q + 4 ≤ l ∧ l ≤ k + 2 ∧ y ∈ η.criticalOfIndex l ∧ g y = 1 - 1 / ((l : ℝ) + 8))
    (Φ : C(ℝ × PathCover x, PathCover x))
    (hΦp : ∀ t e, coverProj c x (Φ (t, e)) = flow η t (coverProj c x e))
    (hΦs : ∀ (a : FundamentalGroup c.total x) t e, Φ (t, a • e) = a • Φ (t, e))
    (L : LevelCharts η (1 / 4) (ULift.{u} (Fin β))) (hL : ∀ j, L.point j = m.low j.down)
    (hind : ∀ j, (L.chart j).index = q + 2) (hε : L.ε < 1 / 32) :
    ∃ b : Fin β → Relative.Homology ℤ (sublevelPair (coverProj c x) {y | g y < 1 / 4 - L.ε}
        {y | L.lowered y < 1 / 4 - L.ε}) (q + 2),
      IsPairBasis {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε} (q + 2) b ∧
      ∀ (i : Fin α) (T : ℝ)
        (F : C(HandleSphere (q + 3), coverProj c x ⁻¹' {y | L.lowered y < 1 / 4 - L.ε}))
        (_ : ∀ a, (F a).1 = Φ (-T, m.liftedSphere i a))
        (hF : MapsTo F (∅ : Set (HandleSphere (q + 3))) (sublevelPair (coverProj c x)
          {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε})),
        (Relative.inducedMap ℤ _ _ F hF).homologyMap (q + 2) (orientedSphereClass (m.orient i)) =
          pairSum {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε} (q + 2)
            (fun j => m.entry i j) b := by
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have hp : IsQuotientCoveringMap (coverProj c x) (FundamentalGroup c.total x) :=
    isQuotientCoveringMap_pathCover
  have hcov := hp.isCoveringMap
  obtain ⟨e, t, jj, hjj, hopen, -, hchart, -, ht, hjt, hbij⟩ :=
    exists_level_sheets L hind (coverProj c x) hp
  exact low_side_core m η hηξ hgc glow ghigh hcritv Φ hΦp hΦs L hL hind hε e t jj hjj hopen hchart ht hjt
    (hbij (q + 2))

end Novikov.SmoothCobordism.Slide.Inverse
