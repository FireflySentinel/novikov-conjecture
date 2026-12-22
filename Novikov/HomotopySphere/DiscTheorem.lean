module

public import Novikov.HomotopySphere.Disc.Triple

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel IsSmoothOpenEmbedding openUnitBall)
open Framed.SumLemma (SmoothPair)

variable {n : ℕ}

theorem exists_connectedSum (hn : 5 ≤ n) (M₁ M₂ : OrientedHomotopySphere.{u} n) :
    ∃ M : OrientedHomotopySphere.{u} n, Nonempty (ConnectedSum M₁ M₂ M) := by
  have : NeZero n := ⟨by omega⟩
  have : PathConnectedSpace M₁.space := M₁.pathConnectedSpace (by omega)
  have : PathConnectedSpace M₂.space := M₂.pathConnectedSpace (by omega)
  obtain ⟨p₁⟩ : Nonempty M₁.space := inferInstance
  obtain ⟨p₂⟩ : Nonempty M₂.space := inferInstance
  obtain ⟨d₁, h₁, -, -, q₁⟩ := exists_positiveDisc M₁ p₁ isOpen_univ (mem_univ _)
  obtain ⟨d₂, h₂, -, -, q₂⟩ := exists_positiveDisc M₂ p₂ isOpen_univ (mem_univ _)
  have h₂' := isSmoothOpenEmbedding_comp_ballReflect h₂
  have q₂' := isPositiveDisc_reflect_reflect h₂ q₂
  obtain ⟨M, c, -, -⟩ := exists_connectedSum_of_discs hn M₁ M₂ d₁ _ h₁ h₂' q₁ q₂'
  exact ⟨M, ⟨c⟩⟩

theorem nonempty_orientedDiffeomorph_of_connectedSum (hn : 5 ≤ n)
    {M₁ M₂ M M' : OrientedHomotopySphere.{u} n} (h : ConnectedSum M₁ M₂ M)
    (h' : ConnectedSum M₁ M₂ M') : Nonempty (OrientedDiffeomorph M M') := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨g, p⟩ := h.exists_positive
  obtain ⟨g', p'⟩ := h'.exists_positive
  exact nonempty_orientedDiffeomorph_of_discs (by omega) g g' p p'

theorem nonempty_orientedDiffeomorph_assoc (hn : 5 ≤ n)
    {M₁ M₂ M₃ P Q R Q' : OrientedHomotopySphere.{u} n} (hP : ConnectedSum M₁ M₂ P)
    (hQ : ConnectedSum P M₃ Q) (hR : ConnectedSum M₂ M₃ R) (hQ' : ConnectedSum M₁ R Q') :
    Nonempty (OrientedDiffeomorph Q Q') := by
  have : NeZero n := ⟨by omega⟩
  have : PathConnectedSpace M₁.space := M₁.pathConnectedSpace (by omega)
  have : PathConnectedSpace M₃.space := M₃.pathConnectedSpace (by omega)
  obtain ⟨p₁⟩ : Nonempty M₁.space := inferInstance
  obtain ⟨p₃⟩ : Nonempty M₃.space := inferInstance
  have hne := nonempty_puncture hP.disc₂_isSmoothOpenEmbedding.isOpenEmbedding
  obtain ⟨⟨q, hq⟩⟩ := hne
  set p := hP.disc₂ (ballCenter n) with hp
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation (Ne.symm hq : p ≠ q)
  obtain ⟨f, sf, -, -, qf⟩ := exists_positiveDisc M₁ p₁ isOpen_univ (mem_univ _)
  obtain ⟨e, se, -, eU, qe⟩ := exists_positiveDisc M₂ p hU hpU
  obtain ⟨e', se', -, eV, qe'⟩ := exists_positiveDisc M₂ q hV hqV
  obtain ⟨g, sg, -, -, qg⟩ := exists_positiveDisc M₃ p₃ isOpen_univ (mem_univ _)
  obtain ⟨P₀, cP, -, eP⟩ := exists_connectedSum_of_discs hn M₁ M₂ f _ sf
    (isSmoothOpenEmbedding_comp_ballReflect se) qf (isPositiveDisc_reflect_reflect se qe)
  obtain ⟨R₀, cR, eR, eR'⟩ := exists_connectedSum_of_discs hn M₂ M₃ e' _ se'
    (isSmoothOpenEmbedding_comp_ballReflect sg) qe' (isPositiveDisc_reflect_reflect sg qg)
  have dis : Disjoint (range cP.disc₂) (range cR.disc₁) := by
    rw [eP, eR]
    exact hUV.mono ((range_comp_subset_range _ _).trans eU) eV
  have pR : IsPositiveDisc cR.disc₁_isSmoothOpenEmbedding :=
    isPositiveDisc_congr se' _ eR qe'
  have pR' : IsPositiveDisc (isSmoothOpenEmbedding_comp_ballReflect
      cR.disc₂_isSmoothOpenEmbedding) := by
    refine isPositiveDisc_congr (d := g) sg _ ?_ qg
    rw [eR']
    exact funext fun z => congrArg g (ballReflect_ballReflect z)
  obtain ⟨T, ⟨c₁⟩, ⟨c₂⟩⟩ := exists_tripleSum hn cP cR dis pR pR'
  obtain ⟨φ⟩ := nonempty_orientedDiffeomorph_of_connectedSum hn hP cP
  obtain ⟨ψ⟩ := nonempty_orientedDiffeomorph_of_connectedSum hn hR cR
  obtain ⟨a⟩ := hQ.exists_transportLeft φ
  obtain ⟨b⟩ := hQ'.symm.exists_transportLeft ψ
  obtain ⟨α⟩ := nonempty_orientedDiffeomorph_of_connectedSum hn a c₁
  obtain ⟨β⟩ := nonempty_orientedDiffeomorph_of_connectedSum hn b.symm c₂
  exact ⟨α.trans β.symm⟩

end Novikov.HomotopySphere
