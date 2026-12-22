module

public import Novikov.WallSurgery.Tori.Target
public import Novikov.WallSurgery.Tori.Cover
public import Novikov.WallSurgery.Normal.Pieces

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (openUnitBall)
open _root_.Novikov.WallSurgery.Normal (exists_partialDiffeomorph)

theorem bijective_map_of_isStandard {n : ℕ} {y : StructureRep 0 n} (h : IsStandard y) :
    Bijective y.map ∧ ∀ x, ∃ (z : Fin n → ℝ) (Φ : PartialDiffeomorph
        ((𝓡 0).prod 𝓘(ℝ, Fin n → ℝ)) (manifoldModel (0 + n))
        (openUnitBall 0 × (Fin n → ℝ)) y.manifold ∞),
      (⟨⟨0, mem_ball_self one_pos⟩, z⟩ : openUnitBall 0 × (Fin n → ℝ)) ∈ Φ.source ∧
        Φ (⟨0, mem_ball_self one_pos⟩, z) = x ∧
          ∀ w ∈ Φ.source, y.map (Φ w) =
            (⟨w.1.1, ball_subset_closedBall w.1.2⟩, torusMk w.2) := by
  obtain ⟨e, he, hey⟩ := h
  set pt : openUnitBall 0 := ⟨0, mem_ball_self one_pos⟩ with hpt
  have hsub : ∀ a : openUnitBall 0, a = pt := fun a => Subtype.ext (Subsingleton.elim _ _)
  set π : C(Disc 0 × (Fin n → ℝ), Target 0 n) :=
    ⟨Prod.map id torusMk, continuous_id.prodMap (continuous_torusMk n)⟩ with hπ
  let := targetAction 0 n
  have hπc : IsCoveringMap π := (isQuotientCoveringMap_target 0 n).isCoveringMap
  obtain ⟨g, hg⟩ := y.isHomotopyEquiv
  have hgy : ∀ a, g.toFun a = y.map a := fun a => by rw [hg]
  obtain ⟨H, -⟩ := exists_homotopyEquiv_pullback g π hπc
  set P := {q : y.manifold × (Disc 0 × (Fin n → ℝ)) // g.toFun q.1 = π q.2} with hP
  have : ContractibleSpace P := H.contractibleSpace
  set S : Set P := {q | q.1.1 = e (pt, q.1.2.2)} with hS
  have hec : Continuous e := he.contMDiff.continuous
  have hz2 : Continuous fun q : P => q.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hx1 : Continuous fun q : P => q.1.1 := continuous_fst.comp continuous_subtype_val
  have hSc : IsClosed S := isClosed_eq hx1 (hec.comp (continuous_const.prodMk hz2))
  have hSo : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    obtain ⟨Φ, hΦ, hΦe⟩ := exists_partialDiffeomorph (he (pt, q.1.2.2))
    have hqt : q.1.1 ∈ Φ.target := by
      rw [show q.1.1 = e (pt, q.1.2.2) from hq, hΦe hΦ]
      exact Φ.map_source' hΦ
    have hinv : Φ.invFun q.1.1 = (pt, q.1.2.2) := by
      rw [show q.1.1 = e (pt, q.1.2.2) from hq, hΦe hΦ]
      exact Φ.left_inv' hΦ
    have h₁ : {q' : P | q'.1.1 ∈ Φ.target} ∈ 𝓝 q :=
      hx1.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hqt)
    have h₂ : ∀ᶠ q' : P in 𝓝 q, dist (Φ.invFun q'.1.1).2 q.1.2.2 < 1 / 2 := by
      have hi : ContinuousAt Φ.invFun q.1.1 :=
        Φ.contMDiffOn_invFun.continuousOn.continuousAt (Φ.open_target.mem_nhds hqt)
      have hc : ContinuousAt (fun q' : P => (Φ.invFun q'.1.1).2) q :=
        continuous_snd.continuousAt.comp (hi.comp (f := fun q' : P => q'.1.1) hx1.continuousAt)
      have h := hc.preimage_mem_nhds (ball_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num))
      rw [hinv] at h
      exact h
    have h₃ : ∀ᶠ q' : P in 𝓝 q, dist q'.1.2.2 q.1.2.2 < 1 / 2 :=
      hz2.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [h₁, h₂, h₃] with q' hq₁ hq₂ hq₃
    set w := Φ.invFun q'.1.1 with hw
    have hwΦ : w ∈ Φ.source := Φ.map_target' hq₁
    have hew : e w = q'.1.1 := (hΦe hwΦ).trans (Φ.right_inv' hq₁)
    have htor : torusMk w.2 = torusMk q'.1.2.2 := by
      have h₄ := q'.2
      rw [hgy, ← hew, hey] at h₄
      exact (Prod.ext_iff.1 h₄).2
    have h₅ : w.2 = q'.1.2.2 := by
      funext i
      obtain ⟨m, hm⟩ := (torusMk_eq_iff _ _).1 htor i
      have h₆ : |(m : ℝ)| < 1 := by
        have h₇ : dist w.2 q'.1.2.2 < 1 := by
          refine (dist_triangle_right _ _ q.1.2.2).trans_lt ?_
          linarith
        have h₈ := lt_of_le_of_lt (dist_le_pi_dist w.2 q'.1.2.2 i) h₇
        rwa [Real.dist_eq, hm, add_sub_cancel_left] at h₈
      have h₉ : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h₆)
      rw [hm, h₉, Int.cast_zero, add_zero]
    change q'.1.1 = e (pt, q'.1.2.2)
    rw [← hew, ← h₅, ← hsub w.1]
  have hmem : ∀ z : Fin n → ℝ, g.toFun (e (pt, z)) =
      π (⟨pt.1, ball_subset_closedBall pt.2⟩, z) := fun z => by
    rw [hgy, hey]
    rfl
  have hSu : S = univ := by
    refine IsClopen.eq_univ ⟨hSc, hSo⟩ ?_
    exact ⟨⟨(e (pt, 0), (⟨pt.1, ball_subset_closedBall pt.2⟩, 0)), hmem 0⟩, rfl⟩
  have key : ∀ x (z : Fin n → ℝ), torusMk z = (y.map x).2 → x = e (pt, z) := by
    intro x z hz
    have hx : g.toFun x = π (⟨pt.1, ball_subset_closedBall pt.2⟩, z) := by
      rw [hgy]
      exact Prod.ext (Subtype.ext (Subsingleton.elim _ _)) hz.symm
    have h : (⟨(x, (⟨pt.1, ball_subset_closedBall pt.2⟩, z)), hx⟩ : P) ∈ S := by
      rw [hSu]
      exact mem_univ _
    exact h
  have hlift : ∀ t : Torus n, ∃ z : Fin n → ℝ, torusMk z = t := fun t => by
    choose z hz using fun i => QuotientAddGroup.mk_surjective (t i)
    exact ⟨z, funext hz⟩
  refine ⟨⟨fun x x' hxx => ?_, fun w => ?_⟩, fun x => ?_⟩
  · obtain ⟨z, hz⟩ := hlift (y.map x).2
    rw [key x z hz, key x' z (hxx ▸ hz)]
  · obtain ⟨z, hz⟩ := hlift w.2
    refine ⟨e (pt, z), ?_⟩
    rw [hey]
    exact Prod.ext (Subtype.ext (Subsingleton.elim _ _)) hz
  · obtain ⟨z, hz⟩ := hlift (y.map x).2
    obtain ⟨Φ, hΦ, hΦe⟩ := exists_partialDiffeomorph (he (pt, z))
    refine ⟨z, Φ, hΦ, (hΦe hΦ).symm.trans (key x z hz).symm, fun w hw => ?_⟩
    rw [show Φ w = e w from (hΦe hw).symm]
    exact hey w

end Novikov.WallSurgery.Tori
