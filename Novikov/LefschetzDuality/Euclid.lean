module

public import Novikov.RealLocalHomology
public import Novikov.IntegralMayerVietoris
public import Novikov.IntegralReducedH0
public import Novikov.IntegralEuclideanLocalHomology

@[expose] public section

noncomputable section

open Set Function Metric Topology OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.LefschetzDuality

theorem puncturedEuclidean_below (n d : ℕ) (h : n + 1 < d) :
    Subsingleton (OAIH ℤ (puncturedSpace (Fin (d + 1) → ℝ)) (n + 1)) := by
  induction n generalizing d with
  | zero =>
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    let E := Fin (e + 2) → ℝ
    have : ContractibleSpace (puncturedProductCover E 1) :=
      puncturedProductCover_contractible E 1 one_ne_zero
    have : ContractibleSpace (puncturedProductCover E (-1)) :=
      puncturedProductCover_contractible E (-1) (by norm_num)
    have := puncturedEuclideanPathConnected e
    have h0 : Subsingleton (oaiReducedH0 ℤ (puncturedSpace E)) := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      refine (Homology.equivOfPathConnected ℤ (puncturedSpace E)).injective ?_
      exact (LinearMap.mem_ker.mp a.2).trans (LinearMap.mem_ker.mp b.2).symm
    have e1 := (oaiHomologyHomotopyEquiv ℤ
      (puncturedEuclideanSuccHomeomorph (e + 2)).toHomotopyEquiv 1).trans
      ((oaiMayerVietorisOne ℤ (puncturedProductCover E 1) (puncturedProductCover E (-1))
        (puncturedProductCover_open E 1) (puncturedProductCover_open E (-1))
        (puncturedProductCover_union E)).trans
        (oaiReducedH0HomotopyEquiv ℤ (puncturedProductIntersectionHomotopyEquiv E)))
    exact e1.injective.subsingleton
  | succ n ih =>
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have := ih e (by omega)
    exact (oaiPuncturedEuclideanShift ℤ (e + 1) n).injective.subsingleton

theorem subsingleton_localHomology (N q : ℕ) (h : q ≠ N) :
    Subsingleton (Relative.Homology ℤ ({0}ᶜ : Set (Fin N → ℝ)) q) := by
  rcases lt_or_gt_of_ne h with h | h
  swap
  · exact RealLocalHomology.Cycles.subsingleton_above N q h
  match N, h with
  | 1, h =>
    obtain rfl : q = 0 := by omega
    have : Nonempty ({0}ᶜ : Set (Fin 1 → ℝ)) := ⟨⟨fun _ => 1, fun h => one_ne_zero
      (congrFun h 0)⟩⟩
    exact Relative.subsingleton_zero ℤ ({0}ᶜ : Set (Fin 1 → ℝ))
  | d + 2, h =>
    have : PathConnectedSpace ({0}ᶜ : Set (Fin (d + 2) → ℝ)) := puncturedEuclideanPathConnected d
    match q, h with
    | 0, _ =>
      exact Relative.subsingleton_zero ℤ ({0}ᶜ : Set (Fin (d + 2) → ℝ))
    | 1, _ => exact Relative.subsingleton_one ℤ ({0}ᶜ : Set (Fin (d + 2) → ℝ))
    | n + 2, h =>
      have : Subsingleton (OAIH ℤ (↥({0}ᶜ : Set (Fin (d + 2) → ℝ))) (n + 1)) :=
        puncturedEuclidean_below n (d + 1) (by omega)
      exact (Relative.connectingEquiv ℤ ({0}ᶜ : Set (Fin (d + 2) → ℝ)) n).injective.subsingleton

def ballRadius (N : ℕ) (r : ℝ) : Set (Fin N → ℝ) := (closedBall 0 r)ᶜ

lemma ballRadius_subset {N : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    ballRadius N r ⊆ ({0}ᶜ : Set (Fin N → ℝ)) := by
  rintro x hx rfl
  exact hx (mem_closedBall_self hr)

def radialPush (N : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    C(({0}ᶜ : Set (Fin N → ℝ)), ballRadius N r) where
  toFun x := ⟨((r + 1) / ‖x.1‖) • x.1, by
    have hx : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2
    change ((r + 1) / ‖x.1‖) • x.1 ∉ closedBall 0 r
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hx.ne']
    linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.fun_smul ?_ continuous_subtype_val) _
    exact continuous_const.div (continuous_norm.comp continuous_subtype_val)
      fun x => (norm_pos_iff.mpr x.2).ne'

lemma radial_segment_norm {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (t : unitInterval) {x : Fin N → ℝ}
    (hx : x ≠ 0) :
    ‖(1 - (t : ℝ)) • ((r + 1) / ‖x‖) • x + (t : ℝ) • x‖ = (1 - t) * (r + 1) + t * ‖x‖ := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h0 := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  rw [smul_smul, ← add_smul, norm_smul, Real.norm_of_nonneg (by positivity), add_mul,
    mul_assoc, div_mul_cancel₀ _ hn.ne']

theorem quasiIso_ballRadius (N : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (Relative.inducedMap ℤ (ballRadius N r) ({0}ᶜ : Set (Fin N → ℝ)) (ContinuousMap.id _)
      (ballRadius_subset hr)).QuasiIso := by
  refine Relative.quasiIso_of_pair ℤ (ballRadius N r) ({0}ᶜ : Set (Fin N → ℝ)) (ContinuousMap.id _)
    (ballRadius_subset hr) ?_ ?_
  · rw [inducedMap_id]
    intro n
    have : (ChainMap.id (singularComplex ℤ (Fin N → ℝ))).homologyMap n = LinearMap.id := by
      apply LinearMap.ext
      intro x
      obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ (Fin N → ℝ)).exists_representative n x
      rfl
    rw [this]
    exact bijective_id
  · refine OAI.Topology.SingularHomology.Homology.quasiIso_of_homotopy_inverse ℤ _
      (radialPush N r hr) ?_ ?_
    · refine ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • ((r + 1) / ‖p.2.1‖) • p.2.1 +
                    (p.1 : ℝ) • p.2.1, ?_⟩
                continuous_toFun := ?_
                map_zero_left := fun x => Subtype.ext ?_
                map_one_left := fun x => Subtype.ext ?_ }⟩
      · have hx : p.2.1 ≠ 0 := ballRadius_subset hr p.2.2
        have hn : r < ‖p.2.1‖ := not_le.mp fun h => p.2.2 (mem_closedBall_zero_iff.mpr h)
        change _ ∉ closedBall (0 : Fin N → ℝ) r
        rw [mem_closedBall_zero_iff, radial_segment_norm hr p.1 hx, not_le]
        have h0 := p.1.2.1
        have h1 := p.1.2.2
        rcases le_total (r + 1) ‖p.2.1‖ with h | h <;> nlinarith
      · refine Continuous.subtype_mk (Continuous.add (Continuous.fun_smul
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
          (Continuous.fun_smul (continuous_const.div
            (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
            fun p => (norm_pos_iff.mpr (ballRadius_subset hr p.2.2)).ne')
            (continuous_subtype_val.comp continuous_snd)))
          (Continuous.fun_smul (continuous_subtype_val.comp continuous_fst)
            (continuous_subtype_val.comp continuous_snd))) _
      · change (1 - (0 : ℝ)) • ((r + 1) / ‖x.1‖) • x.1 + (0 : ℝ) • x.1 = ((r + 1) / ‖x.1‖) • x.1
        rw [sub_zero, one_smul, zero_smul, add_zero]
      · change (1 - (1 : ℝ)) • ((r + 1) / ‖x.1‖) • x.1 + (1 : ℝ) • x.1 = x.1
        rw [sub_self, zero_smul, zero_add, one_smul]
    · refine ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • ((r + 1) / ‖p.2.1‖) • p.2.1 +
                    (p.1 : ℝ) • p.2.1, ?_⟩
                continuous_toFun := ?_
                map_zero_left := fun x => Subtype.ext ?_
                map_one_left := fun x => Subtype.ext ?_ }⟩
      · have hx : p.2.1 ≠ 0 := p.2.2
        have hn : 0 < ‖p.2.1‖ := norm_pos_iff.mpr hx
        intro h
        have h' := congrArg norm (h : _ = (0 : Fin N → ℝ))
        rw [radial_segment_norm hr p.1 hx, norm_zero] at h'
        have h0 := p.1.2.1
        have h1 := p.1.2.2
        rcases le_total (r + 1) ‖p.2.1‖ with h | h <;> nlinarith
      · refine Continuous.subtype_mk (Continuous.add (Continuous.fun_smul
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
          (Continuous.fun_smul (continuous_const.div
            (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
            fun p => (norm_pos_iff.mpr p.2.2).ne')
            (continuous_subtype_val.comp continuous_snd)))
          (Continuous.fun_smul (continuous_subtype_val.comp continuous_fst)
            (continuous_subtype_val.comp continuous_snd))) _
      · change (1 - (0 : ℝ)) • ((r + 1) / ‖x.1‖) • x.1 + (0 : ℝ) • x.1 = ((r + 1) / ‖x.1‖) • x.1
        rw [sub_zero, one_smul, zero_smul, add_zero]
      · change (1 - (1 : ℝ)) • ((r + 1) / ‖x.1‖) • x.1 + (1 : ℝ) • x.1 = x.1
        rw [sub_self, zero_smul, zero_add, one_smul]

end Novikov.LefschetzDuality
