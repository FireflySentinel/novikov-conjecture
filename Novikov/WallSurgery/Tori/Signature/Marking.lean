module

public import Novikov.WallSurgery.Tori.Signature.Fundamental

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ} {y y' y'' : StructureRep k n}

structure Cobordism.Marking (c : Cobordism y y') where
  lower : y.manifold → c.data.2.manifold
  upper : y'.manifold → c.data.2.manifold
  isSmoothEmbedding_lower :
    Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞ lower
  isSmoothEmbedding_upper :
    Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞ upper
  range_lower : range lower = lowerFace c.data.2
  range_upper : range upper = upperFace c.data.2
  map_lower : ∀ q, ((c.data.2.map (lower q)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      reflectedHemisphere ((y.map q).1 : EuclideanSpace ℝ (Fin k)) ∧
    (c.data.2.map (lower q)).2 = (y.map q).2
  map_upper : ∀ q, ((c.data.2.map (upper q)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      hemisphere ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) ∧
    (c.data.2.map (upper q)).2 = (y'.map q).2

theorem Cobordism.nonempty_marking (c : Cobordism y y') : Nonempty c.Marking := by
  obtain ⟨i, hi, hr, hm⟩ := c.lower
  obtain ⟨j, hj, hs, hn⟩ := c.upper
  exact ⟨⟨i, j, hi, hj, hr, hs, hm, hn⟩⟩

structure Cobordism.IsGlued {c : Cobordism y y'} {c' : Cobordism y' y''} {d : Cobordism y y''}
    (m : c.Marking) (m' : c'.Marking) (md : d.Marking) where
  left : C(c.data.2.manifold, d.data.2.manifold)
  right : C(c'.data.2.manifold, d.data.2.manifold)
  injective_left : Injective left
  injective_right : Injective right
  range_union : range left ∪ range right = univ
  eq_iff : ∀ p p', left p = right p' ↔ ∃ q, p = m.upper q ∧ p' = m'.lower q
  lower_eq : ∀ q, md.lower q = left (m.lower q)
  upper_eq : ∀ q, md.upper q = right (m'.upper q)
  torus_left : ∀ p, (d.data.2.map (left p)).2 = (c.data.2.map p).2
  torus_right : ∀ p, (d.data.2.map (right p)).2 = (c'.data.2.map p).2
  chain : ∃ z z' zd, c.IsFundamentalChain z ∧ c'.IsFundamentalChain z' ∧ d.IsFundamentalChain zd ∧
    zd - (push ℤ left (k + n + 1) z + push ℤ right (k + n + 1) z') ∈
      LinearMap.range (boundary ℤ (k + n + 1)) ⊔
        supportedIn ℤ (d.boundarySet ∪ left '' c.boundarySet) (k + n + 1)

structure Cobordism.IsReversed {c : Cobordism y y'} {d : Cobordism y' y}
    (m : c.Marking) (md : d.Marking) where
  equiv : d.data.2.manifold ≃ₜ c.data.2.manifold
  equiv_lower : ∀ q, equiv (md.lower q) = m.upper q
  equiv_upper : ∀ q, equiv (md.upper q) = m.lower q
  torus : ∀ p, (c.data.2.map (equiv p)).2 = (d.data.2.map p).2
  chain : ∃ z zd, c.IsFundamentalChain z ∧ d.IsFundamentalChain zd ∧
    push ℤ (equiv : C(d.data.2.manifold, c.data.2.manifold)) (k + n + 1) zd + z ∈
      LinearMap.range (boundary ℤ (k + n + 1)) ⊔ supportedIn ℤ c.boundarySet (k + n + 1)

theorem reflectedHemisphere_eq_hemisphere_iff {v w : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) : reflectedHemisphere v = hemisphere w ↔ v = w ∧ ‖v‖ = 1 := by
  have pos (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : 0 < Real.cos (Real.pi / 2 * r) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [mul_nonneg (div_nonneg Real.pi_pos.le zero_le_two) h0, Real.pi_pos]
    · exact mul_lt_of_lt_one_right (half_pos Real.pi_pos) h1
  have nonneg (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ Real.cos (Real.pi / 2 * r) := by
    rcases h1.lt_or_eq with h | rfl
    · exact (pos r h0 h).le
    · rw [mul_one, Real.cos_pi_div_two]
  constructor
  · intro e
    have hlast : -Real.cos (Real.pi / 2 * ‖v‖) = Real.cos (Real.pi / 2 * ‖w‖) := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) => z (Fin.last k)) e
      simpa only [reflectedHemisphere, hemisphere, Fin.snoc_last] using this
    have hv1 : ‖v‖ = 1 := by
      refine hv.antisymm (not_lt.mp fun h => ?_)
      linarith [pos _ (norm_nonneg v) h, nonneg _ (norm_nonneg w) hw]
    have hw1 : ‖w‖ = 1 := by
      refine hw.antisymm (not_lt.mp fun h => ?_)
      linarith [pos _ (norm_nonneg w) h, nonneg _ (norm_nonneg v) hv]
    refine ⟨?_, hv1⟩
    refine PiLp.ext fun i => ?_
    have := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) => z i.castSucc) e
    simpa only [reflectedHemisphere, hemisphere, Fin.snoc_castSucc, hv1, hw1, mul_one,
      Real.sin_pi_div_two, div_one, one_mul] using this
  · rintro ⟨rfl, h1⟩
    unfold reflectedHemisphere hemisphere
    rw [h1, mul_one, Real.cos_pi_div_two, neg_zero]

theorem Cobordism.boundary_eq_of_equator (c : Cobordism y y) {p p' : c.data.2.manifold}
    (hp : ‖((c.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1)
    (h0 : ((c.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = 0)
    (e : c.data.2.map p = c.data.2.map p') : p = p' := by
  let u : SmoothCobordism.HandleSphere (k + 1) :=
    ⟨(c.data.2.map p).1, mem_sphere_zero_iff_norm.2 hp⟩
  have hu : u ∈ equatorBand k := by
    change |((c.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| <
      Real.sin (Real.pi / 8)
    rw [h0, abs_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have key (q : c.data.2.manifold) (hq : c.data.2.map q = c.data.2.map p) :
      ∃ a, c.data.2.collar.toFun a = q ∧ a.1.1 = u ∧ (a.1.2.2 : ℝ) = 0 ∧
        torusMk a.1.2.1 = (c.data.2.map p).2 := by
    have hm : q ∈ range c.data.2.collar.toFun := by
      rw [c.data.2.collar.range_toFun]
      change c.data.2.map q ∈ collarImage (k + 1) n (equatorBand k)
      rw [hq]
      exact ⟨u, hu, 1, ⟨by norm_num, le_rfl⟩, (one_smul ℝ _).symm⟩
    obtain ⟨a, ha⟩ := hm
    have hm := c.data.2.collar.map_toFun a
    rw [ha, hq] at hm
    have h1 : ((c.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1))) =
        (1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
      congrArg (fun z : Target (k + 1) n => (z.1 : EuclideanSpace ℝ (Fin (k + 1)))) hm
    have h2 : torusMk a.1.2.1 = (c.data.2.map p).2 := (congrArg Prod.snd hm).symm
    have hs := a.1.2.2.2
    have h3 : (a.1.2.2 : ℝ) = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) => ‖v‖) h1
      rw [hp, norm_smul, mem_sphere_zero_iff_norm.1 a.1.1.2, mul_one,
        Real.norm_of_nonneg (by linarith [hs.2])] at this
      linarith
    refine ⟨a, ha, Subtype.ext ?_, h3, h2⟩
    change (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) = (c.data.2.map p).1
    rw [h1, h3, zero_div, sub_zero, one_smul]
  obtain ⟨a, ha, hau, has, hat⟩ := key p rfl
  obtain ⟨b, hb, hbu, hbs, hbt⟩ := key p' e.symm
  rw [← ha, ← hb]
  exact (c.data.2.collar.eq_iff a b).mpr ⟨hau.trans hbu.symm, hat.trans hbt.symm,
    Subtype.ext (has.trans hbs.symm)⟩

theorem Cobordism.Marking.lower_eq_upper_iff {c : Cobordism y y} (m : c.Marking)
    (q q' : y.manifold) : m.lower q = m.upper q' ↔
      q = q' ∧ ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by
  have hle (q : y.manifold) : ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 (y.map q).1.2
  have equator (q : y.manifold) (h1 : ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ = 1) :
      ‖((c.data.2.map (m.lower q)).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 ∧
        ((c.data.2.map (m.lower q)).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = 0 ∧
          c.data.2.map (m.lower q) = c.data.2.map (m.upper q) := by
    have hb : m.lower q ∈ lowerFace c.data.2 := m.range_lower ▸ mem_range_self q
    have h0 : ((c.data.2.map (m.lower q)).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = 0 := by
      rw [(m.map_lower q).1]
      simp only [reflectedHemisphere, Fin.snoc_last, h1, mul_one, Real.cos_pi_div_two, neg_zero]
    refine ⟨hb.2.1, h0, Prod.ext (Subtype.ext ?_) ((m.map_lower q).2.trans (m.map_upper q).2.symm)⟩
    rw [(m.map_lower q).1, (m.map_upper q).1]
    exact (reflectedHemisphere_eq_hemisphere_iff (hle q) (hle q)).mpr ⟨rfl, h1⟩
  constructor
  · intro e
    have hmap := congrArg c.data.2.map e
    have h1 : reflectedHemisphere ((y.map q).1 : EuclideanSpace ℝ (Fin k)) =
        hemisphere ((y.map q').1 : EuclideanSpace ℝ (Fin k)) := by
      rw [← (m.map_lower q).1, ← (m.map_upper q').1, hmap]
    obtain ⟨hv, hn⟩ := (reflectedHemisphere_eq_hemisphere_iff (hle q) (hle q')).mp h1
    have h2 : (y.map q).2 = (y.map q').2 := by
      rw [← (m.map_lower q).2, ← (m.map_upper q').2, hmap]
    have hn' : ‖((y.map q').1 : EuclideanSpace ℝ (Fin k))‖ = 1 := hv ▸ hn
    obtain ⟨g1, g0, -⟩ := equator q hn
    have h3 : c.data.2.map (m.lower q) = c.data.2.map (m.lower q') := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · rw [(m.map_lower q).1, (m.map_lower q').1, hv]
      · rw [(m.map_lower q).2, (m.map_lower q').2, h2]
    have h4 := c.boundary_eq_of_equator g1 g0 h3
    exact ⟨m.isSmoothEmbedding_lower.isEmbedding.injective h4, hn⟩
  · rintro ⟨rfl, h1⟩
    obtain ⟨g1, g0, g2⟩ := equator q h1
    exact c.boundary_eq_of_equator g1 g0 g2

end Novikov.WallSurgery.Tori
