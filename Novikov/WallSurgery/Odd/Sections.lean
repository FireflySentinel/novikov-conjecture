module

public import Novikov.Fibering.Whitehead.Connected

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Fibering.Whitehead OAI.Topology.HomotopyGroup

universe u v

section Glue

variable {Z B : Type*} [TopologicalSpace Z] [TopologicalSpace B]

def glue (a b : C(Z × I, B)) (h : ∀ z, a (z, 1) = b (z, 0)) : C(Z × I, B) :=
  ⟨fun q => if (q.2 : ℝ) ≤ 1 / 2 then a (q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ)))
    else b (q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ) - 1)), by
    have hc : Continuous fun q : Z × I => (q.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    refine Continuous.if_le
      (a.continuous.comp (continuous_fst.prodMk
        (continuous_projIcc.comp (continuous_const.mul hc))))
      (b.continuous.comp (continuous_fst.prodMk
        (continuous_projIcc.comp ((continuous_const.mul hc).sub continuous_const))))
      hc continuous_const fun q hq => ?_
    have h₁ : projIcc (0 : ℝ) 1 zero_le_one (2 * (q.2 : ℝ)) = 1 := by
      rw [hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
      rfl
    have h₀ : projIcc (0 : ℝ) 1 zero_le_one (2 * (q.2 : ℝ) - 1) = 0 := by
      rw [hq, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left]
      rfl
    rw [h₁, h₀]
    exact h q.1⟩

variable {a b : C(Z × I, B)} {h : ∀ z, a (z, 1) = b (z, 0)}

theorem glue_of_le (z : Z) (t : I) (ht : (t : ℝ) ≤ 1 / 2) :
    glue a b h (z, t) = a (z, projIcc 0 1 zero_le_one (2 * (t : ℝ))) := ite_eq_left ht

theorem glue_of_lt (z : Z) (t : I) (ht : ¬(t : ℝ) ≤ 1 / 2) :
    glue a b h (z, t) = b (z, projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) := ite_eq_right ht

theorem glue_zero (z : Z) : glue a b h (z, 0) = a (z, 0) := by
  rw [glue_of_le z 0 (by norm_num), Set.Icc.coe_zero, mul_zero, projIcc_left]
  rfl

theorem glue_one (z : Z) : glue a b h (z, 1) = b (z, 1) := by
  rw [glue_of_lt z 1 (by norm_num), Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
    projIcc_right]
  rfl

theorem glue_const_left (c : C(Z × I, B)) (hc : ∀ z t, c (z, t) = b (z, 0))
    (h : ∀ z, c (z, 1) = b (z, 0)) (z : Z) (t : I) :
    glue c b h (z, t) = b (z, projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) := by
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [glue_of_le z t ht, hc, projIcc_of_le_left zero_le_one (by linarith)]
    rfl
  · rw [glue_of_lt z t ht]

end Glue

section Sections

variable {B : Type*} [TopologicalSpace B] {n : ℕ}

def segmentMap (g : C(Simplex n, B)) (c : C(Simplex n, Simplex n)) : C(Simplex n × I, B) :=
  ⟨fun q => g (mixSimplex q.1 (c q.1) q.2), g.continuous.comp
    (continuous_mixSimplex continuous_fst (c.continuous.comp continuous_fst) continuous_snd)⟩

theorem segmentMap_zero (g : C(Simplex n, B)) (c : C(Simplex n, Simplex n)) (x : Simplex n) :
    segmentMap g c (x, 0) = g x := congrArg g (mixSimplex_zero _ _)

theorem segmentMap_one (g : C(Simplex n, B)) (c : C(Simplex n, Simplex n)) (x : Simplex n) :
    segmentMap g c (x, 1) = g (c x) := congrArg g (mixSimplex_one _ _)

theorem exists_section [SimplyConnectedSpace B] (g : C(Simplex n, B)) (e₀ : B) :
    ∃ p : C(Simplex n × I, B), (∀ x, p (x, 0) = g x) ∧ ∀ x, p (x, 1) = e₀ := by
  let γ : Path (g (vertex 0)) e₀ := (PathConnectedSpace.joined _ _).somePath
  refine ⟨glue (segmentMap g (ContinuousMap.const _ (vertex 0)))
    (γ.toContinuousMap.comp ⟨Prod.snd, continuous_snd⟩) fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [segmentMap_one]
    exact γ.source.symm
  · rw [glue_zero, segmentMap_zero]
  · rw [glue_one]
    exact γ.target

theorem homotopicRel_sections [SimplyConnectedSpace B] (g : C(Simplex n, B)) (e₀ : B) (p p' : C(Simplex n × I, B))
    (h0 : ∀ x, p (x, 0) = g x) (h1 : ∀ x, p (x, 1) = e₀) (h0' : ∀ x, p' (x, 0) = g x)
    (h1' : ∀ x, p' (x, 1) = e₀) : p.HomotopicRel p' (univ ×ˢ {0, 1}) := by
  set v : Simplex n := vertex 0 with hv
  let seg := segmentMap g (ContinuousMap.const _ v)
  have key : ∀ q : C(Simplex n × I, B), (∀ x, q (x, 0) = g x) → (∀ x, q (x, 1) = e₀) →
      ∀ (hj : ∀ x, seg (x, 1) =
        (q.comp ((ContinuousMap.const _ v).prodMap (ContinuousMap.id I))) (x, 0)),
      q.HomotopicRel (glue seg (q.comp ((ContinuousMap.const _ v).prodMap (ContinuousMap.id I)))
        hj) (univ ×ˢ {0, 1}) := by
    intro q q0 q1 hj
    let c : C(Simplex n × I, B) := ⟨fun y => g y.1, g.continuous.comp continuous_fst⟩
    have hc : ∀ x, c (x, 1) = q (x, 0) := fun x => (q0 x).symm
    have first : q.HomotopicRel (glue c q hc) (univ ×ˢ {0, 1}) := by
      let θ : C(I × (Simplex n × I), I) := ⟨fun y => projIcc 0 1 zero_le_one
        ((1 - (y.1 : ℝ)) * y.2.2 + y.1 * (2 * (y.2.2 : ℝ) - 1)), by
        refine continuous_projIcc.comp ?_
        have h₁ : Continuous fun y : I × (Simplex n × I) => (y.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        have h₂ : Continuous fun y : I × (Simplex n × I) => (y.2.2 : ℝ) :=
          continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
        exact ((continuous_const.sub h₁).mul h₂).add
          (h₁.mul ((continuous_const.mul h₂).sub continuous_const))⟩
      refine ⟨⟨⟨⟨fun y => q (y.2.1, θ y), q.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk θ.continuous)⟩, fun y => ?_, fun y => ?_⟩,
        fun s y hy => ?_⟩⟩
      · refine congrArg (fun t => q (y.1, t)) ?_
        change projIcc 0 1 zero_le_one ((1 - ((0 : I) : ℝ)) * y.2 + ((0 : I) : ℝ) * _) = y.2
        rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, projIcc_val]
      · rw [glue_const_left c (fun x t => (q0 x).symm) hc]
        refine congrArg (fun t => q (y.1, t)) ?_
        change projIcc 0 1 zero_le_one ((1 - ((1 : I) : ℝ)) * y.2 +
          ((1 : I) : ℝ) * (2 * (y.2 : ℝ) - 1)) = _
        rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      · refine congrArg (fun t => q (y.1, t)) ?_
        rcases hy.2 with h | h
        · change projIcc 0 1 zero_le_one ((1 - (s : ℝ)) * y.2 + s * (2 * (y.2 : ℝ) - 1)) = y.2
          rw [h, projIcc_of_le_left zero_le_one]
          · rfl
          · rw [Set.Icc.coe_zero]
            linarith [s.2.1]
        · rw [mem_singleton_iff] at h
          change projIcc 0 1 zero_le_one ((1 - (s : ℝ)) * y.2 + s * (2 * (y.2 : ℝ) - 1)) = y.2
          rw [h, Set.Icc.coe_one, show (1 - (s : ℝ)) * 1 + s * (2 * 1 - 1) = 1 by ring,
            projIcc_right]
          rfl
    refine first.trans ?_
    let cs : C(I × Simplex n, Simplex n) := ⟨fun y => mixSimplex y.2 v y.1,
      continuous_mixSimplex continuous_snd continuous_const continuous_fst⟩
    let a : C((I × Simplex n) × I, B) := ⟨fun y => g (mixSimplex y.1.2 (cs y.1) y.2),
      g.continuous.comp (continuous_mixSimplex (continuous_snd.comp continuous_fst)
        (cs.continuous.comp continuous_fst) continuous_snd)⟩
    let b : C((I × Simplex n) × I, B) := q.comp (cs.prodMap (ContinuousMap.id I))
    have hab : ∀ y, a (y, 1) = b (y, 0) := fun y => by
      change g (mixSimplex y.2 (cs y) 1) = q (cs y, 0)
      rw [mixSimplex_one, q0]
    let H : C(I × (Simplex n × I), B) := (glue a b hab).comp
      ⟨fun y => ((y.1, y.2.1), y.2.2), by fun_prop⟩
    have e0 : ∀ x, cs (0, x) = x := fun x => mixSimplex_zero _ _
    have e1 : ∀ x, cs (1, x) = v := fun x => mixSimplex_one _ _
    have self : ∀ (x : Simplex n) (t : I), mixSimplex x x t = x := fun x t =>
      Subtype.ext (funext fun i => by
        change (1 - (t : ℝ)) * x.1 i + t * x.1 i = x.1 i
        ring)
    refine ⟨⟨⟨H, fun y => ?_, fun y => ?_⟩, fun s y hy => ?_⟩⟩
    · obtain ⟨x, t⟩ := y
      change glue a b hab ((0, x), t) = glue c q hc (x, t)
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [glue_of_le _ t ht, glue_of_le _ t ht]
        change g (mixSimplex x (cs (0, x)) _) = g x
        rw [e0, self]
      · rw [glue_of_lt _ t ht, glue_of_lt _ t ht]
        change q (cs (0, x), _) = q (x, _)
        rw [e0]
        rfl
    · obtain ⟨x, t⟩ := y
      change glue a b hab ((1, x), t) = glue seg _ hj (x, t)
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [glue_of_le _ t ht, glue_of_le _ t ht]
        change g (mixSimplex x (cs (1, x)) _) = g (mixSimplex x v _)
        rw [e1]
      · rw [glue_of_lt _ t ht, glue_of_lt _ t ht]
        change q (cs (1, x), _) = q (v, _)
        rw [e1]
    · obtain ⟨x, t⟩ := y
      change glue a b hab ((s, x), t) = glue c q hc (x, t)
      rcases hy.2 with h | h
      · change t = 0 at h
        rw [h, glue_zero, glue_zero]
        change g (mixSimplex x (cs (s, x)) 0) = g x
        rw [mixSimplex_zero]
      · change t = 1 at h
        rw [h, glue_one, glue_one]
        change q (cs (s, x), 1) = q (x, 1)
        rw [q1, q1]
  have hj : ∀ x, seg (x, 1) =
      (p.comp ((ContinuousMap.const _ v).prodMap (ContinuousMap.id I))) (x, 0) := fun x =>
    (segmentMap_one _ _ _).trans (h0 v).symm
  have hj' : ∀ x, seg (x, 1) =
      (p'.comp ((ContinuousMap.const _ v).prodMap (ContinuousMap.id I))) (x, 0) := fun x =>
    (segmentMap_one _ _ _).trans (h0' v).symm
  refine (key p h0 h1 hj).trans (ContinuousMap.HomotopicRel.trans ?_ (key p' h0' h1' hj').symm)
  let γ : Path (g v) e₀ :=
    { toFun := fun t => p (v, t)
      continuous_toFun := p.continuous.comp (continuous_const.prodMk continuous_id)
      source' := h0 v
      target' := h1 v }
  let γ' : Path (g v) e₀ :=
    { toFun := fun t => p' (v, t)
      continuous_toFun := p'.continuous.comp (continuous_const.prodMk continuous_id)
      source' := h0' v
      target' := h1' v }
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic γ γ'
  let a : C((I × Simplex n) × I, B) := seg.comp
    ((⟨Prod.snd, continuous_snd⟩ : C(I × Simplex n, Simplex n)).prodMap (ContinuousMap.id I))
  let b : C((I × Simplex n) × I, B) := F.toHomotopy.toContinuousMap.comp
    ⟨fun y => (y.1.1, y.2), by fun_prop⟩
  have hab : ∀ y, a (y, 1) = b (y, 0) := fun y => by
    change seg (y.2, 1) = F (y.1, 0)
    rw [segmentMap_one, F.source]
    rfl
  let H : C(I × (Simplex n × I), B) := (glue a b hab).comp
    ⟨fun y => ((y.1, y.2.1), y.2.2), by fun_prop⟩
  refine ⟨⟨⟨H, fun y => ?_, fun y => ?_⟩, fun s y hy => ?_⟩⟩
  · obtain ⟨x, t⟩ := y
    change glue a b hab ((0, x), t) = glue seg _ hj (x, t)
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [glue_of_le _ t ht, glue_of_le _ t ht]
      rfl
    · rw [glue_of_lt _ t ht, glue_of_lt _ t ht]
      exact F.apply_zero _
  · obtain ⟨x, t⟩ := y
    change glue a b hab ((1, x), t) = glue seg _ hj' (x, t)
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [glue_of_le _ t ht, glue_of_le _ t ht]
      rfl
    · rw [glue_of_lt _ t ht, glue_of_lt _ t ht]
      exact F.apply_one _
  · obtain ⟨x, t⟩ := y
    change glue a b hab ((s, x), t) = glue seg _ hj (x, t)
    rcases hy.2 with h | h
    · change t = 0 at h
      rw [h, glue_zero, glue_zero]
      rfl
    · change t = 1 at h
      rw [h, glue_one, glue_one]
      change F (s, 1) = p (v, 1)
      rw [F.target, h1]

end Sections

end Novikov.WallSurgery.Odd
