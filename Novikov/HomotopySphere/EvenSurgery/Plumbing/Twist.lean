module

public import Novikov.HomotopySphere.EvenSurgery.Plumbing.Framing
public import Novikov.HomotopySphere.PontryaginThom
public import Novikov.SerreClass.Sphere.Finite
public import Mathlib.Topology.Compactification.OnePoint.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Matrix Filter
open scoped unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)

variable {s k : ℕ}

abbrev Rotations (k : ℕ) : Type := Matrix.specialOrthogonalGroup (Fin k) ℝ

theorem rotations_transpose_mul (g : Rotations k) :
    (g : Matrix (Fin k) (Fin k) ℝ)ᵀ * g = 1 :=
  (mem_orthogonalGroup_iff' (Fin k) ℝ).mp (mem_specialOrthogonalGroup_iff.mp g.2).1

theorem rotations_mul_transpose (g : Rotations k) :
    (g : Matrix (Fin k) (Fin k) ℝ) * (g : Matrix (Fin k) (Fin k) ℝ)ᵀ = 1 :=
  (mem_orthogonalGroup_iff (Fin k) ℝ).mp (mem_specialOrthogonalGroup_iff.mp g.2).1

def twistHomeomorph {P : Type*} [TopologicalSpace P] (b : C(P, Rotations k)) :
    P × (Fin k → ℝ) ≃ₜ P × (Fin k → ℝ) where
  toFun p := (p.1, (b p.1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ p.2)
  invFun p := (p.1, (b p.1 : Matrix (Fin k) (Fin k) ℝ)ᵀ *ᵥ p.2)
  left_inv p := Prod.ext rfl (by
    change (b p.1 : Matrix (Fin k) (Fin k) ℝ)ᵀ *ᵥ ((b p.1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ p.2) = p.2
    rw [mulVec_mulVec, rotations_transpose_mul, one_mulVec])
  right_inv p := Prod.ext rfl (by
    change (b p.1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ ((b p.1 : Matrix (Fin k) (Fin k) ℝ)ᵀ *ᵥ p.2) = p.2
    rw [mulVec_mulVec, rotations_mul_transpose, one_mulVec])
  continuous_toFun := continuous_fst.prodMk
    ((continuous_subtype_val.comp (b.continuous.comp continuous_fst)).matrix_mulVec continuous_snd)
  continuous_invFun := continuous_fst.prodMk
    ((continuous_subtype_val.comp (b.continuous.comp continuous_fst)).matrix_transpose.matrix_mulVec
      continuous_snd)

abbrev Ambient (s k : ℕ) : Type := OnePoint (Fin (s + (k + 1)) → ℝ)

abbrev Frames (k : ℕ) : Type := OnePoint (Fin (k + 1) → ℝ)

theorem isOpenEmbedding_radialTube :
    IsOpenEmbedding (radialTube (n := s) (k := k)) :=
  isSmoothOpenEmbedding_radialTube.isOpenEmbedding

def collapseEmbedding {P : Type*} [TopologicalSpace P] (b : C(HandleSphere (s + 1) × P,
    Rotations (k + 1))) (p : (HandleSphere (s + 1) × P) × (Fin (k + 1) → ℝ)) : Ambient s k × P :=
  ((radialTube (p.1.1, (b p.1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ p.2) :
    Fin (s + (k + 1)) → ℝ), p.1.2)

theorem isOpenEmbedding_collapseEmbedding {P : Type*} [TopologicalSpace P]
    (b : C(HandleSphere (s + 1) × P, Rotations (k + 1))) :
    IsOpenEmbedding (collapseEmbedding b) := by
  let swap : (HandleSphere (s + 1) × P) × (Fin (k + 1) → ℝ) ≃ₜ
      (HandleSphere (s + 1) × (Fin (k + 1) → ℝ)) × P :=
    (Homeomorph.prodAssoc _ _ _).trans (((Homeomorph.refl _).prodCongr
      (Homeomorph.prodComm _ _)).trans (Homeomorph.prodAssoc _ _ _).symm)
  have tube : IsOpenEmbedding (Prod.map (fun q : HandleSphere (s + 1) × (Fin (k + 1) → ℝ) =>
      (radialTube q : Ambient s k)) (id : P → P)) :=
    (OnePoint.isOpenEmbedding_coe.comp isOpenEmbedding_radialTube).prodMap .id
  exact (tube.comp swap.isOpenEmbedding).comp (twistHomeomorph b).isOpenEmbedding

def collapseFamily {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    (b : C(HandleSphere (s + 1) × P, Rotations (k + 1))) : C(Ambient s k × P, Frames k) :=
  ⟨extend (collapseEmbedding b) (fun p => (p.2 : Frames k)) fun _ => OnePoint.infty,
    continuous_extend_onePoint (isOpenEmbedding_collapseEmbedding b) continuous_snd fun K hK => by
      have h : (Prod.snd : (HandleSphere (s + 1) × P) × (Fin (k + 1) → ℝ) → _) ⁻¹' K =
          univ ×ˢ K := by
        ext
        simp
      rw [h]
      exact isCompact_univ.prod hK⟩

theorem collapseFamily_tube {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    (b : C(HandleSphere (s + 1) × P, Rotations (k + 1))) (u : HandleSphere (s + 1)) (t : P)
    (v : Fin (k + 1) → ℝ) :
    collapseFamily b
        ((radialTube (u, (b (u, t) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ v) :
          Fin (s + (k + 1)) → ℝ), t) = (v : Frames k) :=
  (isOpenEmbedding_collapseEmbedding b).injective.extend_apply (fun p => (p.2 : Frames k))
    (fun _ => OnePoint.infty) ((u, t), v)

theorem collapseFamily_outside {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    (b : C(HandleSphere (s + 1) × P, Rotations (k + 1))) (y : Ambient s k) (t : P)
    (h : ∀ u v, ((radialTube (u, v) : Fin (s + (k + 1)) → ℝ) : Ambient s k) ≠ y) :
    collapseFamily b (y, t) = OnePoint.infty := by
  refine extend_apply' (f := collapseEmbedding b) (fun p => (p.2 : Frames k))
    (fun _ => OnePoint.infty) (y, t) ?_
  rintro ⟨p, hp⟩
  exact h _ _ (congrArg Prod.fst hp)

def collapseMap (a : C(HandleSphere (s + 1), Rotations (k + 1))) : C(Ambient s k, Frames k) :=
  (collapseFamily (P := Unit) (a.comp ContinuousMap.fst)).comp
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ ()))

theorem collapseMap_tube (a : C(HandleSphere (s + 1), Rotations (k + 1)))
    (u : HandleSphere (s + 1)) (v : Fin (k + 1) → ℝ) :
    collapseMap a ((radialTube (u, (a u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ v) :
      Fin (s + (k + 1)) → ℝ)) = (v : Frames k) :=
  collapseFamily_tube (P := Unit) (a.comp ContinuousMap.fst) u () v

theorem collapseMap_outside (a : C(HandleSphere (s + 1), Rotations (k + 1))) (y : Ambient s k)
    (h : ∀ u v, ((radialTube (u, v) : Fin (s + (k + 1)) → ℝ) : Ambient s k) ≠ y) :
    collapseMap a y = OnePoint.infty :=
  collapseFamily_outside (P := Unit) (a.comp ContinuousMap.fst) y () h

theorem collapseMap_infty (a : C(HandleSphere (s + 1), Rotations (k + 1))) :
    collapseMap a (OnePoint.infty : Ambient s k) = OnePoint.infty :=
  collapseMap_outside a _ fun _ _ => OnePoint.coe_ne_infty _

theorem homotopicRel_collapseMap {a b : C(HandleSphere (s + 1), Rotations (k + 1))}
    (H : a.Homotopy b) :
    (collapseMap a).HomotopicRel (collapseMap b) {(OnePoint.infty : Ambient s k)} := by
  let family : C(HandleSphere (s + 1) × I, Rotations (k + 1)) :=
    H.toContinuousMap.comp ContinuousMap.prodSwap
  let G := collapseFamily family
  have at_time : ∀ (t : I) (c : C(HandleSphere (s + 1), Rotations (k + 1))),
      (∀ u, family (u, t) = c u) → ∀ y, G (y, t) = collapseMap c y := by
    intro t c hc y
    by_cases h : ∃ u v, ((radialTube (u, v) : Fin (s + (k + 1)) → ℝ) : Ambient s k) = y
    · obtain ⟨u, v, rfl⟩ := h
      have e : v = (c u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ
          ((c u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)ᵀ *ᵥ v) := by
        rw [mulVec_mulVec, rotations_mul_transpose, one_mulVec]
      conv_lhs => rw [e, ← hc u]
      conv_rhs => rw [e]
      rw [collapseFamily_tube family u t, collapseMap_tube, hc u]
    · push Not at h
      rw [collapseMap_outside c y h]
      exact collapseFamily_outside family y t h
  refine ⟨{ toFun := fun q => G (q.2, q.1)
            continuous_toFun := G.continuous.comp continuous_swap
            map_zero_left := fun y => at_time 0 a (fun u => H.apply_zero u) y
            map_one_left := fun y => at_time 1 b (fun u => H.apply_one u) y
            prop' := fun t y hy => ?_ }⟩
  rw [mem_singleton_iff] at hy
  subst hy
  change G (OnePoint.infty, t) = collapseMap a OnePoint.infty
  rw [collapseMap_infty]
  exact collapseFamily_outside family _ t fun _ _ => OnePoint.coe_ne_infty _

def rayShift (k : ℕ) (b : HandleSphere (s + 1)) : Fin (s + (k + 1)) → ℝ := sphereJoin s k b.1 0

def ray (b : HandleSphere (s + 1)) : Set (EuclideanSpace ℝ (Fin (s + 1))) :=
  (fun r : ℝ => r • b.1) '' Ici 0

theorem isClosed_ray (b : HandleSphere (s + 1)) : IsClosed (ray b) := by
  have h : ray b = {y | y = ‖y‖ • b.1} := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      change r • b.1 = ‖r • b.1‖ • b.1
      rw [norm_smul, Real.norm_of_nonneg hr, mem_sphere_zero_iff_norm.mp b.2,
        mul_one]
    · intro hy
      exact ⟨‖y‖, norm_nonneg y, hy.symm⟩
  rw [h]
  exact isClosed_eq continuous_id (continuous_norm.smul continuous_const)

theorem ray_nonempty (b : HandleSphere (s + 1)) : (ray b).Nonempty := ⟨0, 0, le_refl (0 : ℝ), zero_smul _ _⟩

def rayDistance (b : HandleSphere (s + 1)) (y : Fin (s + (k + 1)) → ℝ) : ℝ := min 1 (infDist (sphereSplit s k y).1 (ray b))

theorem continuous_rayDistance (b : HandleSphere (s + 1)) : Continuous (rayDistance (k := k) b) :=
  continuous_const.min ((continuous_infDist_pt _).comp contDiff_sphereSplit.continuous.fst)

theorem rayDistance_eq_zero_iff (b : HandleSphere (s + 1)) (y : Fin (s + (k + 1)) → ℝ) :
    rayDistance b y = 0 ↔ (sphereSplit s k y).1 ∈ ray b := by
  rw [(isClosed_ray b).mem_iff_infDist_zero (ray_nonempty b)]
  constructor
  · intro h
    rcases min_choice 1 (infDist (sphereSplit s k y).1 (ray b)) with e | e
    · exact absurd (e.symm.trans h) one_ne_zero
    · exact e.symm.trans h
  · intro h
    change min 1 _ = 0
    rw [h]
    exact min_eq_right zero_le_one

theorem rayShift_ne (b : HandleSphere (s + 1)) (y : Fin (s + (k + 1)) → ℝ) (t : ℝ) (ht : 0 < t)
    (h : (sphereSplit s k y).1 ∈ ray b) : y + t • rayShift k b ≠ 0 := by
  intro zero
  obtain ⟨r, hr, e⟩ := h
  have first : (sphereSplit s k (y + t • rayShift k b)).1 =
      (sphereSplit s k y).1 + t • b.1 := by
    have shift : (sphereSplit s k (rayShift k b)).1 = b.1 :=
      congrArg Prod.fst (sphereSplit_sphereJoin b.1 (0 : Fin k → ℝ))
    refine PiLp.ext fun i => ?_
    rw [← shift]
    rfl
  have z : (sphereSplit s k (y + t • rayShift k b)).1 = 0 := by
    rw [zero]
    exact PiLp.ext fun _ => rfl
  rw [first, ← e, ← add_smul] at z
  have pos : r + t ≠ 0 := (add_pos_of_nonneg_of_pos hr ht).ne'
  exact (smul_ne_zero pos (ne_zero_of_mem_unit_sphere b)) z

def pushDenominator (b : HandleSphere (s + 1)) (y : Fin (s + (k + 1)) → ℝ) (t : I) : ℝ := (1 - t) + t * rayDistance b y

def pushValue (b : HandleSphere (s + 1)) (y : Fin (s + (k + 1)) → ℝ) (t : I) : Ambient s k :=
  if pushDenominator b y t = 0 then OnePoint.infty
  else (((pushDenominator b y t)⁻¹ • (y + (t : ℝ) • rayShift k b) :
    Fin (s + (k + 1)) → ℝ) : Ambient s k)

theorem pushDenominator_mem (b : HandleSphere (s + 1)) (y : Fin (s + (k + 1)) → ℝ) (t : I) :
    0 ≤ pushDenominator b y t ∧ pushDenominator b y t ≤ 1 := by
  have d0 : 0 ≤ rayDistance b y := le_min zero_le_one infDist_nonneg
  have d1 : rayDistance b y ≤ 1 := min_le_left _ _
  refine ⟨add_nonneg (by linarith [t.2.2]) (mul_nonneg t.2.1 d0), ?_⟩
  have := mul_le_mul_of_nonneg_left d1 t.2.1
  unfold pushDenominator
  linarith

theorem norm_push_ge (b : HandleSphere (s + 1)) (y : Fin (s + (k + 1)) → ℝ) (t : I) (h : pushDenominator b y t ≠ 0) :
    ‖y‖ - ‖rayShift k b‖ ≤ ‖(pushDenominator b y t)⁻¹ • (y + (t : ℝ) • rayShift k b)‖ := by
  have d := pushDenominator_mem b y t
  have dpos : 0 < pushDenominator b y t := lt_of_le_of_ne d.1 (Ne.symm h)
  have low : ‖y‖ - ‖rayShift k b‖ ≤ ‖y + (t : ℝ) • rayShift k b‖ := by
    have h1 := norm_sub_norm_le y (-((t : ℝ) • rayShift k b))
    rw [norm_neg, sub_neg_eq_add, norm_smul, Real.norm_of_nonneg t.2.1] at h1
    have h2 := mul_le_of_le_one_left (norm_nonneg (rayShift k b)) t.2.2
    linarith
  rw [norm_smul, norm_inv, Real.norm_of_nonneg dpos.le]
  exact low.trans (le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ dpos).mpr d.2))

theorem tendsto_coe_infty {α : Type*} {l : Filter α} {f : α → Fin (s + (k + 1)) → ℝ}
    (h : Tendsto (fun a => ‖f a‖) l atTop) :
    Tendsto (fun a => (f a : Ambient s k)) l (𝓝 OnePoint.infty) := by
  have c : Tendsto f l (cocompact (Fin (s + (k + 1)) → ℝ)) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.mp h
  refine Tendsto.comp ?_ c
  rw [← coclosedCompact_eq_cocompact]
  exact OnePoint.tendsto_coe_infty

def pushMap (b : HandleSphere (s + 1)) : C(Ambient s k × I, Ambient s k) := by
  refine ⟨fun q => q.1.elim OnePoint.infty fun y => pushValue b y q.2, ?_⟩
  refine continuous_iff_continuousAt.mpr fun ⟨y, t⟩ => ?_
  induction y using OnePoint.rec with
  | infty =>
    change Tendsto _ (𝓝 (OnePoint.infty, t)) (𝓝 OnePoint.infty)
    refine (OnePoint.hasBasis_nhds_infty.tendsto_right_iff).mpr fun K hK => ?_
    obtain ⟨R, hR⟩ := hK.2.isBounded.subset_closedBall (0 : Fin (s + (k + 1)) → ℝ)
    let big := R + ‖rayShift k b‖
    have nbhd : ((↑) '' (closedBall (0 : Fin (s + (k + 1)) → ℝ) big)ᶜ ∪ {OnePoint.infty} :
        Set (Ambient s k)) ∈ 𝓝 (OnePoint.infty : Ambient s k) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem
        ⟨isClosed_closedBall, isCompact_closedBall (0 : Fin (s + (k + 1)) → ℝ) big⟩
    filter_upwards [prod_mem_nhds nbhd univ_mem] with q hq
    rcases hq.1 with ⟨y, hy, e⟩ | e
    · rw [← e]
      change pushValue b y q.2 ∈ _
      unfold pushValue
      split_ifs with h
      · exact Or.inr rfl
      · refine Or.inl ⟨_, fun inK => ?_, rfl⟩
        have h1 := mem_closedBall_zero_iff.mp (hR inK)
        have h2 := norm_push_ge b y q.2 h
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
        change R + ‖rayShift k b‖ < ‖y‖ at hy
        linarith
    · rw [mem_singleton_iff] at e
      rw [e]
      exact Or.inr rfl
  | coe y =>
    have emb : IsOpenEmbedding (Prod.map ((↑) : (Fin (s + (k + 1)) → ℝ) → Ambient s k)
        (id : I → I)) := OnePoint.isOpenEmbedding_coe.prodMap .id
    refine (emb.continuousAt_iff (x := (y, t))).mp ?_
    change ContinuousAt (fun q : (Fin (s + (k + 1)) → ℝ) × I => pushValue b q.1 q.2) (y, t)
    have den : Continuous fun q : (Fin (s + (k + 1)) → ℝ) × I => pushDenominator b q.1 q.2 :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_snd).mul
          ((continuous_rayDistance b).comp continuous_fst))
    have num : Continuous fun q : (Fin (s + (k + 1)) → ℝ) × I =>
        q.1 + (q.2 : ℝ) • rayShift k b :=
      continuous_fst.add ((continuous_subtype_val.comp continuous_snd).smul continuous_const)
    by_cases h : pushDenominator b y t = 0
    · have value : pushValue b y t = OnePoint.infty := ite_eq_left h
      change Tendsto _ (𝓝 (y, t)) (𝓝 (pushValue b y t))
      rw [value]
      have d0 : rayDistance b y = 0 ∧ t = 1 := by
        have dnn : 0 ≤ rayDistance b y := le_min zero_le_one infDist_nonneg
        have h1 : (0 : ℝ) ≤ 1 - t := by linarith [t.2.2]
        have h2 := mul_nonneg t.2.1 dnn
        have e1 : (1 : ℝ) - t = 0 := by
          unfold pushDenominator at h
          linarith
        have et : (t : ℝ) = 1 := by linarith
        refine ⟨?_, Subtype.ext et⟩
        unfold pushDenominator at h
        rw [et] at h
        linarith
      have nonzero : y + (t : ℝ) • rayShift k b ≠ 0 :=
        rayShift_ne b y t (by rw [d0.2]; exact zero_lt_one) ((rayDistance_eq_zero_iff b y).mp d0.1)
      have big : Tendsto (fun q : (Fin (s + (k + 1)) → ℝ) × I =>
          ‖q.1 + (q.2 : ℝ) • rayShift k b‖ / pushDenominator b q.1 q.2)
          (𝓝[{q | pushDenominator b q.1 q.2 ≠ 0}] (y, t)) atTop := by
        have n1 := (num.norm.tendsto (y, t)).mono_left
          (nhdsWithin_le_nhds (s := {q | pushDenominator b q.1 q.2 ≠ 0}))
        have d1 : Tendsto (fun q : (Fin (s + (k + 1)) → ℝ) × I => pushDenominator b q.1 q.2)
            (𝓝[{q | pushDenominator b q.1 q.2 ≠ 0}] (y, t)) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have := (den.tendsto (y, t)).mono_left
              (nhdsWithin_le_nhds (s := {q | pushDenominator b q.1 q.2 ≠ 0}))
            rwa [h] at this
          · filter_upwards [self_mem_nhdsWithin] with q hq
            exact lt_of_le_of_ne (pushDenominator_mem b q.1 q.2).1 (Ne.symm hq)
        exact n1.pos_mul_atTop (norm_pos_iff.mpr nonzero) (tendsto_inv_nhdsGT_zero.comp d1)
      refine tendsto_nhds.mpr fun U hU mU => ?_
      have other : ∀ᶠ q in 𝓝[{q | pushDenominator b q.1 q.2 ≠ 0}] (y, t),
          pushValue b q.1 q.2 ∈ U := by
        have h1 : Tendsto (fun q : (Fin (s + (k + 1)) → ℝ) × I =>
            (((pushDenominator b q.1 q.2)⁻¹ • (q.1 + (q.2 : ℝ) • rayShift k b) :
              Fin (s + (k + 1)) → ℝ) : Ambient s k))
            (𝓝[{q | pushDenominator b q.1 q.2 ≠ 0}] (y, t)) (𝓝 OnePoint.infty) := by
          refine tendsto_coe_infty (big.congr' ?_)
          filter_upwards [self_mem_nhdsWithin] with q hq
          have dpos : 0 < pushDenominator b q.1 q.2 :=
            lt_of_le_of_ne (pushDenominator_mem b q.1 q.2).1 (Ne.symm hq)
          rw [norm_smul, norm_inv, Real.norm_of_nonneg dpos.le, div_eq_inv_mul]
        filter_upwards [h1 (hU.mem_nhds mU), self_mem_nhdsWithin] with q hq ne
        rw [pushValue, ite_eq_right ne]
        exact hq
      rw [eventually_nhdsWithin_iff] at other
      filter_upwards [other] with q hq
      by_cases hz : pushDenominator b q.1 q.2 = 0
      · change pushValue b q.1 q.2 ∈ U
        rw [pushValue, ite_eq_left hz]
        exact mU
      · exact hq hz
    · have near : ∀ᶠ q : (Fin (s + (k + 1)) → ℝ) × I in 𝓝 (y, t),
          pushDenominator b q.1 q.2 ≠ 0 := den.continuousAt.eventually_ne h
      have formula : ContinuousAt (fun q : (Fin (s + (k + 1)) → ℝ) × I =>
          (((pushDenominator b q.1 q.2)⁻¹ • (q.1 + (q.2 : ℝ) • rayShift k b) :
            Fin (s + (k + 1)) → ℝ) : Ambient s k)) (y, t) :=
        OnePoint.continuous_coe.continuousAt.comp ((den.continuousAt.inv₀ h).smul num.continuousAt)
      refine formula.congr ?_
      filter_upwards [near] with q hq
      exact (ite_eq_right hq).symm

theorem pushMap_infty (b : HandleSphere (s + 1)) (t : I) : pushMap (k := k) b (OnePoint.infty, t) = OnePoint.infty :=
  rfl

theorem pushMap_zero (b : HandleSphere (s + 1)) (y : Ambient s k) : pushMap b (y, 0) = y := by
  induction y using OnePoint.rec with
  | infty => rfl
  | coe y =>
    change pushValue b y 0 = _
    have e : pushDenominator b y 0 = 1 := by
      change (1 - (0 : ℝ)) + 0 * rayDistance b y = 1
      ring
    rw [pushValue, e, ite_eq_right one_ne_zero, inv_one, one_smul]
    change ((y + (0 : ℝ) • rayShift k b : Fin (s + (k + 1)) → ℝ) : Ambient s k) = _
    rw [zero_smul, add_zero]

theorem pushMap_one_ray (b : HandleSphere (s + 1)) (y : Fin (s + (k + 1)) → ℝ) (h : (sphereSplit s k y).1 ∈ ray b) :
    pushMap b ((y : Ambient s k), 1) = OnePoint.infty := by
  change pushValue b y 1 = _
  have e : pushDenominator b y 1 = 0 := by
    change (1 - (1 : ℝ)) + 1 * rayDistance b y = 0
    rw [(rayDistance_eq_zero_iff b y).mpr h]
    ring
  exact ite_eq_left e

def coneValue (φ : C(HandleSphere (s + 1), HandleSphere (s + 1)))
    (a : EuclideanSpace ℝ (Fin (s + 1))) : EuclideanSpace ℝ (Fin (s + 1)) :=
  if h : a = 0 then 0
  else ‖a‖ • (φ ⟨‖a‖⁻¹ • a, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm h)⟩).1

theorem norm_coneValue (φ : C(HandleSphere (s + 1), HandleSphere (s + 1)))
    (a : EuclideanSpace ℝ (Fin (s + 1))) : ‖coneValue φ a‖ = ‖a‖ := by
  unfold coneValue
  split_ifs with h
  · rw [h]
  · rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.mp (φ _).2, mul_one]

theorem coneValue_smul (φ : C(HandleSphere (s + 1), HandleSphere (s + 1)))
    (u : HandleSphere (s + 1)) (r : ℝ) (hr : 0 ≤ r) : coneValue φ (r • u.1) = r • (φ u).1 := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [zero_smul, zero_smul]
    exact dite_eq_left rfl
  have nu : ‖r • u.1‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
  have ne : r • u.1 ≠ 0 := smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere u)
  unfold coneValue
  rw [dite_eq_right ne]
  have e : (⟨‖r • u.1‖⁻¹ • (r • u.1),
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm ne)⟩ : HandleSphere (s + 1)) = u :=
    Subtype.ext (by
      change ‖r • u.1‖⁻¹ • (r • u.1) = u.1
      rw [nu, inv_smul_smul₀ hr.ne'])
  rw [e, nu]

theorem continuous_coneValue (φ : C(HandleSphere (s + 1), HandleSphere (s + 1))) :
    Continuous (coneValue φ) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  by_cases h : a = 0
  · subst h
    have z : coneValue φ 0 = 0 := dite_eq_left rfl
    change Tendsto _ _ (𝓝 (coneValue φ 0))
    rw [z]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simp only [norm_coneValue]
    exact tendsto_norm_zero
  have away : ContinuousOn (coneValue φ) {0}ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have ne : ∀ b : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (s + 1)))), b.1 ≠ 0 := fun b => b.2
    have unit : Continuous fun b : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (s + 1)))) =>
        (⟨‖b.1‖⁻¹ • b.1, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (ne b))⟩ :
          HandleSphere (s + 1)) :=
      (((continuous_subtype_val.norm).inv₀ fun b => norm_ne_zero_iff.mpr (ne b)).smul
        continuous_subtype_val).subtype_mk _
    refine ((continuous_subtype_val.norm).smul
      (continuous_subtype_val.comp (φ.continuous.comp unit))).congr fun b => ?_
    change _ = dite _ _ _
    rw [dite_eq_right (ne b)]
    rfl
  exact away.continuousAt (isOpen_compl_singleton.mem_nhds h)

def joinedCone (φ : C(HandleSphere (s + 1), HandleSphere (s + 1)))
    (y : Fin (s + (k + 1)) → ℝ) : Fin (s + (k + 1)) → ℝ :=
  sphereJoin s k (coneValue φ (sphereSplit s k y).1) (sphereSplit s k y).2

theorem continuous_joinedCone (φ : C(HandleSphere (s + 1), HandleSphere (s + 1))) :
    Continuous (joinedCone (k := k) φ) :=
  contDiff_sphereJoin.continuous.comp
    (((continuous_coneValue φ).comp contDiff_sphereSplit.continuous.fst).prodMk
      contDiff_sphereSplit.continuous.snd)

theorem joinedCone_joinedCone_norm (φ : C(HandleSphere (s + 1), HandleSphere (s + 1)))
    (R : ℝ) : ∃ B, ∀ y : Fin (s + (k + 1)) → ℝ, ‖joinedCone φ y‖ ≤ R → ‖y‖ ≤ B := by
  have compact : IsCompact ((fun q : EuclideanSpace ℝ (Fin (s + 1)) × (Fin k → ℝ) =>
      sphereJoin s k q.1 q.2) '' (closedBall 0 (Real.sqrt (s + 1) * R) ×ˢ closedBall 0 R)) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
      contDiff_sphereJoin.continuous
  obtain ⟨B, hB⟩ := compact.isBounded.subset_closedBall (0 : Fin (s + (k + 1)) → ℝ)
  refine ⟨B, fun y hy => mem_closedBall_zero_iff.mp (hB ?_)⟩
  have R0 : 0 ≤ R := (norm_nonneg _).trans hy
  have coord : ∀ i, |joinedCone φ y i| ≤ R := fun i => (norm_le_pi_norm (joinedCone φ y) i).trans hy
  have split : sphereSplit s k (joinedCone φ y) =
      (coneValue φ (sphereSplit s k y).1, (sphereSplit s k y).2) := sphereSplit_sphereJoin _ _
  refine ⟨(sphereSplit s k y), ⟨?_, ?_⟩, sphereJoin_sphereSplit y⟩
  · rw [mem_closedBall_zero_iff, ← norm_coneValue φ]
    have c : ∀ i, |coneValue φ (sphereSplit s k y).1 i| ≤ R := by
      intro i
      have e : (coneValue φ (sphereSplit s k y).1) i =
          (sphereSplit s k (joinedCone φ y)).1 i := by rw [split]
      rw [e]
      exact coord _
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) R0, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc ∑ i, ‖coneValue φ (sphereSplit s k y).1 i‖ ^ 2 ≤ ∑ _i : Fin (s + 1), R ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (c i) 2
      _ = (s + 1) * R ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg R0]
    intro i
    have e : (sphereSplit s k y).2 i = (sphereSplit s k (joinedCone φ y)).2 i := by rw [split]
    rw [e]
    exact coord _

def coneMap (φ : C(HandleSphere (s + 1), HandleSphere (s + 1))) : C(Ambient s k, Ambient s k) :=
  ⟨OnePoint.map (joinedCone φ), OnePoint.continuous_map (continuous_joinedCone φ) (by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    refine tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop.mpr fun R => ?_)
    obtain ⟨B, hB⟩ := joinedCone_joinedCone_norm (k := k) φ R
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop B] with y hy
    by_contra h
    exact absurd (hB y (not_le.mp h).le) (not_le.mpr hy))⟩

theorem coneMap_radialTube (φ : C(HandleSphere (s + 1), HandleSphere (s + 1)))
    (u : HandleSphere (s + 1)) (v : Fin (k + 1) → ℝ) :
    coneMap (k := k) φ ((radialTube (u, v) : Fin (s + (k + 1)) → ℝ)) =
      ((radialTube (φ u, v) : Fin (s + (k + 1)) → ℝ) : Ambient s k) := by
  refine congrArg (fun y : Fin (s + (k + 1)) → ℝ => (y : Ambient s k)) ?_
  unfold joinedCone radialTube
  rw [sphereSplit_sphereJoin, coneValue_smul φ u _ (Real.exp_pos _).le]

theorem collapseMap_comp_coneMap (a : C(HandleSphere (s + 1), Rotations (k + 1)))
    (φ : C(HandleSphere (s + 1), HandleSphere (s + 1))) :
    (collapseMap a).comp (coneMap φ) = collapseMap (a.comp φ) := by
  refine ContinuousMap.ext fun y => ?_
  change collapseMap a (coneMap φ y) = _
  by_cases h : ∃ u v, ((radialTube (u, v) : Fin (s + (k + 1)) → ℝ) : Ambient s k) = y
  · obtain ⟨u, w, rfl⟩ := h
    have e : w = (a (φ u) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ
        ((a (φ u) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)ᵀ *ᵥ w) := by
      rw [mulVec_mulVec, rotations_mul_transpose, one_mulVec]
    rw [e, coneMap_radialTube, collapseMap_tube]
    exact (collapseMap_tube (a.comp φ) u _).symm
  · push Not at h
    rw [collapseMap_outside (a.comp φ) y h]
    induction y using OnePoint.rec with
    | infty => exact collapseMap_infty a
    | coe y =>
      have zero : (sphereSplit s k y).1 = 0 := by
        by_contra ne
        have mem : y ∈ radialDomain s k := ne
        refine h (radialInverse ⟨y, mem⟩).1 (radialInverse ⟨y, mem⟩).2 ?_
        have right := (radialHomeomorph (n := s) (k := k)).right_inv mem
        rw [radialHomeomorph_symm_apply y mem] at right
        exact congrArg _ right
      refine collapseMap_outside a _ fun u v e => ?_
      have e' := OnePoint.coe_injective e
      have first : (sphereSplit s k (radialTube (u, v))).1 =
          (sphereSplit s k (joinedCone φ y)).1 := by rw [e']
      unfold joinedCone radialTube at first
      rw [sphereSplit_sphereJoin, sphereSplit_sphereJoin] at first
      change Real.exp (v 0) • u.1 = coneValue φ (sphereSplit s k y).1 at first
      rw [zero] at first
      have : coneValue φ (0 : EuclideanSpace ℝ (Fin (s + 1))) = 0 := dite_eq_left rfl
      rw [this] at first
      exact (smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere u)) first

def sphereEquiv (s : ℕ) (hs : 0 < s) : OnePoint (Fin s → ℝ) ≃ₜ HandleSphere (s + 1) := by
  let e : OnePoint (Fin s → ℝ) ≃ₜ HandleSphere (s + 1) :=
    onePointEquivSphereOfFinrankEq (by rw [finrank_fin_fun, Fintype.card_fin])
  have : PathConnectedSpace (HandleSphere (s + 1)) := Serre.pathConnectedSpace_sphere hs
  exact e

def sphereCube (s : ℕ) (hs : 0 < s) : C(Fin s → I, HandleSphere (s + 1)) :=
  (sphereEquiv s hs : C(OnePoint (Fin s → ℝ), HandleSphere (s + 1))).comp
    ⟨extend (cubeEmbedding s) (fun x => (x : OnePoint (Fin s → ℝ))) fun _ => OnePoint.infty,
      continuous_extend_onePoint (isOpenEmbedding_cubeEmbedding s) continuous_id fun _ hK => hK⟩

theorem cubeEmbedding_boundary {m : ℕ} {x : Fin m → I} (hx : x ∈ Cube.boundary (Fin m)) :
    x ∉ range (cubeEmbedding m) := by
  rintro ⟨z, rfl⟩
  obtain ⟨i, h | h⟩ := hx
  · have h' : unitInterval.sigmoid (z i) ∈ range unitInterval.sigmoid := mem_range_self _
    rw [unitInterval.range_sigmoid] at h'
    exact h'.1.ne' h
  · have h' : unitInterval.sigmoid (z i) ∈ range unitInterval.sigmoid := mem_range_self _
    rw [unitInterval.range_sigmoid] at h'
    exact h'.2.ne h

theorem mem_range_cubeEmbedding {m : ℕ} {x : Fin m → I} (hx : x ∉ Cube.boundary (Fin m)) :
    x ∈ range (cubeEmbedding m) := by
  have h : ∀ i, x i ∈ range unitInterval.sigmoid := by
    intro i
    rw [unitInterval.range_sigmoid]
    refine ⟨lt_of_le_of_ne (x i).2.1 fun e => ?_, lt_of_le_of_ne (x i).2.2 fun e => ?_⟩
    · exact hx ⟨i, Or.inl e.symm⟩
    · exact hx ⟨i, Or.inr e⟩
  choose z hz using h
  exact ⟨z, funext hz⟩

theorem sphereCube_boundary (hs : 0 < s) {x : Fin s → I} (hx : x ∈ Cube.boundary (Fin s)) :
    sphereCube s hs x = sphereEquiv s hs OnePoint.infty :=
  congrArg (sphereEquiv s hs) (extend_apply' (f := cubeEmbedding s)
    (fun x => (x : OnePoint (Fin s → ℝ))) (fun _ => OnePoint.infty) x (cubeEmbedding_boundary hx))

theorem sphereCube_interior (hs : 0 < s) (z : Fin s → ℝ) :
    sphereCube s hs (cubeEmbedding s z) = sphereEquiv s hs (z : OnePoint (Fin s → ℝ)) :=
  congrArg (sphereEquiv s hs) ((isOpenEmbedding_cubeEmbedding s).injective.extend_apply
    (fun x => (x : OnePoint (Fin s → ℝ))) (fun _ => OnePoint.infty) z)

theorem surjective_sphereCube (hs : 0 < s) : Surjective (sphereCube s hs) := by
  intro u
  obtain ⟨p, rfl⟩ := (sphereEquiv s hs).surjective u
  induction p using OnePoint.rec with
  | infty => exact ⟨0, sphereCube_boundary hs ⟨⟨0, hs⟩, Or.inl rfl⟩⟩
  | coe z => exact ⟨cubeEmbedding s z, sphereCube_interior hs z⟩

abbrev basePoint (s : ℕ) (hs : 0 < s) : HandleSphere (s + 1) := sphereEquiv s hs OnePoint.infty

def cubeLoop (hs : 0 < s) : GenLoop (Fin s) (HandleSphere (s + 1)) (basePoint s hs) :=
  ⟨sphereCube s hs, fun _ hx => sphereCube_boundary hs hx⟩

def radiusEmbedding (p : {t : I // t ≠ 1} × (Fin k → ℝ)) : I × (Fin k → I) :=
  (p.1.1, cubeEmbedding k p.2)

theorem isOpenEmbedding_radiusEmbedding : IsOpenEmbedding (radiusEmbedding (k := k)) :=
  (isOpen_ne (x := (1 : I))).isOpenEmbedding_subtypeVal.prodMap (isOpenEmbedding_cubeEmbedding k)

def radiusValue (t : {t : I // t ≠ 1}) : ℝ := (t.1 : ℝ) / (1 - t.1)

theorem one_sub_pos (t : {t : I // t ≠ 1}) : (0 : ℝ) < 1 - t.1 :=
  sub_pos.mpr (lt_of_le_of_ne t.1.2.2 fun h => t.2 (Subtype.ext h))

theorem radiusValue_nonneg (t : {t : I // t ≠ 1}) : 0 ≤ radiusValue t :=
  div_nonneg t.1.2.1 (one_sub_pos t).le

def parameterEmbedding (p : HandleSphere (s + 1) × ({t : I // t ≠ 1} × (Fin k → ℝ))) :
    HandleSphere (s + 1) × (I × (Fin k → I)) := (p.1, radiusEmbedding p.2)

def parameterValue (p : HandleSphere (s + 1) × ({t : I // t ≠ 1} × (Fin k → ℝ))) :
    Fin (s + (k + 1)) → ℝ := sphereJoin s k (radiusValue p.2.1 • p.1.1) p.2.2

theorem continuous_parameterValue : Continuous (parameterValue (s := s) (k := k)) := by
  have time : Continuous fun p : HandleSphere (s + 1) × ({t : I // t ≠ 1} × (Fin k → ℝ)) =>
      ((p.2.1.1 : I) : ℝ) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd))
  have rad : Continuous fun p : HandleSphere (s + 1) × ({t : I // t ≠ 1} × (Fin k → ℝ)) =>
      radiusValue p.2.1 :=
    time.div (continuous_const.sub time) fun p => (one_sub_pos p.2.1).ne'
  exact contDiff_sphereJoin.continuous.comp
    ((rad.smul (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_snd))

theorem proper_parameterValue (K : Set (Fin (s + (k + 1)) → ℝ)) (hK : IsCompact K) :
    IsCompact (parameterValue (s := s) (k := k) ⁻¹' K) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin (s + (k + 1)) → ℝ)
  let B : ℝ := Real.sqrt (s + 1) * max R 0
  have B0 : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)
  let τ : I := ⟨B / (1 + B), div_nonneg B0 (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩
  have τ1 : τ ≠ 1 := by
    intro h
    have := congrArg Subtype.val h
    change B / (1 + B) = 1 at this
    rw [div_eq_one_iff_eq (by linarith)] at this
    linarith
  let T : Set {t : I // t ≠ 1} := {t | t.1 ≤ τ}
  have compactT : IsCompact T := by
    refine Subtype.isCompact_iff.mpr ?_
    have e : ((↑) : {t : I // t ≠ 1} → I) '' T = Icc 0 τ := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨bot_le, hu⟩
      · intro ht
        have ne : t ≠ 1 := by
          intro h
          subst h
          exact τ1 (le_antisymm le_top ht.2)
        exact ⟨⟨t, ne⟩, ht.2, rfl⟩
    rw [e]
    exact isCompact_Icc
  have inside : parameterValue (s := s) (k := k) ⁻¹' K ⊆
      univ ×ˢ (T ×ˢ closedBall (0 : Fin k → ℝ) (max R 0)) := by
    intro p hp
    have bound : ‖parameterValue p‖ ≤ max R 0 :=
      (mem_closedBall_zero_iff.mp (hR hp)).trans (le_max_left _ _)
    have split : sphereSplit s k (parameterValue p) = (radiusValue p.2.1 • p.1.1, p.2.2) :=
      sphereSplit_sphereJoin _ _
    have coord : ∀ i, |parameterValue p i| ≤ max R 0 :=
      fun i => (norm_le_pi_norm (parameterValue p) i).trans bound
    refine ⟨mem_univ _, ?_, ?_⟩
    · have c : ∀ i, |(radiusValue p.2.1 • p.1.1) i| ≤ max R 0 := by
        intro i
        have e : (radiusValue p.2.1 • p.1.1) i =
            (sphereSplit s k (parameterValue p)).1 i := by rw [split]
        rw [e]
        exact coord _
      have nb : radiusValue p.2.1 ≤ B := by
        have n : ‖radiusValue p.2.1 • p.1.1‖ = radiusValue p.2.1 := by
          rw [norm_smul, Real.norm_of_nonneg (radiusValue_nonneg _),
            mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
        rw [← n, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.mpr ⟨B0, ?_⟩
        change _ ≤ (Real.sqrt (s + 1) * max R 0) ^ 2
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        calc ∑ i, ‖(radiusValue p.2.1 • p.1.1) i‖ ^ 2 ≤ ∑ _i : Fin (s + 1), (max R 0) ^ 2 :=
              Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (c i) 2
          _ = (s + 1) * (max R 0) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast
              ring
      change (p.2.1.1 : ℝ) ≤ B / (1 + B)
      have d := one_sub_pos p.2.1
      rw [le_div_iff₀ (by linarith)]
      unfold radiusValue at nb
      rw [div_le_iff₀ d] at nb
      nlinarith
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
      intro i
      have e : p.2.2 i = (sphereSplit s k (parameterValue p)).2 i := by rw [split]
      rw [e]
      exact coord _
  exact (isCompact_univ.prod (compactT.prod (isCompact_closedBall _ _))).of_isClosed_subset
    (hK.isClosed.preimage continuous_parameterValue) inside

def parameterMap : C(HandleSphere (s + 1) × (I × (Fin k → I)), Ambient s k) :=
  ⟨extend parameterEmbedding (fun p => (parameterValue p : Ambient s k)) fun _ => OnePoint.infty,
    continuous_extend_onePoint (IsOpenEmbedding.id.prodMap isOpenEmbedding_radiusEmbedding)
      continuous_parameterValue proper_parameterValue⟩

theorem parameterMap_interior (u : HandleSphere (s + 1)) (t : {t : I // t ≠ 1})
    (w : Fin k → ℝ) :
    parameterMap (u, (t.1, cubeEmbedding k w)) =
      (sphereJoin s k (radiusValue t • u.1) w : Ambient s k) :=
  (IsOpenEmbedding.id.prodMap isOpenEmbedding_radiusEmbedding).injective.extend_apply
    (fun p : HandleSphere (s + 1) × ({t : I // t ≠ 1} × (Fin k → ℝ)) =>
      (parameterValue p : Ambient s k)) (fun _ => OnePoint.infty) (u, (t, w))

theorem parameterMap_outside (u : HandleSphere (s + 1)) (t : I) (w : Fin k → I)
    (h : t = 1 ∨ w ∈ Cube.boundary (Fin k)) : parameterMap (u, (t, w)) = OnePoint.infty := by
  refine extend_apply' (f := parameterEmbedding) (fun p => (parameterValue p : Ambient s k))
    (fun _ => OnePoint.infty) (u, (t, w)) ?_
  rintro ⟨⟨u', t', w'⟩, e⟩
  have e2 := congrArg Prod.snd e
  change (t'.1, cubeEmbedding k w') = (t, w) at e2
  obtain ⟨et, ew⟩ := Prod.ext_iff.mp e2
  rcases h with h | h
  · exact t'.2 (et.trans h)
  · exact cubeEmbedding_boundary h ⟨w', ew⟩

theorem coneMap_parameterMap (φ : C(HandleSphere (s + 1), HandleSphere (s + 1)))
    (u : HandleSphere (s + 1)) (z : I × (Fin k → I)) :
    coneMap φ (parameterMap (u, z)) = parameterMap (φ u, z) := by
  obtain ⟨t, w⟩ := z
  by_cases h : t = 1 ∨ w ∈ Cube.boundary (Fin k)
  · rw [parameterMap_outside u t w h, parameterMap_outside (φ u) t w h]
    rfl
  push Not at h
  obtain ⟨z, rfl⟩ := mem_range_cubeEmbedding h.2
  rw [parameterMap_interior u ⟨t, h.1⟩, parameterMap_interior (φ u) ⟨t, h.1⟩]
  refine congrArg (fun y : Fin (s + (k + 1)) → ℝ => (y : Ambient s k)) ?_
  unfold joinedCone
  rw [sphereSplit_sphereJoin, coneValue_smul φ u _ (radiusValue_nonneg _)]

def pushedCollapse (b : HandleSphere (s + 1)) (a : C(HandleSphere (s + 1), Rotations (k + 1))) :
    C(Ambient s k, Frames k) :=
  (collapseMap a).comp ((pushMap b).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)))

theorem pushedCollapse_parameter (b : HandleSphere (s + 1)) (a : C(HandleSphere (s + 1), Rotations (k + 1)))
    (u : HandleSphere (s + 1)) (z : I × (Fin k → I))
    (h : u = b ∨ z ∈ {z : I × (Fin k → I) |
      z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ Cube.boundary (Fin k)}) :
    pushedCollapse b a (parameterMap (u, z)) = OnePoint.infty := by
  obtain ⟨t, w⟩ := z
  change collapseMap a (pushMap b (parameterMap (u, (t, w)), 1)) = OnePoint.infty
  by_cases out : t = 1 ∨ w ∈ Cube.boundary (Fin k)
  · rw [parameterMap_outside u t w out, pushMap_infty, collapseMap_infty]
  push Not at out
  obtain ⟨y, rfl⟩ := mem_range_cubeEmbedding out.2
  rw [parameterMap_interior u ⟨t, out.1⟩, pushMap_one_ray, collapseMap_infty]
  rw [sphereSplit_sphereJoin]
  change radiusValue ⟨t, out.1⟩ • u.1 ∈ ray b
  rcases h with rfl | h | h | h
  · exact ⟨_, radiusValue_nonneg _, rfl⟩
  · refine ⟨0, le_refl (0 : ℝ), ?_⟩
    have z : radiusValue ⟨t, out.1⟩ = 0 := by
      change (t : ℝ) / (1 - t) = 0
      change t = 0 at h
      rw [h]
      simp
    change (0 : ℝ) • b.1 = radiusValue ⟨t, out.1⟩ • u.1
    rw [z, zero_smul, zero_smul]
  · exact absurd h out.1
  · exact absurd h (fun hw => cubeEmbedding_boundary hw ⟨y, rfl⟩)

def liftLoop (b : HandleSphere (s + 1)) (a : C(HandleSphere (s + 1), Rotations (k + 1)))
    (ℓ : GenLoop (Fin s) (HandleSphere (s + 1)) b) :
    GenLoop (Fin (s + (k + 1))) (Frames k) OnePoint.infty := by
  refine ⟨⟨fun z => pushedCollapse b a (parameterMap (ℓ (fun i => z (Fin.castAdd (k + 1) i)),
    (z (Fin.natAdd s 0), fun i => z (Fin.natAdd s i.succ)))), ?_⟩, fun z hz => ?_⟩
  · have coords : Continuous fun z : Fin (s + (k + 1)) → I =>
        (ℓ (fun i => z (Fin.castAdd (k + 1) i)),
          (z (Fin.natAdd s 0), fun i : Fin k => z (Fin.natAdd s i.succ))) := by fun_prop
    exact (pushedCollapse b a).continuous.comp (parameterMap.continuous.comp coords)
  · refine pushedCollapse_parameter b a _ _ ?_
    obtain ⟨i, hi⟩ := hz
    induction i using Fin.addCases with
    | left i => exact Or.inl (ℓ.2 _ ⟨i, hi⟩)
    | right i =>
      refine Or.inr ?_
      induction i using Fin.cases with
      | zero => exact hi.elim Or.inl fun h => Or.inr (Or.inl h)
      | succ i => exact Or.inr (Or.inr ⟨i, hi⟩)

theorem homotopic_liftLoop (b : HandleSphere (s + 1))
    (a : C(HandleSphere (s + 1), Rotations (k + 1)))
    {ℓ ℓ' : GenLoop (Fin s) (HandleSphere (s + 1)) b} (h : GenLoop.Homotopic ℓ ℓ') :
    GenLoop.Homotopic (liftLoop b a ℓ) (liftLoop b a ℓ') := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun := fun q => pushedCollapse b a (parameterMap
              (H (q.1, fun i => q.2 (Fin.castAdd (k + 1) i)),
                (q.2 (Fin.natAdd s 0), fun i => q.2 (Fin.natAdd s i.succ))))
            continuous_toFun := ?_
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_
            prop' := fun t z hz => ?_ }⟩
  · have coords : Continuous fun q : I × (Fin (s + (k + 1)) → I) =>
        (H (q.1, fun i => q.2 (Fin.castAdd (k + 1) i)),
          (q.2 (Fin.natAdd s 0), fun i : Fin k => q.2 (Fin.natAdd s i.succ))) := by fun_prop
    exact (pushedCollapse b a).continuous.comp (parameterMap.continuous.comp coords)
  · rw [H.apply_zero]
    rfl
  · rw [H.apply_one]
    rfl
  · refine Eq.trans ?_ ((liftLoop b a ℓ).2 z hz).symm
    refine pushedCollapse_parameter b a _ _ ?_
    obtain ⟨i, hi⟩ := hz
    induction i using Fin.addCases with
    | left i =>
      refine Or.inl ((H.eq_fst t ?_).trans (ℓ.2 _ ?_)) <;> exact ⟨i, hi⟩
    | right i =>
      refine Or.inr ?_
      induction i using Fin.cases with
      | zero => exact hi.elim Or.inl fun h => Or.inr (Or.inl h)
      | succ i => exact Or.inr (Or.inr ⟨i, hi⟩)

theorem liftLoop_transAt (b : HandleSphere (s + 1))
    (a : C(HandleSphere (s + 1), Rotations (k + 1))) (i : Fin s)
    (p q : GenLoop (Fin s) (HandleSphere (s + 1)) b) :
    liftLoop b a (GenLoop.transAt i p q) =
      GenLoop.transAt (Fin.castAdd (k + 1) i) (liftLoop b a p) (liftLoop b a q) := by
  refine GenLoop.ext _ _ fun z => ?_
  have rest : ∀ (v : I) (j : Fin (k + 1)),
      Function.update z (Fin.castAdd (k + 1) i) v (Fin.natAdd s j) = z (Fin.natAdd s j) := by
    intro v j
    refine Function.update_of_ne (fun h => ?_) _ _
    have := congrArg Fin.val h
    rw [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have first : ∀ v : I, (fun j => Function.update z (Fin.castAdd (k + 1) i) v
      (Fin.castAdd (k + 1) j)) = Function.update (fun j => z (Fin.castAdd (k + 1) j)) i v := by
    intro v
    funext j
    by_cases h : j = i
    · rw [h, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne
        (fun e => h (Fin.castAdd_injective s (k + 1) e))]
  change pushedCollapse b a (parameterMap
      ((GenLoop.transAt i p q) (fun j => z (Fin.castAdd (k + 1) j)), _)) =
    (GenLoop.transAt (Fin.castAdd (k + 1) i) (liftLoop b a p) (liftLoop b a q)) z
  change _ = ite _ _ _
  change pushedCollapse b a (parameterMap (ite _ _ _, _)) = _
  split_ifs with h
  · change _ = pushedCollapse b a (parameterMap (p _, _))
    simp only [rest, first]
  · change _ = pushedCollapse b a (parameterMap (q _, _))
    simp only [rest, first]

theorem finite_homotopyGroup_frames (hs : 0 < s) (hk : s < k) :
    Finite (π_ (s + (k + 1)) (Frames k) OnePoint.infty) := by
  let e : Frames k ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by rw [finrank_fin_fun, Fintype.card_fin])
  have := Serre.finite_homotopyGroup_sphere (n := s) (k := k + 1) hs (by omega)
    (e OnePoint.infty)
  refine Finite.of_injective (β := π_ (s + (k + 1))
      (sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 1))) 1) (e OnePoint.infty))
    (Serre.homotopyGroupMapFun (N := Fin (s + (k + 1))) ⟨e, e.continuous⟩ OnePoint.infty)
    fun x y => ?_
  induction x, y using Quotient.inductionOn₂ with
  | h p q =>
    intro h
    obtain ⟨H⟩ := Quotient.exact h
    refine Quotient.sound
      ⟨(H.compContinuousMap ⟨e.symm, e.symm.continuous⟩).cast ?_ ?_⟩ <;>
    exact ContinuousMap.ext fun t => e.symm_apply_apply _

theorem exists_null_twist [NeZero s] (hs : 0 < s) (hk : s < k) :
    ∃ N : ℕ, 0 < N ∧ ∃ (ℓ : GenLoop (Fin s) (HandleSphere (s + 1)) (basePoint s hs))
      (φ : C(HandleSphere (s + 1), HandleSphere (s + 1))),
      φ.comp (sphereCube s hs) = ℓ.1 ∧
      (show π_ s (HandleSphere (s + 1)) (basePoint s hs) from Quotient.mk _ ℓ) =
        (show π_ s (HandleSphere (s + 1)) (basePoint s hs) from Quotient.mk _ (cubeLoop hs)) ^ N ∧
      ∀ a : C(HandleSphere (s + 1), Rotations (k + 1)),
        (collapseMap (a.comp φ)).HomotopicRel (ContinuousMap.const _ OnePoint.infty)
          {(OnePoint.infty : Ambient s k)} := by
  have : Nonempty (Fin (s + (k + 1))) := ⟨⟨0, by omega⟩⟩
  have := finite_homotopyGroup_frames hs hk
  set b := basePoint s hs with hb
  set N := Nat.card (π_ (s + (k + 1)) (Frames k) OnePoint.infty) with hN
  have N0 : 0 < N := Nat.card_pos
  set c : π_ s (HandleSphere (s + 1)) b := Quotient.mk _ (cubeLoop hs) with hc
  obtain ⟨ℓ, hℓ⟩ := Quotient.mk_surjective (c ^ N)
  have interior : ∀ x : Fin s → I, x ∉ Cube.boundary (Fin s) → sphereCube s hs x ≠ b := by
    intro x hx h
    obtain ⟨z, rfl⟩ := mem_range_cubeEmbedding hx
    rw [sphereCube_interior] at h
    exact OnePoint.coe_ne_infty _ ((sphereEquiv s hs).injective h)
  have inj : ∀ x x' : Fin s → I, x ∉ Cube.boundary (Fin s) →
      sphereCube s hs x = sphereCube s hs x' → x = x' := by
    intro x x' hx h
    by_cases hx' : x' ∈ Cube.boundary (Fin s)
    · exact absurd (h.trans (sphereCube_boundary hs hx')) (interior x hx)
    obtain ⟨z, rfl⟩ := mem_range_cubeEmbedding hx
    obtain ⟨z', rfl⟩ := mem_range_cubeEmbedding hx'
    rw [sphereCube_interior, sphereCube_interior] at h
    rw [OnePoint.coe_injective ((sphereEquiv s hs).injective h)]
  have quot : IsQuotientMap (sphereCube s hs) :=
    IsQuotientMap.of_surjective_continuous (surjective_sphereCube hs) (sphereCube s hs).continuous
  have factor : Function.FactorsThrough ℓ.1 (sphereCube s hs) := by
    intro x x' h
    by_cases hx : x ∈ Cube.boundary (Fin s)
    · have hx' : x' ∈ Cube.boundary (Fin s) := by
        by_contra hx'
        exact interior x' hx' (h.symm.trans (sphereCube_boundary hs hx))
      exact (ℓ.2 x hx).trans (ℓ.2 x' hx').symm
    · rw [inj x x' hx h]
  set φ := quot.lift ℓ.1 factor with hφ
  have comp : φ.comp (sphereCube s hs) = ℓ.1 := quot.lift_comp ℓ.1 factor
  refine ⟨N, N0, ℓ, φ, comp, hℓ, fun a => ?_⟩
  have null : GenLoop.Homotopic (liftLoop b a ℓ) GenLoop.const := by
    let Λ : π_ s (HandleSphere (s + 1)) b →* π_ (s + (k + 1)) (Frames k) OnePoint.infty :=
      MonoidHom.mk' (Quotient.map (liftLoop b a) fun _ _ h => homotopic_liftLoop b a h)
        fun x y => by
          induction x, y using Quotient.inductionOn₂ with
          | h p q =>
            let i : Fin s := ⟨0, hs⟩
            have e1 := HomotopyGroup.mul_spec (i := i) (p := p) (q := q)
            have e2 := HomotopyGroup.mul_spec (i := Fin.castAdd (k + 1) i) (p := liftLoop b a p)
              (q := liftLoop b a q)
            refine (congrArg (Quotient.map (liftLoop b a) fun _ _ h => homotopic_liftLoop b a h)
              e1).trans (Eq.trans ?_ e2.symm)
            change Quotient.mk _ (liftLoop b a (GenLoop.transAt i q p)) = Quotient.mk _ _
            rw [liftLoop_transAt]
    have h : Λ (c ^ N) = 1 := by
      rw [map_pow]
      exact pow_card_eq_one'
    rw [← hℓ] at h
    exact Quotient.exact (h.trans HomotopyGroup.one_def)
  obtain ⟨H⟩ := null
  have coords : Continuous fun z : Fin (s + (k + 1)) → I =>
      (sphereCube s hs (fun i => z (Fin.castAdd (k + 1) i)),
        (z (Fin.natAdd s 0), fun i : Fin k => z (Fin.natAdd s i.succ))) := by fun_prop
  let J : C(Fin (s + (k + 1)) → I, Ambient s k) :=
    ⟨fun z => parameterMap (sphereCube s hs (fun i => z (Fin.castAdd (k + 1) i)),
      (z (Fin.natAdd s 0), fun i => z (Fin.natAdd s i.succ))),
      parameterMap.continuous.comp coords⟩
  let f : C(Ambient s k, Frames k) := (pushedCollapse b a).comp (coneMap φ)
  have fJ : ∀ z, f (J z) = liftLoop b a ℓ z := by
    intro z
    change pushedCollapse b a (coneMap φ (parameterMap _)) = _
    rw [coneMap_parameterMap]
    exact congrArg (fun u => pushedCollapse b a (parameterMap (u, _)))
      (DFunLike.congr_fun comp _)
  have surj : Surjective J := by
    intro y
    have assemble : ∀ (x : Fin s → I) (t : I) (w : Fin k → I), ∃ z : Fin (s + (k + 1)) → I,
        (fun i => z (Fin.castAdd (k + 1) i)) = x ∧ z (Fin.natAdd s 0) = t ∧
          (fun i => z (Fin.natAdd s i.succ)) = w := by
      intro x t w
      refine ⟨Fin.append x (Fin.cons t w), funext fun i => ?_, ?_, funext fun i => ?_⟩
      · exact Fin.append_left _ _ i
      · rw [Fin.append_right, Fin.cons_zero]
      · rw [Fin.append_right, Fin.cons_succ]
    have value : ∀ (u : HandleSphere (s + 1)) (t : I) (w : Fin k → I),
        ∃ z, J z = parameterMap (u, (t, w)) := by
      intro u t w
      obtain ⟨x, hx⟩ := surjective_sphereCube hs u
      obtain ⟨z, h1, h2, h3⟩ := assemble x t w
      refine ⟨z, ?_⟩
      change parameterMap (sphereCube s hs _, (_, _)) = _
      rw [h1, h2, h3, hx]
    induction y using OnePoint.rec with
    | infty =>
      obtain ⟨z, hz⟩ := value b 1 0
      exact ⟨z, hz.trans (parameterMap_outside _ _ _ (Or.inl rfl))⟩
    | coe y =>
      set y1 := (sphereSplit s k y).1 with hy1
      set y2 := (sphereSplit s k y).2 with hy2
      let r := ‖y1‖
      have r0 : 0 ≤ r := norm_nonneg _
      let τ : I := ⟨r / (1 + r), div_nonneg r0 (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩
      have τ1 : τ ≠ 1 := by
        intro h
        have := congrArg Subtype.val h
        change r / (1 + r) = 1 at this
        rw [div_eq_one_iff_eq (by linarith)] at this
        linarith
      have radius : radiusValue ⟨τ, τ1⟩ = r := by
        change r / (1 + r) / (1 - r / (1 + r)) = r
        have : (1 : ℝ) + r ≠ 0 := by positivity
        field_simp
        ring
      have direction : ∃ u : HandleSphere (s + 1), r • u.1 = y1 := by
        by_cases h : y1 = 0
        · refine ⟨b, ?_⟩
          change ‖y1‖ • b.1 = y1
          rw [h, norm_zero, zero_smul]
        · refine ⟨⟨‖y1‖⁻¹ • y1, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm h)⟩, ?_⟩
          exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) y1
      obtain ⟨u, hu⟩ := direction
      obtain ⟨z, hz⟩ := value u τ (cubeEmbedding k y2)
      refine ⟨z, hz.trans ?_⟩
      rw [parameterMap_interior u ⟨τ, τ1⟩, radius, hu, hy1, hy2, sphereJoin_sphereSplit]
  have boundaryImage : ∀ z, z ∈ Cube.boundary (Fin (s + (k + 1))) → ∀ y : Fin (s + (k + 1)) → ℝ,
      J z = (y : Ambient s k) → (sphereSplit s k y).1 ∈ ray b := by
    intro z hz y h
    obtain ⟨i, hi⟩ := hz
    change parameterMap (sphereCube s hs (fun i => z (Fin.castAdd (k + 1) i)),
      (z (Fin.natAdd s 0), fun i => z (Fin.natAdd s i.succ))) = _ at h
    by_cases out : z (Fin.natAdd s 0) = 1 ∨
        (fun i => z (Fin.natAdd s i.succ)) ∈ Cube.boundary (Fin k)
    · rw [parameterMap_outside _ _ _ out] at h
      exact absurd h.symm (OnePoint.coe_ne_infty _)
    push Not at out
    obtain ⟨w, hw⟩ := mem_range_cubeEmbedding out.2
    rw [← hw, parameterMap_interior _ ⟨_, out.1⟩] at h
    have e := congrArg Prod.fst (congrArg (sphereSplit s k) (OnePoint.coe_injective h))
    rw [sphereSplit_sphereJoin] at e
    rw [← e]
    induction i using Fin.addCases with
    | left i =>
      rw [sphereCube_boundary hs (x := fun i => z (Fin.castAdd (k + 1) i)) ⟨i, hi⟩]
      exact ⟨_, radiusValue_nonneg _, rfl⟩
    | right i =>
      induction i using Fin.cases with
      | zero =>
        rcases hi with hi | hi
        · have zr : radiusValue ⟨_, out.1⟩ = 0 := by
            change (z (Fin.natAdd s 0) : ℝ) / (1 - z (Fin.natAdd s 0)) = 0
            rw [hi]
            simp
          refine ⟨0, le_refl (0 : ℝ), ?_⟩
          change (0 : ℝ) • b.1 = _
          rw [zr, zero_smul, zero_smul]
        · exact absurd hi out.1
      | succ i => exact absurd ⟨i, hi⟩ out.2
  have interiorImage : ∀ z, z ∉ Cube.boundary (Fin (s + (k + 1))) →
      ∃ (t : {t : I // t ≠ 1}) (w : Fin k → ℝ),
        t.1 = z (Fin.natAdd s 0) ∧ cubeEmbedding k w = (fun i => z (Fin.natAdd s i.succ)) ∧
        sphereCube s hs (fun i => z (Fin.castAdd (k + 1) i)) ≠ b ∧ 0 < radiusValue t ∧
        J z = (sphereJoin s k (radiusValue t •
          (sphereCube s hs (fun i => z (Fin.castAdd (k + 1) i))).1) w : Ambient s k) := by
    intro z hz
    have t1 : z (Fin.natAdd s 0) ≠ 1 := fun h => hz ⟨_, Or.inr h⟩
    have t0 : z (Fin.natAdd s 0) ≠ 0 := fun h => hz ⟨_, Or.inl h⟩
    have wi : (fun i => z (Fin.natAdd s i.succ)) ∉ Cube.boundary (Fin k) :=
      fun ⟨i, hi⟩ => hz ⟨_, hi⟩
    have xi : (fun i => z (Fin.castAdd (k + 1) i)) ∉ Cube.boundary (Fin s) :=
      fun ⟨i, hi⟩ => hz ⟨_, hi⟩
    obtain ⟨w, hw⟩ := mem_range_cubeEmbedding wi
    refine ⟨⟨_, t1⟩, w, rfl, hw, interior _ xi, ?_, ?_⟩
    · refine div_pos (lt_of_le_of_ne (z (Fin.natAdd s 0)).2.1 fun h => t0 ?_)
        (one_sub_pos ⟨_, t1⟩)
      exact Subtype.ext h.symm
    · change parameterMap (_, (z (Fin.natAdd s 0), fun i => z (Fin.natAdd s i.succ))) = _
      rw [← hw]
      exact parameterMap_interior _ ⟨_, t1⟩ _
  have fibres : ∀ z z', J z = J z' → ∀ τ : I, H (τ, z) = H (τ, z') := by
    have mixed : ∀ z z', z ∉ Cube.boundary (Fin (s + (k + 1))) →
        z' ∈ Cube.boundary (Fin (s + (k + 1))) → J z ≠ J z' := by
      intro z z' hz hz' h
      obtain ⟨t, w, -, -, ne, pos, e⟩ := interiorImage z hz
      have mem := boundaryImage z' hz' _ (h.symm.trans e)
      rw [sphereSplit_sphereJoin] at mem
      obtain ⟨r, hr, er⟩ := mem
      have nr := congrArg norm er
      change ‖r • b.1‖ = ‖radiusValue t • (sphereCube s hs _).1‖ at nr
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg pos.le,
        mem_sphere_zero_iff_norm.mp b.2,
        mem_sphere_zero_iff_norm.mp (sphereCube s hs _).2, mul_one, mul_one] at nr
      change r • b.1 = radiusValue t • (sphereCube s hs _).1 at er
      rw [nr] at er
      exact ne (Subtype.ext (smul_right_injective _ pos.ne' er)).symm
    intro z z' h τ
    by_cases hz : z ∈ Cube.boundary (Fin (s + (k + 1)))
    · have hz' : z' ∈ Cube.boundary (Fin (s + (k + 1))) := by
        by_contra hz'
        exact mixed z' z hz' hz h.symm
      rw [H.eq_fst τ hz, H.eq_fst τ hz', (liftLoop b a ℓ).2 z hz, (liftLoop b a ℓ).2 z' hz']
    by_cases hz' : z' ∈ Cube.boundary (Fin (s + (k + 1)))
    · exact absurd h (mixed z z' hz hz')
    obtain ⟨t, w, et, ew, ne, pos, e⟩ := interiorImage z hz
    obtain ⟨t', w', et', ew', ne', pos', e'⟩ := interiorImage z' hz'
    have eq := OnePoint.coe_injective (e.symm.trans (h.trans e'))
    have split := congrArg (sphereSplit s k) eq
    rw [sphereSplit_sphereJoin, sphereSplit_sphereJoin] at split
    obtain ⟨first, second⟩ := Prod.ext_iff.mp split
    have radii : radiusValue t = radiusValue t' := by
      have nr := congrArg norm first
      change ‖radiusValue t • (sphereCube s hs _).1‖ = ‖radiusValue t' • (sphereCube s hs _).1‖ at nr
      rwa [norm_smul, norm_smul, Real.norm_of_nonneg pos.le, Real.norm_of_nonneg pos'.le,
        mem_sphere_zero_iff_norm.mp (sphereCube s hs _).2,
        mem_sphere_zero_iff_norm.mp (sphereCube s hs _).2, mul_one, mul_one] at nr
    change radiusValue t • (sphereCube s hs _).1 = radiusValue t' • (sphereCube s hs _).1 at first
    rw [radii] at first
    have ex : (fun i => z (Fin.castAdd (k + 1) i)) = fun i => z' (Fin.castAdd (k + 1) i) :=
      inj _ _ (fun ⟨i, hi⟩ => hz ⟨_, hi⟩) (Subtype.ext (smul_right_injective _ pos'.ne' first))
    have times : t.1 = t'.1 := by
      have d := one_sub_pos t
      have d' := one_sub_pos t'
      have r := radii
      unfold radiusValue at r
      rw [div_eq_div_iff d.ne' d'.ne'] at r
      exact Subtype.ext (by nlinarith)
    have same : z = z' := by
      funext i
      induction i using Fin.addCases with
      | left i => exact congrFun ex i
      | right i =>
        induction i using Fin.cases with
        | zero => rw [← et, ← et', times]
        | succ i =>
          have ww : (fun i : Fin k => z (Fin.natAdd s i.succ)) = fun i : Fin k => z' (Fin.natAdd s i.succ) := by
            rw [← ew, ← ew']
            exact congrArg _ second
          exact congrFun ww i
    rw [same]
  have quotJ : IsQuotientMap (Prod.map (id : I → I) J) :=
    IsQuotientMap.of_surjective_continuous (Function.surjective_id.prodMap surj)
      (continuous_id.prodMap J.continuous)
  let H' : C(I × (Fin (s + (k + 1)) → I), Frames k) := H.toContinuousMap
  have factor' : Function.FactorsThrough H' (Prod.map (id : I → I) J) := by
    rintro ⟨τ, z⟩ ⟨τ', z'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    change τ = τ' at h1
    subst h1
    exact fibres z z' h2 τ
  let G : C(I × Ambient s k, Frames k) :=
    (show IsQuotientMap (⟨Prod.map (id : I → I) J, continuous_id.prodMap J.continuous⟩ :
      C(I × (Fin (s + (k + 1)) → I), I × Ambient s k)) from quotJ).lift H' factor'
  have Gval : ∀ (τ : I) (z), G (τ, J z) = H (τ, z) := by
    intro τ z
    exact DFunLike.congr_fun ((show IsQuotientMap (⟨Prod.map (id : I → I) J,
      continuous_id.prodMap J.continuous⟩ :
      C(I × (Fin (s + (k + 1)) → I), I × Ambient s k)) from quotJ).lift_comp H' factor') (τ, z)
  have Jinfty : ∃ z, z ∈ Cube.boundary (Fin (s + (k + 1))) ∧ J z = OnePoint.infty := by
    refine ⟨fun _ => 1, ⟨⟨0, by omega⟩, Or.inr rfl⟩, ?_⟩
    exact parameterMap_outside _ _ _ (Or.inl rfl)
  have nullf : f.HomotopicRel (ContinuousMap.const _ OnePoint.infty)
      {(OnePoint.infty : Ambient s k)} := by
    refine ⟨{ toFun := G
              continuous_toFun := G.continuous
              map_zero_left := fun y => ?_
              map_one_left := fun y => ?_
              prop' := fun τ y hy => ?_ }⟩
    · obtain ⟨z, rfl⟩ := surj y
      rw [Gval, H.apply_zero, fJ]
      rfl
    · obtain ⟨z, rfl⟩ := surj y
      change G (1, J z) = OnePoint.infty
      rw [Gval, H.apply_one]
      rfl
    · rw [mem_singleton_iff] at hy
      subst hy
      obtain ⟨z, hz, e⟩ := Jinfty
      change G (τ, OnePoint.infty) = f OnePoint.infty
      rw [← e, Gval, H.eq_fst τ hz, fJ]
      rfl
  have push : (collapseMap (a.comp φ)).HomotopicRel f {(OnePoint.infty : Ambient s k)} := by
    rw [← collapseMap_comp_coneMap]
    refine ⟨{ toFun := fun q => collapseMap a (pushMap b (coneMap φ q.2, q.1))
              continuous_toFun := (collapseMap a).continuous.comp ((pushMap b).continuous.comp
                (((coneMap φ).continuous.comp continuous_snd).prodMk continuous_fst))
              map_zero_left := fun y => by
                change collapseMap a (pushMap b (coneMap φ y, 0)) = collapseMap a (coneMap φ y)
                rw [pushMap_zero]
              map_one_left := fun y => rfl
              prop' := fun τ y hy => ?_ }⟩
    rw [mem_singleton_iff] at hy
    subst hy
    change collapseMap a (pushMap b (OnePoint.infty, τ)) = collapseMap a OnePoint.infty
    rw [pushMap_infty]
  exact push.trans nullf

end Novikov.HomotopySphere.EvenSurgery
