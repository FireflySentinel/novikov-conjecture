module

public import Novikov.TopologicalBordism.Frames
public import Novikov.TopologicalBordism.Collapse
public import Novikov.TopologicalBordism.Classifying.Oriented
public import Novikov.Microbundle.ComparisonOrthogonal

@[expose] public section

noncomputable section

open Set Topology Filter CategoryTheory Opposite

namespace Novikov

open MicrobundleThomSpace

abbrev orientedThomBundle (k : ℕ) (X : Type) [TopologicalSpace X] :=
  (orientedUniversalTwist k).universalMicrobundle.prodSpace X

theorem exists_reflection {k : ℕ} (hk : 0 < k) :
    ∃ ρ : (Fin k → ℝ) ≃ₜ (Fin k → ℝ), ρ 0 = 0 ∧ germDegree ρ = -1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let ρ := (reflectionEquiv j).toHomeomorph
  have h0 : ρ 0 = 0 := map_zero (reflectionEquiv j)
  refine ⟨ρ, h0, ?_⟩
  refine (germDegree_eq_localDegree ⟨reflectionEquiv j, (reflectionEquiv j).continuous⟩
    (mapsTo_punctured (reflectionEquiv j)) (.of_forall fun _ => rfl)
    (IsEmbeddingGerm.of_injective ρ.continuous ρ.injective h0).isPunctureGerm).trans
    (localDegree_reflectionEquiv j)

variable {m k : ℕ} {L : Set (Fin (m + k) → ℝ)} {X : Type} [TopologicalSpace X]

structure ThomTransverse (G : C(Fin (m + k) → ℝ, MicrobundleThomSpace (orientedThomBundle k X)))
    (ν : NormalMicrobundle L k) : Prop where
  piece : IsTransversePiece G (thomNormalMicrobundle (orientedThomBundle k X)) ν

def squash (n : ℕ) (r : ℝ) (v : Fin n → ℝ) : Fin n → ℝ := (r / (1 + ‖v‖)) • v

theorem continuous_squash (n : ℕ) (r : ℝ) : Continuous (squash n r) :=
  (continuous_const.div (continuous_const.add continuous_norm) fun v =>
    (add_pos_of_pos_of_nonneg one_pos (norm_nonneg v)).ne').smul continuous_id

theorem squash_zero (n : ℕ) (r : ℝ) : squash n r 0 = 0 := smul_zero _

theorem norm_squash (n : ℕ) {r : ℝ} (hr : 0 < r) (v : Fin n → ℝ) :
    ‖squash n r v‖ = r * ‖v‖ / (1 + ‖v‖) := by
  have h : 0 < 1 + ‖v‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg v)
  rw [squash, norm_smul, Real.norm_of_nonneg (div_pos hr h).le, div_mul_eq_mul_div]

theorem norm_squash_le (n : ℕ) {r : ℝ} (hr : 0 < r) (v : Fin n → ℝ) : ‖squash n r v‖ ≤ r := by
  have h : 0 < 1 + ‖v‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg v)
  rw [norm_squash n hr, div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left (by linarith) hr.le

theorem isOpenEmbedding_squash (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding (squash n r) := by
  have hi : Function.Injective (squash n r) := by
    intro a b e
    have ha : 0 < 1 + ‖a‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg a)
    have hb : 0 < 1 + ‖b‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg b)
    have hn := congrArg (‖·‖) e
    simp only [norm_squash n hr] at hn
    rw [div_eq_div_iff ha.ne' hb.ne'] at hn
    have h : ‖a‖ = ‖b‖ := by
      have h' : r * (‖a‖ - ‖b‖) = 0 := by linear_combination hn
      rcases mul_eq_zero.mp h' with h' | h'
      · exact absurd h' hr.ne'
      · exact sub_eq_zero.mp h'
    unfold squash at e
    rw [h] at e
    exact smul_right_injective _ (div_pos hr hb).ne' e
  exact .of_continuous_injective_isOpenMap (continuous_squash n r) hi fun U hU =>
    OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl
      (continuous_squash n r).continuousOn hi.injOn hU

theorem germDegree_squash (n : ℕ) {r : ℝ} (hr : 0 < r) : germDegree (squash n r) = 1 := by
  have key := germDegree_eq_of_homotopy (n := n) one_pos
    (fun a : unitInterval × (Fin n → ℝ) =>
      ((1 - (a.1 : ℝ)) + (a.1 : ℝ) * (r / (1 + ‖a.2‖))) • a.2) (by
      have h : Continuous fun a : unitInterval × (Fin n → ℝ) => r / (1 + ‖a.2‖) :=
        continuous_const.div (continuous_const.add continuous_snd.norm) fun a =>
          (add_pos_of_pos_of_nonneg one_pos (norm_nonneg a.2)).ne'
      exact ((by fun_prop : Continuous fun a : unitInterval × (Fin n → ℝ) =>
        ((1 - (a.1 : ℝ)) + (a.1 : ℝ) * (r / (1 + ‖a.2‖))) • a.2)).continuousOn)
    (fun t => by
      intro a _ b _ e
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hpos (v : Fin n → ℝ) : 0 < (1 - (t : ℝ)) + (t : ℝ) * (r / (1 + ‖v‖)) := by
        have h : 0 < r / (1 + ‖v‖) :=
          div_pos hr (add_pos_of_pos_of_nonneg one_pos (norm_nonneg v))
        rcases ht1.lt_or_eq with ht | ht
        · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg ht0 h.le)
        · rw [ht, sub_self, zero_add, one_mul]
          exact h
      have hmono (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) :
          ((1 - (t : ℝ)) + (t : ℝ) * (r / (1 + x))) * x <
            ((1 - (t : ℝ)) + (t : ℝ) * (r / (1 + y))) * y := by
        have h1 : 0 < 1 + x := by linarith
        have h2 : 0 < 1 + y := by linarith
        have h3 : r / (1 + x) * x < r / (1 + y) * y := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ h1 h2]
          nlinarith
        have e1 : ((1 - (t : ℝ)) + (t : ℝ) * (r / (1 + x))) * x =
            (1 - (t : ℝ)) * x + (t : ℝ) * (r / (1 + x) * x) := by ring
        have e2 : ((1 - (t : ℝ)) + (t : ℝ) * (r / (1 + y))) * y =
            (1 - (t : ℝ)) * y + (t : ℝ) * (r / (1 + y) * y) := by ring
        rw [e1, e2]
        rcases ht1.lt_or_eq with ht | ht
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy (by linarith))
            (mul_le_mul_of_nonneg_left h3.le ht0)
        · rw [ht, sub_self, zero_mul, zero_mul, zero_add, zero_add, one_mul, one_mul]
          exact h3
      have hn := congrArg (‖·‖) e
      simp only [norm_smul, Real.norm_of_nonneg (hpos _).le] at hn
      have h : ‖a‖ = ‖b‖ := by
        rcases lt_trichotomy ‖a‖ ‖b‖ with h | h | h
        · exact absurd hn (hmono _ _ (norm_nonneg a) h).ne
        · exact h
        · exact absurd hn (hmono _ _ (norm_nonneg b) h).ne'
      change ((1 - (t : ℝ)) + (t : ℝ) * (r / (1 + ‖a‖))) • a =
        ((1 - (t : ℝ)) + (t : ℝ) * (r / (1 + ‖b‖))) • b at e
      rw [h] at e
      exact smul_right_injective _ (hpos b).ne' e)
    (fun t => smul_zero _)
  have e0 : (fun v : Fin n → ℝ => ((1 - ((0 : unitInterval) : ℝ)) +
      ((0 : unitInterval) : ℝ) * (r / (1 + ‖v‖))) • v) = id := by
    funext v
    rw [Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul]
    rfl
  have e1 : (fun v : Fin n → ℝ => ((1 - ((1 : unitInterval) : ℝ)) +
      ((1 : unitInterval) : ℝ) * (r / (1 + ‖v‖))) • v) = squash n r := by
    funext v
    rw [Set.Icc.coe_one, sub_self, zero_add, one_mul]
    rfl
  rw [e0, e1, germDegree_id] at key
  exact key.symm

namespace ThomTransverse

variable {G : C(Fin (m + k) → ℝ, MicrobundleThomSpace (orientedThomBundle k X))}
  {ν : NormalMicrobundle L k} (h : ThomTransverse G ν)

def value (z : ν.total) : (orientedUniversalTwist k).Total × X :=
  (isOpenEmbedding_of (orientedThomBundle k X)).isEmbedding.toHomeomorph.symm
    ⟨G z.1, h.piece.mapsTo z.2⟩

theorem of_value (z : ν.total) : of (orientedThomBundle k X) (h.value z) = G z.1 :=
  congrArg Subtype.val
    ((isOpenEmbedding_of (orientedThomBundle k X)).isEmbedding.toHomeomorph.apply_symm_apply
      ⟨G z.1, h.piece.mapsTo z.2⟩)

theorem continuous_value : Continuous h.value :=
  (isOpenEmbedding_of (orientedThomBundle k X)).isEmbedding.toHomeomorph.symm.continuous.comp
    ((G.continuous.comp continuous_subtype_val).subtype_mk _)

theorem projection_value (z : ν.total) :
    ((orientedThomBundle k X).projection (h.value z)) =
      (orientedThomBundle k X).projection
        (h.value (ν.bundle.sectionMap (ν.bundle.projection z))) := by
  have key (w : ν.total) :
      ((thomNormalMicrobundle (orientedThomBundle k X)).bundle.projection
        ⟨G w.1, h.piece.mapsTo w.2⟩).1 =
      of (orientedThomBundle k X) ((orientedThomBundle k X).sectionMap
        ((orientedThomBundle k X).projection (h.value w))) := rfl
  have h1 := (key z).symm.trans (h.piece.projection_comm z)
  have h2 : G (ν.bundle.projection z).1 =
      of (orientedThomBundle k X) (h.value (ν.bundle.sectionMap (ν.bundle.projection z))) := by
    rw [h.of_value, ν.section_eq]
  have h3 := (isOpenEmbedding_of (orientedThomBundle k X)).injective (h1.trans h2)
  have h4 := congrArg (orientedThomBundle k X).projection h3
  rwa [(orientedThomBundle k X).projection_section] at h4

theorem value_section (x : L) :
    h.value (ν.bundle.sectionMap x) =
      (orientedThomBundle k X).sectionMap
        ((orientedThomBundle k X).projection (h.value (ν.bundle.sectionMap x))) := by
  have hz : G (ν.bundle.sectionMap x).1 ∈ zeroSection (orientedThomBundle k X) := by
    rw [ν.section_eq]
    exact h.piece.subset_preimage x.2
  obtain ⟨b, hb⟩ := hz
  have e : h.value (ν.bundle.sectionMap x) = (orientedThomBundle k X).sectionMap b := by
    refine (isOpenEmbedding_of (orientedThomBundle k X)).injective ?_
    rw [h.of_value]
    exact hb.symm
  rw [e, (orientedThomBundle k X).projection_section]

variable (p : ProductFrame (Subtype.val : L → Fin (m + k) → ℝ)) (hp : FiberedFrame ν p)

def framePoint (u : Fin m → ℝ) (w : Fin k → ℝ) : ν.total :=
  ⟨p.total (u, w), (hp (u, w)).choose⟩

theorem projection_framePoint (u : Fin m → ℝ) (w : Fin k → ℝ) :
    ν.bundle.projection (framePoint p hp u w) = p.base u :=
  (hp (u, w)).choose_spec

theorem continuous_framePoint :
    Continuous fun z : (Fin m → ℝ) × (Fin k → ℝ) => framePoint p hp z.1 z.2 :=
  p.isOpenEmbedding_total.continuous.subtype_mk _

theorem framePoint_zero (u : Fin m → ℝ) :
    framePoint p hp u 0 = ν.bundle.sectionMap (p.base u) :=
  Subtype.ext ((p.total_zero u).trans (ν.section_eq _).symm)

def fiber (u : Fin m → ℝ) (w : Fin k → ℝ) : (orientedUniversalTwist k).Total :=
  (h.value (framePoint p hp u w)).1

def basePoint (u : Fin m → ℝ) : OrientedBase k :=
  (orientedUniversalTwist k).projection (h.fiber p hp u 0)

theorem continuous_fiber :
    Continuous fun z : (Fin m → ℝ) × (Fin k → ℝ) => h.fiber p hp z.1 z.2 :=
  continuous_fst.comp (h.continuous_value.comp (continuous_framePoint p hp))

theorem continuous_basePoint : Continuous (h.basePoint p hp) :=
  (orientedUniversalTwist k).projection.continuous.comp
    ((h.continuous_fiber p hp).comp (continuous_id.prodMk continuous_const))

theorem projection_value_framePoint (u : Fin m → ℝ) (w : Fin k → ℝ) :
    (orientedThomBundle k X).projection (h.value (framePoint p hp u w)) =
      (orientedThomBundle k X).projection (h.value (framePoint p hp u 0)) := by
  rw [h.projection_value, projection_framePoint, framePoint_zero]

theorem isZeroFrame_fiber (u : Fin m → ℝ) :
    IsZeroFrame (h.basePoint p hp u) (h.fiber p hp u) where
  continuous := (h.continuous_fiber p hp).comp (continuous_const.prodMk continuous_id)
  projection w := congrArg Prod.fst (h.projection_value_framePoint p hp u w)
  zero := by
    have e := h.value_section (p.base u)
    rw [← framePoint_zero p hp] at e
    exact congrArg Prod.fst e
  injective w w' e := by
    have hpr (w : Fin k → ℝ) : (h.value (framePoint p hp u w)).2 =
        (h.value (framePoint p hp u 0)).2 :=
      (congrArg Prod.snd (h.projection_value_framePoint p hp u w) :)
    have hv : h.value (framePoint p hp u w) = h.value (framePoint p hp u w') :=
      Prod.ext e ((hpr w).trans (hpr w').symm)
    have hG : G (framePoint p hp u w).1 = G (framePoint p hp u w').1 := by
      rw [← h.of_value, ← h.of_value, hv]
    let z (w : Fin k → ℝ) : {z : ν.total // ν.bundle.projection z = p.base u} :=
      ⟨framePoint p hp u w, projection_framePoint p hp u w⟩
    have hz := (h.piece.fiber_isOpenEmbedding (p.base u)).injective
      (a₁ := z w) (a₂ := z w') (Subtype.ext (Subtype.ext hG))
    have ht := congrArg (fun a => a.1.1) hz
    exact congrArg Prod.snd (p.isOpenEmbedding_total.injective ht)

def Positive : Prop := ∀ u, FiberPositive (h.basePoint p hp u) (h.fiber p hp u)

theorem exists_compatible {p q : ProductFrame (Subtype.val : L → Fin (m + k) → ℝ)}
    (hp : FiberedFrame ν p) (hq : FiberedFrame ν q) (hp' : h.Positive p hp)
    (hq' : h.Positive q hq) (u u' : Fin m → ℝ) (e : p.base u = q.base u') :
    Nonempty (p.Compatible q u u') := by
  obtain ⟨τ, γ, hτ0, hτ, hγ, hbase, htot⟩ := exists_transition ν hp hq e
  have htot0 : ∀ᶠ w in 𝓝 (0 : Fin k → ℝ), p.total (u, w) = q.total (u', γ (0, w)) := by
    have hc : Tendsto (fun w : Fin k → ℝ => ((0 : Fin m → ℝ), w)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).tendsto' 0 0 rfl
    filter_upwards [hc.eventually htot] with w hw
    change p.total (u + 0, w) = q.total (u' + τ 0, γ (0, w)) at hw
    rwa [add_zero, hτ0, add_zero] at hw
  have hbq : h.basePoint p hp u = h.basePoint q hq u' := by
    have e1 : framePoint p hp u 0 = framePoint q hq u' 0 := by
      rw [framePoint_zero, framePoint_zero, e]
    change (orientedUniversalTwist k).projection (h.value (framePoint p hp u 0)).1 =
      (orientedUniversalTwist k).projection (h.value (framePoint q hq u' 0)).1
    rw [e1]
  obtain ⟨c, hc, hco⟩ := exists_orientedChart (h.basePoint p hp u)
  have hzp := h.isZeroFrame_fiber p hp u
  have hzq := h.isZeroFrame_fiber q hq u'
  have dp := (fiberPositive_iff c hco hc hzp).mp (hp' u)
  have dq := (fiberPositive_iff c hco (hbq ▸ hc) hzq).mp (hq' u')
  have gp := hzp.coordinate_germ c hc
  have gq := hzq.coordinate_germ c (hbq ▸ hc)
  have geq : (fun w => (c.coord (h.fiber p hp u w)).2) =ᶠ[𝓝 0]
      (fun w => (c.coord (h.fiber q hq u' w)).2) ∘ fiberSlice γ 0 := by
    filter_upwards [htot0] with w hw
    have e1 : framePoint p hp u w = framePoint q hq u' (γ (0, w)) := Subtype.ext hw
    change (c.coord (h.value (framePoint p hp u w)).1).2 =
      (c.coord (h.value (framePoint q hq u' (γ (0, w)))).1).2
    rw [e1]
  have hγg : IsPunctureGerm (fiberSlice γ 0 : (Fin k → ℝ) → (Fin k → ℝ)) :=
    ⟨1, one_pos, (fiberSlice γ 0).continuous.continuousOn, fun w _ =>
      ⟨fun hw => by_contra fun c => hγ c hw, fun hw => by
        subst hw
        have h0 := htot0.self_of_nhds
        rw [show p.total (u, 0) = q.total (u', 0) by
          rw [p.total_zero, q.total_zero, e]] at h0
        exact (congrArg Prod.snd (q.isOpenEmbedding_total.injective h0)).symm⟩⟩
  have hcomp := isPunctureGerm_comp gq.isPunctureGerm hγg
  have hdeg : germDegree (fiberSlice γ 0 : (Fin k → ℝ) → (Fin k → ℝ)) = 1 := by
    have h1 := germDegree_congr gp.isPunctureGerm geq
    rw [dp, hcomp.2, dq, one_mul] at h1
    exact h1.symm
  refine ⟨⟨τ, γ, hτ0, hτ, hγ, ?_, hbase, htot⟩⟩
  rw [← germDegree_eq_localDegree (fiberSlice γ 0) hγ (.of_forall fun _ => rfl) hγg]
  exact hdeg

theorem exists_positive_frame [ChartedSpace (Fin m → ℝ) L] {W : Set L} (hW : IsOpen W) (x : L)
    (hx : x ∈ W) :
    ∃ (p : ProductFrame (Subtype.val : L → Fin (m + k) → ℝ)) (hp : FiberedFrame ν p),
      p.base 0 = x ∧ range p.base ⊆ W ∧ h.Positive p hp := by
  obtain ⟨p, hp0, hpW, hp⟩ := exists_fiberedFrame ν hW x hx
  obtain ⟨c, hc, hco⟩ := exists_orientedChart (h.basePoint p hp 0)
  have hopen : IsOpen (h.basePoint p hp ⁻¹' c.baseSet) :=
    c.isOpen_baseSet.preimage (h.continuous_basePoint p hp)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hc)
  let κ : (Fin m → ℝ) × (Fin k → ℝ) → (Fin k → ℝ) := fun z => (c.coord (h.fiber p hp z.1 z.2)).2
  have hκc : ContinuousOn κ (Metric.closedBall 0 r ×ˢ univ) := by
    refine continuous_snd.comp_continuousOn (c.continuousOn_coord.comp
      (h.continuous_fiber p hp).continuousOn fun z hz => ?_)
    change (orientedUniversalTwist k).projection (h.fiber p hp z.1 z.2) ∈ c.baseSet
    rw [(h.isZeroFrame_fiber p hp z.1).projection]
    exact hsub hz.1
  have hκg (u : Fin m → ℝ) (hu : u ∈ Metric.closedBall (0 : Fin m → ℝ) r) :
      IsEmbeddingGerm fun w => κ (u, w) :=
    (h.isZeroFrame_fiber p hp u).coordinate_germ c (hsub hu)
  have hκi (u : Fin m → ℝ) (hu : u ∈ Metric.closedBall (0 : Fin m → ℝ) r) :
      Function.Injective fun w => κ (u, w) := by
    intro a b e
    have hz := h.isZeroFrame_fiber p hp u
    have htot (w) : h.fiber p hp u w ∈ c.totalSet := by
      change (orientedUniversalTwist k).projection (h.fiber p hp u w) ∈ c.baseSet
      rw [hz.projection]
      exact hsub hu
    have e' : c.coord (h.fiber p hp u a) = c.coord (h.fiber p hp u b) :=
      Prod.ext (by rw [c.coord_fst, c.coord_fst, hz.projection, hz.projection]) e
    exact hz.injective (by rw [← c.inverse_coord _ (htot a), ← c.inverse_coord _ (htot b), e'])
  have hdeg (u : Fin m → ℝ) (hu : u ∈ Metric.closedBall (0 : Fin m → ℝ) r) :
      germDegree (fun w => κ (u, w)) = germDegree fun w => κ (0, w) := by
    have hmem (t : unitInterval) : (t : ℝ) • u ∈ Metric.closedBall (0 : Fin m → ℝ) r := by
      rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
      rw [norm_smul, Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg u) t.2.2).trans hu
    have key := germDegree_eq_of_homotopy (n := k) one_pos
      (fun a : unitInterval × (Fin k → ℝ) => κ ((a.1 : ℝ) • u, a.2))
      (hκc.comp (((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk
        continuous_snd).continuousOn fun a _ => ⟨hmem a.1, mem_univ _⟩)
      (fun t => (hκi _ (hmem t)).injOn) (fun t => (hκg _ (hmem t)).zero)
    simp only [Set.Icc.coe_zero, zero_smul, Set.Icc.coe_one, one_smul] at key
    exact key.symm
  have h0r : (0 : Fin m → ℝ) ∈ Metric.closedBall (0 : Fin m → ℝ) r :=
    Metric.mem_closedBall_self hr.le
  have hsq := (hκg 0 h0r).degree_mul_self
  have hρ : ∃ ρ : (Fin k → ℝ) ≃ₜ (Fin k → ℝ), ρ 0 = 0 ∧
      germDegree (fun w => κ (0, ρ w)) = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hsq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨Homeomorph.refl _, rfl, h1⟩
    · have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk
          have e : (fun w => κ (0, w)) = id := funext fun w => Subsingleton.elim _ _
          rw [e, germDegree_id] at h1
          exact absurd h1 (by norm_num)
        · exact hk
      obtain ⟨ρ, hρ0, hρd⟩ := exists_reflection hk
      refine ⟨ρ, hρ0, ?_⟩
      have gρ : IsEmbeddingGerm (ρ : (Fin k → ℝ) → (Fin k → ℝ)) :=
        .of_injective ρ.continuous ρ.injective hρ0
      have e := (hκg 0 h0r).degree_comp gρ
      change germDegree ((fun w => κ (0, w)) ∘ ρ) = 1
      rw [e, h1, hρd]
      norm_num
  obtain ⟨ρ, hρ0, hρd⟩ := hρ
  let a := OpenPartialHomeomorph.univBall (0 : Fin m → ℝ) r
  have has : a.source = univ := OpenPartialHomeomorph.univBall_source 0 r
  have ha : IsOpenEmbedding a := a.isOpenEmbedding has
  have ha0 : a 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 r
  have ham (v : Fin m → ℝ) : a v ∈ Metric.closedBall (0 : Fin m → ℝ) r := by
    have h' := a.map_source (has ▸ mem_univ v)
    rw [OpenPartialHomeomorph.univBall_target 0 hr] at h'
    exact Metric.ball_subset_closedBall h'
  let q := p.reparametrize a ha ρ ρ.isOpenEmbedding hρ0
  have hq : FiberedFrame ν q := fun z => hp (a z.1, ρ z.2)
  refine ⟨q, hq, ?_, ?_, fun u => ?_⟩
  · change p.base (a 0) = x
    rw [ha0, hp0]
  · rintro _ ⟨v, rfl⟩
    exact hpW (mem_range_self (a v))
  · have hz := h.isZeroFrame_fiber q hq u
    have hbq : h.basePoint q hq u = h.basePoint p hp (a u) := by
      have e : framePoint q hq u 0 = framePoint p hp (a u) 0 := by
        refine Subtype.ext ?_
        change p.total (a u, ρ 0) = p.total (a u, 0)
        rw [hρ0]
      change (orientedUniversalTwist k).projection (h.value (framePoint q hq u 0)).1 =
        (orientedUniversalTwist k).projection (h.value (framePoint p hp (a u) 0)).1
      rw [e]
    have hbc : h.basePoint q hq u ∈ c.baseSet := by
      rw [hbq]
      exact hsub (ham u)
    refine (fiberPositive_iff c hco hbc hz).mpr ?_
    change germDegree (fun w => κ (a u, ρ w)) = 1
    have gρ : IsEmbeddingGerm (ρ : (Fin k → ℝ) → (Fin k → ℝ)) :=
      .of_injective ρ.continuous ρ.injective hρ0
    have e1 := (hκg (a u) (ham u)).degree_comp gρ
    have e2 := (hκg 0 h0r).degree_comp gρ
    change germDegree ((fun w => κ (a u, w)) ∘ ρ) = 1
    rw [e1, hdeg _ (ham u), ← e2]
    exact hρd

theorem exists_orientation [T2Space L] [ChartedSpace (Fin m → ℝ) L] :
    ∃ o : ∀ x : L, OAI.Topology.SingularHomology.Relative.Homology ℤ ({x}ᶜ : Set L) m,
      CompatibleLocalClasses m o ∧
      (∀ x, ∃ e : OAI.Topology.SingularHomology.Relative.Homology ℤ ({x}ᶜ : Set L) m ≃ₗ[ℤ] ℤ,
        e (o x) = 1) ∧
      ∀ (p : ProductFrame (Subtype.val : L → Fin (m + k) → ℝ)) (hp : FiberedFrame ν p),
        h.Positive p hp → ∀ u x (e : p.base u = x), o x = p.sign u • p.classAt u x e := by
  have hF := exists_orientation_of_productFrames
    {p : ProductFrame (Subtype.val : L → Fin (m + k) → ℝ) |
      ∃ hp : FiberedFrame ν p, h.Positive p hp}
    (fun x => by
      obtain ⟨p, hp, h0, -, hpos⟩ := h.exists_positive_frame isOpen_univ x (mem_univ x)
      exact ⟨p, ⟨hp, hpos⟩, 0, h0⟩)
    (fun p ⟨hp, hpos⟩ q ⟨hq, hqos⟩ u u' e => h.exists_compatible hp hq hpos hqos u u' e)
  obtain ⟨o, h1, h2, h3⟩ := hF
  exact ⟨o, h1, h2, fun p hp hpos u x e => h3 p ⟨hp, hpos⟩ u x e⟩

theorem positive_reparametrize
    (p : ProductFrame (Subtype.val : L → Fin (m + k) → ℝ)) (hp : FiberedFrame ν p)
    (hpos : h.Positive p hp) (a : (Fin m → ℝ) → (Fin m → ℝ)) (ha : IsOpenEmbedding a) {r : ℝ}
    (hr : 0 < r)
    (hq : FiberedFrame ν (p.reparametrize a ha (squash k r) (isOpenEmbedding_squash k hr)
      (squash_zero k r))) :
    h.Positive (p.reparametrize a ha (squash k r) (isOpenEmbedding_squash k hr) (squash_zero k r))
      hq := by
  intro u
  set q := p.reparametrize a ha (squash k r) (isOpenEmbedding_squash k hr) (squash_zero k r)
    with hqd
  have hz := h.isZeroFrame_fiber q hq u
  have hbq : h.basePoint q hq u = h.basePoint p hp (a u) := by
    have e : framePoint q hq u 0 = framePoint p hp (a u) 0 := by
      refine Subtype.ext ?_
      change p.total (a u, squash k r 0) = p.total (a u, 0)
      rw [squash_zero]
    change (orientedUniversalTwist k).projection (h.value (framePoint q hq u 0)).1 =
      (orientedUniversalTwist k).projection (h.value (framePoint p hp (a u) 0)).1
    rw [e]
  obtain ⟨c, hc, hco⟩ := exists_orientedChart (h.basePoint p hp (a u))
  have hzp := h.isZeroFrame_fiber p hp (a u)
  have hbc : h.basePoint q hq u ∈ c.baseSet := hbq ▸ hc
  refine (fiberPositive_iff c hco hbc hz).mpr ?_
  have gs : IsEmbeddingGerm (squash k r) :=
    .of_injective (continuous_squash k r) (isOpenEmbedding_squash k hr).injective
      (squash_zero k r)
  have e := (hzp.coordinate_germ c hc).degree_comp gs
  change germDegree ((fun w => (c.coord (h.fiber p hp (a u) w)).2) ∘ squash k r) = 1
  rw [e, (fiberPositive_iff c hco hc hzp).mp (hpos (a u)), germDegree_squash k hr, mul_one]

end ThomTransverse

end Novikov
