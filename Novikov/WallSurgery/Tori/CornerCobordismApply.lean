module

public import Novikov.WallSurgery.Tori.CornerCobordismTotal
public import Novikov.WallSurgery.Tori.Cobordism
public import Novikov.WallSurgery.Tori.TargetDegree
public import Novikov.WallSurgery.Tori.CobordismCover
public import Novikov.WallSurgery.Normal.Boundary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (closedModel cobordismModel CompactManifold HandleSphere
  BoundaryParametrization RelativeCobordism IsCorner)
open _root_.Novikov.WallSurgery.Normal (NormalMap NormalBordant)

variable {k n : ℕ}

def shrinkExtension (s : ℝ) : ℝ := if s < 0 then 1 / 32 + s else shrinkProfile s

theorem shrinkExtension_of_nonneg {s : ℝ} (h : 0 ≤ s) : shrinkExtension s = shrinkProfile s :=
  ite_eq_right (not_lt.2 h)

theorem strictMono_shrinkExtension : StrictMono shrinkExtension := fun a b h => by
  rcases lt_or_ge a 0 with ha | ha
  · rcases lt_or_ge b 0 with hb | hb
    · rw [shrinkExtension, shrinkExtension, ite_eq_left ha, ite_eq_left hb]
      exact add_lt_add_right h _
    · rw [shrinkExtension_of_nonneg hb, shrinkExtension, ite_eq_left ha]
      have := le_shrinkProfile hb
      linarith
  · have hb : 0 ≤ b := ha.trans h.le
    rw [shrinkExtension_of_nonneg ha, shrinkExtension_of_nonneg hb]
    exact strictMonoOn_shrinkProfile ha hb h

theorem surjective_shrinkExtension : Surjective shrinkExtension := fun t => by
  rcases lt_or_ge t (1 / 32) with h | h
  · refine ⟨t - 1 / 32, ?_⟩
    rw [shrinkExtension, ite_eq_left (show t - 1 / 32 < 0 by linarith)]
    ring
  have m : (0 : ℝ) ≤ max t 1 := le_trans zero_le_one (le_max_right _ _)
  have ivt := intermediate_value_Icc m contDiff_shrinkProfile.continuous.continuousOn
  rw [shrinkProfile_zero,
    shrinkProfile_of_ge (le_trans (by norm_num : (3 / 16 : ℝ) ≤ 1) (le_max_right t 1))] at ivt
  obtain ⟨s, hs, es⟩ := ivt ⟨h, le_max_left _ _⟩
  exact ⟨s, (shrinkExtension_of_nonneg hs.1).trans es⟩

def shrinkIso : ℝ ≃ₜ ℝ :=
  (strictMono_shrinkExtension.orderIsoOfSurjective _ surjective_shrinkExtension).toHomeomorph

theorem shrinkIso_symm_apply (s : ℝ) : shrinkIso.symm (shrinkExtension s) = s :=
  shrinkIso.symm_apply_apply s

theorem monotone_shrinkIso_symm : Monotone shrinkIso.symm :=
  (strictMono_shrinkExtension.orderIsoOfSurjective _ surjective_shrinkExtension).symm.monotone

def unshrink (ρ : ℝ) : ℝ := 1 - max 0 (shrinkIso.symm (4 * Real.arccos ρ / Real.pi)) / 2

theorem continuous_unshrink : Continuous unshrink :=
  continuous_const.sub ((continuous_const.max (shrinkIso.symm.continuous.comp
    ((continuous_const.mul Real.continuous_arccos).div_const _))).div_const _)

theorem unshrink_cos {σ : ℝ} (h₀ : 0 ≤ σ) (h₂ : σ ≤ 2) :
    unshrink (Real.cos (Real.pi * σ / 4)) = 1 - max 0 (shrinkIso.symm σ) / 2 := by
  have hπ := Real.pi_pos
  have a : Real.arccos (Real.cos (Real.pi * σ / 4)) = Real.pi * σ / 4 := by
    refine Real.arccos_cos (by positivity) ?_
    nlinarith
  have b : 4 * (Real.pi * σ / 4) / Real.pi = σ := by field_simp
  rw [unshrink, a, b]

theorem unshrink_profile {s : ℝ} (hs : 0 ≤ s) (h : shrinkProfile s ≤ 2) :
    unshrink (Real.cos (Real.pi * shrinkProfile s / 4)) = 1 - s / 2 := by
  have h₀ : 0 ≤ shrinkProfile s := le_trans (by norm_num) (le_shrinkProfile hs)
  rw [unshrink_cos h₀ h, ← shrinkExtension_of_nonneg hs, shrinkIso_symm_apply, max_eq_right hs]

theorem unshrink_of_ge {σ : ℝ} (h : 3 / 16 ≤ σ) (h₂ : σ ≤ 2) :
    unshrink (Real.cos (Real.pi * σ / 4)) = 1 - σ / 2 := by
  have h₀ : 0 ≤ σ := le_trans (by norm_num) h
  rw [unshrink_cos h₀ h₂]
  have e : shrinkExtension σ = σ := by rw [shrinkExtension_of_nonneg h₀, shrinkProfile_of_ge h]
  conv_lhs => rw [← e]
  rw [shrinkIso_symm_apply, max_eq_right h₀]

theorem unshrink_of_le {σ : ℝ} (h₀ : 0 ≤ σ) (h : σ ≤ 1 / 32) :
    unshrink (Real.cos (Real.pi * σ / 4)) = 1 := by
  rw [unshrink_cos h₀ (h.trans (by norm_num))]
  have m : shrinkIso.symm σ ≤ 0 := by
    have e : shrinkExtension 0 = 1 / 32 := by
      rw [shrinkExtension_of_nonneg le_rfl, shrinkProfile_zero]
    have h₁ := monotone_shrinkIso_symm h
    rwa [← e, shrinkIso_symm_apply] at h₁
  rw [max_eq_left m, zero_div, sub_zero]

theorem unshrink_mem {ρ : ℝ} (h₀ : 0 ≤ ρ) : unshrink ρ ∈ Icc (0 : ℝ) 1 := by
  have hπ := Real.pi_pos
  have a : 4 * Real.arccos ρ / Real.pi ≤ 2 := by
    rw [div_le_iff₀ hπ]
    have := Real.arccos_le_pi_div_two.2 h₀
    linarith
  have two : shrinkExtension 2 = 2 := by
    rw [shrinkExtension_of_nonneg (by norm_num), shrinkProfile_of_ge (by norm_num)]
  have b : shrinkIso.symm (4 * Real.arccos ρ / Real.pi) ≤ 2 := by
    have h := monotone_shrinkIso_symm a
    have e : shrinkIso.symm 2 = 2 := by
      conv_lhs => rw [← two]
      exact shrinkIso_symm_apply 2
    rwa [e] at h
  have c := max_le (zero_le_two) b
  have d := le_max_left (0 : ℝ) (shrinkIso.symm (4 * Real.arccos ρ / Real.pi))
  exact ⟨by rw [unshrink]; linarith, by rw [unshrink]; linarith⟩

theorem unshrink_zero : unshrink 0 = 0 := by
  have h := unshrink_of_ge (σ := 2) (by norm_num) le_rfl
  have e : Real.cos (Real.pi * 2 / 4) = 0 := by
    rw [show Real.pi * 2 / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  rw [e] at h
  rw [h]
  norm_num

def initialPart (w : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => w i.castSucc

theorem continuous_initialPart : Continuous (initialPart (k := k)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc)

def unshrinkVector (a : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  (unshrink ‖a‖ / ‖a‖) • a

theorem norm_unshrinkVector (a : EuclideanSpace ℝ (Fin k)) : ‖unshrinkVector a‖ = unshrink ‖a‖ := by
  rcases eq_or_ne a 0 with h | h
  · rw [h, unshrinkVector, smul_zero, norm_zero, unshrink_zero]
  have n0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 h
  rw [unshrinkVector, norm_smul, norm_div, norm_norm,
    Real.norm_of_nonneg (unshrink_mem (norm_nonneg _)).1, div_mul_cancel₀ _ n0]

theorem continuous_unshrinkVector : Continuous (unshrinkVector (k := k)) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  rcases eq_or_ne a 0 with h | h
  · subst h
    have z : unshrinkVector (0 : EuclideanSpace ℝ (Fin k)) = 0 := smul_zero _
    change Tendsto unshrinkVector (𝓝 (0 : EuclideanSpace ℝ (Fin k))) (𝓝 (unshrinkVector 0))
    rw [z]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have c : Tendsto (fun a : EuclideanSpace ℝ (Fin k) => unshrink ‖a‖) (𝓝 0) (𝓝 0) := by
      have h := (continuous_unshrink.comp
        (continuous_norm (E := EuclideanSpace ℝ (Fin k)))).tendsto 0
      simpa only [norm_zero, unshrink_zero, Function.comp_def] using h
    exact c.congr fun a => (norm_unshrinkVector a).symm
  exact ((continuous_unshrink.continuousAt.comp continuous_norm.continuousAt).div
    continuous_norm.continuousAt (norm_ne_zero_iff.2 h)).smul continuousAt_id

theorem unshrinkVector_smul {u : EuclideanSpace ℝ (Fin k)} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c) :
    unshrinkVector (c • u) = unshrink c • u := by
  rw [unshrinkVector, norm_smul, Real.norm_of_nonneg hc.le, hu, mul_one, smul_smul,
    div_mul_cancel₀ _ hc.ne']

def unshrinkTarget : C(Target (k + 1) n, Target k n) :=
  ⟨fun z => (⟨unshrinkVector (initialPart (z.1 : EuclideanSpace ℝ (Fin (k + 1)))),
    mem_closedBall_zero_iff.2 (by
      rw [norm_unshrinkVector]
      exact (unshrink_mem (norm_nonneg _)).2)⟩, z.2),
    (Continuous.subtype_mk (continuous_unshrinkVector.comp (continuous_initialPart.comp
      (continuous_subtype_val.comp continuous_fst))) _).prodMk continuous_snd⟩

def capVector (ε : ℝ) (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
    (fun i => Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖ * v i) (ε * Real.cos (Real.pi / 2 * ‖v‖)))

theorem capVector_one (v : EuclideanSpace ℝ (Fin k)) : capVector 1 v = hemisphere v := by
  rw [capVector, hemisphere, one_mul]

theorem capVector_neg_one (v : EuclideanSpace ℝ (Fin k)) :
    capVector (-1) v = reflectedHemisphere v := by
  rw [capVector, reflectedHemisphere, neg_one_mul]

theorem initialPart_capVector (ε : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    initialPart (capVector ε v) = (Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖) • v := by
  refine PiLp.ext fun i => ?_
  change (Fin.snoc (α := fun _ => ℝ) (fun i => Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖ * v i)
    (ε * Real.cos (Real.pi / 2 * ‖v‖)) : Fin (k + 1) → ℝ) i.castSucc = _
  rw [Fin.snoc_castSucc]
  rfl

theorem unshrinkVector_initialPart_capVector (ε : ℝ) {v : EuclideanSpace ℝ (Fin k)}
    (hv : ‖v‖ ≤ 1) {r : ℝ} (e : v ≠ 0 → unshrink (Real.sin (Real.pi / 2 * ‖v‖)) = r / ‖v‖ * ‖v‖)
    (w : EuclideanSpace ℝ (Fin k)) (hw : v ≠ 0 → w = (r / ‖v‖) • v) (hw0 : v = 0 → w = 0) :
    unshrinkVector (initialPart (capVector ε v)) = w := by
  rw [initialPart_capVector]
  rcases eq_or_ne v 0 with h | h
  · rw [hw0 h, h, smul_zero, unshrinkVector, smul_zero]
  have nv : 0 < ‖v‖ := norm_pos_iff.2 h
  have sp : 0 < Real.sin (Real.pi / 2 * ‖v‖) := by
    have hπ := Real.pi_pos
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    nlinarith
  have d : (Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖) • v =
      Real.sin (Real.pi / 2 * ‖v‖) • (‖v‖⁻¹ • v) := by
    rw [smul_smul, div_eq_mul_inv]
  have hn : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nv.ne']
  rw [d, unshrinkVector_smul hn sp, e h, hw h, smul_smul,
    div_mul_cancel₀ _ nv.ne', div_eq_mul_inv]

def capMap (k n : ℕ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : C(Target k n, Target (k + 1) n) :=
  ⟨fun z => (⟨capVector ε (z.1 : EuclideanSpace ℝ (Fin k)), mem_closedBall_zero_iff.2
    (le_of_eq (norm_eq_one_of_hemisphere ε (by rcases hε with h | h <;> rw [h] <;> norm_num)))⟩,
      z.2), by
    have c : Continuous fun v : EuclideanSpace ℝ (Fin k) => capVector ε v := by
      rcases hε with h | h
      · rw [h]
        exact (continuous_hemisphere (k := k)).congr fun v => (capVector_one v).symm
      · rw [h]
        exact (continuous_reflectedHemisphere (k := k)).congr fun v => (capVector_neg_one v).symm
    exact (Continuous.subtype_mk (c.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk
      continuous_snd⟩

def capEquiv (k n : ℕ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ContinuousMap.HomotopyEquiv (Target k n) (Target (k + 1) n) where
  toFun := capMap k n ε hε
  invFun := ⟨fun z => (⟨0, mem_closedBall_self zero_le_one⟩, z.2),
    continuous_const.prodMk continuous_snd⟩
  left_inv := by
    have mem : ∀ (t : unitInterval) (x : Disc k),
        (t : ℝ) • (x : EuclideanSpace ℝ (Fin k)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 :=
      fun t x => mem_closedBall_zero_iff.2 (by
        rw [norm_smul, Real.norm_of_nonneg t.2.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (mem_closedBall_zero_iff.1 x.2))
    refine ⟨{ toFun := fun p => (⟨_, mem p.1 p.2.1⟩, p.2.2)
              continuous_toFun := (Continuous.subtype_mk
                ((continuous_subtype_val.comp continuous_fst).smul
                  (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))) _).prodMk
                (continuous_snd.comp continuous_snd)
              map_zero_left := fun z => Prod.ext (Subtype.ext (zero_smul ℝ _)) rfl
              map_one_left := fun z => Prod.ext (Subtype.ext (one_smul ℝ _)) rfl }⟩
  right_inv := by
    have mem : ∀ (t : unitInterval) (x : Disc (k + 1)) (w : Disc (k + 1)),
        (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin (k + 1))) + (t : ℝ) • (w : _) ∈
          closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := fun t x w =>
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) x.2 w.2 (sub_nonneg.2 t.2.2)
        t.2.1 (sub_add_cancel 1 (t : ℝ))
    set c : Disc (k + 1) := (capMap k n ε hε (⟨0, mem_closedBall_self zero_le_one⟩, 0)).1 with hc
    refine ⟨{ toFun := fun p => (⟨_, mem p.1 c p.2.1⟩, p.2.2)
              continuous_toFun := (Continuous.subtype_mk
                (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
                  continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul
                  (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))) _).prodMk
                (continuous_snd.comp continuous_snd)
              map_zero_left := fun z => Prod.ext (Subtype.ext ?_) rfl
              map_one_left := fun z => Prod.ext (Subtype.ext ?_) rfl }⟩
    · change (1 - (0 : ℝ)) • (c : EuclideanSpace ℝ (Fin (k + 1))) + (0 : ℝ) • _ = _
      rw [sub_zero, one_smul, zero_smul, add_zero]
      rfl
    · change (1 - (1 : ℝ)) • _ + (1 : ℝ) • (z.1 : EuclideanSpace ℝ (Fin (k + 1))) = _
      rw [sub_self, zero_smul, one_smul, zero_add]
      rfl

theorem exists_homotopyEquiv_of_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (f : C(X, Y)) (h : f.Homotopic e.toFun) :
    ∃ e' : ContinuousMap.HomotopyEquiv X Y, ⇑e'.toFun = f :=
  ⟨⟨f, e.invFun, (ContinuousMap.Homotopic.comp (.refl e.invFun) h).trans e.left_inv,
    (ContinuousMap.Homotopic.comp h (.refl e.invFun)).trans e.right_inv⟩, rfl⟩

theorem exists_castManifold {a b : ℕ} (h : a = b) (V : CompactManifold.{0} (manifoldModel a)) :
    ∃ (W : CompactManifold.{0} (manifoldModel b))
      (d : V ≃ₘ⟮manifoldModel a, manifoldModel b⟯ W),
      ∀ q, d q ∈ (manifoldModel b).boundary W ↔ q ∈ (manifoldModel a).boundary V := by
  subst h
  exact ⟨V, Diffeomorph.refl _ _ _, fun _ => Iff.rfl⟩

theorem exists_castNormalMap {X : Type} [TopologicalSpace X]
    {ξ : Normal.ProjectionBundle X} {a b : ℕ} (h : a = b) (P : NormalMap.{0} ξ a) :
    ∃ φ : P.manifold ≃ₘ⟮manifoldModel a, manifoldModel b⟯
        (h ▸ P : NormalMap.{0} ξ b).manifold,
      (∀ x, (h ▸ P : NormalMap.{0} ξ b).map (φ x) = P.map x) ∧
      ∀ x, φ x ∈ (manifoldModel b).boundary (h ▸ P : NormalMap.{0} ξ b).manifold ↔
        x ∈ (manifoldModel a).boundary P.manifold := by
  subst h
  exact ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => Iff.rfl⟩

theorem collar_boundary_of_eq_zero {j m : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (j + m)) M] [IsManifold (manifoldModel (j + m)) ∞ M]
    {f : C(M, Target j m)} {O : Opens (HandleSphere j)} (col : Collar f O)
    (a : collarDomain j m O) (ha : (a.1.2.2 : ℝ) = 0) :
    col.toFun a ∈ (manifoldModel (j + m)).boundary M := by
  have h₁ := (col.isLocalDiffeomorph a).isInteriorPoint_iff (by simp)
  have h₂ := mem_boundary_collarDomain_of_eq_zero a ha
  change (manifoldModel (j + m)).IsBoundaryPoint (col.toFun a)
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, ← h₁,
    ← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  exact h₂

theorem exists_collar_zero (y : StructureRep k n) {q : y.manifold}
    (h : ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ = 1) :
    ∃ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) = 0 ∧ y.collar.toFun a = q := by
  obtain ⟨a, ha⟩ := exists_collar_eq y (q := q) (by rw [h]; norm_num)
  have e : ‖((y.map (y.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k))‖ =
      1 - (a.1.2.2 : ℝ) / 2 := by rw [y.collar.map_toFun, norm_collarPoint]
  rw [ha, h] at e
  exact ⟨a, by linarith, ha⟩

end Novikov.WallSurgery.Tori
