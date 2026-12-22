module

public import Novikov.HomotopySphere.OddSurgery.Parity.Trace
public import Novikov.WallSurgery.Normal.Trace

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  SurgeryTube Surgery HandleSphere AttachingTube HandleAttachment handlePoint openUnitBall
  handleCollar rimPoint)
open Novikov.HomotopySphere.OddSurgery.Parity (HandleCell cellMap cellMap_low cellMap_high
  lowHomeomorph highHomeomorph highCells lowCells isOpenEmbedding_cellMap
  range_old_union_range_cellMap oldEquiv)

universe u

theorem cellMap_eq_old {n q m : ℕ} {X Y : CompactManifold.{u} (cobordismModel n)}
    {T : AttachingTube X q (m + 1)} (h : HandleAttachment T Y) (p : HandleCell q (m + 1))
    (a : T.complement) (e : cellMap h p = h.old a) (hz : ‖p.2.1‖ ≤ 1) :
    (p.1 : EuclideanSpace ℝ (Fin q)) ≠ 0 ∧ ∃ s : HandleSphere q,
      (p.1 : EuclideanSpace ℝ (Fin q)) =
          ‖(p.1 : EuclideanSpace ℝ (Fin q))‖ • (s : EuclideanSpace ℝ (Fin q)) ∧
        (a : X) = T.toFun (s, handlePoint ‖(p.1 : EuclideanSpace ℝ (Fin q))‖ (norm_nonneg _)
          p.2.1 hz) := by
  by_cases hp : ‖p.2.1‖ < 1
  · rw [cellMap_low h ⟨p, hp⟩] at e
    obtain ⟨hx, s, hs, ha⟩ := (h.old_eq_disc a (lowHomeomorph q (m + 1) ⟨p, hp⟩).1
      (lowHomeomorph q (m + 1) ⟨p, hp⟩).2).1 e.symm
    exact ⟨hx, s, hs, ha⟩
  · have hp' : 1 / 2 < ‖p.2.1‖ := lt_of_lt_of_le (by norm_num) (not_lt.1 hp)
    rw [cellMap_high h ⟨p, hp'⟩] at e
    obtain ⟨hx, s, hs, ha⟩ := (h.old_eq_rim _ _ _).1 e.symm
    have e' := (highHomeomorph q (m + 1)).symm_apply_apply ⟨p, hp'⟩
    have hr : rimPoint (highHomeomorph q (m + 1) ⟨p, hp'⟩).2 = p.2.1 :=
      congrArg (fun c : highCells q (m + 1) => c.1.2.1) e'
    refine ⟨hx, s, hs, ha.trans (congrArg (fun w => T.toFun (s, w)) ?_)⟩
    exact Novikov.HomotopySphere.OddSurgery.Parity.handlePoint_congr _ (norm_nonneg _) hr _ _

section Fill

variable {k : ℕ} {V : CompactManifold.{u} (manifoldModel (2 * k + 1))}

theorem exists_tube_filling (T : SurgeryTube V (k + 1) k)
    (h : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, V))
    (hh : ∀ z, h (sphereToBall z) = T.toFun (z, 0)) :
    ∃ G : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin (k + 1)), V),
      ∀ (s : HandleSphere (k + 1)) (Z : EuclideanSpace ℝ (Fin (k + 1))),
        G (sphereToBall s, Z) = T.toFun (s, Z) := by
  classical
  let E := EuclideanSpace ℝ (Fin (k + 1))
  let B := closedBall (0 : E) 1
  have Tc : Continuous T.toFun := T.isSmoothOpenEmbedding.isOpenEmbedding.continuous
  let μ : B × E → ℝ := fun w => min ‖w.2‖ 1
  have hμ : Continuous μ := (continuous_norm.comp continuous_snd).min continuous_const
  have μ0 (w) : 0 ≤ μ w := le_min (norm_nonneg _) zero_le_one
  have μ1 (w) : μ w ≤ 1 := min_le_right _ _
  have xn : Continuous fun w : B × E => ‖w.1.1‖ :=
    continuous_norm.comp (continuous_subtype_val.comp continuous_fst)
  have xle (w : B × E) : ‖w.1.1‖ ≤ 1 := mem_closedBall_zero_iff.1 w.1.2
  let φ : B × E → ℝ := fun w => max 0 (2 * ‖w.1.1‖ - 2 + μ w) / μ w
  have φ0 (w) : 0 ≤ φ w := div_nonneg (le_max_left _ _) (μ0 w)
  have φ1 (w) : φ w ≤ 1 :=
    div_le_one_of_le₀ (max_le (μ0 w) (by linarith [xle w])) (μ0 w)
  have hΦ : Continuous fun w : B × E => φ w • w.2 := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w.2 = 0
    · have v : φ w • w.2 = 0 := by rw [hw, smul_zero]
      change Filter.Tendsto _ (𝓝 w) (𝓝 (φ w • w.2))
      rw [v]
      refine squeeze_zero_norm (a := fun w' : B × E => ‖w'.2‖) (fun w' => ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg (φ0 w')]
        exact mul_le_of_le_one_left (norm_nonneg _) (φ1 w')
      · have h0 := (continuous_norm.comp (continuous_snd (X := B) (Y := E))).tendsto w
        rwa [Function.comp_apply, hw, norm_zero] at h0
    · have pos : μ w ≠ 0 := (lt_min (norm_pos_iff.2 hw) one_pos).ne'
      refine ContinuousAt.smul (ContinuousAt.div ?_ hμ.continuousAt pos) continuous_snd.continuousAt
      exact (continuous_const.max (((continuous_const.mul xn).sub continuous_const).add
        hμ)).continuousAt
  let C₁ : Set (B × E) := {w | 1 - μ w / 2 ≤ ‖w.1.1‖}
  let C₂ : Set (B × E) := {w | ‖w.1.1‖ ≤ 1 - μ w / 2}
  have hC₁ : IsClosed C₁ := isClosed_le (continuous_const.sub (hμ.div_const _)) xn
  have hC₂ : IsClosed C₂ := isClosed_le xn (continuous_const.sub (hμ.div_const _))
  have ne (w : C₁) : ‖w.1.1.1‖ ≠ 0 := by
    have h1 : 1 - μ w.1 / 2 ≤ ‖w.1.1.1‖ := w.2
    have h2 := μ1 w.1
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).ne'
  have mem (w : C₁) : ‖w.1.1.1‖⁻¹ • w.1.1.1 ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne w)]
  have pos (w : B × E) : 0 < 1 - μ w / 2 := by linarith [μ1 w]
  have mem' (w : C₂) : (1 - μ w.1 / 2)⁻¹ • w.1.1.1 ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (pos w.1).le,
      inv_mul_le_one₀ (pos w.1)]
    exact w.2
  let g₁ : C₁ → V := fun w => T.toFun (⟨_, mem w⟩, φ w.1 • w.1.2)
  let g₂ : C₂ → V := fun w => h ⟨_, mem' w⟩
  have c₁ : Continuous g₁ := by
    refine Tc.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _) (hΦ.comp continuous_subtype_val))
    exact ((xn.comp continuous_subtype_val).inv₀ ne).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have c₂ : Continuous g₂ := by
    refine h.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (((continuous_const.sub (hμ.div_const _)).comp continuous_subtype_val).inv₀
      fun w => (pos w.1).ne').smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have agree (w : B × E) (h₁ : w ∈ C₁) (h₂ : w ∈ C₂) : g₁ ⟨w, h₁⟩ = g₂ ⟨w, h₂⟩ := by
    have e : ‖w.1.1‖ = 1 - μ w / 2 := le_antisymm h₂ h₁
    have f0 : φ w = 0 := by
      change max 0 (2 * ‖w.1.1‖ - 2 + μ w) / μ w = 0
      rw [e, show 2 * (1 - μ w / 2) - 2 + μ w = 0 by ring, max_self, zero_div]
    change T.toFun (⟨_, mem ⟨w, h₁⟩⟩, φ w • w.2) = h ⟨_, mem' ⟨w, h₂⟩⟩
    rw [f0, zero_smul, ← hh]
    refine congrArg h (Subtype.ext ?_)
    change ‖w.1.1‖⁻¹ • w.1.1 = (1 - μ w / 2)⁻¹ • w.1.1
    rw [e]
  let G : B × E → V := fun w =>
    if hw : w ∈ C₁ then g₁ ⟨w, hw⟩ else g₂ ⟨w, show ‖w.1.1‖ ≤ 1 - μ w / 2 from
      le_of_lt (not_le.1 (show ¬1 - μ w / 2 ≤ ‖w.1.1‖ from hw))⟩
  have e₁ (w : C₁) : G w.1 = g₁ w := dite_eq_left w.2
  have e₂ (w : C₂) : G w.1 = g₂ w := by
    by_cases hw : w.1 ∈ C₁
    · exact (e₁ ⟨w.1, hw⟩).trans (agree w.1 hw w.2)
    · exact dite_eq_right hw
  have hG : Continuous G := by
    have d₁ : ContinuousOn G C₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact c₁.congr fun w => (e₁ w).symm
    have d₂ : ContinuousOn G C₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact c₂.congr fun w => (e₂ w).symm
    have hu : C₁ ∪ C₂ = univ := eq_univ_of_forall fun w => le_total (1 - μ w / 2) ‖w.1.1‖
    rw [← continuousOn_univ, ← hu]
    exact (continuousOn_union_iff_of_isClosed hC₁ hC₂).2 ⟨d₁, d₂⟩
  refine ⟨⟨G, hG⟩, fun s Z => ?_⟩
  have s1 : ‖(sphereToBall s).1‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
  have hw : (sphereToBall s, Z) ∈ C₁ := by
    change 1 - μ (sphereToBall s, Z) / 2 ≤ ‖(sphereToBall s).1‖
    rw [s1]
    linarith [μ0 (sphereToBall s, Z)]
  change G (sphereToBall s, Z) = T.toFun (s, Z)
  rw [e₁ ⟨_, hw⟩]
  refine congrArg T.toFun (Prod.ext (Subtype.ext ?_) ?_)
  · change ‖(sphereToBall s).1‖⁻¹ • (sphereToBall s).1 = s.1
    rw [s1, inv_one, one_smul]
    rfl
  · change φ (sphereToBall s, Z) • Z = Z
    by_cases hZ : Z = 0
    · rw [hZ, smul_zero]
    have m0 : 0 < μ (sphereToBall s, Z) := lt_min (norm_pos_iff.2 hZ) one_pos
    have f1 : φ (sphereToBall s, Z) = 1 := by
      change max 0 (2 * ‖(sphereToBall s).1‖ - 2 + μ (sphereToBall s, Z)) /
        μ (sphereToBall s, Z) = 1
      rw [s1, show (2 : ℝ) * 1 - 2 + μ (sphereToBall s, Z) = μ (sphereToBall s, Z) by ring,
        max_eq_right m0.le, div_self m0.ne']
    rw [f1, one_smul]

end Fill

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B : CompactManifold.{u} (closedModel (2 * k))} {T : SurgeryTube V (k + 1) k}
  {s : Surgery T V'} {c : RelativeCobordism V V' B}

theorem exists_retraction_of_surgeryTrace (τ : SurgeryTrace T s c)
    (h : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, V))
    (hh : ∀ z, h (sphereToBall z) = T.toFun (z, 0)) :
    ∃ r : C(c.total, V), ∀ x, r (c.lower x) = x := by
  classical
  obtain ⟨G, hG⟩ := exists_tube_filling T h hh
  let E := EuclideanSpace ℝ (Fin (k + 1))
  let tube : HandleSphere (k + 1) × ManifoldHalfSpace (k + 2) → V × unitInterval :=
    τ.tube.toFun
  have htube : IsOpenEmbedding tube := τ.tube.isSmoothOpenEmbedding.isOpenEmbedding
  have tube_apply (p : HandleSphere (k + 1) × ManifoldHalfSpace (k + 2)) :
      tube p = (T.toFun (p.1, WithLp.toLp 2 (Fin.tail p.2.1)),
        collarTime (p.2.1 0) (p.2.2 0 rfl)) := τ.tube_apply _ _
  have rc : Continuous fun w : ManifoldHalfSpace (k + 2) => radius (m := k) w :=
    continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp continuous_subtype_val)
  have tc : Continuous fun w : ManifoldHalfSpace (k + 2) =>
      (WithLp.toLp 2 (Fin.tail w.1) : E) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (continuous_apply i.succ).comp continuous_subtype_val)
  have compactHalf : IsCompact {w : ManifoldHalfSpace (k + 2) | radius (m := k) w ≤ 1 / 2} := by
    have hcl : IsClosed {v : Fin (k + 2) → ℝ | ∀ i : Fin (k + 2), i.val = 0 → 0 ≤ v i} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply i)
    have hemb : IsClosedEmbedding (Subtype.val : ManifoldHalfSpace (k + 2) → Fin (k + 2) → ℝ) :=
      hcl.isClosedEmbedding_subtypeVal
    have big : IsCompact {v : Fin (k + 2) → ℝ | ‖WithLp.toLp 2 v‖ ≤ 1 / 2} := by
      have e : {v : Fin (k + 2) → ℝ | ‖WithLp.toLp 2 v‖ ≤ 1 / 2} =
          (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (k + 2) => ℝ).toHomeomorph ''
            closedBall (0 : EuclideanSpace ℝ (Fin (k + 2))) (1 / 2) := by
        ext v
        constructor
        · exact fun hv => ⟨WithLp.toLp 2 v, mem_closedBall_zero_iff.2 hv, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact mem_closedBall_zero_iff.1 hw
      rw [e]
      exact (isCompact_closedBall _ _).image (Homeomorph.continuous _)
    exact hemb.isCompact_preimage big
  let K₁ : Set (V × unitInterval) :=
    tube '' (univ ×ˢ {w : ManifoldHalfSpace (k + 2) | radius (m := k) w ≤ 1 / 2})
  let K₂ : Set (V × unitInterval) :=
    (tube '' (univ ×ˢ {w : ManifoldHalfSpace (k + 2) | radius (m := k) w < 1 / 2}))ᶜ
  have hK₁ : IsClosed K₁ := ((isCompact_univ.prod compactHalf).image htube.continuous).isClosed
  have hK₂ : IsClosed K₂ :=
    (htube.isOpenMap _ (isOpen_univ.prod (isOpen_lt rc continuous_const))).isClosed_compl
  let emb := htube.isEmbedding.toHomeomorph
  let D := τ.tube.complement
  let inV : D → V × unitInterval := fun a => a.1
  have inVc : Continuous inV := continuous_subtype_val
  have positive (a : D) (p : HandleSphere (k + 1) × ManifoldHalfSpace (k + 2))
      (e : tube p = inV a) : 0 < radius (m := k) p.2 := by
    refine lt_of_le_of_ne (radius_nonneg _) fun h0 => a.2 ⟨p.1, ?_⟩
    have hw : p.2 = SmoothCobordism.halfSpaceOrigin (k + 2) := by
      refine Subtype.ext ?_
      have h1 : WithLp.toLp 2 p.2.1 = 0 := norm_eq_zero.1 h0.symm
      exact congrArg WithLp.ofLp h1
    change tube (p.1, SmoothCobordism.halfSpaceOrigin (k + 2)) = inV a
    rw [← hw]
    exact e
  have m₁ (a : D) (p : HandleSphere (k + 1) × ManifoldHalfSpace (k + 2))
      (hp : radius (m := k) p.2 ≤ 1 / 2) :
      (2 * radius (m := k) p.2) • p.1.1 ∈ closedBall (0 : E) 1 := by
    have h0 := radius_nonneg (m := k) p.2
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have back (a : D) (ha : inV a ∈ K₁) : ∃ p : HandleSphere (k + 1) × ManifoldHalfSpace (k + 2),
      radius (m := k) p.2 ≤ 1 / 2 ∧ tube p = inV a := by
    obtain ⟨p, hp, e⟩ := ha
    exact ⟨p, hp.2, e⟩
  let S₁ : Set D := inV ⁻¹' K₁
  let S₂ : Set D := inV ⁻¹' K₂
  have S₁range (a : S₁) : inV a.1 ∈ range tube := by
    obtain ⟨p, -, e⟩ := back a.1 a.2
    exact ⟨p, e⟩
  let par : S₁ → HandleSphere (k + 1) × ManifoldHalfSpace (k + 2) := fun a =>
    emb.symm ⟨inV a.1, S₁range a⟩
  have parc : Continuous par :=
    emb.symm.continuous.comp ((inVc.comp continuous_subtype_val).subtype_mk _)
  have par_eq (a : S₁) : tube (par a) = inV a.1 :=
    congrArg Subtype.val (emb.apply_symm_apply ⟨inV a.1, S₁range a⟩)
  have par_le (a : S₁) : radius (m := k) (par a).2 ≤ 1 / 2 := by
    obtain ⟨p, hp, e⟩ := back a.1 a.2
    have : par a = p := htube.injective ((par_eq a).trans e.symm)
    rw [this]
    exact hp
  let g₁ : S₁ → V := fun a => G (⟨_, m₁ a.1 (par a) (par_le a)⟩,
    WithLp.toLp 2 (Fin.tail (par a).2.1))
  have g₁c : Continuous g₁ := by
    refine G.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (tc.comp (continuous_snd.comp parc)))
    exact (continuous_const.mul (rc.comp (continuous_snd.comp parc))).smul
      (continuous_subtype_val.comp (continuous_fst.comp parc))
  let rO : D → V := fun a => if ha : a ∈ S₁ then g₁ ⟨a, ha⟩ else (inV a).1
  have outside (a : D) (p : HandleSphere (k + 1) × ManifoldHalfSpace (k + 2)) (e : tube p = inV a)
      (hp : 1 / 2 ≤ radius (m := k) p.2) : a ∈ S₂ := by
    rintro ⟨p', hp', e'⟩
    have : p' = p := htube.injective (e'.trans e.symm)
    rw [this] at hp'
    exact absurd hp'.2 (not_lt.2 hp)
  have val (a : D) (p : HandleSphere (k + 1) × ManifoldHalfSpace (k + 2)) (e : tube p = inV a)
      (hp : radius (m := k) p.2 ≤ 1 / 2) :
      rO a = G (⟨_, m₁ a p hp⟩, WithLp.toLp 2 (Fin.tail p.2.1)) := by
    have ha : a ∈ S₁ := ⟨p, ⟨mem_univ _, hp⟩, e⟩
    have hpar : par ⟨a, ha⟩ = p := htube.injective ((par_eq ⟨a, ha⟩).trans e.symm)
    have : ∀ (p' : HandleSphere (k + 1) × ManifoldHalfSpace (k + 2)) (hp' : p' = p)
        (hle : radius (m := k) p'.2 ≤ 1 / 2),
        G (⟨_, m₁ a p' hle⟩, WithLp.toLp 2 (Fin.tail p'.2.1)) =
          G (⟨_, m₁ a p hp⟩, WithLp.toLp 2 (Fin.tail p.2.1)) := by
      rintro p' rfl hle
      rfl
    exact (dite_eq_left ha).trans (this _ hpar (par_le ⟨a, ha⟩))
  have onS₂ (a : D) (ha : a ∈ S₂) : rO a = (inV a).1 := by
    by_cases h1 : a ∈ S₁
    · obtain ⟨p, hp, e⟩ := back a h1
      have hr : radius (m := k) p.2 = 1 / 2 :=
        le_antisymm hp (not_lt.1 fun hlt => ha ⟨p, ⟨mem_univ _, hlt⟩, e⟩)
      rw [val a p e hp, ← e, tube_apply]
      have hb : (⟨_, m₁ a p hp⟩ : closedBall (0 : E) 1) = sphereToBall p.1 := by
        refine Subtype.ext ?_
        change (2 * radius (m := k) p.2) • p.1.1 = p.1.1
        rw [hr, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
      rw [hb]
      exact hG _ _
    · exact dite_eq_right h1
  have rOc : Continuous rO := by
    have d₁ : ContinuousOn rO S₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact g₁c.congr fun a => (show rO a.1 = g₁ a from dite_eq_left a.2).symm
    have d₂ : ContinuousOn rO S₂ :=
      (continuous_fst.comp inVc).continuousOn.congr fun a ha => onS₂ a ha
    have hu : S₁ ∪ S₂ = univ := by
      refine eq_univ_of_forall fun a => ?_
      by_cases ha : a ∈ S₂
      · exact Or.inr ha
      · obtain ⟨p, hp, e⟩ := not_not.1 ha
        exact Or.inl ⟨p, ⟨mem_univ _, le_of_lt (show radius (m := k) p.2 < 1 / 2 from hp.2)⟩, e⟩
    rw [← continuousOn_univ, ← hu]
    exact (continuousOn_union_iff_of_isClosed (hK₁.preimage inVc) (hK₂.preimage inVc)).2 ⟨d₁, d₂⟩
  have half (x : openUnitBall (k + 1)) : 0 < max ‖(x : E)‖ (1 / 2) :=
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have m₂ (x : openUnitBall (k + 1)) :
      (max ‖(x : E)‖ (1 / 2))⁻¹ • (x : E) ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (half x).le,
      inv_mul_le_one₀ (half x)]
    exact le_max_left _ _
  let coef : HandleCell (k + 1) (k + 1) → ℝ := fun p =>
    ‖(p.1 : E)‖ * (2 / (1 + ‖p.2.1‖ ^ 2))
  let rC : HandleCell (k + 1) (k + 1) → V := fun p =>
    G (⟨_, m₂ p.1⟩, coef p • p.2.1)
  have rCc : Continuous rC := by
    have x1 : Continuous fun p : HandleCell (k + 1) (k + 1) => (p.1 : E) :=
      continuous_subtype_val.comp continuous_fst
    have z1 : Continuous fun p : HandleCell (k + 1) (k + 1) => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    have coefc : Continuous coef := x1.norm.mul
      (continuous_const.div (continuous_const.add (z1.norm.pow 2)) fun p => by
        positivity)
    refine G.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _) (coefc.smul z1))
    exact ((x1.norm.max continuous_const).inv₀ fun p => (half p.1).ne').smul x1
  have agree (p : HandleCell (k + 1) (k + 1)) (a : D)
      (e : cellMap τ.handle p = τ.handle.old a) : rC p = rO a := by
    have hz : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
    obtain ⟨hx, s₀, hs, ha⟩ := cellMap_eq_old τ.handle p a e hz
    set ρ := ‖(p.1 : E)‖ with hρ
    have ρ0 : 0 < ρ := norm_pos_iff.2 hx
    set w := handlePoint ρ (norm_nonneg _) p.2.1 hz with hw
    have e' : tube (s₀, w) = inV a := ha.symm
    have hr : radius (m := k) w = ρ := radius_handlePoint _ _ _ _
    have ht : WithLp.toLp 2 (Fin.tail w.1) = coef p • p.2.1 := by
      refine PiLp.ext fun j => ?_
      change ρ * (2 * p.2.1 j / (1 + ‖p.2.1‖ ^ 2)) = ρ * (2 / (1 + ‖p.2.1‖ ^ 2)) * p.2.1 j
      ring
    rcases le_or_gt ρ (1 / 2) with hle | hgt
    · rw [val a (s₀, w) e' (hr.le.trans hle)]
      refine congrArg₂ (fun b t => G (b, t)) (Subtype.ext ?_) ht.symm
      change (max ρ (1 / 2))⁻¹ • (p.1 : E) = (2 * radius (m := k) w) • s₀.1
      rw [hr, max_eq_right hle, show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num, mul_smul]
      exact congrArg (fun y => (2 : ℝ) • y) hs
    · rw [onS₂ a (outside a (s₀, w) e' (le_of_lt (hr ▸ hgt))), ← e', tube_apply]
      change rC p = T.toFun (s₀, WithLp.toLp 2 (Fin.tail w.1))
      rw [ht, ← hG]
      refine congrArg (fun b => G (b, coef p • p.2.1)) (Subtype.ext ?_)
      change (max ρ (1 / 2))⁻¹ • (p.1 : E) = s₀.1
      have h1 : (p.1 : E) = ρ • s₀.1 := hs
      rw [max_eq_left hgt.le, h1, inv_smul_smul₀ ρ0.ne']
  let U : Set c.total := range τ.handle.old
  let N : Set c.total := range (cellMap τ.handle)
  have hf := isOpenEmbedding_cellMap τ.handle
  have hU : IsOpen U := τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  have hN : IsOpen N := hf.isOpen_range
  have cover : U ∪ N = univ := range_old_union_range_cellMap τ.handle
  have inN (y : c.total) (hy : y ∉ U) : y ∈ N :=
    ((cover ▸ mem_univ y : y ∈ U ∪ N)).resolve_left hy
  let oe := oldEquiv τ.handle
  let ce := hf.isEmbedding.toHomeomorph
  let r : c.total → V := fun y =>
    if hy : y ∈ U then rO (oe.symm ⟨y, hy⟩) else rC (ce.symm ⟨y, inN y hy⟩)
  have r_old (y : U) : r y.1 = rO (oe.symm y) := dite_eq_left y.2
  have r_cell (y : N) : r y.1 = rC (ce.symm y) := by
    by_cases hy : y.1 ∈ U
    · refine (r_old ⟨y.1, hy⟩).trans (agree _ _ ?_).symm
      exact (congrArg Subtype.val (ce.apply_symm_apply y)).trans
        (congrArg Subtype.val (oe.apply_symm_apply ⟨y.1, hy⟩)).symm
    · exact dite_eq_right hy
  have rcont : Continuous r := by
    have d₁ : ContinuousOn r U := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (rOc.comp oe.symm.continuous).congr fun y => (r_old y).symm
    have d₂ : ContinuousOn r N := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (rCc.comp ce.symm.continuous).congr fun y => (r_cell y).symm
    refine continuous_iff_continuousAt.2 fun y => ?_
    rcases (cover ▸ mem_univ y : y ∈ U ∪ N) with hy | hy
    · exact d₁.continuousAt (hU.mem_nhds hy)
    · exact d₂.continuousAt (hN.mem_nhds hy)
  refine ⟨⟨r, rcont⟩, fun x => ?_⟩
  have h0 : ((x, 0) : V × unitInterval) ∈ τ.tube.complement := τ.mem_complement x 0 (by norm_num)
  let a : D := ⟨(x, 0), h0⟩
  have el : c.lower x = τ.handle.old a := τ.lower_eq x h0
  change r (c.lower x) = x
  rw [el, r_old ⟨_, mem_range_self a⟩]
  have ea : oe.symm ⟨τ.handle.old a, mem_range_self a⟩ = a := oe.symm_apply_apply a
  rw [ea]
  refine onS₂ a fun ⟨p, _, e⟩ => ?_
  have h1 := congrArg (fun z : V × unitInterval => (z.2 : ℝ)) ((tube_apply p).symm.trans e)
  change (collarTime (p.2.1 0) (p.2.2 0 rfl) : ℝ) = 0 at h1
  have h2 := half_lt_collarTime (p.2.1 0) (p.2.2 0 rfl)
  linarith

end Novikov.WallSurgery.Odd
