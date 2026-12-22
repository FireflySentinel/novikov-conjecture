module

public import Novikov.WallSurgery.Tori.CornerCobordismApply
public import Novikov.WallSurgery.Tori.Signature.Marking
public import Novikov.WallSurgery.Tori.CobordismGlueTop

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (closedModel cobordismModel CompactManifold HandleSphere
  BoundaryParametrization RelativeCobordism)

variable {k n : ℕ} {y y' : StructureRep k n}

theorem unshrinkTarget_capMap_shrink {p : ℕ} {B : CompactManifold.{0} (closedModel p)}
    {V : CompactManifold.{0} (manifoldModel (p + 1))} {κ : B × EuclideanHalfSpace 1 → V}
    (κi : InjOn κ {x | x.2.1 0 < 1 / 2}) (y : StructureRep k n)
    (d : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (p + 1)⟯ V)
    (base : ∀ b : B, ∃ a₀ : collarDomain k n ⊤, ∀ a : collarDomain k n ⊤, a.1.1 = a₀.1.1 →
      a.1.2.1 = a₀.1.2.1 → (a.1.2.2 : ℝ) < 1 / 2 → ∀ h : EuclideanHalfSpace 1,
        h.1 0 = (a.1.2.2 : ℝ) → κ (b, h) = d (y.collar.toFun a))
    (onto : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) = 0 →
      ∃ b : B, κ (b, HomotopySphere.halfLine 0 le_rfl) = d (y.collar.toFun a))
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (x : y.manifold) :
    unshrinkTarget (capMap k n ε hε (y.map (d.symm
      (shrinkMap κ shrinkProfile isShrinkProfile_shrinkProfile (d x))))) = y.map x := by
  have torus : ∀ z : Target k n, (unshrinkTarget (capMap k n ε hε z)).2 = z.2 := fun z => rfl
  have disc : ∀ z : Target k n, ((unshrinkTarget (capMap k n ε hε z)).1 :
      EuclideanSpace ℝ (Fin k)) =
      unshrinkVector (initialPart (capVector ε (z.1 : EuclideanSpace ℝ (Fin k)))) := fun z => rfl
  have point : ∀ a : collarDomain k n ⊤,
      ((y.map (y.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k)) =
        (1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin k)) := fun a => by
    rw [y.collar.map_toFun]
    rfl
  have unit : ∀ u : HandleSphere k, ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 := fun u =>
    mem_sphere_zero_iff_norm.1 u.2
  by_cases small : ∃ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) < 1 / 4 ∧ y.collar.toFun a = x
  · obtain ⟨a, ha, rfl⟩ := small
    have s0 : (0 : ℝ) ≤ a.1.2.2 := a.1.2.2.2.1
    let at0 : collarDomain k n ⊤ := ⟨(a.1.1, a.1.2.1, 0), trivial, by
      change (0 : ℝ) < 1
      exact one_pos⟩
    obtain ⟨b, hb⟩ := onto at0 rfl
    obtain ⟨a₀, H⟩ := base b
    let z0 : collarDomain k n ⊤ := ⟨(a₀.1.1, a₀.1.2.1, 0), trivial, by
      change (0 : ℝ) < 1
      exact one_pos⟩
    have h0 := H z0 rfl rfl (by
      change (0 : ℝ) < 1 / 2
      norm_num) (HomotopySphere.halfLine 0 le_rfl) rfl
    have same : y.collar.toFun z0 = y.collar.toFun at0 := d.injective (h0.symm.trans hb)
    obtain ⟨hu, ht, -⟩ := (y.collar.eq_iff _ _).1 same
    change a₀.1.1 = a.1.1 at hu
    change torusMk a₀.1.2.1 = torusMk a.1.2.1 at ht
    have value : ∀ s : collarDomain k n ⊤, s.1.1 = a₀.1.1 → s.1.2.1 = a₀.1.2.1 →
        (s.1.2.2 : ℝ) < 1 / 2 → ∀ h : EuclideanHalfSpace 1, h.1 0 = (s.1.2.2 : ℝ) →
          κ (b, h) = d (y.collar.toFun s) := H
    let a' : collarDomain k n ⊤ := ⟨(a₀.1.1, a₀.1.2.1, a.1.2.2), trivial, a.2.2⟩
    have ea : y.collar.toFun a' = y.collar.toFun a := (y.collar.eq_iff _ _).2 ⟨hu, ht, rfl⟩
    have dx : κ (b, HomotopySphere.halfLine a.1.2.2 s0) = d (y.collar.toFun a) := by
      rw [← ea]
      exact value a' rfl rfl (lt_trans ha (by norm_num)) _ rfl
    have s4 : shrinkProfile a.1.2.2 < 1 / 4 := shrinkProfile_lt s0 ha (by norm_num)
    have s1 : shrinkProfile a.1.2.2 < 1 := s4.trans (by norm_num)
    have n0 : 0 ≤ shrinkProfile a.1.2.2 := le_trans (by norm_num) (le_shrinkProfile s0)
    let a'' : collarDomain k n ⊤ := ⟨(a₀.1.1, a₀.1.2.1, ⟨shrinkProfile a.1.2.2, n0, s1.le⟩),
      trivial, s1⟩
    have E : shrinkMap κ shrinkProfile isShrinkProfile_shrinkProfile (d (y.collar.toFun a)) =
        d (y.collar.toFun a'') := by
      rw [← dx, shrinkMap_collar κi _ (show halfValue (HomotopySphere.halfLine
        (a.1.2.2 : ℝ) s0) < 1 / 2 from lt_trans ha (by norm_num))]
      exact value a'' rfl rfl (s4.trans (by norm_num)) _ rfl
    rw [E, d.symm_apply_apply]
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [disc, point a'', point a]
      change unshrinkVector (initialPart (capVector ε
        ((1 - shrinkProfile a.1.2.2 / 2) • (a₀.1.1 : EuclideanSpace ℝ (Fin k))))) =
          (1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin k))
      rw [hu]
      have r : (0 : ℝ) < 1 - shrinkProfile a.1.2.2 / 2 := by linarith
      have nv : ‖(1 - shrinkProfile a.1.2.2 / 2) • (a.1.1 : EuclideanSpace ℝ (Fin k))‖ =
          1 - shrinkProfile a.1.2.2 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg r.le, unit, mul_one]
      have angle : Real.sin (Real.pi / 2 * (1 - shrinkProfile a.1.2.2 / 2)) =
          Real.cos (Real.pi * shrinkProfile a.1.2.2 / 4) := by
        rw [show Real.pi / 2 * (1 - shrinkProfile a.1.2.2 / 2) =
          Real.pi / 2 - Real.pi * shrinkProfile a.1.2.2 / 4 by ring, Real.sin_pi_div_two_sub]
      have value' : unshrink (Real.sin (Real.pi / 2 * (1 - shrinkProfile a.1.2.2 / 2))) =
          1 - (a.1.2.2 : ℝ) / 2 := by
        rw [angle]
        exact unshrink_profile s0 (le_trans s4.le (by norm_num))
      refine unshrinkVector_initialPart_capVector ε (by rw [nv]; linarith)
        (r := 1 - (a.1.2.2 : ℝ) / 2) (fun _ => ?_) _ (fun _ => ?_) (fun h => ?_)
      · rw [nv, value', div_mul_cancel₀ _ r.ne']
      · rw [nv, smul_smul, div_mul_cancel₀ _ r.ne']
      · have c := congrArg norm h
        rw [nv, norm_zero] at c
        exact (r.ne' c).elim
    · rw [torus, y.collar.map_toFun, y.collar.map_toFun]
      exact ht
  have off : d x ∉ κ '' collarRegion B (1 / 4) := by
    rintro ⟨⟨b, h⟩, hh, e⟩
    change h.1 0 < 1 / 4 at hh
    obtain ⟨a₀, H⟩ := base b
    have h0 : 0 ≤ h.1 0 := h.2
    let a : collarDomain k n ⊤ := ⟨(a₀.1.1, a₀.1.2.1, ⟨h.1 0, h0, by linarith⟩), trivial, by
      change h.1 0 < 1
      linarith⟩
    have v := H a rfl rfl (lt_trans hh (by norm_num)) h rfl
    exact small ⟨a, hh, d.injective (v.symm.trans e)⟩
  rw [shrinkMap_off off, d.symm_apply_apply]
  refine Prod.ext (Subtype.ext ?_) (torus _)
  rw [disc]
  set v := ((y.map x).1 : EuclideanSpace ℝ (Fin k)) with hv
  have le : ‖v‖ ≤ 1 := norm_coe_disc_le _
  have big : ‖v‖ ≤ 7 / 8 := by
    by_contra c
    push Not at c
    obtain ⟨a, ha⟩ := exists_collar_eq y (q := x) (lt_trans (by norm_num) c)
    refine small ⟨a, ?_, ha⟩
    have e : ‖v‖ = 1 - (a.1.2.2 : ℝ) / 2 := by rw [hv, ← ha, y.collar.map_toFun, norm_collarPoint]
    linarith
  have value' : unshrink (Real.sin (Real.pi / 2 * ‖v‖)) = ‖v‖ := by
    have angle : Real.sin (Real.pi / 2 * ‖v‖) =
        Real.cos (Real.pi * (2 * (1 - ‖v‖)) / 4) := by
      rw [show Real.pi * (2 * (1 - ‖v‖)) / 4 = Real.pi / 2 - Real.pi / 2 * ‖v‖ by ring,
        Real.cos_pi_div_two_sub]
    rw [angle, unshrink_of_ge (by linarith) (by linarith [norm_nonneg v])]
    ring
  refine unshrinkVector_initialPart_capVector ε le (r := ‖v‖) (fun h => ?_) _ (fun h => ?_)
    (fun h => h)
  · rw [value', div_self (norm_ne_zero_iff.2 h), one_mul]
  · rw [div_self (norm_ne_zero_iff.2 h), one_smul]

theorem unshrinkTarget_faceSphere {σ : ℝ} (hσ : |σ| ≤ 1 / 32) (u : HandleSphere k)
    (t : Fin n → ℝ) (hb : |σ| < 1 / 2) :
    unshrinkTarget (collarPoint (bandPoint u t σ 0 hb le_rfl zero_lt_one).1 : Target (k + 1) n) =
      (⟨(u : EuclideanSpace ℝ (Fin k)), sphere_subset_closedBall u.2⟩, torusMk t) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change unshrinkVector (initialPart ((1 - (0 : ℝ) / 2) •
    (faceSphere u σ : EuclideanSpace ℝ (Fin (k + 1))))) = u
  have hu : ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have hπ := Real.pi_pos
  have c : 0 < Real.cos (Real.pi * σ / 4) := by
    have h := abs_le.1 hσ
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · nlinarith [h.1]
    · nlinarith [h.2]
  have e : initialPart ((1 - (0 : ℝ) / 2) •
      (faceSphere u σ : EuclideanSpace ℝ (Fin (k + 1)))) =
      Real.cos (Real.pi * σ / 4) • (u : EuclideanSpace ℝ (Fin k)) := by
    rw [zero_div, sub_zero, one_smul]
    refine PiLp.ext fun i => ?_
    change (Fin.snoc (α := fun _ => ℝ)
      (fun i => Real.cos (Real.pi * σ / 4) * (u : EuclideanSpace ℝ (Fin k)) i)
      (Real.sin (Real.pi * σ / 4)) : Fin (k + 1) → ℝ) i.castSucc = _
    rw [Fin.snoc_castSucc]
    rfl
  have even : Real.cos (Real.pi * σ / 4) = Real.cos (Real.pi * |σ| / 4) := by
    rcases abs_choice σ with h | h
    · rw [h]
    · rw [h, mul_neg, neg_div, Real.cos_neg]
  rw [e, unshrinkVector_smul hu c, even, unshrink_of_le (abs_nonneg _) hσ, one_smul]

theorem exists_hCobordism_of_cornerData (c : Cobordism y y') (m : c.Marking) {p : ℕ}
    (D : CornerData p) (q : C(D.Q, Target (k + 1) n))
    (e : ContinuousMap.HomotopyEquiv D.Q (Target (k + 1) n)) (he : ⇑e.toFun = q)
    (P : CompactManifold.{0} (manifoldModel (p + 2)))
    (φ : c.data.2.manifold ≃ₘ⟮manifoldModel (k + 1 + n), manifoldModel (p + 2)⟯ P)
    (β₀ : BoundaryParametrization D.B₁ P)
    (hq : ∀ b, q (D.β b) = c.data.2.map (φ.symm (β₀ b)))
    (d : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (p + 1)⟯ D.V)
    (d' : y'.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (p + 1)⟯ D.V')
    (hjl : ∀ v, β₀ (D.jl v) = φ (m.lower (d.symm v)))
    (hju : ∀ v, β₀ (D.ju v) = φ (m.upper (d'.symm v)))
    (base : ∀ b : D.B, ∃ a₀ : collarDomain k n ⊤,
      (∀ a : collarDomain k n ⊤, a.1.1 = a₀.1.1 → a.1.2.1 = a₀.1.2.1 → (a.1.2.2 : ℝ) < 1 / 2 →
        ∀ h : EuclideanHalfSpace 1, h.1 0 = (a.1.2.2 : ℝ) →
          D.κ (b, h) = d (y.collar.toFun a) ∧ D.κ' (b, h) = d' (y'.collar.toFun a)) ∧
      ∀ (σ : ℝ) (hσ : |σ| < 1 / 2), β₀ (D.Φ (b, σ)) =
        φ (c.data.2.collar.toFun (bandPoint a₀.1.1 a₀.1.2.1 σ 0 hσ le_rfl zero_lt_one)))
    (onto : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) = 0 →
      ∃ b : D.B, D.κ (b, HomotopySphere.halfLine 0 le_rfl) = d (y.collar.toFun a) ∧
        D.κ' (b, HomotopySphere.halfLine 0 le_rfl) = d' (y'.collar.toFun a)) :
    ∃ (V V' : CompactManifold.{0} (manifoldModel (p + 1)))
      (d : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (p + 1)⟯ V)
      (d' : y'.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (p + 1)⟯ V')
      (B : CompactManifold.{0} (closedModel p)) (rc : RelativeCobordism V V' B)
      (F : C(rc.total, Target k n)), rc.IsHCobordism ∧
        (∀ x, F (rc.lower (d x)) = y.map x) ∧ (∀ x, F (rc.upper (d' x)) = y'.map x) ∧
        (∀ b t, F (rc.side (b, t)) = F (rc.lower (rc.boundary₀ b))) ∧
        ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) = 0 →
          ∃ b, rc.boundary₀ b = d (y.collar.toFun a) ∧ rc.boundary₁ b = d' (y'.collar.toFun a) := by
  obtain ⟨rc, ψ, E, E', ⟨hE⟩, ⟨hE'⟩, hlow, hup, hside, hb0, hb1, hEs, hEs'⟩ :=
    D.exists_relativeCobordism
  have neg : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have pos : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  set F : C(rc.total, Target k n) :=
    unshrinkTarget.comp (q.comp ⟨ψ.symm, ψ.symm.continuous⟩) with hF
  have Fψ : ∀ z, F (ψ z) = unshrinkTarget (q z) := fun z => by
    change unshrinkTarget (q (ψ.symm (ψ z))) = _
    rw [ψ.symm_apply_apply]
  have ql : ∀ v, q (D.β (D.jl v)) = capMap k n (-1) neg (y.map (d.symm v)) := fun v => by
    rw [hq, hjl, φ.symm_apply_apply]
    refine Prod.ext (Subtype.ext ?_) (m.map_lower _).2
    refine (m.map_lower _).1.trans ?_
    exact (capVector_neg_one _).symm
  have qu : ∀ v, q (D.β (D.ju v)) = capMap k n 1 pos (y'.map (d'.symm v)) := fun v => by
    rw [hq, hju, φ.symm_apply_apply]
    refine Prod.ext (Subtype.ext ?_) (m.map_upper _).2
    refine (m.map_upper _).1.trans ?_
    exact (capVector_one _).symm
  have base_l : ∀ b : D.B, ∃ a₀ : collarDomain k n ⊤, ∀ a : collarDomain k n ⊤,
      a.1.1 = a₀.1.1 → a.1.2.1 = a₀.1.2.1 → (a.1.2.2 : ℝ) < 1 / 2 → ∀ h : EuclideanHalfSpace 1,
        h.1 0 = (a.1.2.2 : ℝ) → D.κ (b, h) = d (y.collar.toFun a) := fun b => by
    obtain ⟨a₀, H, -⟩ := base b
    exact ⟨a₀, fun a h₁ h₂ h₃ h h₄ => (H a h₁ h₂ h₃ h h₄).1⟩
  have base_u : ∀ b : D.B, ∃ a₀ : collarDomain k n ⊤, ∀ a : collarDomain k n ⊤,
      a.1.1 = a₀.1.1 → a.1.2.1 = a₀.1.2.1 → (a.1.2.2 : ℝ) < 1 / 2 → ∀ h : EuclideanHalfSpace 1,
        h.1 0 = (a.1.2.2 : ℝ) → D.κ' (b, h) = d' (y'.collar.toFun a) := fun b => by
    obtain ⟨a₀, H, -⟩ := base b
    exact ⟨a₀, fun a h₁ h₂ h₃ h h₄ => (H a h₁ h₂ h₃ h h₄).2⟩
  have Fl : ∀ x, F (rc.lower (d x)) = y.map x := fun x => by
    rw [hlow, Fψ, ql, hEs]
    exact unshrinkTarget_capMap_shrink D.κ_inj y d base_l
      (fun a ha => (onto a ha).imp fun _ h => h.1) (-1) neg x
  have Fu : ∀ x, F (rc.upper (d' x)) = y'.map x := fun x => by
    rw [hup, Fψ, qu, hEs']
    exact unshrinkTarget_capMap_shrink D.κ'_inj y' d' base_u
      (fun a ha => (onto a ha).imp fun _ h => h.2) 1 pos x
  have core : ∀ (z : StructureRep k n) (V : CompactManifold.{0} (manifoldModel (p + 1)))
      (dz : z.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (p + 1)⟯ V) (j : V → D.B₁)
      (jc : Continuous j) (Ez : C(V, V)) (hz : (ContinuousMap.id V).Homotopy Ez)
      (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
      (hj : ∀ v, q (D.β (j v)) = capMap k n ε hε (z.map (dz.symm v)))
      (f : C(V, rc.total)) (hf : ∀ v, f v = ψ (D.β (j (Ez v)))),
      ∃ h : ContinuousMap.HomotopyEquiv V rc.total, ⇑h.toFun = f := by
    intro z V dz j jc Ez hz ε hε hj f hf
    obtain ⟨w, hw⟩ := z.isHomotopyEquiv
    set H : ContinuousMap.HomotopyEquiv V D.Q :=
      ((dz.toHomeomorph.symm.toHomotopyEquiv.trans w).trans (capEquiv k n ε hε)).trans e.symm
      with hH
    set g : C(V, D.Q) := ⟨fun v => D.β (j v),
      D.β.isSmoothEmbedding.isEmbedding.continuous.comp jc⟩ with hg
    have Hg : H.toFun = e.invFun.comp (e.toFun.comp g) := by
      ext1 v
      change e.invFun (capMap k n ε hε (w.toFun (dz.symm v))) = e.invFun (e.toFun (g v))
      rw [hw, he]
      exact congrArg _ (hj v).symm
    have first : g.Homotopic H.toFun := by
      rw [Hg]
      exact (ContinuousMap.Homotopic.comp e.left_inv (.refl g)).symm
    have second : (g.comp Ez).Homotopic g := by
      have h := ContinuousMap.Homotopic.comp (.refl g) (⟨hz⟩ : (ContinuousMap.id V).Homotopic Ez)
      exact h.symm
    obtain ⟨h, hh⟩ := exists_homotopyEquiv_of_homotopic H (g.comp Ez) (second.trans first)
    refine ⟨h.trans ψ.toHomotopyEquiv, ?_⟩
    funext v
    change ψ (h.toFun v) = f v
    rw [hh, hf]
    rfl
  have hcob : rc.IsHCobordism := by
    refine ⟨?_, ?_⟩
    · have lc : Continuous rc.lower := rc.lower_isSmoothEmbedding.isEmbedding.continuous
      exact core y D.V d D.jl D.jl_continuous E hE (-1) neg ql ⟨rc.lower, lc⟩ hlow
    · have uc : Continuous rc.upper := rc.upper_isSmoothEmbedding.isEmbedding.continuous
      exact core y' D.V' d' D.ju D.ju_continuous E' hE' 1 pos qu ⟨rc.upper, uc⟩ hup
  have onto' : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) = 0 →
      ∃ b, rc.boundary₀ b = d (y.collar.toFun a) ∧ rc.boundary₁ b = d' (y'.collar.toFun a) := by
    intro a ha
    obtain ⟨b, h₁, h₂⟩ := onto a ha
    exact ⟨b, (hb0 b).trans h₁, (hb1 b).trans h₂⟩
  refine ⟨D.V, D.V', d, d', D.B, rc, F, hcob, Fl, Fu, fun b t => ?_, onto'⟩
  obtain ⟨a₀, H, HΦ⟩ := base b
  have small : |sideProfile t| ≤ 1 / 32 := abs_le.2 (sideProfile_mem t.2)
  have band : |sideProfile t| < 1 / 2 := lt_of_le_of_lt small (by norm_num)
  have left : F (rc.side (b, t)) =
      (⟨(a₀.1.1 : EuclideanSpace ℝ (Fin k)), sphere_subset_closedBall a₀.1.1.2⟩,
        torusMk a₀.1.2.1) := by
    rw [hside, Fψ, hq, HΦ _ band, φ.symm_apply_apply, c.data.2.collar.map_toFun]
    exact unshrinkTarget_faceSphere small _ _ band
  let z0 : collarDomain k n ⊤ := ⟨(a₀.1.1, a₀.1.2.1, 0), trivial, by
    change (0 : ℝ) < 1
    exact one_pos⟩
  have at0 : rc.boundary₀ b = d (y.collar.toFun z0) := (hb0 b).trans
    (H z0 rfl rfl (by
      change (0 : ℝ) < 1 / 2
      norm_num) (HomotopySphere.halfLine 0 le_rfl) rfl).1
  rw [left, at0, Fl, y.collar.map_toFun]
  refine Prod.ext (Subtype.ext ?_) rfl
  change (a₀.1.1 : EuclideanSpace ℝ (Fin k)) =
    (1 - (0 : ℝ) / 2) • (a₀.1.1 : EuclideanSpace ℝ (Fin k))
  rw [zero_div, sub_zero, one_smul]

end Novikov.WallSurgery.Tori
