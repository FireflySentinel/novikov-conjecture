module

public import Novikov.HomotopySphere.Disc.Unique

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel IsSmoothOpenEmbedding openUnitBall)
open Framed.SumLemma (SmoothPair)

variable {n : ℕ}

theorem isPositiveDisc_congr {M : OrientedHomotopySphere.{u} n}
    {d d' : openUnitBall n → M.space} (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d)
    (hd' : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d') (e : d' = d)
    (h : IsPositiveDisc hd) : IsPositiveDisc hd' := by
  subst e
  exact h

theorem isPositiveDisc_reflect_reflect [NeZero n] {M : OrientedHomotopySphere.{u} n}
    {d : openUnitBall n → M.space} (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d)
    (h : IsPositiveDisc hd) :
    IsPositiveDisc (isSmoothOpenEmbedding_comp_ballReflect
      (isSmoothOpenEmbedding_comp_ballReflect hd)) :=
  isPositiveDisc_congr hd _ (funext fun z => congrArg d (ballReflect_ballReflect z)) h

theorem exists_compositeDisc [NeZero n] {N M : OrientedHomotopySphere.{u} n} {p : N.space}
    {old : puncture N p → M.space}
    (s : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old)
    (hor : ∀ x, PreservesOrientationAt N M (puncture N p) old s.isOpenEmbedding x)
    {d : openUnitBall n → N.space} (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d)
    (hdp : ∀ z, d z ∈ puncture N p) :
    ∃ sd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) fun z => old ⟨d z, hdp z⟩,
      IsPositiveDisc hd → IsPositiveDisc sd := by
  have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  have : Nonempty (puncture N p) := ⟨⟨_, hdp (ballCenter n)⟩⟩
  obtain ⟨g₁, hg₁, hg₁s⟩ := exists_smooth_inverse hd
  obtain ⟨g₂, hg₂, hg₂s⟩ := exists_smooth_inverse s
  have hc : Continuous fun z => (⟨d z, hdp z⟩ : puncture N p) :=
    hd.isOpenEmbedding.continuous.subtype_mk _
  have ho : IsOpenEmbedding fun z => (⟨d z, hdp z⟩ : puncture N p) :=
    IsOpenEmbedding.of_comp _ (puncture N p).isOpen.isOpenEmbedding_subtypeVal
      hd.isOpenEmbedding
  have sd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) fun z => old ⟨d z, hdp z⟩ := by
    refine isSmoothOpenEmbedding_of_inverse (s.isOpenEmbedding.comp ho)
      (s.isLocalDiffeomorph.contMDiff.comp fun z =>
        contMDiffAt_opens (hd.isLocalDiffeomorph.contMDiff z))
      (fun x => g₁ (g₂ x : N.space)) (fun a => ?_) fun a => ?_
    · rw [hg₂]
      exact hg₁ a
    · have c₂ := contMDiff_subtype_val.contMDiffAt.comp (old ⟨d a, hdp a⟩) (hg₂s ⟨d a, hdp a⟩)
      refine ContMDiffAt.comp _ ?_ c₂
      rw [hg₂]
      exact hg₁s a
  refine ⟨sd, fun hp => ?_⟩
  have c : IsPositiveChart M ((oldChart N p old s.isOpenEmbedding).symm.trans
      (discChart hd).symm) := by
    refine positive_transport _ hor _ (fun x hx => ?_) hp
    change x ∈ (discChart hd).target at hx
    rw [discChart_target] at hx
    obtain ⟨z, rfl⟩ := hx
    exact hdp z
  have key : ∀ x ∈ (discChart sd).symm.source,
      x ∈ ((oldChart N p old s.isOpenEmbedding).symm.trans (discChart hd).symm).source ∧
        (discChart sd).symm x =
          ((oldChart N p old s.isOpenEmbedding).symm.trans (discChart hd).symm) x := by
    intro x hx
    change x ∈ (discChart sd).target at hx
    rw [discChart_target] at hx
    obtain ⟨z, rfl⟩ := hx
    have h₁ : (oldChart N p old s.isOpenEmbedding).symm (old ⟨d z, hdp z⟩) = d z :=
      oldChart_symm_apply ⟨d z, hdp z⟩
    have h₂ := (discChart sd).left_inv (mem_discChart_source sd z)
    rw [discChart_coords] at h₂
    have h₃ := (discChart hd).left_inv (mem_discChart_source hd z)
    rw [discChart_coords] at h₃
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change old ⟨d z, hdp z⟩ ∈ (oldChart N p old s.isOpenEmbedding).target
      rw [oldChart_target]
      exact mem_range_self _
    · change (oldChart N p old s.isOpenEmbedding).symm (old ⟨d z, hdp z⟩) ∈
        (discChart hd).target
      rw [h₁, discChart_target]
      exact mem_range_self z
    · change (discChart sd).symm (old ⟨d z, hdp z⟩) =
        (discChart hd).symm ((oldChart N p old s.isOpenEmbedding).symm (old ⟨d z, hdp z⟩))
      rw [h₁, h₂, h₃]
  exact isPositiveChart_congr (fun x hx => (key x hx).1) (fun x hx => (key x hx).2) c

theorem smoothPair_subtypeCoe {M : OrientedHomotopySphere.{u} n} (U : Opens M.space)
    (h : Nonempty U) :
    SmoothPair (closedModel n) (closedModel n) (U.openPartialHomeomorphSubtypeCoe h) := by
  refine ⟨contMDiff_subtype_val.contMDiffOn, fun x hx => ?_⟩
  have hx' : x ∈ U := by simpa using hx
  classical
  set g : M.space → U := fun y => if hy : y ∈ U then ⟨y, hy⟩ else h.some with hg
  have ho : ∀ᶠ y in 𝓝 x, y ∈ U := U.isOpen.mem_nhds hx'
  have hgs : ContMDiffAt (closedModel n) (closedModel n) ∞ g x := by
    refine contMDiffAt_opens (contMDiffAt_id.congr_of_eventuallyEq ?_)
    filter_upwards [ho] with y hy
    exact congrArg Subtype.val (dite_eq_left hy)
  refine (hgs.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [ho] with y hy
  have e : (U.openPartialHomeomorphSubtypeCoe h).symm y = ⟨y, hy⟩ :=
    Subtype.ext ((U.openPartialHomeomorphSubtypeCoe h).right_inv (by simpa using hy))
  rw [e]
  exact (dite_eq_left hy).symm

theorem exists_tripleSum [NeZero n] (hn : 5 ≤ n)
    {M₁ M₂ M₃ P R : OrientedHomotopySphere.{u} n} (cP : ConnectedSum M₁ M₂ P)
    (cR : ConnectedSum M₂ M₃ R) (dis : Disjoint (range cP.disc₂) (range cR.disc₁))
    (pR : IsPositiveDisc cR.disc₁_isSmoothOpenEmbedding)
    (pR' : IsPositiveDisc (isSmoothOpenEmbedding_comp_ballReflect
      cR.disc₂_isSmoothOpenEmbedding)) :
    ∃ T : OrientedHomotopySphere.{u} n, Nonempty (ConnectedSum P M₃ T) ∧
      Nonempty (ConnectedSum M₁ R T) := by
  have apart : ∀ z w : openUnitBall n, cP.disc₂ z ≠ cR.disc₁ w := fun z w h =>
    disjoint_left.1 dis (mem_range_self z) ⟨w, h.symm⟩
  have mR : ∀ z, cR.disc₁ z ∈ puncture M₂ (cP.disc₂ (ballCenter n)) :=
    fun z h => apart (ballCenter n) z (mem_singleton_iff.1 h).symm
  have mP : ∀ z, cP.disc₂ z ∈ puncture M₂ (cR.disc₁ (ballCenter n)) :=
    fun z h => apart z (ballCenter n) (mem_singleton_iff.1 h)
  obtain ⟨sd, pd⟩ := exists_compositeDisc cP.old₂_isSmoothOpenEmbedding
    cP.old₂_preservesOrientation cR.disc₁_isSmoothOpenEmbedding mR
  obtain ⟨se, pe⟩ := exists_compositeDisc cR.old₁_isSmoothOpenEmbedding
    cR.old₁_preservesOrientation (isSmoothOpenEmbedding_comp_ballReflect
      cP.disc₂_isSmoothOpenEmbedding) (fun z => mP (ballReflect z))
  have se' : IsSmoothOpenEmbedding (𝓡 n) (closedModel n)
      fun z => cR.old₁ ⟨cP.disc₂ z, mP z⟩ := by
    have h := isSmoothOpenEmbedding_comp_ballReflect se
    have e : ((fun z => cR.old₁ ⟨(cP.disc₂ ∘ ballReflect) z, mP (ballReflect z)⟩) ∘ ballReflect)
        = fun z => cR.old₁ ⟨cP.disc₂ z, mP z⟩ :=
      funext fun z => congrArg cR.old₁ (Subtype.ext
        (congrArg cP.disc₂ (ballReflect_ballReflect z)))
    rwa [e] at h
  obtain ⟨T, c, c₁, c₂⟩ := exists_connectedSum_of_discs hn P M₃ _ cR.disc₂ sd
    cR.disc₂_isSmoothOpenEmbedding (pd pR) pR'
  refine ⟨T, ⟨c⟩, ?_⟩
  have mT₁ : ∀ a : puncture M₁ (cP.disc₁ (ballCenter n)),
      cP.old₁ a ∈ puncture P (c.disc₁ (ballCenter n)) := by
    intro a h
    obtain ⟨z, -, -, hb⟩ := (cP.old_eq_old_flip _ _).1
      ((mem_singleton_iff.1 h).trans (congrFun c₁ (ballCenter n)))
    exact apart _ _ hb
  have mT₁' : ∀ b : puncture M₂ (cP.disc₂ (ballCenter n)), b.1 ≠ cR.disc₁ (ballCenter n) →
      cP.old₂ b ∈ puncture P (c.disc₁ (ballCenter n)) := by
    intro b hb h
    have h' := cP.old₂_isSmoothOpenEmbedding.isOpenEmbedding.injective
      ((mem_singleton_iff.1 h).trans (congrFun c₁ (ballCenter n)))
    exact hb (congrArg Subtype.val h')
  have eT₂ : c.disc₂ (ballCenter n) = cR.disc₂ (ballCenter n) := by rw [c₂]
  have glueT : ∀ z : openUnitBall n, ∀ hz : (z : EuclideanSpace ℝ (Fin n)) ≠ 0,
      ∀ (u : puncture P (c.disc₁ (ballCenter n))) (v : puncture M₃ (c.disc₂ (ballCenter n))),
      u.1 = cP.old₂ ⟨cR.disc₁ z, mR z⟩ → v.1 = cR.disc₂ (ballFlip z) →
      c.old₁ u = c.old₂ v := fun z hz u v hu hv =>
    (c.old_eq_old_flip u v).2 ⟨z, hz, (congrFun c₁ z).trans hu.symm,
      (congrFun c₂ (ballFlip z)).trans hv.symm⟩
  have h₁ := cP.disc₁_isSmoothOpenEmbedding
  have nP₁ : Nonempty (puncture M₁ (cP.disc₁ (ballCenter n))) :=
    nonempty_puncture h₁.isOpenEmbedding
  have nP₂ : Nonempty (puncture M₂ (cP.disc₂ (ballCenter n))) :=
    nonempty_puncture cP.disc₂_isSmoothOpenEmbedding.isOpenEmbedding
  have nR₁ : Nonempty (puncture M₂ (cR.disc₁ (ballCenter n))) :=
    nonempty_puncture cR.disc₁_isSmoothOpenEmbedding.isOpenEmbedding
  have nR₂ : Nonempty (puncture M₃ (cR.disc₂ (ballCenter n))) :=
    nonempty_puncture cR.disc₂_isSmoothOpenEmbedding.isOpenEmbedding
  have nT₁ : Nonempty (puncture P (c.disc₁ (ballCenter n))) :=
    nonempty_puncture c.disc₁_isSmoothOpenEmbedding.isOpenEmbedding
  have nT₂ : Nonempty (puncture M₃ (c.disc₂ (ballCenter n))) :=
    nonempty_puncture c.disc₂_isSmoothOpenEmbedding.isOpenEmbedding
  have nR : Nonempty (puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩)) :=
    nonempty_puncture se'.isOpenEmbedding
  set OP₁ := oldChart M₁ _ cP.old₁ cP.old₁_isSmoothOpenEmbedding.isOpenEmbedding with hOP₁
  set OP₂ := oldChart M₂ _ cP.old₂ cP.old₂_isSmoothOpenEmbedding.isOpenEmbedding with hOP₂
  set OR₁ := oldChart M₂ _ cR.old₁ cR.old₁_isSmoothOpenEmbedding.isOpenEmbedding with hOR₁
  set OR₂ := oldChart M₃ _ cR.old₂ cR.old₂_isSmoothOpenEmbedding.isOpenEmbedding with hOR₂
  set OT₁ := oldChart P _ c.old₁ c.old₁_isSmoothOpenEmbedding.isOpenEmbedding with hOT₁
  set OT₂ := oldChart M₃ _ c.old₂ c.old₂_isSmoothOpenEmbedding.isOpenEmbedding with hOT₂
  set A : OpenPartialHomeomorph R.space T.space := OR₁.symm.trans (OP₂.trans OT₁) with hA
  set B : OpenPartialHomeomorph R.space T.space := OR₂.symm.trans OT₂ with hB
  set old₁ : puncture M₁ (cP.disc₁ (ballCenter n)) → T.space :=
    fun a => c.old₁ ⟨cP.old₁ a, mT₁ a⟩ with hold₁
  classical
  set G : R.space → T.space := fun y => if y ∈ range cR.old₁ then A y else B y with hG
  set old₂ : puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩) → T.space :=
    fun y => G y.1 with hold₂
  have onA : ∀ (b : puncture M₂ (cR.disc₁ (ballCenter n))),
      cR.old₁ b ∈ puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩) →
      ∃ (hb : b.1 ∈ puncture M₂ (cP.disc₂ (ballCenter n)))
        (hb' : cP.old₂ ⟨b.1, hb⟩ ∈ puncture P (c.disc₁ (ballCenter n))),
        cR.old₁ b ∈ A.source ∧ G (cR.old₁ b) = c.old₁ ⟨_, hb'⟩ := by
    intro b hy
    have hb : b.1 ∈ puncture M₂ (cP.disc₂ (ballCenter n)) := fun h => hy (by
      have e : b = ⟨cP.disc₂ (ballCenter n), mP _⟩ := Subtype.ext (mem_singleton_iff.1 h)
      rw [e]
      rfl)
    have hb' := mT₁' ⟨b.1, hb⟩ b.2
    have e₁ : OR₁.symm (cR.old₁ b) = b.1 := oldChart_symm_apply b
    have e₂ : OP₂ b.1 = cP.old₂ ⟨b.1, hb⟩ := oldChart_apply hb
    have m₁ : cR.old₁ b ∈ OR₁.target := by
      rw [hOR₁, oldChart_target]
      exact mem_range_self b
    have m₂ : b.1 ∈ OP₂.source := by
      rw [hOP₂, oldChart_source]
      exact hb
    have m₃ : OP₂ b.1 ∈ OT₁.source := by
      rw [e₂, hOT₁, oldChart_source]
      exact hb'
    refine ⟨hb, hb', ⟨m₁, ?_⟩, ?_⟩
    · change OR₁.symm (cR.old₁ b) ∈ (OP₂.trans OT₁).source
      rw [e₁]
      exact ⟨m₂, m₃⟩
    · have e : G (cR.old₁ b) = A (cR.old₁ b) := ite_eq_left (mem_range_self b)
      rw [e]
      change OT₁ (OP₂ (OR₁.symm (cR.old₁ b))) = _
      rw [e₁, e₂]
      exact oldChart_apply hb'
  have onB : ∀ (v : puncture M₃ (cR.disc₂ (ballCenter n))),
      cR.old₂ v ∈ puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩) →
      ∃ hv : v.1 ∈ puncture M₃ (c.disc₂ (ballCenter n)),
        cR.old₂ v ∈ B.source ∧ G (cR.old₂ v) = c.old₂ ⟨v.1, hv⟩ := by
    intro v hy
    have hv : v.1 ∈ puncture M₃ (c.disc₂ (ballCenter n)) := fun h =>
      v.2 (mem_singleton_iff.2 ((mem_singleton_iff.1 h).trans eT₂))
    have e₁ : OR₂.symm (cR.old₂ v) = v.1 := oldChart_symm_apply v
    have m₁ : cR.old₂ v ∈ OR₂.target := by
      rw [hOR₂, oldChart_target]
      exact mem_range_self v
    have hBv : B (cR.old₂ v) = c.old₂ ⟨v.1, hv⟩ := by
      change OT₂ (OR₂.symm (cR.old₂ v)) = _
      rw [e₁]
      exact oldChart_apply hv
    have mB : cR.old₂ v ∈ B.source := by
      refine ⟨m₁, ?_⟩
      change OR₂.symm (cR.old₂ v) ∈ OT₂.source
      rw [e₁, hOT₂, oldChart_source]
      exact hv
    refine ⟨hv, mB, ?_⟩
    by_cases h : cR.old₂ v ∈ range cR.old₁
    swap
    · exact (ite_eq_right h).trans hBv
    obtain ⟨b, hb⟩ := h
    obtain ⟨hb₁, hb₂, -, e⟩ := onA b (hb.symm ▸ hy)
    rw [← hb, e]
    obtain ⟨z, hz, hza, hzb⟩ := (cR.old_eq_old_flip b v).1 hb
    refine glueT z hz _ _ ?_ hzb.symm
    exact congrArg cP.old₂ (Subtype.ext hza.symm)
  have split : ∀ y : puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩),
      (∃ b, cR.old₁ b = y.1) ∨ ∃ v, cR.old₂ v = y.1 := fun y => by
    have h : y.1 ∈ range cR.old₁ ∪ range cR.old₂ := cR.covers ▸ mem_univ _
    exact h
  have pairA : SmoothPair (closedModel n) (closedModel n) A :=
    (smoothPair_oldChart cR.old₁_isSmoothOpenEmbedding).symm.trans (IY := closedModel n)
      ((smoothPair_oldChart cP.old₂_isSmoothOpenEmbedding).trans (IY := closedModel n)
        (smoothPair_oldChart c.old₁_isSmoothOpenEmbedding))
  have pairB : SmoothPair (closedModel n) (closedModel n) B :=
    (smoothPair_oldChart cR.old₂_isSmoothOpenEmbedding).symm.trans (IY := closedModel n)
      (smoothPair_oldChart c.old₂_isSmoothOpenEmbedding)
  have oR₁ : IsOpen (range cR.old₁) := cR.old₁_isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  have oR₂ : IsOpen (range cR.old₂) := cR.old₂_isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  have ld₂ : IsLocalDiffeomorph (closedModel n) (closedModel n) ∞ old₂ := by
    intro y
    let W := puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩)
    let ι := W.openPartialHomeomorphSubtypeCoe nR
    have pι : SmoothPair (closedModel n) (closedModel n) ι := smoothPair_subtypeCoe W nR
    have go : ∀ (E : OpenPartialHomeomorph R.space T.space),
        SmoothPair (closedModel n) (closedModel n) E → ∀ (S : Set R.space), IsOpen S →
        y.1 ∈ S → y.1 ∈ E.source → (∀ w ∈ W, w ∈ S → w ∈ E.source → G w = E w) →
        IsLocalDiffeomorphAt (closedModel n) (closedModel n) ∞ old₂ y := by
      intro E pE S hS hyS hyE heq
      have hS' : IsOpen (Subtype.val ⁻¹' S : Set W) := hS.preimage continuous_subtype_val
      have pF := (pι.trans (IY := closedModel n) pE).restr hS'
      refine pF.isLocalDiffeomorphAt (fun w hw => ?_) ?_
      · rw [OpenPartialHomeomorph.restrOpen_source] at hw
        show G w.1 = E w.1
        exact heq w.1 w.2 hw.2 hw.1.2
      · rw [OpenPartialHomeomorph.restrOpen_source]
        exact ⟨⟨trivial, hyE⟩, hyS⟩
    rcases split y with ⟨b, hb⟩ | ⟨v, hv⟩
    · obtain ⟨-, -, mA, -⟩ := onA b (hb.symm ▸ y.2)
      exact go A pairA (range cR.old₁) oR₁ ⟨b, hb⟩ (hb ▸ mA) fun w _ hw _ => ite_eq_left hw
    · obtain ⟨-, mB, -⟩ := onB v (hv.symm ▸ y.2)
      refine go B pairB (range cR.old₂) oR₂ ⟨v, hv⟩ (hv ▸ mB) fun w hw hw₂ _ => ?_
      obtain ⟨v', rfl⟩ := hw₂
      obtain ⟨hv₁, -, e⟩ := onB v' hw
      rw [e]
      have e₁ : OR₂.symm (cR.old₂ v') = v'.1 := oldChart_symm_apply v'
      change _ = OT₂ (OR₂.symm (cR.old₂ v'))
      rw [e₁]
      exact (oldChart_apply hv₁).symm
  have inj₂ : Injective old₂ := by
    have mixed : ∀ (b : puncture M₂ (cR.disc₁ (ballCenter n)))
        (v : puncture M₃ (cR.disc₂ (ballCenter n)))
        (hy : cR.old₁ b ∈ puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩))
        (hy' : cR.old₂ v ∈ puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩)),
        G (cR.old₁ b) = G (cR.old₂ v) → cR.old₁ b = cR.old₂ v := by
      intro b v hy hy' h
      obtain ⟨hb, hb', -, e⟩ := onA b hy
      obtain ⟨hv, -, e'⟩ := onB v hy'
      rw [e, e'] at h
      obtain ⟨z, hz, hza, hzb⟩ := (c.old_eq_old_flip _ _).1 h
      have h' := cP.old₂_isSmoothOpenEmbedding.isOpenEmbedding.injective
        ((congrFun c₁ z).symm.trans hza)
      refine (cR.old_eq_old_flip b v).2
        ⟨z, hz, ?_, (congrFun c₂ (ballFlip z)).symm.trans hzb⟩
      exact congrArg Subtype.val h'
    intro y y' h
    change G y.1 = G y'.1 at h
    refine Subtype.ext ?_
    by_cases m : y.1 ∈ range cR.old₁ <;> by_cases m' : y'.1 ∈ range cR.old₁
    · obtain ⟨b, hb⟩ := m
      obtain ⟨b', hb'⟩ := m'
      obtain ⟨-, -, mA, -⟩ := onA b (hb.symm ▸ y.2)
      obtain ⟨-, -, mA', -⟩ := onA b' (hb'.symm ▸ y'.2)
      have g₁ : G y.1 = A y.1 := ite_eq_left ⟨b, hb⟩
      have g₂ : G y'.1 = A y'.1 := ite_eq_left ⟨b', hb'⟩
      exact A.injOn (hb ▸ mA) (hb' ▸ mA') (g₁.symm.trans (h.trans g₂))
    · obtain ⟨b, hb⟩ := m
      rcases split y' with ⟨b', hb'⟩ | ⟨v, hv⟩
      · exact absurd ⟨b', hb'⟩ m'
      rw [← hb, ← hv] at h ⊢
      exact mixed b v (hb.symm ▸ y.2) (hv.symm ▸ y'.2) h
    · obtain ⟨b, hb⟩ := m'
      rcases split y with ⟨b', hb'⟩ | ⟨v, hv⟩
      · exact absurd ⟨b', hb'⟩ m
      rw [← hb, ← hv] at h ⊢
      exact (mixed b v (hb.symm ▸ y'.2) (hv.symm ▸ y.2) h.symm).symm
    · rcases split y with ⟨b, hb⟩ | ⟨v, hv⟩
      · exact absurd ⟨b, hb⟩ m
      rcases split y' with ⟨b, hb⟩ | ⟨v', hv'⟩
      · exact absurd ⟨b, hb⟩ m'
      obtain ⟨-, mB, -⟩ := onB v (hv.symm ▸ y.2)
      obtain ⟨-, mB', -⟩ := onB v' (hv'.symm ▸ y'.2)
      have g₁ : G y.1 = B y.1 := ite_eq_right m
      have g₂ : G y'.1 = B y'.1 := ite_eq_right m'
      exact B.injOn (hv ▸ mB) (hv' ▸ mB') (g₁.symm.trans (h.trans g₂))
  have s₂ : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old₂ :=
    ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap ld₂.contMDiff.continuous inj₂
      ld₂.isOpenMap, ld₂⟩
  have inj₁ : Injective old₁ := fun a b h => by
    have h' := c.old₁_isSmoothOpenEmbedding.isOpenEmbedding.injective h
    exact cP.old₁_isSmoothOpenEmbedding.isOpenEmbedding.injective (congrArg Subtype.val h')
  have ld₁ : IsLocalDiffeomorph (closedModel n) (closedModel n) ∞ old₁ := by
    intro a
    have l₁ : IsLocalDiffeomorphAt (closedModel n) (closedModel n) ∞
        (fun b : puncture M₁ (cP.disc₁ (ballCenter n)) =>
          (⟨cP.old₁ b, mT₁ b⟩ : puncture P (c.disc₁ (ballCenter n)))) a := by
      have s : IsSmoothOpenEmbedding (closedModel n) (closedModel n)
          (fun b : puncture M₁ (cP.disc₁ (ballCenter n)) =>
            (⟨cP.old₁ b, mT₁ b⟩ : puncture P (c.disc₁ (ballCenter n)))) := by
        have o : IsOpenEmbedding (fun b : puncture M₁ (cP.disc₁ (ballCenter n)) =>
            (⟨cP.old₁ b, mT₁ b⟩ : puncture P (c.disc₁ (ballCenter n)))) :=
          IsOpenEmbedding.of_comp _
            (puncture P (c.disc₁ (ballCenter n))).isOpen.isOpenEmbedding_subtypeVal
            cP.old₁_isSmoothOpenEmbedding.isOpenEmbedding
        obtain ⟨g, hg, hgs⟩ := exists_smooth_inverse cP.old₁_isSmoothOpenEmbedding
        refine isSmoothOpenEmbedding_of_inverse o
          (fun b => contMDiffAt_opens (cP.old₁_isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff b))
          (fun w => g w.1) (fun b => hg b) fun b => ?_
        exact ContMDiffAt.comp (⟨cP.old₁ b, mT₁ b⟩ : puncture P (c.disc₁ (ballCenter n))) (hgs b)
          contMDiff_subtype_val.contMDiffAt
      exact s.isLocalDiffeomorph a
    exact IsLocalDiffeomorphAt.comp (hf := l₁)
      (hg := c.old₁_isSmoothOpenEmbedding.isLocalDiffeomorph _)
  have s₁ : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old₁ :=
    ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap ld₁.contMDiff.continuous inj₁
      ld₁.isOpenMap, ld₁⟩
  have transport : ∀ {N N' : OrientedHomotopySphere.{u} n} {p : N.space}
      [Nonempty (puncture N p)] {old : puncture N p → N'.space} (hold : IsOpenEmbedding old)
      (hor : ∀ x, PreservesOrientationAt N N' (puncture N p) old hold x)
      (φ : OpenPartialHomeomorph N.space (Fin n → ℝ)), φ.source ⊆ {p}ᶜ → IsPositiveChart N φ →
      IsPositiveChart N' ((oldChart N p old hold).symm.trans φ) :=
    fun hold hor φ h q => positive_transport hold hor φ h q
  have or₁ : ∀ x, PreservesOrientationAt M₁ T _ old₁ s₁.isOpenEmbedding x := by
    refine preserves_of_charts s₁.isOpenEmbedding fun a => ?_
    obtain ⟨φ, hφ, haφ, hsub, pφ⟩ := exists_positiveChart M₁ a.1
      (puncture M₁ (cP.disc₁ (ballCenter n))).isOpen a.2
    refine ⟨φ, haφ, hsub, pφ, ?_⟩
    have q₁ := transport cP.old₁_isSmoothOpenEmbedding.isOpenEmbedding
      cP.old₁_preservesOrientation φ hsub pφ
    have sub₁ : (OP₁.symm.trans φ).source ⊆ {c.disc₁ (ballCenter n)}ᶜ := by
      intro w hw
      have h₁ : w ∈ OP₁.target := hw.1
      rw [hOP₁, oldChart_target] at h₁
      obtain ⟨b, rfl⟩ := h₁
      exact mT₁ b
    have q₂ := transport c.old₁_isSmoothOpenEmbedding.isOpenEmbedding
      c.old₁_preservesOrientation _ sub₁ q₁
    set Q := oldChart M₁ _ old₁ s₁.isOpenEmbedding with hQ
    have key : ∀ y, y ∈ (Q.symm.trans φ).source →
        y ∈ (OT₁.symm.trans (OP₁.symm.trans φ)).source ∧
          (Q.symm.trans φ) y = (OT₁.symm.trans (OP₁.symm.trans φ)) y := by
      intro y hy
      have h₁ : y ∈ Q.target := hy.1
      have h₂ : Q.symm y ∈ φ.source := hy.2
      set w := Q.symm y with hw
      have hwp : w ∈ puncture M₁ (cP.disc₁ (ballCenter n)) := hsub h₂
      have hyw : y = c.old₁ ⟨cP.old₁ ⟨w, hwp⟩, mT₁ _⟩ := by
        have e : Q w = y := Q.right_inv h₁
        rw [hQ, oldChart_apply hwp] at e
        exact e.symm
      have e₁ : OT₁.symm y = cP.old₁ ⟨w, hwp⟩ := by
        rw [hyw, hOT₁, oldChart_symm_apply]
      have e₂ : OP₁.symm (cP.old₁ ⟨w, hwp⟩) = w := oldChart_symm_apply (M := M₁) _
      refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩
      · change y ∈ OT₁.target
        rw [hOT₁, oldChart_target, hyw]
        exact mem_range_self _
      · change OT₁.symm y ∈ OP₁.target
        rw [e₁, hOP₁, oldChart_target]
        exact mem_range_self _
      · change OP₁.symm (OT₁.symm y) ∈ φ.source
        rwa [e₁, e₂]
      · change φ w = φ (OP₁.symm (OT₁.symm y))
        rw [e₁, e₂]
    exact isPositiveChart_congr (fun y hy => (key y hy).1) (fun y hy => (key y hy).2) q₂
  have or₂ : ∀ x, PreservesOrientationAt R T _ old₂ s₂.isOpenEmbedding x := by
    refine preserves_of_charts s₂.isOpenEmbedding fun y => ?_
    set Q := oldChart R _ old₂ s₂.isOpenEmbedding with hQ
    have Qsymm : ∀ t, t ∈ Q.target → ∀ w, Q.symm t = w →
        ∀ hw : w ∈ puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩), G w = t := by
      intro t ht w e hw
      have h := Q.right_inv ht
      rw [e, hQ, oldChart_apply hw] at h
      exact h
    have Wo : IsOpen ((puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩) : Set R.space)) :=
      (puncture R _).isOpen
    rcases split y with ⟨b, hb⟩ | ⟨v, hv⟩
    · have hyb : cR.old₁ b ∈ puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩) :=
        hb.symm ▸ y.2
      obtain ⟨hbp, -, -, -⟩ := onA b hyb
      obtain ⟨φ, hφ, hbφ, hsub, pφ⟩ := exists_positiveChart M₂ b.1
        ((puncture M₂ (cR.disc₁ (ballCenter n))).isOpen.inter
          (puncture M₂ (cP.disc₂ (ballCenter n))).isOpen) ⟨b.2, hbp⟩
      have q₁ := transport cR.old₁_isSmoothOpenEmbedding.isOpenEmbedding
        cR.old₁_preservesOrientation φ (fun w hw => (hsub hw).1) pφ
      have q₂ := transport cP.old₂_isSmoothOpenEmbedding.isOpenEmbedding
        cP.old₂_preservesOrientation φ (fun w hw => (hsub hw).2) pφ
      have sub₂ : (OP₂.symm.trans φ).source ⊆ {c.disc₁ (ballCenter n)}ᶜ := by
        intro w hw
        have h₁ : w ∈ OP₂.target := hw.1
        have h₂ : OP₂.symm w ∈ φ.source := hw.2
        rw [hOP₂, oldChart_target] at h₁
        obtain ⟨b', rfl⟩ := h₁
        have e : OP₂.symm (cP.old₂ b') = b'.1 := oldChart_symm_apply (M := M₂) b'
        rw [e] at h₂
        exact mT₁' b' (hsub h₂).1
      have q₃ := transport c.old₁_isSmoothOpenEmbedding.isOpenEmbedding
        c.old₁_preservesOrientation _ sub₂ q₂
      set χ := (OR₁.symm.trans φ).restr
        (puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩) : Set R.space) with hχ
      have χs : χ.source = (OR₁.symm.trans φ).source ∩
          (puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩) : Set R.space) :=
        OpenPartialHomeomorph.restr_source' _ _ Wo
      have pχ : IsPositiveChart R χ :=
        isPositiveChart_congr (M := R) (φ := OR₁.symm.trans φ) (ψ := χ)
          (fun w hw => by rw [χs] at hw; exact hw.1) (fun _ _ => rfl) q₁
      have e₁ : OR₁.symm (cR.old₁ b) = b.1 := oldChart_symm_apply (M := M₂) b
      have yχ : y.1 ∈ χ.source := by
        rw [χs, ← hb]
        refine ⟨⟨?_, ?_⟩, hyb⟩
        · change cR.old₁ b ∈ OR₁.target
          rw [hOR₁, oldChart_target]
          exact mem_range_self b
        · change OR₁.symm (cR.old₁ b) ∈ φ.source
          rwa [e₁]
      refine ⟨χ, yχ, fun w hw => by rw [χs] at hw; exact hw.2, pχ, ?_⟩
      have key : ∀ t, t ∈ (Q.symm.trans χ).source →
          t ∈ (OT₁.symm.trans (OP₂.symm.trans φ)).source ∧
            (Q.symm.trans χ) t = (OT₁.symm.trans (OP₂.symm.trans φ)) t := by
        intro t ht
        have h₁ : t ∈ Q.target := ht.1
        have h₂ : Q.symm t ∈ χ.source := ht.2
        rw [χs] at h₂
        obtain ⟨⟨m₁, m₂⟩, m₃⟩ := h₂
        set w := Q.symm t with hw
        have m₁' : w ∈ OR₁.target := m₁
        rw [hOR₁, oldChart_target] at m₁'
        obtain ⟨b', hb'⟩ := m₁'
        have ew : OR₁.symm w = b'.1 := by
          rw [← hb']
          exact oldChart_symm_apply (M := M₂) b'
        have m₂' : b'.1 ∈ φ.source := ew ▸ m₂
        obtain ⟨hp₁, hp₂, -, eG⟩ := onA b' (hb'.symm ▸ m₃)
        have ht' : t = c.old₁ ⟨cP.old₂ ⟨b'.1, hp₁⟩, hp₂⟩ := by
          rw [← eG, hb']
          exact (Qsymm t h₁ w rfl m₃).symm
        have e₂ : OT₁.symm t = cP.old₂ ⟨b'.1, hp₁⟩ := by
          rw [ht', hOT₁, oldChart_symm_apply]
        have e₃ : OP₂.symm (cP.old₂ ⟨b'.1, hp₁⟩) = b'.1 := oldChart_symm_apply (M := M₂) _
        refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩
        · change t ∈ OT₁.target
          rw [hOT₁, oldChart_target, ht']
          exact mem_range_self _
        · change OT₁.symm t ∈ OP₂.target
          rw [e₂, hOP₂, oldChart_target]
          exact mem_range_self _
        · change OP₂.symm (OT₁.symm t) ∈ φ.source
          rwa [e₂, e₃]
        · change φ (OR₁.symm w) = φ (OP₂.symm (OT₁.symm t))
          rw [e₂, e₃, ew]
      exact isPositiveChart_congr (fun t ht => (key t ht).1) (fun t ht => (key t ht).2) q₃
    · have hyv : cR.old₂ v ∈ puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩) :=
        hv.symm ▸ y.2
      obtain ⟨hvp, -, -⟩ := onB v hyv
      obtain ⟨φ, hφ, hvφ, hsub, pφ⟩ := exists_positiveChart M₃ v.1
        ((puncture M₃ (cR.disc₂ (ballCenter n))).isOpen.inter
          (puncture M₃ (c.disc₂ (ballCenter n))).isOpen) ⟨v.2, hvp⟩
      have q₁ := transport cR.old₂_isSmoothOpenEmbedding.isOpenEmbedding
        cR.old₂_preservesOrientation φ (fun w hw => (hsub hw).1) pφ
      have q₂ := transport c.old₂_isSmoothOpenEmbedding.isOpenEmbedding
        c.old₂_preservesOrientation φ (fun w hw => (hsub hw).2) pφ
      set χ := (OR₂.symm.trans φ).restr
        (puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩) : Set R.space) with hχ
      have χs : χ.source = (OR₂.symm.trans φ).source ∩
          (puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩) : Set R.space) :=
        OpenPartialHomeomorph.restr_source' _ _ Wo
      have pχ : IsPositiveChart R χ :=
        isPositiveChart_congr (M := R) (φ := OR₂.symm.trans φ) (ψ := χ)
          (fun w hw => by rw [χs] at hw; exact hw.1) (fun _ _ => rfl) q₁
      have e₁ : OR₂.symm (cR.old₂ v) = v.1 := oldChart_symm_apply (M := M₃) v
      have yχ : y.1 ∈ χ.source := by
        rw [χs, ← hv]
        refine ⟨⟨?_, ?_⟩, hyv⟩
        · change cR.old₂ v ∈ OR₂.target
          rw [hOR₂, oldChart_target]
          exact mem_range_self v
        · change OR₂.symm (cR.old₂ v) ∈ φ.source
          rwa [e₁]
      refine ⟨χ, yχ, fun w hw => by rw [χs] at hw; exact hw.2, pχ, ?_⟩
      have key : ∀ t, t ∈ (Q.symm.trans χ).source → t ∈ (OT₂.symm.trans φ).source ∧
          (Q.symm.trans χ) t = (OT₂.symm.trans φ) t := by
        intro t ht
        have h₁ : t ∈ Q.target := ht.1
        have h₂ : Q.symm t ∈ χ.source := ht.2
        rw [χs] at h₂
        obtain ⟨⟨m₁, m₂⟩, m₃⟩ := h₂
        set w := Q.symm t with hw
        have m₁' : w ∈ OR₂.target := m₁
        rw [hOR₂, oldChart_target] at m₁'
        obtain ⟨v', hv'⟩ := m₁'
        have ew : OR₂.symm w = v'.1 := by
          rw [← hv']
          exact oldChart_symm_apply (M := M₃) v'
        have m₂' : v'.1 ∈ φ.source := ew ▸ m₂
        obtain ⟨hp₁, -, eG⟩ := onB v' (hv'.symm ▸ m₃)
        have ht' : t = c.old₂ ⟨v'.1, hp₁⟩ := by
          rw [← eG, hv']
          exact (Qsymm t h₁ w rfl m₃).symm
        have e₂ : OT₂.symm t = v'.1 := by
          rw [ht', hOT₂, oldChart_symm_apply]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · change t ∈ OT₂.target
          rw [hOT₂, oldChart_target, ht']
          exact mem_range_self _
        · change OT₂.symm t ∈ φ.source
          rwa [e₂]
        · change φ (OR₂.symm w) = φ (OT₂.symm t)
          rw [e₂, ew]
      exact isPositiveChart_congr (fun t ht => (key t ht).1) (fun t ht => (key t ht).2) q₂
  have cover : range old₁ ∪ range old₂ = univ := by
    refine eq_univ_of_forall fun t => ?_
    have h : t ∈ range c.old₁ ∪ range c.old₂ := c.covers ▸ mem_univ t
    rcases h with ⟨x, rfl⟩ | ⟨v, rfl⟩
    · have hx : x.1 ∈ range cP.old₁ ∪ range cP.old₂ := cP.covers ▸ mem_univ _
      rcases hx with ⟨a, ha⟩ | ⟨b, hb⟩
      · exact Or.inl ⟨a, congrArg c.old₁ (Subtype.ext ha)⟩
      have hb₁ : b.1 ∈ puncture M₂ (cR.disc₁ (ballCenter n)) := fun h => x.2 (by
        rw [mem_singleton_iff, ← hb]
        exact (congrArg cP.old₂ (Subtype.ext (mem_singleton_iff.1 h))).trans
          (congrFun c₁ (ballCenter n)).symm)
      have hy : cR.old₁ ⟨b.1, hb₁⟩ ∈
          puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩) := fun h => by
        have h' := cR.old₁_isSmoothOpenEmbedding.isOpenEmbedding.injective
          (mem_singleton_iff.1 h)
        exact b.2 (mem_singleton_iff.2 (congrArg Subtype.val h'))
      obtain ⟨hb₁', hb₂', -, e⟩ := onA _ hy
      refine Or.inr ⟨⟨_, hy⟩, e.trans (congrArg c.old₁ (Subtype.ext ?_))⟩
      exact hb
    · have hv : v.1 ∈ puncture M₃ (cR.disc₂ (ballCenter n)) := fun h =>
        v.2 (mem_singleton_iff.2 ((mem_singleton_iff.1 h).trans eT₂.symm))
      have hy : cR.old₂ ⟨v.1, hv⟩ ∈
          puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩) := fun h => by
        obtain ⟨z, -, hza, -⟩ := (cR.old_eq_old_flip _ _).1 (mem_singleton_iff.1 h).symm
        exact apart _ _ hza.symm
      obtain ⟨hv₁', -, e⟩ := onB _ hy
      exact Or.inr ⟨⟨_, hy⟩, e⟩
  have rel : ∀ (a : puncture M₁ (cP.disc₁ (ballCenter n)))
      (y : puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩)),
      old₁ a = old₂ y ↔ ∃ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 ∧
        cP.disc₁ z = a ∧ cR.old₁ ⟨cP.disc₂ (ballFlip z), mP _⟩ = y.1 := by
    intro a y
    constructor
    · intro h
      change c.old₁ ⟨cP.old₁ a, mT₁ a⟩ = G y.1 at h
      by_cases m : y.1 ∈ range cR.old₁
      · obtain ⟨b, hb⟩ := m
        obtain ⟨hb₁, hb₂, -, e⟩ := onA b (hb.symm ▸ y.2)
        rw [← hb, e] at h
        have h' := congrArg Subtype.val
          (c.old₁_isSmoothOpenEmbedding.isOpenEmbedding.injective h)
        obtain ⟨z, hz, hza, hzb⟩ := (cP.old_eq_old_flip a ⟨b.1, hb₁⟩).1 h'
        refine ⟨z, hz, hza, ?_⟩
        rw [← hb]
        exact congrArg cR.old₁ (Subtype.ext hzb)
      rcases split y with ⟨b, hb⟩ | ⟨v, hv⟩
      · exact absurd ⟨b, hb⟩ m
      obtain ⟨hv₁, -, e⟩ := onB v (hv.symm ▸ y.2)
      rw [← hv, e] at h
      obtain ⟨z, -, hza, -⟩ := (c.old_eq_old_flip _ _).1 h
      obtain ⟨w, -, -, hwb⟩ := (cP.old_eq_old_flip a ⟨cR.disc₁ z, mR z⟩).1
        ((congrFun c₁ z).symm.trans hza).symm
      exact absurd hwb (apart _ _)
    · rintro ⟨z, hz, hza, hzy⟩
      have hyb : cR.old₁ ⟨cP.disc₂ (ballFlip z), mP _⟩ ∈
          puncture R (cR.old₁ ⟨cP.disc₂ (ballCenter n), mP _⟩) := hzy.symm ▸ y.2
      obtain ⟨hb₁, hb₂, -, e⟩ := onA _ hyb
      change c.old₁ ⟨cP.old₁ a, mT₁ a⟩ = G y.1
      rw [← hzy, e]
      refine congrArg c.old₁ (Subtype.ext ?_)
      exact (cP.old_eq_old_flip a ⟨cP.disc₂ (ballFlip z), hb₁⟩).2 ⟨z, hz, hza, rfl⟩
  refine ⟨{
    disc₁ := cP.disc₁
    disc₂ := fun z => cR.old₁ ⟨cP.disc₂ z, mP z⟩
    disc₁_isSmoothOpenEmbedding := h₁
    disc₂_isSmoothOpenEmbedding := se'
    old₁ := old₁
    old₂ := old₂
    old₁_isSmoothOpenEmbedding := s₁
    old₂_isSmoothOpenEmbedding := s₂
    covers := cover
    old_eq_old := fun a y => (rel a y).trans
      (exists_flip_iff_exists_sphere cP.disc₁ (fun z => cR.old₁ ⟨cP.disc₂ z, mP z⟩) a.1 y.1)
    old₁_preservesOrientation := or₁
    old₂_preservesOrientation := or₂ }⟩

end Novikov.HomotopySphere
