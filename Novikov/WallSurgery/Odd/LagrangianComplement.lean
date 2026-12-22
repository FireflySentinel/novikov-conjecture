module

public import Novikov.WallSurgery.Tori.PoincareDuality
public import Novikov.LefschetzDuality.Orientation
public import Novikov.SmoothCobordism.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.LefschetzDuality
open Novikov.SmoothCobordism (HandleSphere)

section Collared

variable {Y : Type*} [TopologicalSpace Y] {k : ℕ} {ι : Type}

def tubeRegion (g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), Y))
    (S : Set (EuclideanSpace ℝ (Fin (k + 1)))) : Set Y :=
  ⋃ i, g i '' (univ ×ˢ S)

def tubeExterior (g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), Y)) : Set Y :=
  (tubeRegion g (ball 0 1))ᶜ

def exteriorBoundary (D : Set Y)
    (g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), Y)) :
    Set (tubeExterior g) :=
  Subtype.val ⁻¹' (D ∪ tubeRegion g (sphere 0 1))

variable (g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), Y))

theorem isOpen_tubeRegion (hg : ∀ i, IsOpenEmbedding (g i))
    {S : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hS : IsOpen S) : IsOpen (tubeRegion g S) :=
  isOpen_iUnion fun i => (hg i).isOpenMap _ (isOpen_univ.prod hS)

theorem isCompact_tubeRegion [Finite ι] {S : Set (EuclideanSpace ℝ (Fin (k + 1)))}
    (hS : IsCompact S) : IsCompact (tubeRegion g S) :=
  isCompact_iUnion fun i => (isCompact_univ.prod hS).image (g i).continuous

theorem mem_tubeRegion_apply (hg : ∀ i, Injective (g i))
    (hd : Pairwise (Disjoint on fun i => range (g i)))
    {S : Set (EuclideanSpace ℝ (Fin (k + 1)))} (i : ι)
    (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :
    g i p ∈ tubeRegion g S ↔ p.2 ∈ S := by
  constructor
  · intro h
    obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 h
    have hij : j = i := by
      by_contra hne
      exact (hd hne).le_bot ⟨mem_range_self q, ⟨p, e.symm⟩⟩
    subst hij
    rw [← hg j e]
    exact hq.2
  · exact fun h => mem_iUnion.2 ⟨i, p, ⟨mem_univ _, h⟩, rfl⟩

def torusPoint (b : Σ _ : ι, HandleSphere (k + 1) × HandleSphere (k + 1)) : Y :=
  g b.1 (b.2.1, b.2.2.1)

theorem notMem_exteriorBoundary_iff (D : Set Y) (x : tubeExterior g) :
    x ∉ exteriorBoundary D g ↔ x.1 ∉ D ∧ x.1 ∉ tubeRegion g (closedBall 0 1) := by
    rw [← not_or]
    refine not_congr (or_congr_right ?_)
    constructor
    · intro h
      obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, q, ⟨hq.1, sphere_subset_closedBall hq.2⟩, e⟩
    · intro h
      obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨i, q, ⟨hq.1, mem_sphere_zero_iff_norm.2 ?_⟩, e⟩
      refine le_antisymm (mem_closedBall_zero_iff.1 hq.2) (le_of_not_gt fun hlt => x.2 ?_)
      exact mem_iUnion.2 ⟨i, q, ⟨hq.1, mem_ball_zero_iff.2 hlt⟩, e⟩

theorem isCollaredManifold_exteriorBoundary [T2Space Y] [CompactSpace Y] [Finite ι] {D : Set Y}
    (hY : IsCollaredManifold (2 * k) D) (hg : ∀ i, IsOpenEmbedding (g i))
    (hd : Pairwise (Disjoint on fun i => range (g i))) (hD : ∀ i, Disjoint (range (g i)) D) :
    IsCollaredManifold (2 * k) (exteriorBoundary D g) := by
  have hinj : ∀ i, Injective (g i) := fun i => (hg i).injective
  have hDc : IsClosed D := hY.exists_collar.2
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc.isCompact
  have hDreg : ∀ (S : Set (EuclideanSpace ℝ (Fin (k + 1)))) (x : Y), x ∈ D →
      x ∉ tubeRegion g S := by
    intro S x hx h
    obtain ⟨i, q, -, e⟩ := mem_iUnion.1 h
    exact (hD i).le_bot ⟨⟨q, e⟩, hx⟩
  have hext : IsClosed (tubeExterior g) :=
    (isOpen_tubeRegion g hg isOpen_ball).isClosed_compl
  have : CompactSpace (tubeExterior g) := isCompact_iff_compactSpace.1 hext.isCompact
  have hsph : ∀ b : HandleSphere (k + 1), ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 :=
    fun b => mem_sphere_zero_iff_norm.1 b.2
  obtain ⟨cD, hcD, hcD0, hcDo⟩ := hY.collar
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (a : D) (s : unitInterval),
      (s : ℝ) ≤ δ → cD (a, s) ∉ tubeRegion g (closedBall 0 2) := by
    set S := cD ⁻¹' tubeRegion g (closedBall 0 2) with hS
    have hSc : IsCompact S :=
      ((isCompact_tubeRegion g (isCompact_closedBall _ _)).isClosed.preimage
        hcD.continuous).isCompact
    rcases S.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, le_rfl, fun a s _ hm => ?_⟩
      have : (a, s) ∈ S := hm
      rw [h] at this
      exact this.elim
    · obtain ⟨p, hp, hmin⟩ := hSc.exists_isMinOn h
        (f := fun p : D × unitInterval => (p.2 : ℝ))
        (continuous_subtype_val.comp continuous_snd).continuousOn
      have hp0 : (0 : ℝ) < p.2 := by
        refine lt_of_le_of_ne p.2.2.1 fun h0 => ?_
        have e : p.2 = 0 := Subtype.ext h0.symm
        have hm : cD p ∈ tubeRegion g (closedBall 0 2) := hp
        rw [show p = (p.1, 0) from Prod.ext rfl e, hcD0] at hm
        exact hDreg _ _ p.1.2 hm
      have hp1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
      refine ⟨(p.2 : ℝ) / 2, by linarith, by linarith, fun a s hs hm => ?_⟩
      have h1 : (p.2 : ℝ) ≤ s := hmin (show (a, s) ∈ S from hm)
      linarith
  let scale : unitInterval → unitInterval := fun s =>
    ⟨δ * s, mul_nonneg hδ0.le s.2.1, (mul_le_of_le_one_right hδ0.le s.2.2).trans hδ1⟩
  have hscale : Continuous scale :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hscale_le : ∀ s : unitInterval, (scale s : ℝ) ≤ δ := fun s =>
    mul_le_of_le_one_right hδ0.le s.2.2
  have hnorm : ∀ (s : unitInterval) (b : HandleSphere (k + 1)),
      ‖(1 + (s : ℝ)) • (b : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 + s := by
    intro s b
    have := s.2.1
    rw [norm_smul, hsph, mul_one, Real.norm_of_nonneg (by linarith)]
  have htorus : ∀ (i : ι) (a b : HandleSphere (k + 1)),
      g i (a, b.1) ∈ tubeExterior g := by
    intro i a b h
    have h' := (mem_tubeRegion_apply g hinj hd i (a, b.1)).1 h
    exact (mem_ball_zero_iff.1 h').ne (hsph b)
  set A := exteriorBoundary D g with hAdef
  let B := D ⊕ Σ _ : ι, HandleSphere (k + 1) × HandleSphere (k + 1)
  let eF : B → A := Sum.elim
    (fun a => ⟨⟨a.1, hDreg _ _ a.2⟩, Or.inl a.2⟩)
    (fun b => ⟨⟨torusPoint g b, htorus b.1 b.2.1 b.2.2⟩, Or.inr
      ((mem_tubeRegion_apply g hinj hd b.1 (b.2.1, b.2.2.1)).2 b.2.2.2)⟩)
  have heF : Continuous eF := by
    refine continuous_sum_dom.2 ⟨?_, ?_⟩
    · exact (continuous_subtype_val.subtype_mk _).subtype_mk _
    · refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_sigma fun i => ?_) _) _
      exact (g i).continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hTD : ∀ (i : ι) p, g i p ∉ D := fun i p h => (hD i).le_bot ⟨mem_range_self p, h⟩
  have heFb : Bijective eF := by
    constructor
    · rintro (a | ⟨i, a, b⟩) (a' | ⟨i', a', b'⟩) h
      · have e : a.1 = a'.1 := congrArg (fun x : A => x.1.1) h
        exact congrArg Sum.inl (Subtype.ext e)
      · have e : a.1 = g i' (a', b'.1) := congrArg (fun x : A => x.1.1) h
        exact (hTD i' _ (e ▸ a.2)).elim
      · have e : g i (a, b.1) = a'.1 := congrArg (fun x : A => x.1.1) h
        exact (hTD i _ (e ▸ a'.2)).elim
      · have e : g i (a, b.1) = g i' (a', b'.1) := congrArg (fun x : A => x.1.1) h
        have hii : i = i' := by
          by_contra hne
          exact (hd hne).le_bot ⟨mem_range_self _, ⟨_, e.symm⟩⟩
        subst hii
        have e' := hinj i e
        obtain rfl : a = a' := congrArg Prod.fst e'
        obtain rfl : b = b' := Subtype.ext (congrArg Prod.snd e')
        rfl
    · rintro ⟨x, hx | hx⟩
      · exact ⟨Sum.inl ⟨x.1, hx⟩, rfl⟩
      · obtain ⟨i, ⟨a, v⟩, ⟨-, hv⟩, e⟩ := mem_iUnion.1 hx
        exact ⟨Sum.inr ⟨i, a, ⟨v, hv⟩⟩, Subtype.ext (Subtype.ext e)⟩
  let e : B ≃ₜ A := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective eF heFb) heF
  let cB : B × unitInterval → tubeExterior g := fun p =>
    Sum.elim (fun a : D => (⟨cD (a, scale p.2), fun h => hδ a _ (hscale_le _)
        (by
          obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
          exact mem_iUnion.2 ⟨i, q, ⟨hq.1, ball_subset_closedBall
            (ball_subset_ball (by norm_num) hq.2)⟩, e⟩)⟩ : tubeExterior g))
      (fun b => ⟨g b.1 (b.2.1, (1 + (p.2 : ℝ)) • b.2.2.1), fun h => by
        have h' := mem_ball_zero_iff.1 ((mem_tubeRegion_apply g hinj hd b.1 _).1 h)
        rw [hnorm] at h'
        linarith [p.2.2.1]⟩) p.1
  have hcBc : Continuous cB := by
    have h : Continuous fun q : (D × unitInterval) ⊕
        ((Σ _ : ι, HandleSphere (k + 1) × HandleSphere (k + 1)) × unitInterval) =>
        cB (Sum.elim (fun a => (Sum.inl a.1, a.2)) (fun b => (Sum.inr b.1, b.2)) q) := by
      refine continuous_sum_dom.2 ⟨?_, ?_⟩
      · exact (hcD.continuous.comp
          (continuous_fst.prodMk (hscale.comp continuous_snd))).subtype_mk _
      · refine Continuous.subtype_mk ?_ _
        have hs : Continuous fun q : (Σ _ : ι, HandleSphere (k + 1) × HandleSphere (k + 1)) ×
            unitInterval => g q.1.1 (q.1.2.1, (1 + (q.2 : ℝ)) • q.1.2.2.1) := by
          have h2 : Continuous fun q : Σ _ : ι,
              (HandleSphere (k + 1) × HandleSphere (k + 1)) × unitInterval =>
              g q.1 (q.2.1.1, (1 + (q.2.2 : ℝ)) • q.2.1.2.1) := by
            refine continuous_sigma fun i => (g i).continuous.comp ?_
            exact (continuous_fst.comp continuous_fst).prodMk
              ((continuous_const.add (continuous_subtype_val.comp continuous_snd)).smul
                (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
          exact h2.comp (Homeomorph.sigmaProdDistrib
            (X := fun _ : ι => HandleSphere (k + 1) × HandleSphere (k + 1))
            (Y := unitInterval)).continuous
        exact hs
    have hcomp := h.comp (Homeomorph.sumProdDistrib (X := D)
      (Y := Σ _ : ι, HandleSphere (k + 1) × HandleSphere (k + 1)) (Z := unitInterval)).continuous
    refine hcomp.congr ?_
    rintro ⟨a | b, s⟩ <;> rfl
  have hcBD : ∀ (a : D) (s : unitInterval), (cB (Sum.inl a, s)).1 = cD (a, scale s) :=
    fun _ _ => rfl
  have hcBT : ∀ (b : Σ _ : ι, HandleSphere (k + 1) × HandleSphere (k + 1)) (s : unitInterval),
      (cB (Sum.inr b, s)).1 = g b.1 (b.2.1, (1 + (s : ℝ)) • b.2.2.1) := fun _ _ => rfl
  have hcross : ∀ (a : D) (s : unitInterval)
      (b : Σ _ : ι, HandleSphere (k + 1) × HandleSphere (k + 1)) (t : unitInterval),
      cD (a, scale s) ≠ g b.1 (b.2.1, (1 + (t : ℝ)) • b.2.2.1) := by
    intro a s b t h
    refine hδ a _ (hscale_le s) (h ▸ (mem_tubeRegion_apply g hinj hd b.1 _).2 ?_)
    rw [mem_closedBall_zero_iff, hnorm]
    linarith [t.2.2]
  have hcBi : Injective cB := by
    rintro ⟨a | b, s⟩ ⟨a' | b', s'⟩ h
    · have e1 : cD (a, scale s) = cD (a', scale s') := congrArg Subtype.val h
      have e2 := hcD.injective e1
      have e3 : δ * (s : ℝ) = δ * s' := congrArg (fun p : D × unitInterval => (p.2 : ℝ)) e2
      obtain rfl : a = a' := congrArg Prod.fst e2
      obtain rfl : s = s' := Subtype.ext (mul_left_cancel₀ hδ0.ne' e3)
      rfl
    · exact (hcross a s b' s' (congrArg Subtype.val h)).elim
    · exact (hcross a' s' b s (congrArg Subtype.val h).symm).elim
    · have e1 : g b.1 (b.2.1, (1 + (s : ℝ)) • b.2.2.1) =
          g b'.1 (b'.2.1, (1 + (s' : ℝ)) • b'.2.2.1) := congrArg Subtype.val h
      obtain ⟨i, a, u⟩ := b
      obtain ⟨i', a', u'⟩ := b'
      have hii : i = i' := by
        by_contra hne
        exact (hd hne).le_bot ⟨mem_range_self _, ⟨_, e1.symm⟩⟩
      subst hii
      have e2 := hinj i e1
      obtain rfl : a = a' := congrArg Prod.fst e2
      have e3 : (1 + (s : ℝ)) • u.1 = (1 + (s' : ℝ)) • u'.1 := congrArg Prod.snd e2
      have e4 := congrArg norm e3
      rw [hnorm, hnorm] at e4
      obtain rfl : s = s' := Subtype.ext (by linarith)
      have hs0 : (1 + (s : ℝ)) ≠ 0 := by
        have := s.2.1
        positivity
      obtain rfl : u = u' := Subtype.ext (smul_right_injective _ hs0 e3)
      rfl
  have : CompactSpace B := inferInstanceAs
    (CompactSpace (D ⊕ Σ _ : ι, HandleSphere (k + 1) × HandleSphere (k + 1)))
  have hcB : IsClosedEmbedding cB := hcBc.isClosedEmbedding hcBi
  let c : A × unitInterval → tubeExterior g := cB ∘ Prod.map e.symm id
  have hc : IsClosedEmbedding c :=
    hcB.comp (e.symm.prodCongr (Homeomorph.refl unitInterval)).isClosedEmbedding
  have hc0 : ∀ a : A, c (a, 0) = a := by
    intro a
    obtain ⟨b, rfl⟩ := e.surjective a
    change cB (e.symm (e b), 0) = (eF b).1
    rw [e.symm_apply_apply]
    rcases b with a | b
    · refine Subtype.ext ?_
      have h0 : scale 0 = 0 := Subtype.ext (mul_zero δ)
      change cD (a, scale 0) = a.1
      rw [h0, hcD0]
    · refine Subtype.ext ?_
      change g b.1 (b.2.1, (1 + ((0 : unitInterval) : ℝ)) • b.2.2.1) = g b.1 (b.2.1, b.2.2.1)
      rw [Set.Icc.coe_zero, add_zero, one_smul]
  have hcimg : c '' {p | (p.2 : ℝ) < 1} = cB '' {p | (p.2 : ℝ) < 1} := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(e.symm p.1, p.2), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(e p.1, p.2), hp, ?_⟩
      change cB (e.symm (e p.1), p.2) = cB p
      rw [e.symm_apply_apply]
  have hco : IsOpen (c '' {p | (p.2 : ℝ) < 1}) := by
    set O : Set Y := cD '' {p | (p.2 : ℝ) < δ} ∪ tubeRegion g (ball 0 2) with hO
    have hOo : IsOpen O := by
      refine IsOpen.union ?_ (isOpen_tubeRegion g hg isOpen_ball)
      have e1 : cD '' {p | (p.2 : ℝ) < δ} =
          cD '' {p | (p.2 : ℝ) < 1} ∩ (cD '' {p | δ ≤ (p.2 : ℝ)})ᶜ := by
        ext y
        constructor
        · rintro ⟨p, hp, rfl⟩
          have hp' : (p.2 : ℝ) < δ := hp
          refine ⟨⟨p, show (p.2 : ℝ) < 1 by linarith, rfl⟩, fun ⟨q, hq, e⟩ => ?_⟩
          rw [hcD.injective e] at hq
          exact absurd hp' (not_lt.2 hq)
        · rintro ⟨⟨p, -, rfl⟩, h⟩
          exact ⟨p, show (p.2 : ℝ) < δ from lt_of_not_ge fun hp => h ⟨p, hp, rfl⟩, rfl⟩
      rw [e1]
      refine hcDo.inter (hcD.isClosedMap _ ?_).isOpen_compl
      exact isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
    have e2 : c '' {p | (p.2 : ℝ) < 1} = Subtype.val ⁻¹' O := by
      rw [hcimg]
      ext y
      constructor
      · rintro ⟨⟨a | b, s⟩, hs, rfl⟩
        · refine Or.inl ⟨(a, scale s), ?_, rfl⟩
          change δ * (s : ℝ) < δ
          exact mul_lt_of_lt_one_right hδ0 hs
        · refine Or.inr ((mem_tubeRegion_apply g hinj hd b.1 _).2 ?_)
          rw [mem_ball_zero_iff, hnorm]
          have : (s : ℝ) < 1 := hs
          linarith
      · rintro (⟨⟨a, t⟩, ht, h⟩ | h)
        · have ht' : (t : ℝ) < δ := ht
          have hs1 : (t : ℝ) / δ < 1 := (div_lt_one hδ0).2 ht'
          refine ⟨(Sum.inl a, ⟨t / δ, div_nonneg t.2.1 hδ0.le, hs1.le⟩), hs1,
            Subtype.ext ?_⟩
          have e3 : scale ⟨t / δ, div_nonneg t.2.1 hδ0.le, hs1.le⟩ = t :=
            Subtype.ext (mul_div_cancel₀ _ hδ0.ne')
          rw [hcBD, e3, h]
        · obtain ⟨i, ⟨a, v⟩, ⟨-, hv⟩, h⟩ := mem_iUnion.1 h
          have hv2 : ‖v‖ < 2 := mem_ball_zero_iff.1 hv
          have hv1 : 1 ≤ ‖v‖ := by
            refine le_of_not_gt fun hlt => y.2 (h ▸ ?_)
            exact (mem_tubeRegion_apply g hinj hd i _).2 (mem_ball_zero_iff.2 hlt)
          have hv0 : ‖v‖ ≠ 0 := (lt_of_lt_of_le one_pos hv1).ne'
          have hu : ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0]
          have hs1 : ‖v‖ - 1 < 1 := by linarith
          refine ⟨(Sum.inr ⟨i, a, ⟨_, hu⟩⟩, ⟨‖v‖ - 1, by linarith, hs1.le⟩), hs1,
            Subtype.ext ?_⟩
          rw [hcBT, ← h]
          change g i (a, (1 + (‖v‖ - 1)) • ‖v‖⁻¹ • v) = g i (a, v)
          rw [add_sub_cancel, smul_inv_smul₀ hv0]
    rw [e2]
    exact hOo.preimage continuous_subtype_val
  obtain ⟨csD⟩ := hY.boundaryCharts
  obtain ⟨csI⟩ := hY.interiorCharts
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let L : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) ≃L[ℝ] (Fin (2 * k) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun, two_mul])
  have csA : Nonempty (ChartedSpace (Fin (2 * k) → ℝ) A) := by
    let T := Σ _ : ι, HandleSphere (k + 1) × HandleSphere (k + 1)
    have hl : IsOpenEmbedding (Sum.inl : D → B) := IsOpenEmbedding.inl
    have hr : ∀ i : ι, IsOpenEmbedding
        (fun p : HandleSphere (k + 1) × HandleSphere (k + 1) => (Sum.inr ⟨i, p⟩ : B)) :=
      fun i => IsOpenEmbedding.inr.comp (IsOpenEmbedding.sigmaMk (i := i))
    let E₁ : D → OpenPartialHomeomorph B (Fin (2 * k) → ℝ) := fun a =>
      have : Nonempty D := ⟨a⟩
      (hl.toOpenPartialHomeomorph _).symm.trans (chartAt (Fin (2 * k) → ℝ) a)
    let E₂ : T → OpenPartialHomeomorph B (Fin (2 * k) → ℝ) := fun b =>
      have : Nonempty (HandleSphere (k + 1) × HandleSphere (k + 1)) := ⟨b.2⟩
      ((hr b.1).toOpenPartialHomeomorph _).symm.trans
        (((chartAt (EuclideanSpace ℝ (Fin k)) b.2.1).prod
          (chartAt (EuclideanSpace ℝ (Fin k)) b.2.2)).transHomeomorph L.toHomeomorph)
    refine Novikov.WallSurgery.Tori.nonempty_chartedSpace_of_cover
      (fun q : D ⊕ T => e.toOpenPartialHomeomorph.symm.trans (Sum.elim E₁ E₂ q)) fun x => ?_
    obtain ⟨b, rfl⟩ := e.surjective x
    have key : ∀ q, b ∈ (Sum.elim E₁ E₂ q).source →
        e b ∈ (e.toOpenPartialHomeomorph.symm.trans (Sum.elim E₁ E₂ q)).source := by
      intro q hq
      refine ⟨mem_univ _, ?_⟩
      change e.symm (e b) ∈ (Sum.elim E₁ E₂ q).source
      rwa [e.symm_apply_apply]
    rcases b with a | b
    · refine ⟨Sum.inl a, key _ ?_⟩
      have : Nonempty D := ⟨a⟩
      refine ⟨⟨a, mem_univ _, rfl⟩, ?_⟩
      change (hl.toOpenPartialHomeomorph _).symm (Sum.inl a) ∈ (chartAt (Fin (2 * k) → ℝ) a).source
      rw [hl.toOpenPartialHomeomorph_left_inv]
      exact mem_chart_source _ a
    · refine ⟨Sum.inr b, key _ ?_⟩
      have : Nonempty (HandleSphere (k + 1) × HandleSphere (k + 1)) := ⟨b.2⟩
      refine ⟨⟨b.2, mem_univ _, rfl⟩, ?_⟩
      change ((hr b.1).toOpenPartialHomeomorph _).symm (Sum.inr ⟨b.1, b.2⟩) ∈
        (((chartAt (EuclideanSpace ℝ (Fin k)) b.2.1).prod
          (chartAt (EuclideanSpace ℝ (Fin k)) b.2.2)).transHomeomorph L.toHomeomorph).source
      rw [(hr b.1).toOpenPartialHomeomorph_left_inv]
      exact ⟨mem_chart_source _ b.2.1, mem_chart_source _ b.2.2⟩
  have hcl : ∀ x : tubeExterior g, x ∉ A ↔
      x.1 ∉ D ∧ x.1 ∉ tubeRegion g (closedBall 0 1) := notMem_exteriorBoundary_iff g D
  have hΩo : IsOpen (tubeRegion g (closedBall 0 1))ᶜ :=
    (isCompact_tubeRegion g (isCompact_closedBall _ _)).isClosed.isOpen_compl
  let Ω : Opens (Dᶜ : Set Y) :=
    ⟨Subtype.val ⁻¹' (tubeRegion g (closedBall 0 1))ᶜ, hΩo.preimage continuous_subtype_val⟩
  let H : (Aᶜ : Set (tubeExterior g)) ≃ₜ Ω :=
    { toFun := fun x => ⟨⟨x.1.1, ((hcl x.1).1 x.2).1⟩, ((hcl x.1).1 x.2).2⟩
      invFun := fun y => ⟨⟨y.1.1, fun h => y.2 (by
          obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
          exact mem_iUnion.2 ⟨i, q, ⟨hq.1, ball_subset_closedBall hq.2⟩, e⟩)⟩,
        (hcl _).2 ⟨y.1.2, y.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _ }
  let : ChartedSpace Ω (Aᶜ : Set (tubeExterior g)) :=
    H.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let : ChartedSpace (Fin (2 * k + 1) → ℝ) (Aᶜ : Set (tubeExterior g)) :=
    ChartedSpace.comp (Fin (2 * k + 1) → ℝ) Ω (Aᶜ : Set (tubeExterior g))
  have hcol : IsCollaredManifold (2 * k) A := ⟨⟨c, hc, hc0, hco⟩, ⟨inferInstance⟩, csA⟩
  exact hcol

end Collared

section Fundamental

variable {Y : Type} [TopologicalSpace Y] {k : ℕ} {ι : Type}
  (g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), Y))

theorem exists_tubeExterior [T2Space Y] [CompactSpace Y] [Finite ι] {D : Set Y}
    (hY : IsCollaredManifold (2 * k) D) {zY : Chains ℤ Y (2 * k + 1)}
    (hz : IsFundamentalChain D (2 * k) zY) (hg : ∀ i, IsOpenEmbedding (g i))
    (hd : Pairwise (Disjoint on fun i => range (g i))) (hD : ∀ i, Disjoint (range (g i)) D) :
    IsCollaredManifold (2 * k) (exteriorBoundary D g) ∧
      ∃ z₀ : Chains ℤ (tubeExterior g) (2 * k + 1),
        IsFundamentalChain (exteriorBoundary D g) (2 * k) z₀ ∧
          ∀ x : tubeExterior g, x ∉ exteriorBoundary D g →
            push ℤ (inclusion (tubeExterior g)) (2 * k + 1) z₀ - zY ∈
              LinearMap.range (boundary ℤ (2 * k + 1)) ⊔
                supportedIn ℤ ({x.1}ᶜ : Set Y) (2 * k + 1) := by
  have hcol := isCollaredManifold_exteriorBoundary g hY hg hd hD
  refine ⟨hcol, ?_⟩
  have hinj : ∀ i, Injective (g i) := fun i => (hg i).injective
  have hDc : IsClosed D := hY.exists_collar.2
  set A := exteriorBoundary D g with hAdef
  obtain ⟨c, hc, hc0, hco⟩ := hcol.collar
  have hcl : ∀ x : tubeExterior g, x ∉ A ↔
      x.1 ∉ D ∧ x.1 ∉ tubeRegion g (closedBall 0 1) := notMem_exteriorBoundary_iff g D
  have hA : IsClosed A := hcol.exists_collar.2
  let j : C((Aᶜ : Set (tubeExterior g)), Y) :=
    ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩
  have hjr : range j = (D ∪ tubeRegion g (closedBall 0 1))ᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have h := (hcl x.1).1 x.2
      exact fun h' => h'.elim h.1 h.2
    · intro hy
      have h1 : y ∈ tubeExterior g := fun h => hy (Or.inr (by
        obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨i, q, ⟨hq.1, ball_subset_closedBall hq.2⟩, e⟩))
      exact ⟨⟨⟨y, h1⟩, (hcl _).2 ⟨fun h => hy (Or.inl h), fun h => hy (Or.inr h)⟩⟩, rfl⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    rw [hjr]
    exact (hDc.union
      (isCompact_tubeRegion g (isCompact_closedBall _ _)).isClosed).isOpen_compl
  have hjD : ∀ x, j x ∉ D := fun x => ((hcl x.1).1 x.2).1
  have hbdV : ∀ V : Set Y, D ⊆ V → boundary ℤ (2 * k) zY ∈ supportedIn ℤ V (2 * k) := fun V hV =>
    supportedComplex_mono hV _ hz.boundary_mem
  have hcyc : ∀ (V : Set Y), D ⊆ V →
      (supportedComplex ℤ V).projection.f (2 * k + 1) zY ∈
        (Relative.complex ℤ V).cycles (2 * k + 1) := fun V hV =>
    (Subcomplex.projection_mem_cycles _).2 (hbdV V hV)
  have hexc : ∀ (C : Set (Aᶜ : Set (tubeExterior g))), IsCompact C →
      ∃ h : MapsTo j Cᶜ (j '' C)ᶜ, Bijective (mapClass (d := 2 * k + 1) j h) := by
    intro C hC
    have hpre : Cᶜ = j ⁻¹' (j '' C)ᶜ := by
      rw [preimage_compl, preimage_image_eq _ hj.injective]
    have h : MapsTo j Cᶜ (j '' C)ᶜ := fun x hx => by
      rw [hpre] at hx
      exact hx
    refine ⟨h, mapClass_bijective_of_openEmbedding j hj
      (hC.image j.continuous).isClosed.isOpen_compl hpre h ?_⟩
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ j '' C
    · exact Or.inl (image_subset_range _ _ hy)
    · exact Or.inr hy
  have hDC : ∀ (C : Set (Aᶜ : Set (tubeExterior g))), D ⊆ (j '' C)ᶜ := by
    rintro C y hy ⟨x, -, rfl⟩
    exact hjD x hy
  have hpt : ∀ x : (Aᶜ : Set (tubeExterior g)), MapsTo j {x}ᶜ {j x}ᶜ :=
    fun x y hy h => hy (hj.injective h)
  have hDx : ∀ x : (Aᶜ : Set (tubeExterior g)), D ⊆ ({j x}ᶜ : Set Y) :=
    fun x y hy h => hjD x (mem_singleton_iff.1 h ▸ hy)
  have hbij : ∀ x : (Aᶜ : Set (tubeExterior g)),
      Bijective (mapClass (d := 2 * k + 1) j (hpt x)) := by
    intro x
    refine mapClass_bijective_of_openEmbedding j hj isOpen_compl_singleton ?_ (hpt x) ?_
    · ext y
      exact ⟨fun hy h => hy (hj.injective h), fun hy h => hy (congrArg j h)⟩
    · refine eq_univ_of_forall fun y => ?_
      by_cases hy : y = j x
      · exact Or.inl ⟨x, hy.symm⟩
      · exact Or.inr hy
  let E := fun x => LinearEquiv.ofBijective _ (hbij x)
  let cls := fun (V : Set Y) (hV : D ⊆ V) =>
    (Relative.complex ℤ V).cycleClass _ (hcyc V hV)
  let o : ∀ x : (Aᶜ : Set (tubeExterior g)),
      Relative.Homology ℤ ({x}ᶜ : Set (Aᶜ : Set (tubeExterior g))) (2 * k + 1) :=
    fun x => (E x).symm (cls _ (hDx x))
  have ho : ∀ x, mapClass j (hpt x) (o x) = cls _ (hDx x) := fun x => (E x).apply_symm_apply _
  have hcompat : CompatibleLocalClasses (2 * k + 1) o := by
    intro x
    refine ⟨univ, Filter.univ_mem, fun C _ hC => ?_⟩
    obtain ⟨h, hb⟩ := hexc C hC
    obtain ⟨b, hbe⟩ := hb.2 (cls _ (hDC C))
    refine ⟨b, fun y hy => (hbij y).1 ?_⟩
    have h1 : Cᶜ ⊆ ({y}ᶜ : Set (Aᶜ : Set (tubeExterior g))) :=
      compl_subset_compl.2 (singleton_subset_iff.2 hy)
    have h2 : (j '' C)ᶜ ⊆ ({j y}ᶜ : Set Y) :=
      compl_subset_compl.2 (singleton_subset_iff.2 (mem_image_of_mem j hy))
    change mapClass j (hpt y) (restrictClass h1 b) = mapClass j (hpt y) (o y)
    rw [ho]
    have h3 : mapClass j (hpt y) (restrictClass h1 b) = restrictClass h2 (mapClass j h b) := by
      refine (mapClass_comp (ContinuousMap.id _) j _ _ b).trans (Eq.trans ?_
        (mapClass_comp j (ContinuousMap.id Y) h h2 b).symm)
      exact mapClass_congr (ContinuousMap.ext fun _ => rfl) _ _ b
    rw [h3, hbe]
    obtain ⟨_, h4⟩ := relCycle_restrict h2 zY (hcyc _ (hDC C))
    exact h4.symm
  have hgen : ∀ x : (Aᶜ : Set (tubeExterior g)),
      ∃ e : Relative.Homology ℤ ({x}ᶜ : Set (Aᶜ : Set (tubeExterior g))) (2 * k + 1) ≃ₗ[ℤ] ℤ,
        e (o x) = 1 := by
    intro x
    obtain ⟨h, f, hf⟩ := hz.isLocalGenerator (j x) (hjD x)
    refine ⟨(E x).trans f, ?_⟩
    change f (E x ((E x).symm (cls _ (hDx x)))) = 1
    rw [(E x).apply_symm_apply]
    exact hf
  have : CompactSpace (tubeExterior g) := isCompact_iff_compactSpace.1
    (isOpen_tubeRegion g hg isOpen_ball).isClosed_compl.isCompact
  obtain ⟨_⟩ : Nonempty (ChartedSpace (Fin (2 * k + 1) → ℝ) (Aᶜ : Set (tubeExterior g))) :=
    hcol.interiorCharts
  let K : ManifoldCollar (TopCat.of (tubeExterior g)) A :=
    { carrier := range c
      closed_carrier := hc.isClosed_range
      chart := hc.isEmbedding.toHomeomorph
      zero_apply := hc0
      open_initial := hco }
  obtain ⟨Dc, hDc'⟩ := K.exists_collaredFundamentalCycle_of_compatible hA (2 * k) o hcompat hgen
  refine ⟨Dc.chain, ⟨?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · have h : boundary ℤ (2 * k) Dc.chain = push ℤ (inclusion A) (2 * k) Dc.edge := Dc.edge_eq
    rw [h]
    exact push_inclusion_mem ℤ A Dc.edge
  · exact ⟨(supportedComplex ℤ ({x}ᶜ : Set (tubeExterior g))).projection_mem_cycles.mpr
      (ManifoldCollar.integralRelativeChainClass_cycle (W := TopCat.of (tubeExterior g))
        Dc.chain Dc.edge Dc.edge_eq x hx), Dc.localOrientation x hx⟩
  · set x' : (Aᶜ : Set (tubeExterior g)) := ⟨x, hx⟩ with hx'
    have hmem : (supportedComplex ℤ ({x}ᶜ : Set (tubeExterior g))).projection.f (2 * k + 1)
        Dc.chain ∈ (Relative.complex ℤ ({x}ᶜ : Set (tubeExterior g))).cycles (2 * k + 1) :=
      (Subcomplex.projection_mem_cycles _).2
        (ManifoldCollar.integralRelativeChainClass_cycle (W := TopCat.of (tubeExterior g))
          Dc.chain Dc.edge Dc.edge_eq x hx)
    have hv : MapsTo (inclusion (tubeExterior g)) ({x}ᶜ : Set (tubeExterior g)) {j x'}ᶜ :=
      fun y hy h => hy (Subtype.ext h)
    have hi : MapsTo (inclusion (Aᶜ : Set (tubeExterior g))) {x'}ᶜ ({x}ᶜ : Set (tubeExterior g)) :=
      fun y hy h => hy (Subtype.ext h)
    obtain ⟨h1, h2⟩ := relCycle_map (inclusion (tubeExterior g)) hv Dc.chain hmem
    have h3 : (Relative.complex ℤ ({x}ᶜ : Set (tubeExterior g))).cycleClass _ hmem =
        mapClass (inclusion (Aᶜ : Set (tubeExterior g))) hi (o x') := hDc' x hx
    have h4 : (Relative.complex ℤ ({j x'}ᶜ : Set Y)).cycleClass _ h1 = cls _ (hDx x') := by
      rw [h2, h3, ← ho x']
      refine (mapClass_comp (inclusion (Aᶜ : Set (tubeExterior g)))
        (inclusion (tubeExterior g)) hi hv (o x')).trans ?_
      exact mapClass_congr (ContinuousMap.ext fun _ => rfl) _ _ _
    obtain ⟨q, hq⟩ := ((Relative.complex ℤ ({j x'}ᶜ : Set Y)).cycleClass_eq_iff h1
      (hcyc _ (hDx x'))).1 h4
    obtain ⟨w : Chains ℤ Y (2 * k + 1 + 1), rfl⟩ := Submodule.mkQ_surjective _ q
    set P := (supportedComplex ℤ ({j x'}ᶜ : Set Y)).projection
    set d := push ℤ (inclusion (tubeExterior g)) (2 * k + 1) Dc.chain - zY with hd'
    have h5 : P.f (2 * k + 1) (boundary ℤ (2 * k + 1) w) = P.f (2 * k + 1) d :=
      (P.comm (2 * k + 1) w).symm.trans (hq.trans (map_sub (P.f (2 * k + 1)) _ _).symm)
    refine Submodule.mem_sup.2 ⟨boundary ℤ (2 * k + 1) w, LinearMap.mem_range_self _ _,
      d - boundary ℤ (2 * k + 1) w, ?_, add_sub_cancel _ _⟩
    refine (supportedComplex ℤ ({j x'}ᶜ : Set Y)).projection_eq_zero_iff.1 ?_
    exact (map_sub (P.f (2 * k + 1)) _ _).trans (sub_eq_zero.2 h5.symm)

end Fundamental

end Novikov.WallSurgery.Odd
