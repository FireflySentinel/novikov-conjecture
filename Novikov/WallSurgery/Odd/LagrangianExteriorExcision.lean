module

public import Novikov.WallSurgery.Odd.LagrangianComplement
public import Novikov.LefschetzDuality.PairIso

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.LefschetzDuality
open Novikov.SmoothCobordism (HandleSphere)

universe u v

def exteriorProfile (r : ℝ) : ℝ := min (max r (3 * r - 1 / 2)) (max 1 (min (2 * r - 3) r))

theorem continuous_exteriorProfile : Continuous exteriorProfile := by
  unfold exteriorProfile
  fun_prop

theorem exteriorProfile_of_le {r : ℝ} (h : r ≤ 1 / 4) : exteriorProfile r = r := by
  unfold exteriorProfile
  rw [max_eq_left (by linarith : 3 * r - 1 / 2 ≤ r),
    min_eq_left (le_trans (by linarith) (le_max_left _ _))]

theorem exteriorProfile_le_one {r : ℝ} (h : r ≤ 2) : exteriorProfile r ≤ 1 := by
  refine le_trans (min_le_right _ _) (max_le le_rfl (le_trans (min_le_left _ _) (by linarith)))

theorem one_le_exteriorProfile {r : ℝ} (h : 1 / 2 ≤ r) : 1 ≤ exteriorProfile r :=
  le_min (le_trans (by linarith) (le_max_right _ _)) (le_max_left _ _)

theorem exteriorProfile_of_three_le {r : ℝ} (h : 3 ≤ r) : exteriorProfile r = r := by
  unfold exteriorProfile
  rw [min_eq_right (by linarith : r ≤ 2 * r - 3), max_eq_right (by linarith : (1 : ℝ) ≤ r),
    min_eq_right (le_max_left _ _)]

def exteriorScale (r : ℝ) : ℝ := exteriorProfile (max r (1 / 4)) / max r (1 / 4)

theorem continuous_exteriorScale : Continuous exteriorScale :=
  (continuous_exteriorProfile.comp (continuous_id.max continuous_const)).div
    (continuous_id.max continuous_const) fun _ =>
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (le_max_right _ _)).ne'

theorem exteriorScale_nonneg {r : ℝ} : 0 ≤ exteriorScale r := by
  have h : (1 / 4 : ℝ) ≤ max r (1 / 4) := le_max_right _ _
  refine div_nonneg ?_ (le_trans (by norm_num) h)
  refine le_min (le_trans (le_trans (by norm_num) h) (le_max_left _ _))
    (le_trans zero_le_one (le_max_left _ _))

theorem exteriorScale_mul (r : ℝ) : exteriorScale r * r = exteriorProfile r := by
  unfold exteriorScale
  rcases le_total r (1 / 4) with h | h
  · rw [max_eq_right h, exteriorProfile_of_le le_rfl, exteriorProfile_of_le h,
      div_self (by norm_num), one_mul]
  · rw [max_eq_left h, div_mul_cancel₀]
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) h).ne'

section Radial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def exteriorMove (t : unitInterval) (x : V) : V := ((1 - (t : ℝ)) + t * exteriorScale ‖x‖) • x

theorem continuous_exteriorMove : Continuous fun p : unitInterval × V => exteriorMove p.1 p.2 :=
  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_exteriorScale.comp (continuous_norm.comp continuous_snd)))).smul continuous_snd)

theorem exteriorMove_zero (x : V) : exteriorMove 0 x = x := by
  simp [exteriorMove]

theorem norm_exteriorMove (t : unitInterval) (x : V) :
    ‖exteriorMove t x‖ = (1 - (t : ℝ)) * ‖x‖ + t * exteriorProfile ‖x‖ := by
  have h0 : 0 ≤ (1 - (t : ℝ)) + t * exteriorScale ‖x‖ :=
    add_nonneg (sub_nonneg.2 t.2.2) (mul_nonneg t.2.1 exteriorScale_nonneg)
  rw [exteriorMove, norm_smul, Real.norm_of_nonneg h0, add_mul, mul_assoc,
    exteriorScale_mul ‖x‖]

theorem norm_exteriorMove_one (x : V) : ‖exteriorMove 1 x‖ = exteriorProfile ‖x‖ := by
  rw [norm_exteriorMove]
  simp

theorem exteriorMove_of_norm_eq_three (t : unitInterval) {x : V} (h : ‖x‖ = 3) :
    exteriorMove t x = x := by
  have h1 : exteriorScale ‖x‖ = 1 := by
    have h2 := exteriorScale_mul ‖x‖
    rw [exteriorProfile_of_three_le h.ge, h] at h2
    rw [h]
    linarith
  rw [exteriorMove, h1, mul_one, sub_add_cancel, one_smul]

theorem norm_exteriorMove_le {t : unitInterval} {x : V} {c : ℝ} (h : ‖x‖ ≤ c)
    (h' : exteriorProfile ‖x‖ ≤ c) : ‖exteriorMove t x‖ ≤ c := by
  rw [norm_exteriorMove]
  nlinarith [t.2.1, t.2.2]

theorem norm_exteriorMove_lt {t : unitInterval} {x : V} {c : ℝ} (h : ‖x‖ < c)
    (h' : exteriorProfile ‖x‖ < c) : ‖exteriorMove t x‖ < c := by
  rw [norm_exteriorMove]
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · rw [← h0]
    linarith
  · nlinarith [t.2.2]

theorem lt_norm_exteriorMove {t : unitInterval} {x : V} {c : ℝ} (h : c < ‖x‖)
    (h' : c < exteriorProfile ‖x‖) : c < ‖exteriorMove t x‖ := by
  rw [norm_exteriorMove]
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · rw [← h0]
    linarith
  · nlinarith [t.2.2]

theorem le_norm_exteriorMove {t : unitInterval} {x : V} {c : ℝ} (h : c ≤ ‖x‖)
    (h' : c ≤ exteriorProfile ‖x‖) : c ≤ ‖exteriorMove t x‖ := by
  rw [norm_exteriorMove]
  nlinarith [t.2.1, t.2.2]

end Radial

def exteriorExteriorCollarTime (t s : unitInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) * s + t * max 0 (2 * (s : ℝ) - 1),
    add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) s.2.1) (mul_nonneg t.2.1 (le_max_left _ _)), by
    have h : max (0 : ℝ) (2 * (s : ℝ) - 1) ≤ 1 := max_le zero_le_one (by linarith [s.2.2])
    nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩

theorem continuous_exteriorExteriorCollarTime : Continuous fun p : unitInterval × unitInterval =>
    exteriorExteriorCollarTime p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun p : unitInterval × unitInterval => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : unitInterval × unitInterval => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub h1).mul h2).add
    (h1.mul (continuous_const.max ((continuous_const.mul h2).sub continuous_const)))

theorem exteriorExteriorCollarTime_zero (s : unitInterval) : exteriorExteriorCollarTime 0 s = s := by
  refine Subtype.ext ?_
  simp [exteriorExteriorCollarTime]

theorem exteriorExteriorCollarTime_le (t s : unitInterval) : (exteriorExteriorCollarTime t s : ℝ) ≤ s := by
  have h : max (0 : ℝ) (2 * (s : ℝ) - 1) ≤ s := max_le s.2.1 (by linarith [s.2.2])
  change (1 - (t : ℝ)) * s + t * max 0 (2 * (s : ℝ) - 1) ≤ s
  nlinarith [t.2.1]

theorem exteriorExteriorCollarTime_one_end (t : unitInterval) : exteriorExteriorCollarTime t 1 = 1 := by
  refine Subtype.ext ?_
  change (1 - (t : ℝ)) * 1 + t * max 0 (2 * 1 - 1) = 1
  rw [show max (0 : ℝ) (2 * 1 - 1) = 1 by norm_num]
  ring

theorem exteriorExteriorCollarTime_zero_end (t : unitInterval) : exteriorExteriorCollarTime t 0 = 0 := by
  refine Subtype.ext (le_antisymm (exteriorExteriorCollarTime_le t 0) (exteriorExteriorCollarTime t 0).2.1)

theorem exteriorExteriorCollarTime_one_of_lt {s : unitInterval} (h : (s : ℝ) < 1 / 2) : exteriorExteriorCollarTime 1 s = 0 := by
  refine Subtype.ext ?_
  change (1 - (1 : ℝ)) * s + 1 * max 0 (2 * (s : ℝ) - 1) = 0
  rw [max_eq_left (by linarith)]
  ring

section Global

variable {Y : Type u} [TopologicalSpace Y] {k : ℕ} {ι : Type}
  (g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), Y))

theorem exists_disjoint_collar [T2Space Y] [CompactSpace Y] [Finite ι] {n : ℕ} {D : Set Y}
    (hY : IsCollaredManifold n D) (hD : ∀ i, Disjoint (range (g i)) D) :
    ∃ c : D × unitInterval → Y, IsClosedEmbedding c ∧ (∀ a : D, c (a, 0) = a) ∧
      IsOpen (c '' {p | (p.2 : ℝ) < 1}) ∧ IsOpen (c '' {p | (p.2 : ℝ) < 1 / 2}) ∧
        ∀ p, c p ∉ tubeRegion g (closedBall 0 3) := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hY.exists_collar.2.isCompact
  obtain ⟨c, hc, h0, ho⟩ := hY.collar
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (a : D) (s : unitInterval),
      (s : ℝ) ≤ δ → c (a, s) ∉ tubeRegion g (closedBall 0 3) := by
    have hDreg : ∀ x : D, c (x, 0) ∉ tubeRegion g (closedBall 0 3) := by
      intro x h
      obtain ⟨i, q, -, e⟩ := mem_iUnion.1 h
      rw [h0] at e
      exact (hD i).le_bot ⟨⟨q, e⟩, x.2⟩
    set S := c ⁻¹' tubeRegion g (closedBall 0 3) with hS
    have hSc : IsCompact S :=
      ((isCompact_tubeRegion g (isCompact_closedBall _ _)).isClosed.preimage
        hc.continuous).isCompact
    rcases S.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, le_rfl, fun a s _ hm => ?_⟩
      have : (a, s) ∈ S := hm
      rw [h] at this
      exact this.elim
    · obtain ⟨p, hp, hmin⟩ := hSc.exists_isMinOn h
        (f := fun p : D × unitInterval => (p.2 : ℝ))
        (continuous_subtype_val.comp continuous_snd).continuousOn
      have hp0 : (0 : ℝ) < p.2 := by
        refine lt_of_le_of_ne p.2.2.1 fun h1 => ?_
        have e : p.2 = 0 := Subtype.ext h1.symm
        have hm : c p ∈ tubeRegion g (closedBall 0 3) := hp
        rw [show p = (p.1, 0) from Prod.ext rfl e] at hm
        exact hDreg _ hm
      have hp1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
      refine ⟨(p.2 : ℝ) / 2, by linarith, by linarith, fun a s hs hm => ?_⟩
      have h1 : (p.2 : ℝ) ≤ s := hmin (show (a, s) ∈ S from hm)
      linarith
  let scale : unitInterval → unitInterval := fun s =>
    ⟨δ * s, mul_nonneg hδ0.le s.2.1, (mul_le_of_le_one_right hδ0.le s.2.2).trans hδ1⟩
  have hscale : Continuous scale :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  set c' : D × unitInterval → Y := fun p => c (p.1, scale p.2) with hc'
  have hc'c : Continuous c' :=
    hc.continuous.comp (continuous_fst.prodMk (hscale.comp continuous_snd))
  have hc'i : Injective c' := by
    intro a b h
    have e := hc.injective h
    have e2 : δ * (a.2 : ℝ) = δ * b.2 := congrArg (fun p : D × unitInterval => (p.2 : ℝ)) e
    have e1 : a.1 = b.1 := (Prod.ext_iff.1 e).1
    exact Prod.ext e1 (Subtype.ext (mul_left_cancel₀ hδ0.ne' e2))
  have hopen : ∀ r : ℝ, 0 < r → r ≤ 1 → IsOpen (c' '' {p | (p.2 : ℝ) < r}) := by
    intro r hr hr1
    have e1 : c' '' {p | (p.2 : ℝ) < r} =
        c '' {p | (p.2 : ℝ) < 1} ∩ (c '' {p | δ * r ≤ (p.2 : ℝ)})ᶜ := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp' : (p.2 : ℝ) < r := hp
        have h2 : δ * (p.2 : ℝ) < δ * r := mul_lt_mul_of_pos_left hp' hδ0
        have h3 : δ * (p.2 : ℝ) ≤ p.2 := mul_le_of_le_one_left p.2.2.1 hδ1
        refine ⟨⟨(p.1, scale p.2), ?_, rfl⟩, fun ⟨q, hq, e⟩ => ?_⟩
        · change δ * (p.2 : ℝ) < 1
          linarith
        · rw [hc.injective e] at hq
          exact absurd h2 (not_lt.2 hq)
      · rintro ⟨⟨p, -, rfl⟩, h⟩
        have h1 : (p.2 : ℝ) < δ * r := lt_of_not_ge fun hp => h ⟨p, hp, rfl⟩
        have h2 : (p.2 : ℝ) / δ < r := by
          rw [div_lt_iff₀ hδ0, mul_comm]
          exact h1
        refine ⟨(p.1, ⟨p.2 / δ, div_nonneg p.2.2.1 hδ0.le, h2.le.trans hr1⟩), h2, ?_⟩
        refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
        exact mul_div_cancel₀ _ hδ0.ne'
    rw [e1]
    refine ho.inter (hc.isClosedMap _ ?_).isOpen_compl
    exact isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  refine ⟨c', hc'c.isClosedEmbedding hc'i, fun a => ?_, hopen 1 one_pos le_rfl,
    hopen (1 / 2) (by norm_num) (by norm_num), fun p => ?_⟩
  · have e : scale 0 = 0 := Subtype.ext (mul_zero δ)
    change c (a, scale 0) = a
    rw [e, h0]
  · exact hδ _ _ (mul_le_of_le_one_right hδ0.le p.2.2.2)

open Classical in
def tubeMove {D : Set Y} (c : D × unitInterval → Y) (t : unitInterval) (y : Y) : Y :=
  if h : ∃ q : ι × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))),
      ‖q.2.2‖ ≤ 3 ∧ g q.1 q.2 = y then
    g h.choose.1 (h.choose.2.1, exteriorMove t h.choose.2.2)
  else if h : ∃ q : D × unitInterval, c q = y then c (h.choose.1, exteriorExteriorCollarTime t h.choose.2)
  else y

variable {D : Set Y} {c : D × unitInterval → Y} (hg : ∀ i, IsOpenEmbedding (g i))
  (hd : Pairwise (Disjoint on fun i => range (g i)))

include hg hd in
theorem tubeMove_tube (t : unitInterval) (i : ι)
    (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) (hp : ‖p.2‖ ≤ 3) :
    tubeMove g c t (g i p) = g i (p.1, exteriorMove t p.2) := by
  have h : ∃ q : ι × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))),
      ‖q.2.2‖ ≤ 3 ∧ g q.1 q.2 = g i p := ⟨(i, p), hp, rfl⟩
  rw [tubeMove, dite_eq_left h]
  obtain ⟨-, e⟩ := h.choose_spec
  have hi : h.choose.1 = i := by
    by_contra hne
    exact (hd hne).le_bot ⟨⟨_, e⟩, mem_range_self p⟩
  have e' : h.choose.2 = p := by
    rw [hi] at e
    exact (hg i).injective e
  rw [hi, e']

theorem tubeMove_collar (hc : IsClosedEmbedding c)
    (hct : ∀ q, c q ∉ tubeRegion g (closedBall 0 3)) (t : unitInterval) (q : D × unitInterval) :
    tubeMove g c t (c q) = c (q.1, exteriorExteriorCollarTime t q.2) := by
  have h1 : ¬∃ r : ι × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))),
      ‖r.2.2‖ ≤ 3 ∧ g r.1 r.2 = c q := by
    rintro ⟨r, hr, e⟩
    exact hct q (mem_iUnion.2 ⟨r.1, r.2, ⟨mem_univ _, mem_closedBall_zero_iff.2 hr⟩, e⟩)
  have h2 : ∃ r : D × unitInterval, c r = c q := ⟨q, rfl⟩
  rw [tubeMove, dite_eq_right h1, dite_eq_left h2, hc.injective h2.choose_spec]

include hg hd in
theorem tubeMove_outside (t : unitInterval) {y : Y}
    (h1 : y ∉ tubeRegion g (ball 0 3)) (h2 : y ∉ c '' {p | (p.2 : ℝ) < 1}) :
    tubeMove g c t y = y := by
  by_cases h : ∃ q : ι × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))),
      ‖q.2.2‖ ≤ 3 ∧ g q.1 q.2 = y
  · obtain ⟨⟨i, p⟩, hp, rfl⟩ := h
    have h3 : ‖p.2‖ = 3 := le_antisymm hp (le_of_not_gt fun hlt =>
      h1 (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_ball_zero_iff.2 hlt⟩, rfl⟩))
    rw [tubeMove_tube g hg hd t i p hp, exteriorMove_of_norm_eq_three t h3]
  · rw [tubeMove, dite_eq_right h]
    split_ifs with hq
    · have h3 : hq.choose.2 = 1 := by
        refine Subtype.ext (le_antisymm hq.choose.2.2.2 (le_of_not_gt fun hlt => ?_))
        exact h2 ⟨_, hlt, hq.choose_spec⟩
      rw [h3, exteriorExteriorCollarTime_one_end, ← h3, Prod.mk.eta, hq.choose_spec]
    · rfl

include hg hd in
theorem continuous_tubeMove [T2Space Y] [Finite ι] (hc : IsClosedEmbedding c)
    (ho : IsOpen (c '' {p | (p.2 : ℝ) < 1}))
    (hct : ∀ q, c q ∉ tubeRegion g (closedBall 0 3)) :
    Continuous fun p : unitInterval × Y => tubeMove g c p.1 p.2 := by
  set F : unitInterval × Y → Y := fun p => tubeMove g c p.1 p.2 with hF
  set K : Set (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :=
    univ ×ˢ closedBall 0 3 with hK
  have hKc : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  have htube : ∀ i, ContinuousOn F (univ ×ˢ (g i '' K)) := by
    intro i
    have e : (univ : Set unitInterval) ×ˢ (g i '' K) = Prod.map id (g i) '' (univ ×ˢ K) := by
      rw [prodMap_image_prod, image_id]
    rw [e, (IsEmbedding.id.prodMap (hg i).isEmbedding).isInducing.continuousOn_image_iff]
    have h : Continuous fun p : unitInterval ×
        (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
        g i (p.2.1, exteriorMove p.1 p.2.2) :=
      (g i).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_exteriorMove.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    refine h.continuousOn.congr fun p hp => ?_
    exact tubeMove_tube g hg hd p.1 i p.2 (mem_closedBall_zero_iff.1 hp.2.2)
  have hcollar : ContinuousOn F (univ ×ˢ range c) := by
    have e : (univ : Set unitInterval) ×ˢ range c = Prod.map id c '' univ := by
      rw [image_univ, range_prodMap, range_id]
    rw [e, (IsEmbedding.id.prodMap hc.isEmbedding).isInducing.continuousOn_image_iff,
      continuousOn_univ]
    have h : Continuous fun p : unitInterval × (D × unitInterval) =>
        c (p.2.1, exteriorExteriorCollarTime p.1 p.2.2) :=
      hc.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_exteriorExteriorCollarTime.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    refine h.congr fun p => ?_
    exact (tubeMove_collar g hc hct p.1 p.2).symm
  set Rest : Set Y := (tubeRegion g (ball 0 3) ∪ c '' {p | (p.2 : ℝ) < 1})ᶜ with hRest
  have hrest : ContinuousOn F (univ ×ˢ Rest) := by
    refine continuous_snd.continuousOn.congr fun p hp => ?_
    exact tubeMove_outside g hg hd p.1 (fun h => hp.2 (Or.inl h)) fun h => hp.2 (Or.inr h)
  have htubes : ContinuousOn F (⋃ i, univ ×ˢ (g i '' K)) :=
    (locallyFinite_of_finite _).continuousOn_iUnion
      (fun i => isClosed_univ.prod (hKc.image (g i).continuous).isClosed) htube
  have hcl1 : IsClosed (⋃ i, (univ : Set unitInterval) ×ˢ (g i '' K)) :=
    isClosed_iUnion_of_finite fun i => isClosed_univ.prod (hKc.image (g i).continuous).isClosed
  have hcl2 : IsClosed ((univ : Set unitInterval) ×ˢ range c) := isClosed_univ.prod hc.isClosed_range
  have hcl3 : IsClosed ((univ : Set unitInterval) ×ˢ Rest) :=
    isClosed_univ.prod ((isOpen_tubeRegion g hg isOpen_ball).union ho).isClosed_compl
  have h := (htubes.union_of_isClosed hcollar hcl1 hcl2).union_of_isClosed hrest
    (hcl1.union hcl2) hcl3
  rw [← continuousOn_univ]
  refine h.mono fun p _ => ?_
  by_cases h1 : p.2 ∈ tubeRegion g (ball 0 3)
  · obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h1
    exact Or.inl (Or.inl (mem_iUnion.2 ⟨i, mem_univ _, q,
      ⟨mem_univ _, ball_subset_closedBall hq.2⟩, e⟩))
  by_cases h2 : p.2 ∈ c '' {p | (p.2 : ℝ) < 1}
  · exact Or.inl (Or.inr ⟨mem_univ _, image_subset_range _ _ h2⟩)
  exact Or.inr ⟨mem_univ _, fun h => h.elim h1 h2⟩

include hg hd in
theorem pairIso_exterior [T2Space Y] [CompactSpace Y] [Finite ι] {n : ℕ} {D : Set Y}
    (hY : IsCollaredManifold n D) (hD : ∀ i, Disjoint (range (g i)) D)
    {E : Type v} [TopologicalSpace E] (p : C(E, Y)) (hp : IsCoveringMap p) (q : ℕ) :
    PairIso ℤ (p ⁻¹' (tubeExterior g ∩ (D ∪ tubeRegion g (closedBall 0 1))))
      (p ⁻¹' tubeExterior g) (p ⁻¹' (D ∪ tubeRegion g (closedBall 0 1))) univ q := by
  obtain ⟨c, hc, h0, ho, ho2, hct⟩ := exists_disjoint_collar g hY hD
  let G : C(unitInterval × Y, Y) :=
    ⟨fun x => tubeMove g c x.1 x.2, continuous_tubeMove g hg hd hc ho hct⟩
  have hinj : ∀ i, Injective (g i) := fun i => (hg i).injective
  have hGt : ∀ t i (x : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))), ‖x.2‖ ≤ 3 →
      G (t, g i x) = g i (x.1, exteriorMove t x.2) := fun t i x hx =>
    tubeMove_tube g hg hd t i x hx
  have hGc : ∀ t x, G (t, c x) = c (x.1, exteriorExteriorCollarTime t x.2) := fun t x =>
    tubeMove_collar g hc hct t x
  have hG0 : ∀ y, G (0, y) = y := by
    intro y
    change tubeMove g c 0 y = y
    unfold tubeMove
    split_ifs with h1 h2
    · rw [exteriorMove_zero, Prod.mk.eta, h1.choose_spec.2]
    · rw [exteriorExteriorCollarTime_zero, Prod.mk.eta, h2.choose_spec]
    · rfl
  set K : Set Y := D ∪ tubeRegion g (closedBall 0 1) with hK
  set S : Set Y := tubeExterior g with hS
  set B : Set Y := (tubeRegion g (closedBall 0 (1 / 2)))ᶜ with hB
  set A' : Set Y := tubeRegion g (ball 0 2) ∪ c '' {p | (p.2 : ℝ) < 1 / 2} with hA'
  have hBo : IsOpen B := (isCompact_tubeRegion g (isCompact_closedBall _ _)).isClosed.isOpen_compl
  have hA'o : IsOpen A' := (isOpen_tubeRegion g hg isOpen_ball).union ho2
  have hcD : ∀ a : D, (a : Y) ∈ c '' {p | (p.2 : ℝ) < 1 / 2} := fun a =>
    ⟨(a, 0), show (0 : ℝ) < 1 / 2 by norm_num, h0 a⟩
  have hDt : ∀ a : D, (a : Y) ∉ tubeRegion g (closedBall 0 3) := fun a => by
    have h := hct (a, 0)
    rwa [h0] at h
  have hsm : ∀ {r s : ℝ}, r ≤ s → tubeRegion g (closedBall 0 r) ⊆ tubeRegion g (closedBall 0 s) := by
    intro r s h y hy
    obtain ⟨i, x, hx, e⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨i, x, ⟨hx.1, closedBall_subset_closedBall h hx.2⟩, e⟩
  have hGD : ∀ t (a : D), G (t, (a : Y)) = a := by
    intro t a
    have h := hGc t (a, 0)
    rw [exteriorExteriorCollarTime_zero_end, h0] at h
    exact h
  have hout : ∀ t y, y ∉ tubeRegion g (closedBall 0 3) → G (t, y) ∉ tubeRegion g (ball 0 2) ∧
      G (t, y) ∉ tubeRegion g (closedBall 0 1) := by
    intro t y hy
    have key : G (t, y) ∉ tubeRegion g (closedBall 0 3) := by
      change tubeMove g c t y ∉ _
      have h1 : ¬∃ r : ι × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))),
          ‖r.2.2‖ ≤ 3 ∧ g r.1 r.2 = y := by
        rintro ⟨r, hr, e⟩
        exact hy (mem_iUnion.2 ⟨r.1, r.2, ⟨mem_univ _, mem_closedBall_zero_iff.2 hr⟩, e⟩)
      unfold tubeMove
      rw [dite_eq_right h1]
      split_ifs with h2
      exacts [hct _, hy]
    refine ⟨fun h => key ?_, fun h => key (hsm (by norm_num) h)⟩
    obtain ⟨i, x, hx, e⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, x, ⟨hx.1,
      closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hx.2)⟩, e⟩
  have htube : ∀ y, y ∈ tubeRegion g (closedBall 0 3) →
      ∃ i x, ‖(x : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))).2‖ ≤ 3 ∧ g i x = y := by
    intro y hy
    obtain ⟨i, x, hx, e⟩ := mem_iUnion.1 hy
    exact ⟨i, x, mem_closedBall_zero_iff.1 hx.2, e⟩
  have hmem : ∀ i (x : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))
      (W : Set (EuclideanSpace ℝ (Fin (k + 1)))), g i x ∈ tubeRegion g W ↔ x.2 ∈ W :=
    fun i x W => mem_tubeRegion_apply g hinj hd i x
  have hnD : ∀ i x, g i x ∉ D := fun i x h => (hD i).le_bot ⟨mem_range_self x, h⟩
  have hGK : ∀ t, ∀ y ∈ K, G (t, y) ∈ K := by
    rintro t y (hy | hy)
    · rw [hGD t ⟨y, hy⟩]
      exact Or.inl hy
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      have h1 : ‖x.2‖ ≤ 1 := mem_closedBall_zero_iff.1 hx.2
      rw [hGt t i x (h1.trans (by norm_num))]
      exact Or.inr ((hmem _ _ _).2 (mem_closedBall_zero_iff.2
        (norm_exteriorMove_le h1 (exteriorProfile_le_one (h1.trans (by norm_num))))))
  have hGS : ∀ t, ∀ y ∈ S, G (t, y) ∈ S := by
    intro t y hy
    by_cases h3 : y ∈ tubeRegion g (closedBall 0 3)
    · obtain ⟨i, x, hx, rfl⟩ := htube y h3
      have h1 : 1 ≤ ‖x.2‖ := le_of_not_gt fun h =>
        hy ((hmem _ _ _).2 (mem_ball_zero_iff.2 h))
      rw [hGt t i x hx]
      intro h
      exact (not_lt.2 (le_norm_exteriorMove h1 (one_le_exteriorProfile (le_trans (by norm_num) h1))))
        (mem_ball_zero_iff.1 ((hmem _ _ _).1 h))
    · intro h
      obtain ⟨i, x, hx, e⟩ := mem_iUnion.1 h
      exact (hout t y h3).2 (mem_iUnion.2 ⟨i, x, ⟨hx.1, ball_subset_closedBall hx.2⟩, e⟩)
  have hGB : ∀ t, ∀ y ∈ B, G (t, y) ∈ B := by
    intro t y hy
    by_cases h3 : y ∈ tubeRegion g (closedBall 0 3)
    · obtain ⟨i, x, hx, rfl⟩ := htube y h3
      have h1 : 1 / 2 < ‖x.2‖ := lt_of_not_ge fun h =>
        hy ((hmem _ _ _).2 (mem_closedBall_zero_iff.2 h))
      rw [hGt t i x hx]
      intro h
      exact (not_le.2 (lt_norm_exteriorMove h1
        (lt_of_lt_of_le (by norm_num) (one_le_exteriorProfile h1.le))))
        (mem_closedBall_zero_iff.1 ((hmem _ _ _).1 h))
    · exact fun h => (hout t y h3).2 (hsm (by norm_num) h)
  have hGA' : ∀ t, ∀ y ∈ A', G (t, y) ∈ A' := by
    rintro t y (hy | ⟨x, hx, rfl⟩)
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      have h1 : ‖x.2‖ < 2 := mem_ball_zero_iff.1 hx.2
      rw [hGt t i x (h1.le.trans (by norm_num))]
      exact Or.inl ((hmem _ _ _).2 (mem_ball_zero_iff.2
        (norm_exteriorMove_lt h1 (lt_of_le_of_lt (exteriorProfile_le_one h1.le) (by norm_num)))))
    · rw [hGc]
      exact Or.inr ⟨(x.1, exteriorExteriorCollarTime t x.2), lt_of_le_of_lt (exteriorExteriorCollarTime_le _ _) hx, rfl⟩
  have h1K : ∀ y ∈ A', G (1, y) ∈ K := by
    rintro y (hy | ⟨x, hx, rfl⟩)
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      have h1 : ‖x.2‖ < 2 := mem_ball_zero_iff.1 hx.2
      rw [hGt 1 i x (h1.le.trans (by norm_num))]
      refine Or.inr ((hmem _ _ _).2 (mem_closedBall_zero_iff.2 ?_))
      rw [norm_exteriorMove_one]
      exact exteriorProfile_le_one h1.le
    · rw [hGc, exteriorExteriorCollarTime_one_of_lt hx, h0]
      exact Or.inl x.1.2
  have h1S : ∀ y ∈ B, G (1, y) ∈ S := by
    intro y hy
    by_cases h3 : y ∈ tubeRegion g (closedBall 0 3)
    · obtain ⟨i, x, hx, rfl⟩ := htube y h3
      have h1 : 1 / 2 < ‖x.2‖ := lt_of_not_ge fun h =>
        hy ((hmem _ _ _).2 (mem_closedBall_zero_iff.2 h))
      rw [hGt 1 i x hx]
      intro h
      have h2 := mem_ball_zero_iff.1 ((hmem _ _ _).1 h)
      rw [norm_exteriorMove_one] at h2
      exact (not_lt.2 (one_le_exteriorProfile h1.le)) h2
    · intro h
      obtain ⟨i, x, hx, e⟩ := mem_iUnion.1 h
      exact (hout 1 y h3).2 (mem_iUnion.2 ⟨i, x, ⟨hx.1, ball_subset_closedBall hx.2⟩, e⟩)
  let H : C(unitInterval × E, Y) := G.comp ((ContinuousMap.id _).prodMap p)
  have hH0 : ∀ e, H (0, e) = p (ContinuousMap.id E e) := fun e => hG0 (p e)
  let Gl : C(unitInterval × E, E) := hp.liftHomotopy H (ContinuousMap.id E) hH0
  have hl : ∀ t e, p (Gl (t, e)) = G (t, p e) := fun t e =>
    congrFun (hp.liftHomotopy_lifts H (ContinuousMap.id E) hH0) (t, e)
  let g1 : C(E, E) := ⟨fun e => Gl (1, e), Gl.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let T : ContinuousMap.Homotopy (ContinuousMap.id E) g1 :=
    { toContinuousMap := Gl
      map_zero_left := fun e => hp.liftHomotopy_zero H (ContinuousMap.id E) hH0 e
      map_one_left := fun _ => rfl }
  have hTp : ∀ {W : Set Y}, (∀ t, ∀ y ∈ W, G (t, y) ∈ W) →
      ∀ t, ∀ e ∈ p ⁻¹' W, T (t, e) ∈ p ⁻¹' W := by
    intro W hW t e he
    change p (Gl (t, e)) ∈ W
    rw [hl]
    exact hW t _ he
  have hg1 : ∀ {W W' : Set Y}, (∀ y ∈ W, G (1, y) ∈ W') → MapsTo g1 (p ⁻¹' W) (p ⁻¹' W') := by
    intro W W' hW e he
    change p (Gl (1, e)) ∈ W'
    rw [hl]
    exact hW _ he
  have hSB : S ⊆ B := by
    intro y hy h
    obtain ⟨i, x, hx, e⟩ := mem_iUnion.1 h
    exact hy (mem_iUnion.2 ⟨i, x, ⟨hx.1, mem_ball_zero_iff.2
      (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hx.2) (by norm_num))⟩, e⟩)
  have hKA : K ⊆ A' := by
    rintro y (hy | hy)
    · exact Or.inr (hcD ⟨y, hy⟩)
    · obtain ⟨i, x, hx, e⟩ := mem_iUnion.1 hy
      exact Or.inl (mem_iUnion.2 ⟨i, x, ⟨hx.1, mem_ball_zero_iff.2
        (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hx.2) (by norm_num))⟩, e⟩)
  have hBA : B ∪ A' = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases h : y ∈ tubeRegion g (closedBall 0 (1 / 2))
    · obtain ⟨i, x, hx, e⟩ := mem_iUnion.1 h
      exact Or.inr (Or.inl (mem_iUnion.2 ⟨i, x, ⟨hx.1, mem_ball_zero_iff.2
        (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hx.2) (by norm_num))⟩, e⟩))
    · exact Or.inl h
  have P1 : PairIso ℤ (p ⁻¹' (S ∩ K)) (p ⁻¹' S) (p ⁻¹' (A' ∩ B)) (p ⁻¹' B) q := by
    refine pairIso_of_homotopy (preimage_mono fun y hy => ⟨hKA hy.2, hSB hy.1⟩)
      (preimage_mono hSB) T
      (hTp fun t y hy => ⟨hGS t y hy.1, hGK t y hy.2⟩) (hTp hGS)
      (hTp fun t y hy => ⟨hGA' t y hy.1, hGB t y hy.2⟩) (hTp hGB)
      (hg1 fun y hy => ⟨h1S y hy.2, h1K y hy.1⟩) (hg1 h1S)
  have P2 : PairIso ℤ (p ⁻¹' (A' ∩ B)) (p ⁻¹' B) (p ⁻¹' A') univ q := by
    have h := pairIso_of_excision (R := ℤ) (q := q) (hBo.preimage p.continuous)
      (hA'o.preimage p.continuous)
    rwa [← preimage_union, hBA, preimage_univ, ← preimage_inter] at h
  have P3 : PairIso ℤ (p ⁻¹' K) univ (p ⁻¹' A') univ q := by
    refine pairIso_of_homotopy (preimage_mono hKA) Subset.rfl T (hTp hGK)
      (fun _ _ _ => mem_univ _) (hTp hGA') (fun _ _ _ => mem_univ _) (hg1 h1K)
      fun _ _ => mem_univ _
  have P12 := P1.trans P2
  refine ⟨preimage_mono inter_subset_right, subset_univ _, fun z' hz' => ?_, fun z hz h => ?_⟩
  · have hz'' := relCycles_mono (preimage_mono hKA) Subset.rfl hz'
    obtain ⟨z, hz, e⟩ := P12.surj z' hz''
    have hzK : z ∈ relCycles ℤ (p ⁻¹' K) univ q :=
      relCycles_mono (preimage_mono inter_subset_right) (subset_univ _) hz
    exact ⟨z, hz, P3.inj _ (sub_mem hz' hzK) e⟩
  · exact P12.inj z hz (h.mono (preimage_mono hKA) Subset.rfl)

end Global

end Novikov.WallSurgery.Odd
