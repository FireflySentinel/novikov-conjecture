module

public import Novikov.SmoothStructure.Collar.Sliding
public import Novikov.SmoothStructure.Handle.Fibre

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric

namespace Novikov.Collaring

theorem atTime_of_nonpos {r : ℝ} (h : r ≤ 0) : atTime r = 0 := by
  have e : atTime (time (0 : Time)) = 0 := atTime_time 0
  have z : time (0 : Time) = 0 := rfl
  rw [z] at e
  rw [← e]
  unfold atTime
  congr 1
  rw [max_eq_right h, max_self]

variable {M : Type*}

def halfPoint (a : M × ℝ) : M × Time := (a.1, atTime a.2)

def realPoint (z : M × Time) : M × ℝ := (z.1, time z.2)

theorem halfPoint_realPoint (z : M × Time) : halfPoint (realPoint z) = z :=
  Prod.ext rfl (atTime_time z.2)

theorem realPoint_halfPoint {a : M × ℝ} (h : 0 ≤ a.2) : realPoint (halfPoint a) = a :=
  Prod.ext rfl (time_atTime_of_nonneg h)

def extendBelow (k : M × Time → M × Time) (a : M × ℝ) : M × ℝ :=
  ((k (halfPoint a)).1, time (k (halfPoint a)).2 + min a.2 0)

theorem extendBelow_of_apply_eq {k : M × Time → M × Time} {a : M × ℝ}
    (h : k (halfPoint a) = halfPoint a) : extendBelow k a = a := by
  refine Prod.ext (congrArg Prod.fst h :) ?_
  change time (k (halfPoint a)).2 + min a.2 0 = a.2
  rw [h]
  change time (atTime a.2) + min a.2 0 = a.2
  rw [time_atTime, max_add_min, add_zero]

theorem extendBelow_of_nonpos {k : M × Time → M × Time} (k0 : ∀ x, k (x, 0) = (x, 0))
    {a : M × ℝ} (h : a.2 ≤ 0) : extendBelow k a = a := by
  refine extendBelow_of_apply_eq ?_
  have e : halfPoint a = (a.1, 0) := Prod.ext rfl (atTime_of_nonpos h)
  rw [e, k0]

variable [TopologicalSpace M]

theorem continuous_halfPoint : Continuous (halfPoint (M := M)) :=
  continuous_fst.prodMk (continuous_atTime.comp continuous_snd)

theorem continuous_realPoint : Continuous (realPoint (M := M)) :=
  continuous_fst.prodMk (continuous_time.comp continuous_snd)

def extendPartial (k : OpenPartialHomeomorph (M × Time) (M × Time))
    (k0 : ∀ x, (x, 0) ∈ k.source) (kz : ∀ x, k (x, 0) = (x, 0)) :
    OpenPartialHomeomorph (M × ℝ) (M × ℝ) :=
  have s0 : ∀ x, k.symm (x, 0) = (x, 0) := fun x => by
    conv_lhs => rw [← kz x]
    exact k.left_inv (k0 x)
  have t0 : ∀ x, (x, 0) ∈ k.target := fun x => by
    rw [← kz x]
    exact k.map_source (k0 x)
  have key : ∀ (l : OpenPartialHomeomorph (M × Time) (M × Time)), (∀ x, (x, 0) ∈ l.source) →
      (∀ x, l (x, 0) = (x, 0)) → (∀ x, (x, 0) ∈ l.target) → (∀ x, l.symm (x, 0) = (x, 0)) →
      ∀ a, halfPoint a ∈ l.source →
        halfPoint (extendBelow l a) ∈ l.target ∧ extendBelow l.symm (extendBelow l a) = a := by
    intro l l0 lz lt ls a ha
    by_cases h : a.2 ≤ 0
    · rw [extendBelow_of_nonpos lz h]
      refine ⟨?_, extendBelow_of_nonpos ls h⟩
      have e : halfPoint a = (a.1, 0) := Prod.ext rfl (atTime_of_nonpos h)
      rw [e]
      exact lt _
    · have h' : 0 < a.2 := not_le.1 h
      have pos : 0 < time (l (halfPoint a)).2 := by
        refine (time_nonneg _).lt_of_ne fun c => ?_
        have e : l (halfPoint a) = ((l (halfPoint a)).1, 0) := by
          refine Prod.ext rfl ?_
          rw [← atTime_time (l (halfPoint a)).2, ← c]
          exact atTime_of_nonpos le_rfl
        have b : halfPoint a = ((l (halfPoint a)).1, 0) :=
          l.injOn ha (l0 _) (e.trans (lz _).symm)
        have := congrArg (fun z : M × Time => time z.2) b
        change time (atTime a.2) = 0 at this
        rw [time_atTime_of_nonneg h'.le] at this
        exact h'.ne' this
      have e : extendBelow l a = realPoint (l (halfPoint a)) := by
        refine Prod.ext rfl ?_
        change time (l (halfPoint a)).2 + min a.2 0 = time (l (halfPoint a)).2
        rw [min_eq_right h'.le, add_zero]
      rw [e, halfPoint_realPoint]
      refine ⟨l.map_source ha, Prod.ext ?_ ?_⟩
      · change (l.symm (halfPoint (realPoint (l (halfPoint a))))).1 = a.1
        rw [halfPoint_realPoint, l.left_inv ha]
        rfl
      · change time (l.symm (halfPoint (realPoint (l (halfPoint a))))).2
          + min (time (l (halfPoint a)).2) 0 = a.2
        rw [halfPoint_realPoint, l.left_inv ha, min_eq_right pos.le, add_zero]
        exact time_atTime_of_nonneg h'.le
  have cont : ∀ (l : OpenPartialHomeomorph (M × Time) (M × Time)),
      ContinuousOn (extendBelow l) (halfPoint ⁻¹' l.source) := fun l => by
    have c : ContinuousOn (fun a : M × ℝ => l (halfPoint a)) (halfPoint ⁻¹' l.source) :=
      l.continuousOn.comp continuous_halfPoint.continuousOn fun _ h => h
    exact (continuous_fst.comp_continuousOn c).prodMk
      (((continuous_time.comp continuous_snd).comp_continuousOn c).add
        (continuous_snd.min continuous_const).continuousOn)
  { toFun := extendBelow k
    invFun := extendBelow k.symm
    source := halfPoint ⁻¹' k.source
    target := halfPoint ⁻¹' k.target
    map_source' := fun a ha => (key k k0 kz t0 s0 a ha).1
    map_target' := fun a ha => (key k.symm t0 s0 k0 kz a ha).1
    left_inv' := fun a ha => (key k k0 kz t0 s0 a ha).2
    right_inv' := fun a ha => (key k.symm t0 s0 k0 kz a ha).2
    open_source := k.open_source.preimage continuous_halfPoint
    open_target := k.open_target.preimage continuous_halfPoint
    continuousOn_toFun := cont k
    continuousOn_invFun := cont k.symm }

theorem exists_isotopy_of_local_collarings {M W : Type*} [MetricSpace M] [MetricSpace W]
    {i : M → W} {U : Set (M × Time)} (hU : IsOpen U) (hU0 : ∀ x, (x, 0) ∈ U) {f g : M × Time → W}
    (hf : IsOpenEmbedding (U.domRestrict f)) (hg : IsOpenEmbedding (U.domRestrict g))
    (hf0 : ∀ x, f (x, 0) = i x) (hg0 : ∀ x, g (x, 0) = i x)
    {C D : Set M} (hC : IsClosed C) (hD : IsClosed D)
    (hfg : ∀ x ∈ C, ∀ᶠ z in 𝓝[C ×ˢ univ] (x, 0), f z = g z)
    (ε : C(W, ℝ)) (hε0 : ∀ w, 0 ≤ ε w) (hεD : ∀ x ∈ D, 0 < ε (i x)) :
    ∃ h : Isotopy W W, h.slice 0 = Homeomorph.refl _ ∧ h.Fixes (range i) ∧
      (∀ x ∈ D, ∀ᶠ z in 𝓝 (x, 0), h.slice 1 (g z) = f z) ∧
      (∀ t, ∀ z ∈ U, z.1 ∈ C → h.slice t (g z) = g z) ∧
      (∀ t w, dist (h.slice t w) w ≤ ε w) ∧
      ∀ (S : Set M) (Q : Set W), (∀ z ∈ U, f z ∈ Q ↔ z.1 ∈ S) → (∀ z ∈ U, g z ∈ Q ↔ z.1 ∈ S) →
        h.Respects Q := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨isotopyOfInverse (fun _ => id) (fun _ => id) (fun _ _ => rfl) (fun _ _ => rfl)
      continuous_snd continuous_snd, Homeomorph.ext fun _ => rfl, fun _ _ _ => rfl,
      fun x => (hM.false x).elim, fun _ z => (hM.false z.1).elim, fun _ w => ?_,
      fun _ _ _ _ _ _ h => h⟩
    change dist w w ≤ ε w
    rw [dist_self]
    exact hε0 w
  have open_of : ∀ (k : M × Time → W), IsOpenEmbedding (U.domRestrict k) →
      ∃ e : OpenPartialHomeomorph (M × Time) W, ⇑e = k ∧ e.source = U ∧ e.target = k '' U := by
    intro k hk
    exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
      ((injOn_iff_injective.2 hk.injective).toPartialEquiv k U)
      (continuousOn_iff_continuous_domRestrict.2 hk.continuous) hk.isOpenMap hU, rfl, rfl, rfl⟩
  obtain ⟨φ, φf, φs, φt⟩ := open_of f hf
  obtain ⟨ψ, ψg, ψs, ψt⟩ := open_of g hg
  have gcont : ContinuousOn g U := continuousOn_iff_continuous_domRestrict.2 hg.continuous
  set T : Set W := g '' U with hT
  have To : IsOpen T := ψt ▸ ψ.open_target
  have gT : ∀ z ∈ U, g z ∈ T := fun z hz => mem_image_of_mem g hz
  have inv_g : ∀ z ∈ U, ψ.symm (g z) = z := fun z hz => by
    rw [← ψg]
    exact ψ.left_inv (ψs.symm ▸ hz)
  have g_inv : ∀ w ∈ T, g (ψ.symm w) = w := fun w hw => by
    rw [← ψg]
    exact ψ.right_inv (ψt.symm ▸ hw)
  have invU : ∀ w ∈ T, ψ.symm w ∈ U := fun w hw => ψs ▸ ψ.map_target (ψt.symm ▸ hw)
  set k := φ.trans ψ.symm with hk
  have ks : ∀ z, z ∈ k.source ↔ z ∈ U ∧ f z ∈ T := fun z => by
    rw [hk, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, φs, ψt, φf]
    rfl
  have kv : ∀ z, k z = ψ.symm (f z) := fun z => by
    rw [← φf]
    rfl
  have k0 : ∀ x, (x, 0) ∈ k.source := fun x =>
    (ks _).2 ⟨hU0 x, by
      rw [hf0, ← hg0]
      exact gT _ (hU0 x)⟩
  have kz : ∀ x, k (x, 0) = (x, 0) := fun x => by
    rw [kv, hf0, ← hg0, inv_g _ (hU0 x)]
  have gk : ∀ z ∈ k.source, k z ∈ U ∧ g (k z) = f z := fun z hz => by
    rw [kv]
    exact ⟨invU _ ((ks z).1 hz).2, g_inv _ ((ks z).1 hz).2⟩
  set K := extendPartial k k0 kz with hK
  have Kv : ∀ a, K a = extendBelow k a := fun _ => rfl
  have Ks : ∀ a, a ∈ K.source ↔ halfPoint a ∈ k.source := fun _ => Iff.rfl
  obtain ⟨δ, δc, δ0, δε, δT, δD⟩ : ∃ δ : W → ℝ, Continuous δ ∧ (∀ w, 0 ≤ δ w) ∧
      (∀ w, δ w ≤ ε w) ∧ (∀ w w', w' ∉ T → δ w ≤ dist w w' / 2) ∧ ∀ x ∈ D, 0 < δ (i x) := by
    by_cases hne : (Tᶜ).Nonempty
    · refine ⟨fun w => min (ε w) (infDist w Tᶜ / 2),
        ε.continuous.min ((continuous_infDist_pt _).div_const _),
        fun w => le_min (hε0 w) (div_nonneg infDist_nonneg zero_le_two), fun w => min_le_left _ _,
        fun w w' hw' => (min_le_right _ _).trans
          (div_le_div_of_nonneg_right (infDist_le_dist_of_mem hw') zero_le_two),
        fun x hx => lt_min (hεD x hx) (div_pos ?_ two_pos)⟩
      refine (To.isClosed_compl.notMem_iff_infDist_pos hne).1 (not_not.2 ?_)
      rw [← hg0]
      exact gT _ (hU0 x)
    · exact ⟨ε, ε.continuous, hε0, fun _ => le_rfl, fun _ w' hw' => (hne ⟨w', hw'⟩).elim, hεD⟩
  set Ω : Set (M × ℝ) := halfPoint ⁻¹' U with hΩ
  have Ωo : IsOpen Ω := hU.preimage continuous_halfPoint
  set N : Set ((M × ℝ) × (M × ℝ)) := {q | q.1 ∈ Ω ∧ q.2 ∈ Ω ∧
    dist (g (halfPoint q.2)) (g (halfPoint q.1)) < δ (g (halfPoint q.1))} with hN
  have No : IsOpen N := by
    set O : Set ((M × ℝ) × (M × ℝ)) := Prod.fst ⁻¹' Ω ∩ Prod.snd ⁻¹' Ω with hO
    have Oo : IsOpen O := (Ωo.preimage continuous_fst).inter (Ωo.preimage continuous_snd)
    have c1 : ContinuousOn (fun q : (M × ℝ) × (M × ℝ) => g (halfPoint q.1)) O :=
      gcont.comp (continuous_halfPoint.comp continuous_fst).continuousOn fun _ h => h.1
    have c2 : ContinuousOn (fun q : (M × ℝ) × (M × ℝ) => g (halfPoint q.2)) O :=
      gcont.comp (continuous_halfPoint.comp continuous_snd).continuousOn fun _ h => h.2
    have c : ContinuousOn (fun q : (M × ℝ) × (M × ℝ) =>
        δ (g (halfPoint q.1)) - dist (g (halfPoint q.2)) (g (halfPoint q.1))) O :=
      (δc.comp_continuousOn c1).sub (continuous_dist.comp_continuousOn (c2.prodMk c1))
    have e : N = O ∩ (fun q : (M × ℝ) × (M × ℝ) =>
        δ (g (halfPoint q.1)) - dist (g (halfPoint q.2)) (g (halfPoint q.1))) ⁻¹' Ioi 0 := by
      ext q
      simp only [hN, hO, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos, and_assoc]
    rw [e]
    exact c.isOpen_inter_preimage Oo isOpen_Ioi
  obtain ⟨ε', ε'0, ε'D, ε'N⟩ : ∃ ε' : C(M × ℝ, ℝ), (∀ a, 0 ≤ ε' a) ∧ (∀ x ∈ D, 0 < ε' (x, 0)) ∧
      ∀ a b, dist b a ≤ ε' a → b = a ∨ (a, b) ∈ N := by
    by_cases hne : (Nᶜ).Nonempty
    · refine ⟨⟨fun a => infDist (a, a) Nᶜ / 2,
        ((continuous_infDist_pt _).comp (continuous_id.prodMk continuous_id)).div_const _⟩,
        fun a => div_nonneg infDist_nonneg zero_le_two, fun x hx => div_pos ?_ two_pos,
        fun a b h => ?_⟩
      · refine (No.isClosed_compl.notMem_iff_infDist_pos hne).1 (not_not.2 ?_)
        have m : halfPoint ((x, 0) : M × ℝ) = (x, 0) := Prod.ext rfl (atTime_of_nonpos le_rfl)
        have mΩ : ((x, 0) : M × ℝ) ∈ Ω := by
          rw [hΩ, mem_preimage, m]
          exact hU0 x
        refine ⟨mΩ, mΩ, ?_⟩
        rw [dist_self, m, hg0]
        exact δD x hx
      · refine or_iff_not_imp_left.2 fun hba => by_contra fun hn => ?_
        have h1 := infDist_le_dist_of_mem (x := (a, a)) (show (a, b) ∈ Nᶜ from hn)
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm a b] at h1
        have h2 := dist_pos.2 hba
        change dist b a ≤ infDist (a, a) Nᶜ / 2 at h
        linarith
    · exact ⟨⟨fun _ => 1, continuous_const⟩, fun _ => zero_le_one, fun _ _ => one_pos,
        fun a b _ => Or.inr (by_contra fun hn => hne ⟨_, hn⟩)⟩
  have Kopen : IsOpenEmbedding (K.source.domRestrict K) := K.isOpenEmbedding_restrict
  have low : univ ×ˢ Iic 0 ⊆ K.source := by
    rintro ⟨x, r⟩ ⟨-, hr : r ≤ 0⟩
    have e : halfPoint ((x, r) : M × ℝ) = (x, 0) := Prod.ext rfl (atTime_of_nonpos hr)
    rw [Ks, e]
    exact k0 x
  have Kid : EqOn K id (univ ×ˢ Iic 0) := by
    rintro a ⟨-, ha : a.2 ≤ 0⟩
    exact extendBelow_of_nonpos kz ha
  have KC : ∀ x ∈ C, ∀ r ≤ 0, ∀ᶠ a in 𝓝[C ×ˢ univ] (x, r), K a = a := by
    intro x hx r hr
    have e : halfPoint ((x, r) : M × ℝ) = (x, 0) := Prod.ext rfl (atTime_of_nonpos hr)
    have t : Tendsto halfPoint (𝓝[C ×ˢ univ] ((x, r) : M × ℝ)) (𝓝[C ×ˢ univ] (x, 0)) := by
      rw [← e]
      exact continuous_halfPoint.continuousWithinAt.tendsto_nhdsWithin fun a ha =>
        ⟨ha.1, mem_univ _⟩
    have s : ∀ᶠ z in 𝓝[C ×ˢ univ] ((x, 0) : M × Time), z ∈ U :=
      mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hU0 x))
    filter_upwards [t.eventually ((hfg x hx).and s)] with a ha
    refine extendBelow_of_apply_eq ?_
    rw [kv, ha.1, inv_g _ ha.2]
  obtain ⟨h', h'0, h'low, h'1, h'C, h'ε, h'S⟩ :=
    exists_isotopy_near_identity_on_lower_half K.open_source low Kopen Kid hC hD KC ε' ε'0 ε'D
  have h'00 : ∀ a, h'.slice 0 a = a := fun a => by
    rw [h'0]
    rfl
  have fix_low : ∀ t (a : M × ℝ), a.2 ≤ 0 → h'.slice t a = a := fun t a ha =>
    (h'low t ⟨mem_univ _, ha⟩).trans (h'00 a)
  have up : ∀ t (a : M × ℝ), 0 ≤ a.2 → 0 ≤ (h'.slice t a).2 := by
    intro t a ha
    by_contra c
    have b := fix_low t _ (le_of_not_ge c)
    rw [(h'.slice t).injective b] at c
    exact c ha
  have up' : ∀ t (a : M × ℝ), 0 ≤ a.2 → 0 ≤ ((h'.slice t).symm a).2 := by
    intro t a ha
    by_contra c
    have b := fix_low t _ (le_of_not_ge c)
    rw [(h'.slice t).apply_symm_apply] at b
    rw [← b] at c
    exact c ha
  have move : ∀ t (z : M × Time), z ∈ U →
      halfPoint (h'.slice t (realPoint z)) ∈ U ∧
        dist (g (halfPoint (h'.slice t (realPoint z)))) (g z) ≤ δ (g z) := by
    intro t z hz
    rcases ε'N _ _ (h'ε t (realPoint z)) with c | c
    · rw [c, halfPoint_realPoint, dist_self]
      exact ⟨hz, δ0 _⟩
    · have := c.2.2
      rw [halfPoint_realPoint] at this
      exact ⟨c.2.1, this.le⟩
  have move' : ∀ t (z : M × Time), z ∈ U →
      halfPoint ((h'.slice t).symm (realPoint z)) ∈ U ∧
        dist (g (halfPoint ((h'.slice t).symm (realPoint z)))) (g z)
          ≤ δ (g (halfPoint ((h'.slice t).symm (realPoint z)))) := by
    intro t z hz
    set b := (h'.slice t).symm (realPoint z) with hb
    have e : h'.slice t b = realPoint z := (h'.slice t).apply_symm_apply _
    have := ε'N _ _ (h'ε t b)
    rw [e] at this
    rcases this with c | c
    · rw [← c, halfPoint_realPoint, dist_self]
      exact ⟨hz, δ0 _⟩
    · have d := c.2.2
      rw [halfPoint_realPoint] at d
      refine ⟨c.1, ?_⟩
      rw [dist_comm]
      exact d.le
  set H : unitInterval → W → W := fun t w =>
    if w ∈ T then g (halfPoint (h'.slice t (realPoint (ψ.symm w)))) else w with hH
  set G : unitInterval → W → W := fun t w =>
    if w ∈ T then g (halfPoint ((h'.slice t).symm (realPoint (ψ.symm w)))) else w with hG
  have H_T : ∀ t w, w ∈ T → H t w = g (halfPoint (h'.slice t (realPoint (ψ.symm w)))) :=
    fun t w hw => ite_eq_left hw
  have G_T : ∀ t w, w ∈ T → G t w = g (halfPoint ((h'.slice t).symm (realPoint (ψ.symm w)))) :=
    fun t w hw => ite_eq_left hw
  have H_not : ∀ t w, w ∉ T → H t w = w := fun t w hw => ite_eq_right hw
  have G_not : ∀ t w, w ∉ T → G t w = w := fun t w hw => ite_eq_right hw
  have H_g : ∀ t z, z ∈ U → H t (g z) = g (halfPoint (h'.slice t (realPoint z))) := by
    intro t z hz
    rw [H_T t _ (gT z hz), inv_g z hz]
  have HT : ∀ t w, w ∈ T → H t w ∈ T := fun t w hw => by
    rw [H_T t w hw]
    exact gT _ (move t _ (invU w hw)).1
  have GT : ∀ t w, w ∈ T → G t w ∈ T := fun t w hw => by
    rw [G_T t w hw]
    exact gT _ (move' t _ (invU w hw)).1
  have GH : ∀ t w, G t (H t w) = w := by
    intro t w
    by_cases hw : w ∈ T
    · have m := (move t _ (invU w hw)).1
      rw [G_T t _ (HT t w hw), H_T t w hw, inv_g _ m,
        realPoint_halfPoint (up t _ (time_nonneg _)), (h'.slice t).symm_apply_apply,
        halfPoint_realPoint, g_inv w hw]
    · rw [H_not t w hw, G_not t w hw]
  have HG : ∀ t w, H t (G t w) = w := by
    intro t w
    by_cases hw : w ∈ T
    · have m := (move' t _ (invU w hw)).1
      rw [H_T t _ (GT t w hw), G_T t w hw, inv_g _ m,
        realPoint_halfPoint (up' t _ (time_nonneg _)), (h'.slice t).apply_symm_apply,
        halfPoint_realPoint, g_inv w hw]
    · rw [G_not t w hw, H_not t w hw]
  have Hd : ∀ t w, dist (H t w) w ≤ δ w := by
    intro t w
    by_cases hw : w ∈ T
    · have m := (move t _ (invU w hw)).2
      rw [g_inv w hw] at m
      rwa [H_T t w hw]
    · rw [H_not t w hw, dist_self]
      exact δ0 w
  have Gd : ∀ t w, dist (G t w) w ≤ δ (G t w) := by
    intro t w
    by_cases hw : w ∈ T
    · have m := (move' t _ (invU w hw)).2
      rw [g_inv w hw] at m
      rwa [G_T t w hw]
    · rw [G_not t w hw, dist_self]
      exact δ0 w
  have far : ∀ (F : unitInterval → W → W), (∀ t w, w ∉ T → F t w = w) →
      (∀ t w w₀, w₀ ∉ T → dist (F t w) w₀ ≤ 2 * dist w w₀) →
      ContinuousOn (fun q : unitInterval × W => F q.1 q.2) (Prod.snd ⁻¹' T) →
      Continuous fun q : unitInterval × W => F q.1 q.2 := by
    intro F Fn Fd Fc
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q.2 ∈ T
    · exact Fc.continuousAt ((To.preimage continuous_snd).mem_nhds hq)
    · change Tendsto (fun p : unitInterval × W => F p.1 p.2) (𝓝 q) (𝓝 (F q.1 q.2))
      rw [Fn q.1 q.2 hq]
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun p => Fd p.1 p.2 q.2 hq) ?_)
      have c : Continuous fun p : unitInterval × W => 2 * dist p.2 q.2 :=
        continuous_const.mul (continuous_snd.dist continuous_const)
      have := c.tendsto q
      rwa [dist_self, mul_zero] at this
  have inner : ∀ (F : unitInterval × (M × ℝ) → M × ℝ), Continuous F →
      (∀ q : unitInterval × W, q.2 ∈ T → halfPoint (F (q.1, realPoint (ψ.symm q.2))) ∈ U) →
      ContinuousOn (fun q : unitInterval × W => g (halfPoint (F (q.1, realPoint (ψ.symm q.2)))))
        (Prod.snd ⁻¹' T) := by
    intro F Fc FU
    have a : ContinuousOn (fun q : unitInterval × W => ψ.symm q.2) (Prod.snd ⁻¹' T) :=
      ψ.continuousOn_symm.comp continuousOn_snd fun q hq => ψt.symm ▸ hq
    have b : ContinuousOn (fun q : unitInterval × W => halfPoint (F (q.1, realPoint (ψ.symm q.2))))
        (Prod.snd ⁻¹' T) :=
      (continuous_halfPoint.comp Fc).comp_continuousOn
        (continuousOn_fst.prodMk (continuous_realPoint.comp_continuousOn a))
    exact gcont.comp b FU
  have Hc : Continuous fun q : unitInterval × W => H q.1 q.2 := by
    refine far H H_not (fun t w w₀ h => ?_) ?_
    · have a := Hd t w
      have b := δT w w₀ h
      linarith [dist_triangle (H t w) w w₀, dist_nonneg (x := w) (y := w₀)]
    · refine (inner (fun p => (h'.toHomeomorph p).2)
        (continuous_snd.comp h'.toHomeomorph.continuous)
        fun q hq => (move q.1 _ (invU _ hq)).1).congr fun q hq => ?_
      exact H_T q.1 q.2 hq
  have Gc : Continuous fun q : unitInterval × W => G q.1 q.2 := by
    refine far G G_not (fun t w w₀ h => ?_) ?_
    · have a := Gd t w
      have b := δT (G t w) w₀ h
      linarith [dist_triangle (G t w) w w₀]
    · refine (inner (fun p => (h'.toHomeomorph.symm p).2)
        (continuous_snd.comp h'.toHomeomorph.symm.continuous)
        fun q hq => (move' q.1 _ (invU _ hq)).1).congr fun q hq => ?_
      exact G_T q.1 q.2 hq
  set h := isotopyOfInverse H G GH HG Hc Gc with hh
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Homeomorph.ext fun w => ?_
    change H 0 w = w
    by_cases hw : w ∈ T
    · rw [H_T 0 w hw, h'00, halfPoint_realPoint, g_inv w hw]
    · exact H_not 0 w hw
  · rintro t _ ⟨x, rfl⟩
    change H t (i x) = H 0 (i x)
    rw [← hg0, H_g t _ (hU0 x), H_g 0 _ (hU0 x), fix_low t _ (show time (0 : Time) ≤ 0 from le_rfl),
      h'00]
  · intro x hx
    have c : Tendsto realPoint (𝓝 ((x, 0) : M × Time)) (𝓝 ((x, 0) : M × ℝ)) :=
      continuous_realPoint.tendsto _
    filter_upwards [c.eventually (h'1 x hx), k.open_source.mem_nhds (k0 x)] with z hz zk
    have zU := ((ks z).1 zk).1
    have e : K (realPoint z) = realPoint (k z) := by
      rw [Kv]
      refine Prod.ext ?_ ?_
      · change (k (halfPoint (realPoint z))).1 = (k z).1
        rw [halfPoint_realPoint]
      · change time (k (halfPoint (realPoint z))).2 + min (time z.2) 0 = time (k z).2
        rw [halfPoint_realPoint, min_eq_right (time_nonneg _), add_zero]
    change H 1 (g z) = f z
    rw [H_g 1 z zU, hz, e, halfPoint_realPoint, (gk z zk).2]
  · intro t z hz hzC
    change H t (g z) = g z
    have e : h'.slice t (realPoint z) = realPoint z :=
      (h'C t ⟨hzC, mem_univ _⟩).trans (h'00 _)
    rw [H_g t z hz, e, halfPoint_realPoint]
  · exact fun t w => (Hd t w).trans (δε w)
  · intro S Q hfQ hgQ t w hw
    change H t w ∈ Q
    by_cases hwT : w ∈ T
    swap
    · rwa [H_not t w hwT]
    have zU := invU w hwT
    have zS : (ψ.symm w).1 ∈ S := (hgQ _ zU).1 (by rwa [g_inv w hwT])
    have KS : ∀ a ∈ K.source, (K a).1 ∈ S ↔ a.1 ∈ S := by
      intro a ha
      have m := gk _ ((Ks a).1 ha)
      change (k (halfPoint a)).1 ∈ S ↔ a.1 ∈ S
      rw [← hgQ _ m.1, m.2]
      exact hfQ _ ((ks _).1 ((Ks a).1 ha)).1
    have r := (h'S S KS t
      (show realPoint (ψ.symm w) ∈ S ×ˢ univ from ⟨zS, mem_univ _⟩)).1
    rw [H_T t w hwT]
    exact (hgQ _ (move t _ zU).1).2 r

end Novikov.Collaring
