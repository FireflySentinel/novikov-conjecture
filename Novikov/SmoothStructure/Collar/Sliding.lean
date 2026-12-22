module

public import Novikov.SmoothStructure.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric

namespace Novikov.Collaring

def slideMap (a r : ℝ) : ℝ := max r (min (3 * r / 2 + a) (r / 2 + a))

def slideInv (a s : ℝ) : ℝ := min s (max (2 * (s - a) / 3) (2 * (s - a)))

theorem slideInv_slideMap {a : ℝ} (ha : 0 ≤ a) (r : ℝ) : slideInv a (slideMap a r) = r := by
  simp only [slideMap, slideInv, max_def, min_def]
  split_ifs <;> linarith

theorem slideMap_slideInv {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : slideMap a (slideInv a s) = s := by
  simp only [slideMap, slideInv, max_def, min_def]
  split_ifs <;> linarith

theorem slideMap_zero (r : ℝ) : slideMap 0 r = r := by
  simp only [slideMap, max_def, min_def]
  split_ifs <;> linarith

theorem abs_lt_of_slideMap_ne {a r : ℝ} (h : slideMap a r ≠ r) : |r| < 2 * a := by
  by_contra hr
  rcases le_abs.1 (not_lt.1 hr) with hr | hr
  all_goals
    apply h
    simp only [slideMap, max_def, min_def]
    split_ifs <;> linarith

theorem abs_lt_of_slideInv_ne {a s : ℝ} (ha : 0 ≤ a) (h : slideInv a s ≠ s) : |s| < 2 * a := by
  by_contra hs
  apply h
  have : slideMap a s = s := not_ne_iff.1 fun k => hs (abs_lt_of_slideMap_ne k)
  have e := slideInv_slideMap ha s
  rwa [this] at e

theorem abs_slideMap_sub_le {a : ℝ} (ha : 0 ≤ a) (r : ℝ) : |slideMap a r - r| ≤ a := by
  rw [abs_le]
  simp only [slideMap, max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem slideInv_le (a s : ℝ) : slideInv a s ≤ s := min_le_left _ _

theorem slideInv_nonpos {a s : ℝ} (h : s ≤ a) : slideInv a s ≤ 0 :=
  (min_le_right _ _).trans (max_le (by linarith) (by linarith))

theorem exists_lipschitz_minorant {X : Type*} [MetricSpace X] (ε : C(X, ℝ)) (h0 : ∀ z, 0 ≤ ε z) :
    ∃ e : X → ℝ, LipschitzWith 1 e ∧ (∀ z, 0 ≤ e z) ∧ (∀ z, e z ≤ ε z) ∧ ∀ z, 0 < ε z → 0 < e z := by
  set S : Set (X × ℝ) := {q | ε q.1 ≤ q.2} with hS
  have hSc : IsClosed S := isClosed_le (ε.continuous.comp continuous_fst) continuous_snd
  refine ⟨fun z => infDist (z, (0 : ℝ)) S, LipschitzWith.of_le_add fun a b => ?_,
    fun _ => infDist_nonneg, fun z => ?_, fun z hz => ?_⟩
  · refine (infDist_le_infDist_add_dist (s := S) (x := (a, (0 : ℝ))) (y := (b, 0))).trans
      (le_of_eq ?_)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  · refine (infDist_le_dist_of_mem (show (z, ε z) ∈ S by simp [hS])).trans (le_of_eq ?_)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (h0 z)]
  · exact (hSc.notMem_iff_infDist_pos ⟨(z, ε z), by simp [hS]⟩).1 (not_le.2 hz)

def isotopyOfInverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : unitInterval → X → Y) (G : unitInterval → Y → X) (left : ∀ t x, G t (H t x) = x)
    (right : ∀ t y, H t (G t y) = y) (hH : Continuous fun z : unitInterval × X => H z.1 z.2)
    (hG : Continuous fun z : unitInterval × Y => G z.1 z.2) : Isotopy X Y where
  toFun z := (z.1, H z.1 z.2)
  invFun z := (z.1, G z.1 z.2)
  left_inv _ := Prod.ext rfl (left _ _)
  right_inv _ := Prod.ext rfl (right _ _)
  continuous_toFun := continuous_fst.prodMk hH
  continuous_invFun := continuous_fst.prodMk hG
  fst_apply _ := rfl

theorem exists_isotopy_near_identity_on_lower_half {M : Type*} [MetricSpace M]
    {U : Set (M × ℝ)} (hU : IsOpen U) (hUM : univ ×ˢ Iic 0 ⊆ U)
    {f : M × ℝ → M × ℝ} (hf : IsOpenEmbedding (U.domRestrict f)) (hfid : EqOn f id (univ ×ˢ Iic 0))
    {C D : Set M} (hC : IsClosed C) (hD : IsClosed D)
    (hfC : ∀ x ∈ C, ∀ r ≤ 0, ∀ᶠ z in 𝓝[C ×ˢ univ] (x, r), f z = z)
    (ε : C(M × ℝ, ℝ)) (hε0 : ∀ z, 0 ≤ ε z) (hεD : ∀ x ∈ D, 0 < ε (x, 0)) :
    ∃ h : Isotopy (M × ℝ) (M × ℝ), h.slice 0 = Homeomorph.refl _ ∧ h.Fixes (univ ×ˢ Iic 0) ∧
      (∀ x ∈ D, ∀ᶠ z in 𝓝 (x, 0), h.slice 1 z = f z) ∧ h.Fixes (C ×ˢ univ) ∧
      (∀ t z, dist (h.slice t z) z ≤ ε z) ∧
      ∀ S : Set M, (∀ z ∈ U, (f z).1 ∈ S ↔ z.1 ∈ S) → h.Respects (S ×ˢ univ) := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨isotopyOfInverse (fun _ => id) (fun _ => id) (fun _ _ => rfl) (fun _ _ => rfl)
      continuous_snd continuous_snd, Homeomorph.ext fun _ => rfl, fun _ _ _ => rfl,
      fun x => (hM.false x).elim, fun _ _ _ => rfl, fun _ z => (hM.false z.1).elim,
      fun _ _ _ z => (hM.false z.1).elim⟩
  obtain ⟨e, elip, e0, eε, epos⟩ := exists_lipschitz_minorant ε hε0
  have ec : Continuous e := elip.continuous
  have finj : InjOn f U := injOn_iff_injective.2 hf.injective
  have fc : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2 hf.continuous
  have fopen : IsOpenMap (U.domRestrict f) := hf.isOpenMap
  let φ : OpenPartialHomeomorph (M × ℝ) (M × ℝ) :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (finj.toPartialEquiv f U) fc fopen hU
  set T : Set (M × ℝ) := f '' U with hT
  have To : IsOpen T := φ.open_target
  set finv : M × ℝ → M × ℝ := ⇑φ.symm with hfinv
  have finvc : ContinuousOn finv T := φ.continuousOn_symm
  have finvU : ∀ y ∈ T, finv y ∈ U := fun y hy => φ.map_target hy
  have f_finv : ∀ y ∈ T, f (finv y) = y := fun y hy => φ.right_inv hy
  have finv_f : ∀ z ∈ U, finv (f z) = z := fun z hz => φ.left_inv hz
  have finv_id : ∀ z : M × ℝ, z ∈ U → f z = z → finv z = z := fun z hz h => by
    conv_lhs => rw [← h]
    exact finv_f z hz
  set N : Set (M × ℝ) := {z | ∀ᶠ w in 𝓝 z, w.1 ∈ C → f w = w} with hN
  have No : IsOpen N := isOpen_setOfPred_eventually_nhds
  have lowN : ∀ x : M, ∀ r ≤ (0 : ℝ), (x, r) ∈ N := by
    intro x r hr
    by_cases hx : x ∈ C
    · refine (eventually_nhdsWithin_iff.1 (hfC x hx r hr)).mono fun w hw h => hw ?_
      exact ⟨h, mem_univ _⟩
    · have : ∀ᶠ w in 𝓝 ((x, r) : M × ℝ), w.1 ∈ Cᶜ :=
        continuous_fst.continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hx)
      exact this.mono fun w hw h => absurd h hw
  have low_f : ∀ x : M, ∀ r ≤ (0 : ℝ), f (x, r) = (x, r) := fun x r hr =>
    hfid ⟨mem_univ _, hr⟩
  have lowU : ∀ x : M, ∀ r ≤ (0 : ℝ), (x, r) ∈ U := fun x r hr => hUM ⟨mem_univ _, hr⟩
  have lowT : ∀ x : M, ∀ r ≤ (0 : ℝ), (x, r) ∈ T := fun x r hr =>
    ⟨(x, r), lowU x r hr, low_f x r hr⟩
  set W₀ : Set (M × ℝ) := N ∩ U ∩ T ∩ {z | 0 < e z} with hW₀
  have W₀o : IsOpen W₀ := ((No.inter hU).inter To).inter (isOpen_lt continuous_const ec)
  have DW : D ×ˢ {(0 : ℝ)} ⊆ W₀ := by
    rintro ⟨x, r⟩ ⟨hx, rfl : r = 0⟩
    exact ⟨⟨⟨lowN x 0 le_rfl, lowU x 0 le_rfl⟩, lowT x 0 le_rfl⟩, epos _ (hεD x hx)⟩
  obtain ⟨V', V'o, DV', clV'⟩ := normal_exists_closure_subset (hD.prod isClosed_singleton) W₀o DW
  set Y : Set (M × ℝ) := closure V' with hY
  have Yc : IsClosed Y := isClosed_closure
  set V : Set (M × ℝ) := interior Y ∩ (U ∩ f ⁻¹' interior Y) with hV
  have Vo : IsOpen V := isOpen_interior.inter (fc.isOpen_inter_preimage hU isOpen_interior)
  set G : Set (M × ℝ) := {z | z ∈ V ∧ dist (f z) (z.1, 0) < e (z.1, 0) / 8 ∧
    |z.2| < e (z.1, 0) / 8} with hG
  have Go : IsOpen G := by
    have e0c : Continuous fun z : M × ℝ => e (z.1, 0) :=
      ec.comp (continuous_fst.prodMk continuous_const)
    have c : ContinuousOn (fun z : M × ℝ =>
        max (dist (f z) (z.1, 0) - e (z.1, 0) / 8) (|z.2| - e (z.1, 0) / 8)) V := by
      refine continuous_max.comp_continuousOn (ContinuousOn.prodMk
        (ContinuousOn.sub ?_ (e0c.div_const _).continuousOn)
        (continuous_snd.abs.sub (e0c.div_const _)).continuousOn)
      have fV : ContinuousOn f V := fc.mono fun z hz => hz.2.1
      exact continuous_dist.comp_continuousOn
        (fV.prodMk (continuous_fst.prodMk continuous_const).continuousOn)
    have : G = V ∩ (fun z : M × ℝ =>
        max (dist (f z) (z.1, 0) - e (z.1, 0) / 8) (|z.2| - e (z.1, 0) / 8)) ⁻¹' Iio 0 := by
      ext z
      simp only [hG, mem_inter_iff, mem_preimage, mem_Iio, max_lt_iff, sub_neg, mem_ofPred_eq]
    rw [this]
    exact c.isOpen_inter_preimage Vo isOpen_Iio
  have DG : ∀ x ∈ D, ((x, 0) : M × ℝ) ∈ G := by
    intro x hx
    have m : ((x, 0) : M × ℝ) ∈ D ×ˢ {(0 : ℝ)} := ⟨hx, rfl⟩
    have i : ((x, 0) : M × ℝ) ∈ interior Y := interior_maximal subset_closure V'o (DV' m)
    have f0 := low_f x 0 le_rfl
    have ep : 0 < e (x, 0) := epos _ (hεD x hx)
    refine ⟨⟨i, lowU x 0 le_rfl, ?_⟩, ?_, ?_⟩
    · rw [mem_preimage, f0]
      exact i
    · rw [f0, dist_self]
      linarith
    · rw [abs_zero]
      linarith
  obtain ⟨lam, lamc, lam0, lamG, lamD⟩ : ∃ lam : M → ℝ, Continuous lam ∧ (∀ x, 0 ≤ lam x) ∧
      (∀ x r, |r| < 2 * lam x → (x, r) ∈ G) ∧ ∀ x ∈ D, 0 < lam x := by
    by_cases hne : (Gᶜ).Nonempty
    · refine ⟨fun x => infDist ((x, 0) : M × ℝ) Gᶜ / 4,
        ((continuous_infDist_pt _).comp
          (continuous_id.prodMk continuous_const)).div_const _,
        fun x => div_nonneg infDist_nonneg (by norm_num), fun x r h => ?_, fun x hx => ?_⟩
      · by_contra hn
        have h1 := infDist_le_dist_of_mem (x := ((x, 0) : M × ℝ)) (show (x, r) ∈ Gᶜ from hn)
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, zero_sub,
          abs_neg] at h1
        have := abs_nonneg r
        linarith
      · refine div_pos ?_ (by norm_num)
        exact (Go.isClosed_compl.notMem_iff_infDist_pos hne).1 (not_not.2 (DG x hx))
    · refine ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun x r _ => ?_,
        fun _ _ => one_pos⟩
      by_contra hn
      exact hne ⟨_, hn⟩
  set B : Set (M × ℝ) := {z | |z.2| < 2 * lam z.1} with hB
  have BG : B ⊆ G := fun z hz => lamG z.1 z.2 hz
  have BY : B ⊆ Y := fun z hz => interior_subset (BG hz).1.1
  have BU : B ⊆ U := fun z hz => (BG hz).1.2.1
  have YW : Y ⊆ W₀ := clV'
  have YT : Y ⊆ T := fun z hz => (YW hz).1.2
  have BT : B ⊆ T := BY.trans YT
  set σ : unitInterval → M × ℝ → M × ℝ := fun t z => (z.1, slideMap (t * lam z.1) z.2) with hσ
  set τ : unitInterval → M × ℝ → M × ℝ := fun t z => (z.1, slideInv (t * lam z.1) z.2) with hτ
  have a0 : ∀ (t : unitInterval) (x : M), 0 ≤ (t : ℝ) * lam x := fun t x =>
    mul_nonneg t.2.1 (lam0 x)
  have al : ∀ (t : unitInterval) (x : M), (t : ℝ) * lam x ≤ lam x := fun t x =>
    mul_le_of_le_one_left (lam0 x) t.2.2
  have τσ : ∀ t z, τ t (σ t z) = z := fun t z =>
    Prod.ext rfl (slideInv_slideMap (a0 t z.1) z.2)
  have στ : ∀ t z, σ t (τ t z) = z := fun t z =>
    Prod.ext rfl (slideMap_slideInv (a0 t z.1) z.2)
  have σB : ∀ t z, σ t z ≠ z → z ∈ B := fun t z h => by
    have h' : slideMap (t * lam z.1) z.2 ≠ z.2 := fun k => h (Prod.ext rfl k)
    exact (abs_lt_of_slideMap_ne h').trans_le
      (mul_le_mul_of_nonneg_left (al t z.1) zero_le_two)
  have τB : ∀ t z, τ t z ≠ z → z ∈ B := fun t z h => by
    have h' : slideInv (t * lam z.1) z.2 ≠ z.2 := fun k => h (Prod.ext rfl k)
    exact (abs_lt_of_slideInv_ne (a0 t z.1) h').trans_le
      (mul_le_mul_of_nonneg_left (al t z.1) zero_le_two)
  have σpres : ∀ (Z : Set (M × ℝ)), B ⊆ Z → ∀ t, ∀ z ∈ Z, σ t z ∈ Z := by
    intro Z hZ t z hz
    by_cases h : σ t z = z
    · rwa [h]
    refine hZ (by_contra fun k => ?_)
    have h1 : τ t (σ t z) = σ t z := not_ne_iff.1 fun c => k (τB t _ c)
    rw [τσ] at h1
    exact h h1.symm
  have τpres : ∀ (Z : Set (M × ℝ)), B ⊆ Z → ∀ t, ∀ z ∈ Z, τ t z ∈ Z := by
    intro Z hZ t z hz
    by_cases h : τ t z = z
    · rwa [h]
    refine hZ (by_contra fun k => ?_)
    have h1 : σ t (τ t z) = τ t z := not_ne_iff.1 fun c => k (σB t _ c)
    rw [στ] at h1
    exact h h1.symm
  set H : unitInterval → M × ℝ → M × ℝ := fun t y =>
    if y ∈ T then f (σ t (finv (τ t y))) else y with hH
  set K : unitInterval → M × ℝ → M × ℝ := fun t y =>
    if y ∈ T then σ t (f (τ t (finv y))) else y with hK
  have H_T : ∀ t y, y ∈ T → H t y = f (σ t (finv (τ t y))) := fun t y hy => ite_eq_left hy
  have K_T : ∀ t y, y ∈ T → K t y = σ t (f (τ t (finv y))) := fun t y hy => ite_eq_left hy
  have s1 : ∀ t y, y ∈ T → σ t (finv (τ t y)) ∈ U := fun t y hy =>
    σpres U BU t _ (finvU _ (τpres T BT t y hy))
  have s2 : ∀ t y, y ∈ T → τ t (finv y) ∈ U := fun t y hy => τpres U BU t _ (finvU y hy)
  have HT : ∀ t y, y ∈ T → H t y ∈ T := fun t y hy => by
    rw [H_T t y hy]
    exact mem_image_of_mem f (s1 t y hy)
  have KT : ∀ t y, y ∈ T → K t y ∈ T := fun t y hy => by
    rw [K_T t y hy]
    exact σpres T BT t _ (mem_image_of_mem f (s2 t y hy))
  have H_not : ∀ t y, y ∉ T → H t y = y := fun t y hy => ite_eq_right hy
  have K_not : ∀ t y, y ∉ T → K t y = y := fun t y hy => ite_eq_right hy
  have KH : ∀ t y, K t (H t y) = y := by
    intro t y
    by_cases hy : y ∈ T
    · rw [K_T t _ (HT t y hy), H_T t y hy, finv_f _ (s1 t y hy), τσ,
        f_finv _ (τpres T BT t y hy), στ]
    · rw [H_not t y hy, K_not t y hy]
  have HK : ∀ t y, H t (K t y) = y := by
    intro t y
    by_cases hy : y ∈ T
    · rw [H_T t _ (KT t y hy), K_T t y hy, τσ, finv_f _ (s2 t y hy), στ, f_finv y hy]
    · rw [K_not t y hy, H_not t y hy]
  have out : ∀ t y, y ∉ Y → H t y = y ∧ K t y = y := by
    intro t y hy
    by_cases hyT : y ∈ T
    swap
    · exact ⟨H_not t y hyT, K_not t y hyT⟩
    have τy : τ t y = y := not_ne_iff.1 fun c => hy (BY (τB t y c))
    set w := finv y with hw
    have fw : f w = y := f_finv y hyT
    have wB : w ∉ B := fun c => hy (by
      have := (BG c).1.2.2
      rw [mem_preimage, fw] at this
      exact interior_subset this)
    have σw : σ t w = w := not_ne_iff.1 fun c => wB (σB t w c)
    have τw : τ t w = w := not_ne_iff.1 fun c => wB (τB t w c)
    have σy : σ t y = y := not_ne_iff.1 fun c => hy (BY (σB t y c))
    refine ⟨?_, ?_⟩
    · rw [H_T t y hyT, τy, ← hw, σw, fw]
    · rw [K_T t y hyT, ← hw, τw, fw, σy]
  have at_c : Continuous fun q : unitInterval × (M × ℝ) => (q.1 : ℝ) * lam q.2.1 :=
    (continuous_subtype_val.comp continuous_fst).mul
      (lamc.comp (continuous_fst.comp continuous_snd))
  have rc : Continuous fun q : unitInterval × (M × ℝ) => q.2.2 :=
    continuous_snd.comp continuous_snd
  have σc : Continuous fun q : unitInterval × (M × ℝ) => σ q.1 q.2 :=
    (continuous_fst.comp continuous_snd).prodMk (rc.max
      ((((continuous_const.mul rc).div_const _).add at_c).min ((rc.div_const _).add at_c)))
  have τc : Continuous fun q : unitInterval × (M × ℝ) => τ q.1 q.2 :=
    (continuous_fst.comp continuous_snd).prodMk (rc.min
      (((continuous_const.mul (rc.sub at_c)).div_const _).max
        (continuous_const.mul (rc.sub at_c))))
  set Q : Set (unitInterval × (M × ℝ)) := Prod.snd ⁻¹' T with hQ
  have Qo : IsOpen Q := To.preimage continuous_snd
  have Hc : Continuous fun q : unitInterval × (M × ℝ) => H q.1 q.2 := by
    have hon : ContinuousOn (fun q : unitInterval × (M × ℝ) => f (σ q.1 (finv (τ q.1 q.2)))) Q := by
      have a : ContinuousOn (fun q : unitInterval × (M × ℝ) => finv (τ q.1 q.2)) Q :=
        finvc.comp τc.continuousOn fun q hq => τpres T BT q.1 _ hq
      have b : ContinuousOn (fun q : unitInterval × (M × ℝ) => σ q.1 (finv (τ q.1 q.2))) Q :=
        σc.comp_continuousOn (continuousOn_fst.prodMk a)
      exact fc.comp b fun q hq => s1 q.1 q.2 hq
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q.2 ∈ Y
    · refine (hon.continuousAt (Qo.mem_nhds (YT hq))).congr ?_
      filter_upwards [Qo.mem_nhds (show q ∈ Q from YT hq)] with p hp
      exact (H_T p.1 p.2 hp).symm
    · refine continuous_snd.continuousAt.congr ?_
      filter_upwards [(Yc.isOpen_compl.preimage continuous_snd).mem_nhds
        (show q ∈ Prod.snd ⁻¹' Yᶜ from hq)] with p hp
      exact (out p.1 p.2 hp).1.symm
  have Kc : Continuous fun q : unitInterval × (M × ℝ) => K q.1 q.2 := by
    have hon : ContinuousOn (fun q : unitInterval × (M × ℝ) => σ q.1 (f (τ q.1 (finv q.2)))) Q := by
      have a : ContinuousOn (fun q : unitInterval × (M × ℝ) => finv q.2) Q :=
        finvc.comp continuousOn_snd fun q hq => hq
      have b : ContinuousOn (fun q : unitInterval × (M × ℝ) => τ q.1 (finv q.2)) Q :=
        τc.comp_continuousOn (continuousOn_fst.prodMk a)
      have c : ContinuousOn (fun q : unitInterval × (M × ℝ) => f (τ q.1 (finv q.2))) Q :=
        fc.comp b fun q hq => s2 q.1 q.2 hq
      exact σc.comp_continuousOn (continuousOn_fst.prodMk c)
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q.2 ∈ Y
    · refine (hon.continuousAt (Qo.mem_nhds (YT hq))).congr ?_
      filter_upwards [Qo.mem_nhds (show q ∈ Q from YT hq)] with p hp
      exact (K_T p.1 p.2 hp).symm
    · refine continuous_snd.continuousAt.congr ?_
      filter_upwards [(Yc.isOpen_compl.preimage continuous_snd).mem_nhds
        (show q ∈ Prod.snd ⁻¹' Yᶜ from hq)] with p hp
      exact (out p.1 p.2 hp).2.symm
  set h := isotopyOfInverse H K KH HK Hc Kc with hh
  have hs : ∀ t y, h.slice t y = H t y := fun _ _ => rfl
  have σ0 : ∀ z, σ 0 z = z := fun z => by
    refine Prod.ext rfl ?_
    change slideMap (((0 : unitInterval) : ℝ) * lam z.1) z.2 = z.2
    rw [Icc.coe_zero, zero_mul, slideMap_zero]
  have τ0 : ∀ z, τ 0 z = z := fun z => by
    conv_lhs => rw [← σ0 z]
    exact τσ 0 z
  have H0 : ∀ y, H 0 y = y := by
    intro y
    by_cases hy : y ∈ T
    · rw [H_T 0 y hy, τ0, σ0, f_finv y hy]
    · exact H_not 0 y hy
  have low : ∀ t y, y ∈ T → (τ t y).2 ≤ 0 → H t y = f y := by
    intro t y hy hl
    have a : finv (τ t y) = τ t y :=
      finv_id _ (lowU (τ t y).1 (τ t y).2 hl) (low_f (τ t y).1 (τ t y).2 hl)
    rw [H_T t y hy, a, στ]
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Homeomorph.ext H0
  · rintro t ⟨x, r⟩ ⟨-, hr : r ≤ 0⟩
    change H t (x, r) = H 0 (x, r)
    rw [H0, low t (x, r) (lowT x r hr) ((slideInv_le _ _).trans hr), low_f x r hr]
  · intro x hx
    have ev : ∀ᶠ z in 𝓝 ((x, 0) : M × ℝ), z ∈ T ∧ z.2 < lam z.1 :=
      (To.eventually_mem (lowT x 0 le_rfl)).and
        ((isOpen_lt continuous_snd (lamc.comp continuous_fst)).eventually_mem (lamD x hx))
    refine ev.mono fun z hz => ?_
    change H 1 z = f z
    refine low 1 z hz.1 (slideInv_nonpos ?_)
    rw [Icc.coe_one, one_mul]
    exact hz.2.le
  · rintro t ⟨x, r⟩ ⟨hx : x ∈ C, -⟩
    change H t (x, r) = H 0 (x, r)
    rw [H0]
    by_cases hy : ((x, r) : M × ℝ) ∈ Y
    swap
    · exact (out t _ hy).1
    have fixN : ∀ z ∈ Y, z.1 ∈ C → f z = z := fun z hz hzC => (YW hz).1.1.1.self_of_nhds hzC
    have y' := τpres Y BY t _ hy
    have fy' := fixN _ y' hx
    have a : finv (τ t (x, r)) = τ t (x, r) := finv_id _ (YW y').1.1.2 fy'
    rw [H_T t _ (YT hy), a, στ, fixN _ hy hx]
  · intro t y
    change dist (H t y) y ≤ ε y
    refine le_trans ?_ (eε y)
    by_cases hy : y ∈ T
    swap
    · rw [H_not t y hy, dist_self]
      exact e0 y
    set y' := τ t y with hy'
    set w := finv y' with hw
    have y'T : y' ∈ T := τpres T BT t y hy
    have fw : f w = y' := f_finv _ y'T
    have lip : ∀ a b : M × ℝ, e a ≤ e b + dist a b := fun a b => by
      have := elip.le_add_mul a b
      rwa [NNReal.coe_one, one_mul] at this
    have d0 : ∀ z : M × ℝ, dist ((z.1, 0) : M × ℝ) z = |z.2| := fun z => by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, zero_sub, abs_neg]
    have b1 : dist y' y ≤ 2 / 7 * e y := by
      by_cases hm : y' = y
      · rw [hm, dist_self]
        exact mul_nonneg (by norm_num) (e0 y)
      have yB : y ∈ B := τB t y hm
      have y'B : y' ∈ B := τpres B subset_rfl t y yB
      have g := (BG yB).2.2
      have g' : |y'.2| < e (y.1, 0) / 8 := (BG y'B).2.2
      have d : dist y' y ≤ e (y.1, 0) / 4 := by
        have e1 : dist y' y = |y'.2 - y.2| := by
          rw [Prod.dist_eq, show y'.1 = y.1 from rfl, dist_self, max_eq_right dist_nonneg,
            Real.dist_eq]
        rw [e1]
        have := abs_sub y'.2 y.2
        linarith
      have l := lip (y.1, 0) y
      rw [d0] at l
      linarith
    rw [H_T t y hy, ← hy', ← hw]
    by_cases hm : σ t w = w
    · rw [hm, fw]
      exact b1.trans (by linarith [e0 y])
    have wB : w ∈ B := σB t w hm
    have w'B : σ t w ∈ B := σpres B subset_rfl t w wB
    have g := (BG wB).2.1
    have g' : dist (f (σ t w)) (w.1, 0) < e (w.1, 0) / 8 := (BG w'B).2.1
    have l := lip (w.1, 0) y'
    rw [dist_comm ((w.1, 0) : M × ℝ), ← fw] at l
    rw [fw] at l g
    have l' := lip y' y
    have t1 := dist_triangle (f (σ t w)) y' y
    have t2 := dist_triangle_right (f (σ t w)) y' (w.1, 0)
    linarith [e0 y]
  · intro S hS t y hy
    refine ⟨?_, mem_univ _⟩
    change (H t y).1 ∈ S
    by_cases hyT : y ∈ T
    swap
    · rw [H_not t y hyT]
      exact hy.1
    have y'T : τ t y ∈ T := τpres T BT t y hyT
    have wS : (finv (τ t y)).1 ∈ S := by
      refine (hS _ (finvU _ y'T)).1 ?_
      rw [f_finv _ y'T]
      exact hy.1
    rw [H_T t y hyT]
    exact (hS _ (s1 t y hyT)).2 wS

end Novikov.Collaring
