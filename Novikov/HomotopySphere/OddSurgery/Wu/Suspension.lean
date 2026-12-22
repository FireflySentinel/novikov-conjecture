module

public import Novikov.HomotopySphere.OddSurgery.Wu.Relative

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped unitInterval
open Metric (closedBall)

namespace Novikov.HomotopySphere.OddSurgery.Wu

universe u

variable {X : Type u} [TopologicalSpace X]

local notation "F" => ZMod 2

def suspensionSet (A : Set X) : Set (X × ℝ) := A ×ˢ univ ∪ univ ×ˢ {t | 1 < |t|}

def lowerSet (A : Set X) : Set (X × ℝ) := A ×ˢ univ ∪ univ ×ˢ Iio (-1)

def upperSet (A : Set X) : Set (X × ℝ) := A ×ˢ univ ∪ univ ×ˢ Ioi 1

omit [TopologicalSpace X] in
lemma lower_subset (A : Set X) : lowerSet A ⊆ suspensionSet A :=
  union_subset_union_right _ (prod_mono_right fun t (ht : t < -1) =>
    show 1 < |t| from lt_abs.2 (Or.inr (by linarith)))

omit [TopologicalSpace X] in
lemma upper_subset (A : Set X) : upperSet A ⊆ suspensionSet A :=
  union_subset_union_right _ (prod_mono_right fun t (ht : 1 < t) =>
    show 1 < |t| from lt_abs.2 (Or.inl ht))

lemma isOpen_lowerSet {A : Set X} (hA : IsOpen A) : IsOpen (lowerSet A) :=
  (hA.prod isOpen_univ).union (isOpen_univ.prod isOpen_Iio)

lemma isOpen_upperSet {A : Set X} (hA : IsOpen A) : IsOpen (upperSet A) :=
  (hA.prod isOpen_univ).union (isOpen_univ.prod isOpen_Ioi)

lemma quasiIso_lower (A : Set X) :
    (inducedMap F (⟨inclusion (subset_univ (lowerSet A)), continuous_inclusion _⟩ :
      C(lowerSet A, (univ : Set (X × ℝ))))).QuasiIso := by
  have hm (p : (univ : Set (X × ℝ))) : (p.1.1, min p.1.2 (-2)) ∈ lowerSet A :=
    Or.inr ⟨mem_univ _, (min_le_right _ _).trans_lt (by norm_num : (-2 : ℝ) < -1)⟩
  let r : C((univ : Set (X × ℝ)), lowerSet A) :=
    ⟨fun p => ⟨_, hm p⟩, ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).min continuous_const)).subtype_mk _⟩
  let c (s : I) (t : ℝ) : ℝ := (1 - (s : ℝ)) * min t (-2) + s * t
  have hc : Continuous fun q : ℝ × I => c q.2 q.1 := by
    have h : Continuous fun q : ℝ × I => (q.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h).mul (continuous_fst.min continuous_const)).add
      (h.mul continuous_fst)
  have hc0 (t : ℝ) : c 0 t = min t (-2) := by simp [c]
  have hc1 (t : ℝ) : c 1 t = t := by simp [c]
  have hlow (s : I) (t : ℝ) (ht : t < -1) : c s t < -1 := by
    have h1 : min t (-2) < -1 := (min_le_right _ _).trans_lt (by norm_num)
    rcases s.2 with ⟨hs0, hs1⟩
    simp only [c]
    rcases eq_or_lt_of_le hs1 with h | h
    · rw [h]
      linarith
    · nlinarith
  refine Homology.quasiIso_of_homotopy_inverse F _ r ?_ ?_
  · have hmem (s : I) (p : lowerSet A) : (p.1.1, c s p.1.2) ∈ lowerSet A := by
      rcases p.2 with h | h
      · exact Or.inl ⟨h.1, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, hlow s _ h.2⟩
    refine ⟨{ toFun := fun q => ⟨_, hmem q.1 q.2⟩
              continuous_toFun := ?_
              map_zero_left := fun p => Subtype.ext (Prod.ext rfl (hc0 _))
              map_one_left := fun p => Subtype.ext (Prod.ext rfl (hc1 _)) }⟩
    have h : Continuous fun q : I × lowerSet A => (q.2.1 : X × ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_fst.comp h).prodMk
      (hc.comp ((continuous_snd.comp h).prodMk continuous_fst))).subtype_mk _
  · refine ⟨{ toFun := fun q => ⟨(q.2.1.1, c q.1 q.2.1.2), mem_univ _⟩
              continuous_toFun := ?_
              map_zero_left := fun p => Subtype.ext (Prod.ext rfl (hc0 _))
              map_one_left := fun p => Subtype.ext (Prod.ext rfl (hc1 _)) }⟩
    have h : Continuous fun q : I × (univ : Set (X × ℝ)) => (q.2.1 : X × ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_fst.comp h).prodMk
      (hc.comp ((continuous_snd.comp h).prodMk continuous_fst))).subtype_mk _

lemma mem_boundaries_lowerSet (A : Set X) (d : ℕ) (z : Chains F (X × ℝ) d)
    (hz : z ∈ cycles (lowerSet A) d) : z ∈ boundaries (lowerSet A) d := by
  have hm : MapsTo (ContinuousMap.id (X × ℝ)) (lowerSet A) univ := fun _ _ => mem_univ _
  have hq : (inducedMap F (ContinuousMap.id (X × ℝ))).QuasiIso := by
    refine Homology.quasiIso_of_homotopy_inverse F _ (ContinuousMap.id _) ?_ ?_ <;>
      exact ContinuousMap.Homotopic.refl _
  refine (relIso_of_quasiIso hm hq (quasiIso_lower A) rfl).2 d z hz ?_
  rw [push_id]
  exact supported_mem_boundaries (mem_supportedIn_univ z)

def atTwo : C(X, X × ℝ) := (ContinuousMap.id X).prodMk (ContinuousMap.const X 2)

lemma atTwo_mem_upper (A : Set X) (x : X) : atTwo x ∈ upperSet A :=
  Or.inr ⟨mem_univ _, show (1 : ℝ) < 2 by norm_num⟩

lemma atTwo_mem_lower {A : Set X} {x : X} (hx : x ∈ A) : atTwo x ∈ lowerSet A :=
  Or.inl ⟨hx, mem_univ _⟩

lemma relIso_atTwo {A : Set X} (hA : IsOpen A) :
    ∃ g : C(X, suspensionSet A), (∀ x, (g x).1 = atTwo x) ∧
      MapsTo g A (Subtype.val ⁻¹' lowerSet A) ∧
      RelSurj g A (Subtype.val ⁻¹' lowerSet A) ∧ RelInj g A (Subtype.val ⁻¹' lowerSet A) := by
  let g₀ : C(X, upperSet A) :=
    ⟨fun x => ⟨atTwo x, atTwo_mem_upper A x⟩, atTwo.continuous.subtype_mk _⟩
  let j : C(upperSet A, suspensionSet A) :=
    ⟨inclusion (upper_subset A), continuous_inclusion _⟩
  let V : Set (suspensionSet A) := Subtype.val ⁻¹' lowerSet A
  have hV : IsOpen V := (isOpen_lowerSet hA).preimage continuous_subtype_val
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.inclusion (upper_subset A) ((isOpen_upperSet hA).preimage continuous_subtype_val)
  have hcover : range j ∪ V = univ := by
    refine eq_univ_of_forall fun p => ?_
    rcases p.2 with h | h
    · exact Or.inr (Or.inl h)
    · rcases lt_abs.1 (show 1 < |p.1.2| from h.2) with h' | h'
      · exact Or.inl ⟨⟨p.1, Or.inr ⟨mem_univ _, h'⟩⟩, rfl⟩
      · exact Or.inr (Or.inr ⟨mem_univ _, show p.1.2 < -1 by linarith⟩)
  obtain ⟨hs2, hi2⟩ := excision_relSurj_relInj hV hj hcover
  have hpre : j ⁻¹' V = {p : upperSet A | p.1.1 ∈ A} := by
    ext p
    constructor
    · rintro (h | h)
      · exact h.1
      · rcases p.2 with h' | h'
        · exact h'.1
        · exact absurd (show p.1.2 < -1 from h.2) (not_lt.2 (by
            have : 1 < p.1.2 := h'.2
            linarith))
    · exact fun h => Or.inl ⟨h, mem_univ _⟩
  have hm : MapsTo g₀ A (j ⁻¹' V) := fun x hx => atTwo_mem_lower hx
  let pr : C(upperSet A, X) := ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩
  let c (s : I) (t : ℝ) : ℝ := (1 - (s : ℝ)) * 2 + s * t
  have hc : Continuous fun q : ℝ × I => c q.2 q.1 := by
    have h : Continuous fun q : ℝ × I => (q.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h).mul continuous_const).add (h.mul continuous_fst)
  have hc0 (t : ℝ) : c 0 t = 2 := by simp [c]
  have hc1 (t : ℝ) : c 1 t = t := by simp [c]
  have hup (s : I) (t : ℝ) (ht : 1 < t) : 1 < c s t := by
    rcases s.2 with ⟨hs0, hs1⟩
    simp only [c]
    rcases eq_or_lt_of_le hs1 with h | h
    · rw [h]
      linarith
    · nlinarith
  have hq : (inducedMap F g₀).QuasiIso := by
    have hmem (s : I) (p : upperSet A) : (p.1.1, c s p.1.2) ∈ upperSet A := by
      rcases p.2 with h | h
      · exact Or.inl ⟨h.1, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, hup s _ h.2⟩
    refine Homology.quasiIso_of_homotopy_inverse F _ pr (ContinuousMap.Homotopic.refl _) ?_
    refine ⟨{ toFun := fun q => ⟨_, hmem q.1 q.2⟩
              continuous_toFun := ?_
              map_zero_left := fun p => Subtype.ext (Prod.ext rfl (hc0 _))
              map_one_left := fun p => Subtype.ext (Prod.ext rfl (hc1 _)) }⟩
    have h : Continuous fun q : I × upperSet A => (q.2.1 : X × ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_fst.comp h).prodMk
      (hc.comp ((continuous_snd.comp h).prodMk continuous_fst))).subtype_mk _
  let gA : C(A, j ⁻¹' V) := ⟨fun x => ⟨g₀ x.1, hm x.2⟩,
    (g₀.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hqA : (inducedMap F gA).QuasiIso := by
    have hA' (p : j ⁻¹' V) : p.1.1.1 ∈ A := by
      have h : p.1 ∈ {p : upperSet A | p.1.1 ∈ A} := hpre ▸ p.2
      exact h
    let prA : C(j ⁻¹' V, A) := ⟨fun p => ⟨p.1.1.1, hA' p⟩,
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
    refine Homology.quasiIso_of_homotopy_inverse F _ prA (ContinuousMap.Homotopic.refl _) ?_
    have hmem (s : I) (p : j ⁻¹' V) : (p.1.1.1, c s p.1.1.2) ∈ upperSet A :=
      Or.inl ⟨hA' p, mem_univ _⟩
    have hmem' (s : I) (p : j ⁻¹' V) : (⟨_, hmem s p⟩ : upperSet A) ∈ j ⁻¹' V :=
      Or.inl ⟨hA' p, mem_univ _⟩
    refine ⟨{ toFun := fun q => ⟨_, hmem' q.1 q.2⟩
              continuous_toFun := ?_
              map_zero_left := fun p =>
                Subtype.ext (Subtype.ext (Prod.ext rfl (hc0 _)))
              map_one_left := fun p =>
                Subtype.ext (Subtype.ext (Prod.ext rfl (hc1 _))) }⟩
    have h : Continuous fun q : I × (j ⁻¹' V : Set (upperSet A)) => (q.2.1.1 : X × ℝ) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    exact (((continuous_fst.comp h).prodMk
      (hc.comp ((continuous_snd.comp h).prodMk continuous_fst))).subtype_mk _).subtype_mk _
  obtain ⟨hs1, hi1⟩ := relIso_of_quasiIso hm hq hqA rfl
  refine ⟨j.comp g₀, fun _ => rfl, fun x hx => atTwo_mem_lower hx, ?_, ?_⟩
  · exact relSurj_comp (fun _ h => h) hs1 hs2
  · exact relInj_comp hm hi1 hi2

lemma mem_boundaries_suspensionSet {A : Set X} {d : ℕ}
    {z : Chains F (X × ℝ) (d + 1)} {β : Chains F (suspensionSet A) (d + 1)}
    {b : Chains F (suspensionSet A) d} (hb : b ∈ supportedIn F (Subtype.val ⁻¹' lowerSet A) d)
    (h : push F (Chains.inclusion (suspensionSet A)) d (boundary F d β + b) = boundary F d z) :
    z ∈ boundaries (suspensionSet A) (d + 1) := by
  have h1 : z - push F (Chains.inclusion (suspensionSet A)) (d + 1) β ∈
      cycles (lowerSet A) (d + 1) := by
    rw [mem_cycles_succ, map_sub, ← h, map_add, push_boundary, add_sub_cancel_left]
    exact push_supported (Chains.inclusion (suspensionSet A))
      (fun p (hp : p ∈ Subtype.val ⁻¹' lowerSet A) => hp) hb
  have h2 := add_mem
    (show z - push F (Chains.inclusion (suspensionSet A)) (d + 1) β ∈
        boundaries (suspensionSet A) (d + 1) from
      sup_le_sup_left (supportedComplex_mono (lower_subset A) (d + 1)) _
        (mem_boundaries_lowerSet A _ _ h1))
    (supported_mem_boundaries (push_inclusion_mem F (suspensionSet A) β))
  rwa [sub_add_cancel] at h2

lemma exists_push_boundary {A : Set X} {d : ℕ} {z : Chains F (X × ℝ) (d + 1)}
    (hz : z ∈ cycles (suspensionSet A) (d + 1)) :
    ∃ w ∈ cycles (Subtype.val ⁻¹' lowerSet A : Set (suspensionSet A)) d,
      push F (Chains.inclusion (suspensionSet A)) d w = boundary F d z := by
  rw [mem_cycles_succ, ← range_push_inclusion] at hz
  obtain ⟨w, hw⟩ := hz
  refine ⟨w, ?_, hw⟩
  cases d with
  | zero => exact Submodule.mem_top
  | succ d =>
    have h0 : boundary F d w = 0 := by
      refine injective_push F (Chains.inclusion (suspensionSet A)) Subtype.val_injective d ?_
      rw [push_boundary, hw, boundary_boundary, map_zero]
    rw [mem_cycles_succ, h0]
    exact zero_mem _

lemma Small.suspension {A : Set X} (hA : IsOpen A) {d : ℕ} (h : Small A d) :
    Small (suspensionSet A) (d + 1) := by
  obtain ⟨g, -, hm, hs, -⟩ := relIso_atTwo hA
  intro z hz z' hz'
  obtain ⟨w, hw, ew⟩ := exists_push_boundary hz
  obtain ⟨w', hw', ew'⟩ := exists_push_boundary hz'
  obtain ⟨x, hx, e⟩ := hs d w hw
  obtain ⟨x', hx', e'⟩ := hs d w' hw'
  have key (z : Chains F (X × ℝ) (d + 1))
      (w : Chains F (suspensionSet A) d)
      (ew : push F (Chains.inclusion (suspensionSet A)) d w = boundary F d z)
      (hw : w ∈ boundaries (Subtype.val ⁻¹' lowerSet A : Set (suspensionSet A)) d) :
      z ∈ boundaries (suspensionSet A) (d + 1) := by
    obtain ⟨β, b, hb, hβ⟩ := mem_boundaries.1 hw
    exact mem_boundaries_suspensionSet hb (hβ ▸ ew)
  rcases h x hx x' hx' with h1 | h1 | h1
  · refine Or.inl (key z w ew ?_)
    have := add_mem e (push_mem_boundaries g hm h1)
    rwa [sub_add_cancel] at this
  · refine Or.inr (Or.inl (key z' w' ew' ?_))
    have := add_mem e' (push_mem_boundaries g hm h1)
    rwa [sub_add_cancel] at this
  · refine Or.inr (Or.inr (key (z - z') (w - w') (by rw [map_sub, map_sub, ew, ew']) ?_))
    have := add_mem (sub_mem e e') (push_mem_boundaries g hm h1)
    have e1 : w - push F g d x - (w' - push F g d x') + push F g d (x - x') = w - w' := by
      rw [map_sub]
      abel
    rwa [e1] at this

lemma Vanishing.of_suspension {A : Set X} (hA : IsOpen A) {q s : ℕ} (hs : s ≤ q + 1)
    (hv : Vanishing (suspensionSet A) (q + 2) s) : Vanishing A (q + 1) s := by
  obtain ⟨g, hg, hm, -, hi⟩ := relIso_atTwo hA
  intro u hu n hn x hx
  obtain ⟨v, hvc, huv⟩ := exists_cocycle_lift hi hu
  let ι := Chains.inclusion (suspensionSet A)
  obtain ⟨w, hw⟩ := exists_factor (V := Chains F (suspensionSet A) (q + 1))
    (push F ι (q + 1)) v (by
      rw [LinearMap.ker_eq_bot.2 (injective_push F ι Subtype.val_injective _)]
      exact bot_le)
  have hwv (c : Chains F (suspensionSet A) (q + 1)) : w (push F ι (q + 1) c) = v c :=
    LinearMap.congr_fun hw c
  let Φ := coboundary F (q + 1) w
  have hΦ : IsRelCocycle (suspensionSet A) (q + 2) Φ := by
    refine isRelCocycle_of (coboundary_coboundary' _ _) fun b hb => ?_
    rw [← range_push_inclusion] at hb
    obtain ⟨b', rfl⟩ := hb
    change w (boundary F (q + 1) (push F ι (q + 2) b')) = 0
    rw [← push_boundary, hwv]
    exact hvc _ (boundary_mem_boundaries _ _ _)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨q + s, by omega⟩
  have hgx : push F ι (m + 1) (push F g (m + 1) x) ∈ cycles (lowerSet A) (m + 1) := by
    rw [mem_cycles_succ, ← push_boundary, ← push_boundary]
    exact push_supported ι (fun p (hp : p ∈ Subtype.val ⁻¹' lowerSet A) => hp)
      (push_supported g hm hx)
  obtain ⟨y, b, hb, hy⟩ := mem_boundaries.1 (mem_boundaries_lowerSet A _ _ hgx)
  have hyc : y ∈ cycles (suspensionSet A) (m + 2) := by
    rw [mem_cycles_succ]
    have e : boundary F (m + 1) y = push F ι (m + 1) (push F g (m + 1) x) - b := by
      rw [← hy, add_sub_cancel_right]
    rw [e]
    exact sub_mem (push_inclusion_mem F _ _) (supportedComplex_mono (lower_subset A) _ hb)
  have hbS : b ∈ supportedIn F (suspensionSet A) (m + 1) :=
    supportedComplex_mono (lower_subset A) _ hb
  have h0 := hv Φ hΦ (m + 2) (by omega) y hyc
  have e1 : square (q + 2 - s) (q + 2) (m + 2) Φ =
      coboundary F (m + 1) (square (q + 1 - s) (q + 1) (m + 1) w) := by
    rw [coboundary_square, show q + 1 - s + 1 = q + 2 - s by omega]
  have hwb : square (q + 1 - s) (q + 1) (m + 1) w b = 0 := by
    refine square_vanishes (lowerSet A) _ _ _ w (fun c hc => ?_) b hb
    have hcS : c ∈ supportedIn F (suspensionSet A) (q + 1) :=
      supportedComplex_mono (lower_subset A) _ hc
    rw [← range_push_inclusion] at hcS
    obtain ⟨c', rfl⟩ := hcS
    rw [hwv]
    refine hvc _ (supported_mem_boundaries ?_)
    refine Finsupp.mem_supported F c' |>.2 fun τ' hτ' t => ?_
    have h := (Finsupp.mem_supported F _).1 hc
    have hmem : ι.comp τ' ∈ (push F ι (q + 1) c').support := by
      have e : push F ι (q + 1) c' =
          Finsupp.mapDomain (fun τ => ι.comp τ) c' := by
        refine LinearMap.congr_fun (show push F ι (q + 1) =
          Finsupp.lmapDomain F F (fun τ => ι.comp τ) from Chains.hom_ext fun τ => ?_) c'
        rw [push_generator]
        exact (Finsupp.mapDomain_single).symm
      have hinj : Injective fun τ : SingularSimplex (suspensionSet A) (q + 1) => ι.comp τ :=
        fun a b h => ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun h t)
      classical
      rw [e, Finsupp.mapDomain_support_of_injective hinj]
      exact Finset.mem_image_of_mem _ hτ'
    exact h hmem t
  have h1 : square (q + 1 - s) (q + 1) (m + 1) w (push F ι (m + 1) (push F g (m + 1) x)) =
      square (q + 1 - s) (q + 1) (m + 1) u x := by
    have hwg : w ∘ₗ push F ι (q + 1) = v := hw
    have h2 := LinearMap.congr_fun (square_push ι (q + 1 - s) (q + 1) (m + 1) w)
      (push F g (m + 1) x)
    rw [hwg] at h2
    have h3 := LinearMap.congr_fun (square_push g (q + 1 - s) (q + 1) (m + 1) v) x
    exact h2.symm.trans (h3.symm.trans (square_eq_of_eq_on_cycles hu
      (fun c hc => huv c hc) hx))
  rw [e1] at h0
  change square (q + 1 - s) (q + 1) (m + 1) w (boundary F (m + 1) y) = 0 at h0
  have e2 : boundary F (m + 1) y = push F ι (m + 1) (push F g (m + 1) x) - b := by
    rw [← hy, add_sub_cancel_right]
  rw [e2, map_sub, hwb, sub_zero, h1] at h0
  exact h0

def Acyclic {Y : Type u} [TopologicalSpace Y] (A : Set Y) (d : ℕ) : Prop :=
  cycles A d ≤ boundaries A d

def Essential {Y : Type u} [TopologicalSpace Y] (A : Set Y) (d : ℕ) : Prop :=
  ∃ x ∈ cycles A d, x ∉ boundaries A d

lemma acyclic_suspension_zero (A : Set X) : Acyclic (suspensionSet A) 0 := fun z _ =>
  sup_le_sup_left (supportedComplex_mono (lower_subset A) 0) _
    (mem_boundaries_lowerSet A 0 z Submodule.mem_top)

lemma Acyclic.suspension {A : Set X} (hA : IsOpen A) {d : ℕ} (h : Acyclic A d) :
    Acyclic (suspensionSet A) (d + 1) := by
  obtain ⟨g, -, -, hs, -⟩ := relIso_atTwo hA
  obtain ⟨g', -, hm, -, -⟩ := relIso_atTwo hA
  intro z hz
  obtain ⟨w, hw, ew⟩ := exists_push_boundary hz
  obtain ⟨x, hx, e⟩ := hs d w hw
  have hwb : w ∈ boundaries (Subtype.val ⁻¹' lowerSet A : Set (suspensionSet A)) d := by
    obtain ⟨g'', -, hm'', hs'', -⟩ := relIso_atTwo hA
    obtain ⟨x'', hx'', e''⟩ := hs'' d w hw
    have := add_mem e'' (push_mem_boundaries g'' hm'' (h hx''))
    rwa [sub_add_cancel] at this
  obtain ⟨β, b, hb, hβ⟩ := mem_boundaries.1 hwb
  exact mem_boundaries_suspensionSet hb (hβ ▸ ew)

lemma Essential.suspension {A : Set X} (hA : IsOpen A) {d : ℕ} (h : Essential A d) :
    Essential (suspensionSet A) (d + 1) := by
  obtain ⟨g, -, hm, -, hi⟩ := relIso_atTwo hA
  obtain ⟨x, hx, hxn⟩ := h
  let ι := Chains.inclusion (suspensionSet A)
  have hgx : push F ι d (push F g d x) ∈ cycles (lowerSet A) d := by
    cases d with
    | zero => exact Submodule.mem_top
    | succ d =>
      rw [mem_cycles_succ, ← push_boundary, ← push_boundary]
      exact push_supported ι (fun p (hp : p ∈ Subtype.val ⁻¹' lowerSet A) => hp)
        (push_supported g hm hx)
  obtain ⟨y, b, hb, hy⟩ := mem_boundaries.1 (mem_boundaries_lowerSet A _ _ hgx)
  have ey : boundary F d y = push F ι d (push F g d x) - b := by
    rw [← hy, add_sub_cancel_right]
  refine ⟨y, ?_, fun hyb => hxn (hi d x hx ?_)⟩
  · rw [mem_cycles_succ, ey]
    exact sub_mem (push_inclusion_mem F _ _) (supportedComplex_mono (lower_subset A) _ hb)
  obtain ⟨γ, β, hβ, hγ⟩ := mem_boundaries.1 hyb
  have hbS : b ∈ supportedIn F (suspensionSet A) d :=
    supportedComplex_mono (lower_subset A) _ hb
  rw [← range_push_inclusion] at hβ hbS
  obtain ⟨β', rfl⟩ := hβ
  obtain ⟨b', rfl⟩ := hbS
  have e : push F g d x = boundary F d β' + b' := by
    refine injective_push F ι Subtype.val_injective d ?_
    rw [← hy, ← hγ, map_add, map_add, boundary_boundary, zero_add, push_boundary]
  rw [e]
  refine add_mem (boundary_mem_boundaries _ d _) (supported_mem_boundaries ?_)
  refine (Finsupp.mem_supported F b').2 fun τ hτ t => ?_
  have h := (Finsupp.mem_supported F _).1 hb
  have hmem : ι.comp τ ∈ (push F ι d b').support := by
    have e : push F ι d b' = Finsupp.mapDomain (fun r => ι.comp r) b' := by
      refine LinearMap.congr_fun (show push F ι d =
        Finsupp.lmapDomain F F (fun r => ι.comp r) from Chains.hom_ext fun r => ?_) b'
      rw [push_generator]
      exact (Finsupp.mapDomain_single).symm
    have hinj : Injective fun r : SingularSimplex (suspensionSet A) d => ι.comp r :=
      fun a b h => ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun h t)
    classical
    rw [e, Finsupp.mapDomain_support_of_injective hinj]
    exact Finset.mem_image_of_mem _ hτ
  exact h hmem t

lemma exists_suspension_iterate (K : ℕ) (C : Set X) (hC : IsClosed C) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (D : Set Y) (h : Y ≃ₜ X × (Fin K → ℝ)),
      IsClosed D ∧ h '' D = C ×ˢ closedBall 0 1 ∧
      (∀ d, Small Cᶜ d → Small Dᶜ (d + K)) ∧
      (∀ d, Essential Cᶜ d → Essential Dᶜ (d + K)) ∧
      (∀ d, (∀ e ≠ d, Acyclic Cᶜ e) → ∀ e ≠ d + K, Acyclic Dᶜ e) ∧
      ∀ q s, s ≤ q + 1 → Vanishing Dᶜ (q + 1 + K) s → Vanishing Cᶜ (q + 1) s := by
  induction K with
  | zero =>
    refine ⟨X, inferInstance, C, (Homeomorph.prodUnique X (Fin 0 → ℝ)).symm, hC, ?_,
      fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ h => h⟩
    ext p
    have h0 : p.2 ∈ closedBall (0 : Fin 0 → ℝ) 1 := by
      rw [_root_.mem_closedBall_zero_iff, Subsingleton.elim p.2 0, norm_zero]
      exact zero_le_one
    rw [mem_prod, and_iff_left h0]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · exact fun hp => ⟨p.1, hp, Prod.ext rfl (Subsingleton.elim _ _)⟩
  | succ K ih =>
    obtain ⟨Y, _, D, h, hD, himg, hsm, hes, hac, hva⟩ := ih
    let snoc : (Fin K → ℝ) × ℝ ≃ₜ (Fin (K + 1) → ℝ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun v => (Fin.init v, v (Fin.last K))
        left_inv := fun p => by simp
        right_inv := fun v => Fin.snoc_init_self v
        continuous_toFun := continuous_pi fun i => by
          induction i using Fin.lastCases with
          | last => simpa only [Fin.snoc_last] using continuous_snd
          | cast i =>
            simp only [Fin.snoc_castSucc]
            exact (continuous_apply i).comp continuous_fst
        continuous_invFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
          (continuous_apply _) }
    let h' : Y × ℝ ≃ₜ X × (Fin (K + 1) → ℝ) :=
      (h.prodCongr (Homeomorph.refl ℝ)).trans
        ((Homeomorph.prodAssoc X (Fin K → ℝ) ℝ).trans ((Homeomorph.refl X).prodCongr snoc))
    have hcompl : (D ×ˢ Icc (-1 : ℝ) 1)ᶜ = suspensionSet Dᶜ := by
      ext p
      change p ∉ D ×ˢ Icc (-1 : ℝ) 1 ↔ (p.1 ∈ Dᶜ ∧ p.2 ∈ univ) ∨ (p.1 ∈ univ ∧ 1 < |p.2|)
      rw [mem_prod, mem_Icc, ← abs_le, not_and_or, not_le]
      simp only [mem_univ, and_true, true_and, mem_compl_iff]
    have hball (v : Fin K → ℝ) (t : ℝ) :
        (Fin.snoc (α := fun _ => ℝ) v t) ∈ closedBall (0 : Fin (K + 1) → ℝ) 1 ↔
          v ∈ closedBall (0 : Fin K → ℝ) 1 ∧ |t| ≤ 1 := by
      simp only [_root_.mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one,
        Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs]
    refine ⟨Y × ℝ, inferInstance, D ×ˢ Icc (-1 : ℝ) 1, h', hD.prod isClosed_Icc, ?_, ?_, ?_, ?_,
      ?_⟩
    · ext ⟨x, v⟩
      obtain ⟨⟨w, t⟩, rfl⟩ := snoc.surjective v
      change (x, snoc (w, t)) ∈ h' '' (D ×ˢ Icc (-1 : ℝ) 1) ↔
        x ∈ C ∧ (Fin.snoc (α := fun _ => ℝ) w t) ∈ closedBall 0 1
      rw [hball]
      have key : (x, w) ∈ h '' D ↔ x ∈ C ∧ w ∈ closedBall 0 1 := by
        rw [himg, mem_prod]
      constructor
      · rintro ⟨⟨y, t'⟩, ⟨hy, ht⟩, e⟩
        have e1 : (h y).1 = x := congrArg Prod.fst e
        have e2 : snoc ((h y).2, t') = snoc (w, t) := congrArg Prod.snd e
        have e3 := snoc.injective e2
        have e4 : (h y).2 = w := congrArg Prod.fst e3
        have e5 : t' = t := congrArg Prod.snd e3
        have := key.1 ⟨y, hy, Prod.ext e1 e4⟩
        exact ⟨this.1, this.2, abs_le.2 (e5 ▸ ht)⟩
      · rintro ⟨hx, hw, ht⟩
        obtain ⟨y, hy, e⟩ := key.2 ⟨hx, hw⟩
        refine ⟨(y, t), ⟨hy, abs_le.1 ht⟩, ?_⟩
        change ((h y).1, snoc ((h y).2, t)) = (x, snoc (w, t))
        rw [e]
    · intro d hd
      rw [hcompl]
      exact (hsm d hd).suspension hD.isOpen_compl
    · intro d hd
      rw [hcompl]
      exact (hes d hd).suspension hD.isOpen_compl
    · intro d hd e he
      rw [hcompl]
      cases e with
      | zero => exact acyclic_suspension_zero _
      | succ e => exact (hac d hd e (by omega)).suspension hD.isOpen_compl
    · intro q s hs hv
      refine hva q s hs ?_
      rw [hcompl] at hv
      have e : q + 1 + (K + 1) = q + K + 2 := by omega
      rw [e] at hv
      have e' : q + 1 + K = q + K + 1 := by omega
      rw [e']
      exact hv.of_suspension hD.isOpen_compl (by omega)

end Novikov.HomotopySphere.OddSurgery.Wu
