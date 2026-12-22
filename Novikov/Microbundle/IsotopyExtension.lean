module

public import Novikov.Microbundle.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

noncomputable section

open Set Topology

namespace Novikov

universe u

theorem normalMicrobundle_isotopy_extension {W : Type u} [TopologicalSpace W] [NormalSpace W]
    {M C E : Set W} (hC : IsClosed C) (hCM : C ⊆ M) (hE : IsOpen E)
    (hCE : C ⊆ E) (f : unitInterval × E → W) (hf : IsIsotopyOfOpenEmbeddings f)
    (hf₀ : ∀ z : E, f (0, z) = z.1) (hfM : ∀ t, ∀ z : E, z.1 ∈ M → f (t, z) = z.1) :
    ∃ (E' : Set (W × ℝ)) (H : unitInterval × E' → W × ℝ),
      IsOpen E' ∧ M ×ˢ {0} ⊆ E' ∧ IsIsotopyOfOpenEmbeddings H ∧ (∀ z : E', H (0, z) = z.1) ∧
      (∀ t, ∀ z : E', z.1 ∈ M ×ˢ ({0} : Set ℝ) → H (t, z) = z.1) ∧
      (∃ N : Set (W × ℝ), IsOpen N ∧ C ×ˢ {0} ⊆ N ∧ N ⊆ E' ∧
        ∀ t, ∀ z : E', z.1 ∈ N → ∃ h : z.1.1 ∈ E, H (t, z) = (f (t, ⟨z.1.1, h⟩), z.1.2)) ∧
      (∃ K : Set W, IsClosed K ∧ K ⊆ E ∧ ∀ t, ∀ z : E', z.1.1 ∉ K → H (t, z) = z.1) ∧
      ∀ P : Set W, (∀ t, ∀ x : E, x.1 ∈ P → f (t, x) = x.1) →
        ∀ t, ∀ z : E', z.1.1 ∈ P → H (t, z) = z.1 := by
  classical
  obtain ⟨N₁, hN₁, hCN₁, hN₁E⟩ := normal_exists_closure_subset hC hE hCE
  obtain ⟨N₀, hN₀, hCN₀, hN₀N₁⟩ := normal_exists_closure_subset hC hN₁ hCN₁
  obtain ⟨φ, hφ₀, hφ₁, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    hN₁.isClosed_compl (disjoint_compl_right.mono_left hN₀N₁)
  let τ : ℝ → unitInterval → unitInterval := fun s t =>
    ⟨t * max 0 (min (s + 2) 1), mul_nonneg t.2.1 (le_max_left _ _),
      (mul_le_of_le_one_right t.2.1 (max_le zero_le_one (min_le_right _ _))).trans t.2.2⟩
  have hτc : Continuous fun w : unitInterval × ℝ => τ w.2 w.1 :=
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.max
      ((continuous_snd.add continuous_const).min continuous_const))).subtype_mk _
  have hτlow : ∀ s t, s ≤ -2 → τ s t = 0 := fun s t hs => by
    refine Subtype.ext (show (t : ℝ) * max 0 (min (s + 2) 1) = 0 from ?_)
    rw [max_eq_left ((min_le_left _ _).trans (by linarith)), mul_zero]
  have hτhigh : ∀ s t, -1 ≤ s → τ s t = t := fun s t hs => by
    refine Subtype.ext (show (t : ℝ) * max 0 (min (s + 2) 1) = t from ?_)
    rw [min_eq_right (by linarith), max_eq_right zero_le_one, mul_one]
  have hτ0 : ∀ s, τ s 0 = 0 := fun s => Subtype.ext (zero_mul _)
  let F : unitInterval × (W × ℝ) → unitInterval × (W × ℝ) := fun w =>
    if h : w.2.1 ∈ E then (w.1, (f (τ w.2.2 w.1, ⟨w.2.1, h⟩), w.2.2)) else w
  have hF : ∀ (t : unitInterval) (x : W) (s : ℝ) (h : x ∈ E),
      F (t, (x, s)) = (t, (f (τ s t, ⟨x, h⟩), s)) := fun t x s h => dite_eq_left h
  have hFlow : ∀ (t : unitInterval) (x : W) (s : ℝ), s ≤ -2 → F (t, (x, s)) = (t, (x, s)) := by
    intro t x s hs
    by_cases h : x ∈ E
    · rw [hF t x s h, hτlow s t hs, hf₀]
    · exact dite_eq_right h
  let T : (W × ℝ) ≃ₜ (W × ℝ) :=
    { toFun := fun z => (z.1, z.2 - 3 * φ z.1)
      invFun := fun z => (z.1, z.2 + 3 * φ z.1)
      left_inv := fun z => Prod.ext rfl (sub_add_cancel _ _)
      right_inv := fun z => Prod.ext rfl (add_sub_cancel_right _ _)
      continuous_toFun := continuous_fst.prodMk (continuous_snd.sub
        (continuous_const.mul (φ.continuous.comp continuous_fst)))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.add
        (continuous_const.mul (φ.continuous.comp continuous_fst))) }
  let E' : Set (W × ℝ) := univ ×ˢ Ioo (-1) 1
  have hE' : IsOpen E' := isOpen_univ.prod isOpen_Ioo
  let O : Set (unitInterval × (W × ℝ)) := univ ×ˢ (T '' E')
  have hO : IsOpen O := isOpen_univ.prod (T.isOpenMap _ hE')
  have hOmem : ∀ w ∈ O, w.2.2 + 3 * φ w.2.1 ∈ Ioo (-1 : ℝ) 1 := by
    rintro ⟨t, z⟩ ⟨-, ⟨y, hy, rfl⟩⟩
    have := hy.2
    change y.2 - 3 * φ y.1 + 3 * φ y.1 ∈ _
    rwa [sub_add_cancel]
  have hout : ∀ w ∈ O, w.2.1 ∉ N₁ → w.2.2 ≤ -2 := by
    intro w hw h
    have h1 : φ w.2.1 = 1 := hφ₁ h
    have := (hOmem w hw).2
    rw [h1] at this
    linarith
  let G : unitInterval × E → unitInterval × W := fun w => (w.1, f w)
  have hG : IsOpenEmbedding G := hf
  let O₁ : Set (unitInterval × (W × ℝ)) := {w | w.2.1 ∈ E}
  have hO₁ : IsOpen O₁ := hE.preimage (continuous_fst.comp continuous_snd)
  let j : unitInterval × (E × ℝ) → unitInterval × (W × ℝ) := Prod.map id (Prod.map Subtype.val id)
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.id.prodMap (hE.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  let k : unitInterval × (E × ℝ) → unitInterval × (W × ℝ) := fun w =>
    (w.1, (f (τ w.2.2 w.1, w.2.1), w.2.2))
  have hfc : Continuous f := continuous_snd.comp hG.continuous
  have hτk : Continuous fun w : unitInterval × (E × ℝ) => (τ w.2.2 w.1, w.2.1) :=
    (hτc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
      (continuous_fst.comp continuous_snd)
  have hkc : Continuous k :=
    continuous_fst.prodMk ((hfc.comp hτk).prodMk (continuous_snd.comp continuous_snd))
  have hki : Function.Injective k := by
    rintro ⟨t, x, s⟩ ⟨t', x', s'⟩ h
    simp only [k, Prod.mk.injEq] at h
    obtain ⟨rfl, h, rfl⟩ := h
    have : G (τ s t, x) = G (τ s t, x') := Prod.ext rfl h
    exact Prod.ext rfl (Prod.ext (Prod.mk.inj (hG.injective this)).2 rfl)
  have hko : IsOpenMap k := by
    intro U hU
    rcases isEmpty_or_nonempty E with hEe | hEn
    · have : U = ∅ := eq_empty_of_forall_notMem fun w _ => hEe.false w.2.1
      rw [this, image_empty]; exact isOpen_empty
    have : Nonempty (unitInterval × E) := ⟨(0, hEn.some)⟩
    let e := hG.toOpenPartialHomeomorph G
    let m : unitInterval × (W × ℝ) → unitInterval × W := fun w => (τ w.2.2 w.1, w.2.1)
    have hm : Continuous m :=
      (hτc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
        (continuous_fst.comp continuous_snd)
    let V : Set (unitInterval × (W × ℝ)) := m ⁻¹' range G
    have hV : IsOpen V := hG.isOpen_range.preimage hm
    let back : unitInterval × (W × ℝ) → unitInterval × (E × ℝ) := fun w =>
      (w.1, ((e.symm (m w)).2, w.2.2))
    have hback : ContinuousOn back V := by
      have he : ContinuousOn e.symm (range G) := by
        have h := e.continuousOn_symm
        rwa [show e.target = range G by simp [e]] at h
      exact continuousOn_fst.prodMk ((continuous_snd.comp_continuousOn
        (he.comp hm.continuousOn fun w hw => hw)).prodMk
          (continuous_snd.comp continuous_snd).continuousOn)
    have hGe : ∀ y ∈ range G, G (e.symm y) = y := fun y hy => by
      obtain ⟨x, rfl⟩ := hy
      exact congrArg G (hG.toOpenPartialHomeomorph_left_inv G)
    have himg : k '' U = V ∩ back ⁻¹' U := by
      ext w
      constructor
      · rintro ⟨⟨t, x, s⟩, hu, rfl⟩
        have hmk : m (k (t, x, s)) = G (τ s t, x) := rfl
        refine ⟨⟨(τ s t, x), hmk.symm⟩, ?_⟩
        have h : e.symm (m (k (t, x, s))) = (τ s t, x) := by
          rw [hmk]; exact hG.toOpenPartialHomeomorph_left_inv G
        change (t, ((e.symm (m (k (t, x, s)))).2, s)) ∈ U
        rw [h]; exact hu
      · rintro ⟨hv, hu⟩
        refine ⟨back w, hu, ?_⟩
        have h := hGe _ hv
        have h1 : (e.symm (m w)).1 = τ w.2.2 w.1 := congrArg Prod.fst h
        have h2 : f (e.symm (m w)) = w.2.1 := congrArg Prod.snd h
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        change f (τ w.2.2 w.1, (e.symm (m w)).2) = w.2.1
        rw [← h1]; exact h2
    rw [himg]
    exact hback.isOpen_inter_preimage hV hU
  have hFk : ∀ w, F (j w) = k w := fun w => hF _ _ _ w.2.1.2
  have hFO₁ : ContinuousOn F O₁ ∧ ∀ U ⊆ O₁, IsOpen U → IsOpen (F '' U) := by
    have hrange : range j = O₁ := by
      ext ⟨t, x, s⟩
      constructor
      · rintro ⟨⟨t', x', s'⟩, h⟩
        obtain ⟨-, h⟩ := Prod.mk.inj h
        obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact x'.2
      · intro h
        exact ⟨(t, ⟨x, h⟩, s), rfl⟩
    refine ⟨?_, fun U hU hUo => ?_⟩
    · rw [← hrange, ← image_univ, hj.isInducing.continuousOn_image_iff]
      exact (hkc.congr fun w => (hFk w).symm).continuousOn
    · have : F '' U = k '' (j ⁻¹' U) := by
        conv_lhs => rw [← image_preimage_eq_of_subset (hrange ▸ hU : U ⊆ range j), image_image]
        exact image_congr fun w _ => hFk w
      rw [this]
      exact hko _ (hUo.preimage hj.continuous)
  let O₂ : Set (unitInterval × (W × ℝ)) := {w | w.2.2 < -2}
  have hO₂ : IsOpen O₂ := isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
  have hFO₂ : EqOn F id O₂ := fun w hw => hFlow w.1 w.2.1 w.2.2 (le_of_lt hw)
  have hOsub : O ⊆ O₁ ∪ (O₂ ∩ {w | w.2.1 ∉ closure N₁}) := by
    intro w hw
    by_cases h : w.2.1 ∈ E
    · exact Or.inl h
    have h' : w.2.1 ∉ closure N₁ := fun h' => h (hN₁E h')
    have h1 : φ w.2.1 = 1 := hφ₁ fun h'' => h' (subset_closure h'')
    have := (hOmem w hw).2
    rw [h1] at this
    exact Or.inr ⟨show w.2.2 < -2 by linarith, h'⟩
  have hFc : ContinuousOn F O := by
    refine (hFO₁.1.union_of_isOpen (continuousOn_id.congr hFO₂) hO₁ hO₂).mono fun w hw => ?_
    exact (hOsub hw).imp id And.left
  have hfinj : ∀ (u : unitInterval) (x y : E), f (u, x) = f (u, y) → x = y := fun u x y h => by
    have : G (u, x) = G (u, y) := Prod.ext rfl h
    exact (Prod.mk.inj (hG.injective this)).2
  have hmix : ∀ w ∈ O, ∀ w' ∈ O, w.2.1 ∈ E → w'.2.1 ∉ E → F w ≠ F w' := by
    intro ⟨t, x, s⟩ hw ⟨t', x', s'⟩ hw' hx hx' h
    rw [hF t x s hx, show F (t', x', s') = (t', x', s') from dite_eq_right hx'] at h
    have ht : t = t' := congrArg Prod.fst h
    have h₁ : f (τ s t, ⟨x, hx⟩) = x' := congrArg (fun w => w.2.1) h
    have hss : s = s' := congrArg (fun w => w.2.2) h
    subst ht hss
    have hs : s ≤ -2 := hout _ hw' fun hn => hx' (hN₁E (subset_closure hn))
    rw [hτlow s t hs, hf₀] at h₁
    change x = x' at h₁
    exact hx' (h₁ ▸ hx)
  have hFi : InjOn F O := by
    intro w hw w' hw' h
    by_cases hx : w.2.1 ∈ E
    · by_cases hx' : w'.2.1 ∈ E
      · obtain ⟨t, x, s⟩ := w
        obtain ⟨t', x', s'⟩ := w'
        rw [hF t x s hx, hF t' x' s' hx'] at h
        have ht : t = t' := congrArg Prod.fst h
        have h₁ : f (τ s t, ⟨x, hx⟩) = f (τ s' t', ⟨x', hx'⟩) := congrArg (fun w => w.2.1) h
        have hss : s = s' := congrArg (fun w => w.2.2) h
        subst ht hss
        exact Prod.ext rfl (Prod.ext (congrArg Subtype.val (hfinj _ _ _ h₁)) rfl)
      · exact absurd h (hmix w hw w' hw' hx hx')
    · by_cases hx' : w'.2.1 ∈ E
      · exact absurd h.symm (hmix w' hw' w hw hx' hx)
      · rwa [show F w = w from dite_eq_right hx, show F w' = w' from dite_eq_right hx'] at h
  have hFo : ∀ U ⊆ O, IsOpen U → IsOpen (F '' U) := by
    intro U hU hUo
    have : F '' U = F '' (U ∩ O₁) ∪ (U ∩ O₂) := by
      apply Subset.antisymm
      · rintro _ ⟨w, hw, rfl⟩
        rcases hOsub (hU hw) with h | h
        · exact Or.inl ⟨w, ⟨hw, h⟩, rfl⟩
        · exact Or.inr ((hFO₂ h.1).symm ▸ ⟨hw, h.1⟩)
      · rintro w (⟨v, hv, rfl⟩ | ⟨hw, hw₂⟩)
        · exact ⟨v, hv.1, rfl⟩
        · exact ⟨w, hw, hFO₂ hw₂⟩
    rw [this]
    exact (hFO₁.2 _ inter_subset_right (hUo.inter hO₁)).union (hUo.inter hO₂)
  let P : unitInterval × E' → unitInterval × (W × ℝ) := fun w => (w.1, T w.2.1)
  have hP : IsOpenEmbedding P :=
    IsOpenEmbedding.id.prodMap (T.isOpenEmbedding.comp hE'.isOpenEmbedding_subtypeVal)
  have hPO : ∀ w, P w ∈ O := fun w => ⟨mem_univ _, w.2.1, w.2.2, rfl⟩
  let H : unitInterval × E' → W × ℝ := fun w => T.symm (F (P w)).2
  have hFfst : ∀ w, (F w).1 = w.1 := fun w => by
    by_cases h : w.2.1 ∈ E
    · simp only [F, dite_eq_left h]
    · simp only [F, dite_eq_right h]
  have hH : IsIsotopyOfOpenEmbeddings H := by
    have e : (fun w => (w.1, H w)) = Prod.map id T.symm ∘ F ∘ P := by
      funext w
      exact Prod.ext (hFfst (P w)).symm rfl
    change IsOpenEmbedding fun w => (w.1, H w)
    rw [e]
    refine ((Homeomorph.refl _).prodCongr T.symm).isOpenEmbedding.comp ?_
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hFc.comp_continuous hP.continuous hPO)
      (fun a b h => hP.injective (hFi (hPO a) (hPO b) h)) fun U hU => ?_
    rw [image_comp]
    exact hFo _ (image_subset_iff.mpr fun w _ => hPO w) (hP.isOpenMap _ hU)
  have hHfix : ∀ (t : unitInterval) (z : E'), F (t, T z.1) = (t, T z.1) → H (t, z) = z.1 := by
    intro t z h
    change T.symm (F (t, T z.1)).2 = z.1
    rw [h, T.symm_apply_apply]
  have hφC : ∀ x ∈ N₀, φ x = 0 := fun x hx => hφ₀ (subset_closure hx)
  refine ⟨E', H, hE', prod_mono (subset_univ _) (by simp), hH, fun z => ?_, fun t z hz => ?_, ?_,
    ⟨closure N₁, isClosed_closure, hN₁E, fun t z hz => ?_⟩, fun P hP t z hz => ?_⟩
  · refine hHfix 0 z ?_
    by_cases h : (T z.1).1 ∈ E
    · rw [show T z.1 = ((T z.1).1, (T z.1).2) from rfl, hF _ _ _ h, hτ0, hf₀]
    · exact dite_eq_right h
  · refine hHfix t z ?_
    by_cases h : (T z.1).1 ∈ E
    · rw [show T z.1 = ((T z.1).1, (T z.1).2) from rfl, hF _ _ _ h,
        hfM _ ⟨(T z.1).1, h⟩ hz.1]
    · exact dite_eq_right h
  · let A : Set E := {x | x.1 ∈ N₀ ∧ ∀ t, f (t, x) ∈ N₀}
    have hA : IsOpen A := by
      have hcl : IsClosed (Prod.snd '' (f ⁻¹' N₀ᶜ) : Set E) :=
        isClosedMap_snd_of_compactSpace _ (hN₀.isClosed_compl.preimage hfc)
      have e : A = Subtype.val ⁻¹' N₀ ∩ (Prod.snd '' (f ⁻¹' N₀ᶜ))ᶜ := by
        ext x
        refine and_congr Iff.rfl ⟨?_, fun h t => by_contra fun hn => h ⟨(t, x), hn, rfl⟩⟩
        rintro h ⟨⟨t, y⟩, hn, rfl⟩
        exact hn (h t)
      rw [e]
      exact (hN₀.preimage continuous_subtype_val).inter hcl.isOpen_compl
    refine ⟨(Subtype.val '' A) ×ˢ Ioo (-1) 1, (hE.isOpenMap_subtype_val _ hA).prod isOpen_Ioo,
      ?_, prod_mono (subset_univ _) Subset.rfl, fun t z hz => ?_⟩
    · rintro ⟨c, s⟩ ⟨hc, hs⟩
      rw [mem_singleton_iff] at hs
      subst hs
      refine ⟨⟨⟨c, hCE hc⟩, ⟨hCN₀ hc, fun t => ?_⟩, rfl⟩, by norm_num, by norm_num⟩
      rw [hfM t ⟨c, hCE hc⟩ (hCM hc)]
      exact hCN₀ hc
    · obtain ⟨⟨x, hx, hxz⟩, hs⟩ := hz
      have hzE : z.1.1 ∈ E := hxz ▸ x.2
      have hx' : (⟨z.1.1, hzE⟩ : E) = x := Subtype.ext hxz.symm
      refine ⟨hzE, ?_⟩
      have h0 : φ z.1.1 = 0 := hφC _ (hxz ▸ hx.1)
      have hy : φ (f (t, ⟨z.1.1, hzE⟩)) = 0 := hφC _ (hx' ▸ hx.2 t)
      have hT : T z.1 = (z.1.1, z.1.2) := by
        change (z.1.1, z.1.2 - 3 * φ z.1.1) = _
        rw [h0, mul_zero, sub_zero]
      change T.symm (F (t, T z.1)).2 = _
      rw [hT, hF _ _ _ hzE, hτhigh _ _ hs.1.le]
      change (f (t, ⟨z.1.1, hzE⟩), z.1.2 + 3 * φ (f (t, ⟨z.1.1, hzE⟩))) = _
      rw [hy, mul_zero, add_zero]
  · refine hHfix t z ?_
    have h1 : φ z.1.1 = 1 := hφ₁ fun h => hz (subset_closure h)
    refine hFlow t _ _ ?_
    rw [h1]
    linarith [z.2.2.2]
  · refine hHfix t z ?_
    by_cases h : z.1.1 ∈ E
    · rw [show T z.1 = (z.1.1, (T z.1).2) from rfl, hF _ _ _ h, hP _ ⟨z.1.1, h⟩ hz]
    · exact dite_eq_right h

end Novikov
