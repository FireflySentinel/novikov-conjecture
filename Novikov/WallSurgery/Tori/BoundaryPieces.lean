module

public import Novikov.WallSurgery.Tori.GluingLemma
public import Mathlib.Topology.LocalAtTarget

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped unitInterval NNReal

namespace Novikov.WallSurgery.Tori


theorem exists_homotopyInverse_under {A X Y : Type} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] (i : C(A, X)) (j : C(A, Y))
    (κ : A × ℝ≥0 → X) (hκ : IsOpenEmbedding κ) (hκ0 : ∀ a, κ (a, 0) = i a)
    (μ : A × ℝ≥0 → Y) (hμ : IsOpenEmbedding μ) (hμ0 : ∀ a, μ (a, 0) = j a)
    (f : C(X, Y)) (hf : ∀ a, f (i a) = j a) (g₀ : C(Y, X))
    (h₀ : (g₀.comp f).Homotopic (ContinuousMap.id X)) :
    ∃ g : C(Y, X), (∀ a, g (j a) = i a) ∧ g.Homotopic g₀ ∧ ∃ H : C(X × I, X),
      (∀ x, H (x, 0) = g (f x)) ∧ (∀ x, H (x, 1) = x) ∧ ∀ a t, H (i a, t) = i a :=
  exists_homotopyInverse_under_of_hasHEP i j (hasHEP_of_collar i κ hκ hκ0)
    (hasHEP_of_collar j μ hμ hμ0) f hf g₀ h₀

theorem exists_homotopyEquivRel_of_collar {A X Y : Type} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] (i : C(A, X)) (j : C(A, Y))
    (κ : A × ℝ≥0 → X) (hκ : IsOpenEmbedding κ) (hκ0 : ∀ a, κ (a, 0) = i a)
    (μ : A × ℝ≥0 → Y) (hμ : IsOpenEmbedding μ) (hμ0 : ∀ a, μ (a, 0) = j a)
    (e : ContinuousMap.HomotopyEquiv X Y) (hf : ∀ a, e (i a) = j a) :
    ∃ g : C(Y, X), (∀ a, g (j a) = i a) ∧
      (∃ H : C(X × I, X), (∀ x, H (x, 0) = g (e x)) ∧ (∀ x, H (x, 1) = x) ∧
        ∀ a t, H (i a, t) = i a) ∧
      ∃ K : C(Y × I, Y), (∀ y, K (y, 0) = e (g y)) ∧ (∀ y, K (y, 1) = y) ∧
        ∀ a t, K (j a, t) = j a :=
  exists_homotopyEquivRel_of_hasHEP i j (hasHEP_of_collar i κ hκ hκ0)
    (hasHEP_of_collar j μ hμ hμ0) e hf

theorem exists_homotopyEquiv_of_two_pieces {X S : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace S] [CompactSpace S] [T2Space S] (F : C(X, S)) (S₁ S₂ W : Set S)
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂) (hu : S₁ ∪ S₂ = univ)
    (hbij : BijOn F (F ⁻¹' W) W)
    (κ₁ : ↥(S₁ ∩ S₂) × ℝ≥0 → S₁) (hκ₁ : IsOpenEmbedding κ₁) (h₁₀ : ∀ a, (κ₁ (a, 0)).1 = a.1)
    (hκ₁W : ∀ p, (κ₁ p).1 ∈ W)
    (κ₂ : ↥(S₁ ∩ S₂) × ℝ≥0 → S₂) (hκ₂ : IsOpenEmbedding κ₂) (h₂₀ : ∀ a, (κ₂ (a, 0)).1 = a.1)
    (hκ₂W : ∀ p, (κ₂ p).1 ∈ W)
    (e₁ : ContinuousMap.HomotopyEquiv ↥(F ⁻¹' S₁) S₁) (he₁ : ∀ x, (e₁ x).1 = F x.1)
    (e₂ : ContinuousMap.HomotopyEquiv ↥(F ⁻¹' S₂) S₂) (he₂ : ∀ x, (e₂ x).1 = F x.1) :
    ∃ e : ContinuousMap.HomotopyEquiv X S, ∀ x, e x = F x := by
  have hFc : IsClosedMap F := F.continuous.isClosedMap
  have hFW : IsClosedMap (W.restrictPreimage F) := IsClosedMap.restrictPreimage hFc W
  have hbij' : Bijective (W.restrictPreimage F) :=
    ⟨fun a b h => Subtype.ext (hbij.injOn a.2 b.2 (congrArg Subtype.val h)), fun w => by
      obtain ⟨x, hx, e⟩ := hbij.surjOn w.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩
  let φ : F ⁻¹' W ≃ₜ W := (Equiv.ofBijective _ hbij').toHomeomorphOfContinuousClosed
    F.continuous.restrictPreimage hFW
  have hφ : ∀ w : W, F (φ.symm w).1 = w.1 := fun w =>
    congrArg Subtype.val (φ.apply_symm_apply w)
  have : CompactSpace ↥(S₁ ∩ S₂) := isCompact_iff_compactSpace.1 (hS₁.inter hS₂).isCompact
  have hEW : ∀ a : ↥(S₁ ∩ S₂), a.1 ∈ W := fun a => h₁₀ a ▸ hκ₁W (a, 0)
  let ι : C(↥(S₁ ∩ S₂), X) := ⟨fun a => (φ.symm ⟨a.1, hEW a⟩).1,
    continuous_subtype_val.comp (φ.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))⟩
  have hFι : ∀ a, F (ι a) = a.1 := fun a => hφ _
  have piece : ∀ (T : Set S) (κ : ↥(S₁ ∩ S₂) × ℝ≥0 → T),
      IsOpenEmbedding κ → (∀ p, (κ p).1 ∈ W) → (∀ a, (κ (a, 0)).1 = a.1) →
      (∀ a : ↥(S₁ ∩ S₂), a.1 ∈ T) →
      ∀ (e : ContinuousMap.HomotopyEquiv ↥(F ⁻¹' T) T), (∀ x, (e x).1 = F x.1) → IsClosed T →
      ∃ g : C(T, ↥(F ⁻¹' T)), (∀ (a : ↥(S₁ ∩ S₂)) (h : a.1 ∈ T), (g ⟨a.1, h⟩).1 = ι a) ∧
        (∃ H : C(↥(F ⁻¹' T) × I, ↥(F ⁻¹' T)), (∀ x, H (x, 0) = g (e x)) ∧
          (∀ x, H (x, 1) = x) ∧ ∀ x t, x.1 ∈ range ι → H (x, t) = x) ∧
        ∃ K : C(T × I, T), (∀ y, K (y, 0) = e (g y)) ∧ (∀ y, K (y, 1) = y) ∧
          ∀ (a : ↥(S₁ ∩ S₂)) (h : a.1 ∈ T) (t : I), K (⟨a.1, h⟩, t) = ⟨a.1, h⟩ := by
    intro T κ hκ hκW hκ0 hET e he hT
    have : CompactSpace T := isCompact_iff_compactSpace.1 hT.isCompact
    have hιT : ∀ a, ι a ∈ F ⁻¹' T := fun a => by
      change F (ι a) ∈ T
      rw [hFι]
      exact hET a
    let i' : C(↥(S₁ ∩ S₂), ↥(F ⁻¹' T)) := ⟨fun a => ⟨ι a, hιT a⟩, ι.continuous.subtype_mk hιT⟩
    let j' : C(↥(S₁ ∩ S₂), T) := ⟨fun a => ⟨a.1, hET a⟩, continuous_subtype_val.subtype_mk _⟩
    let κX : ↥(S₁ ∩ S₂) × ℝ≥0 → ↥(F ⁻¹' T) := fun p =>
      ⟨(φ.symm ⟨(κ p).1, hκW p⟩).1, by
        change F _ ∈ T
        rw [hφ]
        exact (κ p).2⟩
    have hκX : ∀ p, F (κX p).1 = (κ p).1 := fun p => hφ _
    have hκXc : Continuous κX := (continuous_subtype_val.comp (φ.symm.continuous.comp
      ((continuous_subtype_val.comp hκ.continuous).subtype_mk _))).subtype_mk _
    have hκXi : Injective κX := fun p q h => by
      have e' : (κ p).1 = (κ q).1 := by rw [← hκX p, ← hκX q, h]
      exact hκ.injective (Subtype.ext e')
    let FT : C(↥(F ⁻¹' T), T) := ⟨fun x => ⟨F x.1, x.2⟩,
      (F.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hκXo : IsOpenEmbedding κX := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap hκXc hκXi fun O hO => ?_
      have himg : κX '' O = FT ⁻¹' (κ '' O) := by
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨p, hp, Subtype.ext (hκX p).symm⟩
        · rintro ⟨p, hp, h⟩
          have h' : (κ p).1 = F x.1 := congrArg Subtype.val h
          refine ⟨p, hp, Subtype.ext (hbij.injOn ?_ ?_ ((hκX p).trans h'))⟩
          · change F (κX p).1 ∈ W
            rw [hκX]
            exact hκW p
          · change F x.1 ∈ W
            rw [← h']
            exact hκW p
      rw [himg]
      exact (hκ.isOpenMap O hO).preimage FT.continuous
    have hκX0 : ∀ a, κX (a, 0) = i' a := fun a => by
      refine Subtype.ext (congrArg (fun w : W => (φ.symm w).1) (Subtype.ext (hκ0 a)))
    have hij : ∀ a, e (i' a) = j' a := fun a => Subtype.ext ((he _).trans (hFι a))
    obtain ⟨g, hgj, ⟨H, hH0, hH1, hHa⟩, K, hK0, hK1, hKa⟩ :=
      exists_homotopyEquivRel_of_collar i' j' κX hκXo hκX0 κ hκ
        (fun a => Subtype.ext (hκ0 a)) e hij
    refine ⟨g, fun a h => congrArg Subtype.val (hgj a), ⟨H, hH0, hH1, ?_⟩,
      K, hK0, hK1, fun a h t => hKa a t⟩
    rintro x t ⟨a, ha⟩
    have hx : x = i' a := Subtype.ext ha.symm
    rw [hx, hHa]
  obtain ⟨g₁, hg₁, ⟨H₁, H₁0, H₁1, H₁a⟩, K₁, K₁0, K₁1, K₁a⟩ :=
    piece S₁ κ₁ hκ₁ hκ₁W h₁₀ (fun a => a.2.1) e₁ he₁ hS₁
  obtain ⟨g₂, hg₂, ⟨H₂, H₂0, H₂1, H₂a⟩, K₂, K₂0, K₂1, K₂a⟩ :=
    piece S₂ κ₂ hκ₂ hκ₂W h₂₀ (fun a => a.2.2) e₂ he₂ hS₂
  have glue : ∀ {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] (T₁ T₂ : Set Z),
      IsClosed T₁ → IsClosed T₂ → T₁ ∪ T₂ = univ → ∀ (a : C(T₁, Z')) (b : C(T₂, Z')),
      (∀ z (h₁ : z ∈ T₁) (h₂ : z ∈ T₂), a ⟨z, h₁⟩ = b ⟨z, h₂⟩) →
      ∃ c : C(Z, Z'), (∀ z (h : z ∈ T₁), c z = a ⟨z, h⟩) ∧ ∀ z (h : z ∈ T₂), c z = b ⟨z, h⟩ := by
    intro Z Z' _ _ T₁ T₂ h₁ h₂ hcov a b hab
    classical
    have hmem : ∀ z, z ∉ T₁ → z ∈ T₂ := fun z hz =>
      (hcov.symm ▸ mem_univ z : z ∈ T₁ ∪ T₂).resolve_left hz
    let c : Z → Z' := fun z => if h : z ∈ T₁ then a ⟨z, h⟩ else b ⟨z, hmem z h⟩
    have ca : ∀ z (h : z ∈ T₁), c z = a ⟨z, h⟩ := fun z h => dite_eq_left h
    have cb : ∀ z (h : z ∈ T₂), c z = b ⟨z, h⟩ := fun z h => by
      by_cases h' : z ∈ T₁
      · rw [ca z h', hab z h' h]
      · exact dite_eq_right h'
    have c₁ : ContinuousOn c T₁ := continuousOn_iff_continuous_domRestrict.2
      (a.continuous.congr fun z => (ca z.1 z.2).symm)
    have c₂ : ContinuousOn c T₂ := continuousOn_iff_continuous_domRestrict.2
      (b.continuous.congr fun z => (cb z.1 z.2).symm)
    have hc : Continuous c := by
      rw [← continuousOn_univ, ← hcov]
      exact c₁.union_of_isClosed c₂ h₁ h₂
    exact ⟨⟨c, hc⟩, ca, cb⟩
  have hX₁ : IsClosed (F ⁻¹' S₁) := hS₁.preimage F.continuous
  have hX₂ : IsClosed (F ⁻¹' S₂) := hS₂.preimage F.continuous
  have hXu : F ⁻¹' S₁ ∪ F ⁻¹' S₂ = univ := by rw [← preimage_union, hu, preimage_univ]
  have hιF : ∀ x : X, x ∈ F ⁻¹' S₁ → x ∈ F ⁻¹' S₂ → ∃ a, ι a = x ∧ a.1 = F x := by
    intro x h₁ h₂
    refine ⟨⟨F x, h₁, h₂⟩, hbij.injOn ?_ (hEW ⟨F x, h₁, h₂⟩) (hFι _), rfl⟩
    change F (ι _) ∈ W
    rw [hFι]
    exact hEW ⟨F x, h₁, h₂⟩
  obtain ⟨g, gg₁, gg₂⟩ := glue S₁ S₂ hS₁ hS₂ hu
    ((ContinuousMap.mk (Subtype.val : ↥(F ⁻¹' S₁) → X) continuous_subtype_val).comp g₁)
    ((ContinuousMap.mk (Subtype.val : ↥(F ⁻¹' S₂) → X) continuous_subtype_val).comp g₂)
    fun z h₁ h₂ =>
      (hg₁ ⟨z, h₁, h₂⟩ h₁).trans (hg₂ ⟨z, h₁, h₂⟩ h₂).symm
  have prodU : ∀ {Z : Type} (T₁ T₂ : Set Z), T₁ ∪ T₂ = univ →
      (Prod.fst ⁻¹' T₁ : Set (Z × I)) ∪ Prod.fst ⁻¹' T₂ = univ := fun T₁ T₂ h => by
    rw [← preimage_union, h, preimage_univ]
  obtain ⟨H, HH₁, HH₂⟩ := glue (Z := X × I) (Z' := X) (Prod.fst ⁻¹' (F ⁻¹' S₁))
    (Prod.fst ⁻¹' (F ⁻¹' S₂)) (hX₁.preimage continuous_fst) (hX₂.preimage continuous_fst)
    (prodU _ _ hXu)
    ⟨fun p => (H₁ (⟨p.1.1, p.2⟩, p.1.2)).1, continuous_subtype_val.comp (H₁.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)))⟩
    ⟨fun p => (H₂ (⟨p.1.1, p.2⟩, p.1.2)).1, continuous_subtype_val.comp (H₂.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)))⟩
    fun z h₁ h₂ => by
      obtain ⟨a, ha, -⟩ := hιF z.1 h₁ h₂
      change (H₁ (⟨z.1, h₁⟩, z.2)).1 = (H₂ (⟨z.1, h₂⟩, z.2)).1
      rw [H₁a ⟨z.1, h₁⟩ z.2 ⟨a, ha⟩, H₂a ⟨z.1, h₂⟩ z.2 ⟨a, ha⟩]
  obtain ⟨K, KK₁, KK₂⟩ := glue (Z := S × I) (Z' := S) (Prod.fst ⁻¹' S₁) (Prod.fst ⁻¹' S₂)
    (hS₁.preimage continuous_fst) (hS₂.preimage continuous_fst) (prodU _ _ hu)
    ⟨fun p => (K₁ (⟨p.1.1, p.2⟩, p.1.2)).1, continuous_subtype_val.comp (K₁.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)))⟩
    ⟨fun p => (K₂ (⟨p.1.1, p.2⟩, p.1.2)).1, continuous_subtype_val.comp (K₂.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)))⟩
    fun z h₁ h₂ => by
      change (K₁ (⟨z.1, h₁⟩, z.2)).1 = (K₂ (⟨z.1, h₂⟩, z.2)).1
      rw [K₁a ⟨z.1, h₁, h₂⟩ h₁, K₂a ⟨z.1, h₁, h₂⟩ h₂]
  have hgF₁ : ∀ x (h : x ∈ F ⁻¹' S₁), g (F x) = (g₁ (e₁ ⟨x, h⟩)).1 := fun x h => by
    rw [gg₁ (F x) h]
    exact congrArg (fun y => (g₁ y).1) (Subtype.ext (he₁ ⟨x, h⟩).symm)
  have hgF₂ : ∀ x (h : x ∈ F ⁻¹' S₂), g (F x) = (g₂ (e₂ ⟨x, h⟩)).1 := fun x h => by
    rw [gg₂ (F x) h]
    exact congrArg (fun y => (g₂ y).1) (Subtype.ext (he₂ ⟨x, h⟩).symm)
  refine ⟨{ toFun := F, invFun := g, left_inv := ?_, right_inv := ?_ }, fun _ => rfl⟩
  · refine ⟨{ toFun := fun p => H (p.2, p.1), continuous_toFun := by fun_prop,
              map_zero_left := fun x => ?_, map_one_left := fun x => ?_ }⟩
    · change H (x, 0) = g (F x)
      rcases (hXu.symm ▸ mem_univ x : x ∈ F ⁻¹' S₁ ∪ F ⁻¹' S₂) with h | h
      · rw [HH₁ (x, 0) h, hgF₁ x h]
        exact congrArg Subtype.val (H₁0 ⟨x, h⟩)
      · rw [HH₂ (x, 0) h, hgF₂ x h]
        exact congrArg Subtype.val (H₂0 ⟨x, h⟩)
    · change H (x, 1) = x
      rcases (hXu.symm ▸ mem_univ x : x ∈ F ⁻¹' S₁ ∪ F ⁻¹' S₂) with h | h
      · rw [HH₁ (x, 1) h]
        exact congrArg Subtype.val (H₁1 ⟨x, h⟩)
      · rw [HH₂ (x, 1) h]
        exact congrArg Subtype.val (H₂1 ⟨x, h⟩)
  · refine ⟨{ toFun := fun p => K (p.2, p.1), continuous_toFun := by fun_prop,
              map_zero_left := fun y => ?_, map_one_left := fun y => ?_ }⟩
    · change K (y, 0) = F (g y)
      rcases (hu.symm ▸ mem_univ y : y ∈ S₁ ∪ S₂) with h | h
      · rw [KK₁ (y, 0) h, gg₁ y h]
        exact (congrArg Subtype.val (K₁0 ⟨y, h⟩)).trans (he₁ _)
      · rw [KK₂ (y, 0) h, gg₂ y h]
        exact (congrArg Subtype.val (K₂0 ⟨y, h⟩)).trans (he₂ _)
    · change K (y, 1) = y
      rcases (hu.symm ▸ mem_univ y : y ∈ S₁ ∪ S₂) with h | h
      · rw [KK₁ (y, 1) h]
        exact congrArg Subtype.val (K₁1 ⟨y, h⟩)
      · rw [KK₂ (y, 1) h]
        exact congrArg Subtype.val (K₂1 ⟨y, h⟩)

end Novikov.WallSurgery.Tori
