module

public import Novikov.SmoothCobordism.Slide.InverseHandles
public import Novikov.SmoothCobordism.Fundamental.RepresentsMoves

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering Inverse

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s α β : ℕ}
  {x : c.total} {f : c.MorseFunction} {ξ : f.GradientLikeField}

namespace Inverse

theorem bijective_of_flow_back {E : Type u} [TopologicalSpace E] (p : C(E, c.total))
    (φ : C(ℝ × c.total, c.total)) (Φ : C(ℝ × E, E))
    (hΦp : ∀ t e, p (Φ (t, e)) = φ (t, p e)) (hΦ0 : ∀ e, Φ (0, e) = e) {Z X U : Set c.total}
    (hZ : ∀ y ∈ Z, ∀ t, 0 ≤ t → φ (-t, y) ∈ Z) (hX : ∀ y ∈ X, ∀ t, 0 ≤ t → φ (-t, y) ∈ X)
    (hU : ∀ y ∈ U, ∀ t, 0 ≤ t → φ (-t, y) ∈ U) {T : ℝ} (hT : 0 ≤ T)
    (R : C(p ⁻¹' X, p ⁻¹' U)) (hR : ∀ e, (R e).1 = Φ (-T, e.1))
    (S : C(p ⁻¹' U, p ⁻¹' X)) (hS : ∀ e, (S e).1 = Φ (-T, e.1))
    (hRm : MapsTo R (sublevelPair p Z X) (sublevelPair p Z U)) (n : ℕ) :
    Bijective ((Relative.inducedMap ℤ _ _ R hRm).homologyMap n) := by
  have hback : ∀ (W : Set c.total), (∀ y ∈ W, ∀ t, 0 ≤ t → φ (-t, y) ∈ W) → ∀ (t : unitInterval)
      (e : E), p e ∈ W → p (Φ (-((t : ℝ) * T), Φ (-((t : ℝ) * T), e))) ∈ W := by
    intro W hW t e he
    have h0 : 0 ≤ (t : ℝ) * T := mul_nonneg t.2.1 hT
    rw [hΦp, hΦp]
    exact hW _ (hW _ he _ h0) _ h0
  have key : ∀ (W W' : Set c.total), (∀ y ∈ W, ∀ t, 0 ≤ t → φ (-t, y) ∈ W) →
      ∀ (F : C(p ⁻¹' W, p ⁻¹' W')) (_ : ∀ e, (F e).1 = Φ (-T, e.1))
        (G : C(p ⁻¹' W', p ⁻¹' W)) (_ : ∀ e, (G e).1 = Φ (-T, e.1))
        (hF : MapsTo F (sublevelPair p Z W) (sublevelPair p Z W'))
        (hG : MapsTo G (sublevelPair p Z W') (sublevelPair p Z W))
        (z : Relative.Homology ℤ (sublevelPair p Z W) n),
      (Relative.inducedMap ℤ _ _ G hG).homologyMap n
        ((Relative.inducedMap ℤ _ _ F hF).homologyMap n z) = z := by
    intro W W' hW F hF' G hG' hF hG z
    have hGF : ∀ e, (G (F e)).1 = Φ (-T, Φ (-T, e.1)) := fun e => by rw [hG', hF']
    let H : ContinuousMap.Homotopy (ContinuousMap.id (p ⁻¹' W)) (G.comp F) :=
      { toFun := fun w => ⟨Φ (-((w.1 : ℝ) * T), Φ (-((w.1 : ℝ) * T), w.2.1)),
          hback W hW w.1 w.2.1 w.2.2⟩
        continuous_toFun := by
          have ht : Continuous fun w : unitInterval × p ⁻¹' W => -((w.1 : ℝ) * T) :=
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const).neg
          exact (Φ.continuous.comp (ht.prodMk (Φ.continuous.comp
            (ht.prodMk (continuous_subtype_val.comp continuous_snd))))).subtype_mk _
        map_zero_left := fun e => Subtype.ext <| by
          change Φ (-(((0 : unitInterval) : ℝ) * T), Φ (-(((0 : unitInterval) : ℝ) * T), e.1)) = e.1
          rw [Set.Icc.coe_zero, zero_mul, neg_zero, hΦ0, hΦ0]
        map_one_left := fun e => Subtype.ext <| by
          change Φ (-(((1 : unitInterval) : ℝ) * T), Φ (-(((1 : unitInterval) : ℝ) * T), e.1)) =
            (G (F e)).1
          rw [Set.Icc.coe_one, one_mul, hGF] }
    refine (relative_apply_comp F G (G.comp F) rfl hF hG (hG.comp hF) n z).trans ?_
    refine (LinearMap.congr_fun (relative_eq_of_homotopy (A := sublevelPair p Z W)
      (B := sublevelPair p Z W) H (fun t e he => ?_) (mapsTo_id _) (hG.comp hF) n) z).symm.trans
      (WallSurgery.Odd.relativeMap_id _ (mapsTo_id _) n z)
    exact hback Z hZ t e.1 he
  have hSm : MapsTo S (sublevelPair p Z U) (sublevelPair p Z X) := fun e he => by
    change p (S e).1 ∈ Z
    rw [hS, hΦp]
    exact hZ _ he T hT
  exact bijective_iff_has_inverse.2 ⟨(Relative.inducedMap ℤ _ _ S hSm).homologyMap n,
    key X U hX R hR S hS hRm hSm, key U X hU S hS R hR hSm hRm⟩

theorem exists_basis_of_flow_back {E π : Type u} {W : Type*} [TopologicalSpace E] [Group π]
    [MulAction π E] [ContinuousConstSMul π E] [TopologicalSpace W] (p : C(E, c.total))
    (hπ : ∀ (a : π) y, p (a • y) = p y) (φ : C(ℝ × c.total, c.total)) (Φ : C(ℝ × E, E))
    (hΦp : ∀ t e, p (Φ (t, e)) = φ (t, p e)) (hΦ0 : ∀ e, Φ (0, e) = e)
    (hΦs : ∀ (a : π) t e, Φ (t, a • e) = a • Φ (t, e)) {Z X U A : Set c.total}
    (hZ : ∀ y ∈ Z, ∀ t, 0 ≤ t → φ (-t, y) ∈ Z) (hX : ∀ y ∈ X, ∀ t, 0 ≤ t → φ (-t, y) ∈ X)
    (hU : ∀ y ∈ U, ∀ t, 0 ≤ t → φ (-t, y) ∈ U) (h0A : Z ⊆ A) (hAU : A ⊆ U)
    (hV : ∀ n, Subsingleton (Relative.Homology ℤ (sublevelPair p Z A) n)) {T : ℝ} (hT : 0 ≤ T)
    (hT₁ : ∀ y ∈ X, φ (-T, y) ∈ U) (hT₂ : ∀ y ∈ U, φ (-T, y) ∈ X) (n : ℕ) {α β : Type}
    [Fintype β]
    (b' : β → Relative.Homology ℤ (sublevelPair p A U) n)
    (hb' : Bijective (Finsupp.linearCombination ℤ fun y : π × β =>
      translateHom p hπ A U n y.1 (b' y.2)))
    (G : α → C(W, p ⁻¹' X)) (z : α → Relative.Homology ℤ (∅ : Set W) n)
    (M : α → β → MonoidAlgebra ℤ π)
    (hG : ∀ i, MapsTo (G i) (∅ : Set W) (sublevelPair p Z X))
    (hF : ∀ i (F : C(W, p ⁻¹' U)), (∀ a, (F a).1 = Φ (-T, (G i a).1)) →
      ∀ h : MapsTo F (∅ : Set W) (sublevelPair p A U),
        (Relative.inducedMap ℤ _ _ F h).homologyMap n (z i) =
          ∑ j, MonoidAlgebra.lift ℤ (Module.End ℤ _) π (translateHom p hπ A U n) (M i j) (b' j)) :
    ∃ b : β → Relative.Homology ℤ (sublevelPair p Z X) n,
      Bijective (Finsupp.linearCombination ℤ fun y : π × β =>
        translateHom p hπ Z X n y.1 (b y.2)) ∧
      ∀ i, (Relative.inducedMap ℤ _ _ (G i) (hG i)).homologyMap n (z i) =
        ∑ j, MonoidAlgebra.lift ℤ (Module.End ℤ _) π (translateHom p hπ Z X n) (M i j) (b j) := by
  have hΦc : Continuous fun y => Φ (-T, y) := Φ.continuous.comp (Continuous.prodMk_right (-T))
  have hmem : ∀ {X' U' : Set c.total}, (∀ y ∈ X', φ (-T, y) ∈ U') → ∀ e : p ⁻¹' X',
      Φ (-T, e.1) ∈ p ⁻¹' U' := fun {X' U'} h e => by
    change p (Φ (-T, e.1)) ∈ U'
    rw [hΦp]
    exact h _ e.2
  obtain ⟨R, hR⟩ : ∃ R : C(p ⁻¹' X, p ⁻¹' U), ∀ e, (R e).1 = Φ (-T, e.1) :=
    ⟨⟨fun e => ⟨Φ (-T, e.1), hmem hT₁ e⟩, (hΦc.comp continuous_subtype_val).subtype_mk _⟩,
      fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : C(p ⁻¹' U, p ⁻¹' X), ∀ e, (S e).1 = Φ (-T, e.1) :=
    ⟨⟨fun e => ⟨Φ (-T, e.1), hmem hT₂ e⟩, (hΦc.comp continuous_subtype_val).subtype_mk _⟩,
      fun _ => rfl⟩
  have hRm : MapsTo R (sublevelPair p Z X) (sublevelPair p Z U) := fun e he => by
    change p (R e).1 ∈ Z
    rw [hR, hΦp]
    exact hZ _ he T hT
  have hRb := bijective_of_flow_back p φ Φ hΦp hΦ0 hZ hX hU hT R hR S hS hRm n
  have hO := bijective_tripleOut p (Y := U) h0A hAU hV n
  let e := (LinearEquiv.ofBijective _ hRb).trans (LinearEquiv.ofBijective _ hO)
  have he : ∀ a w, e (translateHom p hπ Z X n a w) = translateHom p hπ A U n a (e w) :=
    fun a w => by
      have h₁ := translate_natural p hπ R hRm (fun a y => Subtype.ext
        (show (R (coverTranslate p hπ X a y)).1 = a • (R y).1 by
          rw [hR, hR]
          exact hΦs a (-T) y.1)) a n w
      have h₂ := translate_natural p hπ (ContinuousMap.id _) (mapsTo_enlarge p h0A)
        (fun _ _ => rfl) a n ((Relative.inducedMap ℤ _ _ R hRm).homologyMap n w)
      exact (congrArg ((tripleOut p (Y := U) h0A).homologyMap n) h₁).trans h₂
  have he' : ∀ a w, e.symm (translateHom p hπ A U n a w) =
      translateHom p hπ Z X n a (e.symm w) :=
    fun a w => e.symm_apply_eq.2 (by rw [he, e.apply_symm_apply])
  refine ⟨fun j => e.symm (b' j), bijective_orbit_transport _ _ e.symm he' b' hb', fun i => ?_⟩
  have hFm : MapsTo (R.comp (G i)) (∅ : Set W) (sublevelPair p A U) := mapsTo_empty _ _
  have hc : e ((Relative.inducedMap ℤ _ _ (G i) (hG i)).homologyMap n (z i)) =
      (Relative.inducedMap ℤ _ _ (R.comp (G i)) hFm).homologyMap n (z i) := by
    have h₁ := relative_apply_comp (G i) R (R.comp (G i)) rfl (hG i) hRm (hRm.comp (hG i)) n (z i)
    refine (congrArg ((tripleOut p (Y := U) h0A).homologyMap n) h₁).trans ?_
    exact relative_apply_comp (R.comp (G i)) (ContinuousMap.id _) _ rfl (hRm.comp (hG i))
      (mapsTo_enlarge p h0A) hFm n (z i)
  refine e.injective ?_
  rw [hc, hF i (R.comp (G i)) (fun a => hR (G i a)) hFm, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact ((lift_transport _ _ e he (M i j) (e.symm (b' j))).trans
    (congrArg _ (e.apply_symm_apply (b' j)))).symm

theorem exists_level_time (m : Marking ξ q s α β x) {g : c.MorseFunction}
    (η : g.GradientLikeField) (hηξ : η.toFun = ξ.toFun)
    (hgc : g.criticalPoints = f.criticalPoints)
    (hlow : ∀ p ∈ f.criticalPoints, f p ≤ m.value → p ∈ range m.low)
    (L : LevelCharts η (1 / 4) (ULift.{u} (Fin β))) (hL : ∀ j, L.point j = m.low j.down)
    (hε : L.ε < 1 / 32) :
    ∀ᶠ t in atTop, ∀ y, f y ≤ m.value → L.lowered (flow η (-t) y) < 1 / 4 - L.ε := by
  have hpos := L.pos
  have : CompactSpace {y : c.total | f y ≤ m.value} :=
    isCompact_iff_compactSpace.mp (isClosed_le f.contMDiff.continuous continuous_const).isCompact
  have h := eventually_forall_of_monotone (X := {y : c.total | f y ≤ m.value})
    (fun t => {y | L.lowered (flow η (-t) y.1) < 1 / 4 - L.ε})
    (fun t => isOpen_lt (L.contMDiff_lowered.continuous.comp
      ((continuous_flow_point η (-t)).comp continuous_subtype_val)) continuous_const)
    (fun s t _ hst y hy => (lowered_flow_monotone η L y.1 (neg_le_neg hst)).trans_lt hy)
    fun y => ?_
  · exact h.mono fun t ht y hy => ht ⟨y, hy⟩
  have hzero : g y.1 = 0 → ∀ᶠ t in atTop, L.lowered (flow η (-t) y.1) < 1 / 4 - L.ε := by
    intro h0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h₁ := monotone_value_flow η y.1 (neg_nonpos.mpr ht)
    change g (flow η (-t) y.1) ≤ g (flow η 0 y.1) at h₁
    rw [flow_zero, h0] at h₁
    exact ((L.lowered_le _).trans h₁).trans_lt (by linarith)
  rcases (g.mem_Icc y.1).1.eq_or_lt with h0 | h0
  · exact hzero h0.symm
  have hf1 : f y.1 < 1 := y.2.trans_lt m.value_lt_one
  have hf0 : 0 < f y.1 := lt_of_le_of_ne (f.mem_Icc _).1 fun h => h0.ne'
    ((g.eq_zero_iff _).2 ((f.eq_zero_iff _).1 h.symm))
  have hg : g y.1 ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff f g y.1).mp ⟨hf0, hf1⟩
  rcases tendsto_criticalPoint_or_tendsto_zero η hg with ⟨p, hp, ht⟩ | ht
  · have ht' := ht.comp tendsto_neg_atTop_atBot
    have hfp : f p ≤ m.value := by
      refine le_trans (le_of_tendsto ((f.contMDiff.continuous.tendsto p).comp ht')
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)) y.2
      have h₁ := monotone_value_flow_of_toFun_eq hηξ y.1 (neg_nonpos.mpr ht)
      change f (flow η (-t) y.1) ≤ f (flow η 0 y.1) at h₁
      rwa [flow_zero] at h₁
    obtain ⟨j, rfl⟩ := hlow p (hgc ▸ hp) hfp
    have h := L.lowered_point ⟨j⟩
    rw [hL] at h
    exact ((L.contMDiff_lowered.continuous.tendsto _).comp ht').eventually_lt_const h
  · exact ((ht.comp tendsto_neg_atTop_atBot).eventually_lt_const
      (show (0 : ℝ) < 1 / 4 - L.ε by linarith)).mono fun t ht => (L.lowered_le _).trans_lt ht

theorem exists_low_return (m : Marking ξ q s α β x) {g : c.MorseFunction}
    (η : g.GradientLikeField) (hηξ : η.toFun = ξ.toFun) {ε : ℝ} (hε : ε < 1 / 32)
    (hpt : ∀ y ∈ g.criticalPoints, g y < 1 / 2 → y ∈ range m.low) :
    ∀ᶠ t in atTop, ∀ y, g y ≤ 1 / 4 + ε → f (flow η (-t) y) < m.value := by
  have : CompactSpace {y : c.total | g y ≤ 1 / 4 + ε} :=
    isCompact_iff_compactSpace.mp (isClosed_le g.contMDiff.continuous continuous_const).isCompact
  have hanti : ∀ y s t, s ≤ t → f (flow η (-t) y) ≤ f (flow η (-s) y) := fun y s t hst =>
    monotone_value_flow_of_toFun_eq hηξ y (neg_le_neg hst)
  have h := eventually_forall_of_monotone (X := {y : c.total | g y ≤ 1 / 4 + ε})
    (fun t => {y | f (flow η (-t) y.1) < m.value})
    (fun t => isOpen_lt (f.contMDiff.continuous.comp
      ((continuous_flow_point η (-t)).comp continuous_subtype_val)) continuous_const)
    (fun s t _ hst y hy => (hanti y.1 s t hst).trans_lt hy) fun y => ?_
  · exact h.mono fun t ht y hy => ht ⟨y, hy⟩
  rcases (g.mem_Icc y.1).1.eq_or_lt with h0 | h0
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h₁ := hanti y.1 0 t ht
    rw [neg_zero, flow_zero, (f.eq_zero_iff _).2 ((g.eq_zero_iff _).1 h0.symm)] at h₁
    exact h₁.trans_lt m.value_pos
  have hy : g y.1 ≤ 1 / 4 + ε := y.2
  have hg : g y.1 ∈ Ioo (0 : ℝ) 1 := ⟨h0, by linarith⟩
  rcases tendsto_criticalPoint_or_tendsto_zero η hg with ⟨p, hp, ht⟩ | ht
  · have ht' := ht.comp tendsto_neg_atTop_atBot
    have hgp : g p ≤ g y.1 := by
      refine le_of_tendsto ((g.contMDiff.continuous.tendsto p).comp ht')
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => ?_)
      have h₁ := monotone_value_flow η y.1 (neg_nonpos.mpr ht)
      change g (flow η (-t) y.1) ≤ g (flow η 0 y.1) at h₁
      rwa [flow_zero] at h₁
    obtain ⟨j, rfl⟩ := hpt p hp (by linarith)
    exact ((f.contMDiff.continuous.tendsto _).comp ht').eventually_lt_const (m.apply_low_lt j)
  · have hK : IsCompact {z : c.total | m.value ≤ f z} :=
      (isClosed_le continuous_const f.contMDiff.continuous).isCompact
    obtain ⟨δ, hδ, hδK⟩ := hK.exists_forall_le' (a := (0 : ℝ))
      g.contMDiff.continuous.continuousOn fun z (hz : m.value ≤ f z) =>
        lt_of_le_of_ne (g.mem_Icc z).1 fun h => (m.value_pos.trans_le hz).ne'
          ((f.eq_zero_iff z).2 ((g.eq_zero_iff z).1 h.symm))
    refine ((ht.comp tendsto_neg_atTop_atBot).eventually_lt_const hδ).mono fun t ht => ?_
    change f (flow η (-t) y.1) < m.value
    exact not_le.mp fun h => (hδK _ h).not_gt ht

end Inverse

theorem Marking.attachingClass_eq_inducedMap [ConnectedSpace c.total] (m : Marking ξ q s α β x)
    (i : Fin α) (A : Set c.total) (h : MapsTo (m.attachingMap i) (∅ : Set (HandleSphere (q + 3)))
      (sublevelPair (coverProj c x) A (f ⁻¹' Iic m.value))) :
    m.attachingClass i A = (Relative.inducedMap ℤ _ _ (m.attachingMap i) h).homologyMap (q + 2)
      (orientedSphereClass (m.orient i)) :=
  rfl

theorem Marking.exists_belt_data [ConnectedSpace c.total] (m : Marking ξ q s α β x)
    (hord : ξ.IsOrdered) (h0 : ∀ l < q + 2, ξ.criticalOfIndex l = ∅)
    (hlow : ∀ p ∈ f.criticalPoints, f p ≤ m.value → p ∈ range m.low) :
    ∃ (φ : C(ℝ × c.total, c.total)) (Φ : C(ℝ × PathCover x, PathCover x)) (A U : Set c.total)
      (T : ℝ) (b' : Fin β → Relative.Homology ℤ (sublevelPair (coverProj c x) A U) (q + 2)),
      (∀ t e, coverProj c x (Φ (t, e)) = φ (t, coverProj c x e)) ∧ (∀ e, Φ (0, e) = e) ∧
      (∀ (a : FundamentalGroup c.total x) t e, Φ (t, a • e) = a • Φ (t, e)) ∧
      (∀ a : ℝ, ∀ y ∈ f ⁻¹' Iic a, ∀ t : ℝ, 0 ≤ t → φ (-t, y) ∈ f ⁻¹' Iic a) ∧
      (∀ y ∈ U, ∀ t : ℝ, 0 ≤ t → φ (-t, y) ∈ U) ∧ f ⁻¹' Iic 0 ⊆ A ∧ A ⊆ U ∧
      (∀ n, Subsingleton (Relative.Homology ℤ (sublevelPair (coverProj c x) (f ⁻¹' Iic 0) A) n)) ∧
      0 ≤ T ∧ (∀ y ∈ f ⁻¹' Iic m.value, φ (-T, y) ∈ U) ∧
      (∀ y ∈ U, φ (-T, y) ∈ f ⁻¹' Iic m.value) ∧
      IsPairBasis A U (q + 2) b' ∧
      ∀ (i : Fin α) (F : C(HandleSphere (q + 3), coverProj c x ⁻¹' U))
        (_ : ∀ a, (F a).1 = Φ (-T, m.liftedSphere i a))
        (hFm : MapsTo F (∅ : Set (HandleSphere (q + 3))) (sublevelPair (coverProj c x) A U)),
        (Relative.inducedMap ℤ _ _ F hFm).homologyMap (q + 2) (orientedSphereClass (m.orient i)) =
          pairSum A U (q + 2) (m.entry i) b' := by
  have := stronglyLocallyContractibleSpace_total c
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have hp : IsQuotientCoveringMap (coverProj c x) (FundamentalGroup c.total x) :=
    isQuotientCoveringMap_pathCover
  have hcov := hp.isCoveringMap
  obtain ⟨g, η, hgc, hηξ, glow, ghigh, hcritv⟩ := exists_rearranged m hord h0
  obtain ⟨Φ, hΦp, hΦ0, hΦs⟩ := exists_lift_flow (coverProj c x) hp
    ⟨fun z => flow η z.1 z.2, continuous_flow η⟩ (fun y => flow_zero η y)
  obtain ⟨L, hL, hε⟩ := nonempty_levelCharts η (1 / 4) (ι := ULift.{u} (Fin β))
    (fun j => m.low j.down) (m.low_injective.comp ULift.down_injective)
    (fun j => (glow j.down).2.1) (fun j => (glow j.down).1) (δ := 1 / 32) (by norm_num)
  have hind : ∀ j, (L.chart j).index = q + 2 := fun j => by
    have h : L.point j ∈ η.criticalOfIndex (q + 2) := by
      rw [hL]
      exact (glow j.down).2.2
    obtain ⟨_, h⟩ := h
    rw [L.index_chart]
    exact h
  have hpos := L.pos
  have hcv : ∀ y ∈ g.criticalPoints, g y = 1 / 4 ∨ g y = 3 / 4 ∨ 11 / 12 ≤ g y := by
    intro y hy
    rcases hcritv y hy with ⟨-, h⟩ | ⟨-, h⟩ | ⟨l, hl, -, -, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h ▸ eleven_div_twelve_le hl))
  have hpt : ∀ y ∈ g.criticalPoints, g y < 1 / 2 → y ∈ range m.low := by
    intro y hy h
    rcases hcritv y hy with ⟨h', -⟩ | ⟨-, h'⟩ | ⟨l, hl, -, -, h'⟩
    · exact h'
    · linarith
    · have := eleven_div_twelve_le hl
      linarith
  have hpt' : ∀ y ∈ g.criticalPoints, g y = 1 / 4 → ∃ j, L.point j = y := by
    intro y hy h
    obtain ⟨j, rfl⟩ := hpt y hy (by linarith)
    exact ⟨⟨j⟩, by rw [hL]⟩
  have h0A : f ⁻¹' Iic 0 ⊆ {y : c.total | g y < 1 / 4 - L.ε} := fun y (hy : f y ≤ 0) => by
    have h : g y = 0 := (g.eq_zero_iff y).2 ((f.eq_zero_iff y).1 (le_antisymm hy (f.mem_Icc y).1))
    change g y < 1 / 4 - L.ε
    rw [h]
    linarith
  have hAS : {y : c.total | g y < 1 / 4 - L.ε} ⊆ {y : c.total | L.lowered y < 1 / 4 - L.ε} :=
    fun y hy => (L.lowered_le y).trans_lt hy
  have hgZ : g ⁻¹' Iic 0 = f ⁻¹' Iic 0 := Set.ext fun y => by
    change g y ≤ 0 ↔ f y ≤ 0
    rw [(g.mem_Icc y).1.ge_iff_eq', (f.mem_Icc y).1.ge_iff_eq', g.eq_zero_iff, f.eq_zero_iff]
  have hV : ∀ n, Subsingleton (Relative.Homology ℤ (sublevelPair (coverProj c x) (f ⁻¹' Iic 0)
      {y | g y < 1 / 4 - L.ε}) n) := by
    rw [← hgZ]
    exact (low_level_facts (π := FundamentalGroup c.total x) η (coverProj c x) hcov L hε hcv hpt'
      (δ := L.ε) hpos hε).2
  obtain ⟨T, hT0, hT₁, hT₂⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((exists_level_time m η hηξ hgc hlow L (fun j => congrFun hL j) hε).and
      (exists_low_return m η hηξ hε hpt))).exists
  have hT₃ : ∀ y ∈ {y : c.total | L.lowered y < 1 / 4 - L.ε}, f (flow η (-T) y) ≤ m.value := by
    intro y (hy : L.lowered y < 1 / 4 - L.ε)
    have h' := (L.lowered_lt_iff y).1 (by linarith)
    exact (hT₂ _ h'.le).le
  have hfb : ∀ a : ℝ, ∀ y ∈ f ⁻¹' Iic a, ∀ t : ℝ, 0 ≤ t → flow η (-t) y ∈ f ⁻¹' Iic a := by
    intro a y hy t ht
    have h₁ := monotone_value_flow_of_toFun_eq hηξ y (neg_nonpos.mpr ht)
    change f (flow η (-t) y) ≤ f (flow η 0 y) at h₁
    rw [flow_zero] at h₁
    exact h₁.trans hy
  have hUb : ∀ y ∈ {y : c.total | L.lowered y < 1 / 4 - L.ε}, ∀ t : ℝ, 0 ≤ t →
      flow η (-t) y ∈ {y : c.total | L.lowered y < 1 / 4 - L.ε} := by
    intro y hy t ht
    have h₁ := lowered_flow_monotone η L y (neg_nonpos.mpr ht)
    change L.lowered (flow η (-t) y) ≤ L.lowered (flow η 0 y) at h₁
    rw [flow_zero] at h₁
    exact h₁.trans_lt hy
  obtain ⟨b', hb', hF⟩ := low_side m η hηξ hgc (fun j => (glow j).1) (fun i => (ghigh i).1)
    hcritv Φ hΦp hΦs L (fun j => congrFun hL j) hind hε
  obtain ⟨φ, hφ⟩ : ∃ φ : C(ℝ × c.total, c.total), ∀ t y, φ (t, y) = flow η t y :=
    ⟨⟨fun w => flow η w.1 w.2, continuous_flow η⟩, fun _ _ => rfl⟩
  have hΦp' : ∀ t e, coverProj c x (Φ (t, e)) = φ (t, coverProj c x e) :=
    fun t e => (hΦp t e).trans (hφ t _).symm
  have hfφ : ∀ a : ℝ, ∀ y ∈ f ⁻¹' Iic a, ∀ t : ℝ, 0 ≤ t → φ (-t, y) ∈ f ⁻¹' Iic a :=
    fun a y hy t ht => by
      rw [hφ]
      exact hfb a y hy t ht
  have hUφ : ∀ y ∈ {y : c.total | L.lowered y < 1 / 4 - L.ε}, ∀ t : ℝ, 0 ≤ t →
      φ (-t, y) ∈ {y : c.total | L.lowered y < 1 / 4 - L.ε} := fun y hy t ht => by
    rw [hφ]
    exact hUb y hy t ht
  have hX₁ : ∀ y ∈ f ⁻¹' Iic m.value, φ (-T, y) ∈ {y : c.total | L.lowered y < 1 / 4 - L.ε} :=
    fun y hy => by
      rw [hφ]
      exact hT₁ y hy
  have hX₂ : ∀ y ∈ {y : c.total | L.lowered y < 1 / 4 - L.ε}, φ (-T, y) ∈ f ⁻¹' Iic m.value :=
    fun y hy => by
      rw [hφ]
      exact hT₃ y hy
  exact ⟨φ, Φ, _, _, T, b', hΦp', hΦ0, hΦs, hfφ, hUφ, h0A, hAS, hV, hT0, hX₁, hX₂, hb',
    fun i => hF i T⟩

theorem Marking.exists_belt_basis [ConnectedSpace c.total] (m : Marking ξ q s α β x)
    (hord : ξ.IsOrdered) (h0 : ∀ l < q + 2, ξ.criticalOfIndex l = ∅)
    (hlow : ∀ p ∈ f.criticalPoints, f p ≤ m.value → p ∈ range m.low) :
    ∃ b : Fin β → Relative.Homology ℤ
        (sublevelPair (coverProj c x) (f ⁻¹' Iic 0) (f ⁻¹' Iic m.value)) (q + 2),
      IsPairBasis (f ⁻¹' Iic 0) (f ⁻¹' Iic m.value) (q + 2) b ∧
      ∀ i, m.attachingClass i (f ⁻¹' Iic 0) =
        pairSum (f ⁻¹' Iic 0) (f ⁻¹' Iic m.value) (q + 2) (m.entry i) b := by
  obtain ⟨φ, Φ, A, U, T, b', hΦp, hΦ0, hΦs, hfφ, hUφ, h0A, hAU, hV, hT0, hX₁, hX₂, hb', hF⟩ :=
    m.exists_belt_data hord h0 hlow
  obtain ⟨z, hz⟩ : ∃ z : Fin α → Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2),
      ∀ i, z i = orientedSphereClass (m.orient i) := ⟨_, fun _ => rfl⟩
  have hG : ∀ i, MapsTo (m.attachingMap i) (∅ : Set (HandleSphere (q + 3)))
      (sublevelPair (coverProj c x) (f ⁻¹' Iic 0) (f ⁻¹' Iic m.value)) := fun _ => mapsTo_empty _ _
  obtain ⟨b, hb, hs⟩ := exists_basis_of_flow_back (coverProj c x) coverProj_smul φ Φ hΦp hΦ0 hΦs
    (hfφ 0) (hfφ m.value) hUφ h0A hAU hV hT0 hX₁ hX₂ (q + 2) b' hb' m.attachingMap z m.entry hG
    (fun i F hFa h => by
      rw [hz]
      exact hF i F hFa h)
  refine ⟨b, hb, fun i => (m.attachingClass_eq_inducedMap i _ (hG i)).trans ?_⟩
  rw [← hz]
  exact hs i

end Novikov.SmoothCobordism.Slide
