module

public import Novikov.SmoothCobordism.Fundamental.Start
public import Novikov.SmoothCobordism.Fundamental.Bottom
import Novikov.SmoothCobordism.Fundamental.BirthPair
import Novikov.SmoothCobordism.Fundamental.Lowest
import Novikov.SmoothCobordism.Fundamental.Relation
import Novikov.SmoothCobordism.Fundamental.Final
import Novikov.SmoothCobordism.Slide.InverseRepresents
import Novikov.SmoothCobordism.Slide.Remove

@[expose] public section

noncomputable section

open Set Function Filter Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism.HandleHomology

namespace Novikov.SmoothCobordism.RelativeCobordism

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem MorseFunction.GradientLikeField.IsNice.reverse {f : c.MorseFunction}
    {ξ : f.GradientLikeField} (hξ : ξ.IsNice) : ξ.reverse.IsNice := by
  intro n p hp
  have hn : n ≤ k + 2 := by
    by_contra hn
    rw [ξ.reverse.criticalOfIndex_eq_empty_of_lt (not_le.1 hn)] at hp
    exact hp
  rw [ξ.criticalOfIndex_reverse hn] at hp
  have h : f p = MorseFunction.GradientLikeField.niceValue k (k + 2 - n) := hξ _ p hp
  change 1 - f p = MorseFunction.GradientLikeField.niceValue k n
  rw [h]
  unfold MorseFunction.GradientLikeField.niceValue
  rw [Nat.cast_sub hn, eq_div_iff (by positivity), sub_mul, one_mul,
    div_mul_cancel₀ _ (by positivity)]
  push_cast
  ring

theorem exists_single_handle_of_nice [ConnectedSpace c.total] {r : ℕ} (hr : 2 ≤ r)
    (hrk : r + 2 ≤ k)
    (hπ : ∀ x : V, Bijective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.contMDiff.continuous⟩ x))
    {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E] {π : Type u} [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (P : C(E, c.total)) (hP : IsQuotientCoveringMap P π)
    {f : c.MorseFunction} (ξ : f.GradientLikeField) (hnice : ξ.IsNice)
    (hlo : ∀ l < r, ξ.criticalOfIndex l = ∅) (hhi : ∀ l, k < l → ξ.criticalOfIndex l = ∅)
    (hsub : f ⁻¹' Iic (MorseFunction.GradientLikeField.niceLevel k (r + 2)) ⊆ univ)
    (ω : Relative.Homology ℤ (sublevelPair P (range c.lower)
      (f ⁻¹' Iic (MorseFunction.GradientLikeField.niceLevel k (r + 2)))) (r + 1)) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField) (p : c.total),
      (∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f x) ∧
      p ∈ η.criticalOfIndex (r + 1) ∧ g p = 1 / 4 ∧
      (∀ q ∈ g.criticalPoints, q ≠ p → g q ∈ Ioo (1 / 2 : ℝ) 1) ∧
      ∃ b : PUnit → Relative.Homology ℤ
          (sublevelPair P (range c.lower) (g ⁻¹' Iic (1 / 2))) (r + 1),
        Bijective (orbitSum P (fun g _ => hP.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩) (range c.lower)
          (g ⁻¹' Iic (1 / 2)) (r + 1) b) ∧
        (tripleIn P (A := range c.lower) (subset_univ (g ⁻¹' Iic (1 / 2)))).homologyMap (r + 1)
            (b PUnit.unit) =
          (tripleIn P (A := range c.lower) hsub).homologyMap (r + 1) ω := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, q + s + 4 = k := ⟨k - q - 4, by omega⟩
  have hlo2 : ∀ l < 2, ξ.criticalOfIndex l = ∅ := fun l hl => hlo l (by omega)
  have : PathConnectedSpace V :=
    pathConnectedSpace_lower_of_nice hnice hlo2 P hP
  have : PathConnectedSpace V' := by
    have : ConnectedSpace c.reverse.total := ‹ConnectedSpace c.total›
    exact pathConnectedSpace_lower_of_nice (c := c.reverse) (f := f.reverse) (ξ := ξ.reverse)
      hnice.reverse (fun l hl => by
        rw [ξ.criticalOfIndex_reverse (by omega)]
        exact hhi _ (by omega)) P hP
  obtain ⟨g₁, η₁, P₁, Q, hη₁, hbd₁, hc₁, -, hQ, hidx₁, hold₁, -, hdisj₁, C, hC, hCi, hCf⟩ :=
    exists_birth_pair_of_nice (r := q + 2) hr hrk hnice hlo hhi
  have hlow₁ : ∀ l < q + 2, η₁.criticalOfIndex l = ∅ := by
    intro l hl
    refine eq_empty_of_forall_notMem fun y hy => ?_
    rcases (hidx₁ y l).1 hy with h | ⟨-, h⟩ | ⟨-, h⟩
    · rw [hlo l hl] at h
      exact h
    · omega
    · omega
  have hQ3 : Q ∈ η₁.criticalOfIndex (q + 3) := (hidx₁ Q _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hold2 : ∀ y ∈ η₁.criticalOfIndex (q + 2), y ∈ ξ.criticalOfIndex (q + 2) := by
    intro y hy
    rcases (hidx₁ y _).1 hy with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · omega
    · omega
  obtain ⟨α, β, ζ, m, hζidx, hmv, -, t, hvt, htv, heqζ⟩ :=
    Slide.exists_marking_of_nice_eqOn η₁ hη₁ (r := q) (s := s) hs Q (fun y => y = Q)
      fun y _ hy p hp => by
        rw [hy]
        exact hdisj₁ p (hold2 p hp)
  obtain ⟨i₀, hi₀⟩ : Q ∈ range m.high := by
    rw [m.range_high, hζidx]
    exact hQ3
  have hζ : ζ.IsNice := fun n p hp => hη₁ n p (hζidx n ▸ hp)
  have hlowζ : ∀ l < q + 2, ζ.criticalOfIndex l = ∅ := fun l hl => (hζidx l).trans (hlow₁ l hl)
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have := Slide.Inverse.stronglyLocallyContractibleSpace_total c
  have : SimplyConnectedSpace (Novikov.Fibering.PathCover Q) :=
    Novikov.Fibering.simplyConnectedSpace_pathCover
  have hcovQ : IsCoveringMap (Slide.Inverse.coverProj c Q) :=
    (Novikov.Fibering.isQuotientCoveringMap_pathCover (x₀ := Q)).isCoveringMap
  have : LocallyPathConnectedSpace c.total := HandleSlide.locallyPathConnected_total c
  have : LocallyPathConnectedSpace (Novikov.Fibering.PathCover Q) :=
    Slide.locallyPathConnectedSpace_of_isLocalHomeomorph hcovQ.isLocalHomeomorph
  have : LocallyPathConnectedSpace E :=
    Slide.locallyPathConnectedSpace_of_isLocalHomeomorph hP.isCoveringMap.isLocalHomeomorph
  obtain ⟨e₀, he₀⟩ := hP.surjective Q
  let a₀ : Novikov.Fibering.PathCover Q := ⟨Q, .refl Q⟩
  obtain ⟨h, ⟨h0, hh⟩, -⟩ := hP.isCoveringMap.existsUnique_continuousMap_lifts
    (Slide.Inverse.coverProj c Q) a₀ e₀ he₀
  obtain ⟨h', ⟨h'0, hh'⟩, -⟩ := hcovQ.existsUnique_continuousMap_lifts P e₀ a₀ he₀.symm
  have hPh : ∀ a, P (h a) = Slide.Inverse.coverProj c Q a := fun a => congrFun hh a
  have hPh' : ∀ e, Slide.Inverse.coverProj c Q (h' e) = P e := fun e => congrFun hh' e
  have hhh : ∀ e, h (h' e) = e := by
    have key := hP.isCoveringMap.eq_of_comp_eq (h.continuous.comp h'.continuous) continuous_id
      (funext fun e => (hPh _).trans (hPh' e)) e₀ (by
        change h (h' e₀) = e₀
        rw [h'0, h0])
    exact congrFun key
  have hm' : MapsTo (fun a => (⟨h a, mem_univ _⟩ : P ⁻¹' (univ : Set c.total)))
      (Slide.Inverse.coverProj c Q ⁻¹' range c.lower) (sublevelPair P (range c.lower) univ) :=
    fun a ha => by
      change P (h a) ∈ range c.lower
      rw [hPh]
      exact ha
  let M : Set c.total := f ⁻¹' Iic (MorseFunction.GradientLikeField.niceLevel k (q + 2 + 2))
  let val : C(P ⁻¹' M, E) := ⟨Subtype.val, continuous_subtype_val⟩
  have hvalm : MapsTo val (sublevelPair P (range c.lower) M) (P ⁻¹' range c.lower) :=
    fun a ha => ha
  have h'm : MapsTo h' (P ⁻¹' range c.lower) (Slide.Inverse.coverProj c Q ⁻¹' range c.lower) :=
    fun e he => by
      change Slide.Inverse.coverProj c Q (h' e) ∈ range c.lower
      rw [hPh']
      exact he
  let ω₀ := (Relative.inducedMap ℤ _ _ val hvalm).homologyMap (q + 2 + 1) ω
  let z := (Relative.inducedMap ℤ _ _ h' h'm).homologyMap (q + 2 + 1) ω₀
  have hzω : (Relative.inducedMap ℤ _ _ (⟨fun a => ⟨h a, mem_univ _⟩,
      h.continuous.subtype_mk _⟩ : C(Novikov.Fibering.PathCover Q,
        P ⁻¹' (univ : Set c.total))) hm').homologyMap (q + 2 + 1) z =
      (tripleIn P (A := range c.lower) hsub).homologyMap (q + 2 + 1) ω := by
    let hu : C(Novikov.Fibering.PathCover Q, P ⁻¹' (univ : Set c.total)) :=
      ⟨fun a => ⟨h a, mem_univ _⟩, h.continuous.subtype_mk _⟩
    have h1 : MapsTo (hu.comp h') (P ⁻¹' range c.lower)
        (sublevelPair P (range c.lower) univ) := hm'.comp h'm
    have a1 : (Relative.inducedMap ℤ _ _ hu hm').homologyMap (q + 2 + 1) z =
        (Relative.inducedMap ℤ _ _ (hu.comp h') h1).homologyMap (q + 2 + 1) ω₀ :=
      HandleHomology.relative_apply_comp h' hu (hu.comp h') rfl h'm hm' h1 _ ω₀
    rw [a1]
    exact HandleHomology.relative_apply_comp val (hu.comp h') (stepMap P hsub)
      (ContinuousMap.ext fun a => Subtype.ext (hhh a.1)) hvalm h1 (mapsTo_stepMap P hsub) _ ω
  obtain ⟨u, e, he, hze⟩ := Slide.exists_represents hζ hlowζ m hmv z
  have hQg : Q ∈ g₁.criticalPoints := hQ3.1
  have hQv : g₁ Q = MorseFunction.GradientLikeField.niceValue k (q + 3) := hη₁ _ _ hQ3
  have hQf : Q ∉ f.criticalPoints := hQ
  have hfree : ∀ y ∈ g₁.criticalPoints, ¬Rearrange.Link η₁ y Q := by
    intro y hy hl
    have hlt := hη₁.isOrdered (η₁.index y hy) (q + 3) y Q ⟨hy, rfl⟩ hQ3 hl.2.2.1 (by
      obtain ⟨-, -, -, w, hw, hb, ht⟩ := hl
      exact ⟨w, (Rearrange.mem_rightHandSet_iff η₁ hw hy).2 hb,
        (Rearrange.mem_leftHandSet_iff η₁ hw hQg).2 ht⟩)
    have h2 : ¬η₁.index y hy < q + 2 := fun h =>
      (hlow₁ _ h).le (show y ∈ η₁.criticalOfIndex (η₁.index y hy) from ⟨hy, rfl⟩)
    have h3 : y ∈ η₁.criticalOfIndex (q + 2) := ⟨hy, by omega⟩
    obtain ⟨-, -, -, w, hw, hb, ht⟩ := hl
    exact disjoint_left.1 (hdisj₁ y (hold2 y h3))
      ((Rearrange.mem_rightHandSet_iff η₁ hw hy).2 hb)
      ((Rearrange.mem_leftHandSet_iff η₁ hw hQg).2 ht)
  have he0 : e i₀ = 0 := by
    refine Slide.Marking.coreClass_eq_zero (ζ := ζ) (η := η₁) m i₀ (t := t) hvt ?_ ?_ ?_ ?_ ?_ hC
      hCi hCf ?_ (he i₀)
    · rw [hi₀, hQv]
      exact htv
    · intro y hy hv
      rw [hζ.value_eq hy, hmv] at hv
      have h1 : ζ.index y hy < q + 3 := Slide.niceValue_strictMono.lt_iff_lt.1
        (hv.2.trans_lt htv)
      exact lt_irrefl _ (hv.1.trans_lt ((MorseFunction.GradientLikeField.niceValue_lt_niceLevel
        _).trans_le (MorseFunction.GradientLikeField.niceLevel_strictMono.monotone (by omega))))
    · intro y hy
      exact heqζ y fun h => (h.2.trans_le hy).false
    · intro y hy hl
      rw [hi₀] at hl
      have h1 := ζ.value_lt_of_link hl
      rw [hQv, hζ.value_eq hy] at h1
      have h2 : ζ.index y hy < q + 3 := Slide.niceValue_strictMono.lt_iff_lt.1 h1
      rw [hmv, hζ.value_eq hy]
      exact (MorseFunction.GradientLikeField.niceValue_lt_niceLevel _).trans_le
        (MorseFunction.GradientLikeField.niceLevel_strictMono.monotone (by omega))
    · rw [hi₀]
      exact hfree
    · intro p hp y hy hyl
      rw [hi₀] at hyl
      rw [← (hold₁ p hp).2] at hy
      have hpg : p ∈ g₁.criticalPoints := hc₁ ▸ Or.inl hp
      have hpQ : p ≠ Q := fun h => hQf (h ▸ hp)
      have h1 := Slide.le_apply_of_mem_rightHandSet' η₁ hy
      have h2 := Slide.apply_le_of_mem_leftHandSet' η₁ hyl
      have hyI : g₁ y ∈ Ioo (0 : ℝ) 1 :=
        ⟨(Rearrange.mem_Ioo_of_mem_criticalPoints hpg).1.trans_le h1,
          h2.trans_lt (Rearrange.mem_Ioo_of_mem_criticalPoints hQg).2⟩
      exact hfree p hpg ⟨hpg, hQg, hpQ, y, hyI,
        (Rearrange.mem_rightHandSet_iff η₁ hyI hpg).1 hy,
        (Rearrange.mem_leftHandSet_iff η₁ hyI hQg).1 hyl⟩
  let a : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total Q) := Function.update u i₀ 0
  have ha0 : a i₀ = 0 := Function.update_self _ _ _
  have hrep : m.Represents (Pi.single i₀ 1 + a) z := by
    refine ⟨e, he, hze.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
    change Slide.coverTerm _ _ (u j) (e j) = Slide.coverTerm _ _ ((Pi.single i₀ 1 + a : Fin α →
      MonoidAlgebra ℤ (FundamentalGroup c.total Q)) j) (e j)
    by_cases hj : j = i₀
    · have h0 : ∀ v, Slide.coverTerm (x := Q) {y | g₁ y ≤ m.value} (q + 3) v 0 = 0 := fun v =>
        Finset.sum_eq_zero fun γ _ => by
          change v.coeff γ • Slide.coverAct (x := Q) {y | g₁ y ≤ m.value} (q + 3) γ 0 = 0
          rw [map_zero]
          exact smul_zero _
      rw [hj, he0, h0, h0]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hj, zero_add]
      exact congrArg (Slide.coverTerm _ _ · (e j)) (Function.update_of_ne hj _ _).symm
  have hreg : ∀ p ∈ g₁.criticalPoints, g₁ p ≠ m.value := fun p hp => by
    rw [hmv]
    exact hζ.ne_niceLevel hp _
  have hsep : ∀ p ∈ g₁.criticalPoints, g₁ p < m.value ↔ p ∈ ζ.criticalOfIndex (q + 2) := by
    intro p hp
    rw [hmv]
    constructor
    · intro h
      refine ⟨hp, ?_⟩
      have h1 : ¬ζ.index p hp < q + 2 := fun h' =>
        (hlowζ _ h').le (show p ∈ ζ.criticalOfIndex (ζ.index p hp) from ⟨hp, rfl⟩)
      have h2 : ¬q + 3 ≤ ζ.index p hp := fun h' => by
        rw [hζ.value_eq hp] at h
        refine absurd h (not_lt.2
          ((MorseFunction.GradientLikeField.niceLevel_lt_niceValue _).le.trans ?_))
        exact Slide.niceValue_strictMono.monotone h'
      omega
    · intro h
      rw [hζ _ p h]
      exact MorseFunction.GradientLikeField.niceValue_lt_niceLevel (q + 2)
  have hrel : ∀ b, m.entry i₀ b + ∑ j, a j * m.entry j b = 0 := by
    have h2 := m.vecMul_entry_of_represents hζ.isOrdered hlowζ (fun p hp h => by
      have h' := (hsep p hp).1 (lt_of_le_of_ne h (hreg p hp))
      rwa [← m.range_low] at h') hrep
    intro b
    have h3 := congrFun h2 b
    change ∑ j, (Pi.single i₀ 1 + a : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total Q)) j *
      m.entry j b = 0 at h3
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] at h3
    rwa [Finset.sum_eq_single i₀ (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul] at h3
  obtain ⟨g₂, η₂, m₂, hc₂, hbd₂, hidx₂, ho₂, hhigh₂, hsep₂, hreg₂, hrow₂, hR₂⟩ :=
    exists_marking_add_rows hπ m hζ.isOrdered hlowζ hsep hreg i₀ a ha0
  have hrep₂ := hR₂ z hrep
  obtain ⟨g₃, η₃, hc₃, hη₃, hidx₃, hnice₃, -, hbd₃⟩ := η₂.exists_nice ho₂
  have : Nonempty m₂.level.manifold := ⟨m₂.sphere i₀ m₂.spherePoint⟩
  have hv : MorseFunction.GradientLikeField.niceLevel k (q + 3) ∈ Ioo (0 : ℝ) 1 :=
    hmv ▸ ⟨m.value_pos, m.value_lt_one⟩
  obtain ⟨m₃, hv₃, -, hhigh₃, he₃, hpres, -⟩ :=
    HandleSlide.exists_marking_transport_represents m₂ hη₃ hidx₃ hv fun p hp => by
      have hp₃ : p ∈ g₃.criticalPoints := hc₃.symm ▸ hp
      rcases eq_or_ne (η₂.index p hp) (q + 2) with h | h
      · have hmem : p ∈ η₂.criticalOfIndex (q + 2) := ⟨hp, h⟩
        refine Or.inl ⟨(hsep₂ p hp).2 hmem, ?_⟩
        rw [hnice₃ _ p ((hidx₃ (q + 2)).symm ▸ hmem)]
        exact MorseFunction.GradientLikeField.niceValue_lt_niceLevel (q + 2)
      · have hmem : p ∈ η₂.criticalOfIndex (η₂.index p hp) := ⟨hp, rfl⟩
        have hge : q + 3 ≤ η₂.index p hp := by
          have h' : ¬η₂.index p hp < q + 2 := fun h' => by
            rw [hidx₂, hlowζ _ h'] at hmem
            exact hmem
          omega
        refine Or.inr ⟨lt_of_le_of_ne (not_lt.1 fun h' => h ?_) (hreg₂ p hp).symm, ?_⟩
        · obtain ⟨_, e⟩ := (hsep₂ p hp).1 h'
          exact e
        rw [hnice₃ _ p ((hidx₃ _).symm ▸ hmem)]
        exact (MorseFunction.GradientLikeField.niceLevel_lt_niceValue (q + 3)).trans_le
          (Slide.niceValue_strictMono.monotone hge)
  have hrep₃ : m₃.Represents (Pi.single i₀ 1) z := hpres.1 _ _ hrep₂
  have hidx₃' : ∀ l, η₃.criticalOfIndex l = ζ.criticalOfIndex l := fun l =>
    (hidx₃ l).trans (hidx₂ l)
  have hlow₃ : ∀ l < q + 2, η₃.criticalOfIndex l = ∅ := fun l hl =>
    (hidx₃' l).trans (hlowζ l hl)
  obtain ⟨ζ', g₄, η₄, ⟨t', hvt', htv', hag⟩, hη₄, hc₄, hidx₄, hp₄, hrest₄, hbd₄, -⟩ :=
    exists_lowest_of_entry_eq_zero hnice₃ hlow₃ m₃ hv₃ hπ P hP i₀ fun b => by
      rw [he₃, hrow₂, hrel]
  obtain ⟨b, hb, hbz⟩ := Slide.exists_single_handle_basis hnice₃ hlow₃ m₃ hv₃ i₀ hrep₃ ζ' hvt'
    htv' hag η₄ hη₄ hc₄ hidx₄ hp₄ hrest₄ P hP h hPh hm'
  have hhigh : m₃.high i₀ ∈ η₄.criticalOfIndex (q + 3) := by
    rw [hidx₄]
    exact m₃.range_high ▸ mem_range_self i₀
  refine ⟨g₄, η₄, m₃.high i₀, ?_, hhigh, hp₄, fun y hy hne => ?_, b, hb, hbz.trans hzω⟩
  · filter_upwards [hbd₄, hbd₃, hbd₂, hbd₁] with y h₁ h₂ h₃ h₄ using
      h₁.trans (h₂.trans (h₃.trans h₄))
  · exact hrest₄ y (hc₄ ▸ hy) hne

theorem exists_single_handle_representing [ConnectedSpace c.total] {r : ℕ} (hr : 2 ≤ r)
    (hrk : r + 2 ≤ k)
    (hπ : ∀ x : V, Bijective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.contMDiff.continuous⟩ x))
    (hπ' : ∀ x : V', Bijective (FundamentalGroup.map
      ⟨c.upper, c.upper_isSmoothEmbedding.contMDiff.continuous⟩ x))
    {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E] {π : Type u} [Group π]
    [MulAction π E] [ContinuousConstSMul π E] (P : C(E, c.total)) (hP : IsQuotientCoveringMap P π)
    (hlow : ∀ i < r, Subsingleton (Relative.Homology ℤ (P ⁻¹' range c.lower) i))
    (hupp : ∀ i ≤ 1, Subsingleton (Relative.Homology ℤ (P ⁻¹' range c.upper) i))
    (f₀ : c.MorseFunction)
    (ω : Relative.Homology ℤ (sublevelPair P (range c.lower) univ) (r + 1)) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField) (p : c.total),
      (∀ᶠ x in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g x = f₀ x) ∧
      p ∈ η.criticalOfIndex (r + 1) ∧ g p = 1 / 4 ∧
      (∀ q ∈ g.criticalPoints, q ≠ p → g q ∈ Ioo (1 / 2 : ℝ) 1) ∧
      ∃ b : PUnit → Relative.Homology ℤ
          (sublevelPair P (range c.lower) (g ⁻¹' Iic (1 / 2))) (r + 1),
        Bijective (orbitSum P (fun g _ => hP.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩) (range c.lower)
          (g ⁻¹' Iic (1 / 2)) (r + 1) b) ∧
        (tripleIn P (A := range c.lower) (subset_univ (g ⁻¹' Iic (1 / 2)))).homologyMap (r + 1)
          (b PUnit.unit) = ω := by
  have hk4 : 4 ≤ k := by omega
  obtain ⟨f, ξ, hnice, -, hlo, hhi, hbd⟩ := exists_nice_of_homology (c := c) hk4 hπ hπ' P hP
    (q := r - 1) (by omega) (fun i hi => hlow i (by omega)) hupp f₀
  have h01 : ∀ n < 2, ξ.criticalOfIndex n = ∅ := fun n hn => hlo n (by omega)
  have key : ∀ (A M Y : Set c.total) (hMY : M ⊆ Y), A = range c.lower → Y = univ →
      Surjective ((tripleIn P (A := A) hMY).homologyMap (r + 1)) →
      ∃ (hM : M ⊆ univ) (ω' : Relative.Homology ℤ (sublevelPair P (range c.lower) M) (r + 1)),
        (tripleIn P (A := range c.lower) hM).homologyMap (r + 1) ω' = ω := by
    intro A M Y hMY hA hY hs
    subst hA hY
    exact ⟨hMY, hs ω⟩
  have hs := hnice.surjective_sublevel P hP
    (fun g _ => hP.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩) h01 (l := r + 1) (by omega)
  obtain ⟨hsub, ω', hω⟩ := key _ _ _ _ (MorseFunction.GradientLikeField.preimage_Iic_zero f)
    (eq_univ_of_forall fun x => (f.mem_Icc x).2) hs
  obtain ⟨g, η, p, hbd', hp, hpv, hrest, b, hb, hbω⟩ :=
    exists_single_handle_of_nice hr hrk hπ P hP ξ hnice
      (fun l hl => hlo l (by omega)) hhi hsub ω'
  refine ⟨g, η, p, ?_, hp, hpv, hrest, b, hb, hbω.trans hω⟩
  filter_upwards [hbd', hbd] with x h₁ h₂ using h₁.trans h₂

end Novikov.SmoothCobordism.RelativeCobordism
