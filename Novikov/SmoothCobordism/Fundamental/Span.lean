module

public import Novikov.SmoothCobordism.Fundamental.Spanning
public import Novikov.SmoothCobordism.Fundamental.Nice
public import Novikov.SmoothCobordism.Fundamental.RepresentsMoves

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

universe u

open Novikov.Fibering HandleHomology Whitney Inverse RelativeCobordism
  RelativeCobordism.MorseFunction RelativeCobordism.MorseFunction.GradientLikeField Rearrange

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem niceValue_injective : Injective (niceValue k) := by
  intro a b h
  unfold niceValue at h
  rw [div_left_inj' (by positivity)] at h
  have h' : (a : ℝ) = b := by linarith
  exact_mod_cast h'

theorem niceValue_strictMono : StrictMono (niceValue k) := fun a b h => by
  unfold niceValue
  gcongr

theorem exists_represents [ConnectedSpace c.total] (hξ : ξ.IsNice)
    (hlow : ∀ l < q + 2, ξ.criticalOfIndex l = ∅) (m : Marking ξ q s α β x)
    (hm : m.value = niceLevel k (q + 3))
    (z : Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 3)) :
    ∃ u, m.Represents u z := by
  classical
  have hdim := m.dim_eq
  have := stronglyLocallyContractibleSpace_total c
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have : SimplyConnectedSpace (PathCover x) := simplyConnectedSpace_pathCover
  let p : C(PathCover x, c.total) := coverProj c x
  have hp : IsQuotientCoveringMap p (FundamentalGroup c.total x) := isQuotientCoveringMap_pathCover
  have hπ : ∀ (g : FundamentalGroup c.total x) y, p (g • y) = p y := fun _ _ => rfl
  let level := niceValue k (q + 3)
  let b := niceLevel k (q + 4)
  have hal : m.value < level := hm ▸ niceLevel_lt_niceValue (q + 3)
  have hlb : level < b := niceValue_lt_niceLevel (q + 3)
  have hb1 : b < 1 := (niceLevel_strictMono (show q + 4 < k + 3 by omega)).trans_le
    (niceLevel_le_one le_rfl)
  have hcrit : ∀ z ∈ f.criticalPoints, f z ∈ Icc m.value b → f z = level := by
    intro z hz h
    rw [hξ.value_eq hz] at h ⊢
    rw [hm] at h
    rcases lt_trichotomy (ξ.index z hz) (q + 3) with hn | hn | hn
    · refine absurd h.1 (not_le.2 ?_)
      exact (niceValue_lt_niceLevel _).trans_le (niceLevel_strictMono.monotone (by omega))
    · rw [hn]
    · refine absurd h.2 (not_le.2 ?_)
      exact (niceLevel_strictMono.monotone (show q + 4 ≤ ξ.index z hz by omega)).trans_lt
        (niceLevel_lt_niceValue _)
  have hl : ∀ z ∈ f.criticalPoints, f z = level → z ∈ ξ.criticalOfIndex (q + 3) := by
    intro z hz h
    rw [hξ.value_eq hz] at h
    exact ⟨hz, niceValue_injective h⟩
  have hhigh : ∀ i, m.high i ∈ ξ.criticalOfIndex (q + 3) := fun i =>
    m.range_high ▸ mem_range_self i
  have hhv : ∀ i, f (m.high i) = level := fun i => hξ _ _ (hhigh i)
  have hbelow : ∀ i, ∀ z ∈ f.criticalPoints, Rearrange.Link ξ z (m.high i) → f z < m.value := by
    intro i z hz h
    have h1 := value_lt_of_link ξ h
    rw [hhv, hξ.value_eq hz] at h1
    have h2 : ξ.index z hz < q + 3 := niceValue_strictMono.lt_iff_lt.1 h1
    have h3 : ¬ ξ.index z hz < q + 2 := fun h' =>
      (hlow _ h').le (show z ∈ ξ.criticalOfIndex (ξ.index z hz) from ⟨hz, rfl⟩)
    have h4 : ξ.index z hz = q + 2 := by omega
    rw [hm, hξ.value_eq hz, h4]
    exact niceValue_lt_niceLevel (q + 2)
  choose F hF hFi hFr hFo using fun i => m.exists_coreMap_full i
  let e : Fin α ≃ {z // z ∈ f.criticalPoints ∧ f z = level} :=
    Equiv.ofBijective (fun i => ⟨m.high i, (hhigh i).1, hhv i⟩)
      ⟨fun i j h => m.high_injective (congrArg Subtype.val h), fun z => by
        obtain ⟨i, hi⟩ : z.1 ∈ range m.high := by
          rw [m.range_high]
          exact hl _ z.2.1 z.2.2
        exact ⟨i, Subtype.ext hi⟩⟩
  have he' : ∀ i', m.high (e.symm i') = i'.1 := fun i' =>
    congrArg Subtype.val (e.apply_symm_apply i')
  have hFb : ∀ i w, p (F i w) ∈ f ⁻¹' Iic b := fun i w => by
    have h := apply_le_of_mem_leftHandSet' ξ ((hF i).2 w).1
    rw [hhv] at h
    exact h.trans hlb.le
  let F' : {z // z ∈ f.criticalPoints ∧ f z = level} → C(Disc (q + 3), p ⁻¹' (f ⁻¹' Iic b)) :=
    fun i' => ⟨fun w => ⟨F (e.symm i') w, hFb _ w⟩, (F (e.symm i')).continuous.subtype_mk _⟩
  have hFm : ∀ i', MapsTo (F' i') (discSphere (q + 3))
      (sublevelPair p (f ⁻¹' Iic m.value) (f ⁻¹' Iic b)) := fun i' w hw =>
    m.mapsTo_coreMap _ (F _) (hF _) hw
  have hK := bijective_orbitSum_coreDisc (g := f) p ξ m.value_pos hal hlb hb1 hcrit
    (by omega : 2 ≤ q + 3) hl hp hπ F' (fun i' => hFi _) (fun i' y => by
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨?_, ((hF (e.symm i')).2 w).2⟩
        rw [← he' i']
        exact ((hF (e.symm i')).2 w).1
      · rintro ⟨hy, hv⟩
        rw [← he' i'] at hy
        exact hFr _ (hbelow _) y hy hv) (fun i' w h => hFo _ w h) hFm
  let cl := fun i' => (Relative.inducedMap ℤ (discSphere (q + 3))
    (sublevelPair p (f ⁻¹' Iic m.value) (f ⁻¹' Iic b)) (F' i') (hFm i')).homologyMap (q + 3)
      (discClass (q + 3) (by omega))
  choose ε hε using fun i => m.exists_isCoreClass_of_coreMap i (F i) (hF i)
  let core := fun i => (ε i : ℤ) • (Relative.inducedMap ℤ _ _ (F i)
    (m.mapsTo_coreMap i (F i) (hF i))).homologyMap (q + 3) (discClass (q + 3) (by omega))
  let A0 : Set c.total := f ⁻¹' Iic (niceLevel k 0)
  have hA0r : A0 = range c.lower := preimage_Iic_zero f
  let Y1 : Set c.total := f ⁻¹' Iic 1
  have hY1m : ∀ a : PathCover x, p a ∈ Y1 := fun a => (f.mem_Icc _).2
  let toSub : C(PathCover x, p ⁻¹' Y1) := ⟨fun a => ⟨a, hY1m a⟩, continuous_id.subtype_mk _⟩
  have htoSubm : MapsTo toSub (p ⁻¹' range c.lower) (sublevelPair p A0 Y1) := fun a ha =>
    show p a ∈ A0 from hA0r ▸ ha
  let z1 := (Relative.inducedMap ℤ _ _ toSub htoSubm).homologyMap (q + 3) z
  have hsur := hξ.surjective_sublevel p hp hπ (fun n hn => hlow n (by omega))
    (l := q + 3) (by omega)
  obtain ⟨w, hw⟩ := hsur z1
  have hA0a : A0 ⊆ f ⁻¹' Iic m.value := by
    refine preimage_mono (Iic_subset_Iic.2 ?_)
    rw [hm]
    exact niceLevel_strictMono.monotone (Nat.zero_le _)
  let w' := (tripleOut p (Y := f ⁻¹' Iic b) hA0a).homologyMap (q + 3) w
  obtain ⟨v, hv⟩ := hK.surjective w'
  let val : C(p ⁻¹' (f ⁻¹' Iic b), PathCover x) := ⟨Subtype.val, continuous_subtype_val⟩
  have hvalm : MapsTo val (sublevelPair p (f ⁻¹' Iic m.value) (f ⁻¹' Iic b))
      (p ⁻¹' {y | f y ≤ m.value}) := fun a ha => ha
  let vs := (Relative.inducedMap ℤ _ _ val hvalm).homologyMap (q + 3)
  have h1 : m.toLevel (q + 3) z = vs w' := by
    let val1 : C(p ⁻¹' Y1, PathCover x) := ⟨Subtype.val, continuous_subtype_val⟩
    have hval1m : MapsTo val1 (sublevelPair p A0 Y1) (p ⁻¹' {y | f y ≤ m.value}) :=
      fun a ha => hA0a ha
    have hvalm0 : MapsTo val (sublevelPair p A0 (f ⁻¹' Iic b)) (p ⁻¹' {y | f y ≤ m.value}) :=
      fun a ha => hA0a ha
    have h2 : (Relative.inducedMap ℤ _ _ val1 hval1m).homologyMap (q + 3) z1 =
        m.toLevel (q + 3) z :=
      relative_apply_comp toSub val1 (ContinuousMap.id _) rfl htoSubm hval1m
        m.mapsTo_lower_level (q + 3) z
    have h3 : (Relative.inducedMap ℤ _ _ val1 hval1m).homologyMap (q + 3) z1 =
        (Relative.inducedMap ℤ _ _ val hvalm0).homologyMap (q + 3) w := by
      rw [← hw]
      exact relative_apply_comp _ val1 val (ContinuousMap.ext fun _ => rfl) _ hval1m hvalm0
        (q + 3) w
    have h4 : vs w' = (Relative.inducedMap ℤ _ _ val hvalm0).homologyMap (q + 3) w :=
      relative_apply_comp _ val val (ContinuousMap.ext fun _ => rfl) _ hvalm hvalm0 (q + 3) w
    rw [← h2, h3, h4]
  have h5 : ∀ (g : FundamentalGroup c.total x) i',
      vs (translateHomology p hπ (f ⁻¹' Iic m.value) (f ⁻¹' Iic b) g (q + 3) (cl i')) =
        ((ε (e.symm i') : ℤ)) • coverAct {y | f y ≤ m.value} (q + 3) g (core (e.symm i')) := by
    intro g i'
    have h6 : vs (cl i') = (Relative.inducedMap ℤ _ _ (F (e.symm i'))
        (m.mapsTo_coreMap _ (F _) (hF _))).homologyMap (q + 3) (discClass (q + 3) (by omega)) :=
      relative_apply_comp (F' i') val (F (e.symm i')) (ContinuousMap.ext fun _ => rfl) (hFm i')
        hvalm _ (q + 3) _
    have h7 : vs (translateHomology p hπ (f ⁻¹' Iic m.value) (f ⁻¹' Iic b) g (q + 3) (cl i')) =
        coverAct {y | f y ≤ m.value} (q + 3) g (vs (cl i')) := by
      have hm' : MapsTo (val.comp (coverTranslate p hπ (f ⁻¹' Iic b) g))
          (sublevelPair p (f ⁻¹' Iic m.value) (f ⁻¹' Iic b)) (p ⁻¹' {y | f y ≤ m.value}) :=
        hvalm.comp (mapsTo_coverTranslate p hπ _ _ g)
      refine (relative_apply_comp _ val _ rfl (mapsTo_coverTranslate p hπ _ _ g) hvalm hm'
        (q + 3) (cl i')).trans ?_
      refine Eq.symm (relative_apply_comp val (coverDeck g) _ (ContinuousMap.ext fun _ => rfl)
        hvalm (mapsTo_coverDeck _ g) hm' (q + 3) (cl i'))
    rw [h7, h6]
    change _ = ((ε (e.symm i') : ℤ)) • coverAct _ (q + 3) g ((ε (e.symm i') : ℤ) •
      (Relative.inducedMap ℤ _ _ (F (e.symm i'))
        (m.mapsTo_coreMap _ (F _) (hF _))).homologyMap (q + 3) (discClass (q + 3) (by omega)))
    rw [map_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  have h8 : ∀ v : FundamentalGroup c.total x × {z // z ∈ f.criticalPoints ∧ f z = level} →₀ ℤ,
      ∃ u : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x),
        vs (orbitSum p hπ (f ⁻¹' Iic m.value) (f ⁻¹' Iic b) (q + 3) cl v) =
          coverCombination {y | f y ≤ m.value} (q + 3) u core := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero =>
      refine ⟨0, ?_⟩
      rw [map_zero, map_zero]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      change (MonoidAlgebra.coeff (0 : MonoidAlgebra ℤ (FundamentalGroup c.total x))).sum _ = 0
      rw [MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
    | add a b ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨u', hu'⟩ := hb
      refine ⟨u + u', ?_⟩
      rw [map_add, map_add, hu, hu']
      change ∑ i, coverTerm _ _ (u i) (core i) + ∑ i, coverTerm _ _ (u' i) (core i) =
        ∑ i, coverTerm _ _ (u i + u' i) (core i)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (coverTerm_add _ _ _ _ _).symm
    | single a n =>
      obtain ⟨g, i'⟩ := a
      refine ⟨Pi.single (e.symm i') (MonoidAlgebra.single g (n * (ε (e.symm i') : ℤ))), ?_⟩
      rw [orbitSum_single, map_zsmul, h5, smul_smul]
      change _ = ∑ i, coverTerm _ _ ((Pi.single (e.symm i') (MonoidAlgebra.single g
        (n * (ε (e.symm i') : ℤ))) : Fin α → _) i) (core i)
      rw [Finset.sum_eq_single (e.symm i')]
      · rw [Pi.single_eq_same, coverTerm_single]
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi]
        change (MonoidAlgebra.coeff (0 : MonoidAlgebra ℤ (FundamentalGroup c.total x))).sum _ = 0
        rw [MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
      · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨u, hu⟩ := h8 v
  refine ⟨u, core, fun i => hε i, ?_⟩
  rw [h1, ← hv, hu]

end Novikov.SmoothCobordism.Slide
