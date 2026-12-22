module

public import Novikov.SmoothCobordism.Slide.Moves
public import Novikov.SmoothCobordism.Slide.Orientation
public import Novikov.SmoothCobordism.Slide.NormalOrientation
public import Novikov.SmoothCobordism.Slide.Transversality
public import Novikov.SmoothCobordism.Fundamental.Nice
import Novikov.SmoothCobordism.Level.Manifold
import Novikov.SmoothCobordism.Rearrange.Isotopy
import Novikov.SmoothCobordism.Slide.Remove
import Novikov.SmoothCobordism.Level.Sphere

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

universe u

open Whitney RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem _root_.Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField.IsNice.isOrdered
    {ξ : f.GradientLikeField} (hξ : ξ.IsNice) : ξ.IsOrdered := by
  intro l m p q hp hq hne ⟨y, hyp, hyq⟩
  have hfp := Rearrange.mem_Ioo_of_mem_criticalPoints hp.1
  have hfq := Rearrange.mem_Ioo_of_mem_criticalPoints hq.1
  have hyI : f y ∈ Ioo (0 : ℝ) 1 :=
    ⟨hfp.1.trans_le (le_apply_of_mem_rightHandSet' ξ hyp),
      (apply_le_of_mem_leftHandSet' ξ hyq).trans_lt hfq.2⟩
  have h := value_lt_of_link ξ ⟨hp.1, hq.1, hne, y, hyI,
    (Rearrange.mem_rightHandSet_iff ξ hyI hp.1).1 hyp,
    (Rearrange.mem_leftHandSet_iff ξ hyI hq.1).1 hyq⟩
  rw [hξ l p hp, hξ m q hq] at h
  refine lt_of_not_ge fun hml => h.not_ge ?_
  unfold niceValue
  gcongr

theorem exists_marking_of_nice_eqOn [ConnectedSpace c.total] (ξ : f.GradientLikeField) (hξ : ξ.IsNice)
    {r s : ℕ} (hs : r + s + 4 = k) (x : c.total)
    (Q : c.total → Prop) (hQ : ∀ y ∈ ξ.criticalOfIndex (r + 3), Q y →
      ∀ p ∈ ξ.criticalOfIndex (r + 2), Disjoint (ξ.rightHandSet p) (ξ.leftHandSet y)) :
    ∃ (α β : ℕ) (ζ : f.GradientLikeField) (m : Marking ζ r s α β x),
      (∀ l, ζ.criticalOfIndex l = ξ.criticalOfIndex l) ∧ m.value = niceLevel k (r + 3) ∧
      (∀ i, Q (m.high i) → ∀ j, m.entry i j = 0) ∧
      ∃ t, m.value < t ∧ t < niceValue k (r + 3) ∧
        ∀ y, f y ∉ Ioo m.value t → ζ.toFun y = ξ.toFun y := by
  classical
  have hord := hξ.isOrdered
  set a := niceLevel k (r + 3) with haa
  have ha0 : 0 < a := (niceLevel_nonneg (k := k) 0).trans_lt (niceLevel_strictMono (by omega))
  have ha1 : a < 1 := (niceLevel_strictMono (show r + 3 < k + 3 by omega)).trans_le
    (niceLevel_le_one le_rfl)
  have hbelow : ∀ n ≤ r + 2, ∀ p ∈ ξ.criticalOfIndex n, f p < a := fun n hn p hp => by
    rw [hξ n p hp]
    exact (niceValue_lt_niceLevel n).trans_le (niceLevel_strictMono.monotone (by omega))
  have habove : ∀ n, r + 3 ≤ n → ∀ p ∈ ξ.criticalOfIndex n, niceValue k (r + 3) ≤ f p :=
    fun n hn p hp => by
      rw [hξ n p hp]
      unfold niceValue
      gcongr
  have hab : a < niceValue k (r + 3) := niceLevel_lt_niceValue (r + 3)
  have hidx : ∀ p ∈ f.criticalPoints, ∃ n, p ∈ ξ.criticalOfIndex n := fun p hp =>
    ⟨ξ.index p hp, hp, rfl⟩
  have hreg : ∀ p ∈ f.criticalPoints, f p ≠ a := fun p hp => hξ.ne_niceLevel hp _
  obtain ⟨L⟩ := f.exists_level (by omega) ha0 ha1 hreg
  have hfin : ∀ n, (ξ.criticalOfIndex n).Finite := fun n =>
    ξ.finite_criticalPoints.subset fun p hp => hp.1
  obtain ⟨β, ⟨eβ⟩⟩ := Finite.exists_equiv_fin ((hfin (r + 2)).toFinset : Set c.total)
  obtain ⟨α, ⟨eα⟩⟩ := Finite.exists_equiv_fin ((hfin (r + 3)).toFinset : Set c.total)
  let low : Fin β → c.total := fun j => (eβ.symm j).1
  let high : Fin α → c.total := fun i => (eα.symm i).1
  have hlowmem : ∀ j, low j ∈ ξ.criticalOfIndex (r + 2) := fun j =>
    (hfin _).mem_toFinset.mp (eβ.symm j).2
  have hhighmem : ∀ i, high i ∈ ξ.criticalOfIndex (r + 3) := fun i =>
    (hfin _).mem_toFinset.mp (eα.symm i).2
  have hlowinj : Injective low := Subtype.val_injective.comp eβ.symm.injective
  have hhighinj : Injective high := Subtype.val_injective.comp eα.symm.injective
  have hrlow : range low = ξ.criticalOfIndex (r + 2) := by
    refine Subset.antisymm (range_subset_iff.mpr hlowmem) fun p hp => ?_
    exact ⟨eβ ⟨p, (hfin _).mem_toFinset.mpr hp⟩, by simp [low]⟩
  have hrhigh : range high = ξ.criticalOfIndex (r + 3) := by
    refine Subset.antisymm (range_subset_iff.mpr hhighmem) fun p hp => ?_
    exact ⟨eα ⟨p, (hfin _).mem_toFinset.mpr hp⟩, by simp [high]⟩
  have hleft : ∀ i, ∃ S : HandleSphere (r + 3) → L.manifold,
      Manifold.IsSmoothEmbedding (𝓡 (r + 2)) (manifoldModel (k + 1)) ∞ S ∧
      range S = L.incl ⁻¹' ξ.leftHandSet (high i) ∧
      range S ⊆ (manifoldModel (k + 1)).interior L.manifold ∧
      ∃ T : SurgeryTube L.manifold (r + 3) (s + 2), ∀ z, T.toFun (z, 0) = S z := by
    intro i
    obtain ⟨S, hS, hrange, hint, hT⟩ := ξ.exists_leftHandSphere (hhighmem i) (by omega) (by omega)
      L ha0 (hab.trans_le (habove _ le_rfl _ (hhighmem i))) fun p hp hne hle h => by
        obtain ⟨n, hn⟩ := hidx p hp
        have hlt := hord n (r + 3) p (high i) hn (hhighmem i) hne h
        exact absurd (hbelow n (by omega) p hn) (not_lt.2 hle)
    have key : ∀ d, k + 1 - (r + 3) = d →
        (∃ T : SurgeryTube L.manifold (r + 3) (k + 1 - (r + 3)), ∀ z, T.toFun (z, 0) = S z) →
        ∃ T : SurgeryTube L.manifold (r + 3) d, ∀ z, T.toFun (z, 0) = S z := by
      rintro d rfl h
      exact h
    exact ⟨S, hS, hrange, hint, key _ (by omega) hT⟩
  have hright : ∀ j, ∃ T : HandleSphere (s + 4) → L.manifold,
      Manifold.IsSmoothEmbedding (𝓡 (s + 3)) (manifoldModel (k + 1)) ∞ T ∧
      range T = L.incl ⁻¹' ξ.rightHandSet (low j) ∧
      range T ⊆ (manifoldModel (k + 1)).interior L.manifold := by
    intro j
    have h := ξ.exists_rightHandSphere (hlowmem j) (by omega) L ha1
      (hbelow _ le_rfl _ (hlowmem j)) fun p hp hne hle h => by
        obtain ⟨n, hn⟩ := hidx p hp
        have hlt := hord (r + 2) n (low j) p (hlowmem j) hn hne.symm h
        exact absurd (hab.trans_le (habove n (by omega) p hn)) (not_lt.2 hle)
    have key : ∀ d, d = k + 2 - (r + 2) → ∃ T : HandleSphere d → L.manifold,
        Manifold.IsSmoothEmbedding (𝓡 (d - 1)) (manifoldModel (k + 1)) ∞ T ∧
        range T = L.incl ⁻¹' ξ.rightHandSet (low j) ∧
        range T ⊆ (manifoldModel (k + 1)).interior L.manifold := by
      rintro d rfl
      exact h
    exact key (s + 4) (by omega)
  choose S hS hSrange hSint tube htube using hleft
  choose T hT hTrange hTint using hright
  have hScont : ∀ i, Continuous (S i) := fun i => (hS i).isEmbedding.continuous
  have hSdisj : ∀ i i', i ≠ i' → Disjoint (range (S i)) (range (S i')) := fun i i' hne => by
    rw [hSrange, hSrange]
    exact (ξ.disjoint_leftHandSet (hhighinj.ne hne)).preimage L.incl
  have htubeS : ∀ i, (fun z => (tube i).toFun (z, 0)) = S i := fun i => funext (htube i)
  set Z : Set L.manifold := ⋃ i : {i // Q (high i)}, range (S i.1) with hZ
  have hcompact : CompactSpace (HandleSphere (r + 3)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hZc : IsClosed Z :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (hScont i.1)).isClosed
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {i // ¬Q (high i)}
  obtain ⟨F, Φ, hF, hF0, hFsupp, hFΦ, hfix, htr⟩ := exists_isotopy_transverse (a := r + 2)
    (m := s + 2) (fun a => tube (e.symm a).1) (fun a a' hne => by
      change Disjoint (range fun z => (tube (e.symm a).1).toFun (z, 0))
        (range fun z => (tube (e.symm a').1).toFun (z, 0))
      rw [htubeS, htubeS]
      exact hSdisj _ _ fun h => hne (e.symm.injective (Subtype.ext h))) T
    (fun j => (hT j).isImmersion.contMDiff) Z hZc fun a z h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      rw [htube] at hi
      refine disjoint_left.1 (hSdisj (e.symm a).1 i.1 fun h => ?_) (mem_range_self z) hi
      exact (e.symm a).2 (h ▸ i.2)
  have hfixS : ∀ i, Q (high i) → Φ ∘ S i = S i := fun i hi =>
    funext fun z => hfix _ (mem_iUnion.2 ⟨⟨i, hi⟩, mem_range_self z⟩)
  have hdisj : ∀ i, Q (high i) → ∀ j z w, (Φ ∘ S i) z ≠ T j w := by
    intro i hi j z w h
    rw [hfixS i hi] at h
    have h₁ : T j w ∈ L.incl ⁻¹' ξ.leftHandSet (high i) := by
      rw [← hSrange]
      exact ⟨z, h⟩
    have h₂ : T j w ∈ L.incl ⁻¹' ξ.rightHandSet (low j) := by
      rw [← hTrange]
      exact mem_range_self w
    exact disjoint_left.1 (hQ _ (hhighmem i) hi _ (hlowmem j)) h₂ h₁
  have htr' : ∀ i j, Whitney.IsTransverse (EuclideanSpace ℝ (Fin (r + 2)))
      (EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) (Φ ∘ S i) (T j) := by
    intro i j
    by_cases hi : Q (high i)
    · exact fun z w h => absurd h (hdisj i hi j z w)
    · have h := htr (e ⟨i, hi⟩) j
      rwa [e.symm_apply_apply, htubeS] at h
  set b : ℝ := (a + niceValue k (r + 3)) / 2 with hb
  have hab' : a < b := by linarith
  have hbv : b < niceValue k (r + 3) := by linarith
  have hb1 : b < 1 := hbv.trans ((niceValue_lt_niceLevel (r + 3)).trans_le
    (niceLevel_le_one (show r + 4 ≤ k + 3 by omega)))
  have hregab : ∀ p ∈ f.criticalPoints, f p ∉ Icc a b := by
    intro p hp h
    obtain ⟨n, hn⟩ := hidx p hp
    rcases le_or_gt n (r + 2) with hn' | hn'
    · exact absurd (hbelow n hn' p hn) (not_lt.2 h.1)
    · exact absurd (hbv.trans_le (habove n hn' p hn)) (not_lt.2 h.2)
  obtain ⟨ζ, hζeq, hζidx, hζleft, hζright⟩ :=
    ξ.exists_field_of_isotopy L ha0 hab' hb1 hregab F hF hF0 hFsupp
  have hS' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 (r + 2)) (manifoldModel (k + 1)) ∞ (Φ ∘ S i) :=
    fun i => isSmoothEmbedding_diffeomorph_comp Φ (hS i)
  have hS'range : ∀ i, range (Φ ∘ S i) = L.incl ⁻¹' ζ.leftHandSet (high i) := by
    intro i
    have h := hζleft (high i) (hhighmem i).1 (hab.trans_le (habove _ le_rfl _ (hhighmem i)))
    rw [h, ← hSrange, hFΦ, range_comp]
    rfl
  have hS'int : ∀ i, range (Φ ∘ S i) ⊆ (manifoldModel (k + 1)).interior L.manifold := by
    rintro i _ ⟨y, rfl⟩
    exact ((Φ.isLocalDiffeomorph (S i y)).isInteriorPoint_iff (by simp)).mp
      (hSint i (mem_range_self y))
  have hT'range : ∀ j, range (T j) = L.incl ⁻¹' ζ.rightHandSet (low j) := by
    intro j
    rw [hTrange, hζright (low j) (hlowmem j).1 (hbelow _ le_rfl _ (hlowmem j))]
  have hpc : PathConnectedSpace c.total := pathConnectedSpace_total
  have hmodel : finrank ℝ (EuclideanSpace ℝ (Fin (r + 2)) × EuclideanSpace ℝ (Fin (s + 3))) =
      finrank ℝ (Fin (k + 1) → ℝ) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_fin_fun]
    omega
  have : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin (r + 2)) × EuclideanSpace ℝ (Fin (s + 3))) :=
    Prod.continuousSMul
  let m : Marking ζ r s α β x :=
    { dim_eq := hs
      value := a
      value_pos := ha0
      value_lt_one := ha1
      level := L
      low := low
      low_injective := hlowinj
      range_low := hrlow.trans (hζidx _).symm
      high := high
      high_injective := hhighinj
      range_high := hrhigh.trans (hζidx _).symm
      apply_low_lt := fun j => hbelow _ le_rfl _ (hlowmem j)
      lt_apply_high := fun i => hab.trans_le (habove _ le_rfl _ (hhighmem i))
      model := ContinuousLinearEquiv.ofFinrankEq hmodel
      sphere := fun i => Φ ∘ S i
      isSmoothEmbedding_sphere := hS'
      range_sphere := hS'range
      sphere_interior := hS'int
      belt := T
      isSmoothEmbedding_belt := hT
      range_belt := hT'range
      belt_interior := hTint
      isTransverse := htr'
      orient := fun _ => Classical.choice (nonempty_manifoldOrientation_sphere r)
      normal := fun j => Classical.choice (nonempty_normalOrientation_sphere (hT j) (hTint j))
      spherePoint := ⟨EuclideanSpace.single 0 1, by simp⟩
      beltPoint := ⟨EuclideanSpace.single 0 1, by simp⟩
      arc := fun i => PathConnectedSpace.somePath x _
      arc' := fun j => PathConnectedSpace.somePath _ x }
  refine ⟨α, β, ζ, m, hζidx, rfl, fun i hi j => ?_, b, hab', hbv, fun y hy => hζeq hy⟩
  unfold Marking.entry
  refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
  have : IsEmpty (m.sphere i p.1 = m.belt j p.2) := ⟨hdisj i hi j p.1 p.2⟩
  exact finsum_of_isEmpty _

theorem exists_marking_of_nice [ConnectedSpace c.total] (ξ : f.GradientLikeField) (hξ : ξ.IsNice)
    {r s : ℕ} (hs : r + s + 4 = k) (x : c.total)
    (Q : c.total → Prop) (hQ : ∀ y ∈ ξ.criticalOfIndex (r + 3), Q y →
      ∀ p ∈ ξ.criticalOfIndex (r + 2), Disjoint (ξ.rightHandSet p) (ξ.leftHandSet y)) :
    ∃ (α β : ℕ) (ζ : f.GradientLikeField) (m : Marking ζ r s α β x),
      (∀ l, ζ.criticalOfIndex l = ξ.criticalOfIndex l) ∧ m.value = niceLevel k (r + 3) ∧
      ∀ i, Q (m.high i) → ∀ j, m.entry i j = 0 := by
  obtain ⟨α, β, ζ, m, h₁, h₂, h₃, -⟩ := exists_marking_of_nice_eqOn ξ hξ hs x Q hQ
  exact ⟨α, β, ζ, m, h₁, h₂, h₃⟩

theorem Marking.exists_of_isotopy [ConnectedSpace c.total] {q s α β : ℕ} {x : c.total}
    {ξ : f.GradientLikeField} (m : Marking ξ q s α β x) {b : ℝ} (hvb : m.value < b) (hb1 : b < 1)
    (hreg : ∀ p ∈ f.criticalPoints, f p ∉ Icc m.value b)
    (F : Isotopy m.level.manifold m.level.manifold)
    (hF : F.IsSmooth (DiffStructure.ofChartedSpace (manifoldModel (k + 1)) m.level.manifold)
      (DiffStructure.ofChartedSpace (manifoldModel (k + 1)) m.level.manifold))
    (hF0 : F.slice 0 = Homeomorph.refl m.level.manifold)
    (hFsupp : F.support ⊆ (manifoldModel (k + 1)).interior m.level.manifold)
    (Φ : m.level.manifold ≃ₘ⟮manifoldModel (k + 1), manifoldModel (k + 1)⟯ m.level.manifold)
    (hFΦ : F.slice 1 = Φ.toHomeomorph)
    (htr : ∀ a b, IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
      (manifoldModel (k + 1)) (Φ ∘ m.sphere a) (m.belt b)) :
    ∃ (ζ : f.GradientLikeField) (m' : Marking ζ q s α β x),
      EqOn (fun y => (ζ.toFun y : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
        (fun y => ξ.toFun y) (f ⁻¹' Ioo m.value b)ᶜ ∧
      (∀ l, ζ.criticalOfIndex l = ξ.criticalOfIndex l) ∧ m'.value = m.value ∧
      m'.low = m.low ∧ m'.high = m.high ∧
      ∃ Ψ : m.level.manifold → m'.level.manifold, Injective Ψ ∧
        (∀ a, m'.sphere a = Ψ ∘ Φ ∘ m.sphere a) ∧ (∀ b, m'.belt b = Ψ ∘ m.belt b) ∧
        ∀ a, Φ ∘ m.sphere a = m.sphere a → ∀ b, m'.entry a b = m.entry a b := by
  classical
  obtain ⟨ζ, heq, hidx, hleft, hright⟩ :=
    ξ.exists_field_of_isotopy m.level m.value_pos hvb hb1 hreg F hF hF0 hFsupp
  have hmem : ∀ a, m.high a ∈ ξ.criticalOfIndex (q + 3) := fun a =>
    m.range_high ▸ mem_range_self a
  have hmemlow : ∀ a, m.low a ∈ ξ.criticalOfIndex (q + 2) := fun a =>
    m.range_low ▸ mem_range_self a
  have : PathConnectedSpace c.total := pathConnectedSpace_total
  let γ : ∀ a, Path x (m.level.incl (Φ (m.sphere a m.spherePoint))) := fun a =>
    if h : Φ ∘ m.sphere a = m.sphere a then
      (m.arc a).cast rfl (congrArg m.level.incl (congrFun h m.spherePoint))
    else PathConnectedSpace.somePath _ _
  let m' : Marking ζ q s α β x :=
    { dim_eq := m.dim_eq
      value := m.value
      value_pos := m.value_pos
      value_lt_one := m.value_lt_one
      level := m.level
      low := m.low
      low_injective := m.low_injective
      range_low := m.range_low.trans (hidx _).symm
      high := m.high
      high_injective := m.high_injective
      range_high := m.range_high.trans (hidx _).symm
      apply_low_lt := m.apply_low_lt
      lt_apply_high := m.lt_apply_high
      model := m.model
      sphere := fun a => Φ ∘ m.sphere a
      isSmoothEmbedding_sphere := fun a =>
        isSmoothEmbedding_diffeomorph_comp Φ (m.isSmoothEmbedding_sphere a)
      range_sphere := fun a => by
        have h := hleft (m.high a) (hmem a).1 (m.lt_apply_high a)
        rw [h, ← m.range_sphere, hFΦ, range_comp]
        rfl
      sphere_interior := by
        rintro a _ ⟨z, rfl⟩
        exact ((Φ.isLocalDiffeomorph (m.sphere a z)).isInteriorPoint_iff (by simp)).mp
          (m.sphere_interior a (mem_range_self z))
      belt := m.belt
      isSmoothEmbedding_belt := m.isSmoothEmbedding_belt
      range_belt := fun a => by
        rw [m.range_belt, hright (m.low a) (hmemlow a).1 (m.apply_low_lt a)]
      belt_interior := m.belt_interior
      isTransverse := htr
      orient := m.orient
      normal := m.normal
      spherePoint := m.spherePoint
      beltPoint := m.beltPoint
      arc := γ
      arc' := m.arc' }
  refine ⟨ζ, m', heq, hidx, rfl, rfl, rfl, id, injective_id, fun _ => rfl, fun _ => rfl,
    fun a ha b => ?_⟩
  have key : ∀ (S : HandleSphere (q + 3) → m.level.manifold) (hS : Continuous S)
      (e : S = m.sphere a),
      m.entryWith S hS (m.orient a) ((m.arc a).cast rfl (congrArg m.level.incl
        (congrFun e m.spherePoint))) b = m.entry a b := by
    rintro S hS rfl
    rfl
  have hγ : γ a = (m.arc a).cast rfl (congrArg m.level.incl (congrFun ha m.spherePoint)) :=
    dite_eq_left ha
  refine Eq.trans ?_ (key (Φ ∘ m.sphere a)
    (Φ.continuous.comp (m.isSmoothEmbedding_sphere _).isEmbedding.continuous) ha)
  change m.entryWith (Φ ∘ m.sphere a)
    (Φ.continuous.comp (m.isSmoothEmbedding_sphere _).isEmbedding.continuous)
    (m.orient a) (γ a) b = _
  rw [hγ]

end Novikov.SmoothCobordism.Slide
