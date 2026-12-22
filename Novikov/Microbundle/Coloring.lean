module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.EMetricSpace.Paracompact

@[expose] public section

noncomputable section

open Set Topology Function Metric Filter

namespace Novikov

theorem exists_grid_refinement {m : ℕ} {K : Set (Fin m → ℝ)} (hK : IsCompact K) {ι : Type*}
    (U : ι → Set (Fin m → ℝ)) (hU : ∀ i, IsOpen (U i)) (hcov : K ⊆ ⋃ i, U i) :
    ∃ G : ι → Set (Fin m → ℝ), (∀ i, IsOpen (G i)) ∧ (∀ i, G i ⊆ U i) ∧ K ⊆ ⋃ i, G i ∧
      ∀ x, ∀ S : Finset ι, (∀ i ∈ S, x ∈ G i) → S.card ≤ 2 ^ m := by
  classical
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric hK hU hcov
  set ε := δ / 4 with hε
  have hε0 : 0 < ε := by positivity
  let E : (Fin m → ℤ) → Set (Fin m → ℝ) := fun z =>
    {x | ∀ j, ((z j : ℝ) - 1 / 4) * ε < x j ∧ x j < ((z j : ℝ) + 5 / 4) * ε}
  have hE : ∀ z, IsOpen (E z) := fun z => by
    have e : E z = ⋂ j, (fun x : Fin m → ℝ => x j) ⁻¹'
        Ioo (((z j : ℝ) - 1 / 4) * ε) (((z j : ℝ) + 5 / 4) * ε) := by
      ext x; simp [E]
    rw [e]
    exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)
  have hpick : ∀ z, (E z ∩ K).Nonempty → ∃ i, E z ⊆ U i := by
    rintro z ⟨y, hy, hyK⟩
    obtain ⟨i, hi⟩ := hL y hyK
    refine ⟨i, fun x hx => hi (mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun j => ?_))⟩
    have h₁ := hx j
    have h₂ := hy j
    have e₁ : ((z j : ℝ) - 1 / 4) * ε = z j * ε - ε / 4 := by ring
    have e₂ : ((z j : ℝ) + 5 / 4) * ε = z j * ε + 5 * ε / 4 := by ring
    rw [e₁, e₂] at h₁ h₂
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  let G : ι → Set (Fin m → ℝ) := fun i =>
    ⋃ z, ⋃ (h : (E z ∩ K).Nonempty), ⋃ (_ : (hpick z h).choose = i), E z
  refine ⟨G, fun i => isOpen_iUnion fun z => isOpen_iUnion fun _ => isOpen_iUnion fun _ => hE z,
    fun i x hx => ?_, fun x hx => ?_, fun x S hS => ?_⟩
  · obtain ⟨z, h, hz, hxz⟩ := by simpa only [G, mem_iUnion] using hx
    exact hz ▸ (hpick z h).choose_spec hxz
  · have hxz : x ∈ E fun j => ⌊x j / ε⌋ := by
      intro j
      have h₁ := Int.floor_le (x j / ε)
      have h₂ := Int.lt_floor_add_one (x j / ε)
      rw [le_div_iff₀ hε0] at h₁
      rw [div_lt_iff₀ hε0] at h₂
      have e₁ : ((⌊x j / ε⌋ : ℝ) - 1 / 4) * ε = ⌊x j / ε⌋ * ε - ε / 4 := by ring
      have e₂ : ((⌊x j / ε⌋ : ℝ) + 5 / 4) * ε = ⌊x j / ε⌋ * ε + ε + ε / 4 := by ring
      have e₃ : ((⌊x j / ε⌋ : ℝ) + 1) * ε = ⌊x j / ε⌋ * ε + ε := by ring
      rw [e₃] at h₂
      rw [e₁, e₂]
      exact ⟨by linarith, by linarith⟩
    refine mem_iUnion.mpr ⟨(hpick _ ⟨x, hxz, hx⟩).choose, ?_⟩
    simp only [G, mem_iUnion]
    exact ⟨_, ⟨x, hxz, hx⟩, rfl, hxz⟩
  · have hz : ∀ i ∈ S, ∃ z, ∃ h : (E z ∩ K).Nonempty, (hpick z h).choose = i ∧ x ∈ E z := by
      intro i hi
      simpa only [G, mem_iUnion, exists_prop] using hS i hi
    choose z h hz hxz using hz
    let parity : S → (Fin m → Bool) := fun i j => decide (Even (z i.1 i.2 j))
    have hinj : Injective parity := by
      intro a b hab
      have e : z a.1 a.2 = z b.1 b.2 := by
        funext j
        have hp : Even (z a.1 a.2 j) ↔ Even (z b.1 b.2 j) := by
          have := congrFun hab j
          exact decide_eq_decide.mp this
        have h₁ := hxz a.1 a.2 j
        have h₂ := hxz b.1 b.2 j
        have h₃ : ((z a.1 a.2 j : ℝ) - z b.1 b.2 j) * ε < 2 * ε := by
          have e₁ : ((z a.1 a.2 j : ℝ) - 1 / 4) * ε = z a.1 a.2 j * ε - ε / 4 := by ring
          have e₂ : ((z b.1 b.2 j : ℝ) + 5 / 4) * ε = z b.1 b.2 j * ε + 5 * ε / 4 := by ring
          rw [sub_mul]; linarith [h₁.1, h₂.2]
        have h₄ : ((z b.1 b.2 j : ℝ) - z a.1 a.2 j) * ε < 2 * ε := by
          have e₁ : ((z b.1 b.2 j : ℝ) - 1 / 4) * ε = z b.1 b.2 j * ε - ε / 4 := by ring
          have e₂ : ((z a.1 a.2 j : ℝ) + 5 / 4) * ε = z a.1 a.2 j * ε + 5 * ε / 4 := by ring
          rw [sub_mul]; linarith [h₂.1, h₁.2]
        have h₅ : z a.1 a.2 j - z b.1 b.2 j < 2 := by
          exact_mod_cast lt_of_mul_lt_mul_right h₃ hε0.le
        have h₆ : z b.1 b.2 j - z a.1 a.2 j < 2 := by
          exact_mod_cast lt_of_mul_lt_mul_right h₄ hε0.le
        rw [Int.even_iff, Int.even_iff] at hp
        omega
      refine Subtype.ext ?_
      rw [← hz a.1 a.2, ← hz b.1 b.2]
      have key : ∀ (z₁ z₂ : Fin m → ℤ) (h₁ : (E z₁ ∩ K).Nonempty) (h₂ : (E z₂ ∩ K).Nonempty),
          z₁ = z₂ → (hpick z₁ h₁).choose = (hpick z₂ h₂).choose := by
        rintro z₁ z₂ h₁ h₂ rfl; rfl
      exact key _ _ (h a.1 a.2) (h b.1 b.2) e
    have := Fintype.card_le_of_injective parity hinj
    simpa using this

variable {X : Type*} [TopologicalSpace X]

theorem exists_bounded_order_refinement {N : ℕ} {κ ι : Type*} [LinearOrder κ] [WellFoundedLT κ]
    (F : κ → Set X) (hFc : ∀ k, IsClosed (F k)) (hFlf : LocallyFinite F)
    (hdim : ∀ k, ∀ W : ι → Set X, (∀ i, IsOpen (W i)) → F k ⊆ ⋃ i, W i →
      ∃ G : ι → Set X, (∀ i, IsOpen (G i)) ∧ (∀ i, G i ⊆ W i) ∧ F k ⊆ ⋃ i, G i ∧
        ∀ x, ∀ S : Finset ι, (∀ i ∈ S, x ∈ G i) → S.card ≤ N)
    (hF : ⋃ k, F k = univ) (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hUc : ⋃ i, U i = univ) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, V i ⊆ U i) ∧ ⋃ i, V i = univ ∧
      ∀ x, ∀ S : Finset ι, (∀ i ∈ S, x ∈ V i) → S.card ≤ N := by
  classical
  have hstep : ∀ (k : κ) (W : ι → Set X), (∀ i, IsOpen (W i)) ∧ ⋃ i, W i = univ →
      ∃ W' : ι → Set X, (∀ i, IsOpen (W' i)) ∧ (∀ i, W' i ⊆ W i) ∧ ⋃ i, W' i = univ ∧
        (∀ i, ∀ x ∉ F k, x ∈ W i → x ∈ W' i) ∧
        ∀ x ∈ F k, ∀ S : Finset ι, (∀ i ∈ S, x ∈ W' i) → S.card ≤ N := by
    rintro k W ⟨hW, hWc⟩
    obtain ⟨G, hG, hGW, hGc, hGo⟩ := hdim k W hW (hWc ▸ subset_univ _)
    refine ⟨fun i => W i ∩ (G i ∪ (F k)ᶜ),
      fun i => (hW i).inter ((hG i).union (hFc k).isOpen_compl), fun i => inter_subset_left,
      ?_, fun i x hx hxW => ⟨hxW, Or.inr hx⟩, fun x hx S hS => ?_⟩
    · refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ F k
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hGc hx)
        exact mem_iUnion.mpr ⟨i, hGW i hi, Or.inl hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hWc.symm ▸ mem_univ x)
        exact mem_iUnion.mpr ⟨i, hi, Or.inr hx⟩
    · exact hGo x S fun i hi => ((hS i hi).2).resolve_right fun h => h hx
  let next : (k : κ) → (ι → Set X) → ι → Set X := fun k P =>
    if h : (∀ i, IsOpen (P i)) ∧ ⋃ i, P i = univ then (hstep k P h).choose else P
  let W : κ → ι → Set X := wellFounded_lt.fix fun k prev =>
    next k fun i => U i ∩ ⋂ j, ⋂ h : j < k, prev j h i
  let P : κ → ι → Set X := fun k i => U i ∩ ⋂ j, ⋂ _ : j < k, W j i
  have hW : ∀ k, W k = next k (P k) := fun k => wellFounded_lt.fix_eq _ k
  have hfin : ∀ x : X, ∃ (O : Set X) (T : Finset κ), IsOpen O ∧ x ∈ O ∧
      ∀ k, (F k ∩ O).Nonempty → k ∈ T := by
    intro x
    obtain ⟨t, ht, h⟩ := hFlf x
    obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.mp ht
    exact ⟨O, h.toFinset, hOo, hxO, fun k hk => h.mem_toFinset.mpr
      (hk.mono (inter_subset_inter_right _ hO))⟩
  have hspec : ∀ k, ((∀ i, IsOpen (P k i)) ∧ ⋃ i, P k i = univ) →
      (∀ i, IsOpen (W k i)) ∧ (∀ i, W k i ⊆ P k i) ∧ ⋃ i, W k i = univ ∧
        (∀ i, ∀ x ∉ F k, x ∈ P k i → x ∈ W k i) ∧
        ∀ x ∈ F k, ∀ S : Finset ι, (∀ i ∈ S, x ∈ W k i) → S.card ≤ N := by
    intro k h
    have e : W k = (hstep k (P k) h).choose := (hW k).trans (dite_eq_left h)
    rw [e]
    exact (hstep k (P k) h).choose_spec
  have hstable : ∀ (O : Set X) (Q : Set κ) (M : κ) (i : ι),
      (∀ k, ((∀ i, IsOpen (P k i)) ∧ ⋃ i, P k i = univ) → k ∈ Q → True) →
      (∀ j ∈ Q, (∀ i, IsOpen (P j i)) ∧ ⋃ i, P j i = univ) → M ∈ Q →
      (∀ j, j ∈ Q → M < j → Disjoint (F j) O) → (∀ j l, j ∈ Q → l < j → l ∈ Q) →
      ∀ y ∈ O, y ∈ W M i → ∀ j ∈ Q, y ∈ W j i := by
    intro O Q M i _ hQ hM hdis hdown y hyO hy j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hj
      have hPM := (hspec M (hQ M hM)).2.1 i hy
      rcases lt_trichotomy j M with h | rfl | h
      · exact mem_iInter₂.mp hPM.2 j h
      · exact hy
      refine (hspec j (hQ j hj)).2.2.2.1 i y
        (fun hyF => disjoint_left.mp (hdis j hj h) hyF hyO) ⟨hPM.1, mem_iInter₂.mpr ?_⟩
      exact fun l hl => ih l hl (hdown j l hj hl)
  have hnone : ∀ (O : Set X) (Q : Set κ) (i : ι),
      (∀ j ∈ Q, (∀ i, IsOpen (P j i)) ∧ ⋃ i, P j i = univ) →
      (∀ j ∈ Q, Disjoint (F j) O) → (∀ j l, j ∈ Q → l < j → l ∈ Q) →
      ∀ y ∈ O, y ∈ U i → ∀ j ∈ Q, y ∈ W j i := by
    intro O Q i hQ hdis hdown y hyO hy j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hj
      refine (hspec j (hQ j hj)).2.2.2.1 i y
        (fun hyF => disjoint_left.mp (hdis j hj) hyF hyO) ⟨hy, mem_iInter₂.mpr ?_⟩
      exact fun l hl => ih l hl (hdown j l hj hl)
  have hcore : ∀ (Q : Set κ), (∀ j ∈ Q, (∀ i, IsOpen (P j i)) ∧ ⋃ i, P j i = univ) →
      (∀ j l, j ∈ Q → l < j → l ∈ Q) →
      (∀ i, IsOpen (U i ∩ ⋂ j ∈ Q, W j i)) ∧ ⋃ i, (U i ∩ ⋂ j ∈ Q, W j i) = univ := by
    intro Q hQ hdown
    have hloc : ∀ x : X, ∃ (O : Set X) (A : ι → Set X), IsOpen O ∧ x ∈ O ∧
        (∀ i, IsOpen (A i)) ∧ (⋃ i, A i = univ) ∧
        ∀ i, ∀ y ∈ O, (y ∈ U i ∩ ⋂ j ∈ Q, W j i ↔ y ∈ A i) := by
      intro x
      obtain ⟨O, T, hO, hxO, hT⟩ := hfin x
      let T' := T.filter fun k => k ∈ Q ∧ (F k ∩ O).Nonempty
      have hout : ∀ j ∈ Q, j ∉ T' → Disjoint (F j) O := fun j hj hjT => by
        rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
        exact fun h => hjT (Finset.mem_filter.mpr ⟨hT j h, hj, h⟩)
      by_cases hne : T'.Nonempty
      swap
      · refine ⟨O, U, hO, hxO, hU, hUc, fun i y hy => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩⟩
        refine mem_iInter₂.mpr fun j hj => hnone O Q i hQ (fun j hj => hout j hj
          fun h => hne ⟨j, h⟩) hdown y hy h j hj
      set M := T'.max' hne with hM
      have hMQ : M ∈ Q := (Finset.mem_filter.mp (T'.max'_mem hne)).2.1
      have hsp := hspec M (hQ M hMQ)
      refine ⟨O, W M, hO, hxO, hsp.1, hsp.2.2.1, fun i y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact mem_iInter₂.mp h.2 M hMQ
      refine ⟨((hsp.2.1 i h)).1, mem_iInter₂.mpr fun j hj => ?_⟩
      exact hstable O Q M i (fun _ _ _ => trivial) hQ hMQ
        (fun j hj hMj => hout j hj fun hjT => not_lt.mpr (T'.le_max' j hjT) hMj) hdown y hy h j hj
    refine ⟨fun i => isOpen_iff_forall_mem_open.mpr fun x hx => ?_, eq_univ_of_forall fun x => ?_⟩
    · obtain ⟨O, A, hO, hxO, hA, -, h⟩ := hloc x
      exact ⟨O ∩ A i, fun y hy => (h i y hy.1).mpr hy.2, hO.inter (hA i),
        hxO, (h i x hxO).mp hx⟩
    · obtain ⟨O, A, -, hxO, -, hAc, h⟩ := hloc x
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hAc.symm ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨i, (h i x hxO).mpr hi⟩
  have hP : ∀ k, (∀ i, IsOpen (P k i)) ∧ ⋃ i, P k i = univ := by
    intro k
    induction k using WellFoundedLT.induction with
    | ind k ih => exact hcore (Iio k) ih fun _ _ hj hl => hl.trans hj
  have h := hcore univ (fun j _ => hP j) fun _ _ _ _ => mem_univ _
  refine ⟨fun i => U i ∩ ⋂ j ∈ (univ : Set κ), W j i, h.1, fun i => inter_subset_left, h.2,
    fun x S hS => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hF.symm ▸ mem_univ x)
  exact (hspec k (hP k)).2.2.2.2 x hk S fun i hi => mem_iInter₂.mp (hS i hi).2 k (mem_univ _)

theorem exists_coloring_of_bounded_order [T2Space X] [ParacompactSpace X] {N : ℕ} {ι : Type*}
    (V : ι → Set X) (hV : ∀ i, IsOpen (V i)) (hVc : ⋃ i, V i = univ)
    (hVo : ∀ x, ∀ S : Finset ι, (∀ i ∈ S, x ∈ V i) → S.card ≤ N) :
    ∃ P : Fin N → Finset ι → Set X, (∀ c S, IsOpen (P c S)) ∧
      (∀ c S, (P c S).Nonempty → ∃ i, P c S ⊆ V i) ∧
      (∀ c S T, S ≠ T → Disjoint (P c S) (P c T)) ∧ ⋃ c, ⋃ S, P c S = univ := by
  classical
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate (s := univ) isClosed_univ V hV
    hVc.symm.subset
  let P : Fin N → Finset ι → Set X := fun c S => if S.card = c.1 + 1 then
    {x | (∀ a ∈ S, 0 < φ a x) ∧ ∀ a ∈ S, ∀ b ∉ S, φ b x < φ a x} else ∅
  have hP : ∀ (c : Fin N) S x, x ∈ P c S ↔ S.card = c.1 + 1 ∧ (∀ a ∈ S, 0 < φ a x) ∧
      ∀ a ∈ S, ∀ b ∉ S, φ b x < φ a x := by
    intro c S x
    simp only [P]
    split_ifs with h
    · exact ⟨fun hx => ⟨h, hx⟩, fun hx => hx.2⟩
    · exact ⟨fun hx => hx.elim, fun hx => absurd hx.1 h⟩
  refine ⟨P, fun c S => ?_, fun c S ⟨x, hx⟩ => ?_, fun c S T hST => ?_, ?_⟩
  · by_cases h : S.card = c.1 + 1
    swap
    · have : P c S = ∅ := ite_eq_right h
      rw [this]; exact isOpen_empty
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨-, hpos, hlt⟩ := (hP c S x).mp hx
    obtain ⟨t, ht, hfin⟩ := φ.locallyFinite x
    have h₁ : ∀ᶠ y in 𝓝 x, ∀ a ∈ S, 0 < φ a y := (Finset.eventually_all S).mpr fun a ha =>
      (φ a).continuous.continuousAt.eventually (lt_mem_nhds (hpos a ha))
    have h₂ : ∀ᶠ y in 𝓝 x, ∀ b ∈ hfin.toFinset, b ∉ S → ∀ a ∈ S, φ b y < φ a y := by
      refine (Finset.eventually_all _).mpr fun b _ => ?_
      by_cases hb : b ∈ S
      · exact Eventually.of_forall fun _ h => absurd hb h
      have : ∀ᶠ y in 𝓝 x, ∀ a ∈ S, φ b y < φ a y := (Finset.eventually_all S).mpr fun a ha =>
        (isOpen_lt (φ b).continuous (φ a).continuous).mem_nhds (hlt a ha b hb)
      exact this.mono fun _ h _ => h
    filter_upwards [h₁, h₂, ht] with y a₁ a₂ a₃
    refine (hP c S y).mpr ⟨h, a₁, fun a ha b hb => ?_⟩
    by_cases hbt : b ∈ hfin.toFinset
    · exact a₂ b hbt hb a ha
    have : φ b y = 0 := by
      by_contra h0
      exact hbt (hfin.mem_toFinset.mpr ⟨y, h0, a₃⟩)
    rw [this]; exact a₁ a ha
  · obtain ⟨hc, hpos, -⟩ := (hP c S x).mp hx
    obtain ⟨a, ha⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨a, fun y hy => hφ a (subset_tsupport _ ?_)⟩
    exact (((hP c S y).mp hy).2.1 a ha).ne'
  · refine disjoint_left.mpr fun x hS hT => hST ?_
    obtain ⟨cS, -, hltS⟩ := (hP c S x).mp hS
    obtain ⟨cT, -, hltT⟩ := (hP c T x).mp hT
    refine Finset.eq_of_subset_of_card_le (fun a ha => by_contra fun haT => ?_) (by omega)
    obtain ⟨b, hbT, hbS⟩ : ∃ b ∈ T, b ∉ S := by
      by_contra h
      push Not at h
      have := Finset.eq_of_subset_of_card_le h (by omega)
      exact haT (this ▸ ha)
    exact lt_asymm (hltS a ha b hbS) (hltT b hbT a haT)
  · refine eq_univ_of_forall fun x => ?_
    have hfin : {a | 0 < φ a x}.Finite :=
      (φ.locallyFinite.point_finite x).subset fun a ha => ne_of_gt ha
    let S := hfin.toFinset
    have hmem : ∀ a, a ∈ S ↔ 0 < φ a x := fun a => hfin.mem_toFinset
    have hle : S.card ≤ N := hVo x S fun a ha =>
      hφ a (subset_tsupport _ ((hmem a).mp ha).ne')
    have hne : S.Nonempty := by
      obtain ⟨a, ha⟩ := φ.exists_pos (mem_univ x)
      exact ⟨a, (hmem a).mpr ha⟩
    have h0 := Finset.card_pos.mpr hne
    refine mem_iUnion.mpr ⟨⟨S.card - 1, by omega⟩, mem_iUnion.mpr ⟨S, (hP _ _ _).mpr
      ⟨show S.card = S.card - 1 + 1 by omega, fun a ha => (hmem a).mp ha, fun a ha b hb => ?_⟩⟩⟩
    have : φ b x = 0 := le_antisymm (not_lt.mp fun h => hb ((hmem b).mpr h)) (φ.nonneg b x)
    rw [this]; exact (hmem a).mp ha

universe u v

theorem exists_manifold_coloring {m : ℕ} {H : Type*} [TopologicalSpace H] [LocallyCompactSpace H]
    {j : H → Fin m → ℝ} (hj : IsEmbedding j) (M : Type u) [TopologicalSpace M]
    [TopologicalSpace.MetrizableSpace M] [ChartedSpace H M] {ι : Type v}
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hUc : ⋃ i, U i = univ) :
    ∃ (N : ℕ) (J : Type (max u v)) (P : Fin N → J → Set M), (∀ c a, IsOpen (P c a)) ∧
      (∀ c a, (P c a).Nonempty → (∃ i, P c a ⊆ U i) ∧ ∃ x : M, P c a ⊆ (chartAt H x).source) ∧
      (∀ c a a', a ≠ a' → Disjoint (P c a) (P c a')) ∧ ⋃ c, ⋃ a, P c a = univ := by
  classical
  let := TopologicalSpace.metrizableSpaceMetric M
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hK : ∀ x : M, ∃ K : Set M, IsCompact K ∧ x ∈ interior K ∧
      K ⊆ (chartAt H x).source := fun x =>
    exists_compact_subset (chartAt H x).open_source (mem_chart_source _ x)
  choose K hKc hxK hKs using hK
  obtain ⟨O, hOo, hOc, hOlf, hOK⟩ := precise_refinement (fun x => interior (K x))
    (fun x => isOpen_interior) (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, hxK x⟩)
  obtain ⟨F, hFu, hFcl, hFO⟩ := exists_iUnion_eq_closed_subset hOo
    (fun x => hOlf.point_finite x) hOc
  have hFK : ∀ k, F k ⊆ K k := fun k => (hFO k).trans ((hOK k).trans interior_subset)
  have hFlf : LocallyFinite F := hOlf.subset hFO
  let J := Σ x : M, {y : M // y ∈ (chartAt H x).source}
  let U' : ι × M → Set M := fun q => U q.1 ∩ (chartAt H q.2).source
  have hU' : ∀ q, IsOpen (U' q) := fun q => (hU q.1).inter (chartAt H q.2).open_source
  have hU'c : ⋃ q, U' q = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hUc.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨(i, x), hi, mem_chart_source _ x⟩
  let := IsWellOrder.linearOrder (WellOrderingRel (α := M))
  have : WellFoundedLT M := WellOrderingRel.isWellOrder.wf
  have hdim : ∀ k, ∀ W : ι × M → Set M, (∀ i, IsOpen (W i)) → F k ⊆ ⋃ i, W i →
      ∃ G : ι × M → Set M, (∀ i, IsOpen (G i)) ∧ (∀ i, G i ⊆ W i) ∧ F k ⊆ ⋃ i, G i ∧
        ∀ x, ∀ S : Finset (ι × M), (∀ i ∈ S, x ∈ G i) → S.card ≤ 2 ^ m := by
    intro k W hW hFW
    set e := chartAt H k with he
    have hFs : F k ⊆ e.source := (hFK k).trans (hKs k)
    have hFcomp : IsCompact (F k) := (hKc k).of_isClosed_subset (hFcl k) (hFK k)
    have himg : IsCompact (j '' (e '' F k)) :=
      (hFcomp.image_of_continuousOn (e.continuousOn.mono hFs)).image hj.continuous
    have hW' : ∀ i, ∃ O : Set (Fin m → ℝ), IsOpen O ∧ j ⁻¹' O = e '' (e.source ∩ W i) :=
      fun i => hj.isInducing.isOpen_iff.mp
        (e.isOpen_image_of_subset_source (e.open_source.inter (hW i)) inter_subset_left)
    choose O' hO' hO'e using hW'
    obtain ⟨G, hG, hGW, hGc, hGo⟩ := exists_grid_refinement himg O' hO'
      (by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hFW hy)
        refine mem_iUnion.mpr ⟨i, ?_⟩
        change e y ∈ j ⁻¹' O' i
        rw [hO'e]; exact ⟨y, ⟨hFs hy, hi⟩, rfl⟩)
    refine ⟨fun i => e.source ∩ e ⁻¹' (j ⁻¹' G i),
      fun i => e.isOpen_inter_preimage ((hG i).preimage hj.continuous),
      fun i y hy => ?_, fun y hy => ?_, fun y S hS => ?_⟩
    · have h : e y ∈ j ⁻¹' O' i := hGW i hy.2
      rw [hO'e] at h
      obtain ⟨z, hz, hzy⟩ := h
      rw [e.injOn hz.1 hy.1 hzy] at hz
      exact hz.2
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hGc (mem_image_of_mem j (mem_image_of_mem e hy)))
      exact mem_iUnion.mpr ⟨i, hFs hy, hi⟩
    · exact hGo (j (e y)) S fun i hi => (hS i hi).2
  obtain ⟨V, hVo, hVU, hVc, hVn⟩ := exists_bounded_order_refinement F hFcl hFlf hdim hFu U' hU'
    hU'c
  obtain ⟨P, hPo, hPV, hPd, hPc⟩ := exists_coloring_of_bounded_order V hVo hVc hVn
  refine ⟨2 ^ m, _, P, hPo, fun c a h => ?_, hPd, hPc⟩
  obtain ⟨q, hq⟩ := hPV c a h
  exact ⟨⟨q.1, hq.trans ((hVU q).trans inter_subset_left)⟩,
    ⟨q.2, hq.trans ((hVU q).trans inter_subset_right)⟩⟩

end Novikov
