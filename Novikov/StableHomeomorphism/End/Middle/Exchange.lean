module

public import Novikov.StableHomeomorphism.End.Middle.Cobordism

@[expose] public section

noncomputable section

open Set Function Topology Metric
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.SmoothCobordism.LevelGroup Novikov.Fibering
open Novikov.SmoothCobordism.HandleHomology
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

theorem homologyMap_relative_eq_self {X : Type u} [TopologicalSpace X] (A : Set X) (f : C(X, X))
    (hf : f = ContinuousMap.id X) (h : MapsTo f A A) (n : ℕ)
    (x : (Relative.complex ℤ A).Homology n) :
    (Relative.inducedMap ℤ A A f h).homologyMap n x = x := by
  subst hf
  have : Relative.inducedMap ℤ A A (ContinuousMap.id X) h = ChainMap.id _ := by
    apply ChainMap.ext
    funext k
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact congrArg Submodule.Quotient.mk (push_id ℤ k z)
  rw [this, ChainMap.homologyMap_id, LinearMap.id_apply]

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

namespace Cut

variable (c d : Cut m W) [IsManifold (closedModel (m + 2)) ∞ W] [T2Space W]
  [SecondCountableTopology W]

theorem exists_handle_exchange [SimplyConnectedSpace W] [SimplyConnectedSpace c.S]
    [SimplyConnectedSpace d.S] (hsub : d.side ⊆ interior c.side) (hc : IsCompact (region c d))
    {r : ℕ} (hr : 2 ≤ r) (hrm : r + 2 ≤ m)
    (hlow : ∀ i < r, Subsingleton ((pairComplex c.sideLevel (c.beyond d)).Homology i))
    (κ : (pairComplex c.sideLevel (c.beyond d)).Homology (r + 1)) :
    ∃ e : Cut m W, d.side ⊆ interior e.side ∧ e.side ⊆ interior c.side ∧
      SimplyConnectedSpace e.S ∧
      (∀ i, i ≠ r + 1 → Subsingleton ((pairComplex c.sideLevel (c.beyond e)).Homology i)) ∧
      ∃ a : (pairComplex c.sideLevel (c.beyond e)).Homology (r + 1),
        (∀ x, ∃ k : ℤ, x = k • a) ∧
        (tripleIncl c.sideLevel (c.beyond e)).homologyMap (r + 1) a =
          (tripleIncl c.sideLevel (c.beyond d)).homologyMap (r + 1) κ := by
  have : Nonempty d.S := PathConnectedSpace.nonempty
  have hR : SimplyConnectedSpace (region c d) := c.simplyConnectedSpace_region d hsub
  set K := regionCobordism c d hsub hc with hK
  have : SimplyConnectedSpace K.total := hR
  let j : C(K.total, c.side) :=
    ⟨fun x => ⟨(c.regionPoint d hsub hc x).1, (c.regionPoint d hsub hc x).2.1⟩,
      Continuous.subtype_mk (continuous_subtype_val (p := fun x => x ∈ region c d)) _⟩
  have hj : IsEmbedding j :=
    IsEmbedding.of_comp j.continuous continuous_subtype_val
      (IsEmbedding.subtypeVal (p := fun x => x ∈ region c d))
  have hjr : range j = c.beyond d := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (c.regionPoint d hsub hc y).2.2
    · intro hx
      exact ⟨(⟨x.1, x.2, hx⟩ : region c d), Subtype.ext rfl⟩
  have hjl : range K.lower = j ⁻¹' c.sideLevel := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, rfl⟩
    · rintro ⟨s, hs⟩
      exact ⟨(⟨s, mem_univ _⟩ : (univ : Set c.S)), Subtype.ext hs⟩
  have : SimplyConnectedSpace (thicken c.S) :=
    (Homeomorph.Set.univ c.S).toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace (thicken d.S) :=
    (Homeomorph.Set.univ d.S).toHomotopyEquiv.simplyConnectedSpace
  have hπ (x : thicken c.S) : Bijective (FundamentalGroup.map
      ⟨K.lower, K.lower_isSmoothEmbedding.contMDiff.continuous⟩ x) :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
  have hπ' (x : thicken d.S) : Bijective (FundamentalGroup.map
      ⟨K.upper, K.upper_isSmoothEmbedding.contMDiff.continuous⟩ x) :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
  let : MulAction PUnit.{u + 1} K.total :=
    { smul := fun _ x => x
      mul_smul := fun _ _ _ => rfl
      one_smul := fun _ => rfl }
  have : ContinuousConstSMul PUnit.{u + 1} K.total := ⟨fun _ => continuous_id⟩
  let P : C(K.total, K.total) := ContinuousMap.id K.total
  have hP : IsQuotientCoveringMap P PUnit.{u + 1} :=
    { IsQuotientMap.id with
      continuous_const_smul := fun _ => continuous_id
      apply_eq_iff_mem_orbit := fun {x y} =>
        ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
      disjoint := fun _ => ⟨univ, Filter.univ_mem, fun _ _ => Subsingleton.elim _ _⟩ }
  have hPs : ∀ (g : PUnit.{u + 1}) (x : K.total), P (g • x) = P x :=
    fun g _ => hP.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  obtain ⟨e₀, he₀, -⟩ := ClosedExcision.quasiIso_embeddingPair j hj (U := c.sideLevel)
    (V := c.beyond d) hjr hjl
  have hlow' (i : ℕ) (hi : i < r) :
      Subsingleton (Relative.Homology ℤ (P ⁻¹' range K.lower) i) := by
    have := hlow i hi
    exact (e₀.homologyEquiv he₀ i).injective.subsingleton
  have hupp (i : ℕ) (hi : i ≤ 1) :
      Subsingleton (Relative.Homology ℤ (P ⁻¹' range K.upper) i) := by
    have : PathConnectedSpace (range K.upper) := isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_range K.upper_isSmoothEmbedding.contMDiff.continuous)
    exact subsingleton_relative_of_simplyConnected (range K.upper) i hi
  let j₁ : C(P ⁻¹' (univ : Set K.total), c.side) := j.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hj₁ : IsEmbedding j₁ := hj.comp IsEmbedding.subtypeVal
  have hj₁r : range j₁ = c.beyond d := by
    rw [← hjr]
    exact Subset.antisymm (range_subset_iff.2 fun y => ⟨y.1, rfl⟩)
      (range_subset_iff.2 fun x => ⟨⟨x, mem_univ _⟩, rfl⟩)
  have hj₁l : sublevelPair P (range K.lower) univ = j₁ ⁻¹' c.sideLevel := by
    ext x
    exact Set.ext_iff.1 hjl x.1
  obtain ⟨e₁, he₁, he₁f⟩ := ClosedExcision.quasiIso_embeddingPair j₁ hj₁ (U := c.sideLevel)
    (V := c.beyond d) hj₁r hj₁l
  set κ' := (e₁.homologyEquiv he₁ (r + 1)).symm κ with hκ'
  obtain ⟨f₀⟩ := K.nonempty_morseFunction
  obtain ⟨g, η, p, -, hp, hpv, hrest, b, hb, hbκ⟩ :=
    RelativeCobordism.exists_single_handle_representing (c := K) hr hrm hπ hπ' P hP hlow' hupp
      f₀ κ'
  have hpc : p ∈ g.criticalPoints := hp.1
  have hcrit (q : K.total) (hq : q ∈ g.criticalPoints) : g q = 1 / 4 ∨ g q ∈ Ioo (1 / 2 : ℝ) 1 := by
    by_cases h : q = p
    · exact Or.inl (h ▸ hpv)
    · exact Or.inr (hrest q hq h)
  have hhalf (q : K.total) (hq : q ∈ g.criticalPoints) : g q ≠ 1 / 2 := by
    intro h
    rcases hcrit q hq with h' | h'
    · rw [h] at h'
      norm_num at h'
    · exact absurd h'.1 (by rw [h]; exact lt_irrefl _)
  have heq (q : K.total) (hq : q ∈ g.criticalPoints) (hq' : g q ≤ 1 / 2) : q = p := by
    by_contra h
    exact absurd hq' (not_le.2 (hrest q hq h).1)
  obtain ⟨e, hde, hec, helev, hecos⟩ := c.exists_cut_of_morse d hsub hc g hhalf
  have hesc : SimplyConnectedSpace e.S := by
    have hb8 (q : K.total) (hq : q ∈ g.criticalPoints) : (1 / 8 : ℝ) < g q := by
      rcases hcrit q hq with h | h
      · rw [h]
        norm_num
      · exact lt_trans (by norm_num) h.1
    have h0 := isGoodLevel_base (ξ := η) (fun v => hπ v) (b := 1 / 8) (by norm_num) (by norm_num)
      hb8
    have h1 := isGoodLevel_step (ξ := η) (b := 1 / 8) (t := 1 / 8) (v := 1 / 4) (t' := 1 / 2)
      (d := r) (m := m + 1 - r) (by omega) (by omega) (by omega) (by norm_num) le_rfl
      (by norm_num) (by norm_num) (by norm_num) hb8
      (fun q hq h => (hcrit q hq).resolve_right fun h' => absurd h.2 (not_le.2 h'.1))
      (fun q hq h => by
        rw [heq q hq (by rw [h]; norm_num)]
        exact hp) h0
    have : PathConnectedSpace (levelSet g (1 / 2)) := h1.1
    have : SimplyConnectedSpace (levelSet g (1 / 2)) := simplyConnectedSpace_of_reflects _ h1.2.1
    have hmem (s : e.S) : ∃ y, (c.regionPoint d hsub hc y).1 = e.map (s, 0) ∧ g y = 1 / 2 :=
      (helev _).1 ⟨s, rfl⟩
    have hR' (s : e.S) : e.map (s, 0) ∈ region c d := by
      obtain ⟨y, hy, -⟩ := hmem s
      exact hy ▸ (c.regionPoint d hsub hc y).2
    let φ : e.S → levelSet g (1 / 2) := fun s =>
      ⟨(⟨e.map (s, 0), hR' s⟩ : region c d), by
        obtain ⟨y, hy, hy'⟩ := hmem s
        have : y = (⟨e.map (s, 0), hR' s⟩ : region c d) := Subtype.ext hy
        exact this ▸ hy', fun ⟨q, _⟩ => isEmptyElim q.1⟩
    have hφc : Continuous φ :=
      Continuous.subtype_mk (Continuous.subtype_mk e.continuous_level _) _
    have hφ : Bijective φ := by
      refine ⟨fun s t h => e.injective_level ?_, fun z => ?_⟩
      · exact congrArg (fun z : levelSet g (1 / 2) => (c.regionPoint d hsub hc z.1).1) h
      · obtain ⟨s, hs⟩ := (helev _).2 ⟨z.1, rfl, z.2.1⟩
        exact ⟨s, Subtype.ext (Subtype.ext hs)⟩
    exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ)
      hφc).toHomotopyEquiv.simplyConnectedSpace
  let Y : Set K.total := g ⁻¹' Iic (1 / 2)
  let j₂ : C(P ⁻¹' Y, c.side) := j.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hj₂ : IsEmbedding j₂ := hj.comp IsEmbedding.subtypeVal
  have hj₂r : range j₂ = c.beyond e := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (hecos _ (j y.1).2).2 ⟨y.1, rfl, y.2⟩
    · intro hx
      obtain ⟨y, hy, hy'⟩ := (hecos x.1 x.2).1 hx
      exact ⟨⟨y, hy'⟩, Subtype.ext hy⟩
  have hj₂l : sublevelPair P (range K.lower) Y = j₂ ⁻¹' c.sideLevel := by
    ext x
    exact Set.ext_iff.1 hjl x.1
  obtain ⟨e₂, he₂, he₂f⟩ := ClosedExcision.quasiIso_embeddingPair j₂ hj₂ (U := c.sideLevel)
    (V := c.beyond e) hj₂r hj₂l
  have hvan (i : ℕ) (hi : i ≠ r + 1) :
      Subsingleton (Relative.Homology ℤ (sublevelPair P (range K.lower) Y) i) := by
    have h := (RelativeCobordism.MorseFunction.GradientLikeField.exists_basis_homology_sublevel η (a := 0)
      (b := 1 / 2) le_rfl (by norm_num) (by norm_num)
      (fun q hq => ⟨(by
        rcases hcrit q hq with h | h
        · rw [h]
          norm_num
        · exact (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) h.1).ne'), hhalf q hq⟩)
      (l := r + 1) (by omega)
      (fun q hq h => by
        rw [heq q hq h.2.le]
        exact hp) P hP).1 i hi
    rwa [RelativeCobordism.MorseFunction.GradientLikeField.preimage_Iic_zero] at h
  refine ⟨e, hde, hec, hesc, fun i hi => ?_, e₂.homologyMap (r + 1) (b PUnit.unit),
    fun x => ?_, ?_⟩
  · have := hvan i hi
    exact (e₂.homologyEquiv he₂ i).symm.injective.subsingleton
  · obtain ⟨y, rfl⟩ := (he₂ (r + 1)).surjective x
    obtain ⟨v, rfl⟩ := hb.surjective y
    refine ⟨v (PUnit.unit, PUnit.unit), ?_⟩
    have hv : v = Finsupp.single (PUnit.unit, PUnit.unit) (v (PUnit.unit, PUnit.unit)) := by
      refine Finsupp.ext fun w => ?_
      obtain rfl : w = (PUnit.unit, PUnit.unit) := rfl
      rw [Finsupp.single_eq_same]
    conv_lhs => rw [hv]
    rw [orbitSum_single, map_zsmul]
    exact congrArg (fun z => v (PUnit.unit, PUnit.unit) • e₂.homologyMap (r + 1) z)
      (homologyMap_relative_eq_self _ _ (ContinuousMap.ext fun _ => Subtype.ext rfl) _ _ _)
  · have hκ : κ = e₁.homologyMap (r + 1) κ' :=
      ((e₁.homologyEquiv he₁ (r + 1)).apply_symm_apply κ).symm
    have hcomm : (tripleIncl c.sideLevel (c.beyond e)).comp e₂ =
        ((tripleIncl c.sideLevel (c.beyond d)).comp e₁).comp
          (tripleIn P (A := range K.lower) (subset_univ Y)) := by
      apply ChainMap.ext
      funext k
      apply LinearMap.ext
      intro y
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change (tripleIncl c.sideLevel (c.beyond e)).f k (e₂.f k (Submodule.Quotient.mk z)) =
        (tripleIncl c.sideLevel (c.beyond d)).f k (e₁.f k
          (Submodule.Quotient.mk (push ℤ (stepMap P (subset_univ Y)) k z)))
      rw [he₂f k z, he₁f k (push ℤ (stepMap P (subset_univ Y)) k z)]
      change Submodule.Quotient.mk (push ℤ j₂ k z) =
        Submodule.Quotient.mk (push ℤ j₁ k (push ℤ (stepMap P (subset_univ Y)) k z))
      exact congrArg Submodule.Quotient.mk (push_comp ℤ (stepMap P (subset_univ Y)) j₁ k z).symm
    rw [hκ, ← hbκ]
    have := congrArg (fun F => F.homologyMap (r + 1) (b PUnit.unit)) hcomm
    simpa only [ChainMap.homologyMap_comp, LinearMap.comp_apply] using this

end Cut

end Novikov.EndCollar
