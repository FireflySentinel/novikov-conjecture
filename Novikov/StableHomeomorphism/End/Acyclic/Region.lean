module

public import Novikov.StableHomeomorphism.End.Acyclic.Far

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

theorem exists_sum_chain {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (z : Chains ℤ (X ⊕ Y) n) : ∃ (a : Chains ℤ X n) (b : Chains ℤ Y n),
      z = push ℤ (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)) n a +
        push ℤ (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)) n b := by
  induction z using Chains.induction with
  | z => exact ⟨0, 0, by rw [map_zero, map_zero, add_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a + a', b + b', by rw [map_add, map_add, add_add_add_comm]⟩
  | unit sg r =>
    have h : (∃ τ : SingularSimplex X n, sg = (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)).comp τ) ∨
        ∃ τ : SingularSimplex Y n, sg = (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)).comp τ := by
      have : PreconnectedSpace (Simplex n) := inferInstance
      rcases Sum.isPreconnected_iff.1 (isPreconnected_range sg.continuous) with
        ⟨t, -, ht⟩ | ⟨t, -, ht⟩
      · have hm (x : Simplex n) : ∃ y, sg x = Sum.inl y := by
          obtain ⟨y, -, hy⟩ := ht ▸ mem_range_self (f := sg) x
          exact ⟨y, hy.symm⟩
        choose τ hτ using hm
        refine Or.inl ⟨⟨τ, (IsEmbedding.inl (X := X) (Y := Y)).isInducing.continuous_iff.2 ?_⟩, ContinuousMap.ext hτ⟩
        rw [show Sum.inl ∘ τ = sg from funext fun x => (hτ x).symm]
        exact sg.continuous
      · have hm (x : Simplex n) : ∃ y, sg x = Sum.inr y := by
          obtain ⟨y, -, hy⟩ := ht ▸ mem_range_self (f := sg) x
          exact ⟨y, hy.symm⟩
        choose τ hτ using hm
        refine Or.inr ⟨⟨τ, (IsEmbedding.inr (X := X) (Y := Y)).isInducing.continuous_iff.2 ?_⟩, ContinuousMap.ext hτ⟩
        rw [show Sum.inr ∘ τ = sg from funext fun x => (hτ x).symm]
        exact sg.continuous
    rcases h with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
    · exact ⟨r • generator τ, 0, by rw [map_zero, add_zero, map_smul, push_generator]⟩
    · exact ⟨0, r • generator τ, by rw [map_zero, zero_add, map_smul, push_generator]⟩

namespace Cut

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W] [T2Space W]
  (c c' : Cut m W)

omit [T2Space W] in
theorem exists_cosideRetraction :
    ∃ (O : Set W) (r : C(O, c.coside)), IsOpen O ∧ c.coside ⊆ O ∧
      (∀ x : O, (x : W) ∈ c.coside → (r x : W) = x) ∧
        ∀ x : O, (x : W) ∉ c.coside → (r x : W) ∈ c.level := by
  classical
  set O : Set W := c.sideᶜ ∪ range c.map with hO
  have hOo : IsOpen O := c.isClosed.isOpen_compl.union c.smooth.isOpenEmbedding.isOpen_range
  have hsub : c.coside ⊆ O := fun x hx => by
    by_cases h : x ∈ c.side
    · obtain ⟨s, rfl⟩ := c.mem_level h hx
      exact Or.inr (mem_range_self _)
    · exact Or.inl h
  rcases isEmpty_or_nonempty c.S with hS | hS
  · have hu (x : O) : (x : W) ∈ c.coside := fun hx =>
      x.2.elim (fun h => h (interior_subset hx)) fun ⟨p, _⟩ => (hS.false p.1).elim
    exact ⟨O, ⟨fun x => ⟨x.1, hu x⟩, continuous_subtype_val.subtype_mk _⟩, hOo, hsub,
      fun _ _ => rfl, fun x hx => (hx (hu x)).elim⟩
  have : Nonempty (c.S × ℝ) := ⟨(Classical.arbitrary c.S, 0)⟩
  set e := c.smooth.isOpenEmbedding.toOpenPartialHomeomorph c.map with he
  have hinv (p : c.S × ℝ) : e.symm (c.map p) = p :=
    c.smooth.isOpenEmbedding.toOpenPartialHomeomorph_left_inv c.map
  set g : O → W := fun x => if x.1 ∈ c.coside then x.1 else c.map ((e.symm x.1).1, 0) with hg
  have hrange (x : O) (hx : x.1 ∈ c.side) : x.1 ∈ range c.map :=
    x.2.resolve_left fun h => h hx
  have hmem (x : O) : g x ∈ c.coside := by
    by_cases h : x.1 ∈ c.coside
    · simpa only [hg, ite_eq_left h] using h
    · simp only [hg, ite_eq_right h]
      exact (c.mem_coside _ 0).2 le_rfl
  have h1 : ContinuousOn g (Subtype.val ⁻¹' c.coside) :=
    continuous_subtype_val.continuousOn.congr fun x hx => ite_eq_left hx
  have h2 : ContinuousOn g (Subtype.val ⁻¹' c.side) := by
    have h3 : ContinuousOn (fun x : O => c.map ((e.symm x.1).1, 0))
        (Subtype.val ⁻¹' c.side) :=
      c.continuous_level.comp_continuousOn (continuous_fst.comp_continuousOn
        (e.continuousOn_symm.comp continuous_subtype_val.continuousOn fun x hx => by
          rw [he, c.smooth.isOpenEmbedding.toOpenPartialHomeomorph_target]
          exact hrange x hx))
    refine h3.congr fun x hx => ?_
    by_cases h : x.1 ∈ c.coside
    · obtain ⟨s, hs⟩ := c.mem_level hx h
      simp only [hg, ite_eq_left h]
      rw [← hs, hinv]
    · exact ite_eq_right h
  have hcont : Continuous g := by
    have hU : (univ : Set O) = Subtype.val ⁻¹' c.coside ∪ Subtype.val ⁻¹' c.side := by
      rw [← preimage_union, union_comm, c.side_union_coside, preimage_univ]
    rw [← continuousOn_univ, hU]
    exact h1.union_of_isClosed h2 (c.isClosed_coside.preimage continuous_subtype_val)
      (c.isClosed.preimage continuous_subtype_val)
  refine ⟨O, ⟨fun x => ⟨g x, hmem x⟩, hcont.subtype_mk _⟩, hOo, hsub,
    fun x hx => ite_eq_left hx, fun x hx => ?_⟩
  change g x ∈ c.level
  simp only [hg, ite_eq_right hx]
  exact mem_range_self _

theorem exists_region_fundamentalChain (ν : OrientationFamily W (m + 2))
    (hcc : c'.side ⊆ interior c.side) (hcol : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, c.map (s, t) ∉ c'.side)
    (hcpt : IsCompact (c.side ∩ c'.coside))
    (fM : C(c.S, (c.side ∩ c'.coside : Set W))) (hfM : ∀ s, (fM s : W) = c.map (s, 0))
    (fN : C(c'.S, (c.side ∩ c'.coside : Set W))) (hfN : ∀ s, (fN s : W) = c'.map (s, 0)) :
    ∃ (z : Chains ℤ (c.side ∩ c'.coside : Set W) (m + 2)) (a : Chains ℤ c.S (m + 1))
      (b : Chains ℤ c'.S (m + 1)),
      boundary ℤ (m + 1) z = push ℤ fM (m + 1) a + push ℤ fN (m + 1) b ∧
        IsFundamentalChain (∅ : Set c'.S) m b := by
  let Z : Set W := c.side ∩ c'.coside
  have hZ : IsClosed Z := c.isClosed.inter c'.isClosed_coside
  set A : Set Z := Subtype.val ⁻¹' (c.level ∪ c'.level) with hAdef
  have hsub : c'.side ⊆ c.side := hcc.trans interior_subset
  have hM (s : c.S) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c.map (s, t) ∈ Z :=
    ⟨(c.mem_side s t).2 ht.1, fun h => hcol s t ht (interior_subset h)⟩
  have hMlevel : c.level ⊆ c'.coside := by
    rintro _ ⟨s, rfl⟩
    exact (hM s 0 ⟨le_rfl, zero_le_one⟩).2
  have hNlevel : c'.level ⊆ c.side := c'.level_subset_side.trans hsub
  obtain ⟨ε, hε, hεc⟩ := c'.exists_collar_subset
    (U := interior c.side \ c.map '' (univ ×ˢ Icc (0 : ℝ) 1))
    (isOpen_interior.sdiff ((isCompact_univ.prod isCompact_Icc).image
      c.smooth.isOpenEmbedding.continuous).isClosed) (fun s => by
      have h1 : c'.map (s, 0) ∈ c'.side := (c'.mem_side s 0).2 le_rfl
      refine ⟨hcc h1, ?_⟩
      rintro ⟨⟨s', t⟩, ⟨-, ht⟩, e⟩
      exact hcol s' t ht (e ▸ h1))
  have hN (s : c'.S) (t : ℝ) (ht : t ∈ Icc (-ε) 0) : c'.map (s, t) ∈ Z :=
    ⟨interior_subset (hεc s t ht).1, (c'.mem_coside s t).2 ht.2⟩
  obtain ⟨O₁, r₁, hO₁, hsub₁, -, hrid₁, hrl₁⟩ := c.exists_levelRetraction
  obtain ⟨O₂, r₂, hO₂, hsub₂, hrid₂, hrl₂⟩ := c'.exists_cosideRetraction
  let j₁ : C(O₁, W) := ⟨fun y => r₁ y, continuous_subtype_val.comp r₁.continuous⟩
  set O : Set W := Subtype.val '' (j₁ ⁻¹' O₂) with hOdef
  have hO : IsOpen O := hO₁.isOpenMap_subtype_val _ (hO₂.preimage j₁.continuous)
  have hOO₁ : O ⊆ O₁ := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hr₁ (y : O) : (r₁ ⟨y, hOO₁ y.2⟩ : W) ∈ O₂ := by
    obtain ⟨z, hz, e⟩ := y.2
    have : (⟨y, hOO₁ y.2⟩ : O₁) = z := Subtype.ext e.symm
    rw [this]
    exact hz
  let q : C(O, O₂) := ⟨fun y => ⟨r₁ ⟨y, hOO₁ y.2⟩, hr₁ y⟩,
    (j₁.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  have hmem (y : O) : (r₂ (q y) : W) ∈ Z := by
    refine ⟨?_, (r₂ (q y)).2⟩
    by_cases h : (q y : W) ∈ c'.coside
    · rw [hrid₂ (q y) h]
      exact (r₁ _).2
    · exact hNlevel (hrl₂ (q y) h)
  let r : C(O, Z) := ⟨fun y => ⟨r₂ (q y), hmem y⟩,
    (continuous_subtype_val.comp (r₂.continuous.comp q.continuous)).subtype_mk _⟩
  have hsubO : Z ⊆ O := fun y hy => by
    refine ⟨⟨y, hsub₁ hy.1⟩, ?_, rfl⟩
    change (r₁ ⟨y, hsub₁ hy.1⟩ : W) ∈ O₂
    rw [hrid₁ ⟨y, hsub₁ hy.1⟩ hy.1]
    exact hsub₂ hy.2
  have hrid (y : O) (hy : (y : W) ∈ Z) : (r y : W) = y := by
    have h1 : (q y : W) = y := hrid₁ ⟨y, hOO₁ y.2⟩ hy.1
    change (r₂ (q y) : W) = y
    rw [hrid₂ (q y) (show (q y : W) ∈ c'.coside from h1.symm ▸ hy.2), h1]
  have hrA (y : O) (hy : (y : W) ∉ Z) : r y ∈ A := by
    change (r₂ (q y) : W) ∈ c.level ∪ c'.level
    by_cases h : (y : W) ∈ c.side
    · have h1 : (q y : W) = y := hrid₁ ⟨y, hOO₁ y.2⟩ h
      refine Or.inr (hrl₂ (q y) fun h2 => hy ⟨h, ?_⟩)
      exact h1 ▸ h2
    · have h1 : (q y : W) ∈ c.level := hrl₁ ⟨y, hOO₁ y.2⟩ h
      rw [hrid₂ (q y) (hMlevel h1)]
      exact Or.inl h1
  have hint (x : Z) (hx : x ∉ A) : (x : W) ∈ interior Z := by
    have h1 : (x : W) ∈ interior c.side := by
      by_contra h
      exact hx (Or.inl (c.mem_level x.2.1 h))
    have h2 : (x : W) ∉ c'.side := fun h => hx (Or.inr (c'.mem_level h x.2.2))
    exact interior_maximal (s := Z) (t := interior c.side ∩ c'.sideᶜ)
      (fun y hy => ⟨interior_subset hy.1, fun h => hy.2 (interior_subset h)⟩)
      (isOpen_interior.inter c'.isClosed.isOpen_compl) ⟨h1, h2⟩
  obtain ⟨μ⟩ := nonempty_fundamentalFamily_of_retraction ν hZ hO hsubO r hrid hrA hint
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hcpt
  let fS : c.S ⊕ c'.S → A := Sum.elim
    (fun s => ⟨⟨c.map (s, 0), hM s 0 ⟨le_rfl, zero_le_one⟩⟩, Or.inl ⟨s, rfl⟩⟩)
    (fun s => ⟨⟨c'.map (s, 0), hN s 0 ⟨by linarith, le_rfl⟩⟩, Or.inr ⟨s, rfl⟩⟩)
  have hdisj (s : c.S) (s' : c'.S) (t t' : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (-ε) 0) :
      c.map (s, t) ≠ c'.map (s', t') := fun e =>
    (hεc s' t' ht').2 ⟨(s, t), ⟨mem_univ _, ht⟩, e⟩
  have hfS : IsHomeomorph fS := by
    refine isHomeomorph_iff_continuous_bijective.2 ⟨?_, ?_, ?_⟩
    · exact continuous_sum_dom.2 ⟨(c.continuous_level.subtype_mk _).subtype_mk _,
        (c'.continuous_level.subtype_mk _).subtype_mk _⟩
    · rintro (s | s) (t | t) h
      all_goals have h' := congrArg (fun a : A => (a.1.1 : W)) h
      · exact congrArg _ (c.injective_level h')
      · exact (hdisj s t 0 0 ⟨le_rfl, zero_le_one⟩ ⟨by linarith, le_rfl⟩ h').elim
      · exact (hdisj t s 0 0 ⟨le_rfl, zero_le_one⟩ ⟨by linarith, le_rfl⟩ h'.symm).elim
      · exact congrArg _ (c'.injective_level h')
    · rintro ⟨x, ⟨s, hs⟩ | ⟨s, hs⟩⟩
      · exact ⟨Sum.inl s, Subtype.ext (Subtype.ext hs)⟩
      · exact ⟨Sum.inr s, Subtype.ext (Subtype.ext hs)⟩
  let e : c.S ⊕ c'.S ≃ₜ A := hfS.homeomorph fS
  have : CompactSpace A := e.compactSpace
  let col : A × I → Z := fun p => Sum.elim
    (fun s => ⟨c.map (s, (p.2 : ℝ)), hM s _ p.2.2⟩)
    (fun s => ⟨c'.map (s, -(ε * p.2)), hN s _ ⟨neg_le_neg (mul_le_of_le_one_right hε.le p.2.2.2),
      neg_nonpos.2 (mul_nonneg hε.le p.2.2.1)⟩⟩) (e.symm p.1)
  have hcol_inl (s : c.S) (t : I) : (col (e (Sum.inl s), t) : W) = c.map (s, (t : ℝ)) := by
    simp only [col, e.symm_apply_apply, Sum.elim_inl]
  have hcol_inr (s : c'.S) (t : I) : (col (e (Sum.inr s), t) : W) = c'.map (s, -(ε * t)) := by
    simp only [col, e.symm_apply_apply, Sum.elim_inr]
  have hcolc : Continuous col := by
    have h1 : Continuous fun p : (c.S ⊕ c'.S) × I => Sum.elim
        (fun s => (⟨c.map (s, (p.2 : ℝ)), hM s _ p.2.2⟩ : Z))
        (fun s => ⟨c'.map (s, -(ε * p.2)), hN s _
          ⟨neg_le_neg (mul_le_of_le_one_right hε.le p.2.2.2),
            neg_nonpos.2 (mul_nonneg hε.le p.2.2.1)⟩⟩) p.1 := by
      have h2 : Continuous fun p : (c.S × I) ⊕ (c'.S × I) => Sum.elim
          (fun a : c.S × I => (⟨c.map (a.1, (a.2 : ℝ)), hM a.1 _ a.2.2⟩ : Z))
          (fun a : c'.S × I => ⟨c'.map (a.1, -(ε * a.2)), hN a.1 _
            ⟨neg_le_neg (mul_le_of_le_one_right hε.le a.2.2.2),
              neg_nonpos.2 (mul_nonneg hε.le a.2.2.1)⟩⟩) p :=
        continuous_sum_dom.2 ⟨(c.smooth.isOpenEmbedding.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _,
          (c'.smooth.isOpenEmbedding.continuous.comp (continuous_fst.prodMk
            (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).neg)).subtype_mk _⟩
      refine (h2.comp (Homeomorph.sumProdDistrib (X := c.S) (Y := c'.S) (Z := I)).continuous).congr
        fun p => ?_
      rcases p with ⟨s | s, t⟩ <;> rfl
    exact h1.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  have hinj : Injective col := by
    rintro ⟨a, t⟩ ⟨a', t'⟩ h
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective a'
    have h' := congrArg (fun z : Z => (z : W)) h
    have hrange (t : I) : -(ε * t) ∈ Icc (-ε) 0 :=
      ⟨neg_le_neg (mul_le_of_le_one_right hε.le t.2.2), neg_nonpos.2 (mul_nonneg hε.le t.2.1)⟩
    rcases x with s | s <;> rcases y with s' | s'
    · simp only [hcol_inl] at h'
      have h1 := c.smooth.isOpenEmbedding.injective h'
      rw [(Prod.mk.inj h1).1, Subtype.ext (Prod.mk.inj h1).2]
    · simp only [hcol_inl, hcol_inr] at h'
      exact (hdisj _ _ _ _ t.2 (hrange t') h').elim
    · simp only [hcol_inl, hcol_inr] at h'
      exact (hdisj _ _ _ _ t'.2 (hrange t) h'.symm).elim
    · simp only [hcol_inr] at h'
      have h1 := c'.smooth.isOpenEmbedding.injective h'
      have h2 : t = t' := Subtype.ext
        (mul_left_cancel₀ hε.ne' (neg_injective (Prod.mk.inj h1).2))
      rw [(Prod.mk.inj h1).1, h2]
  have hzero (a : A) : col (a, 0) = a := by
    obtain ⟨x, rfl⟩ := e.surjective a
    refine Subtype.ext ?_
    rcases x with s | s
    · rw [hcol_inl]
      rfl
    · rw [hcol_inr, Set.Icc.coe_zero, mul_zero, neg_zero]
      rfl
  have hopen : IsOpen (col '' {p | (p.2 : ℝ) < 1}) := by
    have e1 : col '' {p | (p.2 : ℝ) < 1} = Subtype.val ⁻¹'
        (c.map '' (univ ×ˢ Ioo (-1) 1) ∪ c'.map '' (univ ×ˢ Ioo (-ε) ε)) := by
      ext y
      constructor
      · rintro ⟨⟨a, t⟩, ht, rfl⟩
        obtain ⟨x, rfl⟩ := e.surjective a
        rcases x with s | s
        · refine Or.inl ⟨(s, t), ⟨mem_univ _, ?_, ht⟩, (hcol_inl s t).symm⟩
          exact (by norm_num : (-1 : ℝ) < 0).trans_le t.2.1
        · refine Or.inr ⟨(s, -(ε * t)), ⟨mem_univ _, ?_, ?_⟩, (hcol_inr s t).symm⟩
          · exact neg_lt_neg (mul_lt_of_lt_one_right hε ht)
          · exact lt_of_le_of_lt (neg_nonpos.2 (mul_nonneg hε.le t.2.1)) hε
      · rintro (⟨⟨s, t⟩, ⟨-, -, ht⟩, h⟩ | ⟨⟨s, t⟩, ⟨-, ht, -⟩, h⟩)
        · have h0 : 0 ≤ t := (c.mem_side s t).1 (h ▸ y.2.1)
          refine ⟨(e (Sum.inl s), ⟨t, h0, ht.le⟩), ht, Subtype.ext ?_⟩
          rw [hcol_inl]
          exact h
        · have h0 : t ≤ 0 := (c'.mem_coside s t).1 (h ▸ y.2.2)
          have h1 : -t / ε < 1 := by
            rw [div_lt_one hε]
            linarith
          refine ⟨(e (Sum.inr s), ⟨-t / ε, div_nonneg (neg_nonneg.2 h0) hε.le, h1.le⟩), h1,
            Subtype.ext ?_⟩
          rw [hcol_inr]
          change c'.map (s, -(ε * (-t / ε))) = y
          rw [mul_div_cancel₀ _ hε.ne', neg_neg]
          exact h
    rw [e1]
    exact ((c.smooth.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).union
      (c'.smooth.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))).preimage
      continuous_subtype_val
  let C : Collar A := ⟨col, hcolc.isClosedEmbedding hinj, hzero, hopen⟩
  let : ChartedSpace (Fin (m + 1) → ℝ) A := chartedSpaceOfHomeomorph e.symm
  set z := μ.chain univ isCompact_univ with hz
  set ab := boundaryPart μ univ isCompact_univ with hab
  have hbd : boundary ℤ (m + 1) z = push ℤ (inclBase A) (m + 1) ab := by
    have h1 := boundaryPart_spec μ univ isCompact_univ
    have h2 : supportedIn ℤ (univᶜ : Set Z) (m + 1) ≤ ⊥ :=
      supported_le fun sg hsg => (hsg (vertex 0) (mem_univ _)).elim
    exact sub_eq_zero.1 ((Submodule.mem_bot ℤ).1 (h2 h1))
  have hab0 : boundary ℤ m ab = 0 := by
    refine injective_push ℤ (inclBase A) Subtype.val_injective m ?_
    rw [push_boundary, ← hbd, map_zero]
    exact (singularComplex ℤ Z).d_sq m z
  have hgen (x : A) : IsLocalGenerator (m + 1) x ab := by
    have h1 := isRep_boundaryPart μ C (K := univ) isCompact_univ isCompact_univ (subset_univ _)
    have h2 : (univᶜ : Set A) ⊆ {x}ᶜ := compl_subset_compl.2 (subset_univ _)
    exact localGenerator_congr
      ((sup_le_sup_left (supportedComplex_mono h2 (m + 1)) _ :
        LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ (univᶜ : Set A) (m + 1) ≤
          LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ ({x}ᶜ : Set A) (m + 1))
        h1.homologous)
      ((boundaryFamily μ C).isLocalGenerator univ isCompact_univ x (mem_univ x))
  obtain ⟨a, b, hsum⟩ := exists_sum_chain (push ℤ (e.symm : C(A, c.S ⊕ c'.S)) (m + 1) ab)
  let iM : C(c.S, A) := (e : C(c.S ⊕ c'.S, A)).comp ⟨Sum.inl, continuous_inl⟩
  let iN : C(c'.S, A) := (e : C(c.S ⊕ c'.S, A)).comp ⟨Sum.inr, continuous_inr⟩
  have hab' : ab = push ℤ iM (m + 1) a + push ℤ iN (m + 1) b := by
    have h1 := congrArg (push ℤ (e : C(c.S ⊕ c'.S, A)) (m + 1)) hsum
    rw [push_comp, e.toContinuousMap_comp_symm, push_id, map_add, push_comp, push_comp] at h1
    exact h1
  have hfMi : (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Z)).comp iM = fM :=
    ContinuousMap.ext fun s => Subtype.ext (hfM s).symm
  have hfNi : (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Z)).comp iN = fN :=
    ContinuousMap.ext fun s => Subtype.ext (hfN s).symm
  have hiN : IsOpenEmbedding iN := e.isOpenEmbedding.comp IsOpenEmbedding.inr
  have hMN : range iM ∩ range iN = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hx
    exact Sum.inl_ne_inr (e.injective (hs.trans ht.symm))
  have hsupp {n : ℕ} {Y : Type u} [TopologicalSpace Y] (f : C(Y, A)) (w : Chains ℤ Y n) :
      push ℤ f n w ∈ supportedIn ℤ (range f) n :=
    push_supportedIn ℤ f (fun y _ => mem_range_self y) n (mem_supportedIn_univ w)
  have hb0 : boundary ℤ m b = 0 := by
    refine injective_push ℤ iN hiN.injective m ?_
    rw [map_zero, push_boundary]
    have h1 : boundary ℤ m (push ℤ iM (m + 1) a) + boundary ℤ m (push ℤ iN (m + 1) b) = 0 := by
      rw [← map_add, ← hab', hab0]
    have h2 : boundary ℤ m (push ℤ iN (m + 1) b) ∈ supportedIn ℤ (range iM ∩ range iN) m := by
      rw [show supportedIn ℤ (range iM ∩ range iN) m =
        (supportedComplex ℤ (range iM ∩ range iN)).chains m from rfl, supportedComplex_inter]
      refine ⟨?_, (supportedComplex ℤ (range iN)).d_mem (hsupp iN b)⟩
      rw [eq_neg_of_add_eq_zero_right h1]
      exact neg_mem ((supportedComplex ℤ (range iM)).d_mem (hsupp iM a))
    rw [hMN] at h2
    exact (Submodule.mem_bot ℤ).1
      ((supported_le fun sg hsg => (hsg (vertex 0)).elim : supportedIn ℤ (∅ : Set A) m ≤ ⊥) h2)
  refine ⟨z, a, b, ?_, ?_, fun y _ => ?_⟩
  · have h1 := congrArg (push ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Z)) (m + 1)) hab'
    rw [map_add, push_comp, push_comp, hfMi, hfNi] at h1
    exact hbd.trans h1
  · rw [hb0]
    exact Submodule.zero_mem _
  · have hcyc : (supportedComplex ℤ ({y}ᶜ : Set c'.S)).projection.f (m + 1) b ∈
        (Relative.complex ℤ ({y}ᶜ : Set c'.S)).cycles (m + 1) :=
      (Subcomplex.projection_mem_cycles _).2 (hb0 ▸ Submodule.zero_mem _)
    refine (localGenerator_push hiN hcyc).2 (localGenerator_congr ?_ (hgen (iN y)))
    have e1 : push ℤ iN (m + 1) b - ab = -push ℤ iM (m + 1) a := by
      rw [hab']
      abel
    rw [e1]
    refine neg_mem (Submodule.mem_sup_right (supportedComplex_mono ?_ (m + 1) (hsupp iM a)))
    rintro x ⟨s, rfl⟩ h
    exact Sum.inl_ne_inr (e.injective h)

end Cut

end Novikov.EndCollar
