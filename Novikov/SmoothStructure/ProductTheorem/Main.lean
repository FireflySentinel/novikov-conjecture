module

public import Novikov.SmoothStructure.ProductTheorem.Induction

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure Windowblind

section Transport

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {k : ℕ}
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem exists_concordance_changeModel (μ : ModelEquiv I J) {σ₀ σ₁ : DiffStructure I X}
    (Γ : σ₀.Concordance σ₁) (hΓ : Γ.IsConditioned) :
    ∃ Γ' : (σ₀.changeModel μ).Concordance (σ₁.changeModel μ),
      Γ'.IsConditioned ∧ ∀ C, Γ.IsRel C → Γ'.IsRel C := by
  set Ψ := μ.prodRight (𝓡∂ 1) with hΨ
  have prodΨ : ∀ σ : DiffStructure I X,
      (σ.prod interval).changeModel Ψ = (σ.changeModel μ).prod interval := fun σ =>
    changeModel_prod σ interval μ Ψ fun _ => rfl
  have near : ∀ (σ : DiffStructure I X) (A : Set (X × unitInterval)),
      Γ.total.AgreeNear (σ.prod interval) A →
      (Γ.total.changeModel Ψ).AgreeNear ((σ.changeModel μ).prod interval) A := by
    rintro σ A ⟨O, hO, e⟩
    refine ⟨O, hO, ?_⟩
    rw [← prodΨ, DiffStructure.restrict, DiffStructure.restrict, ← changeModel_comap,
      ← changeModel_comap]
    exact congrArg (fun τ : DiffStructure _ O => τ.changeModel Ψ) e
  have b0 := near σ₀ _ (agreeNear_of_isConditioned hΓ (t₀ := 0) (mem_insert _ _) Γ.slice_zero)
  have b1 := near σ₁ _
    (agreeNear_of_isConditioned hΓ (t₀ := 1) (mem_insert_of_mem _ rfl) Γ.slice_one)
  have corners : (Γ.total.changeModel Ψ).HasProductCorners (σ₀.changeModel μ).boundary
      interval.boundary := by
    rw [boundary_changeModel σ₀ μ]
    exact hasProductCorners_changeModel Γ.corners μ Ψ fun _ => rfl
  refine ⟨⟨Γ.total.changeModel Ψ, corners, Γ.slice_zero.changeModel μ Ψ,
    Γ.slice_one.changeModel μ Ψ⟩, isConditioned_of_agreeNear b0 b1, fun C h => near σ₀ _ h⟩

theorem exists_concordance_transport (μ : ModelEquiv I J) (ν : ModelEquiv J (manifoldModel (k + 1)))
    (f : Y ≃ₜ X) {σ₀ σ₁ : DiffStructure I X} (Γ : σ₀.Concordance σ₁) (hΓ : Γ.IsConditioned) :
    ∃ Γ' : ((σ₀.changeModel μ).comap f f.isOpenEmbedding).Concordance
        ((σ₁.changeModel μ).comap f f.isOpenEmbedding),
      Γ'.IsConditioned ∧ ∀ C, IsOpen C → Γ.IsRel C → Γ'.IsRel (f ⁻¹' C) := by
  obtain ⟨Γ1, c1, r1⟩ := exists_concordance_changeModel μ Γ hΓ
  obtain ⟨Γ2, c2, r2⟩ := Γ1.exists_comap (I := J) (k := k) (L := ν.linear) (φ := ν.base) ν.comm c1
    f.isOpenEmbedding
  refine ⟨Γ2, c2, fun C hC h => r2 _ (hC.preimage f.continuous) ?_⟩
  rw [f.image_preimage]
  exact r1 C h

theorem prod_line_boundary (σ : DiffStructure I X) :
    (σ.prod lineStructure).boundary = Prod.fst ⁻¹' σ.boundary := by
  let _ := σ.chartedSpace
  have a : (σ.prod lineStructure).boundary = (I.prod 𝓘(ℝ, ℝ)).boundary (X × ℝ) :=
    DiffStructure.boundary_eq _
  rw [a, ModelWithCorners.boundary_of_boundaryless_right]
  ext p
  exact and_iff_left (mem_univ _)

theorem exists_concordance_prod_line (μ : ModelEquiv I (manifoldModel (k + 1)))
    {σ₀ σ₁ : DiffStructure I X} (Γ : σ₀.Concordance σ₁) (hΓ : Γ.IsConditioned) :
    ∃ Γ' : (σ₀.prod lineStructure).Concordance (σ₁.prod lineStructure),
      Γ'.IsConditioned ∧ ∀ C, IsOpen C → Γ.IsRel C → Γ'.IsRel (C ×ˢ univ) := by
  let α : ModelEquiv ((I.prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ((I.prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1)) :=
    { base :=
        { toFun := fun p => ((p.1.1, p.2), p.1.2)
          invFun := fun p => ((p.1.1, p.2), p.1.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
            (continuous_snd.comp continuous_fst)
          continuous_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
            (continuous_snd.comp continuous_fst) }
      linear := LinearEquiv.toContinuousLinearEquiv
        { toFun := fun p => ((p.1.1, p.2), p.1.2)
          invFun := fun p => ((p.1.1, p.2), p.1.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      comm := fun _ => rfl }
  let r : (X × ℝ) × unitInterval ≃ₜ (X × unitInterval) × ℝ :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)
      continuous_invFun := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_snd.comp continuous_fst) }
  have key : ∀ σ : DiffStructure I X,
      (((σ.prod interval).prod lineStructure).changeModel α).comap r r.isOpenEmbedding
        = (σ.prod lineStructure).prod interval := by
    intro σ
    cases isEmpty_or_nonempty ((X × ℝ) × unitInterval) with
    | inl h => exact Subsingleton.elim _ _
    | inr h => ?_
    refine eq_of_cover {e | ∃ c ∈ σ.atlas, ∃ d ∈ interval.atlas, ∃ l ∈ lineStructure.atlas,
      e = (c.prod l).prod d} ?_ ?_ ?_
    · rintro _ ⟨c, hc, d, hd, l, hl, rfl⟩
      have m : ((c.prod d).prod l).transHomeomorph α.base
          ∈ (((σ.prod interval).prod lineStructure).changeModel α).atlas :=
        ⟨_, prod_mem_atlas _ _ (prod_mem_atlas _ _ hc hd) hl, rfl⟩
      refine mem_atlas_of_eqOnSource _ ((((σ.prod interval).prod lineStructure).changeModel
        α).mem_atlas_comap r.isOpenEmbedding m) ⟨?_, fun x _ => rfl⟩
      ext x
      change (x.1.1 ∈ c.source ∧ x.1.2 ∈ l.source) ∧ x.2 ∈ d.source ↔
        x ∈ (r.isOpenEmbedding.toOpenPartialHomeomorph r).source ∧
          (x.1.1 ∈ c.source ∧ x.2 ∈ d.source) ∧ x.1.2 ∈ l.source
      rw [r.isOpenEmbedding.toOpenPartialHomeomorph_source]
      simp only [mem_univ, true_and]
      exact and_right_comm
    · rintro _ ⟨c, hc, d, hd, l, hl, rfl⟩
      exact prod_mem_atlas _ _ (prod_mem_atlas _ _ hc hl) hd
    · intro x
      obtain ⟨c, hc, hx⟩ := σ.cover x.1.1
      obtain ⟨d, hd, hd'⟩ := interval.cover x.2
      obtain ⟨l, hl, hl'⟩ := lineStructure.cover x.1.2
      exact ⟨_, ⟨c, hc, d, hd, l, hl, rfl⟩, ⟨hx, hl'⟩, hd'⟩
  set Θ := ((Γ.total.prod lineStructure).changeModel α).comap r r.isOpenEmbedding with hΘ
  have near : ∀ (σ : DiffStructure I X) (A : Set (X × unitInterval))
      (B : Set ((X × ℝ) × unitInterval)), (∀ z ∈ B, (z.1.1, z.2) ∈ A) →
      Γ.total.AgreeNear (σ.prod interval) A →
      Θ.AgreeNear ((σ.prod lineStructure).prod interval) B := by
    rintro σ A B hAB ⟨O, hO, e⟩
    let O' : Opens ((X × ℝ) × unitInterval) := ⟨(fun z => (z.1.1, z.2)) ⁻¹' O,
      O.isOpen.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)⟩
    refine ⟨O', fun z hz => hO (hAB z hz), ?_⟩
    have v : IsOpenEmbedding (Subtype.val : O' → (X × ℝ) × unitInterval) :=
      O'.isOpen.isOpenEmbedding_subtypeVal
    have w : IsOpenEmbedding (Prod.map (Subtype.val : O → X × unitInterval) (id : ℝ → ℝ)) :=
      O.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    let l : O' → O × ℝ := fun z => (⟨(z.1.1.1, z.1.2), z.2⟩, z.1.1.2)
    have lo : IsOpenEmbedding l := by
      refine IsOpenEmbedding.of_comp l w ?_
      exact r.isOpenEmbedding.comp v
    have p : (Γ.total.prod lineStructure).comap _ w
        = ((σ.prod interval).prod lineStructure).comap _ w :=
      (comap_prod Γ.total lineStructure O.isOpen.isOpenEmbedding_subtypeVal
        IsOpenEmbedding.id).trans ((congrArg (fun τ : DiffStructure _ O =>
          τ.prod (lineStructure.comap id IsOpenEmbedding.id)) e).trans
        (comap_prod (σ.prod interval) lineStructure O.isOpen.isOpenEmbedding_subtypeVal
          IsOpenEmbedding.id).symm)
    have q : ∀ τ : DiffStructure ((I.prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ((X × unitInterval) × ℝ),
        ((τ.changeModel α).comap r r.isOpenEmbedding).comap Subtype.val v
          = ((τ.comap _ w).changeModel α).comap l lo := by
      intro τ
      rw [changeModel_comap, comap_comp, comap_comp]
      rfl
    change Θ.comap _ v = ((σ.prod lineStructure).prod interval).comap _ v
    rw [hΘ, ← key σ, q, q, p]
  have b0 : Θ.AgreeNear ((σ₀.prod lineStructure).prod interval) (univ ×ˢ {0}) :=
    near σ₀ (univ ×ˢ {0}) _ (fun z hz => ⟨mem_univ _, hz.2⟩)
      (agreeNear_of_isConditioned hΓ (t₀ := 0) (mem_insert _ _) Γ.slice_zero)
  have b1 : Θ.AgreeNear ((σ₁.prod lineStructure).prod interval) (univ ×ˢ {1}) :=
    near σ₁ (univ ×ˢ {1}) _ (fun z hz => ⟨mem_univ _, hz.2⟩)
      (agreeNear_of_isConditioned hΓ (t₀ := 1) (mem_insert_of_mem _ rfl) Γ.slice_one)
  have s0 : (σ₀.prod lineStructure).IsSliceOf Θ 0 := by
    obtain ⟨O, hO, e⟩ := b0
    exact (isSliceOf_prod _ interval 0).of_restrict_eq e.symm fun x => hO ⟨mem_univ _, rfl⟩
  have s1 : (σ₁.prod lineStructure).IsSliceOf Θ 1 := by
    obtain ⟨O, hO, e⟩ := b1
    exact (isSliceOf_prod _ interval 1).of_restrict_eq e.symm fun x => hO ⟨mem_univ _, rfl⟩
  let ν : ModelEquiv (I.prod 𝓘(ℝ, ℝ)) (manifoldModel (k + 2)) :=
    { base := (μ.base.prodCongr (Homeomorph.refl ℝ)).trans (snocHalf k)
      linear := (μ.linear.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans (snocModel k)
      comm := fun p => by
        change manifoldModel (k + 2) (snocHalf k (μ.base p.1, p.2)) = snocModel k (μ.linear (I p.1), p.2)
        rw [snoc_model, ← μ.comm]
        rfl }
  have corners : Θ.HasProductCorners (σ₀.prod lineStructure).boundary interval.boundary := by
    refine hasProductCorners_of_cornerChart (k := k + 1) (L := ν.linear) (φ := ν.base) ν.comm
      fun z => ?_
    refine CornerChart.comap r.isOpenEmbedding ?_
    obtain ⟨c, hc, hx⟩ := Γ.total.cover (z.1.1, z.2)
    obtain ⟨l, hl, hl'⟩ := lineStructure.cover z.1.2
    refine ⟨(c.prod l).transHomeomorph α.base, ⟨_, prod_mem_atlas _ _ hc hl, rfl⟩, ⟨hx, hl'⟩, ?_⟩
    have fr : ∀ (a : H) (b : ℝ), (I.prod 𝓘(ℝ, ℝ)) (a, b) ∈ frontier (range (I.prod 𝓘(ℝ, ℝ)))
        ↔ I a ∈ frontier (range I) := by
      intro a b
      have e : range (I.prod 𝓘(ℝ, ℝ)) = range I ×ˢ (univ : Set ℝ) := by
        rw [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id]
      rw [e, frontier_prod_univ_eq]
      exact and_iff_left (mem_univ _)
    refine (and_congr (fr _ _) Iff.rfl).trans ((Γ.corners c hc _ hx).trans ?_)
    rw [prod_line_boundary]
    rfl
  refine ⟨⟨Θ, corners, s0, s1⟩, isConditioned_of_agreeNear b0 b1, fun C _ h => ?_⟩
  exact near σ₀ (C ×ˢ univ) _ (fun z hz => ⟨hz.1.1, mem_univ _⟩) h

end Transport

section Models

def halfProdEquiv (n s : ℕ) : ModelEquiv ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin s → ℝ))
    (manifoldModel (n + s + 1)) :=
  let e : Fin (n + 1) ⊕ Fin s ≃ Fin (n + s + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let lin : ((Fin (n + 1) → ℝ) × (Fin s → ℝ)) ≃L[ℝ] (Fin (n + s + 1) → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      ((LinearEquiv.sumArrowLequivProdArrow (Fin (n + 1)) (Fin s) ℝ ℝ).symm.trans
        (LinearEquiv.funCongrLeft ℝ ℝ e.symm))
  have e0 : e (Sum.inl 0) = 0 := Fin.ext (by simp [e])
  have linl : ∀ p i, lin p (e (Sum.inl i)) = p.1 i := fun p i => by
    change Sum.elim p.1 p.2 (e.symm (e (Sum.inl i))) = p.1 i
    rw [e.symm_apply_apply]
    rfl
  have zero_iff : ∀ i : Fin (n + s + 1), i.val = 0 → i = e (Sum.inl 0) := fun i h => by
    rw [e0]
    exact Fin.ext h
  let half : ModelProd (ManifoldHalfSpace (n + 1)) (Fin s → ℝ)
      ≃ₜ ManifoldHalfSpace (n + s + 1) :=
    { toFun := fun p => ⟨lin (p.1.1, p.2), fun i h => by
        rw [zero_iff i h, linl]
        exact p.1.2 0 rfl⟩
      invFun := fun w => (⟨(lin.symm w.1).1, fun i h => by
        have hi : i = 0 := Fin.ext h
        have k : (lin.symm w.1).1 0 = w.1 (e (Sum.inl 0)) := by
          rw [← linl (lin.symm w.1), lin.apply_symm_apply]
        rw [hi, k, e0]
        exact w.2 0 rfl⟩, (lin.symm w.1).2)
      left_inv := fun p => by
        have h := lin.symm_apply_apply (p.1.1, p.2)
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (lin.symm (lin (p.1.1, p.2))).1 = p.1.1
          rw [h]
        · change (lin.symm (lin (p.1.1, p.2))).2 = p.2
          rw [h]
      right_inv := fun w => Subtype.ext (lin.apply_symm_apply w.1)
      continuous_toFun := by
        refine Continuous.subtype_mk (lin.continuous.comp ?_) _
        exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := by
        have c : Continuous fun w : ManifoldHalfSpace (n + s + 1) => lin.symm w.1 :=
          lin.symm.continuous.comp continuous_subtype_val
        exact ((continuous_fst.comp c).subtype_mk _).prodMk (continuous_snd.comp c) }
  ⟨half, lin, fun _ => rfl⟩

def splitLast (s : ℕ) : (Fin (s + 1) → ℝ) ≃L[ℝ] (Fin s → ℝ) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (Fin.init (α := fun _ => ℝ) v, v (Fin.last s))
      invFun := fun p => Fin.snoc (α := fun _ => ℝ) p.1 p.2
      left_inv := fun v => Fin.snoc_init_self (α := fun _ => ℝ) v
      right_inv := fun p => Prod.ext (Fin.init_snoc (α := fun _ => ℝ) p.2 p.1)
        (Fin.snoc_last (α := fun _ => ℝ) p.2 p.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def succEquiv (n s : ℕ) : ModelEquiv ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin (s + 1) → ℝ))
    (lineModel (n + s + 1)) where
  base := ((Homeomorph.refl (ManifoldHalfSpace (n + 1))).prodCongr
      (splitLast s).toHomeomorph).trans
    ((Homeomorph.prodAssoc _ _ _).symm.trans
      ((halfProdEquiv n s).base.prodCongr (Homeomorph.refl ℝ)))
  linear := ((ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)).prodCongr (splitLast s)).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ (Fin (n + 1) → ℝ) (Fin s → ℝ) ℝ).symm.trans
      ((halfProdEquiv n s).linear.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
  comm _ := rfl

def joinEquiv (n s : ℕ) : ModelEquiv
    (((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin s → ℝ)).prod 𝓘(ℝ, ℝ))
    ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin (s + 1) → ℝ)) where
  base := (Homeomorph.prodAssoc _ _ _).trans
    ((Homeomorph.refl (ManifoldHalfSpace (n + 1))).prodCongr (splitLast s).symm.toHomeomorph)
  linear := (ContinuousLinearEquiv.prodAssoc ℝ (Fin (n + 1) → ℝ) (Fin s → ℝ) ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)).prodCongr (splitLast s).symm)
  comm _ := rfl

def splitPoint (N : Type*) [TopologicalSpace N] (s : ℕ) :
    (N × (Fin s → ℝ)) × ℝ ≃ₜ N × (Fin (s + 1) → ℝ) :=
  (Homeomorph.prodAssoc _ _ _).trans
    ((Homeomorph.refl N).prodCongr (splitLast s).symm.toHomeomorph)

variable {n s : ℕ} {N : Type*} [TopologicalSpace N]

theorem refl_mem_euclidean (s : ℕ) :
    OpenPartialHomeomorph.refl (Fin s → ℝ) ∈ (euclidean s).atlas :=
  refl_mem_atlas_ofChartedSpace 𝓘(ℝ, Fin s → ℝ)

theorem refl_mem_line : OpenPartialHomeomorph.refl ℝ ∈ lineStructure.atlas :=
  refl_mem_atlas_ofChartedSpace 𝓘(ℝ, ℝ)

theorem succ_transport (τ : DiffStructure (manifoldModel (n + 1)) N) :
    ((τ.prod (euclidean (s + 1))).changeModel (succEquiv n s)).comap (splitPoint N s)
        (splitPoint N s).isOpenEmbedding
      = ((τ.prod (euclidean s)).changeModel (halfProdEquiv n s)).prod lineStructure := by
  cases isEmpty_or_nonempty ((N × (Fin s → ℝ)) × ℝ) with
  | inl h => exact Subsingleton.elim _ _
  | inr h => ?_
  refine eq_of_cover {e | ∃ c ∈ τ.atlas,
    e = ((c.prod (OpenPartialHomeomorph.refl _)).transHomeomorph (halfProdEquiv n s).base).prod
      (OpenPartialHomeomorph.refl ℝ)} ?_ ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩
    have m : (c.prod (OpenPartialHomeomorph.refl (Fin (s + 1) → ℝ))).transHomeomorph
        (succEquiv n s).base ∈ ((τ.prod (euclidean (s + 1))).changeModel (succEquiv n s)).atlas :=
      ⟨_, prod_mem_atlas _ _ hc (refl_mem_euclidean _), rfl⟩
    refine mem_atlas_of_eqOnSource _ (((τ.prod (euclidean (s + 1))).changeModel
      (succEquiv n s)).mem_atlas_comap (splitPoint N s).isOpenEmbedding m) ⟨?_, fun x _ => ?_⟩
    · ext x
      change (x.1.1 ∈ c.source ∧ x.1.2 ∈ univ) ∧ x.2 ∈ univ ↔
        x ∈ ((splitPoint N s).isOpenEmbedding.toOpenPartialHomeomorph _).source ∧
          (x.1.1 ∈ c.source ∧ (splitLast s).symm (x.1.2, x.2) ∈ univ)
      rw [(splitPoint N s).isOpenEmbedding.toOpenPartialHomeomorph_source]
      simp
    · change ((halfProdEquiv n s).base (c x.1.1, x.1.2), x.2)
        = (succEquiv n s).base (c x.1.1, (splitLast s).symm (x.1.2, x.2))
      change _ = ((halfProdEquiv n s).base (c x.1.1, (splitLast s ((splitLast s).symm
        (x.1.2, x.2))).1), (splitLast s ((splitLast s).symm (x.1.2, x.2))).2)
      rw [(splitLast s).apply_symm_apply]
  · rintro _ ⟨c, hc, rfl⟩
    exact prod_mem_atlas _ _ ⟨_, prod_mem_atlas _ _ hc (refl_mem_euclidean _), rfl⟩ refl_mem_line
  · intro x
    obtain ⟨c, hc, hx⟩ := τ.cover x.1.1
    exact ⟨_, ⟨c, hc, rfl⟩, ⟨hx, mem_univ _⟩, mem_univ _⟩

theorem changeModel_changeModel {E₁ H₁ E₂ H₂ E₃ H₃ X : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace X] (σ : DiffStructure I₁ X)
    (φ : ModelEquiv I₁ I₂) (ψ : ModelEquiv I₂ I₃) (χ : ModelEquiv I₁ I₃)
    (h : ∀ x, χ.base x = ψ.base (φ.base x)) :
    (σ.changeModel φ).changeModel ψ = σ.changeModel χ := by
  refine eq_of_subset_atlas ?_
  rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
  refine ⟨e, he, OpenPartialHomeomorph.ext _ _ (fun x => h (e x)) (fun y => ?_) rfl⟩
  have k : χ.base.symm y = φ.base.symm (ψ.base.symm y) := by
    apply χ.base.injective
    rw [χ.base.apply_symm_apply, h, φ.base.apply_symm_apply, ψ.base.apply_symm_apply]
  change e.symm (χ.base.symm y) = e.symm (φ.base.symm (ψ.base.symm y))
  rw [k]

theorem join_transport (τ : DiffStructure (manifoldModel (n + 1)) N) :
    (((τ.prod (euclidean s)).prod lineStructure).changeModel (joinEquiv n s)).comap
        (splitPoint N s).symm (splitPoint N s).symm.isOpenEmbedding
      = τ.prod (euclidean (s + 1)) := by
  have a : ((τ.prod (euclidean s)).changeModel (halfProdEquiv n s)).prod lineStructure
      = ((τ.prod (euclidean s)).prod lineStructure).changeModel
        ((halfProdEquiv n s).prodRight 𝓘(ℝ, ℝ)) :=
    (changeModel_prod _ lineStructure (halfProdEquiv n s) _ fun _ => rfl).symm
  have c : (((τ.prod (euclidean s)).changeModel (halfProdEquiv n s)).prod
      lineStructure).changeModel (succEquiv n s).symm
      = ((τ.prod (euclidean s)).prod lineStructure).changeModel (joinEquiv n s) := by
    rw [a]
    refine changeModel_changeModel _ _ _ _ fun x => ?_
    apply (succEquiv n s).base.injective
    change _ = (succEquiv n s).base ((succEquiv n s).base.symm
      (((halfProdEquiv n s).prodRight 𝓘(ℝ, ℝ)).base x))
    rw [(succEquiv n s).base.apply_symm_apply]
    change ((halfProdEquiv n s).base (x.1.1, (splitLast s ((splitLast s).symm (x.1.2, x.2))).1),
      (splitLast s ((splitLast s).symm (x.1.2, x.2))).2) = ((halfProdEquiv n s).base x.1, x.2)
    rw [(splitLast s).apply_symm_apply]
    rfl
  rw [← c, ← succ_transport, changeModel_comap, changeModel_symm, comap_comp]
  have i : splitPoint N s ∘ (splitPoint N s).symm = id := funext (splitPoint N s).apply_symm_apply
  simp only [i, DiffStructure.comap_id]

def oneEquiv (n : ℕ) : ModelEquiv ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin 1 → ℝ))
    (lineModel (n + 1)) where
  base := (Homeomorph.refl (ManifoldHalfSpace (n + 1))).prodCongr
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).toHomeomorph
  linear := (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)).prodCongr
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  comm _ := rfl

def onePoint (N : Type*) [TopologicalSpace N] : N × ℝ ≃ₜ N × (Fin 1 → ℝ) :=
  (Homeomorph.refl N).prodCongr (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toHomeomorph

theorem one_transport (τ : DiffStructure (manifoldModel (n + 1)) N) :
    ((τ.prod (euclidean 1)).changeModel (oneEquiv n)).comap (onePoint N)
        (onePoint N).isOpenEmbedding = τ.prod lineStructure := by
  cases isEmpty_or_nonempty (N × ℝ) with
  | inl h => exact Subsingleton.elim _ _
  | inr h => ?_
  refine eq_of_cover {e | ∃ c ∈ τ.atlas, e = c.prod (OpenPartialHomeomorph.refl ℝ)} ?_ ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩
    have m : (c.prod (OpenPartialHomeomorph.refl (Fin 1 → ℝ))).transHomeomorph (oneEquiv n).base
        ∈ ((τ.prod (euclidean 1)).changeModel (oneEquiv n)).atlas :=
      ⟨_, prod_mem_atlas _ _ hc (refl_mem_euclidean _), rfl⟩
    refine mem_atlas_of_eqOnSource _ (((τ.prod (euclidean 1)).changeModel
      (oneEquiv n)).mem_atlas_comap (onePoint N).isOpenEmbedding m) ⟨?_, fun x _ => ?_⟩
    · ext x
      change x.1 ∈ c.source ∧ x.2 ∈ univ ↔
        x ∈ ((onePoint N).isOpenEmbedding.toOpenPartialHomeomorph _).source ∧
          (x.1 ∈ c.source ∧ (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm x.2 ∈ univ)
      rw [(onePoint N).isOpenEmbedding.toOpenPartialHomeomorph_source]
      simp
    · change (c x.1, x.2) = (oneEquiv n).base (c x.1,
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm x.2)
      change _ = (c x.1, (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
        ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm x.2))
      rw [(ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).apply_symm_apply]
  · rintro _ ⟨c, hc, rfl⟩
    exact prod_mem_atlas _ _ hc refl_mem_line
  · intro x
    obtain ⟨c, hc, hx⟩ := τ.cover x.1
    exact ⟨_, ⟨c, hc, rfl⟩, hx, mem_univ _⟩

end Models

theorem product_structure_one {n : ℕ} (hn : 4 ≤ n) {M : Type*} [TopologicalSpace M]
    [MetrizableSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]
    (σs : DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin 1 → ℝ)) (M × (Fin 1 → ℝ)))
    (U : Opens M) (ρ : DiffStructure (manifoldModel (n + 1)) U)
    (hρ : σs.comap (Prod.map Subtype.val id)
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id) = ρ.prod (euclidean 1))
    (hm : 6 ≤ n + 1 ∨ (manifoldModel (n + 1)).boundary M ⊆ U) :
    ∃ σ : DiffStructure (manifoldModel (n + 1)) M, σ.restrict U = ρ ∧
      ∃ Γ : σs.Concordance (σ.prod (euclidean 1)),
        Γ.IsConditioned ∧ Γ.IsRel (U ×ˢ univ) := by
  have vU : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
  set μ := oneEquiv n with hμ
  set f := onePoint M with hf
  set Φ := (σs.changeModel μ).comap f f.isOpenEmbedding with hΦ
  have hρ' : Φ.comap (Prod.map Subtype.val id) (vU.prodMap IsOpenEmbedding.id)
      = ρ.prod lineStructure := by
    have jo : IsOpenEmbedding (Prod.map (Subtype.val : U → M) (id : (Fin 1 → ℝ) → _)) :=
      vU.prodMap IsOpenEmbedding.id
    have a : Φ.comap (Prod.map Subtype.val id) (vU.prodMap IsOpenEmbedding.id)
        = ((σs.comap _ jo).changeModel μ).comap (onePoint U) (onePoint U).isOpenEmbedding := by
      rw [hΦ, changeModel_comap, comap_comp, comap_comp]
      rfl
    exact a.trans ((congrArg (fun θ : DiffStructure ((manifoldModel (n + 1)).prod
      𝓘(ℝ, Fin 1 → ℝ)) (U × (Fin 1 → ℝ)) => (θ.changeModel μ).comap (onePoint U)
        (onePoint U).isOpenEmbedding) hρ).trans (one_transport ρ))
  obtain ⟨σ, σU, Γ, cΓ, rΓ⟩ := product_structure_line hn Φ U ρ hρ' hm
  obtain ⟨Γ', c', r'⟩ := exists_concordance_transport (k := n + 1) μ.symm (halfProdEquiv n 1)
    f.symm Γ cΓ
  have i : f ∘ f.symm = id := funext f.apply_symm_apply
  have a : (Φ.changeModel μ.symm).comap f.symm f.symm.isOpenEmbedding = σs := by
    rw [hΦ, changeModel_comap, changeModel_symm, comap_comp]
    simp only [i, DiffStructure.comap_id]
  have b : ((σ.prod lineStructure).changeModel μ.symm).comap f.symm f.symm.isOpenEmbedding
      = σ.prod (euclidean 1) := by
    rw [← one_transport σ, ← hμ, ← hf, changeModel_comap, changeModel_symm, comap_comp]
    simp only [i, DiffStructure.comap_id]
  have cast : ∀ x x' y y' : DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin 1 → ℝ))
      (M × (Fin 1 → ℝ)), x = x' → y = y' →
      (∃ Γ : x.Concordance y, Γ.IsConditioned ∧ Γ.IsRel (U ×ˢ univ)) →
      ∃ Γ : x'.Concordance y', Γ.IsConditioned ∧ Γ.IsRel (U ×ˢ univ) := by
    rintro x _ y _ rfl rfl h
    exact h
  refine ⟨σ, σU, cast _ _ _ _ a b ⟨Γ', c', ?_⟩⟩
  have e : f.symm ⁻¹' (U ×ˢ univ) = U ×ˢ univ := rfl
  exact e ▸ r' _ (U.isOpen.prod isOpen_univ) rΓ

theorem product_structure_succ {n s : ℕ} (hn : 4 ≤ n) (hs : 1 ≤ s) {M : Type*}
    [TopologicalSpace M] [MetrizableSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]
    (σs : DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin (s + 1) → ℝ))
      (M × (Fin (s + 1) → ℝ)))
    (U : Opens M) (ρ : DiffStructure (manifoldModel (n + 1)) U)
    (hρ : σs.comap (Prod.map Subtype.val id)
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
        = ρ.prod (euclidean (s + 1)))
    (IH : ∀ (τs : DiffStructure ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin s → ℝ))
        (M × (Fin s → ℝ))),
      τs.comap (Prod.map Subtype.val id)
        (U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id) = ρ.prod (euclidean s) →
      ∃ σ : DiffStructure (manifoldModel (n + 1)) M, σ.restrict U = ρ ∧
        ∃ Γ : τs.Concordance (σ.prod (euclidean s)), Γ.IsConditioned ∧ Γ.IsRel (U ×ˢ univ)) :
    ∃ σ : DiffStructure (manifoldModel (n + 1)) M, σ.restrict U = ρ ∧
      ∃ Γ : σs.Concordance (σ.prod (euclidean (s + 1))),
        Γ.IsConditioned ∧ Γ.IsRel (U ×ˢ univ) := by
  have vU : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
  set κ := halfProdEquiv n s with hκ
  set μ := succEquiv n s with hμ
  set f := splitPoint M s with hf
  let chart : M × (Fin s → ℝ)
      → OpenPartialHomeomorph (M × (Fin s → ℝ)) (ManifoldHalfSpace (n + s + 1)) := fun x =>
    ((chartAt (ManifoldHalfSpace (n + 1)) x.1).prod
      (OpenPartialHomeomorph.refl (Fin s → ℝ))).transHomeomorph κ.base
  let _ : ChartedSpace (ManifoldHalfSpace (n + s + 1)) (M × (Fin s → ℝ)) :=
    { atlas := range chart
      chartAt := chart
      mem_chart_source := fun x => ⟨mem_chart_source _ x.1, mem_univ _⟩
      chart_mem_atlas := fun x => mem_range_self x }
  set Φ := (σs.changeModel μ).comap f f.isOpenEmbedding with hΦ
  set U' : Opens (M × (Fin s → ℝ)) := ⟨(U : Set M) ×ˢ univ, U.isOpen.prod isOpen_univ⟩ with hU'
  let e : U' ≃ₜ U × (Fin s → ℝ) :=
    { toFun := fun w => (⟨w.1.1, w.2.1⟩, w.1.2)
      invFun := fun p => ⟨((p.1 : M), p.2), p.1.2, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _ }
  set ρ' := ((ρ.prod (euclidean s)).changeModel κ).comap e e.isOpenEmbedding with hρ'
  have vU' : IsOpenEmbedding (Subtype.val : U' → M × (Fin s → ℝ)) :=
    U'.isOpen.isOpenEmbedding_subtypeVal
  have h' : Φ.comap (Prod.map Subtype.val id) (vU'.prodMap IsOpenEmbedding.id)
      = ρ'.prod lineStructure := by
    have jo : IsOpenEmbedding (Prod.map (Subtype.val : U → M) (id : (Fin (s + 1) → ℝ) → _)) :=
      vU.prodMap IsOpenEmbedding.id
    have em : IsOpenEmbedding (Prod.map e (id : ℝ → ℝ)) :=
      e.isOpenEmbedding.prodMap IsOpenEmbedding.id
    have a : Φ.comap (Prod.map Subtype.val id) (vU'.prodMap IsOpenEmbedding.id)
        = (((σs.comap _ jo).changeModel μ).comap (splitPoint U s)
          (splitPoint U s).isOpenEmbedding).comap (Prod.map e id) em := by
      rw [hΦ, changeModel_comap, comap_comp, comap_comp, comap_comp]
      rfl
    refine a.trans ((congrArg (fun θ : DiffStructure ((manifoldModel (n + 1)).prod
      𝓘(ℝ, Fin (s + 1) → ℝ)) (U × (Fin (s + 1) → ℝ)) => ((θ.changeModel μ).comap (splitPoint U s)
        (splitPoint U s).isOpenEmbedding).comap (Prod.map e id) em) hρ).trans ?_)
    rw [succ_transport, hρ', comap_prod _ lineStructure e.isOpenEmbedding
      IsOpenEmbedding.id, DiffStructure.comap_id]
  obtain ⟨σ', σ'U, Γ1, c1, r1⟩ := product_structure_line (n := n + s) (by omega) Φ U' ρ' h'
    (Or.inl (by omega))
  set σ'' := σ'.changeModel κ.symm with hσ''
  have h'' : σ''.comap (Prod.map Subtype.val id) (vU.prodMap IsOpenEmbedding.id)
      = ρ.prod (euclidean s) := by
    have l : IsOpenEmbedding (e.symm : U × (Fin s → ℝ) → U') := e.symm.isOpenEmbedding
    have a : σ''.comap (Prod.map Subtype.val id) (vU.prodMap IsOpenEmbedding.id)
        = ((σ'.restrict U').comap e.symm l).changeModel κ.symm := by
      rw [hσ'', DiffStructure.restrict, comap_comp, changeModel_comap]
      rfl
    have i : e ∘ e.symm = id := funext e.apply_symm_apply
    rw [a, σ'U, hρ', comap_comp]
    simp only [i, DiffStructure.comap_id, changeModel_symm]
  obtain ⟨σ, σU, Γ2, c2, r2⟩ := IH σ'' h''
  refine ⟨σ, σU, ?_⟩
  have ν := halfProdEquiv n (s + 1)
  obtain ⟨Γ3, c3, r3⟩ := exists_concordance_prod_line (k := n + s) κ Γ2 c2
  obtain ⟨Γ1', c1', r1'⟩ := exists_concordance_transport (k := n + (s + 1)) μ.symm
    (halfProdEquiv n (s + 1)) f.symm Γ1 c1
  obtain ⟨Γ3', c3', r3'⟩ := exists_concordance_transport (k := n + (s + 1)) (joinEquiv n s)
    (halfProdEquiv n (s + 1)) f.symm Γ3 c3
  have i : f ∘ f.symm = id := funext f.apply_symm_apply
  have a : (Φ.changeModel μ.symm).comap f.symm f.symm.isOpenEmbedding = σs := by
    rw [hΦ, changeModel_comap, changeModel_symm, comap_comp]
    simp only [i, DiffStructure.comap_id]
  have b : ((σ''.prod lineStructure).changeModel (joinEquiv n s)).comap f.symm
        f.symm.isOpenEmbedding
      = ((σ'.prod lineStructure).changeModel μ.symm).comap f.symm f.symm.isOpenEmbedding := by
    have p : σ''.prod lineStructure
        = (σ'.prod lineStructure).changeModel (κ.symm.prodRight 𝓘(ℝ, ℝ)) :=
      (changeModel_prod σ' lineStructure κ.symm _ fun _ => rfl).symm
    have q : (σ''.prod lineStructure).changeModel (joinEquiv n s)
        = (σ'.prod lineStructure).changeModel μ.symm := by
      rw [p]
      refine changeModel_changeModel _ _ _ _ fun x => ?_
      apply μ.base.injective
      change μ.base (μ.base.symm x) = _
      rw [μ.base.apply_symm_apply]
      change x = (κ.base ((κ.base.symm x.1).1, (splitLast s ((splitLast s).symm
        ((κ.base.symm x.1).2, x.2))).1), (splitLast s ((splitLast s).symm
        ((κ.base.symm x.1).2, x.2))).2)
      rw [(splitLast s).apply_symm_apply]
      change x = (κ.base (κ.base.symm x.1), x.2)
      rw [κ.base.apply_symm_apply]
      rfl
    rw [q]
  have d : (((σ.prod (euclidean s)).prod lineStructure).changeModel (joinEquiv n s)).comap f.symm
      f.symm.isOpenEmbedding = σ.prod (euclidean (s + 1)) := join_transport σ
  have rel1 : Γ1'.IsRel (U ×ˢ univ) := by
    have k : f.symm ⁻¹' ((U' : Set (M × (Fin s → ℝ))) ×ˢ univ) = U ×ˢ univ := by
      ext x
      exact ⟨fun h => ⟨h.1.1, mem_univ _⟩, fun h => ⟨⟨h.1, mem_univ _⟩, mem_univ _⟩⟩
    exact k ▸ r1' _ (U'.isOpen.prod isOpen_univ) r1
  have rel3 : Γ3'.IsRel (U ×ˢ univ) := by
    have k : f.symm ⁻¹' (((U : Set M) ×ˢ (univ : Set (Fin s → ℝ))) ×ˢ (univ : Set ℝ))
        = U ×ˢ univ := by
      ext x
      exact ⟨fun h => ⟨h.1.1, mem_univ _⟩, fun h => ⟨⟨h.1, mem_univ _⟩, mem_univ _⟩⟩
    exact k ▸ r3' _ ((U.isOpen.prod isOpen_univ).prod isOpen_univ)
      (r3 _ (U.isOpen.prod isOpen_univ) r2)
  have cast : ∀ x x' y y' : DiffStructure ((manifoldModel (n + 1)).prod
      𝓘(ℝ, Fin (s + 1) → ℝ)) (M × (Fin (s + 1) → ℝ)), x = x' → y = y' →
      (∃ Γ : x.Concordance y, Γ.IsConditioned ∧ Γ.IsRel (U ×ˢ univ)) →
      ∃ Γ : x'.Concordance y', Γ.IsConditioned ∧ Γ.IsRel (U ×ˢ univ) := by
    rintro x _ y _ rfl rfl h
    exact h
  have first := cast _ _ _ _ a b.symm ⟨Γ1', c1', rel1⟩
  have second := cast _ _ _ _ rfl d ⟨Γ3', c3', rel3⟩
  obtain ⟨Δ1, d1, s1⟩ := first
  obtain ⟨Δ2, d2, s2⟩ := second
  obtain ⟨Δ, dΔ, sΔ⟩ := Δ1.exists_trans (k := n + (s + 1)) (L := (halfProdEquiv n (s + 1)).linear)
    (φ := (halfProdEquiv n (s + 1)).base) (halfProdEquiv n (s + 1)).comm Δ2 d1 d2
  exact ⟨Δ, dΔ, sΔ _ (U.isOpen.prod isOpen_univ) s1 s2⟩

theorem product_structure {m s : ℕ} (hs : 1 ≤ s) {M : Type*} [TopologicalSpace M]
    [MetrizableSpace M] [ChartedSpace (ManifoldHalfSpace m) M]
    (σs : DiffStructure ((manifoldModel m).prod 𝓘(ℝ, Fin s → ℝ)) (M × (Fin s → ℝ)))
    (U : Opens M) (ρ : DiffStructure (manifoldModel m) U)
    (hρ : σs.comap (Prod.map Subtype.val id)
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id) = ρ.prod (euclidean s))
    (hm : 6 ≤ m ∨ m = 5 ∧ (manifoldModel m).boundary M ⊆ U) :
    ∃ σ : DiffStructure (manifoldModel m) M, σ.restrict U = ρ ∧
      ∃ Γ : σs.Concordance (σ.prod (euclidean s)),
        Γ.IsConditioned ∧ Γ.IsRel (U ×ˢ univ) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 4 ≤ n := by omega
  have hm' : 6 ≤ n + 1 ∨ (manifoldModel (n + 1)).boundary M ⊆ U := hm.imp_right And.right
  induction s, hs using Nat.le_induction with
  | base => exact product_structure_one hn σs U ρ hρ hm'
  | succ s hs IH => exact product_structure_succ hn hs σs U ρ hρ fun τs h => IH τs h

end Novikov
