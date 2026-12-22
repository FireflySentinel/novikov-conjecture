module

public import Novikov.SmoothStructure.Handle.Filled
public import Novikov.SmoothStructure.Handle.BadChart

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing HandleDomain

open scoped Classical

theorem restrict_eq_of_two {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    {α β : DiffStructure I M} {Q Q1 Q2 : Opens M} (hQ : (Q : Set M) ⊆ Q1 ∪ Q2)
    (h1 : α.restrict Q1 = β.restrict Q1) (h2 : α.restrict Q2 = β.restrict Q2) :
    α.restrict Q = β.restrict Q := by
  have key : ∀ (P : Opens M), α.restrict P = β.restrict P → ∀ (W : Opens Q),
      (∀ w ∈ W, (w : M) ∈ P) → (α.restrict Q).restrict W = (β.restrict Q).restrict W := by
    intro P hP W hW
    have hv : IsOpenEmbedding fun w : W => (w.1 : M) :=
      Q.isOpen.isOpenEmbedding_subtypeVal.comp W.isOpen.isOpenEmbedding_subtypeVal
    have e : ∀ γ : DiffStructure I M, (γ.restrict Q).restrict W = γ.comap _ hv := fun γ =>
      comap_comp _ _ _
    rw [e, e]
    exact comap_eq_of_eq_restrict hP hv fun w => hW w.1 w.2
  refine eq_of_restrict_cover (ι := Bool) (fun b => ⟨Subtype.val ⁻¹' (bif b then Q1 else Q2 : Opens M),
    (bif b then Q1 else Q2 : Opens M).isOpen.preimage continuous_subtype_val⟩) (fun x => ?_)
    fun b => ?_
  · rcases hQ x.2 with a | a
    · exact ⟨true, a⟩
    · exact ⟨false, a⟩
  · cases b
    · exact key Q2 h2 _ fun w hw => hw
    · exact key Q1 h1 _ fun w hw => hw

theorem exists_second_layer {k n q : ℕ} (h : k + n = q + 1 + 1) (c : ℝ) (hq : 3 ≤ q)
    {τ σ : DiffStructure (manifoldModel (q + 1 + 1))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))}
    (hτ : (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))).SmoothOn τ id univ)
    (hτ' : τ.SmoothOn (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))) id univ)
    (Γ : τ.Concordance σ)
    (α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (αs : ContDiff ℝ ∞ α)
    (αp : ∀ (y : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℤ),
      α (y + WithLp.toLp 2 (fun i => 8 * (v i : ℝ))) = α y)
    (αi : ∀ y : EuclideanSpace ℝ (Fin n),
      (n = 0 ∨ ∃ i, |y i - 8 * (round (y i / 8) : ℝ)| < 3) → Injective (fderiv ℝ α y))
    (αid : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ 2 → α y = y)
    (hc1 : c < 1)
    (U : Opens ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval))
    (hU : Γ.total.restrict U = (τ.prod interval).restrict U)
    (h0 : ∀ x, (x, (0 : unitInterval)) ∈ U)
    (hcol : ∀ (x : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) (t : unitInterval),
      c * 2 < ‖x.1‖ → ‖x.1‖ ≤ 2 → x.2 ∈ range α → (x, t) ∈ U) :
    ∃ (σ₂ : DiffStructure (manifoldModel (q + 1 + 1)) (TorusDomain h))
      (Γ₂ : (ofChartedSpace (manifoldModel (q + 1 + 1)) (TorusDomain h)).Concordance σ₂),
      Γ₂.total.AgreeNear (ofChartedSpace ((manifoldModel (q + 1 + 1)).prod (𝓡∂ 1))
        (TorusDomain h × unitInterval)) (edgeSet (q + 1 + 1) (TorusDomain h)) ∧
      ∀ (B : Opens (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))),
        (∀ z ∈ B, ‖z.1‖ < 2 ∧ ‖z.2‖ < 2) →
        ∀ (j : B × unitInterval → TorusDomain h × unitInterval) (hj : IsOpenEmbedding j),
          (∀ w, j w = (cover h w.1.1, w.2)) →
          ∀ (hi : IsOpenEmbedding (Prod.map (Subtype.val : B →
            EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) (id : unitInterval → _))),
            Γ₂.total.comap j hj = Γ.total.comap _ hi := by
  let V := TorusDomain h
  let JT := (manifoldModel (q + 1 + 1)).prod (𝓡∂ 1)
  let ST := ofChartedSpace JT (V × unitInterval)
  obtain ⟨δ, δ0, δ2, L, La, Lb, Lc, Ld⟩ :=
    exists_first_layer h c hq hτ hτ' Γ α αs αp αi αid hc1 U hU h0 hcol
  let D := layerDomain h c δ
  have Lstd := layer_std h c L Lb
  have finish : ∀ (Θ : DiffStructure JT (V × unitInterval)), Θ.AgreeNear ST (edgeSet (q + 1 + 1) V) →
      (∀ x ∉ (manifoldModel (q + 1 + 1)).boundary V, ∃ O : Opens V, x ∈ O ∧
        ∃ (σ : DiffStructure (manifoldModel (q + 1 + 1)) O)
          (Γ : (ofChartedSpace (manifoldModel (q + 1 + 1)) O).Concordance σ),
          ∀ hv : IsOpenEmbedding (Prod.map (Subtype.val : O → V) (id : unitInterval → _)),
            Γ.total = Θ.comap _ hv) →
      (∀ (B : Opens (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))),
        (∀ z ∈ B, ‖z.1‖ < 2 ∧ ‖z.2‖ < 2) →
        ∀ (j : B × unitInterval → V × unitInterval) (hj : IsOpenEmbedding j),
          (∀ w, j w = (cover h w.1.1, w.2)) →
          ∀ (hi : IsOpenEmbedding (Prod.map (Subtype.val : B →
            EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) (id : unitInterval → _))),
            Θ.comap j hj = Γ.total.comap _ hi) →
      ∃ (σ₂ : DiffStructure (manifoldModel (q + 1 + 1)) V)
        (Γ₂ : (ofChartedSpace (manifoldModel (q + 1 + 1)) V).Concordance σ₂),
        Γ₂.total.AgreeNear ST (edgeSet (q + 1 + 1) V) ∧
        ∀ (B : Opens (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))),
          (∀ z ∈ B, ‖z.1‖ < 2 ∧ ‖z.2‖ < 2) →
          ∀ (j : B × unitInterval → V × unitInterval) (hj : IsOpenEmbedding j),
            (∀ w, j w = (cover h w.1.1, w.2)) →
            ∀ (hi : IsOpenEmbedding (Prod.map (Subtype.val : B →
              EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) (id : unitInterval → _))),
              Γ₂.total.comap j hj = Γ.total.comap _ hi := by
    intro Θ near pieces prop
    obtain ⟨σ₂, Γ₂, e⟩ := exists_concordance_of_local (k := q + 1) (by omega) Θ near pieces
    refine ⟨σ₂, Γ₂, e ▸ near, fun B hB j hj hjv hi => ?_⟩
    rw [← prop B hB j hj hjv hi]
    congr 1
  by_cases hn : n = 0
  · have nobad : ∀ p : V, p ∉ layerBad h c := fun p hp => hp.1 hn
    have inD : ∀ w : V × unitInterval, w ∈ D := fun w c => nobad w.1 c.1
    set j : V × unitInterval → D := fun w => ⟨w, inD w⟩ with hj
    have jo : IsOpenEmbedding j :=
      IsOpenEmbedding.of_comp j D.isOpen.isOpenEmbedding_subtypeVal IsOpenEmbedding.id
    refine finish (L.comap j jo) ?_ (fun x _ => ?_) fun B hB i hi hiv hbi => ?_
    · set Q : Opens (V × unitInterval) := ⟨{w | (w.2 : ℝ) < δ ∨
        c < ‖first (torusConstraint h) w.1‖},
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).union
          (isOpen_lt continuous_const ((continuous_first (torusConstraint h)).comp
            continuous_fst).norm)⟩ with hQ
      refine ⟨Q, ?_, ?_⟩
      · rintro w (⟨hw, -⟩ | ⟨-, hw⟩)
        · have e := (mem_boundary_iff (torusConstraint h) w.1).1 hw
          exact Or.inr (by rw [e]; exact hc1)
        · have h0 : w.2 = 0 := hw
          refine Or.inl ?_
          rw [h0]
          exact δ0
      · have v : IsOpenEmbedding (Subtype.val : Q → V × unitInterval) :=
          Q.isOpen.isOpenEmbedding_subtypeVal
        unfold DiffStructure.restrict
        rw [comap_comp]
        exact Lstd Q (j ∘ Subtype.val) (jo.comp v) (fun w => w.2) v
    · obtain ⟨σ₁, Γ₁, e⟩ := Lc ⊤ fun p _ => nobad p
      refine ⟨⊤, mem_univ x, σ₁, Γ₁, fun hv => ?_⟩
      rw [e (j ∘ Prod.map Subtype.val id) (jo.comp hv) fun _ => rfl, comap_comp]
    · have a : ∀ w, ((j ∘ i) w).1 = (cover h w.1.1, w.2) := fun w => hiv w
      rw [comap_comp]
      exact Ld B hB (j ∘ i) (jo.comp hi) a hbi
  obtain ⟨Y, e, es, ei, hbad, hY, hBY⟩ := exists_bad_chart h c hc1 hn
  obtain ⟨σf, Γf, R, l6, R1, l60, l6d, fagree, fstd⟩ :=
    exists_filled_layer h c hq δ0 δ2 L La Lb Lc Y e es ei hbad hY
  have YV : IsOpenEmbedding (Prod.map (Subtype.val : Y → V) (id : unitInterval → _)) :=
    Y.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have stY := ofChartedSpace_comap_opens (p := q + 1 + 1) Y YV
  have bdV : ∀ p ∈ Y, p ∉ (manifoldModel (q + 1 + 1)).boundary V := by
    intro p hp c
    have a := (mem_boundary_iff (torusConstraint h) p).1 c
    exact (hY p hp).ne a
  let C : Set V := (fun v => (e.symm v : V)) '' closedBall 0 R
  have Cc : IsCompact C := (isCompact_closedBall _ _).image
    (continuous_subtype_val.comp e.symm.continuous)
  let O2 : Opens V := ⟨Cᶜ, Cc.isClosed.isOpen_compl⟩
  have O2bad : ∀ p ∈ O2, p ∉ layerBad h c := by
    intro p hp c
    obtain ⟨hpY, hn1⟩ := hbad p c
    refine hp ⟨e ⟨p, hpY⟩, closedBall_subset_closedBall R1 (mem_closedBall_zero_iff.2 hn1), ?_⟩
    change ((e.symm (e ⟨p, hpY⟩) : Y) : V) = p
    rw [e.symm_apply_apply]
  have CY : ∀ p ∈ C, p ∈ Y := by
    rintro _ ⟨v, -, rfl⟩
    exact (e.symm v).2
  have far : ∀ (p : V) (hp : p ∈ Y), p ∈ O2 → R < ‖e ⟨p, hp⟩‖ := by
    intro p hp c
    by_contra d
    refine c ⟨e ⟨p, hp⟩, mem_closedBall_zero_iff.2 (not_lt.1 d), ?_⟩
    change ((e.symm (e ⟨p, hp⟩) : Y) : V) = p
    rw [e.symm_apply_apply]
  let PY : Opens (V × unitInterval) := ⟨{w | w.1 ∈ Y}, Y.isOpen.preimage continuous_fst⟩
  let Pc : Opens (V × unitInterval) := ⟨{w | w.1 ∈ O2}, O2.isOpen.preimage continuous_fst⟩
  let kY : PY → Y × unitInterval := fun w => (⟨w.1.1, w.2⟩, w.1.2)
  have kYo : IsOpenEmbedding kY :=
    IsOpenEmbedding.of_comp kY YV PY.isOpen.isOpenEmbedding_subtypeVal
  have inD2 : ∀ w : Pc, w.1 ∈ D := fun w c => O2bad _ w.2 c.1
  let kc : Pc → D := fun w => ⟨w.1, inD2 w⟩
  have kco : IsOpenEmbedding kc :=
    IsOpenEmbedding.of_comp kc D.isOpen.isOpenEmbedding_subtypeVal
      Pc.isOpen.isOpenEmbedding_subtypeVal
  have overlap : ∀ (M : Type) [TopologicalSpace M] (a : M → PY) (b : M → Pc)
      (ha' : IsOpenEmbedding a) (hb' : IsOpenEmbedding b), (∀ m, (a m).1 = (b m).1) →
      (Γf.total.comap kY kYo).comap a ha' = (L.comap kc kco).comap b hb' := by
    intro M _ a b ha' hb' hab
    have l : (Γf.total.comap kY kYo).comap a ha' = Γf.total.comap (kY ∘ a) (kYo.comp ha') :=
      comap_comp _ _ _
    have r : (L.comap kc kco).comap b hb' = L.comap (kc ∘ b) (kco.comp hb') := comap_comp _ _ _
    rw [l, r]
    refine fagree M _ _ _ _ (fun m => (hab m).symm) fun m => ?_
    exact far _ (a m).2 (show (a m).1.1 ∈ O2 by
      rw [hab]
      exact (b m).2)
  have glued : ∃ Θ : DiffStructure JT (V × unitInterval),
      Θ.restrict PY = Γf.total.comap kY kYo ∧ Θ.restrict Pc = L.comap kc kco := by
    let Q : Bool → Opens (V × unitInterval) := fun i => bif i then PY else Pc
    let ρ : ∀ i, DiffStructure JT (Q i) := fun i =>
      Bool.rec (motive := fun i => DiffStructure JT (Q i)) (L.comap kc kco)
        (Γf.total.comap kY kYo) i
    have c : ∀ i j : Bool,
        (ρ i).comap (Opens.inclusion (inf_le_left : Q i ⊓ Q j ≤ Q i))
            (Opens.isOpenEmbedding_of_le inf_le_left)
          = (ρ j).comap (Opens.inclusion (inf_le_right : Q i ⊓ Q j ≤ Q j))
            (Opens.isOpenEmbedding_of_le inf_le_right) := by
      intro i j
      cases i <;> cases j
      · rfl
      · exact (overlap _ (Opens.inclusion (inf_le_right : Pc ⊓ PY ≤ PY))
          (Opens.inclusion inf_le_left) (Opens.isOpenEmbedding_of_le inf_le_right)
          (Opens.isOpenEmbedding_of_le inf_le_left) fun _ => rfl).symm
      · exact overlap _ (Opens.inclusion (inf_le_left : PY ⊓ Pc ≤ PY))
          (Opens.inclusion inf_le_right) (Opens.isOpenEmbedding_of_le inf_le_left)
          (Opens.isOpenEmbedding_of_le inf_le_right) fun _ => rfl
      · rfl
    have cv : ∀ w : V × unitInterval, ∃ i, w ∈ Q i := by
      intro w
      by_cases hw : w.1 ∈ Y
      · exact ⟨true, hw⟩
      · exact ⟨false, fun hc => hw (CY _ hc)⟩
    obtain ⟨Θ, hΘ⟩ := exists_glue Q cv ρ c
    exact ⟨Θ, hΘ true, hΘ false⟩
  obtain ⟨Θ, ΘY, Θc⟩ := glued
  have viaY : ∀ (M : Type) [TopologicalSpace M] (i : M → V × unitInterval) (hi : IsOpenEmbedding i)
      (k : M → Y × unitInterval) (hk : IsOpenEmbedding k),
      (∀ m, i m = (((k m).1 : V), (k m).2)) → Θ.comap i hi = Γf.total.comap k hk := by
    intro M _ i hi k hk eik
    have m : ∀ m, i m ∈ PY := fun m => by
      change (i m).1 ∈ Y
      rw [eik]
      exact (k m).1.2
    let i' : M → PY := fun x => ⟨i x, m x⟩
    have i'o : IsOpenEmbedding i' :=
      IsOpenEmbedding.of_comp i' PY.isOpen.isOpenEmbedding_subtypeVal hi
    have a : Θ.comap i hi = (Θ.restrict PY).comap i' i'o :=
      (comap_comp Θ i'o PY.isOpen.isOpenEmbedding_subtypeVal).symm
    have b : kY ∘ i' = k := funext fun x => by
      refine Prod.ext (Subtype.ext ?_) ?_
      · exact (Prod.ext_iff.1 (eik x)).1
      · exact (Prod.ext_iff.1 (eik x)).2
    rw [a, ΘY]
    exact (comap_comp _ _ _).trans (comap_congr _ b _ _)
  have viac : ∀ (M : Type) [TopologicalSpace M] (i : M → V × unitInterval) (hi : IsOpenEmbedding i)
      (k : M → D) (hk : IsOpenEmbedding k), (∀ m, (i m).1 ∈ O2) → (∀ m, (k m).1 = i m) →
      Θ.comap i hi = L.comap k hk := by
    intro M _ i hi k hk m eik
    let i' : M → Pc := fun x => ⟨i x, m x⟩
    have i'o : IsOpenEmbedding i' :=
      IsOpenEmbedding.of_comp i' Pc.isOpen.isOpenEmbedding_subtypeVal hi
    have a : Θ.comap i hi = (Θ.restrict Pc).comap i' i'o :=
      (comap_comp Θ i'o Pc.isOpen.isOpenEmbedding_subtypeVal).symm
    have b : kc ∘ i' = k := funext fun x => Subtype.ext (eik x).symm
    rw [a, Θc]
    exact (comap_comp _ _ _).trans (comap_congr _ b _ _)
  let Q1 : Opens (V × unitInterval) := ⟨{w | w.1 ∈ Y ∧ (w.2 : ℝ) < l6},
    (Y.isOpen.preimage continuous_fst).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)⟩
  let Q2 : Opens (V × unitInterval) := ⟨{w | w.1 ∈ O2 ∧
    ((w.2 : ℝ) < l6 ∨ c < ‖first (torusConstraint h) w.1‖)},
    (O2.isOpen.preimage continuous_fst).inter
      ((isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).union
        (isOpen_lt continuous_const ((continuous_first (torusConstraint h)).comp
          continuous_fst).norm))⟩
  have e1 : Θ.restrict Q1 = ST.restrict Q1 := by
    have v : IsOpenEmbedding (Subtype.val : Q1 → V × unitInterval) :=
      Q1.isOpen.isOpenEmbedding_subtypeVal
    let W : Opens (Y × unitInterval) := ⟨{w | (w.2 : ℝ) < l6},
      isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
    let c : Q1 → W := fun w => ⟨(⟨w.1.1, w.2.1⟩, w.1.2), w.2.2⟩
    have vW : IsOpenEmbedding (Subtype.val : W → Y × unitInterval) :=
      W.isOpen.isOpenEmbedding_subtypeVal
    have co : IsOpenEmbedding c :=
      IsOpenEmbedding.of_comp c (YV.comp vW) v
    have a : Θ.restrict Q1 = Γf.total.comap (Subtype.val ∘ c) (vW.comp co) :=
      viaY Q1 _ v _ _ fun _ => rfl
    have b : Γf.total.comap (Subtype.val ∘ c) (vW.comp co) = (Γf.total.restrict W).comap c co :=
      (comap_comp _ _ _).symm
    have d : ((ofChartedSpace JT (Y × unitInterval)).restrict W).comap c co
        = ST.restrict Q1 := by
      rw [← stY]
      exact ((comap_comp _ _ _).trans (comap_comp _ _ _))
    rw [a, b, fstd W fun w hw => hw]
    exact d
  have e2 : Θ.restrict Q2 = ST.restrict Q2 := by
    have v : IsOpenEmbedding (Subtype.val : Q2 → V × unitInterval) :=
      Q2.isOpen.isOpenEmbedding_subtypeVal
    have inD3 : ∀ w : Q2, w.1 ∈ D := fun w c => O2bad _ w.2.1 c.1
    let k : Q2 → D := fun w => ⟨w.1, inD3 w⟩
    have ko : IsOpenEmbedding k :=
      IsOpenEmbedding.of_comp k D.isOpen.isOpenEmbedding_subtypeVal v
    have a : Θ.restrict Q2 = L.comap k ko := viac Q2 _ v k ko (fun w => w.2.1) fun _ => rfl
    have b : L.comap k ko = ST.comap _ v := Lstd Q2 k ko (fun w => by
      rcases w.2.2 with c | c
      · exact Or.inl (lt_trans c l6d)
      · exact Or.inr c) v
    rw [a, b]
    rfl
  refine finish Θ ?_ (fun x _ => ?_) fun B hB i hi hiv hbi => ?_
  · let Q : Opens (V × unitInterval) := ⟨{w | (w.2 : ℝ) < l6 ∨
      (c < ‖first (torusConstraint h) w.1‖ ∧ w.1 ∈ O2)},
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).union
        ((isOpen_lt continuous_const ((continuous_first (torusConstraint h)).comp
          continuous_fst).norm).inter (O2.isOpen.preimage continuous_fst))⟩
    refine ⟨Q, ?_, restrict_eq_of_two (Q1 := Q1) (Q2 := Q2) ?_ e1 e2⟩
    · rintro w (⟨hw, -⟩ | ⟨-, hw⟩)
      · have cb := (mem_boundary_iff (torusConstraint h) w.1).1 hw
        refine Or.inr ⟨by rw [cb]; exact hc1, fun d => ?_⟩
        exact bdV _ (CY _ d) hw
      · have h0 : w.2 = 0 := hw
        refine Or.inl ?_
        rw [h0]
        exact l60
    · intro w hw
      rcases hw with c | c
      · by_cases hy : w.1 ∈ Y
        · exact Or.inl ⟨hy, c⟩
        · exact Or.inr ⟨fun d => hy (CY _ d), Or.inl c⟩
      · exact Or.inr ⟨c.2, Or.inr c.1⟩
  · by_cases hx : x ∈ Y
    · refine ⟨Y, hx, σf, Γf, fun hv => ?_⟩
      exact ((viaY _ _ hv id IsOpenEmbedding.id fun _ => rfl).trans (comap_id _)).symm
    · have x2 : x ∈ O2 := fun d => hx (CY _ d)
      obtain ⟨σ2, Γ2, h2⟩ := Lc O2 O2bad
      refine ⟨O2, x2, σ2, Γ2, fun hv => ?_⟩
      have inD4 : ∀ w : O2 × unitInterval, ((w.1 : V), w.2) ∈ D := fun w c =>
        O2bad _ w.1.2 c.1
      let k : O2 × unitInterval → D := fun w => ⟨((w.1 : V), w.2), inD4 w⟩
      have ko : IsOpenEmbedding k :=
        IsOpenEmbedding.of_comp k D.isOpen.isOpenEmbedding_subtypeVal hv
      rw [h2 k ko fun _ => rfl]
      exact (viac _ _ hv k ko (fun w => w.1.2) fun _ => rfl).symm
  · have i2 : ∀ w, (i w).1 ∈ O2 := by
      intro w c
      refine hBY w.1.1 (hB _ w.1.2).1 (hB _ w.1.2).2 ?_
      rw [hiv] at c
      exact CY _ c
    have inD5 : ∀ w, i w ∈ D := fun w c => O2bad _ (i2 w) c.1
    let k : B × unitInterval → D := fun w => ⟨i w, inD5 w⟩
    have ko : IsOpenEmbedding k :=
      IsOpenEmbedding.of_comp k D.isOpen.isOpenEmbedding_subtypeVal hi
    rw [viac _ i hi k ko i2 fun _ => rfl]
    exact Ld B hB k ko (fun w => hiv w) hbi

end Novikov
