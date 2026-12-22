module

public import Novikov.SmoothStructure.Handle.Pullback
public import Novikov.SmoothStructure.Handle.LayerGlue

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing HandleDomain

open scoped Classical

theorem not_corner_of_chart {p : ℕ} {M : Type*} [TopologicalSpace M]
    (L : DiffStructure ((manifoldModel (p + 1)).prod (𝓡∂ 1)) M) (P : Opens M)
    (ρ : DiffStructure ((manifoldModel (p + 1)).prod (𝓡∂ 1)) P) (e : L.restrict P = ρ) (x : P)
    (hc : ∃ c ∈ ρ.atlas, x ∈ c.source ∧ ¬CornerAt c x) :
    ∀ d ∈ L.atlas, x.1 ∈ d.source → ¬CornerAt d x.1 := by
  intro d hd xd cd
  obtain ⟨c, hc, xc, nc⟩ := hc
  subst e
  have hv : IsOpenEmbedding (Subtype.val : P → M) := P.isOpen.isOpenEmbedding_subtypeVal
  have : Nonempty P := ⟨x⟩
  set g := hv.toOpenPartialHomeomorph (Subtype.val : P → M) with hg
  have m : g.symm.trans c ∈ L.atlas := (mem_atlas_comap_iff L hv c).1 hc
  have gx : g.symm x.1 = x := g.left_inv (by simp [hg])
  have ms : x.1 ∈ (g.symm.trans c).source := by
    refine ⟨by simp [hg], ?_⟩
    change g.symm x.1 ∈ c.source
    rwa [gx]
  have a := CornerAt.of_atlas L hd m xd ms cd
  refine nc ?_
  change manifoldModel (p + 1) (c (g.symm x.1)).1 ∈ _ ∧ (𝓡∂ 1) (c (g.symm x.1)).2 ∈ _ at a
  rw [gx] at a
  exact a

theorem exists_first_layer {k n q : ℕ} (h : k + n = q + 1 + 1) (c : ℝ) (hq : 3 ≤ q)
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
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∃ L : DiffStructure ((manifoldModel (q + 1 + 1)).prod (𝓡∂ 1)) (layerDomain h c δ),
        (∀ z : layerDomain h c δ,
          z.1.1 ∉ (manifoldModel (q + 1 + 1)).boundary (TorusDomain h) →
            ∀ d ∈ L.atlas, z ∈ d.source → ¬CornerAt d z) ∧
        (∀ U : Opens (layerDomain h c δ),
          (∀ z ∈ U, (z.1.2 : ℝ) < δ ∨ c < ‖first (torusConstraint h) z.1.1‖) →
          L.restrict U = ((ofChartedSpace ((manifoldModel (q + 1 + 1)).prod (𝓡∂ 1))
            (TorusDomain h × unitInterval)).restrict (layerDomain h c δ)).restrict U) ∧
        (∀ O : Opens (TorusDomain h), (∀ p ∈ O, p ∉ layerBad h c) →
          ∃ (σ₁ : DiffStructure (manifoldModel (q + 1 + 1)) O)
            (Γ₁ : (ofChartedSpace (manifoldModel (q + 1 + 1)) O).Concordance σ₁),
            ∀ (j : O × unitInterval → layerDomain h c δ) (hj : IsOpenEmbedding j),
              (∀ w, (j w).1 = ((w.1 : TorusDomain h), w.2)) → Γ₁.total = L.comap j hj) ∧
        ∀ (B : Opens (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))),
          (∀ z ∈ B, ‖z.1‖ < 2 ∧ ‖z.2‖ < 2) →
          ∀ (j : B × unitInterval → layerDomain h c δ) (hj : IsOpenEmbedding j),
            (∀ w, (j w).1 = (cover h w.1.1, w.2)) →
            ∀ (hi : IsOpenEmbedding (Prod.map (Subtype.val : B →
              EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) (id : unitInterval → _))),
              L.comap j hj = Γ.total.comap _ hi := by
  let V := TorusDomain h
  let JT := (manifoldModel (q + 1 + 1)).prod (𝓡∂ 1)
  obtain ⟨δ, δ0, δ2, b, Flh, σ', ΓW, ΓWt, bcov, near⟩ :=
    exists_torus_pullback h c hτ hτ' Γ α αs αp αi αid U hU h0 hcol
  let D := layerDomain h c δ
  let W : Opens V := ⟨torusGood h, isOpen_torusGood h⟩
  let S : Opens (V × unitInterval) := ⟨{z | (z.2 : ℝ) < δ ∨
    c < ‖first (torusConstraint h) z.1‖},
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).union
      (isOpen_lt continuous_const ((continuous_first (torusConstraint h)).comp
        continuous_fst).norm)⟩
  let ST := ofChartedSpace JT (V × unitInterval)
  have cover2 : ∀ z ∈ D, z.1 ∈ W ∨ z ∈ S := by
    intro z zD
    have zD' : ¬(z.1 ∈ layerBad h c ∧ δ ≤ (z.2 : ℝ)) := zD
    by_cases ht : (z.2 : ℝ) < δ
    · exact Or.inr (Or.inl ht)
    by_cases ho : c < ‖first (torusConstraint h) z.1‖
    · exact Or.inr (Or.inr ho)
    refine Or.inl ⟨lt_of_le_of_lt (not_lt.1 ho) hc1, ?_⟩
    by_cases hn : n = 0
    · exact Or.inl hn
    refine Or.inr ?_
    by_contra c
    refine zD' ⟨⟨hn, not_lt.1 ho, fun i => ?_⟩, not_lt.1 ht⟩
    exact not_lt.1 fun c' => c ⟨i, c'⟩
  obtain ⟨L, P1, P2⟩ := exists_two_glue D W S ΓW.total near cover2
  refine ⟨δ, δ0, δ2, L, ?_, ?_, ?_, ?_⟩
  · intro z hz d hd zd
    rcases cover2 z.1 z.2 with a | a
    · let A : Opens D := ⟨{y | y.1.1 ∈ W}, W.isOpen.preimage
        (continuous_fst.comp continuous_subtype_val)⟩
      let k : A → W × unitInterval := fun y => (⟨y.1.1.1, y.2⟩, y.1.1.2)
      have va : IsOpenEmbedding (Subtype.val : A → D) := A.isOpen.isOpenEmbedding_subtypeVal
      have eW : IsOpenEmbedding (Prod.map (Subtype.val : W → V) (id : unitInterval → _)) :=
        W.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
      have ko : IsOpenEmbedding k := IsOpenEmbedding.of_comp k eW
        (D.isOpen.isOpenEmbedding_subtypeVal.comp va)
      have e : L.restrict A = ΓW.total.comap k ko := P1 A Subtype.val va k ko fun _ => rfl
      refine not_corner_of_chart (p := q + 1) L A _ e ⟨z, a⟩ ?_ d hd zd
      let x : A := ⟨z, a⟩
      obtain ⟨c, hc, xc⟩ := ΓW.total.cover (k x)
      have : Nonempty A := ⟨x⟩
      refine ⟨_, ΓW.total.mem_atlas_comap ko hc, ⟨mem_univ _, xc⟩, fun cn => ?_⟩
      have cc : CornerAt c (k x) := cn
      have r := (ΓW.corners c hc (k x) xc).1 cc
      have b0 := r.1
      rw [(ofChartedSpace (manifoldModel (q + 1 + 1)) W).boundary_eq, boundary_opens] at b0
      exact hz b0
    · let A : Opens D := ⟨{y | y.1 ∈ S}, S.isOpen.preimage continuous_subtype_val⟩
      let k : A → V × unitInterval := fun y => y.1.1
      have va : IsOpenEmbedding (Subtype.val : A → D) := A.isOpen.isOpenEmbedding_subtypeVal
      have ko : IsOpenEmbedding k := D.isOpen.isOpenEmbedding_subtypeVal.comp va
      have e : L.restrict A = ST.comap k ko :=
        P2 A Subtype.val va k ko (fun _ => rfl) fun y => y.2
      refine not_corner_of_chart (p := q + 1) L A _ e ⟨z, a⟩ ?_ d hd zd
      let x : A := ⟨z, a⟩
      obtain ⟨c, hc, xc⟩ := ST.cover z.1
      have : Nonempty A := ⟨x⟩
      refine ⟨_, ST.mem_atlas_comap ko hc, ⟨mem_univ _, xc⟩, fun cn => ?_⟩
      have cc : CornerAt c z.1 := cn
      have es : ST = (ofChartedSpace (manifoldModel (q + 1 + 1)) V).prod interval :=
        ofChartedSpace_prod_interval.symm
      have r := (hasProductCorners_prod_interval (m := q + 1)
        (ofChartedSpace (manifoldModel (q + 1 + 1)) V) c (es ▸ hc) z.1 xc).1 cc
      have b0 := r.1
      exact hz ((ofChartedSpace (manifoldModel (q + 1 + 1)) V).boundary_eq ▸ b0)
  · intro U' hU'
    have va : IsOpenEmbedding (Subtype.val : U' → D) := U'.isOpen.isOpenEmbedding_subtypeVal
    have ko : IsOpenEmbedding fun y : U' => y.1.1 :=
      D.isOpen.isOpenEmbedding_subtypeVal.comp va
    have e : L.restrict U' = ST.comap _ ko :=
      P2 U' Subtype.val va _ ko (fun _ => rfl) fun y => hU' y.1 y.2
    rw [e]
    unfold DiffStructure.restrict
    rw [comap_comp]
    rfl
  · intro O hO
    have eO : IsOpenEmbedding (Prod.map (Subtype.val : O → V) (id : unitInterval → _)) :=
      O.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    have inD : ∀ w : O × unitInterval, ((w.1 : V), w.2) ∈ D := fun w c =>
      hO w.1 w.1.2 c.1
    set j0 : O × unitInterval → D := fun w => ⟨((w.1 : V), w.2), inD w⟩ with hj0
    have j0o : IsOpenEmbedding j0 :=
      IsOpenEmbedding.of_comp j0 D.isOpen.isOpenEmbedding_subtypeVal eO
    set Θ := L.comap j0 j0o with hΘ
    set SO := ofChartedSpace (manifoldModel (q + 1 + 1)) O with hSO
    set STO := ofChartedSpace JT (O × unitInterval) with hSTO
    have stO : ST.comap _ eO = STO := ofChartedSpace_comap_opens O eO
    have collar : ∀ Q : Opens (O × unitInterval),
        (∀ w ∈ Q, (w.2 : ℝ) < δ ∨ c < ‖first (torusConstraint h) w.1.1‖) →
        Θ.restrict Q = STO.restrict Q := by
      intro Q hQ
      have v : IsOpenEmbedding (Subtype.val : Q → O × unitInterval) :=
        Q.isOpen.isOpenEmbedding_subtypeVal
      have a : Θ.restrict Q = L.comap (j0 ∘ Subtype.val) (j0o.comp v) := comap_comp _ _ _
      have b : L.comap (j0 ∘ Subtype.val) (j0o.comp v)
          = ST.comap (Prod.map Subtype.val id ∘ Subtype.val) (eO.comp v) :=
        P2 Q _ _ _ _ (fun _ => rfl) fun w => hQ w.1 w.2
      rw [a, b, ← stO]
      unfold DiffStructure.restrict
      rw [comap_comp]
    have Θedge : Θ.AgreeNear STO (edgeSet (q + 1 + 1) O) := by
      set Q : Opens (O × unitInterval) := ⟨{w | (w.2 : ℝ) < δ ∨
        c < ‖first (torusConstraint h) w.1.1‖},
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).union
          (isOpen_lt continuous_const ((continuous_first (torusConstraint h)).comp
            (continuous_subtype_val.comp continuous_fst)).norm)⟩ with hQ
      refine ⟨Q, ?_, collar Q fun w hw => hw⟩
      rintro w (⟨hw, -⟩ | ⟨-, hw⟩)
      · rw [boundary_opens] at hw
        have e := (mem_boundary_iff (torusConstraint h) w.1.1).1 hw
        exact Or.inr (by rw [e]; exact hc1)
      · have h0 : w.2 = 0 := hw
        refine Or.inl ?_
        rw [h0]
        exact δ0
    refine (exists_concordance_of_local (k := q + 1) (by omega) Θ Θedge fun x hx => ?_).imp
      fun σ₁ a => a.imp fun Γ₁ e j hj hjv => ?_
    swap
    · have ej : j = j0 := funext fun w => Subtype.ext (hjv w)
      subst ej
      exact e
    have xb : ‖first (torusConstraint h) x.1‖ < 1 := by
      refine lt_of_le_of_ne (norm_first_le _ _) fun c => hx ?_
      rw [boundary_opens]
      exact (mem_boundary_iff (torusConstraint h) x.1).2 c
    by_cases xg : x.1 ∈ W
    · set O' : Opens O := ⟨Subtype.val ⁻¹' W, W.isOpen.preimage continuous_subtype_val⟩ with hO'
      set f : O' → W := fun y => ⟨y.1.1, y.2⟩ with hf
      have v' : IsOpenEmbedding fun y : O' => y.1.1 :=
        O.isOpen.isOpenEmbedding_subtypeVal.comp O'.isOpen.isOpenEmbedding_subtypeVal
      have fo : IsOpenEmbedding f :=
        IsOpenEmbedding.of_comp f W.isOpen.isOpenEmbedding_subtypeVal v'
      have stdf : (ofChartedSpace (manifoldModel (q + 1 + 1)) W).comap f fo
          = ofChartedSpace (manifoldModel (q + 1 + 1)) O' := by
        rw [← ofChartedSpace_restrict W, ← ofChartedSpace_restrict O',
          ← ofChartedSpace_restrict O]
        unfold DiffStructure.restrict
        rw [comap_comp, comap_comp]
        rfl
      obtain ⟨A, hA⟩ := exists_concordance_comap (k := q + 1) ΓW fo stdf
      refine ⟨O', xg, _, A, fun hv => ?_⟩
      have eF : IsOpenEmbedding (Prod.map f (id : unitInterval → _)) :=
        fo.prodMap IsOpenEmbedding.id
      have a : Θ.comap _ hv = L.comap (j0 ∘ Prod.map Subtype.val id) (j0o.comp hv) :=
        comap_comp _ _ _
      have b : L.comap (j0 ∘ Prod.map Subtype.val id) (j0o.comp hv) = ΓW.total.comap _ eF :=
        P1 _ _ _ _ _ fun _ => rfl
      rw [hA eF, a, b]
    · have xc : c < ‖first (torusConstraint h) x.1‖ := by
        by_contra c
        have xbad := hO x.1 x.2
        refine xg ⟨xb, ?_⟩
        by_cases hn : n = 0
        · exact Or.inl hn
        refine Or.inr ?_
        by_contra c2
        exact xbad ⟨hn, not_lt.1 c, fun i => not_lt.1 fun c' => c2 ⟨i, c'⟩⟩
      set O' : Opens O := ⟨{y | c < ‖first (torusConstraint h) y.1‖},
        isOpen_lt continuous_const ((continuous_first (torusConstraint h)).comp
          continuous_subtype_val).norm⟩ with hO'
      obtain ⟨A, hA⟩ := exists_prod_concordance (k := q + 1) (V := O')
      refine ⟨O', xc, _, A, fun hv => ?_⟩
      have st' := ofChartedSpace_comap_opens (p := q + 1 + 1) O' hv
      rw [hA, ← st']
      refine (comap_eq_of_eq_restrict (S := ⟨range (Prod.map (Subtype.val : O' → O) id),
        hv.isOpen_range⟩) (collar _ ?_) hv fun w => mem_range_self w).symm
      rintro _ ⟨w, rfl⟩
      exact Or.inr w.1.2
  · intro B hB j hj hjv hi
    have mW : ∀ z : B, cover h z.1 ∈ W := by
      intro z
      have zb := hB z.1 z.2
      refine (mem_torusGood_cover h zb.1.le).2 ⟨zb.1, ?_⟩
      by_cases hn : n = 0
      · exact Or.inl hn
      obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      refine Or.inr ⟨i, ?_⟩
      have a : |z.1.2 i| < 2 := by
        have c := PiLp.norm_apply_le z.1.2 i
        rw [Real.norm_eq_abs] at c
        exact c.trans_lt zb.2
      have r : round (z.1.2 i / 8) = 0 := by
        rw [round_eq_zero_iff]
        rw [abs_lt] at a
        constructor <;> linarith [a.1, a.2]
      rw [r, Int.cast_zero, mul_zero, sub_zero]
      exact a.trans (by norm_num)
    set g : B → W := fun z => ⟨cover h z.1, mW z⟩ with hg
    have ko : IsOpenEmbedding (Prod.map g (id : unitInterval → _)) := by
      have v : IsOpenEmbedding (Prod.map (Subtype.val : W → V) (id : unitInterval → _)) :=
        W.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
      refine IsOpenEmbedding.of_comp _ v ?_
      have e : Prod.map Subtype.val id ∘ Prod.map g (id : unitInterval → _)
          = Subtype.val ∘ j := funext fun w => (hjv w).symm
      rw [e]
      exact D.isOpen.isOpenEmbedding_subtypeVal.comp hj
    have a : L.comap j hj = ΓW.total.comap _ ko := P1 _ j hj _ ko fun w => hjv w
    have bg : (Prod.map b id) ∘ Prod.map g (id : unitInterval → _)
        = Prod.map Subtype.val id := funext fun w => by
      have zb := hB w.1.1 w.1.2
      exact Prod.ext (bcov w.1.1 (mW w.1) zb.1 zb.2) rfl
    rw [a]
    rw [ΓWt]
    refine eq_of_smooth_id ?_ ?_
    · refine smooth_into_comap (f := id) hi ?_
      have c := (smooth_comapLocal Γ.total Flh).comp
        (smooth_comap (Γ.total.comapLocal (Prod.map b id) Flh) ko)
      rw [bg] at c
      exact c
    · refine smooth_into_comap (f := id) ko ?_
      refine smooth_into_comapLocal Γ.total Flh (ko.continuous) ?_
      change (Γ.total.comap _ hi).Smooth Γ.total (Prod.map b id ∘ Prod.map g id)
      rw [bg]
      exact smooth_comap _ _

end Novikov
