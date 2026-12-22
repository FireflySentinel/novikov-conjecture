module

public import Novikov.HomotopySphere.Framed.Additive.Equivalence
public import Novikov.HomotopySphere.Framed.Additive.Neck
public import Novikov.HomotopySphere.Framed.Obstruction.FreeClass
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere

universe u v

open Framed Framed.SumLemma
open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)

variable {n : ℕ}

theorem exists_continuousMap_of_openCover {A B X Y : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y] {i : A → X} {j : B → X}
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) (hc : range i ∪ range j = univ)
    (f : C(A, Y)) (g : C(B, Y)) (h : ∀ a b, i a = j b → f a = g b) :
    ∃ F : C(X, Y), (∀ a, F (i a) = f a) ∧ ∀ b, F (j b) = g b := by
  have e : ∀ x : X, ∃ y : Y, (∀ a, i a = x → y = f a) ∧ ∀ b, j b = x → y = g b := by
    intro x
    have hx : x ∈ range i ∪ range j := by
      rw [hc]
      exact mem_univ x
    rcases hx with ⟨a, ha⟩ | ⟨b, hb⟩
    · refine ⟨f a, fun a' ha' => ?_, fun b hb => h a b (ha.trans hb.symm)⟩
      rw [hi.injective (ha'.trans ha.symm)]
    · refine ⟨g b, fun a ha => (h a b (ha.trans hb.symm)).symm, fun b' hb' => ?_⟩
      rw [hj.injective (hb'.trans hb.symm)]
  choose F h1 h2 using e
  have hF1 : ∀ a, F (i a) = f a := fun a => h1 _ a rfl
  have hF2 : ∀ b, F (j b) = g b := fun b => h2 _ b rfl
  refine ⟨⟨F, continuous_iff_continuousAt.2 fun x => ?_⟩, hF1, hF2⟩
  have hx : x ∈ range i ∪ range j := by
    rw [hc]
    exact mem_univ x
  rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · refine hi.continuousAt_iff.1 ?_
    exact f.continuous.continuousAt.congr (Eventually.of_forall fun a => (hF1 a).symm)
  · refine hj.continuousAt_iff.1 ?_
    exact g.continuous.continuousAt.congr (Eventually.of_forall fun b => (hF2 b).symm)

theorem Disc.exists_homotopy_rel {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [SimplyConnectedSpace Y] (D : Disc X n) {f₀ f₁ : C(X, Y)} {y : Y}
    (h₀ : ∀ x ∈ D.chart.source, euclideanNorm (D.chart x - D.chart D.center) ≤ D.radius →
      f₀ x = y)
    (h₁ : ∀ x ∈ D.chart.source, euclideanNorm (D.chart x - D.chart D.center) ≤ D.radius →
      f₁ x = y)
    (e : f₀.Homotopic f₁) {r : ℝ} (hr : 0 < r) (hrR : r < D.radius) :
    ∃ J : f₀.Homotopy f₁, ∀ t, ∀ x ∈ D.chart.source,
      euclideanNorm (D.chart x - D.chart D.center) ≤ r → J (t, x) = y := by
  obtain ⟨H⟩ := e
  set χ := D.chart with hχ
  set u := χ D.center with hu
  set R := D.radius with hR
  set r' := (r + R) / 2 with hr'
  have hrr' : r < r' := by
    rw [hr']
    linarith
  have hr'R : r' < R := by
    rw [hr']
    linarith
  have hr'0 : 0 < r' := hr.trans hrr'
  have hR0 : 0 < R := hr.trans hrR
  have htarget : ∀ w, euclideanNorm (w - u) ≤ R → w ∈ χ.target := fun w hw =>
    D.subset ((weight_le_one_iff hR0 _).2 hw)
  set B : ℝ → Set X := fun ρ => χ.symm '' {w | euclideanNorm (w - u) ≤ ρ} with hB
  have hBm : ∀ ρ ≤ R, ∀ x, x ∈ B ρ ↔ x ∈ χ.source ∧ euclideanNorm (χ x - u) ≤ ρ := by
    intro ρ hρ x
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwt := htarget w (le_trans hw hρ)
      refine ⟨χ.map_target hwt, ?_⟩
      rw [χ.right_inv hwt]
      exact hw
    · rintro ⟨hx, hw⟩
      exact ⟨χ x, hw, χ.left_inv hx⟩
  have hBc : ∀ ρ, 0 < ρ → ρ ≤ R → IsClosed (B ρ) := by
    intro ρ hρ0 hρ
    have hc : IsCompact {w : Fin n → ℝ | euclideanNorm (w - u) ≤ ρ} := by
      have e : {w : Fin n → ℝ | euclideanNorm (w - u) ≤ ρ} =
          {w | radialWeight (ρ⁻¹ • (w - u)) ≤ 1} :=
        Set.ext fun w => (weight_le_one_iff hρ0 _).symm
      rw [e]
      exact isCompact_weightBall u hρ0
    exact (hc.image_of_continuousOn (χ.continuousOn_symm.mono fun w hw =>
      htarget w (le_trans hw hρ))).isClosed
  set s : ℝ → ℝ := fun ρ => R / (R - r') * ((max ρ r' - r') / max ρ r') with hs
  have hsc : Continuous s := continuous_const.mul
    (((continuous_id.max continuous_const).sub continuous_const).div
      (continuous_id.max continuous_const) fun ρ => (hr'0.trans_le (le_max_right _ _)).ne')
  have hs0 : ∀ ρ, ρ ≤ r' → s ρ = 0 := fun ρ h => by
    simp only [hs, max_eq_right h, sub_self, zero_div, mul_zero]
  have hsR : s R = 1 := by
    have h : R - r' ≠ 0 := (sub_pos.2 hr'R).ne'
    simp only [hs, max_eq_left hr'R.le]
    field_simp
  have hsm : ∀ ρ, 0 ≤ ρ → ρ ≤ R → 0 ≤ s ρ ∧ s ρ * ρ ≤ ρ := by
    intro ρ hρ0 hρ
    have hm : 0 < max ρ r' := hr'0.trans_le (le_max_right _ _)
    have h1 : 0 ≤ s ρ := mul_nonneg (div_nonneg hR0.le (sub_pos.2 hr'R).le)
      (div_nonneg (sub_nonneg.2 (le_max_right _ _)) hm.le)
    refine ⟨h1, mul_le_of_le_one_left hρ0 ?_⟩
    have h2 : max ρ r' ≤ R := max_le hρ hr'R.le
    simp only [hs]
    rw [div_mul_div_comm, div_le_one (mul_pos (sub_pos.2 hr'R) hm)]
    have h3 := mul_le_mul_of_nonneg_right h2 hr'0.le
    linear_combination h3
  set F : X → X := fun x => χ.symm (u + s (euclideanNorm (χ x - u)) • (χ x - u)) with hF
  have hFmem : ∀ x, euclideanNorm (χ x - u) ≤ R →
      euclideanNorm (u + s (euclideanNorm (χ x - u)) • (χ x - u) - u) ≤
        euclideanNorm (χ x - u) := by
    intro x hx
    have h := hsm _ (euclideanNorm_nonneg _) hx
    rw [add_sub_cancel_left, euclideanNorm_smul, abs_of_nonneg h.1]
    exact h.2
  classical
  set κ : X → X := fun x => if x ∈ χ.source ∧ euclideanNorm (χ x - u) < R then F x else x with hκ
  have hκB : ∀ x ∈ B R, κ x = F x := by
    intro x hx
    obtain ⟨h1, h2⟩ := (hBm R le_rfl x).1 hx
    rcases h2.lt_or_eq with h | h
    · exact ite_eq_left ⟨h1, h⟩
    · have e : F x = x := by
        simp only [hF, h, hsR, one_smul, add_sub_cancel]
        exact χ.left_inv h1
      rw [e]
      exact ite_eq_right fun c => c.2.ne h
  set O : Set X := χ.symm '' {w | euclideanNorm (w - u) < R} with hO
  have hOo : IsOpen O := χ.isOpen_image_symm_of_subset_target
    (isOpen_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const) fun w hw => htarget w (le_of_lt hw)
  have hOm : ∀ x, x ∈ O ↔ x ∈ χ.source ∧ euclideanNorm (χ x - u) < R := by
    intro x
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwt := htarget w (le_of_lt hw)
      refine ⟨χ.map_target hwt, ?_⟩
      rw [χ.right_inv hwt]
      exact hw
    · rintro ⟨hx, hw⟩
      exact ⟨χ x, hw, χ.left_inv hx⟩
  have hκc : Continuous κ := by
    have h1 : ContinuousOn κ (B R) := by
      have hχc : ContinuousOn (fun x => χ x - u) (B R) :=
        (χ.continuousOn.mono fun x hx => ((hBm R le_rfl x).1 hx).1).sub continuousOn_const
      have hin : ContinuousOn (fun x => u + s (euclideanNorm (χ x - u)) • (χ x - u)) (B R) :=
        continuousOn_const.add (((hsc.comp continuous_euclideanNorm).comp_continuousOn hχc).smul
          hχc)
      have h := χ.continuousOn_symm.comp hin fun x hx => by
        have h2 := ((hBm R le_rfl x).1 hx).2
        exact htarget _ ((hFmem x h2).trans h2)
      exact h.congr hκB
    have h2 : ContinuousOn κ Oᶜ := continuousOn_id.congr fun x hx =>
      ite_eq_right fun c => hx ((hOm x).2 c)
    have hu' : B R ∪ Oᶜ = univ := by
      refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ O
      · obtain ⟨a, b⟩ := (hOm x).1 hx
        exact Or.inl ((hBm R le_rfl x).2 ⟨a, b.le⟩)
      · exact Or.inr hx
    have h := h1.union_of_isClosed h2 (hBc R hR0 le_rfl) hOo.isClosed_compl
    rwa [hu', continuousOn_univ] at h
  have hκf : ∀ (f : C(X, Y)),
      (∀ x ∈ χ.source, euclideanNorm (χ x - u) ≤ R → f x = y) → ∀ x, f (κ x) = f x := by
    intro f hf x
    by_cases c : x ∈ χ.source ∧ euclideanNorm (χ x - u) < R
    · have e : κ x = F x := ite_eq_left c
      have hm := (hFmem x c.2.le).trans c.2.le
      have hwt := htarget _ hm
      rw [e, hf x c.1 c.2.le]
      refine hf _ (χ.map_target hwt) ?_
      change euclideanNorm (χ (χ.symm _) - u) ≤ R
      rw [χ.right_inv hwt]
      exact hm
    · have e : κ x = x := ite_eq_right c
      rw [e]
  have hcen : D.center ∈ χ.source := D.center_mem
  have hcenR : euclideanNorm (χ D.center - u) ≤ R := by
    rw [sub_self, euclideanNorm_eq_zero.2 rfl]
    exact hR0.le
  set ℓ : Path y y :=
    { toFun := fun t => H (t, D.center)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := (H.apply_zero _).trans (h₀ _ hcen hcenR)
      target' := (H.apply_one _).trans (h₁ _ hcen hcenR) } with hℓ
  obtain ⟨N⟩ := SimplyConnectedSpace.paths_homotopic ℓ (Path.refl y)
  have hN0 : ∀ t, N (0, t) = H (t, D.center) := fun t => N.apply_zero t
  have hN1 : ∀ t, N (1, t) = y := fun t => N.apply_one t
  have hNs : ∀ l, N (l, 0) = y := fun l => (N.eq_fst l (Or.inl rfl)).trans ℓ.source
  have hNt : ∀ l, N (l, 1) = y := fun l => (N.eq_fst l (Or.inr rfl)).trans ℓ.target
  set lam : X → I := fun x => projIcc 0 1 zero_le_one ((r' - euclideanNorm (χ x - u)) / (r' - r))
    with hlam
  set J : I × X → Y := fun q => if q.2 ∈ B r' then N (lam q.2, q.1) else H (q.1, κ q.2) with hJ
  set O' : Set X := χ.symm '' {w | euclideanNorm (w - u) < r'} with hO'
  have hO'o : IsOpen O' := χ.isOpen_image_symm_of_subset_target
    (isOpen_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const) fun w hw => htarget w ((le_of_lt hw).trans hr'R.le)
  have hJ1 : ContinuousOn J (univ ×ˢ B r') := by
    have hl : ContinuousOn lam (B r') := by
      refine continuous_projIcc.comp_continuousOn ((continuousOn_const.sub
        (continuous_euclideanNorm.comp_continuousOn
          ((χ.continuousOn.mono fun x hx => ((hBm r' hr'R.le x).1 hx).1).sub
            continuousOn_const))).div_const _)
    have h : ContinuousOn (fun q : I × X => N (lam q.2, q.1)) (univ ×ˢ B r') :=
      N.continuous.comp_continuousOn ((hl.comp continuousOn_snd fun q hq => hq.2).prodMk
        continuousOn_fst)
    exact h.congr fun q hq => ite_eq_left hq.2
  have hJ2 : ContinuousOn J (univ ×ˢ O'ᶜ) := by
    have h : Continuous fun q : I × X => H (q.1, κ q.2) :=
      H.continuous.comp (continuous_fst.prodMk (hκc.comp continuous_snd))
    refine h.continuousOn.congr fun q hq => ?_
    by_cases c : q.2 ∈ B r'
    · obtain ⟨a, b⟩ := (hBm r' hr'R.le _).1 c
      have e : euclideanNorm (χ q.2 - u) = r' := by
        refine le_antisymm b (le_of_not_gt fun d => hq.2 ?_)
        exact ⟨χ q.2, d, χ.left_inv a⟩
      have e1 : lam q.2 = 0 := by
        simp only [hlam, e, sub_self, zero_div]
        exact projIcc_left ..
      have e2 : κ q.2 = D.center := by
        have h1 : κ q.2 = F q.2 := ite_eq_left ⟨a, e.trans_lt hr'R⟩
        rw [h1]
        simp only [hF, e, hs0 r' le_rfl, zero_smul, add_zero]
        exact χ.left_inv hcen
      change J q = H (q.1, κ q.2)
      rw [show J q = N (lam q.2, q.1) from ite_eq_left c, e1, e2, hN0]
    · exact ite_eq_right c
  have hJc : Continuous J := by
    have hu' : univ ×ˢ B r' ∪ univ ×ˢ O'ᶜ = (univ : Set (I × X)) := by
      refine eq_univ_of_forall fun q => ?_
      by_cases hx : q.2 ∈ O'
      · obtain ⟨w, hw, e⟩ := hx
        exact Or.inl ⟨mem_univ _, w, le_of_lt (show euclideanNorm (w - u) < r' from hw), e⟩
      · exact Or.inr ⟨mem_univ _, hx⟩
    have h := hJ1.union_of_isClosed hJ2 (isClosed_univ.prod (hBc r' hr'0 hr'R.le))
      (isClosed_univ.prod hO'o.isClosed_compl)
    rwa [hu', continuousOn_univ] at h
  have hend : ∀ (t : I) (f : C(X, Y)),
      (∀ x ∈ χ.source, euclideanNorm (χ x - u) ≤ R → f x = y) → (∀ x, H (t, x) = f x) →
      (∀ l, N (l, t) = y) → ∀ x, J (t, x) = f x := by
    intro t f hf hH hNy x
    by_cases c : x ∈ B r'
    · obtain ⟨a, b⟩ := (hBm r' hr'R.le _).1 c
      rw [show J (t, x) = N (lam x, t) from ite_eq_left c, hNy, hf x a (b.trans hr'R.le)]
    · rw [show J (t, x) = H (t, κ x) from ite_eq_right c, hH, hκf f hf]
  refine ⟨⟨⟨J, hJc⟩, hend 0 f₀ h₀ H.apply_zero hNs, hend 1 f₁ h₁ H.apply_one hNt⟩,
    fun t x hx hxr => ?_⟩
  change J (t, x) = y
  have c : x ∈ B r' := (hBm r' hr'R.le x).2 ⟨hx, hxr.trans hrr'.le⟩
  have e : lam x = 1 := by
    have h : 1 ≤ (r' - euclideanNorm (χ x - u)) / (r' - r) := by
      rw [le_div_iff₀ (sub_pos.2 hrr')]
      linarith
    exact projIcc_of_right_le _ h
  rw [show J (t, x) = N (lam x, t) from ite_eq_left c, e, hN1]

theorem exists_basedMap_bump {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [T1Space Y]
    (f : C(Z, Y)) (β : C(Z, ℝ)) {y x : Y} (p : Path y x)
    (h : ∀ z, β z ≠ 0 → f z = y) :
    ∃ g : C(Z, Y), f.Homotopic g ∧ (∀ z, β z = 0 → g z = f z) ∧
      ∀ z, β z ≠ 0 → g z = p.extend (β z) := by
  classical
  set G : I × Z → Y := fun q => if β q.2 = 0 then f q.2 else p.extend (q.1 * β q.2) with hG
  have hGc : Continuous G := by
    have hb : Continuous fun q : I × Z => β q.2 := β.continuous.comp continuous_snd
    have h1 : Continuous fun q : I × Z => f q.2 := f.continuous.comp continuous_snd
    have h2 : Continuous fun q : I × Z => p.extend (q.1 * β q.2) :=
      p.continuous_extend.comp ((continuous_subtype_val.comp continuous_fst).mul hb)
    refine continuous_if (fun q hq => ?_) h1.continuousOn h2.continuousOn
    have h0 : β q.2 = 0 := (isClosed_eq hb continuous_const).frontier_subset hq
    have hf : f q.2 = y := by
      have hsub : closure {q : I × Z | ¬ β q.2 = 0} ⊆ {q | f q.2 = y} :=
        closure_minimal (fun q hq => h _ hq) (isClosed_singleton.preimage h1)
      exact hsub (by
        rw [frontier_eq_closure_inter_closure] at hq
        exact hq.2)
    rw [h0, mul_zero, hf, p.extend_zero]
  set g : C(Z, Y) := ⟨fun z => G (1, z), hGc.comp (continuous_const.prodMk continuous_id)⟩ with hg
  refine ⟨g, ⟨⟨⟨G, hGc⟩, fun z => ?_, fun z => rfl⟩⟩, fun z hz => ite_eq_left hz, fun z hz => ?_⟩
  · change G (0, z) = f z
    by_cases c : β z = 0
    · exact ite_eq_left c
    · rw [show G (0, z) = p.extend (((0 : I) : ℝ) * β z) from ite_eq_right c, h z c]
      rw [show ((0 : I) : ℝ) = 0 from rfl, zero_mul, p.extend_zero]
  · change G (1, z) = _
    rw [show G (1, z) = p.extend (((1 : I) : ℝ) * β z) from ite_eq_right hz,
      show ((1 : I) : ℝ) = 1 from rfl, one_mul]

section Halves

variable {Y : Type*} [TopologicalSpace Y] {x : Y} [NeZero n]

def loopClass (γ : GenLoop (Fin n) Y x) : HomotopyGroup (Fin n) Y x :=
  Quotient.mk _ γ

theorem loopClass_eq_mul_of_halves (γ γ₁ γ₂ : GenLoop (Fin n) Y x)
    (h0 : ∀ t : Fin n → I, (t 0 : ℝ) ≤ 1 / 2 → γ t = γ₂ t ∧ γ₁ t = x)
    (h1 : ∀ t : Fin n → I, 1 / 2 ≤ (t 0 : ℝ) → γ t = γ₁ t ∧ γ₂ t = x) :
    loopClass γ = loopClass γ₁ * loopClass γ₂ := by
  set lo : (Fin n → I) → (Fin n → I) := fun t =>
    update t 0 (projIcc 0 1 zero_le_one ((t 0 : ℝ) / 2)) with hlo
  set hi : (Fin n → I) → (Fin n → I) := fun t =>
    update t 0 (projIcc 0 1 zero_le_one ((1 + (t 0 : ℝ)) / 2)) with hhi
  have hz : Continuous fun t : Fin n → I => (t 0 : ℝ) :=
    continuous_subtype_val.comp (continuous_apply 0)
  have hloc : Continuous lo := continuous_id.update 0 (continuous_projIcc.comp (hz.div_const _))
  have hhic : Continuous hi :=
    continuous_id.update 0 (continuous_projIcc.comp ((continuous_const.add hz).div_const _))
  have vlo : ∀ t, ((lo t 0 : I) : ℝ) = (t 0 : ℝ) / 2 := fun t => by
    have h := (t 0).2
    simp only [hlo, update_self]
    rw [projIcc_of_mem zero_le_one ⟨by linarith [h.1], by linarith [h.2]⟩]
  have vhi : ∀ t, ((hi t 0 : I) : ℝ) = (1 + (t 0 : ℝ)) / 2 := fun t => by
    have h := (t 0).2
    simp only [hhi, update_self]
    rw [projIcc_of_mem zero_le_one ⟨by linarith [h.1], by linarith [h.2]⟩]
  have half : ∀ (δ : GenLoop (Fin n) Y x), (∀ t : Fin n → I, (t 0 : ℝ) = 1 / 2 → δ t = x) →
      ∃ L R : GenLoop (Fin n) Y x, (∀ t, L t = δ (lo t)) ∧ (∀ t, R t = δ (hi t)) ∧
        loopClass δ = loopClass R * loopClass L := by
    intro δ hδ
    have bl : ∀ t ∈ Cube.boundary (Fin n), δ (lo t) = x := by
      rintro t ⟨i, hti⟩
      by_cases c : i = 0
      · subst c
        rcases hti with e | e
        · refine δ.2 _ ⟨0, Or.inl (Subtype.ext ?_)⟩
          rw [vlo, e]
          norm_num
        · refine hδ _ ?_
          rw [vlo, e]
          norm_num
      · refine δ.2 _ ⟨i, ?_⟩
        change update t 0 _ i = 0 ∨ update t 0 _ i = 1
        rwa [update_of_ne c]
    have bh : ∀ t ∈ Cube.boundary (Fin n), δ (hi t) = x := by
      rintro t ⟨i, hti⟩
      by_cases c : i = 0
      · subst c
        rcases hti with e | e
        · refine hδ _ ?_
          rw [vhi, e]
          norm_num
        · refine δ.2 _ ⟨0, Or.inr (Subtype.ext ?_)⟩
          rw [vhi, e]
          norm_num
      · refine δ.2 _ ⟨i, ?_⟩
        change update t 0 _ i = 0 ∨ update t 0 _ i = 1
        rwa [update_of_ne c]
    set L : GenLoop (Fin n) Y x := ⟨δ.1.comp ⟨lo, hloc⟩, bl⟩ with hL
    set R : GenLoop (Fin n) Y x := ⟨δ.1.comp ⟨hi, hhic⟩, bh⟩ with hR
    refine ⟨L, R, fun _ => rfl, fun _ => rfl, ?_⟩
    have e : GenLoop.transAt 0 L R = δ := by
      refine GenLoop.ext _ _ fun t => ?_
      change (if (t 0 : ℝ) ≤ 1 / 2
        then δ (lo (update t 0 (projIcc 0 1 zero_le_one (2 * t 0))))
        else δ (hi (update t 0 (projIcc 0 1 zero_le_one (2 * t 0 - 1))))) = δ t
      have h := (t 0).2
      split_ifs with c
      · congr 1
        have v : ((projIcc (0 : ℝ) 1 zero_le_one (2 * t 0) : I) : ℝ) = 2 * t 0 := by
          rw [projIcc_of_mem zero_le_one ⟨by linarith [h.1], by linarith⟩]
        simp only [hlo, update_self, update_idem, v]
        rw [show 2 * (t 0 : ℝ) / 2 = t 0 by ring, projIcc_val, update_eq_self]
      · congr 1
        have v : ((projIcc (0 : ℝ) 1 zero_le_one (2 * t 0 - 1) : I) : ℝ) = 2 * t 0 - 1 := by
          rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [h.2]⟩]
        simp only [hhi, update_self, update_idem, v]
        rw [show (1 + (2 * (t 0 : ℝ) - 1)) / 2 = t 0 by ring, projIcc_val, update_eq_self]
    rw [← e]
    exact (HomotopyGroup.mul_spec (i := (0 : Fin n)) (p := R) (q := L)).symm
  have hmid : ∀ t : Fin n → I, (t 0 : ℝ) = 1 / 2 → γ₁ t = x ∧ γ₂ t = x := fun t ht =>
    ⟨(h0 t ht.le).2, (h1 t ht.ge).2⟩
  obtain ⟨L, R, hL, hR, e⟩ := half γ fun t ht => (h0 t ht.le).1.trans (hmid t ht).2
  obtain ⟨L₁, R₁, hL₁, hR₁, e₁⟩ := half γ₁ fun t ht => (hmid t ht).1
  obtain ⟨L₂, R₂, hL₂, hR₂, e₂⟩ := half γ₂ fun t ht => (hmid t ht).2
  have lo_le : ∀ t, ((lo t 0 : I) : ℝ) ≤ 1 / 2 := fun t => by
    rw [vlo]
    linarith [(t 0).2.2]
  have le_hi : ∀ t, 1 / 2 ≤ ((hi t 0 : I) : ℝ) := fun t => by
    rw [vhi]
    linarith [(t 0).2.1]
  have c1 : L₁ = GenLoop.const := GenLoop.ext _ _ fun t => (hL₁ t).trans (h0 _ (lo_le t)).2
  have c2 : R₂ = GenLoop.const := GenLoop.ext _ _ fun t => (hR₂ t).trans (h1 _ (le_hi t)).2
  have eL : L = L₂ := GenLoop.ext _ _ fun t =>
    (hL t).trans ((h0 _ (lo_le t)).1.trans (hL₂ t).symm)
  have eR : R = R₁ := GenLoop.ext _ _ fun t =>
    (hR t).trans ((h1 _ (le_hi t)).1.trans (hR₁ t).symm)
  have one : loopClass (GenLoop.const : GenLoop (Fin n) Y x) = 1 :=
    HomotopyGroup.one_def.symm
  rw [e, e₁, e₂, c1, c2, eL, eR, one, mul_one, one_mul]

omit [NeZero n] in
theorem cubeCollapse_half (c : Fin n → I) (i : Fin n) (w : Fin n → ℝ)
    (h : cubeCollapse n c = (w : Target n)) :
    ((c i : ℝ) ≤ 1 / 2 → w i ≤ 0) ∧ (1 / 2 ≤ (c i : ℝ) → 0 ≤ w i) := by
  rcases mem_range_cubeEmbedding_or_mem_boundary c with ⟨z, rfl⟩ | hc
  · rw [cubeCollapse_cubeEmbedding] at h
    obtain rfl := OnePoint.coe_injective h
    have e : unitInterval.sigmoid 0 = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext (by
      change Real.sigmoid 0 = 1 / 2
      rw [Real.sigmoid_zero]
      norm_num)
    have hm : StrictMono unitInterval.sigmoid := fun a b h => Real.sigmoid_strictMono h
    constructor
    · intro hle
      refine hm.le_iff_le.1 ?_
      rw [e]
      exact hle
    · intro hle
      refine hm.le_iff_le.1 ?_
      rw [e]
      exact hle
  · rw [cubeCollapse_boundary hc] at h
    exact absurd h.symm (OnePoint.coe_ne_infty _)

end Halves

namespace SumCobordism

variable {M₁ M₂ M : OrientedHomotopySphere.{u} n} {S : ConnectedSum M₁ M₂ M}
  (C : SumCobordism S)

theorem continuous_top : Continuous C.top := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hc : y ∈ range S.old₁ ∪ range S.old₂ := by
    rw [S.covers]
    exact mem_univ y
  rcases hc with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact (end_properties (d := S.disc₁) C.side₁_isSmoothOpenEmbedding (f := C.top)
      S.old₁_isSmoothOpenEmbedding 1 (Or.inr rfl) end₁ (fun _ => rfl) C.top_old₁ a).1.continuousAt
  · exact (end_properties (d := S.disc₂) C.side₂_isSmoothOpenEmbedding (f := C.top)
      S.old₂_isSmoothOpenEmbedding 1 (Or.inr rfl) end₂ (fun _ => rfl) C.top_old₂ b).1.continuousAt

def topMap : C(M.space, C.total) := ⟨C.top, C.continuous_top⟩

def bottomMap₁ : C(M₁.space, C.total) :=
  ⟨C.bottom₁, C.side₁_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
    ((continuous_id.prodMk continuous_const : Continuous fun x : M₁.space => (x, (0 : I)))
      |>.subtype_mk fun x => ne_center_of_zero S.disc₁ x)⟩

def bottomMap₂ : C(M₂.space, C.total) :=
  ⟨C.bottom₂, C.side₂_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
    ((continuous_id.prodMk continuous_const : Continuous fun x : M₂.space => (x, (0 : I)))
      |>.subtype_mk fun x => ne_center_of_zero S.disc₂ x)⟩

end SumCobordism

section DiscData

variable {N : OrientedHomotopySphere.{u} n}

structure DiscData (N : OrientedHomotopySphere.{u} n) (disc : openUnitBall n → N.space) where
  map : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) N.space
  source_eq : map.source = ball 0 1
  apply_eq : ∀ z (hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1), map z = disc ⟨z, hz⟩
  smooth : SmoothPair 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin n → ℝ) map
  turn : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)
  norm_turn : ∀ z, ‖turn z‖ = ‖z‖
  positive : IsPositiveChart N (discChart (turn.toHomeomorph.transOpenPartialHomeomorph map))

theorem nonempty_discData [NeZero n] (disc : openUnitBall n → N.space)
    (h : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) disc) : Nonempty (DiscData N disc) := by
  have : Nonempty (openUnitBall n) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  obtain ⟨e, hs, hsrc, hv⟩ := exists_smoothPair_of_opens (openUnitBall n) disc h
  have hsrc' : e.source = ball 0 1 := hsrc
  obtain ⟨ρ, hρ, hp⟩ := exists_reflected_disc e hsrc'
  exact ⟨⟨e, hsrc', fun z hz => hv z hz, hs, ρ, hρ, hp⟩⟩

namespace DiscData

variable {disc : openUnitBall n → N.space} (D : DiscData N disc)

def chart : OpenPartialHomeomorph N.space (Fin n → ℝ) :=
  discChart (D.turn.toHomeomorph.transOpenPartialHomeomorph D.map)

theorem chart_apply {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ D.map.source) :
    D.chart (D.map z) = WithLp.ofLp (D.turn.symm z) := by
  change WithLp.ofLp (D.turn.symm (D.map.symm (D.map z))) = _
  rw [D.map.left_inv hz]

theorem norm_turn_symm (z : EuclideanSpace ℝ (Fin n)) : ‖D.turn.symm z‖ = ‖z‖ := by
  rw [← D.norm_turn (D.turn.symm z), D.turn.apply_symm_apply]

theorem mem_source {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ < 1) : z ∈ D.map.source := by
  rw [D.source_eq, mem_ball_zero_iff]
  exact hz

theorem mem_chart_target {w : Fin n → ℝ} (hw : euclideanNorm w < 1) : w ∈ D.chart.target := by
  change D.turn (WithLp.toLp 2 w) ∈ D.map.source
  refine D.mem_source ?_
  rw [D.norm_turn]
  exact hw

theorem smoothPair_chart :
    SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) D.chart := by
  refine smoothPair_discChart ⟨?_, ?_⟩
  · exact D.smooth.toFun.comp D.turn.contDiff.contMDiff.contMDiffOn fun _ h => h
  · exact D.turn.symm.contDiff.contMDiff.comp_contMDiffOn D.smooth.invFun

theorem mem_atlas : D.chart ∈ IsManifold.maximalAtlas (closedModel n) ∞ N.space :=
  D.chart.mem_maximalAtlas_of_contMDiffOn D.smoothPair_chart.toFun D.smoothPair_chart.invFun

def positiveDisc (z : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) (h : ‖z‖ + r < 1) :
    PositiveDisc N :=
  have hz : z ∈ D.map.source := D.mem_source (by linarith)
  ⟨⟨D.chart, D.map z, r, hr, D.map.map_source hz, fun w hw => by
    refine D.mem_chart_target ?_
    have h1 := (weight_le_one_iff hr _).1 hw
    rw [D.chart_apply hz] at h1
    have h2 := euclideanNorm_add_le (w - WithLp.ofLp (D.turn.symm z))
      (WithLp.ofLp (D.turn.symm z))
    rw [sub_add_cancel] at h2
    have h3 : euclideanNorm (WithLp.ofLp (D.turn.symm z)) = ‖z‖ := D.norm_turn_symm z
    linarith⟩, D.mem_atlas, D.positive⟩

end DiscData

structure PushData {M' M : OrientedHomotopySphere.{u} n} {p : M'.space}
    (old : puncture M' p → M.space) where
  map : OpenPartialHomeomorph M'.space M.space
  source_eq : map.source = {p}ᶜ
  apply_eq : ∀ a : puncture M' p, map a.1 = old a
  smooth : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) map
  embedding : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old
  orientation : ∀ x, PreservesOrientationAt M' M _ old embedding.isOpenEmbedding x

theorem nonempty_pushData {M' M : OrientedHomotopySphere.{u} n} {p : M'.space}
    (old : puncture M' p → M.space)
    (h : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old) [Nonempty (puncture M' p)]
    (hor : ∀ x, PreservesOrientationAt M' M _ old h.isOpenEmbedding x) :
    Nonempty (PushData old) := by
  obtain ⟨e, hs, hsrc, hv⟩ := exists_smoothPair_of_opens (puncture M' p) old h
  exact ⟨⟨e, hsrc, fun a => hv a.1 a.2, hs, h, hor⟩⟩

namespace PositiveDisc

variable {M' M : OrientedHomotopySphere.{u} n} {p : M'.space} {old : puncture M' p → M.space}
  (P : PushData old) (D : PositiveDisc M')
  (h : ∀ w, radialWeight (D.radius⁻¹ • (w - D.chart D.center)) ≤ 1 → D.chart.symm w ≠ p)

def pushChart : OpenPartialHomeomorph M.space (Fin n → ℝ) :=
  P.map.symm.trans (D.chart.restrOpen {p}ᶜ isOpen_compl_singleton)

omit h in
theorem pushChart_apply (a : puncture M' p) : pushChart P D (old a) = D.chart a.1 := by
  change D.chart (P.map.symm (old a)) = _
  rw [← P.apply_eq, P.map.left_inv (by rw [P.source_eq]; exact a.2)]

omit h in
theorem mem_pushChart_source (a : puncture M' p) :
    old a ∈ (pushChart P D).source ↔ a.1 ∈ D.chart.source := by
  have hs : a.1 ∈ P.map.source := by
    rw [P.source_eq]
    exact a.2
  have e : P.map.symm (old a) = a.1 := by
    rw [← P.apply_eq, P.map.left_inv hs]
  change old a ∈ P.map.target ∧ P.map.symm (old a) ∈ D.chart.source ∩ {p}ᶜ ↔ _
  rw [e, ← P.apply_eq]
  exact ⟨fun h => h.2.1, fun h => ⟨P.map.map_source hs, h, a.2⟩⟩

omit h in
theorem exists_of_mem_pushChart_source {y : M.space} (hy : y ∈ (pushChart P D).source) :
    ∃ a : puncture M' p, old a = y ∧ a.1 ∈ D.chart.source ∧
      pushChart P D y = D.chart a.1 := by
  have h1 : P.map.symm y ∈ P.map.source := P.map.map_target hy.1
  rw [P.source_eq] at h1
  have e : old ⟨P.map.symm y, h1⟩ = y := by
    rw [← P.apply_eq]
    exact P.map.right_inv hy.1
  exact ⟨⟨_, h1⟩, e, hy.2.1, rfl⟩

def push : PositiveDisc M where
  chart := pushChart P D
  center := old ⟨D.center, by
    have h0 := h (D.chart D.center) (by
      rw [sub_self, smul_zero]
      simp [radialWeight])
    rwa [D.chart.left_inv D.center_mem] at h0⟩
  radius := D.radius
  radius_pos := D.radius_pos
  center_mem := (mem_pushChart_source P D _).2 D.center_mem
  subset := fun w hw => by
    rw [pushChart_apply] at hw
    have hwt : w ∈ D.chart.target := D.subset hw
    have hne := h w hw
    have hs : D.chart.symm w ∈ P.map.source := by
      rw [P.source_eq]
      exact hne
    exact ⟨⟨hwt, hne⟩, hs⟩
  mem_atlas := by
    have h1 : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
        (D.chart.restrOpen {p}ᶜ isOpen_compl_singleton) :=
      ⟨D.smoothPair.toFun.mono fun _ h => h.1, D.smoothPair.invFun.mono fun _ h => h.1⟩
    have h2 := P.smooth.symm.trans h1
    exact (pushChart P D).mem_maximalAtlas_of_contMDiffOn h2.toFun h2.invFun
  positive := by
    have h1 : IsPositiveChart M' (D.chart.restrOpen {p}ᶜ isOpen_compl_singleton) :=
      isPositiveChart_of_eventually_eq D.positive (fun _ h => h.1) fun _ => rfl
    have h2 := isPositiveChart_of_preservesOrientation M' M P.map (puncture M' p)
      (by rw [P.source_eq]; rfl) old (fun a => (P.apply_eq a).symm) P.embedding.isOpenEmbedding
      P.orientation _ (by
        rw [P.source_eq]
        exact fun _ h => h.2) h1
    exact h2

theorem push_collapse (a : puncture M' p) : (push P D h).collapse (old a) = D.collapse a.1 := by
  by_cases c : a.1 ∈ D.chart.source
  · have c' : old a ∈ (push P D h).chart.source := (mem_pushChart_source P D a).2 c
    rw [(push P D h).toDisc.collapse_of_mem c', D.toDisc.collapse_of_mem c]
    change Framed.radial (D.radius⁻¹ • (pushChart P D (old a) - pushChart P D (old ⟨D.center, _⟩))) = _
    rw [pushChart_apply, pushChart_apply]
    rfl
  · have c' : old a ∉ (push P D h).chart.source := fun d => c ((mem_pushChart_source P D a).1 d)
    rw [(push P D h).toDisc.collapse_of_notMem fun d => c' d.1,
      D.toDisc.collapse_of_notMem fun d => c d.1]

end PositiveDisc

end DiscData

end Novikov.HomotopySphere
