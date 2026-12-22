module

public import Novikov.WallSurgery.Tori.Signature.ClosureData
public import Mathlib.Topology.LocalAtTarget

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff NNReal

namespace Novikov.WallSurgery.Tori

open Novikov.HomotopySphere
open SmoothCobordism (closedModel)
open Novikov.LefschetzDuality

namespace SeamData

variable {N : ℕ} {M Y : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (N + 1)) M]
  [IsManifold (manifoldModel (N + 1)) ∞ M] [TopologicalSpace Y] (D : SeamData N M Y)

theorem isOpenEmbedding_of_diffeo {E H E' H' X Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Z] [ChartedSpace H' Z] {f : X → Z}
    (h : ∀ x, IsLocalDiffeomorphAt I J ∞ f x) (hf : Injective f) : IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun x =>
    (h x).contMDiffAt.continuousAt) hf fun O hO => ?_
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  have d := h x
  have c := d.contMDiffAt_localInverse.continuousAt
  have e : d.localInverse (f x) = x := d.localInverse_left_inv d.localInverse_mem_target
  have m : ∀ᶠ w in 𝓝 (f x), d.localInverse w ∈ O :=
    c.preimage_mem_nhds (by rw [e]; exact hO.mem_nhds hx)
  filter_upwards [m, d.localInverse_eventuallyEq_right] with w hw hw'
  exact ⟨_, hw, hw'⟩

theorem pt_fold (a : D.S) (w : Fin D.j → ℝ) {θ : ℝ} (hθ : |θ| < D.ε) :
    D.pt (D.Θ a (w, θ)) = D.pt (D.Θ a (w, -θ)) := by
  rcases le_total θ 0 with h | h
  · obtain ⟨q, hl, hu⟩ := D.fold a w θ hθ h
    rw [← hl, ← hu, D.pt_upper]
  · obtain ⟨q, hl, hu⟩ := D.fold a w (-θ) (by rwa [abs_neg]) (neg_nonpos.2 h)
    rw [neg_neg] at hu
    rw [← hl, ← hu, D.pt_upper]

theorem isOpenEmbedding_interiorChart (c : InteriorChart N M) :
    IsOpenEmbedding (D.interiorChart c) := by
  have hφ : IsOpenEmbedding c.χ := isOpenEmbedding_of_diffeo c.diffeo c.inj
  obtain ⟨χ', hχ', e⟩ := exists_isOpenEmbedding_fold (π := glueMk D.lower D.upper) (g := id)
    isQuotientMap_quot_mk IsQuotientMap.id hφ fun v p => by
      change D.pt p = D.pt (c.χ v) ↔ _
      rw [D.pt_eq_of_interior (c.interior v)]
      exact ⟨fun h => ⟨v, rfl, h⟩, fun ⟨v', hv, h⟩ => by rw [h]; exact congrArg c.χ hv⟩
  have h : D.interiorChart c = χ' := funext fun v => (e v).symm
  rw [h]
  exact hχ'

theorem isOpenEmbedding_side (χ : (Fin N → ℝ) → (manifoldModel (N + 1)).boundary M)
    (hd : ∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, Fin N → ℝ) (closedModel N) ∞ χ v) (hi : Injective χ) :
    IsOpenEmbedding fun x : (Fin N → ℝ) × ℝ≥0 => D.κ (χ x.1, timeLine (flatten D.ε x.2)) := by
  have ft : ∀ s : ℝ≥0, (timeLine (flatten D.ε s)).1 0 = flatten D.ε s := fun s =>
    max_eq_left (flatten_nonneg D.εpos.le s.2)
  have flt : ∀ s : ℝ≥0, flatten D.ε s < D.ε := fun s =>
    lt_of_abs_lt (abs_flatten_lt D.εpos _)
  have hT : IsOpenEmbedding fun s : ℝ≥0 => timeLine (flatten D.ε s) := by
    refine .of_continuous_injective_isOpenMap
      (continuous_timeLine.comp ((contDiff_flatten D.ε).continuous.comp NNReal.continuous_coe))
      (fun a b h => ?_) fun O hO => ?_
    · have c := congrArg (fun t : EuclideanHalfSpace 1 => unflatten D.ε (t.1 0)) h
      simp only [ft, unflatten_flatten D.εpos] at c
      exact NNReal.coe_injective c
    have sc : Continuous fun t : EuclideanHalfSpace 1 => t.1 0 :=
      contMDiff_halfLineCoordinate.continuous
    set U : Set (EuclideanHalfSpace 1) := {t | t.1 0 < D.ε} with hU
    have Uo : IsOpen U := isOpen_lt sc continuous_const
    have c : ContinuousOn (fun t : EuclideanHalfSpace 1 => Real.toNNReal (unflatten D.ε (t.1 0)))
        U := by
      intro t ht
      have a : |t.1 0| < D.ε := by
        rw [abs_of_nonneg (show 0 ≤ t.1 0 from t.2)]
        exact ht
      have c₁ : ContinuousAt (fun t : EuclideanHalfSpace 1 => unflatten D.ε (t.1 0)) t :=
        ContinuousAt.comp (g := unflatten D.ε) (f := fun t : EuclideanHalfSpace 1 => t.1 0)
          (contDiffAt_unflatten a).continuousAt sc.continuousAt
      exact (continuous_real_toNNReal.continuousAt.comp c₁).continuousWithinAt
    have e : (fun s : ℝ≥0 => timeLine (flatten D.ε s)) '' O =
        U ∩ (fun t : EuclideanHalfSpace 1 => Real.toNNReal (unflatten D.ε (t.1 0))) ⁻¹' O := by
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨show (timeLine (flatten D.ε s)).1 0 < D.ε by rw [ft]; exact flt s, ?_⟩
        rw [mem_preimage, ft, unflatten_flatten D.εpos, Real.toNNReal_coe]
        exact hs
      · rintro ⟨ht, h⟩
        have a : |t.1 0| < D.ε := by
          rw [abs_of_nonneg (show 0 ≤ t.1 0 from t.2)]
          exact ht
        have n : 0 ≤ unflatten D.ε (t.1 0) := div_nonneg t.2 (Real.sqrt_nonneg _)
        refine ⟨_, h, ?_⟩
        change timeLine (flatten D.ε (Real.toNNReal (unflatten D.ε (t.1 0)))) = t
        rw [Real.coe_toNNReal _ n, flatten_unflatten D.εpos a, timeLine_coordinate_self]
    rw [e]
    exact c.isOpen_inter_preimage Uo hO
  have hχ : IsOpenEmbedding χ := isOpenEmbedding_of_diffeo hd hi
  have hP := hχ.prodMap hT
  have small : ∀ x : (Fin N → ℝ) × ℝ≥0, (Prod.map χ (fun s : ℝ≥0 => timeLine (flatten D.ε s))
      x).2.1 0 < D.ε := fun x => by
    change (timeLine (flatten D.ε x.2)).1 0 < D.ε
    rw [ft]
    exact flt x.2
  refine .of_continuous_injective_isOpenMap ?_ (fun x y h => ?_) fun O hO => ?_
  · refine continuous_iff_continuousAt.2 fun x => ?_
    exact (D.κdiffeo _ (small x)).contMDiffAt.continuousAt.comp hP.continuous.continuousAt
  · exact hP.injective (D.κinj (small x) (small y) h)
  have e : (fun x : (Fin N → ℝ) × ℝ≥0 => D.κ (χ x.1, timeLine (flatten D.ε x.2))) '' O =
      D.κ '' (Prod.map χ (fun s : ℝ≥0 => timeLine (flatten D.ε s)) '' O) := by
    rw [image_image]
    rfl
  rw [e]
  refine D.κ_isOpenMap (hP.isOpenMap O hO) ?_
  rintro _ ⟨x, -, rfl⟩
  exact small x

theorem isOpenEmbedding_faceMap (c : FaceChart D) :
    IsOpenEmbedding (D.faceMap c ∘ D.faceEquiv) ∧ IsOpenEmbedding (D.faceMap c) := by
  have main : IsOpenEmbedding (D.faceMap c) := by
    set φl : (Fin N → ℝ) × ℝ≥0 → M := fun x => D.κ (c.χl x.1, timeLine (flatten D.ε x.2)) with hφl
    set φu : (Fin N → ℝ) × ℝ≥0 → M := fun x => D.κ (c.χu x.1, timeLine (flatten D.ε x.2)) with hφu
    have ft : ∀ s : ℝ≥0, (timeLine (flatten D.ε s)).1 0 = flatten D.ε s := fun s =>
      max_eq_left (flatten_nonneg D.εpos.le s.2)
    have small : ∀ s : ℝ≥0, (timeLine (flatten D.ε s)).1 0 < D.ε := fun s => by
      rw [ft]
      exact lt_of_abs_lt (abs_flatten_lt D.εpos _)
    have zl : ∀ v, φl (v, 0) = D.lower (c.η v) := fun v => by
      rw [c.lower_η]
      change D.κ (_, timeLine (flatten D.ε ((0 : ℝ≥0) : ℝ))) = _
      rw [NNReal.coe_zero, (flatten_eq_zero_iff D.εpos).2 rfl, D.κ_timeLine_zero]
    have zu : ∀ v, φu (v, 0) = D.upper (c.η v) := fun v => by
      rw [c.upper_η]
      change D.κ (_, timeLine (flatten D.ε ((0 : ℝ≥0) : ℝ))) = _
      rw [NNReal.coe_zero, (flatten_eq_zero_iff D.εpos).2 rfl, D.κ_timeLine_zero]
    have pos : ∀ (x : (manifoldModel (N + 1)).boundary M) (s : ℝ≥0), s ≠ 0 →
        D.κ (x, timeLine (flatten D.ε s)) ∉ (manifoldModel (N + 1)).boundary M := by
      intro x s hs
      have p : 0 < flatten D.ε s := lt_of_le_of_ne (flatten_nonneg D.εpos.le s.2) fun h =>
        hs (NNReal.coe_eq_zero.1 ((flatten_eq_zero_iff D.εpos).1 h.symm))
      exact D.κ_timeLine_notMem x p (lt_of_abs_lt (abs_flatten_lt D.εpos _))
    have hφ : IsOpenEmbedding (Sum.elim φl φu) := by
      have h₁ := D.isOpenEmbedding_side c.χl c.diffeol c.injl
      have h₂ := D.isOpenEmbedding_side c.χu c.diffeou c.inju
      refine h₁.sumElim h₂ (h₁.injective.sumElim h₂.injective fun x x' e => ?_)
      have k := D.κinj (x₁ := (c.χl x.1, timeLine (flatten D.ε x.2)))
        (x₂ := (c.χu x'.1, timeLine (flatten D.ε x'.2))) (small x.2) (small x'.2) e
      have l : D.lower (c.η x.1) = D.upper (c.η x'.1) := by
        rw [c.lower_η, c.upper_η]
        exact congrArg Subtype.val (Prod.ext_iff.1 k).1
      obtain ⟨q, hq⟩ := (D.gluing.eq_iff _ _).1 l
      exact c.notMem _ hq
    set g : (Fin N → ℝ) × ℝ≥0 ⊕ (Fin N → ℝ) × ℝ≥0 → (Fin N → ℝ) × ℝ :=
      Sum.elim (fun x => (x.1, -(x.2 : ℝ))) (fun x => (x.1, (x.2 : ℝ))) with hgdef
    have hg : IsQuotientMap g := by
      have h₁ : IsClosedEmbedding fun x : (Fin N → ℝ) × ℝ≥0 => (x.1, (x.2 : ℝ)) :=
        IsClosedEmbedding.id.prodMap NNReal.isClosedEmbedding_coe
      have h₂ : IsClosedEmbedding fun x : (Fin N → ℝ) × ℝ≥0 => (x.1, -(x.2 : ℝ)) :=
        ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)).isClosedEmbedding.comp h₁
      refine (h₂.isClosedMap.sumElim h₁.isClosedMap).isQuotientMap
        (h₂.continuous.sumElim h₁.continuous) fun x => ?_
      rcases le_total x.2 0 with hx | hx
      · refine ⟨Sum.inl (x.1, ⟨-x.2, neg_nonneg.2 hx⟩), ?_⟩
        exact Prod.ext rfl (neg_neg _)
      · exact ⟨Sum.inr (x.1, ⟨x.2, hx⟩), rfl⟩
    have key : ∀ e p, D.pt p = D.pt (Sum.elim φl φu e) ↔
        ∃ e', g e' = g e ∧ p = Sum.elim φl φu e' := by
      intro e p
      by_cases hz : Sum.elim Prod.snd Prod.snd e = (0 : ℝ≥0)
      · obtain ⟨v, hv⟩ : ∃ v, e = Sum.inl (v, 0) ∨ e = Sum.inr (v, 0) := by
          rcases e with ⟨v, s⟩ | ⟨v, s⟩
          · exact ⟨v, Or.inl (by rw [show s = 0 from hz])⟩
          · exact ⟨v, Or.inr (by rw [show s = 0 from hz])⟩
        have hge : g e = (v, 0) := by
          rcases hv with rfl | rfl <;> simp [g]
        have hfib : ∀ e', g e' = (v, 0) ↔ e' = Sum.inl (v, 0) ∨ e' = Sum.inr (v, 0) := by
          rintro (⟨w, s⟩ | ⟨w, s⟩) <;> simp [g]
        have he : Sum.elim φl φu e = D.lower (c.η v) ∨ Sum.elim φl φu e = D.upper (c.η v) := by
          rcases hv with rfl | rfl
          exacts [Or.inl (zl v), Or.inr (zu v)]
        have h : D.pt p = D.pt (Sum.elim φl φu e) ↔ p = D.lower (c.η v) ∨ p = D.upper (c.η v) := by
          unfold pt
          rw [eq_comm, D.gluing.glueMk_eq_iff, D.gluing.rel_pair he]
        rw [h, hge]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨_, (hfib _).2 (Or.inl rfl), (zl v).symm⟩
          · exact ⟨_, (hfib _).2 (Or.inr rfl), (zu v).symm⟩
        · rintro ⟨e', he', rfl⟩
          rcases (hfib e').1 he' with rfl | rfl
          exacts [Or.inl (zl v), Or.inr (zu v)]
      · have hn : Sum.elim φl φu e ∉ (manifoldModel (N + 1)).boundary M := by
          rcases e with x | x
          exacts [pos _ x.2 hz, pos _ x.2 hz]
        have hfib : ∀ e', g e' = g e ↔ e' = e := by
          intro e'
          refine ⟨fun he => ?_, fun he => he ▸ rfl⟩
          have hs : (0 : ℝ) < (Sum.elim Prod.snd Prod.snd e : ℝ≥0) := by
            exact_mod_cast pos_iff_ne_zero.2 hz
          rcases e with ⟨v, s⟩ | ⟨v, s⟩ <;> rcases e' with ⟨w, t⟩ | ⟨w, t⟩ <;>
            simp only [g, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at he hs <;>
            obtain ⟨rfl, he⟩ := he
          · rw [NNReal.coe_inj.1 (neg_inj.1 he)]
          · exact absurd he fun h => by linarith [NNReal.coe_nonneg t]
          · exact absurd he fun h => by linarith [NNReal.coe_nonneg t]
          · rw [NNReal.coe_inj.1 he]
        rw [D.pt_eq_of_interior hn]
        exact ⟨fun h => ⟨e, rfl, h⟩, fun ⟨e', he, h⟩ => by rw [h, (hfib e').1 he]⟩
    obtain ⟨χ', hχ', e⟩ := exists_isOpenEmbedding_fold (π := glueMk D.lower D.upper)
      isQuotientMap_quot_mk hg hφ key
    have h : D.faceMap c = χ' := by
      funext y
      obtain ⟨x, rfl⟩ := hg.surjective y
      rw [e]
      rcases x with ⟨v, s⟩ | ⟨v, s⟩
      · change D.faceMap c (v, -(s : ℝ)) = D.pt (φl (v, s))
        rcases eq_or_ne s 0 with rfl | hs
        · rw [zl]
          change D.pt (D.κ (if 0 ≤ -((0 : ℝ≥0) : ℝ) then c.χu v else c.χl v,
            timeLine (flatten D.ε |-((0 : ℝ≥0) : ℝ)|))) = _
          rw [NNReal.coe_zero, neg_zero, ite_eq_left le_rfl, abs_zero,
            (flatten_eq_zero_iff D.εpos).2 rfl, D.κ_timeLine_zero, ← c.upper_η, D.pt_upper]
        · have n : ¬0 ≤ -(s : ℝ) := by
            rw [neg_nonneg, not_le]
            exact_mod_cast pos_iff_ne_zero.2 hs
          change D.pt (D.κ (if 0 ≤ -(s : ℝ) then c.χu v else c.χl v,
            timeLine (flatten D.ε |-(s : ℝ)|))) = _
          rw [ite_eq_right n, abs_neg, NNReal.abs_eq]
      · change D.pt (D.κ (if 0 ≤ (s : ℝ) then c.χu v else c.χl v,
          timeLine (flatten D.ε |(s : ℝ)|))) = D.pt (φu (v, s))
        rw [ite_eq_left (NNReal.coe_nonneg s), NNReal.abs_eq]
    rw [h]
    exact hχ'
  exact ⟨main.comp D.faceEquiv.toHomeomorph.isOpenEmbedding, main⟩

theorem isOpenEmbedding_seamMap (a : D.S) : IsOpenEmbedding (D.seamMap a) := by
  set ρ : ℝ := D.ε ^ 2 with hρ
  have ρpos : 0 < ρ := pow_pos D.εpos 2
  set U : Set ((Fin D.j → ℝ) × ℂ) := {p | ‖p.2‖ < ρ} with hU
  have Uo : IsOpen U := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  set F : (Fin D.j → ℝ) × ℝ × ℝ≥0 → (Fin D.j → ℝ) × ℂ := Prod.map id seamSquare with hF
  have Fp : IsProperMap F := IsProperMap.prodMap isProperMap_id isProperMap_seamSquare
  set E : Set ((Fin D.j → ℝ) × ℝ × ℝ≥0) := F ⁻¹' U with hE
  have Eo : IsOpen E := Uo.preimage Fp.continuous
  have Eb : ∀ x ∈ E, |x.2.1| < D.ε ∧ (x.2.2 : ℝ) < D.ε := by
    intro x hx
    have n : ‖(⟨x.2.1, x.2.2⟩ : ℂ) ^ 2‖ < D.ε ^ 2 := hx
    have h := abs_re_lt D.εpos n
    exact ⟨h.1, h.2⟩
  have st : ∀ s : ℝ≥0, (timeLine s).1 0 = s := fun s => max_eq_left s.2
  have hT : IsOpenEmbedding fun s : ℝ≥0 => timeLine s := by
    refine (show ℝ≥0 ≃ₜ EuclideanHalfSpace 1 from
      { toFun := fun s => timeLine s
        invFun := fun t => ⟨t.1 0, t.2⟩
        left_inv := fun s => NNReal.eq (st s)
        right_inv := fun t => timeLine_coordinate_self t
        continuous_toFun := continuous_timeLine.comp NNReal.continuous_coe
        continuous_invFun := contMDiff_halfLineCoordinate.continuous.subtype_mk _ }).isOpenEmbedding
  set φ : E → M := fun x => D.κ (D.Θ a (x.1.1, x.1.2.1), timeLine x.1.2.2) with hφdef
  have Θo : IsOpenEmbedding fun x : {y : (Fin D.j → ℝ) × ℝ // |y.2| < D.ε} => D.Θ a x.1 := by
    have o : IsOpen {y : (Fin D.j → ℝ) × ℝ | |y.2| < D.ε} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun x =>
      (D.Θdiffeo a x.1 x.2).contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt)
      (fun x y h => Subtype.ext (D.Θinj a x.2 y.2 h)) fun O hO => ?_
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have d := D.Θdiffeo a x.1 x.2
    have c := d.contMDiffAt_localInverse.continuousAt
    have e : d.localInverse (D.Θ a x.1) = x.1 := d.localInverse_left_inv d.localInverse_mem_target
    have O' : IsOpen (Subtype.val '' O) := o.isOpenEmbedding_subtypeVal.isOpenMap O hO
    have m : ∀ᶠ w in 𝓝 (D.Θ a x.1), d.localInverse w ∈ Subtype.val '' O :=
      c.preimage_mem_nhds (by rw [e]; exact O'.mem_nhds (mem_image_of_mem _ hx))
    filter_upwards [m, d.localInverse_eventuallyEq_right] with w ⟨y, hy, hyw⟩ hw
    refine ⟨y, hy, ?_⟩
    change D.Θ a y.1 = w
    rw [hyw]
    exact hw
  have hφ : IsOpenEmbedding φ := by
    have P : IsOpenEmbedding fun x : E => (D.Θ a (x.1.1, x.1.2.1), timeLine x.1.2.2) := by
      set ι : E → {y : (Fin D.j → ℝ) × ℝ // |y.2| < D.ε} × ℝ≥0 :=
        fun x => (⟨(x.1.1, x.1.2.1), (Eb x.1 x.2).1⟩, x.1.2.2) with hι
      have ιo : IsOpenEmbedding ι := by
        have o : IsOpen {y : (Fin D.j → ℝ) × ℝ | |y.2| < D.ε} :=
          isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
        have j : IsOpenEmbedding (Prod.map (Subtype.val : {y : (Fin D.j → ℝ) × ℝ // |y.2| < D.ε} →
            (Fin D.j → ℝ) × ℝ) (id : ℝ≥0 → ℝ≥0)) :=
          o.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
        have k : IsOpenEmbedding (Prod.map (Subtype.val : {y : (Fin D.j → ℝ) × ℝ // |y.2| < D.ε} →
            (Fin D.j → ℝ) × ℝ) (id : ℝ≥0 → ℝ≥0) ∘ ι) :=
          (Homeomorph.prodAssoc (Fin D.j → ℝ) ℝ ℝ≥0).symm.isOpenEmbedding.comp
            Eo.isOpenEmbedding_subtypeVal
        exact IsOpenEmbedding.of_comp ι j k
      exact (Θo.prodMap hT).comp ιo
    have small : ∀ x : E, (timeLine x.1.2.2).1 0 < D.ε := fun x => by
      rw [st]
      exact (Eb x.1 x.2).2
    have φc : Continuous φ := continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := D.κ)
        (f := fun x : E => (D.Θ a (x.1.1, x.1.2.1), timeLine x.1.2.2))
        (D.κdiffeo (D.Θ a (x.1.1, x.1.2.1), timeLine x.1.2.2) (small x)).contMDiffAt.continuousAt
        P.continuous.continuousAt
    refine .of_continuous_injective_isOpenMap φc
      (fun x y h => P.injective (D.κinj (small x) (small y) h)) fun O hO => ?_
    have e : φ '' O = D.κ '' ((fun x : E => (D.Θ a (x.1.1, x.1.2.1), timeLine x.1.2.2)) '' O) := by
      rw [image_image]
    rw [e]
    refine D.κ_isOpenMap (P.isOpenMap O hO) ?_
    rintro _ ⟨x, -, rfl⟩
    exact small x
  set β : U ≃ₜ (Fin D.j → ℝ) × ℂ :=
    { toFun := fun p => (p.1.1, unsquash ρ p.1.2)
      invFun := fun y => ⟨(y.1, squash ρ y.2), norm_squash_lt ρpos _⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (squash_unsquash ρpos p.2))
      right_inv := fun y => Prod.ext rfl (unsquash_squash ρpos _)
      continuous_toFun := by
        refine (continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_iff_continuousAt.2 fun p => ?_)
        exact ContinuousAt.comp (g := unsquash ρ) (f := fun p : U => p.1.2)
          (contDiffAt_unsquash ρpos p.2).continuousAt
          (continuous_snd.comp continuous_subtype_val).continuousAt
      continuous_invFun := (continuous_fst.prodMk
        ((contDiff_squash ρ).continuous.comp continuous_snd)).subtype_mk _ } with hβ
  set g : E → (Fin D.j → ℝ) × ℂ := β ∘ U.restrictPreimage F with hg
  have gq : IsQuotientMap g := by
    have c : IsClosedMap (U.restrictPreimage F) := (Fp.restrictPreimage U).isClosedMap
    have s : Surjective (U.restrictPreimage F) := by
      intro p
      obtain ⟨x, hx⟩ := (surjective_id.prodMap surjective_seamSquare) p.1
      have m : F x ∈ U := by
        have e : F x = p.1 := hx
        rw [e]
        exact p.2
      exact ⟨⟨x, m⟩, Subtype.ext hx⟩
    exact β.isQuotientMap.comp (c.isQuotientMap (Fp.continuous.restrictPreimage) s)
  have gsymm : ∀ x : E, squash ρ (g x).2 = (⟨x.1.2.1, x.1.2.2⟩ : ℂ) ^ 2 := fun x => by
    change squash ρ (unsquash ρ (F x.1).2) = _
    rw [squash_unsquash ρpos x.2]
    rfl
  have g1 : ∀ x : E, (g x).1 = x.1.1 := fun x => rfl
  have geq : ∀ x x' : E, g x' = g x ↔ x'.1 = x.1 ∨ x.1.2.2 = 0 ∧ x'.1 = (x.1.1, -x.1.2.1, 0) := by
    intro x x'
    have e : g x' = g x ↔ F x'.1 = F x.1 := by
      change β _ = β _ ↔ _
      rw [β.injective.eq_iff, Subtype.ext_iff]
      rfl
    rw [e]
    obtain ⟨⟨v, θ, s⟩, -⟩ := x
    obtain ⟨⟨w, η, t⟩, -⟩ := x'
    change (w, seamSquare (η, t)) = (v, seamSquare (θ, s)) ↔ _
    rw [Prod.mk.injEq, eq_comm (a := seamSquare (η, t)), seamSquare_eq_iff]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨h₁, h₂, h₃⟩⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨h₁, rfl, h₃, h₂⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨h₁, rfl, h₃, h₂⟩)
      · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨rfl, Or.inr ⟨h₁, h₂, h₃⟩⟩
  have flipmem : ∀ x : E, (x.1.1, -x.1.2.1, (0 : ℝ≥0)) ∈ E ∨ x.1.2.2 ≠ 0 := by
    intro x
    rcases eq_or_ne x.1.2.2 0 with h | h
    · left
      have e : F (x.1.1, -x.1.2.1, (0 : ℝ≥0)) = F x.1 := by
        refine Prod.ext rfl ?_
        change seamSquare (-x.1.2.1, 0) = seamSquare x.1.2
        exact (seamSquare_eq_iff _ _).2 (Or.inr ⟨rfl, h, by rw [neg_neg]⟩)
      change F _ ∈ U
      rw [e]
      exact x.2
    · exact Or.inr h
  have key : ∀ x p, D.pt p = D.pt (φ x) ↔ ∃ x', g x' = g x ∧ p = φ x' := by
    intro x p
    rcases eq_or_ne x.1.2.2 0 with hs | hs
    · have hθ := (Eb x.1 x.2).1
      have φ0 : φ x = D.Θ a (x.1.1, x.1.2.1) := by
        change D.κ (_, timeLine x.1.2.2) = _
        rw [hs, NNReal.coe_zero, D.κ_timeLine_zero]
      have mem := (flipmem x).resolve_right (not_not.2 hs)
      set x2 : E := ⟨(x.1.1, -x.1.2.1, 0), mem⟩ with hx2
      have φ2 : φ x2 = D.Θ a (x.1.1, -x.1.2.1) := by
        change D.κ (_, timeLine ((0 : ℝ≥0) : ℝ)) = _
        rw [NNReal.coe_zero, D.κ_timeLine_zero]
      have rel : ∀ p, D.pt p = D.pt (φ x) ↔ p = φ x ∨ p = φ x2 := by
        intro p
        rw [φ0, φ2]
        have pair : ∃ q, ((D.Θ a (x.1.1, x.1.2.1) : M) = D.lower q ∨
              (D.Θ a (x.1.1, x.1.2.1) : M) = D.upper q) ∧
            ∀ p : M, (p = D.lower q ∨ p = D.upper q) ↔
              p = D.Θ a (x.1.1, x.1.2.1) ∨ p = D.Θ a (x.1.1, -x.1.2.1) := by
          rcases le_total x.1.2.1 0 with h | h
          · obtain ⟨q, hl, hu⟩ := D.fold a x.1.1 x.1.2.1 hθ h
            exact ⟨q, Or.inl hl.symm, fun p => by rw [hl, hu]⟩
          · obtain ⟨q, hl, hu⟩ := D.fold a x.1.1 (-x.1.2.1) (by rwa [abs_neg]) (neg_nonpos.2 h)
            rw [neg_neg] at hu
            exact ⟨q, Or.inr hu.symm, fun p => by rw [hl, hu, or_comm]⟩
        obtain ⟨q, hq, hp⟩ := pair
        unfold pt
        rw [eq_comm, D.gluing.glueMk_eq_iff, D.gluing.rel_pair hq, hp]
      rw [rel]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨x, rfl, rfl⟩
        · exact ⟨x2, (geq x x2).2 (Or.inr ⟨hs, rfl⟩), rfl⟩
      · rintro ⟨x', hx', rfl⟩
        rcases (geq x x').1 hx' with h | ⟨-, h⟩
        · exact Or.inl (congrArg φ (Subtype.ext h))
        · exact Or.inr (congrArg φ (Subtype.ext h))
    · have hn : φ x ∉ (manifoldModel (N + 1)).boundary M := by
        have p : (0 : ℝ) < x.1.2.2 := by exact_mod_cast pos_iff_ne_zero.2 hs
        exact D.κ_timeLine_notMem _ p (Eb x.1 x.2).2
      rw [D.pt_eq_of_interior hn]
      constructor
      · intro h
        exact ⟨x, rfl, h⟩
      · rintro ⟨x', hx', rfl⟩
        rcases (geq x x').1 hx' with h | ⟨h, -⟩
        · exact congrArg φ (Subtype.ext h)
        · exact absurd h hs
  obtain ⟨χ', hχ', e⟩ := exists_isOpenEmbedding_fold (π := glueMk D.lower D.upper)
    isQuotientMap_quot_mk gq hφ key
  have h : D.seamMap a = χ' := by
    funext y
    obtain ⟨x, rfl⟩ := gq.surjective y
    rw [e]
    have hθ := (Eb x.1 x.2).1
    have r : D.seamRoot (g x).2 = upperRoot ((⟨x.1.2.1, x.1.2.2⟩ : ℂ) ^ 2) := by
      rw [seamRoot, ← hρ, gsymm]
    change D.pt (D.κ (D.Θ a ((g x).1, (D.seamRoot (g x).2).re),
      timeLine (D.seamRoot (g x).2).im)) = D.pt (φ x)
    rw [r, g1]
    by_cases hc : 0 < (x.1.2.2 : ℝ) ∨ 0 ≤ x.1.2.1
    · have u : upperRoot ((⟨x.1.2.1, x.1.2.2⟩ : ℂ) ^ 2) = ⟨x.1.2.1, x.1.2.2⟩ := by
        refine upperRoot_eq rfl ?_
        rcases hc with hc | hc
        · exact Or.inl hc
        · rcases eq_or_lt_of_le x.1.2.2.2 with h | h
          · exact Or.inr ⟨h.symm, hc⟩
          · exact Or.inl h
      rw [u]
    · push Not at hc
      have s0 : x.1.2.2 = 0 := NNReal.coe_eq_zero.1 (le_antisymm hc.1 x.1.2.2.2)
      have u : upperRoot ((⟨x.1.2.1, x.1.2.2⟩ : ℂ) ^ 2) = ((-x.1.2.1 : ℝ) : ℂ) := by
        refine upperRoot_eq ?_ (Or.inr ⟨rfl, ?_⟩)
        · have e0 : (⟨x.1.2.1, x.1.2.2⟩ : ℂ) = (x.1.2.1 : ℂ) := by
            refine Complex.ext rfl ?_
            rw [Complex.ofReal_im, s0]
            rfl
          rw [e0, Complex.ofReal_neg, neg_sq]
        · rw [Complex.ofReal_re]
          linarith [hc.2]
      rw [u, Complex.ofReal_re, Complex.ofReal_im, D.κ_timeLine_zero]
      change D.pt (D.Θ a (x.1.1, -x.1.2.1)) = D.pt (D.κ (D.Θ a (x.1.1, x.1.2.1), timeLine x.1.2.2))
      rw [s0, NNReal.coe_zero, D.κ_timeLine_zero, D.pt_fold a x.1.1 hθ]
  rw [h]
  exact hχ'

end SeamData

end Novikov.WallSurgery.Tori
