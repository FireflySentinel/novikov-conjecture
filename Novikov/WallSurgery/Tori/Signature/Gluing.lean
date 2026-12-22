module

public import Novikov.LefschetzDuality.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped unitInterval NNReal

namespace Novikov.WallSurgery.Tori

open Novikov.LefschetzDuality

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]

def GlueRel (lower upper : Y → W) (p p' : W) : Prop :=
  p = p' ∨ ∃ q, p = lower q ∧ p' = upper q ∨ p = upper q ∧ p' = lower q

abbrev GluedSpace (lower upper : Y → W) : Type := Quot (GlueRel lower upper)

def glueMk (lower upper : Y → W) : C(W, GluedSpace lower upper) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

structure IsBoundaryGluing (A : Set W) (lower upper : C(Y, W)) (B : Set Y) : Prop where
  union : range lower ∪ range upper = A
  injective_lower : Injective lower
  injective_upper : Injective upper
  eq_iff : ∀ q q', lower q = upper q' ↔ q = q' ∧ q ∈ B

namespace IsBoundaryGluing

variable {A : Set W} {lower upper : C(Y, W)} {B : Set Y} (h : IsBoundaryGluing A lower upper B)

include h

theorem lower_mem (q : Y) : lower q ∈ A := h.union ▸ Or.inl (mem_range_self q)

theorem upper_mem (q : Y) : upper q ∈ A := h.union ▸ Or.inr (mem_range_self q)

theorem rel_pair {q : Y} {p p' : W} (hp : p = lower q ∨ p = upper q) :
    GlueRel lower upper p p' ↔ p' = lower q ∨ p' = upper q := by
  constructor
  · rintro (rfl | ⟨r, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩)
    · exact hp
    · rcases hp with rfl | rfl
      · obtain rfl := h.injective_lower h₁
        exact Or.inr h₂
      · obtain ⟨rfl, hr⟩ := (h.eq_iff r q).1 h₁.symm
        exact Or.inr h₂
    · rcases hp with rfl | rfl
      · obtain ⟨rfl, -⟩ := (h.eq_iff q r).1 h₁
        exact Or.inl h₂
      · obtain rfl := h.injective_upper h₁
        exact Or.inl h₂
  · rintro (h' | h') <;> rcases hp with rfl | rfl
    · exact Or.inl h'.symm
    · exact Or.inr ⟨q, Or.inr ⟨rfl, h'⟩⟩
    · exact Or.inr ⟨q, Or.inl ⟨rfl, h'⟩⟩
    · exact Or.inl h'.symm

theorem rel_of_notMem {p p' : W} (hp : p ∉ A) : GlueRel lower upper p p' ↔ p' = p := by
  refine ⟨?_, fun e => Or.inl e.symm⟩
  rintro (rfl | ⟨q, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩)
  · rfl
  · exact (hp (h.lower_mem q)).elim
  · exact (hp (h.upper_mem q)).elim

theorem exists_pair {p : W} (hp : p ∈ A) : ∃ q, p = lower q ∨ p = upper q := by
  rw [← h.union] at hp
  rcases hp with ⟨q, rfl⟩ | ⟨q, rfl⟩
  exacts [⟨q, Or.inl rfl⟩, ⟨q, Or.inr rfl⟩]

theorem equivalence : Equivalence (GlueRel lower upper) := by
  refine ⟨fun p => Or.inl rfl, fun {p p'} => ?_, fun {p p' p''} h₁ h₂ => ?_⟩
  · rintro (rfl | ⟨q, h'⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨q, h'.symm.imp And.symm And.symm⟩
  · by_cases hp : p ∈ A
    · obtain ⟨q, hq⟩ := h.exists_pair hp
      exact (h.rel_pair hq).2 ((h.rel_pair ((h.rel_pair hq).1 h₁)).1 h₂)
    · rw [h.rel_of_notMem hp] at h₁
      rwa [h₁] at h₂

theorem glueMk_eq_iff (p p' : W) :
    glueMk lower upper p = glueMk lower upper p' ↔ GlueRel lower upper p p' :=
  h.equivalence.quot_mk_eq_iff p p'

theorem glueMk_upper (q : Y) : glueMk lower upper (upper q) = glueMk lower upper (lower q) :=
  (h.glueMk_eq_iff _ _).2 (Or.inr ⟨q, Or.inr ⟨rfl, rfl⟩⟩)

theorem isClosedMap_glueMk [CompactSpace Y] [T2Space W] : IsClosedMap (glueMk lower upper) := by
  intro F hF
  have e : glueMk lower upper ⁻¹' (glueMk lower upper '' F) =
      F ∪ lower '' (upper ⁻¹' F) ∪ upper '' (lower ⁻¹' F) := by
    ext p
    constructor
    · rintro ⟨p', hp', e⟩
      rcases (h.glueMk_eq_iff _ _).1 e with rfl | ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl (Or.inl hp')
      · exact Or.inr ⟨q, hp', rfl⟩
      · exact Or.inl (Or.inr ⟨q, hp', rfl⟩)
    · rintro ((hp | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
      · exact mem_image_of_mem _ hp
      · exact ⟨_, hq, h.glueMk_upper q⟩
      · exact ⟨_, hq, (h.glueMk_upper q).symm⟩
  refine isQuotientMap_quot_mk.isClosed_preimage.1 ?_
  change IsClosed (glueMk lower upper ⁻¹' (glueMk lower upper '' F))
  rw [e]
  exact (hF.union (lower.continuous.isClosedMap _ (hF.preimage upper.continuous))).union
    (upper.continuous.isClosedMap _ (hF.preimage lower.continuous))

theorem t2Space [CompactSpace Y] [CompactSpace W] [T2Space W] :
    T2Space (GluedSpace lower upper) := by
  have hc := h.isClosedMap_glueMk
  have hs : Surjective (glueMk lower upper) := Quot.mk_surjective
  have hp : ∀ x : GluedSpace lower upper, IsClosed (glueMk lower upper ⁻¹' {x}) := by
    intro x
    obtain ⟨p, rfl⟩ := hs x
    rw [← image_singleton]
    exact (hc _ isClosed_singleton).preimage (glueMk lower upper).continuous
  refine ⟨fun x x' hx => ?_⟩
  obtain ⟨U, V, hU, hV, hxU, hxV, hd⟩ :=
    normal_separation (hp x) (hp x') ((disjoint_singleton.2 hx).preimage _)
  refine ⟨(glueMk lower upper '' Uᶜ)ᶜ, (glueMk lower upper '' Vᶜ)ᶜ,
    (hc _ hU.isClosed_compl).isOpen_compl, (hc _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨p, hp', e⟩
    exact hp' (hxU e)
  · rintro ⟨p, hp', e⟩
    exact hp' (hxV e)
  · refine disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨p, rfl⟩ := hs a
    exact disjoint_left.1 hd (not_not.1 fun hp' => ha ⟨p, hp', rfl⟩)
      (not_not.1 fun hp' => ha' ⟨p, hp', rfl⟩)

end IsBoundaryGluing

theorem exists_isOpenEmbedding_fold {Q E N : Type*} [TopologicalSpace Q] [TopologicalSpace E]
    [TopologicalSpace N] {π : W → Q} (hπ : IsQuotientMap π) {g : E → N} (hg : IsQuotientMap g)
    {φ : E → W} (hφ : IsOpenEmbedding φ)
    (hr : ∀ e p, π p = π (φ e) ↔ ∃ e', g e' = g e ∧ p = φ e') :
    ∃ χ : N → Q, IsOpenEmbedding χ ∧ ∀ e, χ (g e) = π (φ e) := by
  set s := surjInv hg.surjective with hs
  have hgs : ∀ z, g (s z) = z := surjInv_eq hg.surjective
  have hχ : ∀ e, π (φ (s (g e))) = π (φ e) := fun e =>
    (hr e _).2 ⟨s (g e), hgs _, rfl⟩
  refine ⟨fun z => π (φ (s z)), ?_, hχ⟩
  refine .of_continuous_injective_isOpenMap ?_ (fun z z' hz => ?_) fun O hO => ?_
  · refine hg.continuous_iff.2 ?_
    rw [show (fun z => π (φ (s z))) ∘ g = π ∘ φ from funext hχ]
    exact hπ.continuous.comp hφ.continuous
  · obtain ⟨e', he', e⟩ := (hr (s z') _).1 hz
    rw [← hgs z, hφ.injective e, he', hgs]
  · have e : π ⁻¹' ((fun z => π (φ (s z))) '' O) = φ '' (g ⁻¹' O) := by
      ext p
      constructor
      · rintro ⟨z, hz, e⟩
        obtain ⟨e', he', rfl⟩ := (hr (s z) p).1 e.symm
        refine ⟨e', ?_, rfl⟩
        rw [mem_preimage, he', hgs]
        exact hz
      · rintro ⟨e', he', rfl⟩
        exact ⟨g e', he', hχ e'⟩
    refine hπ.isOpen_preimage.1 ?_
    rw [e]
    exact hφ.isOpenMap _ (hO.preimage hg.continuous)

def halfLineCollar : ℝ≥0 ≃ₜ {t : I | (t : ℝ) < 1} where
  toFun s := ⟨⟨s / (1 + s), by positivity, (div_le_one (by positivity)).2 (by linarith)⟩,
    (div_lt_one (by positivity : (0 : ℝ) < 1 + s)).2 (by linarith)⟩
  invFun t := ⟨(t.1 : ℝ) / (1 - t.1), div_nonneg t.1.2.1 (sub_nonneg.2 t.1.2.2)⟩
  left_inv s := by
    refine NNReal.eq ?_
    change (s : ℝ) / (1 + s) / (1 - s / (1 + s)) = s
    have hs : (0 : ℝ) < 1 + s := by positivity
    field_simp
    ring
  right_inv t := by
    refine Subtype.ext (Subtype.ext ?_)
    have ht : (0 : ℝ) < 1 - t.1.1 := sub_pos.2 t.2
    change (t.1 : ℝ) / (1 - t.1) / (1 + (t.1 : ℝ) / (1 - t.1)) = t.1
    field_simp
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
      fun s => (by positivity : (0 : ℝ) < 1 + s).ne'
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h : Continuous fun t : {t : I | (t : ℝ) < 1} => (t.1 : ℝ) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact h.div (continuous_const.sub h) fun t => (sub_pos.2 t.2).ne'

theorem isOpenEmbedding_collar {A V : Type*} [TopologicalSpace A] [TopologicalSpace V]
    {c : A × I → W} (hc : IsClosedEmbedding c) (ho : IsOpen (c '' {p | (p.2 : ℝ) < 1}))
    {f : V → A} (hf : IsOpenEmbedding f) :
    IsOpenEmbedding fun x : V × ℝ≥0 => c (f x.1, (halfLineCollar x.2).1) := by
  set j : V × ℝ≥0 → A × I := Prod.map f (Subtype.val ∘ halfLineCollar) with hj
  have hjo : IsOpenEmbedding j :=
    hf.prodMap ((isOpen_lt continuous_subtype_val continuous_const).isOpenEmbedding_subtypeVal.comp
      halfLineCollar.isOpenEmbedding)
  change IsOpenEmbedding (c ∘ j)
  refine .of_continuous_injective_isOpenMap (hc.continuous.comp hjo.continuous)
    (hc.injective.comp hjo.injective) fun O hO => ?_
  have e : c ∘ j '' O = c '' {p | (p.2 : ℝ) < 1} ∩ (c '' (j '' O)ᶜ)ᶜ := by
    rw [image_comp]
    apply Subset.antisymm
    · rintro _ ⟨p, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨⟨j x, (halfLineCollar x.2).2, rfl⟩, fun ⟨p', hp', e⟩ => hp' ?_⟩
      exact hc.injective e ▸ mem_image_of_mem j hx
    · rintro _ ⟨⟨p, -, rfl⟩, hp⟩
      exact ⟨p, not_not.1 fun h => hp (mem_image_of_mem c h), rfl⟩
  rw [e]
  have h₁ : IsClosed (j '' O)ᶜ := (hjo.isOpenMap O hO).isClosed_compl
  have h₂ : IsClosed (c '' (j '' O)ᶜ) := hc.isClosedMap _ h₁
  exact ho.inter h₂.isOpen_compl

def seamSquare (x : ℝ × ℝ≥0) : ℂ := (⟨x.1, x.2⟩ : ℂ) ^ 2

theorem seamSquare_eq_iff (x x' : ℝ × ℝ≥0) :
    seamSquare x = seamSquare x' ↔ x = x' ∨ x.2 = 0 ∧ x'.2 = 0 ∧ x'.1 = -x.1 := by
  obtain ⟨a, s⟩ := x
  obtain ⟨b, t⟩ := x'
  rw [seamSquare, seamSquare, sq_eq_sq_iff_eq_or_eq_neg]
  simp only [Prod.mk.injEq, Complex.ext_iff, Complex.neg_re, Complex.neg_im, NNReal.coe_inj]
  constructor
  · rintro (h | ⟨h₁, h₂⟩)
    · exact Or.inl h
    · have hs : (0 : ℝ) ≤ s := s.2
      have ht : (0 : ℝ) ≤ t := t.2
      have h₃ : (s : ℝ) = 0 := by linarith
      have h₄ : (t : ℝ) = 0 := by linarith
      exact Or.inr ⟨NNReal.coe_eq_zero.1 h₃, NNReal.coe_eq_zero.1 h₄, by linarith⟩
  · rintro (h | ⟨rfl, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(neg_neg _).symm, by simp⟩

theorem surjective_seamSquare : Surjective seamSquare := by
  intro w
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
  rcases le_total 0 z.im with h | h
  · exact ⟨(z.re, ⟨z.im, h⟩), hz⟩
  · refine ⟨((-z).re, ⟨(-z).im, by simpa using h⟩), ?_⟩
    change (-z) ^ 2 = w
    rw [neg_sq, hz]

theorem isProperMap_seamSquare : IsProperMap seamSquare := by
  have hsq : IsProperMap fun z : ℂ => z ^ 2 := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨continuous_pow 2, ?_⟩
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_pow_cobounded_cobounded two_ne_zero
  have hi : IsClosedEmbedding fun x : ℝ × ℝ≥0 => (⟨x.1, x.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.toHomeomorph.isClosedEmbedding.comp
      (IsClosedEmbedding.id.prodMap (NNReal.isClosedEmbedding_coe))
  exact hsq.comp hi.isProperMap

end Novikov.WallSurgery.Tori
