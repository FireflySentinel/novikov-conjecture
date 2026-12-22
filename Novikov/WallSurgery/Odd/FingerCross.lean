module

public import Novikov.WallSurgery.Odd.FingerRetract

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover sphereClass)
open scoped RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

universe u v

section Cross

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

variable (m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k))
  (e' : EuclideanSpace ℝ (Fin k))

def crossRegion : Set V :=
  {v | 0 < ⟪e', v.1⟫ ∧ ¬(v.2.1 = fingerHeight v.1 ∧ v.2.2 = 0)}

def crossVector (τ : ℝ) (v : V) : F₁ :=
  m.symm ((τ * (1 - cut ‖v.2.2‖)) * (-1) + (1 - τ * (1 - cut ‖v.2.2‖)) *
    (v.2.1 - fingerHeight v.1), (1 - τ * (1 - cut ‖v.2.2‖)) • v.2.2)

theorem crossVector_ne_zero {τ : ℝ} {v : V}
    (hv : v ∈ crossRegion e') : crossVector m τ v ≠ 0 := by
  intro h
  rw [crossVector, map_eq_zero_iff _ m.symm.injective] at h
  have h1 := congrArg Prod.snd h
  have h2 := congrArg Prod.fst h
  change _ • v.2.2 = 0 at h1
  change _ * (-1) + _ * _ = 0 at h2
  have hc0 := cut_nonneg ‖v.2.2‖
  have hc1 := cut_le_one ‖v.2.2‖
  by_cases h3 : τ * (1 - cut ‖v.2.2‖) = 1
  · rw [h3, sub_self, zero_mul, add_zero, one_mul] at h2
    norm_num at h2
  have hz : v.2.2 = 0 := (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm h3))
  have hc : cut ‖v.2.2‖ = 1 := by rw [hz, norm_zero]; exact cut_one zero_le_one
  rw [hc, sub_self, mul_zero, zero_mul, zero_add, sub_zero, one_mul, sub_eq_zero] at h2
  exact hv.2 ⟨h2, hz⟩

theorem continuous_crossVector : Continuous fun p : ℝ × V => crossVector m p.1 p.2 := by
  have hz : Continuous fun p : ℝ × V => p.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hc : Continuous fun p : ℝ × V => cut ‖p.2.2.2‖ := continuous_cut.comp hz.norm
  have hh : Continuous fun p : ℝ × V => fingerHeight p.2.1 :=
    contDiff_fingerHeight.continuous.comp (continuous_fst.comp continuous_snd)
  have ha : Continuous fun p : ℝ × V => p.1 * (1 - cut ‖p.2.2.2‖) :=
    continuous_fst.mul (continuous_const.sub hc)
  have ht : Continuous fun p : ℝ × V => p.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have h1 : Continuous fun p : ℝ × V => (p.1 * (1 - cut ‖p.2.2.2‖)) * (-1) +
      (1 - p.1 * (1 - cut ‖p.2.2.2‖)) * (p.2.2.1 - fingerHeight p.2.1) :=
    (ha.mul continuous_const).add ((continuous_const.sub ha).mul (ht.sub hh))
  exact m.symm.continuous.comp (h1.prodMk ((continuous_const.sub ha).smul hz))

def crossRetract : C(crossRegion e', S) :=
  ⟨fun v => unitVector (crossVector m 1 v.1)
      (crossVector_ne_zero m e' v.2),
    continuous_unitVector ((continuous_crossVector m).comp
      (continuous_const.prodMk continuous_subtype_val)) _⟩

def crossScale : ℝ := (4 * (‖(m : F₁ →L[ℝ] ℝ × F₂)‖ + 1))⁻¹

theorem crossScale_pos : 0 < crossScale m := by
  unfold crossScale
  positivity

theorem norm_crossScale_smul (u : S) : ‖crossScale m • m u.1‖ ≤ 1 / 4 := by
  have hu : ‖(u : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  have h1 : ‖m u.1‖ ≤ ‖(m : F₁ →L[ℝ] ℝ × F₂)‖ := by
    have := (m : F₁ →L[ℝ] ℝ × F₂).le_opNorm u.1
    rwa [hu, mul_one] at this
  rw [norm_smul, Real.norm_of_nonneg (crossScale_pos m).le, crossScale,
    inv_mul_le_iff₀ (by positivity)]
  have h2 := norm_nonneg (m : F₁ →L[ℝ] ℝ × F₂)
  linarith

variable (he' : ‖e'‖ = 1)

include he' in
theorem crossSection_mem (u : S) :
    ((20 : ℝ) • e', (crossScale m • m u.1).1, (crossScale m • m u.1).2) ∈ crossRegion e' := by
  have h20 : fingerHeight ((20 : ℝ) • e') = 0 :=
    fingerHeight_eq_zero (by rw [norm_smul, he', mul_one]; norm_num)
  refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · change 0 < ⟪e', (20 : ℝ) • e'⟫
    rw [inner_smul_right, real_inner_self_eq_norm_sq, he']
    norm_num
  · change (crossScale m • m u.1).1 = fingerHeight ((20 : ℝ) • e') at h1
    change (crossScale m • m u.1).2 = 0 at h2
    rw [h20] at h1
    have h3 : crossScale m • m u.1 = 0 := Prod.ext h1 h2
    have h4 := (smul_eq_zero.1 h3).resolve_left (crossScale_pos m).ne'
    rw [map_eq_zero_iff m m.injective] at h4
    exact ne_zero_of_mem_unit_sphere u h4

def crossSection : C(S, crossRegion e') :=
  ⟨fun u => ⟨((20 : ℝ) • e', (crossScale m • m u.1).1, (crossScale m • m u.1).2),
    crossSection_mem m e' he' u⟩, by
    refine Continuous.subtype_mk ?_ _
    have h : Continuous fun u : S => crossScale m • m u.1 :=
      (m.continuous.comp continuous_subtype_val).const_smul (crossScale m)
    have h0 : Continuous fun _ : S => (20 : ℝ) • e' := continuous_const
    exact h0.prodMk ((continuous_fst.comp h).prodMk (continuous_snd.comp h))⟩

theorem crossRetract_comp_section :
    (crossRetract m e').comp (crossSection m e' he') = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun u => ?_
  have h20 : fingerHeight ((20 : ℝ) • e') = 0 :=
    fingerHeight_eq_zero (by rw [norm_smul, he', mul_one]; norm_num)
  have hc : cut ‖(crossScale m • m u.1).2‖ = 1 :=
    cut_one ((norm_snd_le _).trans ((norm_crossScale_smul m u).trans (by norm_num)))
  have hv : crossVector m 1 (crossSection m e' he' u).1 = crossScale m • (u : F₁) := by
    change m.symm ((1 * (1 - cut ‖(crossScale m • m u.1).2‖)) * (-1) +
      (1 - 1 * (1 - cut ‖(crossScale m • m u.1).2‖)) *
        ((crossScale m • m u.1).1 - fingerHeight ((20 : ℝ) • e')),
      (1 - 1 * (1 - cut ‖(crossScale m • m u.1).2‖)) • (crossScale m • m u.1).2) = _
    rw [hc, h20, sub_self, mul_zero, zero_mul, zero_add, sub_zero, one_mul, sub_zero, one_smul,
      Prod.mk.eta, map_smul, m.symm_apply_apply]
  have hne : crossVector m 1 (crossSection m e' he' u).1 ≠ 0 :=
    crossVector_ne_zero m e' (crossSection m e' he' u).2
  change unitVector (crossVector m 1 (crossSection m e' he' u).1) hne = u
  rw [unitVector_congr hv]
  exact unitVector_smul u (crossScale_pos m) _

theorem crossSection_comp_retract :
    ((crossSection m e' he').comp (crossRetract m e')).Homotopic (ContinuousMap.id _) := by
  have h0 : ∀ v : crossRegion e', crossVector m 0 v.1 ≠ 0 := fun v =>
    crossVector_ne_zero m e' v.2
  set r0 : C(crossRegion e', S) := ⟨fun v => unitVector (crossVector m 0 v.1) (h0 v),
    continuous_unitVector ((continuous_crossVector m).comp
      (continuous_const.prodMk continuous_subtype_val)) h0⟩ with hr0
  have hA : (crossRetract m e').Homotopic r0 := by
    refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => unitVector (crossVector m p.1.1 p.2.1)
        (crossVector_ne_zero m e' p.2.2)
      continuous_toFun := continuous_unitVector ((continuous_crossVector m).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))) _
      map_zero_left := fun v => rfl
      map_one_left := fun v => rfl }⟩
  have hW : ∀ v : V, m (crossVector m 0 v) = (v.2.1 - fingerHeight v.1, v.2.2) := by
    intro v
    rw [crossVector, m.apply_symm_apply, zero_mul, zero_mul, zero_add, sub_zero, one_mul,
      one_smul]
  set c : unitInterval × crossRegion e' → ℝ := fun p =>
    (1 - p.1.1) + p.1.1 * (crossScale m * ‖crossVector m 0 p.2.1‖⁻¹) with hc
  have hcpos : ∀ p, 0 < c p := by
    intro p
    have hn : 0 < crossScale m * ‖crossVector m 0 p.2.1‖⁻¹ :=
      mul_pos (crossScale_pos m) (inv_pos.2 (norm_pos_iff.2 (h0 p.2)))
    rcases eq_or_lt_of_le p.1.2.1 with h | h
    · rw [hc]
      change 0 < (1 - p.1.1) + p.1.1 * _
      rw [← h]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 p.1.2.2) (mul_pos h hn)
  set W : unitInterval × crossRegion e' → ℝ × F₂ := fun p =>
    m (c p • crossVector m 0 p.2.1) with hWd
  set X : unitInterval × crossRegion e' → F₂ := fun p =>
    (1 - p.1.1) • p.2.1.1 + p.1.1 • (20 : ℝ) • e' with hXd
  have h1 : Continuous fun p : unitInterval × crossRegion e' => crossVector m 0 p.2.1 :=
    (continuous_crossVector m).comp (continuous_const.prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hτ : Continuous fun p : unitInterval × crossRegion e' => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hWc : Continuous W := by
    have h2 : Continuous c :=
      (continuous_const.sub hτ).add
        (hτ.mul (continuous_const.mul (h1.norm.inv₀ fun p => norm_ne_zero_iff.2 (h0 p.2))))
    exact m.continuous.comp (h2.smul h1)
  have hXc : Continuous X :=
    ((continuous_const.sub hτ).smul (continuous_fst.comp
      (continuous_subtype_val.comp continuous_snd))).add (hτ.smul continuous_const)
  set Φ : unitInterval × crossRegion e' → V := fun p =>
    (X p, (W p).1 + fingerHeight (X p), (W p).2) with hΦ
  have hΦm : ∀ p, Φ p ∈ crossRegion e' := by
    intro p
    refine ⟨?_, fun ⟨h2, h3⟩ => ?_⟩
    · change 0 < ⟪e', (1 - p.1.1) • p.2.1.1 + p.1.1 • (20 : ℝ) • e'⟫
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, he', one_pow, mul_one]
      have h4 := p.2.2.1
      rcases eq_or_lt_of_le p.1.2.1 with h | h
      · rw [← h]
        linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 p.1.2.2) h4.le)
          (mul_pos h (by norm_num))
    · change (W p).1 + fingerHeight (X p) = fingerHeight (X p) at h2
      change (W p).2 = 0 at h3
      have h4 : W p = 0 := Prod.ext (by change (W p).1 = 0; linarith) h3
      change m (c p • crossVector m 0 p.2.1) = 0 at h4
      rw [map_eq_zero_iff m m.injective] at h4
      exact smul_ne_zero (hcpos p).ne' (h0 p.2) h4
  have hΦc : Continuous Φ :=
    hXc.prodMk (((continuous_fst.comp hWc).add
      (contDiff_fingerHeight.continuous.comp hXc)).prodMk (continuous_snd.comp hWc))
  have hB : (ContinuousMap.id (crossRegion e')).Homotopic ((crossSection m e' he').comp r0) := by
    refine ⟨{
      toFun := fun p => ⟨Φ p, hΦm p⟩
      continuous_toFun := hΦc.subtype_mk _
      map_zero_left := fun v => ?_
      map_one_left := fun v => ?_ }⟩
    · have hX0 : X (0, v) = v.1.1 := by
        change (1 - (0 : ℝ)) • v.1.1 + (0 : ℝ) • _ = _
        rw [sub_zero, one_smul, zero_smul, add_zero]
      have hW0 : W (0, v) = (v.1.2.1 - fingerHeight v.1.1, v.1.2.2) := by
        have h : c (0, v) = 1 := by
          change (1 - (0 : ℝ)) + 0 * _ = 1
          rw [sub_zero, zero_mul, add_zero]
        change m (c (0, v) • crossVector m 0 v.1) = _
        rw [h, one_smul, hW]
      refine Subtype.ext (Prod.ext hX0 (Prod.ext ?_ ?_))
      · change (W (0, v)).1 + fingerHeight (X (0, v)) = v.1.2.1
        rw [hW0, hX0, sub_add_cancel]
      · change (W (0, v)).2 = v.1.2.2
        rw [hW0]
    · have hX1 : X (1, v) = (20 : ℝ) • e' := by
        change (1 - (1 : ℝ)) • v.1.1 + (1 : ℝ) • (20 : ℝ) • e' = _
        rw [sub_self, zero_smul, one_smul, zero_add]
      have hW1 : W (1, v) = crossScale m • m (r0 v : F₁) := by
        have h : c (1, v) = crossScale m * ‖crossVector m 0 v.1‖⁻¹ := by
          change (1 - (1 : ℝ)) + 1 * _ = _
          rw [sub_self, zero_add, one_mul]
        change m (c (1, v) • crossVector m 0 v.1) = _
        rw [h, mul_smul, map_smul]
        rfl
      have h20 : fingerHeight ((20 : ℝ) • e') = 0 :=
        fingerHeight_eq_zero (by rw [norm_smul, he', mul_one]; norm_num)
      refine Subtype.ext (Prod.ext hX1 (Prod.ext ?_ ?_))
      · change (W (1, v)).1 + fingerHeight (X (1, v)) = (crossScale m • m (r0 v : F₁)).1
        rw [hW1, hX1, h20, add_zero]
      · change (W (1, v)).2 = (crossScale m • m (r0 v : F₁)).2
        rw [hW1]
  exact ((ContinuousMap.Homotopic.refl (crossSection m e' he')).comp hA).trans hB.symm

end Cross

section Model

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u}
  [TopologicalSpace M] {U : UniversalCover π Y} {φ : C(M, Y)} {k : ℕ}

theorem exists_fingerSheets [TopologicalSpace π] [DiscreteTopology π] (Θ : C(FingerSpace k, Cover U φ))
    (hΘ : IsOpenEmbedding fun v => (Θ v).1.1) (C : Set M) (Z : Set (FingerSpace k))
    (hZ : IsClosed Z) (hC : ∀ v, (Θ v).1.1 ∈ C ↔ v ∈ Z) :
    ∃ Φ : C(ULift.{max u v} π × ↥(Zᶜ), Cover U (offMap φ C)),
      IsOpenEmbedding Φ ∧
      range Φ ∪ {x : Cover U (offMap φ C) | x.1.1.1 ∉ (fun v => (Θ v).1.1) '' fingerBox k} =
        univ ∧
      ∀ p, Φ p ∈ {x : Cover U (offMap φ C) | x.1.1.1 ∉ (fun v => (Θ v).1.1) '' fingerBox k} ↔
        p.2.1 ∉ fingerBox k := by
  have hq := Even.Cover.isQuotientCoveringMap_base U (offMap φ C)
  have hfree : ∀ (g g' : π) (y : Cover U (offMap φ C)), g • y = g' • y → g = g' := fun g g' y h => by
    let := hq.isCancelSMul
    exact IsCancelSMul.right_cancel g g' y h
  set L : C(↥(Zᶜ), Cover U (offMap φ C)) :=
    ⟨fun v => ⟨(⟨(Θ v.1).1.1, fun h => v.2 ((hC _).1 h)⟩, (Θ v.1).1.2), (Θ v.1).2⟩,
      (((continuous_fst.comp (continuous_subtype_val.comp
          (Θ.continuous.comp continuous_subtype_val))).subtype_mk _).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp
          (Θ.continuous.comp continuous_subtype_val)))).subtype_mk _⟩ with hL
  have hLbase : IsOpenEmbedding (Cover.base U (offMap φ C) ∘ L) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((isLocalHomeomorph_coverBase.continuous).comp L.continuous) (fun v v' h => ?_)
      fun O hO => ?_
    · exact Subtype.ext (hΘ.injective (congrArg Subtype.val h))
    · have h : (Cover.base U (offMap φ C) ∘ L) '' O =
          Subtype.val ⁻¹' ((fun v => (Θ v).1.1) '' (Subtype.val '' O)) := by
        ext x
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
          exact ⟨v, hv, Subtype.ext h⟩
      rw [h]
      exact (hΘ.isOpenMap _ (hZ.isOpen_compl.isOpenMap_subtype_val _ hO)).preimage
        continuous_subtype_val
  have hLo : IsOpenMap L :=
    (IsLocalHomeomorph.of_comp hLbase.isLocalHomeomorph isLocalHomeomorph_coverBase
      L.continuous).isOpenMap
  set Φ : C(ULift.{max u v} π × ↥(Zᶜ), Cover U (offMap φ C)) :=
    ⟨fun p => p.1.down • L p.2, by
      refine continuous_prod_of_discrete_left.2 fun g => ?_
      exact (continuous_const_smul g.down).comp L.continuous⟩ with hΦ
  have hbase : ∀ p, (Φ p).1.1.1 = (Θ p.2.1).1.1 := fun p => rfl
  have hinj : Injective Φ := by
    rintro ⟨g, v⟩ ⟨g', v'⟩ h
    have hv : v = v' := by
      refine Subtype.ext (hΘ.injective ?_)
      rw [← hbase (g, v), ← hbase (g', v'), h]
    subst hv
    have hg := hfree g.down g'.down (L v) h
    exact Prod.ext (ULift.down_injective hg) rfl
  have hopen : IsOpenMap Φ := by
    intro O hO
    have h : Φ '' O = ⋃ g : ULift.{max u v} π, (fun y => g.down • y) '' (L '' {v | (g, v) ∈ O}) := by
      ext x
      constructor
      · rintro ⟨⟨g, v⟩, hp, rfl⟩
        exact mem_iUnion.2 ⟨g, L v, ⟨v, hp, rfl⟩, rfl⟩
      · intro hx
        obtain ⟨g, y, ⟨v, hv, rfl⟩, rfl⟩ := mem_iUnion.1 hx
        exact ⟨(g, v), hv, rfl⟩
    rw [h]
    refine isOpen_iUnion fun g => (Homeomorph.smul g.down).isOpenMap _ (hLo _ ?_)
    exact hO.preimage (Continuous.prodMk_right g)
  refine ⟨Φ, IsOpenEmbedding.of_continuous_injective_isOpenMap Φ.continuous hinj hopen, ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x.1.1.1 ∈ (fun v => (Θ v).1.1) '' fingerBox k
    swap
    · exact Or.inr hx
    obtain ⟨v, -, hv⟩ := hx
    have hvZ : v ∈ Zᶜ := fun h => x.1.1.2 (hv ▸ (hC v).2 h)
    have h1 : Cover.base U (offMap φ C) x = Cover.base U (offMap φ C) (L ⟨v, hvZ⟩) :=
      Subtype.ext hv.symm
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 h1
    exact Or.inl ⟨(⟨g⟩, ⟨v, hvZ⟩), hg⟩
  · intro p
    change (Φ p).1.1.1 ∉ _ ↔ _
    rw [hbase, not_iff_not]
    exact hΘ.injective.mem_set_image

theorem bijective_coverRestrict_of_sheets (C C' : Set M) (h : C ⊆ C') (B : Set M)
    (hC' : C' = C ∪ B) (n : ℕ)
    (hj : ∀ j : C({x : Cover U (offMap φ C) | x.1.1.1 ∉ B}, Cover U (offMap φ C)),
      (∀ x, j x = x.1) → Bijective (Homology.map ℤ j n)) :
    Bijective (Homology.map ℤ (coverRestrict (U := U) (φ := φ) h) n) := by
  subst hC'
  set W : Set (Cover U (offMap φ C)) := {x | x.1.1.1 ∉ B} with hW
  have hrange : range (coverRestrict (U := U) (φ := φ) h) = W := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact fun hx => y.1.1.2 (Or.inr hx)
    · intro hx
      have hx' : x.1.1.1 ∉ C ∪ B := fun h' => h'.elim x.1.1.2 hx
      exact ⟨⟨(⟨x.1.1.1, hx'⟩, x.1.2), x.2⟩, rfl⟩
  set E : Cover U (offMap φ (C ∪ B)) ≃ₜ W :=
    (isEmbedding_coverRestrict (U := U) (φ := φ) h).toHomeomorph.trans
      (Homeomorph.setCongr hrange) with hE
  set j : C(W, Cover U (offMap φ C)) := ⟨Subtype.val, continuous_subtype_val⟩ with hjd
  have hjE : j.comp (E : C(Cover U (offMap φ (C ∪ B)), W)) = coverRestrict h :=
    ContinuousMap.ext fun _ => rfl
  have hEb : Bijective (Homology.map ℤ (E : C(Cover U (offMap φ (C ∪ B)), W)) n) := by
    have h1 : (E.symm : C(↥W, Cover U (offMap φ (C ∪ B)))).comp (E : C(Cover U (offMap φ (C ∪ B)), W)) =
        ContinuousMap.id _ := ContinuousMap.ext fun x => E.symm_apply_apply x
    have h2 : (E : C(Cover U (offMap φ (C ∪ B)), W)).comp (E.symm : C(↥W, Cover U (offMap φ (C ∪ B)))) =
        ContinuousMap.id _ := ContinuousMap.ext fun x => E.apply_symm_apply x
    refine ⟨fun x y hxy => ?_, fun y => ⟨Homology.map ℤ (E.symm : C(↥W, Cover U (offMap φ (C ∪ B)))) n y, ?_⟩⟩
    · have h' := congrArg (Homology.map ℤ (E.symm : C(↥W, Cover U (offMap φ (C ∪ B)))) n) hxy
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Homology.map_comp, h1,
        Homology.map_id, LinearMap.id_apply, LinearMap.id_apply] at h'
    · rw [← LinearMap.comp_apply, ← Homology.map_comp, h2, Homology.map_id, LinearMap.id_apply]
  rw [← hjE, Homology.map_comp, LinearMap.coe_comp]
  exact (hj j fun _ => rfl).comp hEb

end Model

end Novikov.WallSurgery.Odd
