module

public import Novikov.HomotopySphere.OddSurgery.Modification
public import Novikov.SerreClass.CellAttach

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval
open scoped Manifold ContDiff Topology.Homotopy

namespace Novikov.HomotopySphere.OddSurgery

open SmoothCobordism (CompactManifold SurgeryTube Surgery HandleSphere openUnitBall)

universe u

section Avoid

variable {S : Type*} [TopologicalSpace S] {X : Type*} [TopologicalSpace X] {c m : ℕ}

abbrev unitDisc (c : ℕ) := ball (0 : EuclideanSpace ℝ (Fin c)) 1

def discCentre (c : ℕ) : unitDisc c := ⟨0, mem_ball_self one_pos⟩

def tubeCore (τ : C(S × unitDisc c, X)) : Set X := range fun s => τ (s, discCentre c)

theorem exists_displacement {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (e : K → Fin m → ℝ) (he : Continuous e) (hei : Injective e) (hmc : m < c) (O : Set K)
    (g : K → EuclideanSpace ℝ (Fin c)) (hg : ContinuousOn g O)
    (hC : IsCompact {x | x ∈ O ∧ ‖g x‖ ≤ 1 / 2}) (A : Set K) (hA : IsClosed A)
    (hAg : ∀ a ∈ A, a ∈ O → g a ≠ 0) :
    ∃ d : K → EuclideanSpace ℝ (Fin c), ContinuousOn d O ∧
      (∃ B : Set K, IsClosed B ∧ B ⊆ O ∧ ∀ x ∈ O, x ∉ B → d x = 0) ∧
      (∀ x ∈ O, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖g x‖ < 1 → ‖g x + t • d x‖ < 1) ∧
      (∀ a ∈ A, a ∈ O → d a = 0) ∧ ∀ x ∈ O, g x + d x ≠ 0 := by
  have : T2Space K := (he.isClosedEmbedding hei).isEmbedding.t2Space
  obtain ⟨C, hCdef⟩ : ∃ C : Set K, C = {x | x ∈ O ∧ ‖g x‖ ≤ 1 / 2} := ⟨_, rfl⟩
  rw [← hCdef] at hC
  have hCO : C ⊆ O := by
    rw [hCdef]
    exact fun x hx => hx.1
  have hmemC (x : K) (hx : x ∈ O) (h : ‖g x‖ ≤ 1 / 2) : x ∈ C := by
    rw [hCdef]
    exact ⟨hx, h⟩
  obtain ⟨δ, hδ0, hδ2, hδA⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ a ∈ A, a ∈ C → δ ≤ ‖g a‖ := by
    have hcomp : IsCompact (A ∩ C) := hC.inter_left hA
    rcases (A ∩ C).eq_empty_or_nonempty with h | h
    · exact ⟨1 / 2, by norm_num, le_rfl, fun a ha haC =>
        (h.le ⟨ha, haC⟩ : a ∈ (∅ : Set K)).elim⟩
    · obtain ⟨a₀, ha₀, hmin⟩ := hcomp.exists_isMinOn h
        (hg.norm.mono fun x hx => hCO hx.2)
      refine ⟨min ‖g a₀‖ (1 / 2), lt_min (norm_pos_iff.2 (hAg a₀ ha₀.1 (hCO ha₀.2)))
        (by norm_num), min_le_right _ _, fun a ha haC => ?_⟩
      exact (min_le_left _ _).trans (hmin ⟨ha, haC⟩)
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  let ec : C → Fin m → ℝ := fun x => e x.1
  have hec : IsEmbedding ec :=
    ((he.comp continuous_subtype_val).isClosedEmbedding
      (hei.comp Subtype.val_injective)).isEmbedding
  let hom := hec.toHomeomorph
  have hrange : IsCompact (range ec) := isCompact_range hec.continuous
  obtain ⟨ε, hε0, hcε⟩ : ∃ ε : ℝ, 0 < ε ∧ (c : ℝ) * ε < δ / 16 := by
    refine ⟨δ / (16 * (c + 1)), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have happrox (j : Fin c) : ∃ P : (Fin m → ℝ) → ℝ, ContDiff ℝ 1 P ∧
      ∀ x : C, |g x.1 j - P (ec x)| < ε := by
    have hgj : Continuous fun x : C => g x.1 j :=
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
        (hg.comp_continuous continuous_subtype_val fun x => hCO x.2)
    obtain ⟨P, hP, h⟩ := Serre.exists_contDiff_approx hrange
      ⟨fun y => g (hom.symm y).1 j, hgj.comp hom.symm.continuous⟩ hε0
    refine ⟨P, hP, fun x => ?_⟩
    have h' := h (hom x)
    change |g (hom.symm (hom x)).1 j - P (ec x)| < ε at h'
    rwa [hom.symm_apply_apply] at h'
  choose P hP hPg using happrox
  obtain ⟨Pv, hPvdef⟩ : ∃ Pv : (Fin m → ℝ) → Fin c → ℝ, Pv = fun y j => P j y := ⟨_, rfl⟩
  have hPv : ContDiff ℝ 1 Pv := hPvdef ▸ contDiff_pi.2 hP
  obtain ⟨v, hv, hvP⟩ := Serre.exists_missed_point hmc Pv hPv
    (U := {v | ‖WithLp.toLp 2 v‖ < δ / 16})
    (isOpen_lt (PiLp.continuous_toLp 2 _).norm continuous_const)
    ⟨0, by
      change ‖WithLp.toLp 2 (0 : Fin c → ℝ)‖ < δ / 16
      rw [WithLp.toLp_zero, norm_zero]
      positivity⟩
  obtain ⟨n, hndef⟩ : ∃ n : K → EuclideanSpace ℝ (Fin c),
      n = fun x => WithLp.toLp 2 (Pv (e x) - v) - g x := ⟨_, rfl⟩
  have hn : ContinuousOn n O := by
    rw [hndef]
    refine (Continuous.continuousOn ?_).sub hg
    exact (PiLp.continuous_toLp 2 _).comp ((hPv.continuous.comp he).sub continuous_const)
  have hn8 : ∀ x ∈ C, ‖n x‖ < δ / 8 := by
    intro x hx
    have h₁ : ‖WithLp.toLp 2 (Pv (e x)) - g x‖ ≤ c * ε := by
      obtain ⟨w, hw⟩ : ∃ w, w = WithLp.toLp 2 (Pv (e x)) - g x := ⟨_, rfl⟩
      rw [← hw]
      have hwj (j : Fin c) : ‖w j‖ ≤ ε := by
        have h := hPg j ⟨x, hx⟩
        rw [abs_sub_comm] at h
        rw [hw, hPvdef]
        exact h.le
      refine (show ‖w‖ ≤ ∑ j, ‖w j‖ from ?_).trans
        ((Finset.sum_le_sum fun j _ => hwj j).trans (by simp))
      rw [EuclideanSpace.norm_eq]
      refine (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ =>
        norm_nonneg _)).trans (Real.sqrt_sq (Finset.sum_nonneg fun j _ => norm_nonneg _)).le
    have h₃ : n x = (WithLp.toLp 2 (Pv (e x)) - g x) - WithLp.toLp 2 v := by
      rw [hndef]
      change WithLp.toLp 2 (Pv (e x) - v) - g x = _
      rw [WithLp.toLp_sub]
      abel
    rw [h₃]
    have h₄ : ‖WithLp.toLp 2 v‖ < δ / 16 := hv
    exact (norm_sub_le _ _).trans_lt (by linarith)
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℝ → ℝ, χ = fun r => max 0 (min 1 (2 - 4 * r / δ)) := ⟨_, rfl⟩
  have hχc : Continuous χ := by
    rw [hχdef]
    exact continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_const.mul continuous_id).div_const δ)))
  have hχ01 (r : ℝ) : 0 ≤ χ r ∧ χ r ≤ 1 := by
    rw [hχdef]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ0 (r : ℝ) (hr : δ / 2 ≤ r) : χ r = 0 := by
    rw [hχdef]
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rw [sub_nonpos, le_div_iff₀ hδ0]
    linarith
  have hχ1 (r : ℝ) (hr : r ≤ δ / 4) : χ r = 1 := by
    have h : (1 : ℝ) ≤ 2 - 4 * r / δ := by
      rw [le_sub_comm, div_le_iff₀ hδ0]
      linarith
    rw [hχdef]
    change max 0 (min 1 (2 - 4 * r / δ)) = 1
    rw [min_eq_left h, max_eq_right zero_le_one]
  have hsmall (x : K) (hx : x ∈ O) (h : χ ‖g x‖ ≠ 0) : ‖g x‖ < δ / 2 ∧ x ∈ C := by
    have h1 : ‖g x‖ < δ / 2 := not_le.1 fun hc' => h (hχ0 _ hc')
    exact ⟨h1, hmemC x hx (by linarith)⟩
  have hB : IsClosed (C ∩ (fun x => ‖g x‖) ⁻¹' Iic (δ / 2)) :=
    (hg.norm.mono hCO).preimage_isClosed_of_isClosed hC.isClosed isClosed_Iic
  refine ⟨fun x => χ ‖g x‖ • n x, (hχc.comp_continuousOn hg.norm).smul hn,
    ⟨_, hB, fun x hx => hCO hx.1, fun x hx hxB => ?_⟩, fun x hx t ht0 ht1 hg1 => ?_,
    fun a ha haO => ?_, fun x hx h0 => ?_⟩
  · change χ ‖g x‖ • n x = 0
    by_cases h : χ ‖g x‖ = 0
    · rw [h, zero_smul]
    · obtain ⟨h1, h2⟩ := hsmall x hx h
      exact absurd (show x ∈ C ∩ (fun x => ‖g x‖) ⁻¹' Iic (δ / 2) from ⟨h2, h1.le⟩) hxB
  · change ‖g x + t • χ ‖g x‖ • n x‖ < 1
    by_cases h : χ ‖g x‖ = 0
    · rw [h, zero_smul, smul_zero, add_zero]
      exact hg1
    · obtain ⟨h1, h2⟩ := hsmall x hx h
      have h3 := hn8 x h2
      have h4 : ‖t • χ ‖g x‖ • n x‖ ≤ ‖n x‖ := by
        rw [smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg ht0 (hχ01 _).1)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          ((mul_le_mul ht1 (hχ01 _).2 (hχ01 _).1 zero_le_one).trans_eq (one_mul 1))
      exact (norm_add_le _ _).trans_lt (by linarith)
  · have h : χ ‖g a‖ = 0 := by
      by_contra h
      obtain ⟨h1, h2⟩ := hsmall a haO h
      exact absurd (hδA a ha h2) (by linarith)
    change χ ‖g a‖ • n a = 0
    rw [h, zero_smul]
  · change g x + χ ‖g x‖ • n x = 0 at h0
    rcases le_or_gt ‖g x‖ (δ / 4) with h1 | h1
    · rw [hχ1 _ h1, one_smul] at h0
      have h2 : WithLp.toLp 2 (Pv (e x) - v) = 0 := by
        rw [hndef] at h0
        change g x + (WithLp.toLp 2 (Pv (e x) - v) - g x) = 0 at h0
        rwa [add_sub_cancel] at h0
      exact hvP ⟨e x, sub_eq_zero.1 ((WithLp.toLp_eq_zero 2).1 h2)⟩
    · have h2 : ‖g x‖ = χ ‖g x‖ * ‖n x‖ :=
        (congrArg norm (eq_neg_of_add_eq_zero_left h0)).trans
          ((norm_neg _).trans (by rw [norm_smul, Real.norm_of_nonneg (hχ01 _).1]))
      by_cases h3 : χ ‖g x‖ = 0
      · rw [h3, zero_mul] at h2
        linarith
      · have h4 := hn8 x (hsmall x hx h3).2
        have h5 : χ ‖g x‖ * ‖n x‖ ≤ ‖n x‖ := mul_le_of_le_one_left (norm_nonneg _) (hχ01 _).2
        linarith

theorem exists_homotopy_of_displacement {K : Type*} [TopologicalSpace K]
    (τ : C(S × unitDisc c, X)) (hτ : IsOpenEmbedding τ) (f : C(K, X)) (A : Set K)
    (q : K → S × unitDisc c) (hq : ContinuousOn q (f ⁻¹' range τ))
    (hτq : ∀ x ∈ f ⁻¹' range τ, τ (q x) = f x) (d : K → EuclideanSpace ℝ (Fin c))
    (hd : ContinuousOn d (f ⁻¹' range τ)) (B : Set K) (hB : IsClosed B)
    (hBO : B ⊆ f ⁻¹' range τ) (hdB : ∀ x ∈ f ⁻¹' range τ, x ∉ B → d x = 0)
    (hbound : ∀ x ∈ f ⁻¹' range τ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖(q x).2.1 + t • d x‖ < 1)
    (hdA : ∀ a ∈ A, a ∈ f ⁻¹' range τ → d a = 0)
    (hne : ∀ x ∈ f ⁻¹' range τ, (q x).2.1 + d x ≠ 0) :
    ∃ f' : C(K, X), f.HomotopicRel f' A ∧ ∀ x, f' x ∉ tubeCore τ := by
  obtain ⟨O, hOdef⟩ : ∃ O : Set K, O = f ⁻¹' range τ := ⟨_, rfl⟩
  rw [← hOdef] at hq hτq hd hBO hdB hbound hdA hne
  have hO : IsOpen O := hOdef ▸ hτ.isOpen_range.preimage f.continuous
  have hz (p : I × K) (hp : p.2 ∈ O) :
      (q p.2).2.1 + (p.1 : ℝ) • d p.2 ∈ ball (0 : EuclideanSpace ℝ (Fin c)) 1 :=
    mem_ball_zero_iff.2 (hbound _ hp _ p.1.2.1 p.1.2.2)
  classical
  obtain ⟨H, hHpos, hHneg⟩ : ∃ H : I × K → X,
      (∀ p (h : p.2 ∈ O), H p = τ ((q p.2).1, ⟨_, hz p h⟩)) ∧
        ∀ p : I × K, p.2 ∉ O → H p = f p.2 :=
    ⟨fun p => if h : p.2 ∈ O then τ ((q p.2).1, ⟨_, hz p h⟩) else f p.2,
      fun p h => dite_eq_left h, fun p h => dite_eq_right h⟩
  have hHfix (p : I × K) (h : p.2 ∈ O → (p.1 : ℝ) • d p.2 = 0) : H p = f p.2 := by
    by_cases hp : p.2 ∈ O
    · have e' : (⟨_, hz p hp⟩ : unitDisc c) = (q p.2).2 :=
        Subtype.ext (by
          change (q p.2).2.1 + (p.1 : ℝ) • d p.2 = (q p.2).2.1
          rw [h hp, add_zero])
      rw [hHpos p hp, e', Prod.mk.eta]
      exact hτq _ hp
    · exact hHneg p hp
  have hHc : Continuous H := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2 ∈ O
    · have hU : IsOpen {p : I × K | p.2 ∈ O} := hO.preimage continuous_snd
      refine ContinuousOn.continuousAt (s := {p : I × K | p.2 ∈ O}) ?_ (hU.mem_nhds hp)
      rw [continuousOn_iff_continuous_domRestrict]
      have hr : Continuous fun w : {p : I × K | p.2 ∈ O} => w.1.2 :=
        continuous_snd.comp continuous_subtype_val
      have hqr : Continuous fun w : {p : I × K | p.2 ∈ O} => q w.1.2 :=
        hq.comp_continuous hr fun w => w.2
      have hdr : Continuous fun w : {p : I × K | p.2 ∈ O} => d w.1.2 :=
        hd.comp_continuous hr fun w => w.2
      have hzr : Continuous fun w : {p : I × K | p.2 ∈ O} =>
          (⟨_, hz w.1 w.2⟩ : unitDisc c) :=
        ((continuous_subtype_val.comp (continuous_snd.comp hqr)).add
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).smul
            hdr)).subtype_mk _
      have hpair : Continuous fun w : {p : I × K | p.2 ∈ O} =>
          ((q w.1.2).1, (⟨_, hz w.1 w.2⟩ : unitDisc c)) :=
        (continuous_fst.comp hqr).prodMk hzr
      have e' : (({p : I × K | p.2 ∈ O}).domRestrict H) =
          fun w => τ ((q w.1.2).1, ⟨_, hz w.1 w.2⟩) := funext fun w => hHpos w.1 w.2
      rw [e']
      exact τ.continuous.comp hpair
    · have hpB : p.2 ∉ B := fun h => hp (hBO h)
      have hU : IsOpen {p : I × K | p.2 ∉ B} := hB.isOpen_compl.preimage continuous_snd
      refine (f.continuous.comp continuous_snd).continuousAt.congr
        (Filter.eventuallyEq_of_mem (hU.mem_nhds hpB) fun w hw => (hHfix w fun hwO => ?_).symm)
      rw [hdB _ hwO hw, smul_zero]
  let f' : C(K, X) := ⟨fun x => H (1, x), hHc.comp (continuous_const.prodMk continuous_id)⟩
  have hrel : f.HomotopicRel f' A := by
    refine ⟨{ toFun := H
              continuous_toFun := hHc
              map_zero_left := fun x => hHfix (0, x) fun _ => by
                change (0 : ℝ) • d x = 0
                rw [zero_smul]
              map_one_left := fun x => rfl
              prop' := fun t a ha => hHfix (t, a) fun haO => by
                rw [hdA a ha haO, smul_zero] }⟩
  refine ⟨f', hrel, fun x ⟨s, hs⟩ => ?_⟩
  change τ (s, discCentre c) = H (1, x) at hs
  by_cases hx : x ∈ O
  · rw [hHpos (1, x) hx] at hs
    have h0 : (0 : EuclideanSpace ℝ (Fin c)) = (q x).2.1 + ((1 : I) : ℝ) • d x :=
      congrArg (fun w : S × unitDisc c => w.2.1) (hτ.injective hs)
    rw [Set.Icc.coe_one, one_smul] at h0
    exact hne x hx h0.symm
  · rw [hHneg (1, x) hx] at hs
    exact hx (hOdef ▸ ⟨_, hs⟩)

theorem exists_homotopy_avoiding [CompactSpace S] [T2Space X] {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (τ : C(S × unitDisc c, X)) (hτ : IsOpenEmbedding τ) (e : K → Fin m → ℝ)
    (he : Continuous e) (hei : Injective e) (hmc : m < c) (f : C(K, X)) (A : Set K)
    (hA : IsClosed A) (hfA : ∀ a ∈ A, f a ∉ tubeCore τ) :
    ∃ f' : C(K, X), f.HomotopicRel f' A ∧ ∀ x, f' x ∉ tubeCore τ := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨f, ContinuousMap.HomotopicRel.refl _, fun x ⟨s, _⟩ => hS.elim s⟩
  have : Nonempty (S × unitDisc c) := ⟨(Classical.arbitrary S, discCentre c)⟩
  obtain ⟨q, hq, hτq⟩ : ∃ q : K → S × unitDisc c, ContinuousOn q (f ⁻¹' range τ) ∧
      ∀ x ∈ f ⁻¹' range τ, τ (q x) = f x := by
    let E := hτ.toOpenPartialHomeomorph τ
    refine ⟨fun x => E.symm (f x), E.continuousOn_symm.comp f.continuous.continuousOn
      fun x hx => by rw [hτ.toOpenPartialHomeomorph_target]; exact hx, fun x hx =>
        E.right_inv (by rw [hτ.toOpenPartialHomeomorph_target]; exact hx)⟩
  have hg : ContinuousOn (fun x => (q x).2.1) (f ⁻¹' range τ) :=
    continuous_subtype_val.comp_continuousOn (continuous_snd.comp_continuousOn hq)
  have hC : IsCompact {x | x ∈ f ⁻¹' range τ ∧ ‖(q x).2.1‖ ≤ 1 / 2} := by
    have h : IsCompact {z : unitDisc c | ‖z.1‖ ≤ 1 / 2} := by
      refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
      have e' : Subtype.val '' {z : unitDisc c | ‖z.1‖ ≤ 1 / 2} = closedBall 0 (1 / 2) := by
        ext z
        simp only [mem_image, mem_ofPred_eq, mem_closedBall_zero_iff]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact hw
        · exact fun hz => ⟨⟨z, mem_ball_zero_iff.2 (hz.trans_lt (by norm_num))⟩, hz, rfl⟩
      rw [e']
      exact isCompact_closedBall _ _
    have e' : {x | x ∈ f ⁻¹' range τ ∧ ‖(q x).2.1‖ ≤ 1 / 2} =
        f ⁻¹' (τ '' (univ ×ˢ {z : unitDisc c | ‖z.1‖ ≤ 1 / 2})) := by
      ext x
      constructor
      · exact fun hx => ⟨q x, ⟨mem_univ _, hx.2⟩, hτq x hx.1⟩
      · rintro ⟨p, hp, h'⟩
        have hx : x ∈ f ⁻¹' range τ := ⟨p, h'⟩
        have : p = q x := hτ.injective (h'.trans (hτq x hx).symm)
        rw [this] at hp
        exact ⟨hx, hp.2⟩
    rw [e']
    exact (((isCompact_univ.prod h).image τ.continuous).isClosed.preimage f.continuous).isCompact
  have hAg : ∀ a ∈ A, a ∈ f ⁻¹' range τ → (q a).2.1 ≠ 0 := by
    intro a ha haO h
    refine hfA a ha ⟨(q a).1, ?_⟩
    change τ ((q a).1, discCentre c) = f a
    rw [show discCentre c = (q a).2 from Subtype.ext h.symm, Prod.mk.eta, hτq a haO]
  obtain ⟨d, hd, ⟨B, hB, hBO, hdB⟩, hbound, hdA, hne⟩ :=
    exists_displacement e he hei hmc (f ⁻¹' range τ) (fun x => (q x).2.1) hg hC A hA hAg
  exact exists_homotopy_of_displacement τ hτ f A q hq hτq d hd B hB hBO hdB
    (fun x hx t ht0 ht1 => hbound x hx t ht0 ht1 (mem_ball_zero_iff.1 (q x).2.2)) hdA hne

end Avoid

section Basepoint

variable {X : Type*} [TopologicalSpace X] {i : ℕ}

def cubeRadius (w : Fin i → I) : ℝ := ‖fun j => 2 * (w j : ℝ) - 1‖

lemma continuous_cubeRadius : Continuous (cubeRadius (i := i)) :=
  (continuous_pi fun j => (continuous_const.mul
    (continuous_subtype_val.comp (continuous_apply j))).sub continuous_const).norm

def cubeDilate (a : ℝ) (w : Fin i → I) : Fin i → I :=
  fun j => projIcc 0 1 zero_le_one (1 / 2 + ((w j : ℝ) - 1 / 2) / a)

lemma abs_coordinate_le_one (w : Fin i → I) (j : Fin i) : |2 * (w j : ℝ) - 1| ≤ 1 := by
  have h0 := (w j).2.1
  have h1 := (w j).2.2
  rw [abs_le]
  constructor <;> linarith

lemma cubeRadius_le_one (w : Fin i → I) : cubeRadius w ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => abs_coordinate_le_one w j

lemma cubeRadius_of_boundary (w : Fin i → I) (h : w ∈ Cube.boundary (Fin i)) :
    cubeRadius w = 1 := by
  obtain ⟨j, hj⟩ := h
  refine le_antisymm (cubeRadius_le_one w) ?_
  refine le_trans ?_ (norm_le_pi_norm (fun j => 2 * (w j : ℝ) - 1) j)
  rcases hj with h | h <;> rw [h] <;> norm_num

lemma cubeDilate_mem_boundary [NeZero i] {a : ℝ} (ha : 0 < a) (w : Fin i → I)
    (h : a ≤ cubeRadius w) : cubeDilate a w ∈ Cube.boundary (Fin i) := by
  obtain ⟨j, hj⟩ : ∃ j, a ≤ |2 * (w j : ℝ) - 1| := by
    by_contra! hc
    exact not_lt.2 h ((pi_norm_lt_iff ha).2 hc)
  refine ⟨j, ?_⟩
  rcases le_abs.1 hj with h1 | h1
  · right
    refine projIcc_of_right_le _ ?_
    have h2 : a / 2 ≤ (w j : ℝ) - 1 / 2 := by linarith
    have h3 : (1 : ℝ) / 2 ≤ ((w j : ℝ) - 1 / 2) / a := by
      rw [le_div_iff₀ ha]
      linarith
    linarith
  · left
    refine projIcc_of_le_left _ ?_
    have h3 : ((w j : ℝ) - 1 / 2) / a ≤ -(1 / 2) := by
      rw [div_le_iff₀ ha]
      linarith
    linarith

lemma cubeDilate_one (w : Fin i → I) : cubeDilate 1 w = w := by
  funext j
  change projIcc 0 1 zero_le_one (1 / 2 + ((w j : ℝ) - 1 / 2) / 1) = w j
  rw [div_one, add_sub_cancel, projIcc_val]

lemma continuous_glued_cube [NeZero i] {Z : Type*} [TopologicalSpace Z] (a : Z → ℝ)
    (ha : Continuous a) (ha0 : ∀ z, 0 < a z) (g : Z × (Fin i → I) → X) (hg : Continuous g)
    (φ : Z × ℝ → X) (hφ : Continuous φ)
    (h : ∀ z, ∀ v ∈ Cube.boundary (Fin i), g (z, v) = φ (z, a z)) :
    Continuous fun p : Z × (Fin i → I) =>
      if cubeRadius p.2 ≤ a p.1 then g (p.1, cubeDilate (a p.1) p.2)
      else φ (p.1, cubeRadius p.2) := by
  refine continuous_if_le (continuous_cubeRadius.comp continuous_snd) (ha.comp continuous_fst)
    (Continuous.continuousOn ?_) (Continuous.continuousOn ?_) fun p hp => ?_
  · refine hg.comp (continuous_fst.prodMk (continuous_pi fun j => ?_))
    refine continuous_projIcc.comp (continuous_const.add (Continuous.div ?_
      (ha.comp continuous_fst) fun p => (ha0 p.1).ne'))
    exact (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)).sub
      continuous_const
  · exact hφ.comp (continuous_fst.prodMk (continuous_cubeRadius.comp continuous_snd))
  · change cubeRadius p.2 = a p.1 at hp
    rw [h p.1 _ (cubeDilate_mem_boundary (ha0 _) _ hp.ge), hp]

lemma continuous_collar_cube [NeZero i] {a : ℝ} (ha : 0 < a) (g : C(Fin i → I, X)) (ψ : C(ℝ, X))
    (hψ : ∀ v ∈ Cube.boundary (Fin i), g v = ψ a) :
    Continuous fun w : Fin i → I =>
      if cubeRadius w ≤ a then g (cubeDilate a w) else ψ (cubeRadius w) := by
  refine continuous_if_le continuous_cubeRadius continuous_const
    (Continuous.continuousOn ?_) (Continuous.continuousOn ?_) fun w hw => ?_
  · refine g.continuous.comp (continuous_pi fun j => ?_)
    refine continuous_projIcc.comp (continuous_const.add (Continuous.div_const ?_ a))
    exact (continuous_subtype_val.comp (continuous_apply j)).sub continuous_const
  · exact ψ.continuous.comp continuous_cubeRadius
  · rw [hψ _ (cubeDilate_mem_boundary ha _ hw.ge), hw]

lemma cubeRadius_dilate_half (w : Fin i → I) (h : cubeRadius w ≤ 1 / 2) :
    cubeRadius (cubeDilate (1 / 2) w) = 2 * cubeRadius w ∧
      ∀ a : ℝ, cubeDilate a (cubeDilate (1 / 2) w) = cubeDilate (a / 2) w := by
  have hj (j : Fin i) : (cubeDilate (1 / 2) w j : ℝ) = 2 * (w j : ℝ) - 1 / 2 := by
    have h1 : |2 * (w j : ℝ) - 1| ≤ 1 / 2 :=
      (norm_le_pi_norm (fun j => 2 * (w j : ℝ) - 1) j).trans h
    rw [abs_le] at h1
    have e : (1 : ℝ) / 2 + ((w j : ℝ) - 1 / 2) / (1 / 2) = 2 * (w j : ℝ) - 1 / 2 := by ring
    change (projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + ((w j : ℝ) - 1 / 2) / (1 / 2)) : ℝ) = _
    rw [e, projIcc_of_mem]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  constructor
  · have e : (fun j => 2 * (cubeDilate (1 / 2) w j : ℝ) - 1) =
        (2 : ℝ) • fun j => 2 * (w j : ℝ) - 1 := by
      funext j
      rw [Pi.smul_apply, smul_eq_mul, hj]
      ring
    rw [cubeRadius, e, norm_smul, Real.norm_of_nonneg zero_le_two]
    rfl
  · intro a
    funext j
    change projIcc 0 1 zero_le_one (1 / 2 + ((cubeDilate (1 / 2) w j : ℝ) - 1 / 2) / a) =
      projIcc 0 1 zero_le_one (1 / 2 + ((w j : ℝ) - 1 / 2) / (a / 2))
    rw [hj]
    congr 1
    rw [div_div_eq_mul_div]
    ring

lemma homotopicRel_collar [NeZero i] {x y : X} (γ : Path y x) (g L P : C(Fin i → I, X))
    (hg : ∀ v ∈ Cube.boundary (Fin i), g v = y)
    (hL : ∀ w, L w = if cubeRadius w ≤ 1 / 2 then g (cubeDilate (1 / 2) w)
      else γ.extend (2 * cubeRadius w - 1))
    (hP : ∀ w, P w = if cubeRadius w ≤ 1 / 2 then L (cubeDilate (1 / 2) w)
      else γ.extend (2 - 2 * cubeRadius w)) :
    g.HomotopicRel P (Cube.boundary (Fin i)) := by
  obtain ⟨a, hadef⟩ : ∃ a : I → ℝ, a = fun s : I => 1 / 4 + 3 * (s : ℝ) / 4 := ⟨_, rfl⟩
  have ha : Continuous a := by
    rw [hadef]
    fun_prop
  have ha0 (s : I) : 0 < a s := by
    have := s.2.1
    rw [hadef]
    change 0 < 1 / 4 + 3 * (s : ℝ) / 4
    positivity
  have ha1 (s : I) : a s ≤ 1 := by
    have := s.2.2
    rw [hadef]
    change 1 / 4 + 3 * (s : ℝ) / 4 ≤ 1
    linarith
  have hφ : Continuous fun p : I × ℝ =>
      γ.extend (min (4 * (p.2 - a p.1)) (2 * (1 - p.2))) := γ.continuous_extend.comp
    ((continuous_const.mul (continuous_snd.sub (ha.comp continuous_fst))).min
      (continuous_const.mul (continuous_const.sub continuous_snd)))
  have hG := continuous_glued_cube (i := i) a ha ha0 (fun p => g p.2)
    (g.continuous.comp continuous_snd)
    (fun p => γ.extend (min (4 * (p.2 - a p.1)) (2 * (1 - p.2)))) hφ fun s v hv => by
      change g v = γ.extend (min (4 * (a s - a s)) (2 * (1 - a s)))
      have := ha1 s
      rw [hg v hv, sub_self, mul_zero, min_eq_left (by linarith), γ.extend_zero]
  obtain ⟨G, hGdef⟩ : ∃ G : I × (Fin i → I) → X, G = fun p =>
      if cubeRadius p.2 ≤ a p.1 then g (cubeDilate (a p.1) p.2)
      else γ.extend (min (4 * (cubeRadius p.2 - a p.1)) (2 * (1 - cubeRadius p.2))) :=
    ⟨_, rfl⟩
  have hGc : Continuous G := hGdef ▸ hG
  have hGb (s : I) (w : Fin i → I) (hw : w ∈ Cube.boundary (Fin i)) : G (s, w) = g w := by
    have h1 := cubeRadius_of_boundary w hw
    rw [hGdef]
    change (if cubeRadius w ≤ a s then g (cubeDilate (a s) w)
      else γ.extend (min (4 * (cubeRadius w - a s)) (2 * (1 - cubeRadius w)))) = g w
    split_ifs with h2
    · rw [hg _ (cubeDilate_mem_boundary (ha0 s) w (h1 ▸ ha1 s)), hg w hw]
    · have := ha1 s
      rw [h1, sub_self, mul_zero, min_eq_right (by linarith), γ.extend_zero, hg w hw]
  have hG1 (w : Fin i → I) : G (1, w) = g w := by
    have e : a 1 = 1 := by
      rw [hadef]
      change 1 / 4 + 3 * ((1 : I) : ℝ) / 4 = 1
      rw [Set.Icc.coe_one]
      norm_num
    rw [hGdef]
    change (if cubeRadius w ≤ a 1 then g (cubeDilate (a 1) w) else _) = g w
    rw [e, ite_eq_left (cubeRadius_le_one w), cubeDilate_one]
  have hG0 (w : Fin i → I) : G (0, w) = P w := by
    have e : a 0 = 1 / 4 := by
      rw [hadef]
      change 1 / 4 + 3 * ((0 : I) : ℝ) / 4 = 1 / 4
      rw [Set.Icc.coe_zero]
      norm_num
    rw [hGdef]
    change (if cubeRadius w ≤ a 0 then g (cubeDilate (a 0) w)
      else γ.extend (min (4 * (cubeRadius w - a 0)) (2 * (1 - cubeRadius w)))) = P w
    rw [e, hP]
    by_cases h2 : cubeRadius w ≤ 1 / 2
    · obtain ⟨hr, hd⟩ := cubeRadius_dilate_half w h2
      rw [ite_eq_left h2, hL, hr, hd, show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num]
      by_cases h3 : cubeRadius w ≤ 1 / 4
      · rw [ite_eq_left h3, ite_eq_left (by linarith)]
      · rw [ite_eq_right h3, ite_eq_right (by intro h; exact h3 (by linarith))]
        congr 1
        rw [min_eq_left (by linarith)]
        ring
    · rw [ite_eq_right h2, ite_eq_right (by intro h; exact h2 (by linarith))]
      congr 1
      rw [min_eq_right (by linarith)]
      ring
  have h : P.HomotopicRel g (Cube.boundary (Fin i)) :=
    ⟨{ toFun := G
       continuous_toFun := hGc
       map_zero_left := hG0
       map_one_left := hG1
       prop' := fun s w hw => (hGb s w hw).trans ((hGb 0 w hw).symm.trans (hG0 w)) }⟩
  exact h.symm

lemma homotopicRel_inner {x y : X} (γ : Path y x) [NeZero i] (L P R : C(Fin i → I, X))
    (hLb : ∀ v ∈ Cube.boundary (Fin i), L v = x)
    (hH : L.HomotopicRel (ContinuousMap.const _ x) (Cube.boundary (Fin i)))
    (hP : ∀ w, P w = if cubeRadius w ≤ 1 / 2 then L (cubeDilate (1 / 2) w)
      else γ.extend (2 - 2 * cubeRadius w))
    (hR : ∀ w, R w = γ.extend (min 1 (2 - 2 * cubeRadius w))) :
    P.HomotopicRel R (Cube.boundary (Fin i)) := by
  obtain ⟨H⟩ := hH
  have hHb : ∀ (t : I), ∀ v ∈ Cube.boundary (Fin i), H (t, v) = x := fun t v hv =>
    (H.eq_fst t hv).trans (hLb v hv)
  have hM := continuous_glued_cube (i := i) (Z := I) (fun _ => 1 / 2) continuous_const
    (fun _ => by norm_num) (fun p => H (p.1, p.2)) (map_continuous H)
    (fun p => γ.extend (2 - 2 * p.2))
    (γ.continuous_extend.comp (continuous_const.sub (continuous_const.mul continuous_snd)))
    fun t v hv => by
      change H (t, v) = γ.extend (2 - 2 * (1 / 2))
      rw [hHb t v hv, show (2 : ℝ) - 2 * (1 / 2) = 1 by norm_num, γ.extend_one]
  obtain ⟨M, hMdef⟩ : ∃ M : I × (Fin i → I) → X, M = fun p => if cubeRadius p.2 ≤ 1 / 2
      then H (p.1, cubeDilate (1 / 2) p.2) else γ.extend (2 - 2 * cubeRadius p.2) := ⟨_, rfl⟩
  have hMc : Continuous M := hMdef ▸ hM
  have h0 (w : Fin i → I) : M (0, w) = P w := by
    rw [hMdef, hP]
    change (if cubeRadius w ≤ 1 / 2 then H (0, cubeDilate (1 / 2) w) else _) = _
    rw [H.apply_zero]
  have h1 (w : Fin i → I) : M (1, w) = R w := by
    rw [hMdef, hR]
    change (if cubeRadius w ≤ 1 / 2 then H (1, cubeDilate (1 / 2) w)
      else γ.extend (2 - 2 * cubeRadius w)) = γ.extend (min 1 (2 - 2 * cubeRadius w))
    rw [H.apply_one]
    split_ifs with h2
    · rw [min_eq_left (by linarith), γ.extend_one]
      rfl
    · rw [min_eq_right (by linarith)]
  have hMb (t : I) (w : Fin i → I) (hw : w ∈ Cube.boundary (Fin i)) : M (t, w) = P w := by
    have h2 := cubeRadius_of_boundary w hw
    rw [hMdef, hP]
    change (if cubeRadius w ≤ 1 / 2 then _ else γ.extend (2 - 2 * cubeRadius w)) = _
    rw [h2, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
  exact ⟨{ toFun := M
           continuous_toFun := hMc
           map_zero_left := h0
           map_one_left := h1
           prop' := hMb }⟩

lemma homotopicRel_retract_collar {x y : X} (γ : Path y x) (R : C(Fin i → I, X))
    (hR : ∀ w, R w = γ.extend (min 1 (2 - 2 * cubeRadius w))) :
    R.HomotopicRel (ContinuousMap.const _ y) (Cube.boundary (Fin i)) := by
  obtain ⟨N, hNdef⟩ : ∃ N : I × (Fin i → I) → X,
      N = fun p => γ.extend ((1 - (p.1 : ℝ)) * min 1 (2 - 2 * cubeRadius p.2)) := ⟨_, rfl⟩
  have hNc : Continuous N := hNdef ▸ γ.continuous_extend.comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_const.min (continuous_const.sub (continuous_const.mul
        (continuous_cubeRadius.comp continuous_snd)))))
  have h0 (w : Fin i → I) : N (0, w) = R w := by
    rw [hNdef, hR]
    change γ.extend ((1 - ((0 : I) : ℝ)) * _) = γ.extend _
    rw [Set.Icc.coe_zero, sub_zero, one_mul]
  have h1 (w : Fin i → I) : N (1, w) = y := by
    rw [hNdef]
    change γ.extend ((1 - ((1 : I) : ℝ)) * _) = y
    rw [Set.Icc.coe_one, sub_self, zero_mul, γ.extend_zero]
  have hb (t : I) (w : Fin i → I) (hw : w ∈ Cube.boundary (Fin i)) : N (t, w) = R w := by
    have h2 := cubeRadius_of_boundary w hw
    rw [hNdef, hR]
    change γ.extend ((1 - (t : ℝ)) * min 1 (2 - 2 * cubeRadius w)) =
      γ.extend (min 1 (2 - 2 * cubeRadius w))
    rw [h2, show (2 : ℝ) - 2 * 1 = 0 by norm_num, min_eq_right zero_le_one, mul_zero]
  exact ⟨{ toFun := N
           continuous_toFun := hNc
           map_zero_left := h0
           map_one_left := h1
           prop' := hb }⟩

theorem subsingleton_homotopyGroup_of_joined {x y : X} (h : Joined y x) (hi : 0 < i)
    [Subsingleton (HomotopyGroup.Pi i X x)] : Subsingleton (HomotopyGroup.Pi i X y) := by
  have : NeZero i := ⟨hi.ne'⟩
  obtain ⟨γ⟩ := h
  have key : ∀ g : Ω^ (Fin i) X y, GenLoop.Homotopic g GenLoop.const := by
    intro g
    have hg : ∀ v ∈ Cube.boundary (Fin i), g.1 v = y := g.2
    obtain ⟨ψ, hψ⟩ : ∃ ψ : C(ℝ, X), ∀ r, ψ r = γ.extend (2 * r - 1) :=
      ⟨⟨_, γ.continuous_extend.comp ((continuous_const.mul continuous_id).sub
        continuous_const)⟩, fun _ => rfl⟩
    have hLc : Continuous fun w : Fin i → I =>
        if cubeRadius w ≤ 1 / 2 then g.1 (cubeDilate (1 / 2) w)
        else γ.extend (2 * cubeRadius w - 1) := by
      have h := continuous_collar_cube (i := i) (a := 1 / 2) (by norm_num) g.1 ψ fun v hv => by
          rw [hg v hv, hψ, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, γ.extend_zero]
      simpa only [hψ] using h
    obtain ⟨L, hL⟩ : ∃ L : C(Fin i → I, X), ∀ w, L w =
        if cubeRadius w ≤ 1 / 2 then g.1 (cubeDilate (1 / 2) w)
        else γ.extend (2 * cubeRadius w - 1) := ⟨⟨_, hLc⟩, fun _ => rfl⟩
    have hLb : ∀ w ∈ Cube.boundary (Fin i), L w = x := fun w hw => by
      rw [hL, cubeRadius_of_boundary w hw, ite_eq_right (by norm_num),
        show (2 : ℝ) * 1 - 1 = 1 by norm_num, γ.extend_one]
    have hH : L.HomotopicRel (ContinuousMap.const _ x) (Cube.boundary (Fin i)) :=
      Quotient.exact (Subsingleton.elim (α := HomotopyGroup.Pi i X x)
        ⟦(⟨L, hLb⟩ : Ω^ (Fin i) X x)⟧ ⟦GenLoop.const⟧)
    obtain ⟨ψ', hψ'⟩ : ∃ ψ : C(ℝ, X), ∀ r, ψ r = γ.extend (2 - 2 * r) :=
      ⟨⟨_, γ.continuous_extend.comp (continuous_const.sub
        (continuous_const.mul continuous_id))⟩, fun _ => rfl⟩
    have hPc : Continuous fun w : Fin i → I =>
        if cubeRadius w ≤ 1 / 2 then L (cubeDilate (1 / 2) w)
        else γ.extend (2 - 2 * cubeRadius w) := by
      have h := continuous_collar_cube (i := i) (a := 1 / 2) (by norm_num) L ψ' fun v hv => by
          rw [hLb v hv, hψ', show (2 : ℝ) - 2 * (1 / 2) = 1 by norm_num, γ.extend_one]
      simpa only [hψ'] using h
    obtain ⟨P, hP⟩ : ∃ P : C(Fin i → I, X), ∀ w, P w =
        if cubeRadius w ≤ 1 / 2 then L (cubeDilate (1 / 2) w)
        else γ.extend (2 - 2 * cubeRadius w) := ⟨⟨_, hPc⟩, fun _ => rfl⟩
    have hRc : Continuous fun w : Fin i → I => γ.extend (min 1 (2 - 2 * cubeRadius w)) :=
      γ.continuous_extend.comp (continuous_const.min
        (continuous_const.sub (continuous_const.mul continuous_cubeRadius)))
    obtain ⟨R, hR⟩ : ∃ R : C(Fin i → I, X), ∀ w, R w =
        γ.extend (min 1 (2 - 2 * cubeRadius w)) := ⟨⟨_, hRc⟩, fun _ => rfl⟩
    exact (homotopicRel_collar γ g.1 L P hg hL hP).trans
      ((homotopicRel_inner γ L P R hLb hH hP hR).trans (homotopicRel_retract_collar γ R hR))
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact Quotient.sound ((key a).trans (key b).symm)

end Basepoint

section Surgery

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] {S' : Type*} [TopologicalSpace S']
  [CompactSpace S'] {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [T2Space X] [T2Space Y] {c c' : ℕ} (τ : C(S × unitDisc c, X))
  (τ' : C(S' × unitDisc c', Y)) (old : C(((tubeCore τ)ᶜ : Set X), Y))

omit [CompactSpace S] [CompactSpace S'] [T2Space X] [T2Space Y] in
lemma exists_lift_of_avoiding (hold : IsOpenEmbedding old) (hrange : range old = (tubeCore τ')ᶜ)
    {K : Type*} [TopologicalSpace K] (f : C(K, Y)) (hf : ∀ x, f x ∉ tubeCore τ') :
    ∃ f₀ : C(K, ((tubeCore τ)ᶜ : Set X)), ∀ x, old (f₀ x) = f x := by
  let h := hold.isEmbedding.toHomeomorph
  have hmem (x : K) : f x ∈ range old := hrange ▸ hf x
  refine ⟨⟨fun x => h.symm ⟨f x, hmem x⟩, h.symm.continuous.comp (f.continuous.subtype_mk _)⟩,
    fun x => ?_⟩
  exact congrArg Subtype.val (h.apply_symm_apply ⟨f x, hmem x⟩)

omit [T2Space Y] in
lemma joined_old (hτ : IsOpenEmbedding τ) (hc : 1 < c) [PathConnectedSpace X]
    (a b : ((tubeCore τ)ᶜ : Set X)) : Joined (old a) (old b) := by
  obtain ⟨p⟩ := PathConnectedSpace.joined a.1 b.1
  have he : Continuous fun t : I => fun _ : Fin 1 => (t : ℝ) :=
    continuous_pi fun _ => continuous_subtype_val
  have hei : Injective fun t : I => fun _ : Fin 1 => (t : ℝ) := fun t t' h =>
    Subtype.ext (congrFun h 0)
  obtain ⟨p', hrel, hav⟩ := exists_homotopy_avoiding τ hτ _ he hei hc p.toContinuousMap {0, 1}
    (Set.toFinite _).isClosed (by
      rintro t (rfl | rfl)
      · change p 0 ∉ tubeCore τ
        rw [p.source]
        exact a.2
      · change p 1 ∉ tubeCore τ
        rw [p.target]
        exact b.2)
  obtain ⟨H⟩ := hrel
  have h0 : p' 0 = a.1 := (H.fst_eq_snd (mem_insert _ _)).symm.trans p.source
  have h1 : p' 1 = b.1 :=
    (H.fst_eq_snd (mem_insert_of_mem _ (mem_singleton _))).symm.trans p.target
  have hc' : Continuous fun t => old ⟨p' t, hav t⟩ :=
    old.continuous.comp (p'.continuous.subtype_mk _)
  exact ⟨⟨⟨_, hc'⟩, congrArg old (Subtype.ext h0), congrArg old (Subtype.ext h1)⟩⟩

lemma subsingleton_homotopyGroup_old (hτ : IsOpenEmbedding τ) (hτ' : IsOpenEmbedding τ')
    (hold : IsOpenEmbedding old) (hrange : range old = (tubeCore τ')ᶜ) {i : ℕ} (hi : i + 1 < c)
    (hi' : i < c') (x₀ : ((tubeCore τ)ᶜ : Set X)) [Subsingleton (HomotopyGroup.Pi i X x₀.1)] :
    Subsingleton (HomotopyGroup.Pi i Y (old x₀)) := by
  have key : ∀ g : Ω^ (Fin i) Y (old x₀), GenLoop.Homotopic g GenLoop.const := by
    intro g
    have he : Continuous fun w : Fin i → I => fun j => (w j : ℝ) :=
      continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)
    have hei : Injective fun w : Fin i → I => fun j => (w j : ℝ) := fun a b h =>
      funext fun j => Subtype.ext (congrFun h j)
    have hbd : IsClosed (Cube.boundary (Fin i)) := Serre.isClosed_cubeBoundary i
    have hx₀ : old x₀ ∉ tubeCore τ' := by
      have h : old x₀ ∈ range old := mem_range_self _
      rwa [hrange] at h
    obtain ⟨g', hrel, hav⟩ := exists_homotopy_avoiding τ' hτ' _ he hei hi' g.1
      (Cube.boundary (Fin i)) hbd fun w hw => by
        rw [g.2 w hw]
        exact hx₀
    obtain ⟨g₀, hg₀⟩ := exists_lift_of_avoiding τ τ' old hold hrange g' hav
    have hg'b : ∀ w ∈ Cube.boundary (Fin i), g' w = old x₀ := by
      intro w hw
      obtain ⟨H⟩ := hrel
      exact (H.fst_eq_snd hw).symm.trans (g.2 w hw)
    have hg₀b : ∀ w ∈ Cube.boundary (Fin i), g₀ w = x₀ := fun w hw =>
      hold.injective ((hg₀ w).trans (hg'b w hw))
    let g₁ : Ω^ (Fin i) X x₀.1 :=
      ⟨⟨fun w => (g₀ w).1, continuous_subtype_val.comp g₀.continuous⟩, fun w hw =>
        congrArg Subtype.val (hg₀b w hw)⟩
    obtain ⟨H⟩ : GenLoop.Homotopic g₁ GenLoop.const :=
      Quotient.exact (Subsingleton.elim (α := HomotopyGroup.Pi i X x₀.1) ⟦g₁⟧ ⟦GenLoop.const⟧)
    obtain ⟨e', he'def⟩ : ∃ e' : I × (Fin i → I) → Fin (i + 1) → ℝ,
        e' = fun p => Fin.cons (p.1 : ℝ) fun j => (p.2 j : ℝ) := ⟨_, rfl⟩
    have he' : Continuous e' := he'def ▸ Continuous.finCons
      (continuous_subtype_val.comp continuous_fst) (he.comp continuous_snd)
    have hei' : Injective e' := by
      intro a b h
      rw [he'def] at h
      obtain ⟨h1, h2⟩ := Fin.cons_inj.1 h
      exact Prod.ext (Subtype.ext h1) (hei h2)
    obtain ⟨A, hAdef⟩ : ∃ A : Set (I × (Fin i → I)),
        A = {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Cube.boundary (Fin i)} := ⟨_, rfl⟩
    have hA : IsClosed A := hAdef ▸ (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union (hbd.preimage continuous_snd))
    have hHA : ∀ p ∈ A, H p ∉ tubeCore τ := by
      rintro ⟨t, w⟩ hp
      rw [hAdef] at hp
      rcases hp with h | h | h
      · obtain rfl : t = 0 := h
        rw [H.apply_zero]
        exact (g₀ w).2
      · obtain rfl : t = 1 := h
        rw [H.apply_one]
        exact x₀.2
      · rw [H.eq_fst t h]
        exact (g₀ w).2
    obtain ⟨H', hrel', hav'⟩ := exists_homotopy_avoiding τ hτ e' he' hei' hi H.toContinuousMap
      A hA hHA
    obtain ⟨G⟩ := hrel'
    have hH'A : ∀ p ∈ A, H' p = H p := fun p hp => (G.fst_eq_snd hp).symm
    have h₂ : g'.HomotopicRel (GenLoop.const : Ω^ (Fin i) Y (old x₀)).1
        (Cube.boundary (Fin i)) := by
      have hc' : Continuous fun p : I × (Fin i → I) => old ⟨H' p, hav' p⟩ :=
        old.continuous.comp (H'.continuous.subtype_mk _)
      have h0 (w : Fin i → I) : old ⟨H' (0, w), hav' _⟩ = g' w := by
        refine Eq.trans (congrArg old (Subtype.ext ?_)) (hg₀ w)
        exact (hH'A (0, w) (hAdef ▸ Or.inl rfl)).trans (H.apply_zero w)
      have h1 (w : Fin i → I) : old ⟨H' (1, w), hav' _⟩ = old x₀ := by
        refine congrArg old (Subtype.ext ?_)
        exact (hH'A (1, w) (hAdef ▸ Or.inr (Or.inl rfl))).trans (H.apply_one w)
      have hb (t : I) (w : Fin i → I) (hw : w ∈ Cube.boundary (Fin i)) :
          old ⟨H' (t, w), hav' _⟩ = g' w := by
        rw [hg'b w hw]
        refine congrArg old (Subtype.ext ?_)
        exact (hH'A (t, w) (hAdef ▸ Or.inr (Or.inr hw))).trans
          ((H.eq_fst t hw).trans (g₁.2 w hw))
      exact ⟨{ toFun := fun p => old ⟨H' p, hav' p⟩
               continuous_toFun := hc'
               map_zero_left := h0
               map_one_left := h1
               prop' := hb }⟩
    exact hrel.trans h₂
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact Quotient.sound ((key a).trans (key b).symm)

section Tube

variable {d q m : ℕ} {V W : CompactManifold.{u} (manifoldModel d)} {T : SurgeryTube V q m}

def surgeryCore (T : SurgeryTube V q m) : C(HandleSphere q × unitDisc (m + 1), V) :=
  ⟨fun p => T.toFun (p.1, p.2.1), T.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩

theorem isOpenEmbedding_surgeryCore (T : SurgeryTube V q m) : IsOpenEmbedding (surgeryCore T) :=
  T.isSmoothOpenEmbedding.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap isOpen_ball.isOpenEmbedding_subtypeVal)

def surgeryBelt (s : Surgery T W) : C(HandleSphere (m + 1) × unitDisc q, W) :=
  ⟨fun p => s.new (p.2, p.1), s.new_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
    (continuous_snd.prodMk continuous_fst)⟩

theorem isOpenEmbedding_surgeryBelt (s : Surgery T W) : IsOpenEmbedding (surgeryBelt s) :=
  s.new_isSmoothOpenEmbedding.isOpenEmbedding.comp
    (Homeomorph.prodComm (HandleSphere (m + 1)) (unitDisc q)).isOpenEmbedding

def surgeryOld (s : Surgery T W) : C(((tubeCore (surgeryCore T))ᶜ : Set V), W) :=
  ⟨fun a => s.old ⟨a.1, a.2⟩, s.old_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
    (continuous_subtype_val.subtype_mk _)⟩

theorem isOpenEmbedding_surgeryOld (s : Surgery T W) : IsOpenEmbedding (surgeryOld s) := by
  have h : IsOpenEmbedding fun a : ((tubeCore (surgeryCore T))ᶜ : Set V) =>
      (⟨a.1, a.2⟩ : T.complement) :=
    (Homeomorph.setCongr (show ((tubeCore (surgeryCore T))ᶜ : Set V) = (T.complement : Set V) from
      rfl)).isOpenEmbedding
  exact s.old_isSmoothOpenEmbedding.isOpenEmbedding.comp h

theorem range_surgeryOld (s : Surgery T W) :
    range (surgeryOld s) = (tubeCore (surgeryBelt s))ᶜ := by
  have hTo := T.isSmoothOpenEmbedding.isOpenEmbedding
  ext w
  constructor
  · rintro ⟨a, rfl⟩ ⟨y, hy⟩
    exact ((s.old_eq_new ⟨a.1, a.2⟩ (discCentre q) y).1 hy.symm).1 rfl
  · intro hw
    have hc : w ∈ range s.old ∪ range s.new := s.covers ▸ mem_univ w
    rcases hc with ⟨a, rfl⟩ | ⟨⟨x, y⟩, rfl⟩
    · exact ⟨⟨a.1, a.2⟩, rfl⟩
    have hx : (x : EuclideanSpace ℝ (Fin q)) ≠ 0 := fun h => hw ⟨y, by
      change s.new (discCentre q, y) = s.new (x, y)
      rw [show discCentre q = x from Subtype.ext h.symm]⟩
    have hn : ‖(x : EuclideanSpace ℝ (Fin q))‖ ≠ 0 := norm_ne_zero_iff.2 hx
    let dir : HandleSphere q := ⟨‖(x : EuclideanSpace ℝ (Fin q))‖⁻¹ •
        (x : EuclideanSpace ℝ (Fin q)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
    have hy : ‖(x : EuclideanSpace ℝ (Fin q))‖ • (y : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 :=
      smul_ne_zero hn
        (norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 y.2]; exact one_ne_zero))
    have ha : T.toFun (dir, ‖(x : EuclideanSpace ℝ (Fin q))‖ •
        (y : EuclideanSpace ℝ (Fin (m + 1)))) ∈ T.complement := by
      rintro ⟨a, ha⟩
      exact hy (congrArg Prod.snd (hTo.injective ha)).symm
    exact ⟨⟨_, ha⟩, (s.old_eq_new ⟨_, ha⟩ x y).2
      ⟨hx, dir, (smul_inv_smul₀ hn _).symm, rfl⟩⟩

theorem pathConnectedSpace_of_surgery [PathConnectedSpace V] (hq : 1 ≤ q) (hm : 1 ≤ m)
    (s : Surgery T W) : PathConnectedSpace W := by
  obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
  have hTo := T.isSmoothOpenEmbedding.isOpenEmbedding
  have h01 (b : ℕ) : (EuclideanSpace.single (0 : Fin (b + 1)) (1 : ℝ)) 0 = 1 :=
    Pi.single_eq_same (M := fun _ : Fin (b + 1) => ℝ) 0 1
  have hne : Nonempty ((tubeCore (surgeryCore T))ᶜ : Set V) := by
    let dir : HandleSphere (a + 1) := ⟨EuclideanSpace.single 0 1, by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
    refine ⟨⟨T.toFun (dir, EuclideanSpace.single 0 1), fun ⟨b, hb⟩ => ?_⟩⟩
    have := congrArg (fun p : HandleSphere (a + 1) × EuclideanSpace ℝ (Fin (m + 1)) => p.2 0)
      (hTo.injective hb)
    exact zero_ne_one (this.trans (h01 m))
  have hbelt : ∀ w : W, ∃ b, Joined w (surgeryOld s b) := by
    intro w
    by_cases hw : w ∈ tubeCore (surgeryBelt s)
    · obtain ⟨y, rfl⟩ := hw
      obtain ⟨e₁, he₁def⟩ : ∃ e₁ : EuclideanSpace ℝ (Fin (a + 1)),
          e₁ = (1 / 2 : ℝ) • EuclideanSpace.single 0 1 := ⟨_, rfl⟩
      have h02 : e₁ 0 = 1 / 2 := by
        rw [he₁def]
        change (1 / 2 : ℝ) * (EuclideanSpace.single (0 : Fin (a + 1)) (1 : ℝ)) 0 = 1 / 2
        rw [h01 a, mul_one]
      have he₁ : e₁ ∈ ball (0 : EuclideanSpace ℝ (Fin (a + 1))) 1 := by
        rw [mem_ball_zero_iff, he₁def, norm_smul, PiLp.norm_single]
        norm_num
      have hmem (t : I) : (t : ℝ) • e₁ ∈ ball (0 : EuclideanSpace ℝ (Fin (a + 1))) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt (mem_ball_zero_iff.1 he₁)
      have hgood : surgeryBelt s (y, ⟨e₁, he₁⟩) ∈ range (surgeryOld s) := by
        rw [range_surgeryOld]
        rintro ⟨y', hy'⟩
        have := congrArg (fun p : HandleSphere (m + 1) × unitDisc (a + 1) => p.2.1 0)
          ((isOpenEmbedding_surgeryBelt s).injective hy')
        change (0 : ℝ) = e₁ 0 at this
        rw [h02] at this
        norm_num at this
      obtain ⟨b, hb⟩ := hgood
      have hc : Continuous fun t : I => surgeryBelt s (y, ⟨(t : ℝ) • e₁, hmem t⟩) :=
        (surgeryBelt s).continuous.comp (continuous_const.prodMk
          ((continuous_subtype_val.smul continuous_const).subtype_mk _))
      refine ⟨b, hb ▸ ⟨⟨⟨_, hc⟩, ?_, ?_⟩⟩⟩
      · exact congrArg (fun z => surgeryBelt s (y, z)) (Subtype.ext (zero_smul ℝ _))
      · exact congrArg (fun z => surgeryBelt s (y, z)) (Subtype.ext (one_smul ℝ _))
    · have h : w ∈ range (surgeryOld s) := (range_surgeryOld s).ge hw
      obtain ⟨b, rfl⟩ := h
      exact ⟨b, Joined.refl _⟩
  refine ⟨hne.map (surgeryOld s), fun w w' => ?_⟩
  obtain ⟨b, hb⟩ := hbelt w
  obtain ⟨b', hb'⟩ := hbelt w'
  exact hb.trans ((joined_old (surgeryCore T) (surgeryOld s) (isOpenEmbedding_surgeryCore T)
    (by omega) b b').trans hb'.symm)

theorem subsingleton_homotopyGroup_surgery [PathConnectedSpace V] (hq : 1 ≤ q) (hm : 1 ≤ m)
    (s : Surgery T W) {i : ℕ} (hi : 0 < i) (him : i < m) (hiq : i < q)
    (hV : ∀ x : V, Subsingleton (HomotopyGroup.Pi i V x)) (w : W) :
    Subsingleton (HomotopyGroup.Pi i W w) := by
  have := pathConnectedSpace_of_surgery hq hm s
  let y : HandleSphere q := ⟨EuclideanSpace.single ⟨0, hq⟩ 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  have h01 : (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0 = 1 :=
    Pi.single_eq_same (M := fun _ : Fin (m + 1) => ℝ) 0 1
  have hx : T.toFun (y, EuclideanSpace.single 0 1) ∈ ((tubeCore (surgeryCore T))ᶜ : Set V) := by
    rintro ⟨b, hb⟩
    have := congrArg (fun p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) => p.2 0)
      (T.isSmoothOpenEmbedding.isOpenEmbedding.injective hb)
    exact zero_ne_one (this.trans h01)
  have := hV (T.toFun (y, EuclideanSpace.single 0 1))
  have := subsingleton_homotopyGroup_old (surgeryCore T) (surgeryBelt s) (surgeryOld s)
    (isOpenEmbedding_surgeryCore T) (isOpenEmbedding_surgeryBelt s)
    (isOpenEmbedding_surgeryOld s) (range_surgeryOld s) (i := i) (by omega) hiq ⟨_, hx⟩
  exact subsingleton_homotopyGroup_of_joined
    (PathConnectedSpace.joined w (surgeryOld s ⟨_, hx⟩)) hi

end Tube

variable {k : ℕ} {V W : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {T : SurgeryTube V (k + 1) k}

theorem isConnectedBelow_of_surgery (hk : 2 ≤ k) (h : IsConnectedBelow k V) (s : Surgery T W) :
    IsConnectedBelow k W := by
  have := h.1
  exact ⟨pathConnectedSpace_of_surgery (by omega) (by omega) s, fun i hi hik x =>
    subsingleton_homotopyGroup_surgery (by omega) (by omega) s hi hik (by omega)
      (h.2 i hi hik) x⟩

end Surgery

end Novikov.HomotopySphere.OddSurgery
