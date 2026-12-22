module

public import Novikov.HomotopySphere.PuncturedGluing
public import Novikov.HomotopySphere.ProductModel
public import Novikov.HomotopySphere.SumDefinition
public import Novikov.HomotopySphere.Framed.Additive.Collapse

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u v

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)

variable {n : ℕ}

theorem contMDiffAt_productManifold_iff {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [IsManifold (closedModel n) ∞ M] (f : N → M × I)
    (x : N) :
    ContMDiffAt K (manifoldModel (n + 1)) ∞
        (show N → (productCompactManifold (n := n) M).carrier from f) x ↔
      ContMDiffAt K ((closedModel n).prod (𝓡∂ 1)) ∞ f x := by
  rw [contMDiffAt_iff_target]
  conv_rhs => rw [contMDiffAt_iff_target]
  refine and_congr_right fun _ => ?_
  set L := vectorProdLinearEquiv n with hL
  set g : N → (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    extChartAt ((closedModel n).prod (𝓡∂ 1)) (f x) ∘ f with hg
  change ContMDiffAt K 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (L ∘ g) x ↔
    ContMDiffAt K 𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞ g x
  constructor
  · intro h
    have h' := (L.symm : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)).contDiff
      |>.contMDiff.contMDiffAt.comp x h
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact (L.symm_apply_apply (g y)).symm
  · intro h
    exact (L : (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin (n + 1) → ℝ)).contDiff
      |>.contMDiff.contMDiffAt.comp x h

theorem contMDiff_productManifold_id {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [IsManifold (closedModel n) ∞ M] :
    ContMDiff (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞
      (fun p : (productCompactManifold (n := n) M).carrier => (show M × I from p)) := fun x =>
  (contMDiffAt_productManifold_iff (K := manifoldModel (n + 1))
    (N := (productCompactManifold (n := n) M).carrier) (fun p => (show M × I from p)) x).1
    contMDiffAt_id

theorem injective_mfderiv_of_leftInverse {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I₀ : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {N Y : Type*} [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace Y] [ChartedSpace H' Y]
    {f : N → Y} {R : Y → N} {x : N} (hf : MDifferentiableAt I₀ J f x)
    (hR : MDifferentiableAt J I₀ R (f x)) (h : R ∘ f =ᶠ[𝓝 x] id) :
    Injective (mfderiv I₀ J f x) := by
  have e := mfderiv_comp x hR hf
  rw [h.mfderiv_eq, mfderiv_id] at e
  intro a b hab
  have ha := DFunLike.congr_fun e a
  have hb := DFunLike.congr_fun e b
  change a = mfderiv J I₀ R (f x) (mfderiv I₀ J f x a) at ha
  change b = mfderiv J I₀ R (f x) (mfderiv I₀ J f x b) at hb
  rw [ha, hb, hab]

def halfBall (n : ℕ) : Opens (ManifoldHalfSpace (n + 1)) :=
  ⟨{x | euclideanNorm x.1 < 1}, isOpen_lt
    ((PiLp.continuous_toLp 2 _).comp continuous_subtype_val).norm continuous_const⟩

def halfCenter (n : ℕ) : halfBall n :=
  ⟨⟨0, fun _ _ => le_rfl⟩, show euclideanNorm (0 : Fin (n + 1) → ℝ) < 1 by
    rw [euclideanNorm_eq_zero.2 rfl]
    exact one_pos⟩

def halfRadius (z : halfBall n) : ℝ := euclideanNorm z.1.1

theorem continuous_halfRadius : Continuous (halfRadius (n := n)) :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.comp continuous_subtype_val)).norm

theorem halfRadius_lt_one (z : halfBall n) : halfRadius z < 1 := z.2

theorem halfRadius_eq_zero {z : halfBall n} : halfRadius z = 0 ↔ z = halfCenter n := by
  refine euclideanNorm_eq_zero.trans ⟨fun h => Subtype.ext (Subtype.ext h), fun h => ?_⟩
  rw [h]
  rfl

theorem halfRadius_pos {z : halfBall n} (h : z ≠ halfCenter n) : 0 < halfRadius z :=
  (euclideanNorm_nonneg _).lt_of_ne' (mt halfRadius_eq_zero.1 h)

open Classical in
def halfFlip (z : halfBall n) : halfBall n :=
  if h : z ≠ halfCenter n then
    ⟨⟨((1 - halfRadius z) / halfRadius z) • z.1.1, fun i hi =>
      mul_nonneg (div_nonneg (sub_nonneg.2 (halfRadius_lt_one z).le) (halfRadius_pos h).le)
        (z.1.2 i hi)⟩, show euclideanNorm (((1 - halfRadius z) / halfRadius z) • z.1.1) < 1 by
      rw [euclideanNorm_smul, abs_of_nonneg (div_nonneg (sub_nonneg.2 (halfRadius_lt_one z).le)
        (halfRadius_pos h).le)]
      change (1 - halfRadius z) / halfRadius z * halfRadius z < 1
      rw [div_mul_cancel₀ _ (halfRadius_pos h).ne']
      exact sub_lt_self 1 (halfRadius_pos h)⟩
  else z

theorem coe_halfFlip {z : halfBall n} (h : z ≠ halfCenter n) :
    (halfFlip z).1.1 = ((1 - halfRadius z) / halfRadius z) • z.1.1 := by
  simp only [halfFlip, dite_eq_left h]

theorem halfRadius_halfFlip {z : halfBall n} (h : z ≠ halfCenter n) :
    halfRadius (halfFlip z) = 1 - halfRadius z := by
  change euclideanNorm (halfFlip z).1.1 = _
  rw [coe_halfFlip h, euclideanNorm_smul,
    abs_of_nonneg (div_nonneg (sub_nonneg.2 (halfRadius_lt_one z).le) (halfRadius_pos h).le)]
  exact div_mul_cancel₀ _ (halfRadius_pos h).ne'

theorem halfFlip_ne_center {z : halfBall n} (h : z ≠ halfCenter n) :
    halfFlip z ≠ halfCenter n := fun e => by
  have h1 := halfRadius_eq_zero.2 e
  rw [halfRadius_halfFlip h] at h1
  have h2 := halfRadius_lt_one z
  linarith

theorem halfFlip_halfFlip {z : halfBall n} (h : z ≠ halfCenter n) : halfFlip (halfFlip z) = z := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_halfFlip (halfFlip_ne_center h), halfRadius_halfFlip h, coe_halfFlip h, smul_smul]
  have h1 := (halfRadius_pos h).ne'
  have h2 : 1 - halfRadius z ≠ 0 := (sub_pos.2 (halfRadius_lt_one z)).ne'
  have e : (1 - (1 - halfRadius z)) / (1 - halfRadius z) *
      ((1 - halfRadius z) / halfRadius z) = 1 := by
    rw [sub_sub_cancel]
    field_simp
  rw [e, one_smul]

theorem contMDiffAt_halfSpace_iff {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {m : ℕ} (f : N → ManifoldHalfSpace m) (x : N) :
    ContMDiffAt K (manifoldModel m) ∞ f x ↔
      ContMDiffAt K 𝓘(ℝ, Fin m → ℝ) ∞ (fun y => (f y).1) x := by
  rw [contMDiffAt_iff_target]
  exact and_iff_right_of_imp fun h => IsInducing.subtypeVal.continuousAt_iff.2 h.continuousAt

theorem contMDiff_halfCoordinates :
    ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ fun z : halfBall n => z.1.1 :=
  (manifoldModel (n + 1)).contMDiff.comp contMDiff_subtype_val

theorem contMDiffAt_halfFlip {z : halfBall n} (h : z ≠ halfCenter n) :
    ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ halfFlip z := by
  refine contMDiffAt_opens ?_
  refine (contMDiffAt_halfSpace_iff _ z).2 ?_
  set F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun v =>
    ((1 - euclideanNorm v) / euclideanNorm v) • v with hF
  have hr : euclideanNorm z.1.1 ≠ 0 := (halfRadius_pos h).ne'
  have hn : ContDiffAt ℝ ∞ (fun v : Fin (n + 1) → ℝ => euclideanNorm v) z.1.1 := by
    set T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm
    have h0 : T z.1.1 ≠ 0 := fun e => hr (by
      change ‖T z.1.1‖ = 0
      rw [e, norm_zero])
    exact (contDiffAt_norm ℝ (n := ∞) h0).comp z.1.1
      (T : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).contDiff.contDiffAt
  have hd : ContDiffAt ℝ ∞ F z.1.1 :=
    ((contDiffAt_const.sub hn).div hn hr).smul contDiffAt_id
  have h₁ : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
      (fun y : halfBall n => F y.1.1) z :=
    hd.contMDiffAt.comp z contMDiff_halfCoordinates.contMDiffAt
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds h] with y hy
  exact coe_halfFlip hy

theorem isCompact_halfRadius_le {b : ℝ} (hb : b < 1) :
    IsCompact {z : halfBall n | halfRadius z ≤ b} := by
  refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
  have e : Subtype.val '' {z : halfBall n | halfRadius z ≤ b} =
      {x : ManifoldHalfSpace (n + 1) | euclideanNorm x.1 ≤ b} := by
    refine Subset.antisymm ?_ fun x hx => ⟨⟨x, lt_of_le_of_lt hx hb⟩, hx, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  rw [e]
  refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
  have e' : Subtype.val '' {x : ManifoldHalfSpace (n + 1) | euclideanNorm x.1 ≤ b} =
      {v : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), i.val = 0 → 0 ≤ v i} ∩
        {v | euclideanNorm v ≤ b} := by
    refine Subset.antisymm ?_ fun v hv => ⟨⟨v, hv.1⟩, hv.2, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  rw [e']
  have hc : IsClosed {v : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), i.val = 0 → 0 ≤ v i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply i)
  refine (isCompact_closedBall (0 : Fin (n + 1) → ℝ) (max b 0)).of_isClosed_subset
    (hc.inter (isClosed_le (PiLp.continuous_toLp 2 _).norm continuous_const)) fun v hv => ?_
  refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_)
  exact (PiLp.norm_apply_le (WithLp.toLp 2 v) i).trans (hv.2.trans (le_max_left _ _))

theorem euclideanNorm_sq_eq (v : Fin (n + 1) → ℝ) :
    euclideanNorm v ^ 2 = v 0 ^ 2 + euclideanNorm (Fin.tail v) ^ 2 := by
  simp only [euclideanNorm, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact Fin.sum_univ_succ fun i => v i ^ 2

theorem euclideanNorm_tail_le (v : Fin (n + 1) → ℝ) :
    euclideanNorm (Fin.tail v) ≤ euclideanNorm v := by
  refine (sq_le_sq₀ (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)).1 ?_
  rw [euclideanNorm_sq_eq v]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem apply_zero_le_euclideanNorm (v : Fin (n + 1) → ℝ) : v 0 ≤ euclideanNorm v :=
  (le_abs_self _).trans (PiLp.norm_apply_le (WithLp.toLp 2 v) 0)

def halfTail (z : halfBall n) : openUnitBall n :=
  ⟨WithLp.toLp 2 (Fin.tail z.1.1), mem_ball_zero_iff.2
    ((euclideanNorm_tail_le z.1.1).trans_lt z.2)⟩

def halfTime (z : halfBall n) : I :=
  ⟨1 - z.1.1 0 / 2, by
    have h1 := (apply_zero_le_euclideanNorm z.1.1).trans_lt z.2
    have h2 := z.1.2 0 rfl
    constructor <;> linarith⟩

def halfDisc {M : Type*} (d : openUnitBall n → M) (z : halfBall n) : M × I :=
  (d (halfTail z), halfTime z)

theorem halfTail_center : halfTail (halfCenter n) = ⟨0, mem_ball_self one_pos⟩ :=
  Subtype.ext rfl

theorem halfTime_center : halfTime (halfCenter n) = 1 :=
  Subtype.ext (show (1 : ℝ) - 0 / 2 = 1 by norm_num)

theorem isSmoothOpenEmbedding_halfDisc {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [IsManifold (closedModel n) ∞ M] (d : openUnitBall n → M)
    (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d) :
    IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1))
      (show halfBall n → (productCompactManifold (n := n) M).carrier from halfDisc d) := by
  have : Nonempty (openUnitBall n) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  have : Nonempty (halfBall n) := ⟨halfCenter n⟩
  obtain ⟨gd, hgd, hgds⟩ := exists_smooth_inverse hd
  set T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)) with hT
  have htail : ContMDiff (manifoldModel (n + 1)) (𝓡 n) ∞ (halfTail (n := n)) := fun z => by
    refine contMDiffAt_opens ?_
    have hL : ContDiff ℝ ∞ fun v : Fin (n + 1) → ℝ => T.symm (Fin.tail v) :=
      (T.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).contDiff.comp (contDiff_pi.2 fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i.succ).contDiff)
    exact hL.contMDiff.contMDiffAt.comp z contMDiff_halfCoordinates.contMDiffAt
  have htime : ContMDiff (manifoldModel (n + 1)) (𝓡∂ 1) ∞ (halfTime (n := n)) := by
    have h0 : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ fun z : halfBall n =>
        1 - z.1.1 0 / 2 := by
      have hL : ContDiff ℝ ∞ fun v : Fin (n + 1) → ℝ => 1 - v 0 / 2 :=
        contDiff_const.sub ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (n + 1) => ℝ) 0).contDiff.div_const _)
      exact hL.contMDiff.comp contMDiff_halfCoordinates
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    have h1 := (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp
      (h0.contMDiffOn (s := univ)) fun z _ => (halfTime z).2
    refine (contMDiffOn_univ.1 h1).congr fun z => ?_
    exact (projIcc_of_mem zero_le_one (halfTime z).2).symm
  set f : halfBall n → (productCompactManifold (n := n) M).carrier := halfDisc d with hf
  have hfs : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ f := fun z =>
    (contMDiffAt_productManifold_iff (halfDisc d) z).2
      ((hd.isLocalDiffeomorph.contMDiff.comp htail).prodMk htime z)
  set F : M × I → Fin (n + 1) → ℝ := fun p =>
    Fin.cons (2 * (1 - (p.2 : ℝ))) (T (gd p.1 : EuclideanSpace ℝ (Fin n))) with hF
  have hF0 : ∀ p i, i.val = 0 → 0 ≤ F p i := fun p i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    have := p.2.2.2
    change 0 ≤ 2 * (1 - (p.2 : ℝ))
    linarith
  classical
  set g : (productCompactManifold (n := n) M).carrier → halfBall n := fun p =>
    if h : euclideanNorm (F p) < 1 then ⟨⟨F p, hF0 p⟩, h⟩ else halfCenter n with hg
  have hFf : ∀ z, F (halfDisc d z) = z.1.1 := fun z => by
    change Fin.cons (2 * (1 - (1 - z.1.1 0 / 2))) (T (gd (d (halfTail z)) : _)) = z.1.1
    rw [hgd, show 2 * (1 - (1 - z.1.1 0 / 2)) = z.1.1 0 by ring]
    exact Fin.cons_self_tail z.1.1
  have hFg : ∀ (p : M × I) z, F p = z → ∀ h : euclideanNorm (F p) < 1,
      g p = ⟨⟨F p, hF0 p⟩, h⟩ := fun p _ _ h => dite_eq_left h
  have hgf : ∀ z, g (f z) = z := fun z => by
    have h : euclideanNorm (F (halfDisc d z)) < 1 := by
      rw [hFf]
      exact z.2
    exact (hFg _ _ rfl h).trans (Subtype.ext (Subtype.ext (hFf z)))
  have hFs : ∀ (a : openUnitBall n) (t : I), ContMDiffAt (manifoldModel (n + 1))
      𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (fun p : (productCompactManifold (n := n) M).carrier => F p)
      (d a, t) := by
    intro a t
    have h₁ : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ F (d a, t) := by
      refine contMDiffAt_pi_module_iff.2 fun j => ?_
      refine Fin.cases ?_ (fun k => ?_) j
      · change ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
          (fun p : M × I => 2 * (1 - (p.2 : ℝ))) (d a, t)
        have h2 : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
            (fun p : M × I => (p.2 : ℝ)) (d a, t) :=
          (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).contMDiffAt.comp
            (d a, t) contMDiffAt_snd
        have h3 : ContDiff ℝ ∞ fun s : ℝ => 2 * (1 - s) := contDiff_const.mul
          (contDiff_const.sub contDiff_id)
        exact h3.contMDiff.contMDiffAt.comp (d a, t) h2
      · change ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
          (fun p : M × I => T (gd p.1 : EuclideanSpace ℝ (Fin n)) k) (d a, t)
        have h2 : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) (𝓡 n) ∞
            (fun p : M × I => gd p.1) (d a, t) :=
          (hgds a).comp (d a, t) contMDiffAt_fst
        have h3 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
            (fun w : openUnitBall n => T (w : EuclideanSpace ℝ (Fin n)) k) (gd (d a)) := by
          have h4 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin n) => T w k :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).contDiff.comp
              (T : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).contDiff
          exact h4.contMDiff.contMDiffAt.comp _ contMDiff_subtype_val.contMDiffAt
        rw [hgd] at h3
        have h5 : gd (d a, t).1 = a := hgd a
        rw [← h5] at h3
        exact h3.comp (d a, t) h2
    exact h₁.comp (x := (show (productCompactManifold (n := n) M).carrier from (d a, t)))
      (contMDiff_productManifold_id _)
  set S : Set (productCompactManifold (n := n) M).carrier :=
    {p | p.1 ∈ range d ∧ euclideanNorm (F p) < 1} with hS
  have hSo : IsOpen S := by
    have h1 : IsOpen {p : (productCompactManifold (n := n) M).carrier | p.1 ∈ range d} :=
      hd.isOpenEmbedding.isOpen_range.preimage (continuous_fst (X := M) (Y := I))
    have h2 : ContinuousOn (fun p : (productCompactManifold (n := n) M).carrier => F p)
        {p | p.1 ∈ range d} := by
      rintro ⟨x, t⟩ ⟨a, ha⟩
      change d a = x at ha
      subst ha
      exact (hFs a t).continuousAt.continuousWithinAt
    exact h2.isOpen_inter_preimage h1 (isOpen_lt (PiLp.continuous_toLp 2 _).norm continuous_const)
  have hgs : ∀ z, ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ g (f z) := by
    intro z
    refine contMDiffAt_opens ?_
    refine (contMDiffAt_halfSpace_iff _ _).2 ?_
    refine (hFs (halfTail z) (halfTime z)).congr_of_eventuallyEq ?_
    have hm : f z ∈ S := by
      refine ⟨mem_range_self _, ?_⟩
      change euclideanNorm (F (halfDisc d z)) < 1
      rw [hFf]
      exact z.2
    filter_upwards [hSo.mem_nhds hm] with p hp
    exact congrArg (fun w : halfBall n => w.1.1) (hFg p _ rfl hp.2)
  have hfg : ∀ p ∈ S, f (g p) = p := by
    rintro ⟨x, t⟩ ⟨⟨a, ha⟩, h⟩
    change d a = x at ha
    subst ha
    rw [hFg (d a, t) _ rfl h]
    have e1 : halfTail (⟨⟨F (d a, t), hF0 _⟩, h⟩ : halfBall n) = a := by
      refine Subtype.ext ?_
      change T.symm (Fin.tail (F (d a, t))) = (a : EuclideanSpace ℝ (Fin n))
      change T.symm (Fin.tail (Fin.cons (α := fun _ => ℝ) (2 * (1 - (t : ℝ)))
        (T (gd (d a) : EuclideanSpace ℝ (Fin n))))) = _
      rw [Fin.tail_cons (α := fun _ => ℝ), T.symm_apply_apply, hgd]
    have e2 : halfTime (⟨⟨F (d a, t), hF0 _⟩, h⟩ : halfBall n) = t := by
      refine Subtype.ext ?_
      change 1 - 2 * (1 - (t : ℝ)) / 2 = t
      ring
    exact Prod.ext (congrArg d e1) e2
  let Θ : OpenPartialHomeomorph (halfBall n) (productCompactManifold (n := n) M).carrier :=
    { toFun := f
      invFun := g
      source := univ
      target := S
      map_source' := fun z _ => by
        refine ⟨mem_range_self _, ?_⟩
        change euclideanNorm (F (halfDisc d z)) < 1
        rw [hFf]
        exact z.2
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => hgf z
      right_inv' := hfg
      open_source := isOpen_univ
      open_target := hSo
      continuousOn_toFun := hfs.continuous.continuousOn
      continuousOn_invFun := fun p hp => by
        have h := (hgs (g p)).continuousAt
        rw [hfg p hp] at h
        exact h.continuousWithinAt }
  exact isSmoothOpenEmbedding_of_inverse (Θ.isOpenEmbedding rfl) hfs g hgf hgs

variable {M₁ M₂ M : OrientedHomotopySphere.{u} n}

def sidePuncture (N : OrientedHomotopySphere.{u} n) (d : openUnitBall n → N.space) :
    Opens (productCompactManifold (n := n) N.space).carrier :=
  CompactManifold.puncture (productCompactManifold (n := n) N.space) (halfDisc d (halfCenter n))

structure SumCobordism (S : ConnectedSum M₁ M₂ M) where
  total : CompactManifold.{u} (manifoldModel (n + 1))
  side₁ : sidePuncture M₁ S.disc₁ → total
  side₂ : sidePuncture M₂ S.disc₂ → total
  side₁_isSmoothOpenEmbedding :
    IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) side₁
  side₂_isSmoothOpenEmbedding :
    IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) side₂
  covers : range side₁ ∪ range side₂ = univ
  side_eq_side : ∀ a b, side₁ a = side₂ b ↔
    ∃ z, z ≠ halfCenter n ∧ halfDisc S.disc₁ z = a.1 ∧ halfDisc S.disc₂ (halfFlip z) = b.1

theorem nonempty_sumCobordism (S : ConnectedSum M₁ M₂ M) : Nonempty (SumCobordism S) := by
  have : LocallyCompactSpace (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).locallyCompactSpace
  have : SecondCountableTopology (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).secondCountableTopology
  have hz : ∃ z : halfBall n, z ≠ halfCenter n := by
    have h : euclideanNorm (Pi.single 0 (1 / 2) : Fin (n + 1) → ℝ) = 1 / 2 := by
      rw [euclideanNorm, PiLp.toLp_single, PiLp.norm_single]
      norm_num
    refine ⟨⟨⟨Pi.single 0 (1 / 2), fun i hi => ?_⟩,
      show euclideanNorm (Pi.single 0 (1 / 2) : Fin (n + 1) → ℝ) < 1 by rw [h]; norm_num⟩,
      fun e => ?_⟩
    · obtain rfl : i = 0 := Fin.ext hi
      rw [Pi.single_eq_same]
      norm_num
    · have h' := halfRadius_eq_zero.2 e
      change euclideanNorm (Pi.single 0 (1 / 2) : Fin (n + 1) → ℝ) = 0 at h'
      rw [h] at h'
      norm_num at h'
  obtain ⟨W, o₁, o₂, h₁, h₂, hc, he⟩ := exists_puncturedGluing
    (productCompactManifold (n := n) M₁.space) (productCompactManifold (n := n) M₂.space)
    (halfDisc S.disc₁) (halfDisc S.disc₂)
    (isSmoothOpenEmbedding_halfDisc S.disc₁ S.disc₁_isSmoothOpenEmbedding)
    (isSmoothOpenEmbedding_halfDisc S.disc₂ S.disc₂_isSmoothOpenEmbedding)
    (halfCenter n) halfFlip halfRadius continuous_halfRadius (fun _ => euclideanNorm_nonneg _)
    (fun _ => halfRadius_eq_zero) (fun _ hb => isCompact_halfRadius_le hb)
    (fun h => halfFlip_ne_center h) (fun h => halfFlip_halfFlip h)
    (fun _ h => halfRadius_halfFlip h) (fun _ h => contMDiffAt_halfFlip h) hz
  exact ⟨⟨W, o₁, o₂, h₁, h₂, hc, he⟩⟩

namespace SumCobordism

variable {S : ConnectedSum M₁ M₂ M} (C : SumCobordism S)

theorem ne_center_of_zero {N : OrientedHomotopySphere.{u} n} (d : openUnitBall n → N.space)
    (x : N.space) : ((x, 0) : N.space × I) ≠ halfDisc d (halfCenter n) := fun e => by
  have h := congrArg Prod.snd e
  change (0 : I) = halfTime (halfCenter n) at h
  rw [halfTime_center] at h
  exact zero_ne_one h

theorem ne_center_of_ne {N : OrientedHomotopySphere.{u} n} (d : openUnitBall n → N.space)
    {x : N.space} (hx : x ≠ d ⟨0, mem_ball_self one_pos⟩) (t : I) :
    ((x, t) : N.space × I) ≠ halfDisc d (halfCenter n) := fun e => by
  have h := congrArg Prod.fst e
  change x = d (halfTail (halfCenter n)) at h
  rw [halfTail_center] at h
  exact hx h

def bottom₁ : M₁.space → C.total := fun x => C.side₁ ⟨(x, 0), ne_center_of_zero S.disc₁ x⟩

def bottom₂ : M₂.space → C.total := fun x => C.side₂ ⟨(x, 0), ne_center_of_zero S.disc₂ x⟩

def end₁ (a : puncture M₁ (S.disc₁ (ballCenter n))) : sidePuncture M₁ S.disc₁ :=
  ⟨(a.1, 1), ne_center_of_ne S.disc₁ a.2 1⟩

def end₂ (b : puncture M₂ (S.disc₂ (ballCenter n))) : sidePuncture M₂ S.disc₂ :=
  ⟨(b.1, 1), ne_center_of_ne S.disc₂ b.2 1⟩

theorem side_end_eq_side_end (a : puncture M₁ (S.disc₁ (ballCenter n)))
    (b : puncture M₂ (S.disc₂ (ballCenter n))) (h : S.old₁ a = S.old₂ b) :
    C.side₁ (end₁ a) = C.side₂ (end₂ b) := by
  obtain ⟨s, t, z, w, ht, hz, hw, ha, hb⟩ := (S.old_eq_old a b).1 h
  have hs : ‖(s : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
  set v : Fin (n + 1) → ℝ := Fin.cons 0 (WithLp.ofLp (z : EuclideanSpace ℝ (Fin n))) with hv
  have hvt : Fin.tail v = WithLp.ofLp (z : EuclideanSpace ℝ (Fin n)) := Fin.tail_cons _ _
  have hvn : euclideanNorm v = t := by
    have h1 := euclideanNorm_sq_eq v
    rw [hvt, show v 0 = 0 from rfl, zero_pow two_ne_zero, zero_add] at h1
    have h2 : euclideanNorm (WithLp.ofLp (z : EuclideanSpace ℝ (Fin n))) = t := by
      change ‖(z : EuclideanSpace ℝ (Fin n))‖ = t
      rw [hz, norm_smul, hs, mul_one, Real.norm_of_nonneg ht.1.le]
    rw [h2] at h1
    exact (sq_eq_sq₀ (euclideanNorm_nonneg _) ht.1.le).1 h1
  set p : halfBall n := ⟨⟨v, fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact le_rfl⟩, show euclideanNorm v < 1 by rw [hvn]; exact ht.2⟩ with hp
  have hpr : halfRadius p = t := hvn
  have hpc : p ≠ halfCenter n := fun e => by
    have h1 := halfRadius_eq_zero.2 e
    rw [hpr] at h1
    exact ht.1.ne' h1
  have htime : ∀ q : halfBall n, q.1.1 0 = 0 → halfTime q = 1 := fun q hq =>
    Subtype.ext (show 1 - q.1.1 0 / 2 = 1 by rw [hq, zero_div, sub_zero])
  have e1 : halfTail p = z := Subtype.ext (by
    change WithLp.toLp 2 (Fin.tail v) = (z : EuclideanSpace ℝ (Fin n))
    rw [hvt, WithLp.toLp_ofLp])
  have e2 : halfTail (halfFlip p) = w := Subtype.ext (by
    change WithLp.toLp 2 (Fin.tail (halfFlip p).1.1) = (w : EuclideanSpace ℝ (Fin n))
    rw [coe_halfFlip hpc, hpr, show Fin.tail (((1 - t) / t) • p.1.1) =
      ((1 - t) / t) • Fin.tail v from rfl, hvt, WithLp.toLp_smul, WithLp.toLp_ofLp, hz, hw,
      smul_smul, div_mul_cancel₀ _ ht.1.ne'])
  refine (C.side_eq_side _ _).2 ⟨p, hpc, ?_, ?_⟩
  · refine Prod.ext ?_ (htime p rfl)
    change S.disc₁ (halfTail p) = a.1
    rw [e1, ha]
  · refine Prod.ext ?_ (htime _ (by
      rw [coe_halfFlip hpc]
      exact mul_zero _))
    change S.disc₂ (halfTail (halfFlip p)) = b.1
    rw [e2, hb]

theorem exists_top : ∃ ι : M.space → C.total, (∀ a, ι (S.old₁ a) = C.side₁ (end₁ a)) ∧
    ∀ b, ι (S.old₂ b) = C.side₂ (end₂ b) := by
  have h : ∀ y : M.space, ∃ w : C.total, (∀ a, S.old₁ a = y → w = C.side₁ (end₁ a)) ∧
      ∀ b, S.old₂ b = y → w = C.side₂ (end₂ b) := by
    intro y
    have hc : y ∈ range S.old₁ ∪ range S.old₂ := by
      rw [S.covers]
      exact mem_univ y
    rcases hc with ⟨a, ha⟩ | ⟨b, hb⟩
    · refine ⟨C.side₁ (end₁ a), fun a' ha' => ?_, fun b hb => ?_⟩
      · rw [S.old₁_isSmoothOpenEmbedding.isOpenEmbedding.injective (ha'.trans ha.symm)]
      · exact C.side_end_eq_side_end a b (ha.trans hb.symm)
    · refine ⟨C.side₂ (end₂ b), fun a ha => ?_, fun b' hb' => ?_⟩
      · exact (C.side_end_eq_side_end a b (ha.trans hb.symm)).symm
      · rw [S.old₂_isSmoothOpenEmbedding.isOpenEmbedding.injective (hb'.trans hb.symm)]
  choose ι h1 h2 using h
  exact ⟨ι, fun a => h1 _ a rfl, fun b => h2 _ b rfl⟩

def top : M.space → C.total := C.exists_top.choose

theorem top_old₁ (a : puncture M₁ (S.disc₁ (ballCenter n))) :
    C.top (S.old₁ a) = C.side₁ (end₁ a) := C.exists_top.choose_spec.1 a

theorem top_old₂ (b : puncture M₂ (S.disc₂ (ballCenter n))) :
    C.top (S.old₂ b) = C.side₂ (end₂ b) := C.exists_top.choose_spec.2 b

theorem end_properties {N : OrientedHomotopySphere.{u} n} {d : openUnitBall n → N.space}
    {V : Type u} [TopologicalSpace V] [ChartedSpace (ManifoldHalfSpace (n + 1)) V]
    [IsManifold (manifoldModel (n + 1)) ∞ V] {o : sidePuncture N d → V}
    (ho : IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) o)
    {A : Type u} [TopologicalSpace A] [ChartedSpace (Fin n → ℝ) A]
    [IsManifold (closedModel n) ∞ A] {f : A → V} {U : Opens N.space} {h : U → A}
    (hh : IsSmoothOpenEmbedding (closedModel n) (closedModel n) h) (t : I)
    (ht : t = 0 ∨ t = 1) (j : U → sidePuncture N d)
    (hj : ∀ a, (j a).1 = (a.1, t)) (hf : ∀ a, f (h a) = o (j a))
    (a : U) :
    ContMDiffAt (closedModel n) (manifoldModel (n + 1)) ∞ f (h a) ∧
      Injective (mfderiv (closedModel n) (manifoldModel (n + 1)) f (h a)) ∧
        f (h a) ∈ (manifoldModel (n + 1)).boundary V := by
  have : Nonempty U := ⟨a⟩
  have : Nonempty (sidePuncture N d) := ⟨j a⟩
  obtain ⟨g, hg, hgs⟩ := exists_smooth_inverse hh
  obtain ⟨q, hq, hqs⟩ := exists_smooth_inverse ho
  have hjs : ContMDiff (closedModel n) (manifoldModel (n + 1)) ∞ j := by
    intro b
    refine contMDiffAt_opens ?_
    have h1 : ContMDiffAt (closedModel n) (manifoldModel (n + 1)) ∞
        (show U → (productCompactManifold (n := n) N.space).carrier
          from fun c => (c.1, t)) b :=
      (contMDiffAt_productManifold_iff (fun c : U => (c.1, t)) b).2
        (contMDiff_subtype_val.contMDiffAt.prodMk contMDiffAt_const)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hj)
  have hfs : ContMDiffAt (closedModel n) (manifoldModel (n + 1)) ∞ f (h a) := by
    have h1 : ContMDiffAt (closedModel n) (closedModel n) ∞ g (h a) := hgs a
    have h2 : ContMDiffAt (closedModel n) (manifoldModel (n + 1)) ∞ (o ∘ j) (g (h a)) :=
      (ho.isLocalDiffeomorph.contMDiff.comp hjs).contMDiffAt
    refine (h2.comp (h a) h1).congr_of_eventuallyEq ?_
    filter_upwards [hh.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self a)] with y hy
    obtain ⟨b, rfl⟩ := hy
    change f (h b) = o (j (g (h b)))
    rw [hg, hf]
  refine ⟨hfs, ?_, ?_⟩
  · classical
    set p : V → U := fun w =>
      if c : ((q w).1 : N.space × I).1 ∈ U then ⟨_, c⟩ else a with hp
    have hfa : f (h a) = o (j a) := hf a
    have h1 : ContMDiffAt (manifoldModel (n + 1)) (closedModel n) ∞
        (fun w => ((q w).1 : N.space × I).1) (f (h a)) := by
      rw [hfa]
      have h2 : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
          (fun w => (q w).1) (o (j a)) :=
        contMDiff_subtype_val.contMDiffAt.comp _ (hqs (j a))
      have h3 : ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞
          (fun p : (productCompactManifold (n := n) N.space).carrier => (show N.space × I from p))
          ((q (o (j a))).1) := contMDiff_productManifold_id _
      have h4 := ContMDiffAt.comp (I' := manifoldModel (n + 1))
        (f := fun w => ((q w).1 : (productCompactManifold (n := n) N.space).carrier))
        (o (j a)) h3 h2
      exact contMDiffAt_fst.comp (o (j a)) h4
    have hval : ((q (f (h a))).1 : N.space × I).1 = a.1 := by
      rw [hfa, hq, hj]
    have hne : ∀ᶠ w in 𝓝 (f (h a)), ((q w).1 : N.space × I).1 ∈ U :=
      h1.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds (by rw [hval]; exact a.2))
    have hps : ContMDiffAt (manifoldModel (n + 1)) (closedModel n) ∞ p (f (h a)) := by
      refine contMDiffAt_opens (h1.congr_of_eventuallyEq ?_)
      filter_upwards [hne] with w hw
      exact congrArg Subtype.val (dite_eq_left hw)
    have hpa : p (f (h a)) = a := by
      refine Subtype.ext ((congrArg Subtype.val (dite_eq_left hne.self_of_nhds)).trans hval)
    have hR : ContMDiffAt (manifoldModel (n + 1)) (closedModel n) ∞ (h ∘ p) (f (h a)) :=
      (hh.isLocalDiffeomorph.contMDiff _).comp _ hps
    refine injective_mfderiv_of_leftInverse (R := h ∘ p) (hfs.mdifferentiableAt (by simp))
      (hR.mdifferentiableAt (by simp)) ?_
    have hc : ∀ᶠ y in 𝓝 (h a), ((q (f y)).1 : N.space × I).1 ∈ U :=
      hfs.continuousAt.eventually hne
    filter_upwards [hh.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self a), hc] with y hy hy'
    obtain ⟨b, rfl⟩ := hy
    have e : p (f (h b)) = b := by
      refine Subtype.ext ((congrArg Subtype.val (dite_eq_left hy')).trans ?_)
      change ((q (f (h b))).1 : N.space × I).1 = b.1
      rw [hf, hq, hj]
    exact congrArg h e
  · rw [hf]
    have h1 : (manifoldModel (n + 1)).IsBoundaryPoint (j a) := by
      refine ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 ?_
      have h2 : ((a.1, t) : N.space × I) ∈ (manifoldModel (n + 1)).boundary
          (productCompactManifold (n := n) N.space).carrier := by
        rw [boundary_productCompactManifold]
        refine ⟨mem_univ _, ?_⟩
        rcases ht with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [hj]
      exact h2
    exact ((ho.isLocalDiffeomorph (j a)).isBoundaryPoint_iff (by simp)).1 h1

end SumCobordism

end Novikov.HomotopySphere
