module

public import Novikov.WallSurgery.Normal.Basic
public import Novikov.WallSurgery.Normal.Surgery
public import Novikov.HomotopySphere.OddSurgery.Modification
public import Novikov.SmoothCobordism.MorseExistence.Quadrant

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

universe u

open SmoothCobordism (closedModel cobordismModel CompactManifold BoundaryParametrization
  RelativeCobordism SurgeryTube Surgery AttachingTube HandleAttachment HandleSphere openUnitBall
  handleCollar rimPoint norm_rimPoint_le halfSpaceOrigin handlePoint IsSmoothOpenEmbedding
  IsCorner contMDiffAt_of_comp_isLocalDiffeomorphAt)
open HomotopySphere (timeCoordinate)

section Polar

variable {q m : ℕ}

def radius (v : ManifoldHalfSpace (m + 2)) : ℝ := ‖WithLp.toLp 2 v.1‖

def stereo (v : ManifoldHalfSpace (m + 2)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (radius v + v.1 0)⁻¹ • WithLp.toLp 2 (Fin.tail v.1)

theorem radius_nonneg (v : ManifoldHalfSpace (m + 2)) : 0 ≤ radius v := norm_nonneg _

theorem radius_sq (v : ManifoldHalfSpace (m + 2)) :
    radius v ^ 2 = v.1 0 ^ 2 + ‖WithLp.toLp 2 (Fin.tail v.1)‖ ^ 2 := by
  rw [radius, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
    Real.norm_eq_abs, sq_abs]
  rfl

theorem radius_add_pos (v : ManifoldHalfSpace (m + 2)) (h : radius v ≠ 0) :
    0 < radius v + v.1 0 :=
  add_pos_of_pos_of_nonneg (lt_of_le_of_ne (radius_nonneg v) h.symm) (v.2 0 rfl)

theorem norm_stereo_le (v : ManifoldHalfSpace (m + 2)) : ‖stereo v‖ ≤ 1 := by
  by_cases h : radius v = 0
  · have h0 : WithLp.toLp 2 v.1 = 0 := norm_eq_zero.1 h
    have : WithLp.toLp 2 (Fin.tail v.1) = 0 := by
      have hv : v.1 = 0 := congrArg WithLp.ofLp h0
      rw [hv]
      rfl
    rw [stereo, this, smul_zero, norm_zero]
    exact zero_le_one
  have hpos := radius_add_pos v h
  have h0 : 0 ≤ v.1 0 := v.2 0 rfl
  rw [stereo, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_one₀ hpos]
  refine le_of_sq_le_sq ?_ hpos.le
  have := radius_sq v
  nlinarith [mul_nonneg (radius_nonneg v) h0]

theorem handlePoint_radius_stereo (v : ManifoldHalfSpace (m + 2)) (h : radius v ≠ 0)
    (h₁ : 0 ≤ radius v) (h₂ : ‖stereo v‖ ≤ 1) : handlePoint (radius v) h₁ (stereo v) h₂ = v := by
  have hpos := radius_add_pos v h
  have hr : 0 < radius v := lt_of_le_of_ne h₁ h.symm
  set t := ‖WithLp.toLp 2 (Fin.tail v.1)‖ with ht
  have hsq : t ^ 2 = radius v ^ 2 - v.1 0 ^ 2 := by
    have := radius_sq v
    rw [← ht] at this
    linarith
  have hn : ‖stereo v‖ ^ 2 = (radius v - v.1 0) / (radius v + v.1 0) := by
    rw [stereo, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, mul_pow, ← ht, hsq]
    field_simp
    ring
  have h1 : 1 + ‖stereo v‖ ^ 2 = 2 * radius v / (radius v + v.1 0) := by
    rw [hn]
    field_simp
    ring
  have h2 : 1 - ‖stereo v‖ ^ 2 = 2 * v.1 0 / (radius v + v.1 0) := by
    rw [hn]
    field_simp
    ring
  refine Subtype.ext (funext fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · change radius v * ((1 - ‖stereo v‖ ^ 2) / (1 + ‖stereo v‖ ^ 2)) = v.1 0
    rw [h1, h2]
    field_simp
  · change radius v * (2 * stereo v j / (1 + ‖stereo v‖ ^ 2)) = v.1 j.succ
    have hj : stereo v j = (radius v + v.1 0)⁻¹ * v.1 j.succ := rfl
    rw [h1, hj]
    field_simp

theorem radius_handlePoint (r : ℝ) (hr : 0 ≤ r) (z : EuclideanSpace ℝ (Fin (m + 1)))
    (hz : ‖z‖ ≤ 1) : radius (handlePoint r hr z hz) = r := by
  have hd : 0 < 1 + ‖z‖ ^ 2 := by positivity
  refine (sq_eq_sq₀ (radius_nonneg _) hr).1 ?_
  have ht : WithLp.toLp 2 (Fin.tail (handlePoint r hr z hz).1) =
      (r * (2 / (1 + ‖z‖ ^ 2))) • z := by
    refine PiLp.ext fun j => ?_
    change r * (2 * z j / (1 + ‖z‖ ^ 2)) = r * (2 / (1 + ‖z‖ ^ 2)) * z j
    ring
  have h0 : (handlePoint r hr z hz).1 0 = r * ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) := rfl
  rw [radius_sq, ht, h0, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hr (div_nonneg zero_le_two hd.le))]
  field_simp
  ring

theorem stereo_handlePoint (r : ℝ) (hr : 0 ≤ r) (z : EuclideanSpace ℝ (Fin (m + 1)))
    (hz : ‖z‖ ≤ 1) (h : r ≠ 0) : stereo (handlePoint r hr z hz) = z := by
  have hd : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h0 : (handlePoint r hr z hz).1 0 = r * ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) := rfl
  have hs : radius (handlePoint r hr z hz) + (handlePoint r hr z hz).1 0 =
      r * (2 / (1 + ‖z‖ ^ 2)) := by
    rw [radius_handlePoint, h0]
    field_simp
    ring
  have ht : WithLp.toLp 2 (Fin.tail (handlePoint r hr z hz).1) =
      (r * (2 / (1 + ‖z‖ ^ 2))) • z := by
    refine PiLp.ext fun j => ?_
    change r * (2 * z j / (1 + ‖z‖ ^ 2)) = r * (2 / (1 + ‖z‖ ^ 2)) * z j
    ring
  rw [stereo, hs, ht, inv_smul_smul₀]
  exact mul_ne_zero h (div_ne_zero two_ne_zero hd.ne')

theorem contMDiffAt_radius {v : ManifoldHalfSpace (m + 2)} (h : radius v ≠ 0) :
    ContMDiffAt (manifoldModel (m + 2)) 𝓘(ℝ) ∞ radius v := by
  have hv : ContMDiffAt (manifoldModel (m + 2)) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞
      (fun w : ManifoldHalfSpace (m + 2) => w.1) v := (manifoldModel (m + 2)).contMDiff.contMDiffAt
  have h₁ : ContDiffAt ℝ ∞ (fun w : Fin (m + 2) → ℝ => ‖WithLp.toLp 2 w‖) v.1 :=
    (PiLp.contDiff_toLp.contDiffAt).norm ℝ (norm_ne_zero_iff.1 h)
  exact h₁.contMDiffAt.comp v hv

theorem contMDiffAt_stereo {v : ManifoldHalfSpace (m + 2)} (h : radius v ≠ 0) :
    ContMDiffAt (manifoldModel (m + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ stereo v := by
  have hv : ContMDiffAt (manifoldModel (m + 2)) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞
      (fun w : ManifoldHalfSpace (m + 2) => w.1) v := (manifoldModel (m + 2)).contMDiff.contMDiffAt
  have h₀ : ContMDiffAt (manifoldModel (m + 2)) 𝓘(ℝ) ∞
      (fun w : ManifoldHalfSpace (m + 2) => w.1 0) v :=
    (contDiff_pi.1 contDiff_id 0).contDiffAt.contMDiffAt.comp v hv
  have ht : ContMDiffAt (manifoldModel (m + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (fun w : ManifoldHalfSpace (m + 2) => WithLp.toLp 2 (Fin.tail w.1)) v := by
    have h₁ : ContDiff ℝ ∞ fun w : Fin (m + 2) → ℝ => WithLp.toLp 2 (Fin.tail w) :=
      PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id i.succ)
    exact h₁.contMDiff.contMDiffAt.comp v hv
  exact (((contMDiffAt_radius h).add h₀).inv₀ (radius_add_pos v h).ne').smul ht

theorem contMDiffAt_handlePoint {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] {r : Y → ℝ} {z : Y → EuclideanSpace ℝ (Fin (m + 1))} (hr : ∀ y, 0 ≤ r y)
    (hz : ∀ y, ‖z y‖ ≤ 1) {y : Y} (h₁ : ContMDiffAt I 𝓘(ℝ) ∞ r y)
    (h₂ : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ z y) :
    ContMDiffAt I (manifoldModel (m + 2)) ∞ (fun w => handlePoint (r w) (hr w) (z w) (hz w)) y := by
  refine contMDiffAt_of_model (manifoldModel (m + 2)) ?_
  have hf : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) =>
      (Fin.cons (p.1 * ((1 - ‖p.2‖ ^ 2) / (1 + ‖p.2‖ ^ 2)))
        (fun i => p.1 * (2 * p.2 i / (1 + ‖p.2‖ ^ 2))) : Fin (m + 2) → ℝ) := by
    have hn : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) => ‖p.2‖ ^ 2 :=
      contDiff_snd.norm_sq ℝ
    have hd : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) => 1 + ‖p.2‖ ^ 2 :=
      contDiff_const.add hn
    have hne : ∀ p : ℝ × EuclideanSpace ℝ (Fin (m + 1)), 1 + ‖p.2‖ ^ 2 ≠ 0 := fun p =>
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
    refine contDiff_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact contDiff_fst.mul ((contDiff_const.sub hn).div hd hne)
    · exact contDiff_fst.mul ((contDiff_const.mul
        ((contDiff_euclidean.1 contDiff_id j).comp contDiff_snd)).div hd hne)
  exact hf.contMDiff.contMDiffAt.comp y (h₁.prodMk_space h₂)

theorem continuous_handlePoint {Y : Type*} [TopologicalSpace Y] {r : Y → ℝ}
    {z : Y → EuclideanSpace ℝ (Fin (m + 1))} (hr : ∀ y, 0 ≤ r y) (hz : ∀ y, ‖z y‖ ≤ 1)
    (h₁ : Continuous r) (h₂ : Continuous z) :
    Continuous fun y => handlePoint (r y) (hr y) (z y) (hz y) := by
  have hd : ∀ y, 1 + ‖z y‖ ^ 2 ≠ 0 := fun y =>
    (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
  have hn : Continuous fun y => ‖z y‖ ^ 2 := h₂.norm.pow 2
  refine Continuous.subtype_mk (Continuous.finCons (A := fun _ => ℝ) ?_ ?_) _
  · exact h₁.mul ((continuous_const.sub hn).div (continuous_const.add hn) hd)
  · exact continuous_pi fun i => h₁.mul ((continuous_const.mul
      ((PiLp.continuous_apply 2 _ i).comp h₂)).div (continuous_const.add hn) hd)

end Polar

section Tube

variable {k q m : ℕ} {V : CompactManifold.{u} (manifoldModel (k + 1))} (T : SurgeryTube V q m)

def collarBack (τ : ℝ) : ℝ := (2 - 2 * τ) / (2 * τ - 1)

theorem collarBack_collarTime (r : ℝ) (hr : 0 ≤ r) : collarBack (collarTime r hr) = r := by
  have h : (0 : ℝ) < 1 + r := by linarith
  change (2 - 2 * (1 - r / (2 * (1 + r)))) / (2 * (1 - r / (2 * (1 + r))) - 1) = r
  have h₁ : 2 - 2 * (1 - r / (2 * (1 + r))) = r / (1 + r) := by
    field_simp
    ring
  have h₂ : 2 * (1 - r / (2 * (1 + r))) - 1 = 1 / (1 + r) := by
    field_simp
    ring
  rw [h₁, h₂]
  field_simp

theorem half_lt_collarTime (r : ℝ) (hr : 0 ≤ r) : (1 : ℝ) / 2 < collarTime r hr := by
  change (1 : ℝ) / 2 < 1 - r / (2 * (1 + r))
  have : r / (2 * (1 + r)) < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith

theorem collarTime_collarBack (τ : unitInterval) (h : (1 : ℝ) / 2 < τ)
    (hb : 0 ≤ collarBack τ) : collarTime (collarBack τ) hb = τ := by
  have h₁ : (2 : ℝ) * τ - 1 ≠ 0 := (by linarith : (0 : ℝ) < 2 * τ - 1).ne'
  refine Subtype.ext ?_
  change 1 - collarBack τ / (2 * (1 + collarBack τ)) = τ
  have h₂ : 1 + collarBack τ = 1 / (2 * τ - 1) := by
    rw [collarBack, eq_div_iff h₁, add_mul, one_mul, div_mul_cancel₀ _ h₁]
    ring
  rw [h₂, collarBack]
  field_simp
  ring

theorem collarBack_nonneg (τ : unitInterval) (h : (1 : ℝ) / 2 < τ) : 0 ≤ collarBack τ :=
  div_nonneg (by linarith [τ.2.2]) (by linarith)

theorem collarTime_of_eq_zero (r : ℝ) (hr : 0 ≤ r) (h : r = 0) : collarTime r hr = 1 :=
  Subtype.ext (by
    change (1 : ℝ) - r / (2 * (1 + r)) = 1
    rw [h, zero_div, sub_zero])

def attachFun (p : HandleSphere q × ManifoldHalfSpace (m + 2)) : V × unitInterval :=
  (T.toFun (p.1, WithLp.toLp 2 (Fin.tail p.2.1)), collarTime (p.2.1 0) (p.2.2 0 rfl))

theorem injective_attachFun : Injective (attachFun T) := fun p p' h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨hs, ht⟩ := Prod.ext_iff.1 (tube_injective T h₁)
  have h0 : p.2.1 0 = p'.2.1 0 := by
    have := congrArg (fun t : unitInterval => collarBack t) h₂
    dsimp only [attachFun] at this
    rwa [collarBack_collarTime, collarBack_collarTime] at this
  refine Prod.ext hs (Subtype.ext ?_)
  rw [← Fin.cons_self_tail p.2.1, ← Fin.cons_self_tail p'.2.1, h0]
  exact congrArg _ (congrArg WithLp.ofLp ht)

theorem contMDiff_attachFun :
    ContMDiff ((𝓡 (q - 1)).prod (manifoldModel (m + 2))) (cobordismModel (k + 1)) ∞
      (attachFun T) := fun p => by
  have hv : ContMDiffAt ((𝓡 (q - 1)).prod (manifoldModel (m + 2))) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞
      (fun p : HandleSphere q × ManifoldHalfSpace (m + 2) => p.2.1) p :=
    ((manifoldModel (m + 2)).contMDiff.comp contMDiff_snd).contMDiffAt
  have ht : ContMDiffAt ((𝓡 (q - 1)).prod (manifoldModel (m + 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (fun p : HandleSphere q × ManifoldHalfSpace (m + 2) => WithLp.toLp 2 (Fin.tail p.2.1)) p := by
    have h₁ : ContDiff ℝ ∞ fun w : Fin (m + 2) → ℝ => WithLp.toLp 2 (Fin.tail w) :=
      PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id i.succ)
    exact h₁.contMDiff.contMDiffAt.comp p hv
  refine (T.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.contMDiffAt.comp p
    (contMDiffAt_fst.prodMk ht)).prodMk (contMDiffAt_interval ?_)
  have h₀ : ContMDiffAt ((𝓡 (q - 1)).prod (manifoldModel (m + 2))) 𝓘(ℝ) ∞
      (fun p : HandleSphere q × ManifoldHalfSpace (m + 2) => p.2.1 0) p :=
    (contDiff_pi.1 contDiff_id 0).contDiffAt.contMDiffAt.comp p hv
  have hc : ContDiffAt ℝ ∞ (fun r : ℝ => 1 - r / (2 * (1 + r))) (p.2.1 0) := by
    have h : (0 : ℝ) ≤ p.2.1 0 := p.2.2 0 rfl
    exact contDiffAt_const.sub (contDiffAt_id.div
      (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id))
      (show (2 : ℝ) * (1 + p.2.1 0) ≠ 0 by positivity))
  have := hc.contMDiffAt.comp p h₀
  exact this

theorem isLocalDiffeomorph_attachFun :
    IsLocalDiffeomorph ((𝓡 (q - 1)).prod (manifoldModel (m + 2))) (cobordismModel (k + 1)) ∞
      (attachFun T) := by
  intro p
  have : Nonempty (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) := ⟨(p.1, 0)⟩
  have hT := T.isSmoothOpenEmbedding.isOpenEmbedding
  set g := hT.toOpenPartialHomeomorph T.toFun with hg
  have hgT : ∀ x, g.symm (T.toFun x) = x := fun x => hT.toOpenPartialHomeomorph_left_inv T.toFun
  have hginv : ∀ y ∈ range T.toFun,
      ContMDiffAt (manifoldModel (k + 1)) ((𝓡 (q - 1)).prod (𝓡 (m + 1))) ∞ g.symm y := by
    rintro y ⟨x, rfl⟩
    refine contMDiffAt_of_comp_isLocalDiffeomorphAt
      (T.isSmoothOpenEmbedding.isLocalDiffeomorph x) ?_
    rw [show g.symm ∘ T.toFun = id from funext hgT]
    exact contMDiffAt_id
  let back : V × unitInterval → HandleSphere q × ManifoldHalfSpace (m + 2) := fun w =>
    ((g.symm w.1).1, ⟨Fin.cons (max (collarBack w.2) 0) (g.symm w.1).2.ofLp, fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact le_max_right _ _⟩)
  set W : Set (V × unitInterval) := range T.toFun ×ˢ {τ : unitInterval | (1 : ℝ) / 2 < τ} with hW
  have hWo : IsOpen W :=
    hT.isOpen_range.prod (isOpen_lt continuous_const continuous_subtype_val)
  have hfwd : ∀ x, attachFun T x ∈ W := fun x =>
    ⟨mem_range_self _, half_lt_collarTime _ (x.2.2 0 rfl)⟩
  have hleft : ∀ x, back (attachFun T x) = x := by
    intro x
    have h₁ : g.symm (attachFun T x).1 = (x.1, WithLp.toLp 2 (Fin.tail x.2.1)) := hgT _
    have h₂ : collarBack (attachFun T x).2 = x.2.1 0 := collarBack_collarTime _ (x.2.2 0 rfl)
    refine Prod.ext (congrArg Prod.fst h₁ :) (Subtype.ext ?_)
    change (Fin.cons (max (collarBack (attachFun T x).2) 0) (g.symm (attachFun T x).1).2.ofLp :
      Fin (m + 2) → ℝ) = x.2.1
    rw [h₂, h₁, max_eq_left (show (0 : ℝ) ≤ x.2.1 0 from x.2.2 0 rfl)]
    exact Fin.cons_self_tail x.2.1
  have hright : ∀ w ∈ W, attachFun T (back w) = w := by
    rintro ⟨y, τ⟩ ⟨⟨x, rfl⟩, hτ⟩
    have h₀ := collarBack_nonneg τ hτ
    have h₁ : g.symm (T.toFun x) = x := hgT x
    have hz : (back (T.toFun x, τ)).2.1 = Fin.cons (collarBack τ) x.2.ofLp := by
      change (Fin.cons (max (collarBack τ) 0) (g.symm (T.toFun x)).2.ofLp : Fin (m + 2) → ℝ) = _
      rw [h₁, max_eq_left h₀]
    refine Prod.ext ?_ ?_
    · change T.toFun ((g.symm (T.toFun x)).1, WithLp.toLp 2 (Fin.tail (back (T.toFun x, τ)).2.1)) =
        T.toFun x
      rw [hz, h₁, Fin.tail_cons]
    · change collarTime ((back (T.toFun x, τ)).2.1 0) ((back (T.toFun x, τ)).2.2 0 rfl) = τ
      have h0 : (back (T.toFun x, τ)).2.1 0 = collarBack τ := by rw [hz, Fin.cons_zero]
      simp only [h0]
      exact collarTime_collarBack τ hτ h₀
  have hback : ContMDiffOn (cobordismModel (k + 1)) ((𝓡 (q - 1)).prod (manifoldModel (m + 2))) ∞
      back W := by
    rintro ⟨y, τ⟩ ⟨hy, hτ⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h₁ : ContMDiffAt (cobordismModel (k + 1)) ((𝓡 (q - 1)).prod (𝓡 (m + 1))) ∞
        (fun w : V × unitInterval => g.symm w.1) (y, τ) :=
      (hginv y hy).comp (y, τ) contMDiffAt_fst
    refine (contMDiffAt_fst.comp _ h₁).prodMk (contMDiffAt_of_model (manifoldModel (m + 2)) ?_)
    have h₂ : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞
        (fun w : V × unitInterval => (w.2 : ℝ)) (y, τ) :=
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt
    have h₃ : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞
        (fun w : V × unitInterval => collarBack w.2) (y, τ) := by
      have h : ContDiffAt ℝ ∞ collarBack (τ : ℝ) :=
        (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).div
          ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)
          (by
            have : (1 : ℝ) / 2 < τ := hτ
            change (2 : ℝ) * τ - 1 ≠ 0
            exact (by linarith : (0 : ℝ) < 2 * τ - 1).ne')
      exact h.contMDiffAt.comp (y, τ) h₂
    have h₄ : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
        (fun w : V × unitInterval => (g.symm w.1).2) (y, τ) := contMDiffAt_snd.comp _ h₁
    have h₅ : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞
        (fun w : V × unitInterval =>
          (Fin.cons (collarBack w.2) (g.symm w.1).2.ofLp : Fin (m + 2) → ℝ)) (y, τ) := by
      refine contMDiffAt_pi_module_iff.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h₃
      · exact (contDiff_euclidean.1 contDiff_id j).contDiffAt.contMDiffAt.comp (y, τ) h₄
    refine h₅.congr_of_eventuallyEq ?_
    have h : ∀ᶠ w : V × unitInterval in 𝓝 (y, τ), (1 : ℝ) / 2 < w.2 :=
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).mem_nhds hτ
    filter_upwards [h] with w hw
    change (Fin.cons (max (collarBack w.2) 0) (g.symm w.1).2.ofLp : Fin (m + 2) → ℝ) = _
    rw [max_eq_left (collarBack_nonneg w.2 hw)]
  let Φ : PartialDiffeomorph ((𝓡 (q - 1)).prod (manifoldModel (m + 2))) (cobordismModel (k + 1))
      (HandleSphere q × ManifoldHalfSpace (m + 2)) (V × unitInterval) ∞ := {
    toFun := attachFun T
    invFun := back
    source := univ
    target := W
    map_source' := fun x _ => hfwd x
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun x _ => hleft x
    right_inv' := hright
    open_source := isOpen_univ
    open_target := hWo
    contMDiffOn_toFun := (contMDiff_attachFun T).contMDiffOn
    contMDiffOn_invFun := hback }
  exact Φ.isLocalDiffeomorphAt _ _ ∞ (mem_univ p)

def cylinderTube : AttachingTube (cylinder V) q (m + 1) where
  dim_eq := by
    have := T.dim_eq
    omega
  toFun := attachFun T
  isSmoothOpenEmbedding :=
    ⟨.of_continuous_injective_isOpenMap (contMDiff_attachFun T).continuous (injective_attachFun T)
      (isLocalDiffeomorph_attachFun T).isOpenMap, isLocalDiffeomorph_attachFun T⟩

theorem mem_core_cylinderTube (w : V × unitInterval) :
    w ∈ (cylinderTube T).core ↔ ∃ s, w = (T.toFun (s, 0), 1) := by
  have h : ∀ s : HandleSphere q, attachFun T (s, halfSpaceOrigin (m + 2)) =
      (T.toFun (s, 0), 1) := fun s => Prod.ext (by rfl)
    (collarTime_of_eq_zero _ ((halfSpaceOrigin (m + 2)).2 0 rfl) rfl)
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s, h s⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, h s⟩

theorem mem_complement_cylinderTube (x : V) (t : unitInterval) (ht : (t : ℝ) < 1) :
    ((x, t) : (cylinder V).carrier) ∈ (cylinderTube T).complement := fun h => by
  obtain ⟨s, hs⟩ := (mem_core_cylinderTube T _).1 h
  exact ht.ne (congrArg (fun z : V × unitInterval => (z.2 : ℝ)) hs)

theorem mem_complement_cylinderTube' (x : V) (t : unitInterval) (hx : ∀ s, x ≠ T.toFun (s, 0)) :
    ((x, t) : (cylinder V).carrier) ∈ (cylinderTube T).complement := fun h => by
  obtain ⟨s, hs⟩ := (mem_core_cylinderTube T _).1 h
  exact hx s (congrArg Prod.fst hs)

end Tube

section Handle

variable {k q m : ℕ} (h : q + m = k + 1)

def discEmbedding :
    ModelEmbedding ((𝓡 q).prod (𝓡 (m + 1))) (cobordismModel (k + 1)) := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) =
      finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_self]
  let e := ContinuousLinearEquiv.ofFinrankEq hd
  let A : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) ≃L[ℝ]
      ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin m)) × ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr e).trans
      (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm
  let P : OpenPartialHomeomorph
      ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin m)) × ℝ)
      (ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1) :=
    (show OpenPartialHomeomorph (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin m))
      (ManifoldHalfSpace (k + 1)) from (newEmbedding h).toOpenPartialHomeomorph).prod lineExp
  refine {
    toOpenPartialHomeomorph := show OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)))
      (ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1) from
        A.toHomeomorph.toOpenPartialHomeomorph.trans P
    source_eq := ?_
    smooth := ?_
    smooth_symm := ?_ }
  · change (univ : Set _) ∩ A ⁻¹' ((newEmbedding h).source ×ˢ (univ : Set ℝ)) = univ
    rw [(newEmbedding h).source_eq, univ_prod_univ, preimage_univ, inter_univ]
  · have hA : ContMDiff ((𝓡 q).prod (𝓡 (m + 1)))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin m)) × ℝ) ∞
        (fun p => A (((𝓡 q).prod (𝓡 (m + 1))) p)) :=
      A.contDiff.contMDiff.comp ((𝓡 q).prod (𝓡 (m + 1))).contMDiff
    have h₁ : ContMDiff ((𝓡 q).prod (𝓡 (m + 1))) ((𝓡 q).prod (𝓡 m)) ∞
        (fun p => ((𝓡 q).prod (𝓡 m)).symm (A (((𝓡 q).prod (𝓡 (m + 1))) p)).1) :=
      contMDiff_ofModel.comp (contDiff_fst.contMDiff.comp hA)
    have h₂ : ContMDiff ((𝓡 q).prod (𝓡 (m + 1))) 𝓘(ℝ) ∞
        (fun p => (A (((𝓡 q).prod (𝓡 (m + 1))) p)).2) := contDiff_snd.contMDiff.comp hA
    have h₃ : ContDiff ℝ ∞ fun t : ℝ => timeCoordinate (Real.exp t) :=
      PiLp.contDiff_toLp.comp (contDiff_pi.2 fun _ => Real.contDiff_exp)
    have key := ((newEmbedding h).smooth.comp h₁).prodMk
      (show ContMDiff ((𝓡 q).prod (𝓡 (m + 1))) (𝓡∂ 1) ∞
          (fun p => lineExp (A (((𝓡 q).prod (𝓡 (m + 1))) p)).2) from
        fun p => contMDiffAt_of_model (𝓡∂ 1) ((h₃.contMDiff.comp h₂) p))
    rw [chartedSpaceSelf_prod] at key
    exact key
  · have h₁ : ContMDiffOn (cobordismModel (k + 1)) ((𝓡 q).prod (𝓡 m)) ∞
        (fun y : ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1 => (newEmbedding h).symm y.1)
        {y : ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1 | 0 < y.1.1 0 ∧ 0 < y.2.1 0} :=
      (newEmbedding h).smooth_symm.comp contMDiffOn_fst fun y hy =>
        show y.1 ∈ (newEmbedding h).target from ⟨hy.1, mem_univ _⟩
    have h₂ : ContMDiffOn (cobordismModel (k + 1)) 𝓘(ℝ) ∞
        (fun y : ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1 => Real.log (y.2.1 0))
        {y : ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1 | 0 < y.1.1 0 ∧ 0 < y.2.1 0} := by
      intro y hy
      refine ContMDiffAt.contMDiffWithinAt ?_
      have h₃ : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞
          (fun z : ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1 => z.2.1 0) y :=
        ((contDiff_euclidean.1 contDiff_id 0).contMDiff.comp
          ((𝓡∂ 1).contMDiff.comp contMDiff_snd)).contMDiffAt
      exact (Real.contDiffAt_log.2 hy.2.ne').contMDiffAt.comp y h₃
    have h₃ := (contMDiff_toModel.comp_contMDiffOn h₁).prodMk_space h₂
    have h₄ := (contMDiff_ofModel.comp A.symm.contDiff.contMDiff).comp_contMDiffOn h₃
    have h₅ := h₄.mono (show (A.toHomeomorph.toOpenPartialHomeomorph.trans P).target ⊆
        {y | 0 < y.1.1 0 ∧ 0 < y.2.1 0} from fun y hy => ⟨hy.1.1.1, hy.1.2⟩)
    rw [chartedSpaceSelf_prod] at h₅
    exact h₅

def rimEmbedding :
    ModelEmbedding ((𝓡 q).prod ((𝓡 m).prod (𝓡∂ 1))) (cobordismModel (k + 1)) := by
  let P : OpenPartialHomeomorph
      ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin m)) × EuclideanHalfSpace 1)
      (ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1) :=
    (show OpenPartialHomeomorph (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin m))
      (ManifoldHalfSpace (k + 1)) from (newEmbedding h).toOpenPartialHomeomorph).prod
        (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
  refine {
    toOpenPartialHomeomorph := show OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin m) × EuclideanHalfSpace 1)
      (ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1) from
        (Homeomorph.prodAssoc _ _ _).symm.toOpenPartialHomeomorph.trans P
    source_eq := ?_
    smooth := ?_
    smooth_symm := ?_ }
  · change (univ : Set _) ∩ (Homeomorph.prodAssoc _ _ _).symm ⁻¹'
      ((newEmbedding h).source ×ˢ (univ : Set (EuclideanHalfSpace 1))) = univ
    rw [(newEmbedding h).source_eq, univ_prod_univ, preimage_univ, inter_univ]
  · have hI := ((𝓡 q).prod ((𝓡 m).prod (𝓡∂ 1))).contMDiff (n := ∞)
    have h₁ : ContMDiff ((𝓡 q).prod ((𝓡 m).prod (𝓡∂ 1))) ((𝓡 q).prod (𝓡 m)) ∞
        (fun p => ((𝓡 q).prod (𝓡 m)).symm
          ((((𝓡 q).prod ((𝓡 m).prod (𝓡∂ 1))) p).1,
            (((𝓡 q).prod ((𝓡 m).prod (𝓡∂ 1))) p).2.1)) :=
      contMDiff_ofModel.comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff.comp
        hI)
    have key := ((newEmbedding h).smooth.comp h₁).prodMk
      (show ContMDiff ((𝓡 q).prod ((𝓡 m).prod (𝓡∂ 1))) (𝓡∂ 1) ∞ (fun p => p.2.2) from
        fun p => contMDiffAt_of_model (𝓡∂ 1)
          (((contDiff_snd.comp contDiff_snd).contMDiff.comp hI) p))
    rw [chartedSpaceSelf_prod] at key
    exact key
  · have h₁ : ContMDiffOn (cobordismModel (k + 1)) ((𝓡 q).prod (𝓡 m)) ∞
        (fun y : ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1 => (newEmbedding h).symm y.1)
        {y : ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1 | 0 < y.1.1 0} :=
      (newEmbedding h).smooth_symm.comp contMDiffOn_fst fun y hy =>
        show y.1 ∈ (newEmbedding h).target from ⟨hy, mem_univ _⟩
    have h₂ := contMDiff_toModel.comp_contMDiffOn h₁
    have h₃ := (contDiff_fst.contMDiff.comp_contMDiffOn h₂).prodMk_space
      ((contDiff_snd.contMDiff.comp_contMDiffOn h₂).prodMk_space
        (((𝓡∂ 1).contMDiff.comp contMDiff_snd).contMDiffOn
          (s := {y : ManifoldHalfSpace (k + 1) × EuclideanHalfSpace 1 | 0 < y.1.1 0})))
    have h₄ := ((𝓡 q).prod ((𝓡 m).prod (𝓡∂ 1))).contMDiffOn_symm.comp h₃ fun y _ =>
      ⟨(((newEmbedding h).symm y.1).1, ((newEmbedding h).symm y.1).2, y.2), rfl⟩
    have key := h₄.congr fun y _ =>
      (((𝓡 q).prod ((𝓡 m).prod (𝓡∂ 1))).left_inv
        (((newEmbedding h).symm y.1).1, ((newEmbedding h).symm y.1).2, y.2)).symm
    have h₅ := key.mono
      (show ((Homeomorph.prodAssoc (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin m))
        (EuclideanHalfSpace 1)).symm.toOpenPartialHomeomorph.trans P).target ⊆
          {y | 0 < y.1.1 0} from fun y hy => hy.1.1.1)
    rw [chartedSpaceSelf_prod] at h₅
    exact h₅

end Handle

section Pieces

variable {k q m : ℕ} (h : q + m = k + 1)

abbrev DiscPiece : Type := Recharted (discEmbedding h) (openUnitBall q × openUnitBall (m + 1))

abbrev RimPiece : Type := Recharted (rimEmbedding h) (openUnitBall q × handleCollar (m + 1))

def DiscRim (d : DiscPiece h) (e : RimPiece h) : Prop :=
  let a : openUnitBall q × openUnitBall (m + 1) := ofRecharted _ _ d
  let b : openUnitBall q × handleCollar (m + 1) := ofRecharted _ _ e
  a.1 = b.1 ∧ (a.2 : EuclideanSpace ℝ (Fin (m + 1))) = rimPoint b.2

theorem norm_rimPoint (p : handleCollar (m + 1)) : ‖rimPoint p‖ = 1 - (p.1.2 : ℝ) := by
  rw [rimPoint, norm_smul, norm_coe_handleSphere, mul_one,
    Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2.2)]

theorem half_lt_norm_rimPoint (p : handleCollar (m + 1)) : (1 : ℝ) / 2 < ‖rimPoint p‖ := by
  have h : (p.1.2 : ℝ) < 1 / 2 := p.2
  rw [norm_rimPoint]
  linarith

theorem injective_rimPoint : Injective (rimPoint : handleCollar (m + 1) → _) := fun p p' h => by
  have hn := congrArg norm h
  rw [norm_rimPoint, norm_rimPoint] at hn
  have ht : p.1.2 = p'.1.2 := Subtype.ext (by linarith)
  have hp : (1 : ℝ) - p.1.2 ≠ 0 := by
    have : (p.1.2 : ℝ) < 1 / 2 := p.2
    exact (by linarith : (0 : ℝ) < 1 - p.1.2).ne'
  unfold rimPoint at h
  rw [← ht] at h
  exact Subtype.ext (Prod.ext (Subtype.ext (smul_right_injective _ hp h)) ht)

theorem contMDiff_rimPoint :
    ContMDiff ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (rimPoint : handleCollar (m + 1) → _) := by
  have hv : ContMDiff ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))
      ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)) ∞ (Subtype.val : handleCollar (m + 1) → _) :=
    contMDiff_subtype_val
  refine (contMDiff_const.sub ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).comp hv)).smul
    ((contMDiff_coe_handleSphere (m + 1)).comp (contMDiff_fst.comp hv))

theorem isSmoothMatching_discRim : IsSmoothMatching (cobordismModel (k + 1)) (DiscRim h) where
  right_unique := by
    intro d e e' h₁ h₂
    change (show openUnitBall q × handleCollar (m + 1) from e) =
      (show openUnitBall q × handleCollar (m + 1) from e')
    exact Prod.ext (h₁.1.symm.trans h₂.1) (injective_rimPoint (h₁.2.symm.trans h₂.2))
  left_unique := by
    intro d d' e h₁ h₂
    change (show openUnitBall q × openUnitBall (m + 1) from d) =
      (show openUnitBall q × openUnitBall (m + 1) from d')
    exact Prod.ext (h₁.1.trans h₂.1.symm) (Subtype.ext (h₁.2.trans h₂.2.symm))
  isClosed := by
    have ha : Continuous fun p : DiscPiece h × RimPiece h =>
        (ofRecharted _ _ p.1 : openUnitBall q × openUnitBall (m + 1)) :=
      (contMDiff_ofRecharted (discEmbedding h) _).continuous.comp continuous_fst
    have hb : Continuous fun p : DiscPiece h × RimPiece h =>
        (ofRecharted _ _ p.2 : openUnitBall q × handleCollar (m + 1)) :=
      (contMDiff_ofRecharted (rimEmbedding h) _).continuous.comp continuous_snd
    exact (isClosed_eq (continuous_fst.comp ha) (continuous_fst.comp hb)).inter
      (isClosed_eq (continuous_subtype_val.comp (continuous_snd.comp ha))
        (contMDiff_rimPoint.continuous.comp (continuous_snd.comp hb)))
  extendLeft := by
    intro d e hde
    set a : openUnitBall q × openUnitBall (m + 1) := ofRecharted _ _ d with ha
    set b : openUnitBall q × handleCollar (m + 1) := ofRecharted _ _ e with hb
    obtain ⟨_, h₂⟩ := hde
    change (a.2 : EuclideanSpace ℝ (Fin (m + 1))) = rimPoint b.2 at h₂
    have hz : (1 : ℝ) / 2 < ‖(a.2 : EuclideanSpace ℝ (Fin (m + 1)))‖ := by
      rw [h₂]
      exact half_lt_norm_rimPoint _
    have hz0 : (a.2 : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 :=
      norm_ne_zero_iff.1 (by linarith : (0 : ℝ) < _).ne'
    let z : openUnitBall q × openUnitBall (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun c => c.2
    let t : openUnitBall q × openUnitBall (m + 1) → unitInterval := fun c =>
      ⟨1 - ‖z c‖, by
        have : ‖z c‖ < 1 := mem_ball_zero_iff.1 c.2.2
        exact ⟨by linarith, by linarith [norm_nonneg (z c)]⟩⟩
    let F : openUnitBall q × openUnitBall (m + 1) → HandleSphere (m + 1) × unitInterval := fun c =>
      (normalizeTo b.2.1.1 (z c), t c)
    have hzs : ContMDiffAt ((𝓡 q).prod (𝓡 (m + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ z a :=
      (contMDiff_subtype_val.comp contMDiff_snd).contMDiffAt
    have hF : ContMDiffAt ((𝓡 q).prod (𝓡 (m + 1))) ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)) ∞ F a := by
      refine ((contMDiffAt_normalizeTo b.2.1.1 (x := z a) hz0).comp a hzs).prodMk
        (contMDiffAt_interval ?_)
      have hn : ContMDiffAt ((𝓡 q).prod (𝓡 (m + 1))) 𝓘(ℝ) ∞ (fun c => ‖z c‖) a :=
        (contDiffAt_norm ℝ hz0 : ContDiffAt ℝ ∞ norm (z a)).contMDiffAt.comp a hzs
      exact contMDiffAt_const.sub hn
    have hFmem : F a ∈ handleCollar (m + 1) :=
      show 1 - ‖(a.2 : EuclideanSpace ℝ (Fin (m + 1)))‖ < 1 / 2 by linarith
    have : ∀ c, Decidable (F c ∈ handleCollar (m + 1)) := fun _ => Classical.dec _
    let G : openUnitBall q × openUnitBall (m + 1) → openUnitBall q × handleCollar (m + 1) :=
      fun c => (c.1, liftTo (handleCollar (m + 1)) b.2 F c)
    have hG : ContMDiffAt ((𝓡 q).prod (𝓡 (m + 1)))
        ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))) ∞ G a :=
      contMDiffAt_fst.prodMk (contMDiffAt_liftTo _ _ hF hFmem)
    refine ⟨fun d' => toRecharted (rimEmbedding h) _ (G (ofRecharted _ _ d')), ?_, ?_⟩
    · exact (contMDiff_toRecharted (rimEmbedding h) _ _).comp d
        (hG.comp d (contMDiff_ofRecharted (discEmbedding h) _ d))
    · have h₃ : ∀ᶠ c in 𝓝 a, (1 : ℝ) / 2 < ‖z c‖ :=
        hzs.continuousAt.norm.eventually (lt_mem_nhds hz)
      have h₄ := eventually_liftTo (handleCollar (m + 1)) b.2 hF.continuousAt hFmem
      have h₅ := (contMDiff_ofRecharted (discEmbedding h) _).continuous.continuousAt.eventually
        (show ∀ᶠ c in 𝓝 (ofRecharted (discEmbedding h) _ d),
          (1 : ℝ) / 2 < ‖z c‖ ∧ (liftTo (handleCollar (m + 1)) b.2 F c).1 = F c from h₃.and h₄)
      filter_upwards [h₅] with d' hd'
      set c : openUnitBall q × openUnitBall (m + 1) := ofRecharted _ _ d' with hc
      refine ⟨rfl, ?_⟩
      change z c = rimPoint (liftTo (handleCollar (m + 1)) b.2 F c)
      rw [rimPoint, hd'.2]
      change z c = (1 - (1 - ‖z c‖)) • (normalizeTo b.2.1.1 (z c) : EuclideanSpace ℝ (Fin (m + 1)))
      rw [sub_sub_cancel, norm_smul_normalizeTo]
  extendRight := by
    intro d e hde
    set a : openUnitBall q × openUnitBall (m + 1) := ofRecharted _ _ d with ha
    set b : openUnitBall q × handleCollar (m + 1) := ofRecharted _ _ e with hb
    obtain ⟨_, h₂⟩ := hde
    change (a.2 : EuclideanSpace ℝ (Fin (m + 1))) = rimPoint b.2 at h₂
    let R : openUnitBall q × handleCollar (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun c => rimPoint c.2
    have hR : ContMDiffAt ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ R b :=
      (contMDiff_rimPoint.comp contMDiff_snd).contMDiffAt
    have hRmem : R b ∈ openUnitBall (m + 1) := by
      change rimPoint b.2 ∈ openUnitBall (m + 1)
      rw [← h₂]
      exact a.2.2
    have : ∀ c, Decidable (R c ∈ openUnitBall (m + 1)) := fun _ => Classical.dec _
    let G : openUnitBall q × handleCollar (m + 1) → openUnitBall q × openUnitBall (m + 1) :=
      fun c => (c.1, liftTo (openUnitBall (m + 1)) a.2 R c)
    have hG : ContMDiffAt ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)))
        ((𝓡 q).prod (𝓡 (m + 1))) ∞ G b :=
      contMDiffAt_fst.prodMk (contMDiffAt_liftTo _ _ hR hRmem)
    refine ⟨fun e' => toRecharted (discEmbedding h) _ (G (ofRecharted _ _ e')), ?_, ?_⟩
    · exact (contMDiff_toRecharted (discEmbedding h) _ _).comp e
        (hG.comp e (contMDiff_ofRecharted (rimEmbedding h) _ e))
    · have h₄ := eventually_liftTo (openUnitBall (m + 1)) a.2 hR.continuousAt hRmem
      have h₅ := (contMDiff_ofRecharted (rimEmbedding h) _).continuous.continuousAt.eventually
        (show ∀ᶠ c in 𝓝 (ofRecharted (rimEmbedding h) _ e),
          (liftTo (openUnitBall (m + 1)) a.2 R c : EuclideanSpace ℝ (Fin (m + 1))) = R c from h₄)
      filter_upwards [h₅] with e' he'
      exact ⟨rfl, he'⟩

abbrev HandlePiece : Type := Glued (isSmoothMatching_discRim h).toIsPartialMatching

def discIncl : DiscPiece h → HandlePiece h := glueInl (isSmoothMatching_discRim h).toIsPartialMatching

def rimIncl : RimPiece h → HandlePiece h := glueInr (isSmoothMatching_discRim h).toIsPartialMatching

def discCoord (d : openUnitBall q × openUnitBall (m + 1)) :
    EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) := (d.1, d.2)

def rimCoord (e : openUnitBall q × handleCollar (m + 1)) :
    EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) := (e.1, rimPoint e.2)

def coord : HandlePiece h → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) :=
  Quotient.lift (Sum.elim (fun d => discCoord (ofRecharted _ _ d))
    (fun e => rimCoord (ofRecharted _ _ e))) fun x y hxy => by
      cases x with
      | inl d =>
        cases y with
        | inl d' =>
          have hd : d = d' := hxy
          rw [hd]
        | inr e =>
          have hde : DiscRim h d e := hxy
          exact Prod.ext (congrArg Subtype.val hde.1) hde.2
      | inr e =>
        cases y with
        | inl d =>
          have hde : DiscRim h d e := hxy
          exact (Prod.ext (congrArg Subtype.val hde.1) hde.2).symm
        | inr e' =>
          have he : e = e' := hxy
          rw [he]

theorem coord_discIncl (d : DiscPiece h) :
    coord h (discIncl h d) = discCoord (ofRecharted _ _ d) := rfl

theorem coord_rimIncl (e : RimPiece h) :
    coord h (rimIncl h e) = rimCoord (ofRecharted _ _ e) := rfl

theorem range_discIncl_union_range_rimIncl :
    range (discIncl h) ∪ range (rimIncl h) = univ :=
  range_glueInl_union_range_glueInr _

theorem continuous_coord : Continuous (coord h) := by
  refine Continuous.quotient_lift (continuous_sum_dom.2 ⟨?_, ?_⟩) _
  · have hd := (contMDiff_ofRecharted (discEmbedding h)
      (openUnitBall q × openUnitBall (m + 1))).continuous
    exact (continuous_subtype_val.comp (continuous_fst.comp hd)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp hd))
  · have he := (contMDiff_ofRecharted (rimEmbedding h)
      (openUnitBall q × handleCollar (m + 1))).continuous
    exact (continuous_subtype_val.comp (continuous_fst.comp he)).prodMk
      (contMDiff_rimPoint.continuous.comp (continuous_snd.comp he))

theorem injective_coord : Injective (coord h) := by
  intro w w' hw
  have hm := (isSmoothMatching_discRim h).toIsPartialMatching
  have mixed : ∀ d e, coord h (discIncl h d) = coord h (rimIncl h e) →
      discIncl h d = rimIncl h e := fun d e hde => by
    refine (glueInl_eq_glueInr hm).2 ?_
    exact ⟨Subtype.ext (congrArg Prod.fst hde), congrArg Prod.snd hde⟩
  have hx : w ∈ range (discIncl h) ∪ range (rimIncl h) :=
    range_discIncl_union_range_rimIncl h ▸ mem_univ w
  have hy : w' ∈ range (discIncl h) ∪ range (rimIncl h) :=
    range_discIncl_union_range_rimIncl h ▸ mem_univ w'
  rcases hx with ⟨d, rfl⟩ | ⟨e, rfl⟩ <;> rcases hy with ⟨d', rfl⟩ | ⟨e', rfl⟩
  · refine congrArg _ ?_
    change (show openUnitBall q × openUnitBall (m + 1) from d) =
      (show openUnitBall q × openUnitBall (m + 1) from d')
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hw)) (Subtype.ext (congrArg Prod.snd hw))
  · exact mixed d e' hw
  · exact (mixed d' e hw.symm).symm
  · refine congrArg _ ?_
    change (show openUnitBall q × handleCollar (m + 1) from e) =
      (show openUnitBall q × handleCollar (m + 1) from e')
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hw))
      (injective_rimPoint (congrArg Prod.snd hw))

theorem norm_coord_snd_le (w : HandlePiece h) : ‖(coord h w).2‖ ≤ 1 := by
  have hx : w ∈ range (discIncl h) ∪ range (rimIncl h) :=
    range_discIncl_union_range_rimIncl h ▸ mem_univ w
  rcases hx with ⟨d, rfl⟩ | ⟨e, rfl⟩
  · exact (mem_ball_zero_iff.1 (ofRecharted (discEmbedding h)
      (openUnitBall q × openUnitBall (m + 1)) d).2.2).le
  · exact norm_rimPoint_le _

end Pieces

section Attach

variable {k q m : ℕ} {V : CompactManifold.{u} (manifoldModel (k + 1))} (T : SurgeryTube V q m)
  (h : q + m = k + 1)

def AttachRel (a : (cylinderTube T).complement) (w : HandlePiece h) : Prop :=
  ∃ s : HandleSphere q, (coord h w).1 = ‖(coord h w).1‖ • (s : EuclideanSpace ℝ (Fin q)) ∧
    (a : (cylinder V).carrier) = attachFun T (s, handlePoint ‖(coord h w).1‖ (norm_nonneg _)
      (coord h w).2 (norm_coord_snd_le h w))

variable {T h}

theorem AttachRel.norm_ne_zero {a : (cylinderTube T).complement} {w : HandlePiece h}
    (haw : AttachRel T h a w) : ‖(coord h w).1‖ ≠ 0 := by
  obtain ⟨s, _, ha⟩ := haw
  intro h0
  refine a.2 ((mem_core_cylinderTube T a.1).2 ⟨s, ha.trans (Prod.ext ?_ ?_)⟩)
  · refine congrArg T.toFun (Prod.ext rfl ?_)
    refine PiLp.ext fun j => ?_
    change ‖(coord h w).1‖ * (2 * (coord h w).2 j / (1 + ‖(coord h w).2‖ ^ 2)) = 0
    rw [h0, zero_mul]
  · refine collarTime_of_eq_zero _ ((handlePoint _ (norm_nonneg _) _
      (norm_coord_snd_le h w)).2 0 rfl) ?_
    change ‖(coord h w).1‖ * ((1 - ‖(coord h w).2‖ ^ 2) / (1 + ‖(coord h w).2‖ ^ 2)) = 0
    rw [h0, zero_mul]

variable (T h)

theorem contMDiffAt_attachValue {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) Y]
    (s₀ : HandleSphere q) {x : Y → EuclideanSpace ℝ (Fin q)}
    {z : Y → EuclideanSpace ℝ (Fin (m + 1))} (hz : ∀ y, ‖z y‖ ≤ 1) {y : Y}
    (hx : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ x y)
    (hzs : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ z y)
    (hx0 : x y ≠ 0) :
    ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
      (fun y' => attachFun T (normalizeTo s₀ (x y'),
        handlePoint ‖x y'‖ (norm_nonneg _) (z y') (hz y'))) y := by
  refine (contMDiff_attachFun T).contMDiffAt.comp y (ContMDiffAt.prodMk ?_ ?_)
  · exact (contMDiffAt_normalizeTo s₀ hx0).comp y hx
  · have hn : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞ (fun y' => ‖x y'‖) y :=
      (contDiffAt_norm ℝ hx0 : ContDiffAt ℝ ∞ norm (x y)).contMDiffAt.comp y hx
    exact contMDiffAt_handlePoint (fun _ => norm_nonneg _) hz hn hzs

theorem extend_toOld {P : Type*} [TopologicalSpace P]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) P]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))
      (HandlePiece h)]
    [IsManifold (cobordismModel (k + 1)) ∞ (HandlePiece h)] {j : P → HandlePiece h}
    (hj : IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ j)
    {x : P → EuclideanSpace ℝ (Fin q)} {z : P → EuclideanSpace ℝ (Fin (m + 1))}
    (hz : ∀ p, ‖z p‖ ≤ 1) (hcoord : ∀ p, coord h (j p) = (x p, z p)) {p : P}
    (hx : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ x p)
    (hzs : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ z p)
    {a : (cylinderTube T).complement} (haw : AttachRel T h a (j p)) :
    ∃ g : HandlePiece h → (cylinderTube T).complement,
      ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ g (j p) ∧
        ∀ᶠ w in 𝓝 (j p), AttachRel T h (g w) w := by
  have hr := haw.norm_ne_zero
  obtain ⟨s, hs, ha⟩ := haw
  have hxp : (coord h (j p)).1 = x p := congrArg Prod.fst (hcoord p)
  have hzp : (coord h (j p)).2 = z p := congrArg Prod.snd (hcoord p)
  have hx0 : x p ≠ 0 := hxp ▸ norm_ne_zero_iff.1 hr
  let G : P → (cylinder V).carrier := fun p' => attachFun T (normalizeTo s (x p'),
    handlePoint ‖x p'‖ (norm_nonneg _) (z p') (hz p'))
  have hG : ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ G p :=
    contMDiffAt_attachValue T s hz hx hzs hx0
  have hsn : normalizeTo s (x p) = s := by
    rw [hxp] at hs hr
    conv_lhs => rw [hs]
    exact normalizeTo_smul s s (lt_of_le_of_ne (norm_nonneg _) hr.symm)
  have hGa : G p = (a : (cylinder V).carrier) := by
    rw [ha]
    change attachFun T (normalizeTo s (x p), handlePoint ‖x p‖ _ (z p) _) = _
    rw [hsn]
    congr 2
    simp only [hxp, hzp]
  have hGmem : G p ∈ (cylinderTube T).complement := hGa ▸ a.2
  have : ∀ p', Decidable (G p' ∈ (cylinderTube T).complement) := fun _ => Classical.dec _
  set inv := (hj p).localInverse with hinv
  have hinvp : inv (j p) = p := (hj p).localInverse_left_inv (hj p).localInverse_mem_target
  have hinvs : ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ inv (j p) :=
    (hj p).contMDiffOn_localInverse.contMDiffAt
      ((hj p).localInverse_open_source.mem_nhds (hj p).localInverse_mem_source)
  refine ⟨fun w => liftTo (cylinderTube T).complement a G (inv w), ?_, ?_⟩
  · have h₁ : ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
        (liftTo (cylinderTube T).complement a G) (inv (j p)) := by
      rw [hinvp]
      exact contMDiffAt_liftTo _ _ hG hGmem
    exact h₁.comp (j p) hinvs
  · have h₁ : ∀ᶠ p' in 𝓝 p, x p' ≠ 0 ∧
        (liftTo (cylinderTube T).complement a G p' : (cylinder V).carrier) = G p' :=
      (hx.continuousAt.eventually (isOpen_ne.mem_nhds hx0)).and
        (eventually_liftTo _ _ hG.continuousAt hGmem)
    have h₂ : ∀ᶠ w in 𝓝 (j p), x (inv w) ≠ 0 ∧
        (liftTo (cylinderTube T).complement a G (inv w) : (cylinder V).carrier) = G (inv w) :=
      hinvs.continuousAt.eventually (hinvp.symm ▸ h₁)
    have h₃ : ∀ᶠ w in 𝓝 (j p), j (inv w) = w := (hj p).localInverse_eventuallyEq_right
    filter_upwards [h₂, h₃] with w hw₁ hw₂
    set p' := inv w with hp'
    have hxw : (coord h w).1 = x p' := by rw [← hw₂, hcoord]
    have hzw : (coord h w).2 = z p' := by rw [← hw₂, hcoord]
    refine ⟨normalizeTo s (x p'), ?_, hw₁.2.trans ?_⟩
    · rw [hxw]
      exact (norm_smul_normalizeTo s (x p')).symm
    · change attachFun T (normalizeTo s (x p'), handlePoint ‖x p'‖ _ (z p') _) = _
      congr 2
      simp only [hxw, hzw]

theorem extend_toHandle
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))
      (HandlePiece h)]
    [IsManifold (cobordismModel (k + 1)) ∞ (HandlePiece h)]
    {a : (cylinderTube T).complement} {w : HandlePiece h} (haw : AttachRel T h a w)
    (build : ∀ (a₀ : (cylinderTube T).complement)
      (X : (cylinderTube T).complement → EuclideanSpace ℝ (Fin q))
      (Z : (cylinderTube T).complement → EuclideanSpace ℝ (Fin (m + 1))),
      (∀ a', ‖Z a'‖ ≤ 1) →
      ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ X a₀ →
      ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ Z a₀ →
      (X a₀, Z a₀) = coord h w →
      ∃ g : (cylinderTube T).complement → HandlePiece h,
        ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ g a₀ ∧
          ∀ᶠ a' in 𝓝 a₀, coord h (g a') = (X a', Z a')) :
    ∃ g : (cylinderTube T).complement → HandlePiece h,
      ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ g a ∧
        ∀ᶠ a' in 𝓝 a, AttachRel T h a' (g a') := by
  have hr := haw.norm_ne_zero
  obtain ⟨s, hs, ha⟩ := haw
  set r : ℝ := ‖(coord h w).1‖ with hrdef
  set v₀ : ManifoldHalfSpace (m + 2) := handlePoint r (norm_nonneg _) (coord h w).2
    (norm_coord_snd_le h w) with hv₀
  have hrv : radius v₀ = r := radius_handlePoint _ _ _ _
  have hv0 : radius v₀ ≠ 0 := by
    rw [hrv]
    exact hr
  have hl := isLocalDiffeomorph_attachFun T (s, v₀)
  set inv := hl.localInverse with hinv
  have hinva : inv (a : (cylinder V).carrier) = (s, v₀) := by
    rw [ha]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hsm : ContMDiffAt (cobordismModel (k + 1)) ((𝓡 (q - 1)).prod (manifoldModel (m + 2))) ∞
      (fun a' : (cylinderTube T).complement => inv (a' : (cylinder V).carrier)) a := by
    have h₁ : ContMDiffAt (cobordismModel (k + 1))
        ((𝓡 (q - 1)).prod (manifoldModel (m + 2))) ∞ inv (a : (cylinder V).carrier) := by
      rw [ha]
      exact hl.contMDiffOn_localInverse.contMDiffAt
        (hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source)
    have hval : ContMDiffAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
        (fun a' : (cylinderTube T).complement => (a' : (cylinder V).carrier)) a :=
      contMDiff_subtype_val.contMDiffAt
    exact h₁.comp a hval
  let P : (cylinderTube T).complement → HandleSphere q × ManifoldHalfSpace (m + 2) := fun a' =>
    inv (a' : (cylinder V).carrier)
  let X : (cylinderTube T).complement → EuclideanSpace ℝ (Fin q) := fun a' =>
    radius (P a').2 • ((P a').1 : EuclideanSpace ℝ (Fin q))
  let Z : (cylinderTube T).complement → EuclideanSpace ℝ (Fin (m + 1)) := fun a' =>
    stereo (P a').2
  have hPa : P a = (s, v₀) := hinva
  have hv : ContMDiffAt (cobordismModel (k + 1)) (manifoldModel (m + 2)) ∞
      (fun a' => (P a').2) a := contMDiffAt_snd.comp a hsm
  have hv0' : radius (P a).2 ≠ 0 := by
    rw [hPa]
    exact hv0
  have hX : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ X a := by
    have h₁ : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞ (fun a' => radius (P a').2) a :=
      ContMDiffAt.comp (g := radius) a (contMDiffAt_radius hv0') hv
    exact h₁.smul ((contMDiff_coe_handleSphere q).contMDiffAt.comp a
      (contMDiffAt_fst.comp a hsm))
  have hZ : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ Z a :=
    ContMDiffAt.comp (g := stereo) a (contMDiffAt_stereo hv0') hv
  have hXZ : (X a, Z a) = coord h w := by
    refine Prod.ext ?_ ?_
    · change radius (P a).2 • ((P a).1 : EuclideanSpace ℝ (Fin q)) = _
      rw [hPa, hrv]
      exact hs.symm
    · change stereo (P a).2 = _
      rw [hPa]
      exact stereo_handlePoint r (norm_nonneg _) (coord h w).2 (norm_coord_snd_le h w) hr
  obtain ⟨g, hg, hgc⟩ := build a X Z (fun a' => norm_stereo_le _) hX hZ hXZ
  refine ⟨g, hg, ?_⟩
  have hright : ∀ᶠ a' : (cylinderTube T).complement in 𝓝 a, attachFun T (P a') = a'.1 := by
    have h₁ : ∀ᶠ y in 𝓝 (a : (cylinder V).carrier), attachFun T (inv y) = y := by
      rw [ha]
      exact hl.localInverse_eventuallyEq_right
    have hc : ContinuousAt
        (fun a' : (cylinderTube T).complement => (a' : (cylinder V).carrier)) a :=
      continuous_subtype_val.continuousAt
    exact hc.eventually h₁
  filter_upwards [hright, hgc] with a' h₁ h₂
  have hv' : radius (P a').2 ≠ 0 := fun h0 => by
    have hzero : ∀ j, (P a').2.1 j = 0 := fun j => by
      have h₃ : WithLp.toLp 2 (P a').2.1 = 0 := norm_eq_zero.1 h0
      exact congrFun (congrArg WithLp.ofLp h₃) j
    refine a'.2 ((mem_core_cylinderTube T a'.1).2 ⟨(P a').1, h₁.symm.trans (Prod.ext ?_ ?_)⟩)
    · refine congrArg T.toFun (Prod.ext rfl ?_)
      exact PiLp.ext fun j => hzero j.succ
    · exact collarTime_of_eq_zero _ ((P a').2.2 0 rfl) (hzero 0)
  have hXn : ‖X a'‖ = radius (P a').2 := by
    change ‖radius (P a').2 • ((P a').1 : EuclideanSpace ℝ (Fin q))‖ = _
    rw [norm_smul, norm_coe_handleSphere, mul_one, Real.norm_of_nonneg (radius_nonneg _)]
  have hc₁ : (coord h (g a')).1 = X a' := congrArg Prod.fst h₂
  have hc₂ : (coord h (g a')).2 = Z a' := congrArg Prod.snd h₂
  refine ⟨(P a').1, ?_, h₁.symm.trans ?_⟩
  · rw [hc₁, hXn]
  · refine congrArg (attachFun T) (Prod.ext rfl ?_)
    refine (handlePoint_radius_stereo (P a').2 hv' (radius_nonneg _) (norm_stereo_le _)).symm.trans
      ?_
    have e₁ : radius (P a').2 = ‖(coord h (g a')).1‖ := by rw [hc₁, hXn]
    have e₂ : stereo (P a').2 = (coord h (g a')).2 := hc₂.symm
    simp only [e₁, e₂]

end Attach

section Matching

variable {k q m : ℕ} {V : CompactManifold.{u} (manifoldModel (k + 1))} (T : SurgeryTube V q m)
  (h : q + m = k + 1)

theorem attachFun_handlePoint_unit (s : HandleSphere q) (r : ℝ) (hr : 0 ≤ r)
    (z : EuclideanSpace ℝ (Fin (m + 1))) (hz : ‖z‖ ≤ 1) (hz1 : ‖z‖ = 1) :
    attachFun T (s, handlePoint r hr z hz) = (T.toFun (s, r • z), 1) := by
  refine Prod.ext (congrArg T.toFun (Prod.ext rfl (PiLp.ext fun j => ?_)))
    (collarTime_of_eq_zero _ ((handlePoint r hr z hz).2 0 rfl) ?_)
  · change r * (2 * z j / (1 + ‖z‖ ^ 2)) = r * z j
    rw [hz1]
    ring
  · change r * ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) = 0
    rw [hz1]
    ring

theorem isSmoothMatching_attach
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))
      (HandlePiece h)]
    [IsManifold (cobordismModel (k + 1)) ∞ (HandlePiece h)]
    (hd : IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ (discIncl h))
    (hr : IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ (rimIncl h)) :
    IsSmoothMatching (cobordismModel (k + 1)) (AttachRel T h) where
  right_unique := by
    intro a w w' hw hw'
    have hr0 := hw.norm_ne_zero
    obtain ⟨s, hx, ha⟩ := hw
    obtain ⟨s', hx', ha'⟩ := hw'
    obtain ⟨hs, hv⟩ := Prod.ext_iff.1 (injective_attachFun T (ha.symm.trans ha'))
    dsimp only at hs hv
    have hn : ‖(coord h w).1‖ = ‖(coord h w').1‖ := by
      have := congrArg radius hv
      rwa [radius_handlePoint, radius_handlePoint] at this
    have hz : (coord h w).2 = (coord h w').2 := by
      have := congrArg stereo hv
      rwa [stereo_handlePoint _ _ _ _ hr0, stereo_handlePoint _ _ _ _ (hn ▸ hr0)] at this
    refine injective_coord h (Prod.ext ?_ hz)
    rw [hx, hx', hn, hs]
  left_unique := by
    intro a a' w hw hw'
    have hr0 := hw.norm_ne_zero
    obtain ⟨s, hx, ha⟩ := hw
    obtain ⟨s', hx', ha'⟩ := hw'
    have hs : s = s' := Subtype.ext (smul_right_injective _ hr0 (hx.symm.trans hx'))
    exact Subtype.ext (ha.trans (hs ▸ ha'.symm))
  isClosed := by
    have hx : Continuous fun p : ((cylinderTube T).complement × HandlePiece h) × HandleSphere q =>
        (coord h p.1.2).1 :=
      continuous_fst.comp ((continuous_coord h).comp (continuous_snd.comp continuous_fst))
    have hz : Continuous fun p : ((cylinderTube T).complement × HandlePiece h) × HandleSphere q =>
        (coord h p.1.2).2 :=
      continuous_snd.comp ((continuous_coord h).comp (continuous_snd.comp continuous_fst))
    let Z : Set (((cylinderTube T).complement × HandlePiece h) × HandleSphere q) :=
      {p | (coord h p.1.2).1 = ‖(coord h p.1.2).1‖ • (p.2 : EuclideanSpace ℝ (Fin q))} ∩
      {p | (p.1.1 : (cylinder V).carrier) = attachFun T (p.2, handlePoint ‖(coord h p.1.2).1‖
        (norm_nonneg _) (coord h p.1.2).2 (norm_coord_snd_le h p.1.2))}
    have hZ : IsClosed Z := by
      refine (isClosed_eq hx (hx.norm.smul (continuous_subtype_val.comp continuous_snd))).inter
        (isClosed_eq ?_ ?_)
      · exact (show Continuous (Subtype.val :
          (cylinderTube T).complement → (cylinder V).carrier) from continuous_subtype_val).comp
          (continuous_fst.comp continuous_fst)
      · exact (contMDiff_attachFun T).continuous.comp (continuous_snd.prodMk
          (continuous_handlePoint (fun _ => norm_nonneg _) (fun _ => norm_coord_snd_le h _)
            hx.norm hz))
    have e : {p : (cylinderTube T).complement × HandlePiece h | AttachRel T h p.1 p.2} =
        Prod.fst '' Z := by
      ext p
      constructor
      · rintro ⟨s, h₁, h₂⟩
        exact ⟨(p, s), ⟨h₁, h₂⟩, rfl⟩
      · rintro ⟨⟨p', s⟩, ⟨h₁, h₂⟩, rfl⟩
        exact ⟨s, h₁, h₂⟩
    rw [e]
    exact isClosedMap_fst_of_compactSpace _ hZ
  extendLeft := by
    intro a w haw
    refine extend_toHandle T h haw fun a₀ X Z hZ hX hZs hXZ => ?_
    have hw : w ∈ range (discIncl h) ∪ range (rimIncl h) :=
      range_discIncl_union_range_rimIncl h ▸ mem_univ w
    rcases hw with ⟨d, rfl⟩ | ⟨e, rfl⟩
    · set c : openUnitBall q × openUnitBall (m + 1) := ofRecharted _ _ d with hc
      have h₁ : X a₀ = c.1 := congrArg Prod.fst hXZ
      have h₂ : Z a₀ = c.2 := congrArg Prod.snd hXZ
      have hXm : X a₀ ∈ openUnitBall q := h₁ ▸ c.1.2
      have hZm : Z a₀ ∈ openUnitBall (m + 1) := h₂ ▸ c.2.2
      have : ∀ a', Decidable (X a' ∈ openUnitBall q) := fun _ => Classical.dec _
      have : ∀ a', Decidable (Z a' ∈ openUnitBall (m + 1)) := fun _ => Classical.dec _
      let G : (cylinderTube T).complement → openUnitBall q × openUnitBall (m + 1) := fun a' =>
        (liftTo (openUnitBall q) c.1 X a', liftTo (openUnitBall (m + 1)) c.2 Z a')
      have hG : ContMDiffAt (cobordismModel (k + 1)) ((𝓡 q).prod (𝓡 (m + 1))) ∞ G a₀ :=
        (contMDiffAt_liftTo _ _ hX hXm).prodMk (contMDiffAt_liftTo _ _ hZs hZm)
      refine ⟨fun a' => discIncl h (toRecharted (discEmbedding h) _ (G a')), ?_, ?_⟩
      · exact (hd _).contMDiffAt.comp a₀
          ((contMDiff_toRecharted (discEmbedding h) _ _).comp a₀ hG)
      · filter_upwards [eventually_liftTo (openUnitBall q) c.1 hX.continuousAt hXm,
          eventually_liftTo (openUnitBall (m + 1)) c.2 hZs.continuousAt hZm] with a' e₁ e₂
        exact Prod.ext e₁ e₂
    · set c : openUnitBall q × handleCollar (m + 1) := ofRecharted _ _ e with hc
      have h₁ : X a₀ = c.1 := congrArg Prod.fst hXZ
      have h₂ : Z a₀ = rimPoint c.2 := congrArg Prod.snd hXZ
      have hXm : X a₀ ∈ openUnitBall q := h₁ ▸ c.1.2
      have hzh : (1 : ℝ) / 2 < ‖Z a₀‖ := h₂ ▸ half_lt_norm_rimPoint _
      have hz0 : Z a₀ ≠ 0 := norm_ne_zero_iff.1 (by linarith : (0 : ℝ) < _).ne'
      let t : (cylinderTube T).complement → unitInterval := fun a' =>
        ⟨1 - ‖Z a'‖, ⟨by linarith [hZ a'], by linarith [norm_nonneg (Z a')]⟩⟩
      let F : (cylinderTube T).complement → HandleSphere (m + 1) × unitInterval := fun a' =>
        (normalizeTo c.2.1.1 (Z a'), t a')
      have hF : ContMDiffAt (cobordismModel (k + 1)) ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)) ∞ F a₀ := by
        refine ((contMDiffAt_normalizeTo c.2.1.1 (x := Z a₀) hz0).comp a₀ hZs).prodMk
          (contMDiffAt_interval ?_)
        have hn : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞ (fun a' => ‖Z a'‖) a₀ :=
          (contDiffAt_norm ℝ hz0 : ContDiffAt ℝ ∞ norm (Z a₀)).contMDiffAt.comp a₀ hZs
        exact contMDiffAt_const.sub hn
      have hFm : F a₀ ∈ handleCollar (m + 1) := show 1 - ‖Z a₀‖ < 1 / 2 by linarith
      have : ∀ a', Decidable (X a' ∈ openUnitBall q) := fun _ => Classical.dec _
      have : ∀ a', Decidable (F a' ∈ handleCollar (m + 1)) := fun _ => Classical.dec _
      let G : (cylinderTube T).complement → openUnitBall q × handleCollar (m + 1) := fun a' =>
        (liftTo (openUnitBall q) c.1 X a', liftTo (handleCollar (m + 1)) c.2 F a')
      have hG : ContMDiffAt (cobordismModel (k + 1))
          ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))) ∞ G a₀ :=
        (contMDiffAt_liftTo _ _ hX hXm).prodMk (contMDiffAt_liftTo _ _ hF hFm)
      refine ⟨fun a' => rimIncl h (toRecharted (rimEmbedding h) _ (G a')), ?_, ?_⟩
      · exact (hr _).contMDiffAt.comp a₀
          ((contMDiff_toRecharted (rimEmbedding h) _ _).comp a₀ hG)
      · filter_upwards [eventually_liftTo (openUnitBall q) c.1 hX.continuousAt hXm,
          eventually_liftTo (handleCollar (m + 1)) c.2 hF.continuousAt hFm] with a' e₁ e₂
        refine Prod.ext e₁ ?_
        change rimPoint (liftTo (handleCollar (m + 1)) c.2 F a') = Z a'
        rw [rimPoint, e₂]
        change (1 - (1 - ‖Z a'‖)) • (normalizeTo c.2.1.1 (Z a') : EuclideanSpace ℝ (Fin (m + 1))) =
          Z a'
        rw [sub_sub_cancel, norm_smul_normalizeTo]
  extendRight := by
    intro a w haw
    have hw : w ∈ range (discIncl h) ∪ range (rimIncl h) :=
      range_discIncl_union_range_rimIncl h ▸ mem_univ w
    rcases hw with ⟨d, rfl⟩ | ⟨e, rfl⟩
    · have hc := (contMDiff_ofRecharted (discEmbedding h)
        (openUnitBall q × openUnitBall (m + 1)))
      refine extend_toOld T h hd (x := fun d' => ((ofRecharted _ _ d' :
          openUnitBall q × openUnitBall (m + 1)).1 : EuclideanSpace ℝ (Fin q)))
        (z := fun d' => ((ofRecharted _ _ d' :
          openUnitBall q × openUnitBall (m + 1)).2 : EuclideanSpace ℝ (Fin (m + 1))))
        (fun d' => (mem_ball_zero_iff.1 (ofRecharted (discEmbedding h)
          (openUnitBall q × openUnitBall (m + 1)) d').2.2).le) (fun _ => rfl) ?_ ?_ haw
      · exact (contMDiff_subtype_val.comp (contMDiff_fst.comp hc)).contMDiffAt
      · exact (contMDiff_subtype_val.comp (contMDiff_snd.comp hc)).contMDiffAt
    · have hc := (contMDiff_ofRecharted (rimEmbedding h)
        (openUnitBall q × handleCollar (m + 1)))
      refine extend_toOld T h hr (x := fun e' => ((ofRecharted _ _ e' :
          openUnitBall q × handleCollar (m + 1)).1 : EuclideanSpace ℝ (Fin q)))
        (z := fun e' => rimPoint (ofRecharted _ _ e' :
          openUnitBall q × handleCollar (m + 1)).2)
        (fun _ => norm_rimPoint_le _) (fun _ => rfl) ?_ ?_ haw
      · exact (contMDiff_subtype_val.comp (contMDiff_fst.comp hc)).contMDiffAt
      · exact (contMDiff_rimPoint.comp (contMDiff_snd.comp hc)).contMDiffAt

end Matching

section Corner

theorem isCorner_of_chart {k : ℕ} {W : Type*} [TopologicalSpace W]
    [cs : ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
    [hW : IsManifold (cobordismModel (k + 1)) ∞ W]
    {e : OpenPartialHomeomorph W (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))}
    (he : e ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ W) {x : W} (hx : x ∈ e.source)
    (h₀ : manifoldModel (k + 1) (e x).1 0 = 0) (h₁' : (𝓡∂ 1) (e x).2 0 = 0) :
    SmoothCobordism.IsCorner (n := k + 1) x := by
  classical
  have fr : frontier (range (manifoldModel (k + 1))) = {w : Fin (k + 1) → ℝ | w 0 = 0} := by
    have := (isOpenMap_eval (X := fun _ : Fin (k + 1) => ℝ) 0).preimage_frontier_eq_frontier_preimage
      (continuous_apply (A := fun _ : Fin (k + 1) => ℝ) 0) (Ici (0 : ℝ))
    rw [frontier_Ici] at this
    rw [SmoothCobordism.MorseExistence.range_manifoldModel]
    exact this.symm
  set e₀ := chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) x with he₀
  have hx₀ : x ∈ e₀.source := mem_chart_source _ x
  have hz : manifoldModel (k + 1) (e₀ x).1 0 = 0 ∧ (𝓡∂ 1) (e₀ x).2 0 = 0 := by
    have he₀m : e₀ ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ W :=
      IsManifold.chart_mem_maximalAtlas x
    have hmem : ∀ f ∈ insert e cs.atlas,
        f ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ W := by
      rintro f (rfl | hf)
      exacts [he, IsManifold.subset_maximalAtlas hf]
    have h₁ : ∀ f ∈ insert e cs.atlas, e₀.symm.trans f ∈ contDiffGroupoid ∞ (cobordismModel (k + 1)) ∧
        f.symm.trans e₀ ∈ contDiffGroupoid ∞ (cobordismModel (k + 1)) := fun f hf =>
      ⟨IsManifold.compatible_of_mem_maximalAtlas he₀m (hmem f hf),
        IsManifold.compatible_of_mem_maximalAtlas (hmem f hf) he₀m⟩
    have h₂ : ∀ a ∈ insert e cs.atlas, ∀ b ∈ insert e cs.atlas,
        a.symm.trans b ∈ contDiffGroupoid ∞ (cobordismModel (k + 1)) := fun a ha b hb =>
      IsManifold.compatible_of_mem_maximalAtlas (hmem a ha) (hmem b hb)
    let cs' : ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W :=
      { atlas := insert e cs.atlas
        chartAt := fun y => if y = x then e else cs.chartAt y
        mem_chart_source := fun y => by
          split_ifs with h
          exacts [h ▸ hx, cs.mem_chart_source y]
        chart_mem_atlas := fun y => by
          split_ifs
          exacts [mem_insert _ _, mem_insert_of_mem _ (cs.chart_mem_atlas y)] }
    have : HasGroupoid W (contDiffGroupoid ∞ (cobordismModel (k + 1))) :=
      ⟨fun ha hb => h₂ _ ha _ hb⟩
    have : IsManifold (cobordismModel (k + 1)) ∞ W := IsManifold.mk' _ _ _
    have c : SmoothCobordism.IsCorner (n := k + 1) x := by
      have hc : chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) x = e :=
        ite_eq_left rfl
      unfold SmoothCobordism.IsCorner
      rw [hc]
      refine ⟨?_, ?_⟩
      · rw [fr]
        exact h₀
      · rw [frontier_range_modelWithCornersEuclideanHalfSpace]
        exact h₁'.symm
    have hm : e₀ ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ W :=
      mem_maximalAtlas_iff.2 fun f hf => h₁ f hf
    have z := SmoothCobordism.MorseExistence.coord_extend_eq_zero_of_isCorner (e := e₀) hm hx₀ c
    exact ⟨z 0, z 1⟩
  unfold SmoothCobordism.IsCorner
  refine ⟨?_, ?_⟩
  · rw [fr]
    exact hz.1
  · rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    exact hz.2.symm

end Corner

section Cobordism

variable {k q m : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {T : SurgeryTube V q m}

theorem isInteriorPoint_tube (p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) :
    (manifoldModel (k + 1)).IsInteriorPoint (T.toFun p) :=
  ((T.isSmoothOpenEmbedding.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

theorem boundary_ne_tube (β : BoundaryParametrization B V) (b : B)
    (p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) : β b ≠ T.toFun p := fun e => by
  have hb : (manifoldModel (k + 1)).IsBoundaryPoint (β b) := by
    change β b ∈ (manifoldModel (k + 1)).boundary V
    rw [← β.range_eq]
    exact mem_range_self b
  rw [e] at hb
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb (isInteriorPoint_tube p)

theorem exists_surgeryTrace (β : BoundaryParametrization B V) (S : Surgery T V') :
    ∃ c : RelativeCobordism V V' B, c.boundary₀ = β ∧ Nonempty (SurgeryTrace T S c) := by
  have h : q + m = k + 1 := T.dim_eq
  have hM := isSmoothMatching_discRim h
  obtain ⟨csH, imH, hd, hr⟩ := exists_isManifold_glued hM
  change IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ (discIncl h) at hd
  change IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ (rimIncl h) at hr
  have t2H : T2Space (HandlePiece h) :=
    t2Space_glued hM.toIsPartialMatching hM.isOpenMatching hM.isClosed
  have scH : SecondCountableTopology (HandlePiece h) :=
    secondCountableTopology_glued hM.toIsPartialMatching hM.isOpenMatching
  have hA := isSmoothMatching_attach T h hd hr
  obtain ⟨csN, imN, ho, hh⟩ := exists_isManifold_glued hA
  have ho' := hA.isOpenMatching
  have t2N : T2Space (Glued hA.toIsPartialMatching) :=
    t2Space_glued hA.toIsPartialMatching ho' hA.isClosed
  have scN : SecondCountableTopology (Glued hA.toIsPartialMatching) :=
    secondCountableTopology_glued hA.toIsPartialMatching ho'
  set jo : (cylinderTube T).complement → Glued hA.toIsPartialMatching :=
    glueInl hA.toIsPartialMatching with hjo
  set jh : HandlePiece h → Glued hA.toIsPartialMatching :=
    glueInr hA.toIsPartialMatching with hjh
  have eo : IsOpenEmbedding jo := isOpenEmbedding_glueInl _ ho'
  have eh : IsOpenEmbedding jh := isOpenEmbedding_glueInr _ ho'
  have edH : IsOpenEmbedding (discIncl h) :=
    isOpenEmbedding_glueInl hM.toIsPartialMatching hM.isOpenMatching
  have erH : IsOpenEmbedding (rimIncl h) :=
    isOpenEmbedding_glueInr hM.toIsPartialMatching hM.isOpenMatching
  have ed : IsOpenEmbedding (jh ∘ discIncl h) := eh.comp edH
  have er : IsOpenEmbedding (jh ∘ rimIncl h) := eh.comp erH
  have ld : IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
      (jh ∘ discIncl h) := fun d => IsLocalDiffeomorphAt.comp (hf := hd d) (hg := hh _)
  have lr : IsLocalDiffeomorph (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
      (jh ∘ rimIncl h) := fun e => IsLocalDiffeomorphAt.comp (hf := hr e) (hg := hh _)
  set disc : openUnitBall q × openUnitBall (m + 1) → Glued hA.toIsPartialMatching :=
    fun d => jh (discIncl h (toRecharted (discEmbedding h) _ d)) with hdisc
  set rim : openUnitBall q × handleCollar (m + 1) → Glued hA.toIsPartialMatching :=
    fun e => jh (rimIncl h (toRecharted (rimEmbedding h) _ e)) with hrim
  have ldisc : IsLocalDiffeomorph ((𝓡 q).prod (𝓡 (m + 1))) (cobordismModel (k + 1)) ∞ disc :=
    fun d => IsLocalDiffeomorphAt.comp
      (hf := (rechartedDiffeomorph (discEmbedding h)
        (openUnitBall q × openUnitBall (m + 1))).isLocalDiffeomorph d) (hg := ld _)
  have lrim : IsLocalDiffeomorph ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)))
      (cobordismModel (k + 1)) ∞ rim :=
    fun e => IsLocalDiffeomorphAt.comp
      (hf := (rechartedDiffeomorph (rimEmbedding h)
        (openUnitBall q × handleCollar (m + 1))).isLocalDiffeomorph e) (hg := lr _)
  set A := attachFun T with hAdef
  have hAopen : IsOpen (A '' (univ ×ˢ {v | radius v < 1 / 2})) := by
    refine (cylinderTube T).isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _
      (isOpen_univ.prod ?_)
    have : Continuous (radius : ManifoldHalfSpace (m + 2) → ℝ) :=
      continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp continuous_subtype_val)
    exact isOpen_lt this continuous_const
  set K : Set (cylinderTube T).complement :=
    Subtype.val ⁻¹' (A '' (univ ×ˢ {v | radius v < 1 / 2}))ᶜ with hK
  have hKc : IsCompact K := by
    have hcl : IsCompact (show Set (V × unitInterval) from (A '' (univ ×ˢ {v | radius v < 1 / 2}))ᶜ) :=
      hAopen.isClosed_compl.isCompact
    refine IsInducing.subtypeVal.isCompact_preimage' hcl fun y hy => ?_
    rw [Subtype.range_coe]
    intro hcore
    obtain ⟨s, hs⟩ := (mem_core_cylinderTube T y).1 hcore
    refine hy ⟨(s, halfSpaceOrigin (m + 2)), ⟨mem_univ _, ?_⟩, ?_⟩
    · change ‖(0 : EuclideanSpace ℝ (Fin (m + 2)))‖ < 1 / 2
      rw [norm_zero]
      norm_num
    · rw [hs]
      exact Prod.ext (by rfl) (collarTime_of_eq_zero _ le_rfl rfl)
  set Ld : Set (openUnitBall q × openUnitBall (m + 1)) :=
    (Subtype.val ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin q)) (1 / 2)) ×ˢ
      (Subtype.val ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4)) with hLd
  set Lr : Set (openUnitBall q × handleCollar (m + 1)) :=
    (Subtype.val ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin q)) (1 / 2)) ×ˢ
      (Subtype.val ⁻¹' {p : HandleSphere (m + 1) × unitInterval | (p.2 : ℝ) ≤ 1 / 4}) with hLr
  have hball : ∀ {n : ℕ} {r : ℝ}, r < 1 →
      IsCompact (Subtype.val ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin n)) r :
        Set (openUnitBall n)) := fun hr1 => by
    refine IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall _ _) fun y hy => ?_
    rw [Subtype.range_coe]
    exact closedBall_subset_ball hr1 hy
  have hLdc : IsCompact Ld := (hball (by norm_num)).prod (hball (by norm_num))
  have hLrc : IsCompact Lr := by
    refine (hball (by norm_num)).prod ?_
    have hc : IsCompact {p : HandleSphere (m + 1) × unitInterval | (p.2 : ℝ) ≤ 1 / 4} :=
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact
    refine IsInducing.subtypeVal.isCompact_preimage' hc fun y (hy : (y.2 : ℝ) ≤ 1 / 4) => ?_
    rw [Subtype.range_coe]
    change (y.2 : ℝ) < 1 / 2
    linarith
  set L : Set (HandlePiece h) := (fun d => discIncl h (toRecharted (discEmbedding h) _ d)) '' Ld ∪
    (fun e => rimIncl h (toRecharted (rimEmbedding h) _ e)) '' Lr with hL
  have hLc : IsCompact L :=
    (hLdc.image (edH.continuous.comp
      (contMDiff_toRecharted (discEmbedding h) _).continuous)).union
      (hLrc.image (erH.continuous.comp (contMDiff_toRecharted (rimEmbedding h) _).continuous))
  have hsphere : ∀ x : EuclideanSpace ℝ (Fin q), x ≠ 0 → Nonempty (HandleSphere q) := fun x hx =>
    ⟨⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩⟩
  have hrimrep : ∀ d : openUnitBall q × openUnitBall (m + 1),
      ‖(d.1 : EuclideanSpace ℝ (Fin q))‖ ≤ 1 / 2 →
        discIncl h (toRecharted (discEmbedding h) _ d) ∈ L := by
    intro d hd1
    by_cases hz : ‖(d.2 : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ 3 / 4
    · exact Or.inl ⟨d, ⟨mem_closedBall_zero_iff.2 hd1, mem_closedBall_zero_iff.2 hz⟩, rfl⟩
    rw [not_le] at hz
    have hz0 : (d.2 : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 :=
      norm_ne_zero_iff.1 (by linarith : (0 : ℝ) < _).ne'
    have hz1 : ‖(d.2 : EuclideanSpace ℝ (Fin (m + 1)))‖ < 1 := mem_ball_zero_iff.1 d.2.2
    set w : EuclideanSpace ℝ (Fin (m + 1)) := (d.2 : EuclideanSpace ℝ (Fin (m + 1))) with hw
    have hsw : ‖w‖⁻¹ • w ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
    set t : unitInterval := ⟨1 - ‖w‖, ⟨by linarith, by linarith [norm_nonneg w]⟩⟩ with ht
    have htm : ((⟨_, hsw⟩, t) : HandleSphere (m + 1) × unitInterval) ∈ handleCollar (m + 1) :=
      show 1 - ‖w‖ < 1 / 2 by linarith
    set e : openUnitBall q × handleCollar (m + 1) := (d.1, ⟨_, htm⟩) with he
    have hpt : rimPoint e.2 = w := by
      change (1 - (1 - ‖w‖)) • (‖w‖⁻¹ • w) = w
      rw [sub_sub_cancel, smul_inv_smul₀ (norm_ne_zero_iff.2 hz0)]
    refine Or.inr ⟨e, ⟨mem_closedBall_zero_iff.2 hd1, ?_⟩, ?_⟩
    · change 1 - ‖w‖ ≤ 1 / 4
      linarith
    · refine injective_coord h (Prod.ext rfl ?_)
      exact hpt
  have hcomp : CompactSpace (Glued hA.toIsPartialMatching) := by
    refine compactSpace_glued hA.toIsPartialMatching hKc hLc fun y _ => ?_
    have hy : y ∈ range jo ∪ range jh :=
      range_glueInl_union_range_glueInr hA.toIsPartialMatching ▸ mem_univ y
    rcases hy with ⟨a, rfl⟩ | ⟨w, rfl⟩
    · by_cases ha : a ∈ K
      · exact Or.inl (mem_image_of_mem _ ha)
      obtain ⟨⟨s, v⟩, ⟨_, hv⟩, hav⟩ := not_not.1 ha
      have hv0 : radius v ≠ 0 := fun h0 => by
        have hzero : ∀ j, v.1 j = 0 := fun j => by
          have h₃ : WithLp.toLp 2 v.1 = 0 := norm_eq_zero.1 h0
          exact congrFun (congrArg WithLp.ofLp h₃) j
        refine a.2 ((mem_core_cylinderTube T a.1).2 ⟨s, hav.symm.trans (Prod.ext ?_ ?_)⟩)
        · exact congrArg T.toFun (Prod.ext rfl (PiLp.ext fun j => hzero j.succ))
        · exact collarTime_of_eq_zero _ (v.2 0 rfl) (hzero 0)
      have hxn : ‖radius v • (s : EuclideanSpace ℝ (Fin q))‖ = radius v := by
        rw [norm_smul, norm_coe_handleSphere, mul_one, Real.norm_of_nonneg (radius_nonneg v)]
      have hxm : radius v • (s : EuclideanSpace ℝ (Fin q)) ∈ openUnitBall q :=
        mem_ball_zero_iff.2 (by
          rw [hxn]
          exact lt_trans hv (by norm_num))
      have hzm : ‖stereo v‖ ≤ 1 := norm_stereo_le v
      have hw : ∃ w ∈ L, coord h w = (radius v • (s : EuclideanSpace ℝ (Fin q)), stereo v) := by
        by_cases hz : ‖stereo v‖ ≤ 3 / 4
        · have hzb : stereo v ∈ openUnitBall (m + 1) :=
            mem_ball_zero_iff.2 (lt_of_le_of_lt hz (by norm_num))
          exact ⟨_, hrimrep (⟨_, hxm⟩, ⟨_, hzb⟩) (by
            change ‖radius v • (s : EuclideanSpace ℝ (Fin q))‖ ≤ 1 / 2
            rw [hxn]
            exact hv.le), rfl⟩
        rw [not_le] at hz
        have hz0 : stereo v ≠ 0 := norm_ne_zero_iff.1 (by linarith : (0 : ℝ) < _).ne'
        have hsw : ‖stereo v‖⁻¹ • stereo v ∈
            sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
        set t : unitInterval := ⟨1 - ‖stereo v‖,
          ⟨by linarith, by linarith [norm_nonneg (stereo v)]⟩⟩ with ht
        have htm : ((⟨_, hsw⟩, t) : HandleSphere (m + 1) × unitInterval) ∈ handleCollar (m + 1) :=
          show 1 - ‖stereo v‖ < 1 / 2 by linarith
        set e : openUnitBall q × handleCollar (m + 1) := (⟨_, hxm⟩, ⟨_, htm⟩) with he
        refine ⟨rimIncl h (toRecharted (rimEmbedding h) _ e), Or.inr ⟨e, ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · exact mem_closedBall_zero_iff.2 (by
            change ‖radius v • (s : EuclideanSpace ℝ (Fin q))‖ ≤ 1 / 2
            rw [hxn]
            exact hv.le)
        · change 1 - ‖stereo v‖ ≤ 1 / 4
          linarith
        · refine Prod.ext rfl ?_
          change (1 - (1 - ‖stereo v‖)) • (‖stereo v‖⁻¹ • stereo v) = stereo v
          rw [sub_sub_cancel, smul_inv_smul₀ (norm_ne_zero_iff.2 hz0)]
      obtain ⟨w, hwL, hwc⟩ := hw
      have hc₁ : (coord h w).1 = radius v • (s : EuclideanSpace ℝ (Fin q)) := congrArg Prod.fst hwc
      have hc₂ : (coord h w).2 = stereo v := congrArg Prod.snd hwc
      refine Or.inr ⟨w, hwL, ((glueInl_eq_glueInr hA.toIsPartialMatching).2 ⟨s, ?_, ?_⟩).symm⟩
      · rw [hc₁, hxn]
      · change (a : (cylinder V).carrier) = _
        refine hav.symm.trans (congrArg A (Prod.ext rfl ?_))
        refine (handlePoint_radius_stereo v hv0 (radius_nonneg v) hzm).symm.trans ?_
        have e₁ : radius v = ‖(coord h w).1‖ := by rw [hc₁, hxn]
        have e₂ : stereo v = (coord h w).2 := hc₂.symm
        simp only [e₁, e₂]
    · by_cases hx : ‖(coord h w).1‖ ≤ 1 / 2
      · refine Or.inr (mem_image_of_mem _ ?_)
        have hw : w ∈ range (discIncl h) ∪ range (rimIncl h) :=
          range_discIncl_union_range_rimIncl h ▸ mem_univ w
        rcases hw with ⟨d, rfl⟩ | ⟨e, rfl⟩
        · exact hrimrep (ofRecharted _ _ d) hx
        set c : openUnitBall q × handleCollar (m + 1) := ofRecharted _ _ e with hc
        by_cases ht : (c.2.1.2 : ℝ) ≤ 1 / 4
        · exact Or.inr ⟨c, ⟨mem_closedBall_zero_iff.2 hx, ht⟩, rfl⟩
        rw [not_le] at ht
        have hzn : ‖rimPoint c.2‖ < 3 / 4 := by
          rw [norm_rimPoint]
          linarith
        have hzb : rimPoint c.2 ∈ openUnitBall (m + 1) :=
          mem_ball_zero_iff.2 (lt_trans hzn (by norm_num))
        refine Or.inl ⟨(c.1, ⟨_, hzb⟩), ⟨mem_closedBall_zero_iff.2 hx,
          mem_closedBall_zero_iff.2 hzn.le⟩, ?_⟩
        exact injective_coord h rfl
      rw [not_le] at hx
      have hx0 : (coord h w).1 ≠ 0 := norm_ne_zero_iff.1 (by linarith : (0 : ℝ) < _).ne'
      obtain ⟨s₀⟩ := hsphere _ hx0
      set s := normalizeTo s₀ (coord h w).1 with hs
      set v := handlePoint ‖(coord h w).1‖ (norm_nonneg _) (coord h w).2
        (norm_coord_snd_le h w) with hv
      have hrv : radius v = ‖(coord h w).1‖ := radius_handlePoint _ _ _ _
      have hmem : A (s, v) ∈ (cylinderTube T).complement := fun hcore => by
        obtain ⟨s', hs'⟩ := (mem_core_cylinderTube T _).1 hcore
        have he : A (s, v) = A (s', halfSpaceOrigin (m + 2)) :=
          hs'.trans (Prod.ext (by rfl) (collarTime_of_eq_zero _ le_rfl rfl).symm)
        have := congrArg radius (Prod.ext_iff.1 (injective_attachFun T he)).2
        dsimp only at this
        rw [hrv] at this
        change _ = ‖(0 : EuclideanSpace ℝ (Fin (m + 2)))‖ at this
        rw [norm_zero] at this
        linarith
      refine Or.inl ⟨⟨_, hmem⟩, ?_, ?_⟩
      · rintro ⟨⟨s', v'⟩, ⟨_, hv'⟩, e'⟩
        have := congrArg radius (Prod.ext_iff.1 (injective_attachFun T e')).2
        dsimp only at this
        change radius v' < 1 / 2 at hv'
        rw [this, hrv] at hv'
        linarith
      · exact (glueInl_eq_glueInr hA.toIsPartialMatching).2
          ⟨s, (norm_smul_normalizeTo s₀ _).symm, rfl⟩
  let N : CompactManifold.{u} (cobordismModel (k + 1)) :=
    { carrier := Glued hA.toIsPartialMatching }
  have hm₀ : ∀ x : V, ((x, 0) : (cylinder V).carrier) ∈ (cylinderTube T).complement := fun x =>
    mem_complement_cylinderTube T x 0 (by norm_num)
  have hm₁ : ∀ a : T.complement, ((a.1, 1) : (cylinder V).carrier) ∈
      (cylinderTube T).complement := fun a =>
    mem_complement_cylinderTube' T a.1 1 fun s e => a.2 (e ▸ ⟨s, rfl⟩)
  have hmβ : ∀ (b : B) (t : unitInterval), ((β b, t) : (cylinder V).carrier) ∈
      (cylinderTube T).complement := fun b t =>
    mem_complement_cylinderTube' T (β b) t fun _ => boundary_ne_tube β b _
  set lower : V → N := fun x => jo ⟨(x, 0), hm₀ x⟩ with hlower
  set side : B × unitInterval → N := fun p => jo ⟨(β p.1, p.2), hmβ p.1 p.2⟩ with hside
  have hunit : ∀ y : HandleSphere (m + 1),
      ((y, 0) : HandleSphere (m + 1) × unitInterval) ∈ handleCollar (m + 1) := fun _ =>
    show (0 : ℝ) < 1 / 2 by norm_num
  set top : openUnitBall q × HandleSphere (m + 1) → N := fun b =>
    rim (b.1, ⟨(b.2, 0), hunit b.2⟩) with htop
  have hcross : ∀ (a : T.complement) (x : openUnitBall q) (y : HandleSphere (m + 1)),
      jo ⟨(a.1, 1), hm₁ a⟩ = top (x, y) ↔ S.old a = S.new (x, y) := by
    intro a x y
    have hrim0 : rimPoint (m := m + 1) ⟨(y, 0), hunit y⟩ = (y : EuclideanSpace ℝ (Fin (m + 1))) := by
      change (1 - (0 : ℝ)) • (y : EuclideanSpace ℝ (Fin (m + 1))) = _
      rw [sub_zero, one_smul]
    have hyn : ‖rimPoint (m := m + 1) ⟨(y, 0), hunit y⟩‖ = 1 := by
      rw [hrim0, norm_coe_handleSphere]
    have key : ∀ s : HandleSphere q,
        A (s, handlePoint ‖(x : EuclideanSpace ℝ (Fin q))‖ (norm_nonneg _)
          (rimPoint (m := m + 1) ⟨(y, 0), hunit y⟩) (norm_rimPoint_le _)) =
        (T.toFun (s, ‖(x : EuclideanSpace ℝ (Fin q))‖ • (y : EuclideanSpace ℝ (Fin (m + 1)))),
          1) := fun s => by
      rw [hAdef, attachFun_handlePoint_unit T s _ _ _ _ hyn, hrim0]
    rw [S.old_eq_new]
    refine (glueInl_eq_glueInr hA.toIsPartialMatching).trans ⟨fun hab => ?_, ?_⟩
    · have hr0 := hab.norm_ne_zero
      obtain ⟨s, hx, ha⟩ := hab
      refine ⟨norm_ne_zero_iff.1 hr0, s, hx, ?_⟩
      exact congrArg Prod.fst (ha.trans (key s))
    · rintro ⟨_, s, hx, ha⟩
      have e₁ : ((a.1, 1) : V × unitInterval) = (T.toFun (s, ‖(x : EuclideanSpace ℝ (Fin q))‖ •
          (y : EuclideanSpace ℝ (Fin (m + 1)))), 1) := Prod.ext ha rfl
      exact ⟨s, hx, (e₁.trans (key s).symm :)⟩
  have hup : ∀ y : V', ∃ z : N, (∀ a, S.old a = y → z = jo ⟨(a.1, 1), hm₁ a⟩) ∧
      ∀ b, S.new b = y → z = top b := by
    intro y
    have hy : y ∈ range S.old ∪ range S.new := S.covers ▸ mem_univ y
    rcases hy with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · refine ⟨jo ⟨(a.1, 1), hm₁ a⟩, fun a' e => ?_, fun b e => ?_⟩
      · rw [S.old_isSmoothOpenEmbedding.isOpenEmbedding.injective e]
      · exact (hcross a b.1 b.2).2 e.symm
    · refine ⟨top b, fun a e => ?_, fun b' e => ?_⟩
      · exact ((hcross a b.1 b.2).2 e).symm
      · rw [S.new_isSmoothOpenEmbedding.isOpenEmbedding.injective e]
  choose upper hupo hupn using hup
  have uold : ∀ a, upper (S.old a) = jo ⟨(a.1, 1), hm₁ a⟩ := fun a => hupo _ a rfl
  have unew : ∀ b, upper (S.new b) = top b := fun b => hupn _ b rfl
  obtain ⟨β', hβ'⟩ := HomotopySphere.OddSurgery.exists_boundaryParametrization β S
  have eS := S.old_isSmoothOpenEmbedding.isOpenEmbedding
  set newR : NewPiece h → V' := fun b => S.new (ofRecharted (newEmbedding h) _ b) with hnewR
  have enew : IsOpenEmbedding newR := S.new_isSmoothOpenEmbedding.isOpenEmbedding
  have lnew : IsLocalDiffeomorph (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ newR :=
    fun b => IsLocalDiffeomorphAt.comp
      (hf := (rechartedDiffeomorph (newEmbedding h)
        (openUnitBall q × HandleSphere (m + 1))).symm.isLocalDiffeomorph b)
      (hg := S.new_isSmoothOpenEmbedding.isLocalDiffeomorph _)
  have ucont_old : ∀ a, ContinuousAt upper (S.old a) := fun a => by
    rw [← eS.continuousAt_iff]
    have : upper ∘ S.old = fun a => jo ⟨(a.1, 1), hm₁ a⟩ := funext uold
    rw [this]
    exact (eo.continuous.comp (((continuous_subtype_val.prodMk continuous_const).subtype_mk
      _))).continuousAt
  have utop : Continuous fun b : openUnitBall q × HandleSphere (m + 1) => top b := by
    refine er.continuous.comp ((contMDiff_toRecharted (rimEmbedding h) _).continuous.comp ?_)
    exact continuous_fst.prodMk ((continuous_snd.prodMk continuous_const).subtype_mk _)
  have ucont : Continuous upper := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    have hy : y ∈ range S.old ∪ range S.new := S.covers ▸ mem_univ y
    rcases hy with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ucont_old a
    · rw [← S.new_isSmoothOpenEmbedding.isOpenEmbedding.continuousAt_iff]
      have : upper ∘ S.new = top := funext unew
      rw [this]
      exact utop.continuousAt
  have injo : Injective jo := glueInl_injective _
  have injtop : Injective top := fun b b' e => by
    have h₂ : ((b.1, ⟨(b.2, 0), hunit b.2⟩) : openUnitBall q × handleCollar (m + 1)) =
        (b'.1, ⟨(b'.2, 0), hunit b'.2⟩) := er.injective e
    obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 h₂
    exact Prod.ext h₃ (congrArg (fun c : handleCollar (m + 1) => c.1.1) h₄)
  have injup : Injective upper := by
    intro y y' e
    have hy : y ∈ range S.old ∪ range S.new := S.covers ▸ mem_univ y
    have hy' : y' ∈ range S.old ∪ range S.new := S.covers ▸ mem_univ y'
    rcases hy with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases hy' with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · rw [uold, uold] at e
      have h₁ := congrArg Subtype.val (injo e)
      exact congrArg S.old (Subtype.ext (congrArg Prod.fst h₁))
    · rw [uold, unew] at e
      exact (hcross a b'.1 b'.2).1 e
    · rw [unew, uold] at e
      exact ((hcross a' b.1 b.2).1 e.symm).symm
    · rw [unew, unew] at e
      rw [injtop e]
  have hinv : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have chart0 : chartAt (EuclideanHalfSpace 1) (0 : unitInterval) = IccLeftChart (0 : ℝ) 1 :=
    ite_eq_left (show ((0 : unitInterval) : ℝ) < 1 by norm_num)
  have chart1 : chartAt (EuclideanHalfSpace 1) (1 : unitInterval) = IccRightChart (0 : ℝ) 1 :=
    ite_eq_right (show ¬((1 : unitInterval) : ℝ) < 1 by norm_num)
  have himm_lower : Manifold.IsImmersion (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞
      lower := by
    refine Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1))
      fun x => ?_
    set c := chartAt (ManifoldHalfSpace (k + 1)) x with hc
    have : Nonempty (cylinderTube T).complement := ⟨⟨(x, 0), hm₀ x⟩⟩
    set d := chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))
      (⟨(x, 0), hm₀ x⟩ : (cylinderTube T).complement) with hd'
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      (eo.continuous.comp ((continuous_id.prodMk continuous_const).subtype_mk _)).continuousAt
      (ContinuousLinearEquiv.refl ℝ _) c (pushChart eo d) (mem_chart_source _ x)
      (mem_pushChart_source eo (mem_chart_source _ _)) (IsManifold.chart_mem_maximalAtlas x)
      (pushChart_mem_maximalAtlas eo ho (IsManifold.chart_mem_maximalAtlas _)) fun v hv => ?_
    have hv' : (manifoldModel (k + 1)).symm v ∈ c.target ∧ v ∈ range (manifoldModel (k + 1)) := by
      rw [OpenPartialHomeomorph.extend_target] at hv
      exact hv
    change (cobordismModel (k + 1)) (pushChart eo d (jo ⟨(c.symm ((manifoldModel (k + 1)).symm v),
      0), hm₀ _⟩)) = (v, 0)
    rw [pushChart_apply eo]
    change ((manifoldModel (k + 1)) (c (c.symm ((manifoldModel (k + 1)).symm v))),
      (𝓡∂ 1) (chartAt (EuclideanHalfSpace 1) (0 : unitInterval) 0)) = (v, 0)
    rw [chart0, c.right_inv hv'.1, (manifoldModel (k + 1)).right_inv hv'.2]
    refine Prod.ext rfl ?_
    refine PiLp.ext fun i => ?_
    change (0 : ℝ) - 0 = 0
    rw [sub_zero]
  have himm_upper : Manifold.IsImmersion (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞
      upper := by
    refine Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1))
      fun y => ?_
    have hy : y ∈ range S.old ∪ range S.new := S.covers ▸ mem_univ y
    rcases hy with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have : Nonempty T.complement := ⟨a⟩
      have : Nonempty (cylinderTube T).complement := ⟨⟨(a.1, 1), hm₁ a⟩⟩
      set c := chartAt (ManifoldHalfSpace (k + 1)) a with hc
      set d := chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))
        (⟨(a.1, 1), hm₁ a⟩ : (cylinderTube T).complement) with hd'
      refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt ucont.continuousAt
        (ContinuousLinearEquiv.refl ℝ _) (pushChart eS c) (pushChart eo d)
        (mem_pushChart_source eS (mem_chart_source _ a))
        (by rw [uold]; exact mem_pushChart_source eo (mem_chart_source _ _))
        (pushChart_mem_maximalAtlas eS S.old_isSmoothOpenEmbedding.isLocalDiffeomorph
          (IsManifold.chart_mem_maximalAtlas a))
        (pushChart_mem_maximalAtlas eo ho (IsManifold.chart_mem_maximalAtlas _)) fun v hv => ?_
      have hv' : (manifoldModel (k + 1)).symm v ∈ (pushChart eS c).target ∧
          v ∈ range (manifoldModel (k + 1)) := by
        rw [OpenPartialHomeomorph.extend_target] at hv
        exact hv
      set z := c.symm ((manifoldModel (k + 1)).symm v) with hz
      change (cobordismModel (k + 1)) (pushChart eo d (upper (S.old z))) = (v, 0)
      rw [uold, pushChart_apply eo]
      change ((manifoldModel (k + 1)) (c z),
        (𝓡∂ 1) (chartAt (EuclideanHalfSpace 1) (1 : unitInterval) 1)) = (v, 0)
      rw [chart1, hz, c.right_inv hv'.1.1, (manifoldModel (k + 1)).right_inv hv'.2]
      refine Prod.ext rfl ?_
      refine PiLp.ext fun i => ?_
      change (1 : ℝ) - 1 = 0
      rw [sub_self]
    · set b' : NewPiece h := toRecharted (newEmbedding h) _ b with hb'
      set e : RimPiece h := toRecharted (rimEmbedding h) _ (b.1, ⟨(b.2, 0), hunit b.2⟩) with he
      have : Nonempty (NewPiece h) := ⟨b'⟩
      have : Nonempty (RimPiece h) := ⟨e⟩
      set c := chartAt (ManifoldHalfSpace (k + 1)) b' with hc
      set d := chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) e with hd'
      have hsb : S.new b = newR b' := rfl
      have htb : upper (newR b') = (jh ∘ rimIncl h) e := unew b
      rw [hsb]
      refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt ucont.continuousAt
        (ContinuousLinearEquiv.refl ℝ _) (pushChart enew c) (pushChart er d)
        (mem_pushChart_source enew (mem_chart_source _ b'))
        (by rw [htb]; exact mem_pushChart_source er (mem_chart_source _ e))
        (pushChart_mem_maximalAtlas enew lnew (IsManifold.chart_mem_maximalAtlas b'))
        (pushChart_mem_maximalAtlas er lr (IsManifold.chart_mem_maximalAtlas e)) fun v hv => ?_
      have hv' : (manifoldModel (k + 1)).symm v ∈ (pushChart enew c).target ∧
          v ∈ range (manifoldModel (k + 1)) := by
        rw [OpenPartialHomeomorph.extend_target] at hv
        exact hv
      set z := c.symm ((manifoldModel (k + 1)).symm v) with hz
      set w : openUnitBall q × HandleSphere (m + 1) := ofRecharted (newEmbedding h) _ z with hw
      change (cobordismModel (k + 1)) (pushChart er d (upper (S.new w))) = (v, 0)
      rw [unew]
      change (cobordismModel (k + 1)) (pushChart er d ((jh ∘ rimIncl h)
        (toRecharted (rimEmbedding h) _ (w.1, ⟨(w.2, 0), hunit w.2⟩)))) = (v, 0)
      rw [pushChart_apply er]
      change ((manifoldModel (k + 1)) (c z),
        (𝓡∂ 1) (chartAt (EuclideanHalfSpace 1) (0 : unitInterval) 0)) = (v, 0)
      rw [chart0, hz, c.right_inv hv'.1.1, (manifoldModel (k + 1)).right_inv hv'.2]
      refine Prod.ext rfl ?_
      refine PiLp.ext fun i => ?_
      change (0 : ℝ) - 0 = 0
      rw [sub_zero]
  have himm_side : Manifold.IsImmersion ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) ∞
      side := by
    have hβi := β.isSmoothEmbedding.isImmersion
    refine Manifold.IsImmersionOfComplement.isImmersion (F := hβi.complement) fun p => ?_
    obtain ⟨b, t⟩ := p
    have hb := hβi.isImmersionOfComplement_complement b
    have : Nonempty (cylinderTube T).complement := ⟨⟨(β b, t), hmβ b t⟩⟩
    set ct := chartAt (EuclideanHalfSpace 1) t with hct
    set c : OpenPartialHomeomorph (B × unitInterval)
        (ModelProd (Fin k → ℝ) (EuclideanHalfSpace 1)) := hb.domChart.prod ct with hc
    set d₀ : OpenPartialHomeomorph (V × unitInterval)
        (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) := hb.codChart.prod ct
      with hd₀
    have hd₀m : d₀ ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ (V × unitInterval) :=
      IsManifold.mem_maximalAtlas_prod hb.codChart_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas t)
    have hne : Nonempty (cylinderTube T).complement := this
    set d := d₀.subtypeRestr (s := (cylinderTube T).complement) hne with hd'
    have hdm : d ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞
        (cylinderTube T).complement := by
      have hval : ContMDiff (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
          (Subtype.val : (cylinderTube T).complement → (cylinder V).carrier) :=
        contMDiff_subtype_val
      refine mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
      · refine ((contMDiffOn_of_mem_maximalAtlas hd₀m).comp hval.contMDiffOn
          fun z hz => ?_).congr fun z _ => rfl
        rw [hd', d₀.subtypeRestr_source hne] at hz
        exact hz
      · intro z hz
        refine ContMDiffWithinAt.congr ?_ (fun y hy => rfl) rfl
        have h₁ : ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
            (fun y => (d.symm y).1) d.target := by
          refine ((contMDiffOn_symm_of_mem_maximalAtlas hd₀m).mono fun y hy => ?_).congr
            fun y hy => ?_
          · exact (d₀.subtypeRestr_target_subset hne) hy
          · exact (d₀.subtypeRestr_symm_eqOn hne hy).symm
        exact ((ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 (h₁ z hz))
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      (eo.continuous.comp (((β.isSmoothEmbedding.isEmbedding.continuous.comp continuous_fst).prodMk
        continuous_snd).subtype_mk _)).continuousAt
      ((((ContinuousLinearEquiv.prodAssoc ℝ (Fin k → ℝ) (EuclideanSpace ℝ (Fin 1))
        hβi.complement).trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr
          (ContinuousLinearEquiv.prodComm ℝ _ _))).trans
        (ContinuousLinearEquiv.prodAssoc ℝ (Fin k → ℝ) hβi.complement
          (EuclideanSpace ℝ (Fin 1))).symm).trans
        (hb.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)))))
      c (pushChart eo d) ⟨hb.mem_domChart_source, mem_chart_source _ t⟩
      (mem_pushChart_source eo (by
        rw [hd', d₀.subtypeRestr_source hne]
        exact ⟨hb.mem_codChart_source, mem_chart_source _ t⟩))
      (IsManifold.mem_maximalAtlas_prod hb.domChart_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas t))
      (pushChart_mem_maximalAtlas eo ho hdm) fun v hv => ?_
    have hv' : (((closedModel k).prod (𝓡∂ 1)).symm v) ∈ c.target ∧
        v ∈ range ((closedModel k).prod (𝓡∂ 1)) := by
      rw [OpenPartialHomeomorph.extend_target] at hv
      exact hv
    obtain ⟨v₁, v₂⟩ := v
    have hvr : v₁ ∈ range (closedModel k) ∧ v₂ ∈ range (𝓡∂ 1) := by
      have := hv'.2
      rw [ModelWithCorners.range_prod] at this
      exact this
    have hv₁ : (closedModel k).symm v₁ ∈ hb.domChart.target := hv'.1.1
    have hv₂ : (𝓡∂ 1).symm v₂ ∈ ct.target := hv'.1.2
    set b' := hb.domChart.symm ((closedModel k).symm v₁) with hb'
    set t' := ct.symm ((𝓡∂ 1).symm v₂) with ht'
    change (cobordismModel (k + 1)) (pushChart eo d (jo ⟨(β b', t'), hmβ b' t'⟩)) = _
    refine (congrArg _ (pushChart_apply eo d ⟨(β b', t'), hmβ b' t'⟩)).trans ?_
    change ((manifoldModel (k + 1)) (hb.codChart (β b')), (𝓡∂ 1) (ct t')) =
      (hb.equiv (v₁, 0), v₂)
    refine Prod.ext ?_ ?_
    · have := hb.writtenInCharts (show v₁ ∈ (hb.domChart.extend (closedModel k)).target by
        rw [OpenPartialHomeomorph.extend_target]
        exact ⟨hv₁, hvr.1⟩)
      exact this
    · rw [ht', ct.right_inv hv₂, (𝓡∂ 1).right_inv hvr.2]
  have hemb : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] (f : X → N), Continuous f →
      Injective f → IsEmbedding f := fun f hf hi => (hf.isClosedEmbedding hi).isEmbedding
  have cl : Continuous lower := eo.continuous.comp
    ((continuous_id.prodMk continuous_const).subtype_mk _)
  have cs : Continuous side := eo.continuous.comp
    (((β.isSmoothEmbedding.isEmbedding.continuous.comp continuous_fst).prodMk
      continuous_snd).subtype_mk _)
  have il : Injective lower := fun x x' e =>
    congrArg Prod.fst (congrArg Subtype.val (injo e))
  have is' : Injective side := fun p p' e => by
    have h₁ := congrArg Subtype.val (injo e)
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₁
    exact Prod.ext (β.isSmoothEmbedding.isEmbedding.injective h₂) h₃
  have hlowtop : ∀ (x : V) (t : unitInterval) (ht : ((x, t) : (cylinder V).carrier) ∈
      (cylinderTube T).complement) b, jo ⟨(x, t), ht⟩ = top b → t = 1 ∧
        ∃ s, x = T.toFun (s, ‖(b.1 : EuclideanSpace ℝ (Fin q))‖ •
          (b.2 : EuclideanSpace ℝ (Fin (m + 1)))) := by
    intro x t ht b e
    obtain ⟨s, _, ha⟩ := (glueInl_eq_glueInr hA.toIsPartialMatching).1 e
    have hrim0 : rimPoint (m := m + 1) ⟨(b.2, 0), hunit b.2⟩ =
        (b.2 : EuclideanSpace ℝ (Fin (m + 1))) := by
      change (1 - (0 : ℝ)) • (b.2 : EuclideanSpace ℝ (Fin (m + 1))) = _
      rw [sub_zero, one_smul]
    have key : A (s, handlePoint ‖(b.1 : EuclideanSpace ℝ (Fin q))‖ (norm_nonneg _)
          (rimPoint (m := m + 1) ⟨(b.2, 0), hunit b.2⟩) (norm_rimPoint_le _)) =
        (T.toFun (s, ‖(b.1 : EuclideanSpace ℝ (Fin q))‖ • (b.2 : EuclideanSpace ℝ (Fin (m + 1)))),
          1) := by
      rw [hAdef, attachFun_handlePoint_unit T s _ _ _ _
        (by rw [hrim0, norm_coe_handleSphere]), hrim0]
    have h₂ := ha.trans key
    exact ⟨congrArg Prod.snd h₂, s, congrArg Prod.fst h₂⟩
  have hbd_prod : ∀ z : V × unitInterval,
      z ∈ ((manifoldModel (k + 1)).prod (𝓡∂ 1)).boundary (V × unitInterval) ↔
        z.2 ∈ ({⊥, ⊤} : Set unitInterval) ∨ (manifoldModel (k + 1)).IsBoundaryPoint z.1 := by
    intro z
    rw [ModelWithCorners.boundary_prod, boundary_Icc]
    exact ⟨fun hz => hz.imp (fun hz => hz.2) (fun hz => hz.1),
      fun hz => hz.imp (fun hz => ⟨mem_univ _, hz⟩) (fun hz => ⟨hz, mem_univ _⟩)⟩
  have hbd_old : ∀ a : (cylinderTube T).complement,
      (cobordismModel (k + 1)).IsBoundaryPoint (jo a) ↔
        a.1.2 ∈ ({⊥, ⊤} : Set unitInterval) ∨ (manifoldModel (k + 1)).IsBoundaryPoint a.1.1 := by
    intro a
    refine ((ho a).isBoundaryPoint_iff (by simp)).symm.trans ?_
    refine (cobordismModel (k + 1)).isBoundaryPoint_iff_isBoundaryPoint_val.trans ?_
    exact hbd_prod a.1
  have hbd_disc : ∀ d, ¬(cobordismModel (k + 1)).IsBoundaryPoint (disc d) := fun d hb =>
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
      (((ldisc d).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
  have hbd_rim : ∀ e : openUnitBall q × handleCollar (m + 1),
      (cobordismModel (k + 1)).IsBoundaryPoint (rim e) ↔ e.2.1.2 = 0 := by
    intro e
    refine ((lrim e).isBoundaryPoint_iff (by simp)).symm.trans ?_
    change e ∈ ((𝓡 q).prod ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1))).boundary
      (openUnitBall q × handleCollar (m + 1)) ↔ _
    rw [ModelWithCorners.boundary_of_boundaryless_left]
    refine Iff.trans (show _ ↔ e.2 ∈ ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)).boundary
      (handleCollar (m + 1)) from ⟨fun he => he.2, fun he => ⟨mem_univ _, he⟩⟩) ?_
    refine (((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)).isBoundaryPoint_iff_isBoundaryPoint_val).trans ?_
    change e.2.1 ∈ ((𝓡 (m + 1 - 1)).prod (𝓡∂ 1)).boundary
      (HandleSphere (m + 1) × unitInterval) ↔ _
    rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    refine Iff.trans (show _ ↔ e.2.1.2 ∈ ({⊥, ⊤} : Set unitInterval) from
      ⟨fun he => he.2, fun he => ⟨mem_univ _, he⟩⟩) ?_
    constructor
    · rintro (h0 | h1)
      · exact h0
      · have h2 : (e.2.1.2 : ℝ) < 1 / 2 := e.2.2
        rw [show e.2.1.2 = 1 from h1] at h2
        norm_num at h2
    · exact fun h0 => Or.inl h0
  have hbdV : ∀ x : V, (manifoldModel (k + 1)).IsBoundaryPoint x ↔ ∃ b, β b = x := fun x => by
    change x ∈ (manifoldModel (k + 1)).boundary V ↔ x ∈ range β.toFun
    rw [β.range_eq]
  have htotal : (cobordismModel (k + 1)).boundary N = range lower ∪ range side ∪ range upper := by
    ext y
    constructor
    · intro hy
      change (cobordismModel (k + 1)).IsBoundaryPoint y at hy
      have hyc : y ∈ range jo ∪ range jh :=
        range_glueInl_union_range_glueInr hA.toIsPartialMatching ▸ mem_univ y
      rcases hyc with ⟨a, rfl⟩ | ⟨w, rfl⟩
      · obtain ⟨⟨x, t⟩, ha⟩ := a
        rcases (hbd_old _).1 hy with ht | hx
        · rcases ht with ht | ht
          · have ht0 : t = 0 := ht
            subst ht0
            exact Or.inl (Or.inl ⟨x, rfl⟩)
          · have ht1 : t = 1 := ht
            subst ht1
            have hxc : x ∈ T.complement := by
              rintro ⟨s, hs⟩
              exact ha ((mem_core_cylinderTube T _).2 ⟨s, Prod.ext hs.symm rfl⟩)
            exact Or.inr ⟨S.old ⟨x, hxc⟩, uold _⟩
        · obtain ⟨b, hb⟩ := (hbdV x).1 hx
          subst hb
          exact Or.inl (Or.inr ⟨(b, t), rfl⟩)
      · have hw : w ∈ range (discIncl h) ∪ range (rimIncl h) :=
          range_discIncl_union_range_rimIncl h ▸ mem_univ w
        rcases hw with ⟨d, rfl⟩ | ⟨e, rfl⟩
        · exact absurd hy (hbd_disc (ofRecharted _ _ d))
        set c : openUnitBall q × handleCollar (m + 1) := ofRecharted _ _ e with hc
        have h0 : c.2.1.2 = 0 := (hbd_rim c).1 hy
        refine Or.inr ⟨S.new (c.1, c.2.1.1), (unew _).trans ?_⟩
        change rim (c.1, ⟨(c.2.1.1, 0), _⟩) = rim c
        exact congrArg rim (Prod.ext rfl (Subtype.ext (Prod.ext rfl h0.symm)))
    · rintro ((⟨x, rfl⟩ | ⟨⟨b, t⟩, rfl⟩) | ⟨y, rfl⟩)
      · exact (hbd_old _).2 (Or.inl (Or.inl rfl))
      · exact (hbd_old _).2 (Or.inr ((hbdV _).2 ⟨b, rfl⟩))
      · have hy : y ∈ range S.old ∪ range S.new := S.covers ▸ mem_univ y
        rcases hy with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · change (cobordismModel (k + 1)).IsBoundaryPoint (upper (S.old a))
          rw [uold]
          exact (hbd_old _).2 (Or.inl (Or.inr rfl))
        · change (cobordismModel (k + 1)).IsBoundaryPoint (upper (S.new b))
          rw [unew]
          exact (hbd_rim _).2 rfl
  have hcorner : ∀ (b : B) (t : unitInterval),
      manifoldModel (k + 1) (chartAt (ManifoldHalfSpace (k + 1)) (β b) (β b)) 0 = 0 ∧
        ((𝓡∂ 1) (chartAt (EuclideanHalfSpace 1) t t) 0 = 0 →
          SmoothCobordism.IsCorner (n := k + 1) (side (b, t))) := by
    intro b t
    have hbp : (manifoldModel (k + 1)).IsBoundaryPoint (β b) := (hbdV _).2 ⟨b, rfl⟩
    have h0 : manifoldModel (k + 1) (chartAt (ManifoldHalfSpace (k + 1)) (β b) (β b)) 0 = 0 := by
      have hf : frontier (range (manifoldModel (k + 1))) = {w : Fin (k + 1) → ℝ | w 0 = 0} := by
        have := (isOpenMap_eval (X := fun _ : Fin (k + 1) => ℝ)
          0).preimage_frontier_eq_frontier_preimage
            (continuous_apply (A := fun _ : Fin (k + 1) => ℝ) 0) (Ici (0 : ℝ))
        rw [frontier_Ici] at this
        rw [SmoothCobordism.MorseExistence.range_manifoldModel]
        exact this.symm
      have h₁ : manifoldModel (k + 1) (chartAt (ManifoldHalfSpace (k + 1)) (β b) (β b)) ∈
          frontier (range (manifoldModel (k + 1))) := hbp
      rw [hf] at h₁
      exact h₁
    refine ⟨h0, fun h1 => ?_⟩
    have : Nonempty (cylinderTube T).complement := ⟨⟨(β b, t), hmβ b t⟩⟩
    set d := chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))
      (⟨(β b, t), hmβ b t⟩ : (cylinderTube T).complement) with hd'
    have happ : pushChart eo d (side (b, t)) = (chartAt (ManifoldHalfSpace (k + 1)) (β b) (β b),
        chartAt (EuclideanHalfSpace 1) t t) := by
      change pushChart eo d (jo ⟨(β b, t), hmβ b t⟩) = _
      rw [pushChart_apply eo]
      rfl
    refine isCorner_of_chart (W := N) (pushChart_mem_maximalAtlas eo ho
      (IsManifold.chart_mem_maximalAtlas _)) (mem_pushChart_source eo (mem_chart_source _ _))
      ?_ ?_
    · rw [happ]
      exact h0
    · rw [happ]
      exact h1
  let c : RelativeCobordism V V' B :=
    { boundary₀ := β
      boundary₁ := β'
      total := N
      lower := lower
      upper := upper
      side := side
      lower_isSmoothEmbedding := ⟨himm_lower, hemb lower cl il⟩
      upper_isSmoothEmbedding := ⟨himm_upper, hemb upper ucont injup⟩
      side_isSmoothEmbedding := ⟨himm_side, hemb side cs is'⟩
      disjoint_lower_upper := by
        refine disjoint_range_iff.2 fun x y e => ?_
        have hy : y ∈ range S.old ∪ range S.new := S.covers ▸ mem_univ y
        rcases hy with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · rw [uold] at e
          exact zero_ne_one (congrArg Prod.snd (congrArg Subtype.val (injo e)))
        · rw [unew] at e
          exact zero_ne_one (hlowtop x 0 (hm₀ x) b e).1
      side_zero := fun _ => rfl
      side_one := fun b => by
        obtain ⟨hb, e⟩ := hβ' b
        rw [e, uold]
      eq_zero_of_side_mem_lower := by
        rintro ⟨b, t⟩ ⟨x, e⟩
        exact (congrArg Prod.snd (congrArg Subtype.val (injo e))).symm
      eq_one_of_side_mem_upper := by
        rintro ⟨b, t⟩ ⟨y, e⟩
        have hy : y ∈ range S.old ∪ range S.new := S.covers ▸ mem_univ y
        rcases hy with ⟨a, rfl⟩ | ⟨z, rfl⟩
        · rw [uold] at e
          exact (congrArg Prod.snd (congrArg Subtype.val (injo e))).symm
        · rw [unew] at e
          exact (hlowtop (β b) t (hmβ b t) z e.symm).1
      boundary_total := htotal
      isCorner_side_zero := fun b => (hcorner b 0).2 (by
        rw [chart0]
        change (0 : ℝ) - 0 = 0
        rw [sub_zero])
      isCorner_side_one := fun b => (hcorner b 1).2 (by
        rw [chart1]
        change (1 : ℝ) - 1 = 0
        rw [sub_self]) }
  refine ⟨c, rfl, ⟨{
    tube := cylinderTube T
    tube_apply := fun _ _ => rfl
    handle := {
      old := jo
      disc := disc
      rim := rim
      old_isSmoothOpenEmbedding := ⟨eo, ho⟩
      disc_isSmoothOpenEmbedding := ⟨ed, ldisc⟩
      rim_isSmoothOpenEmbedding := ⟨er, lrim⟩
      covers := by
        refine eq_univ_of_forall fun y => ?_
        have hy : y ∈ range jo ∪ range jh :=
          range_glueInl_union_range_glueInr hA.toIsPartialMatching ▸ mem_univ y
        rcases hy with ⟨a, rfl⟩ | ⟨w, rfl⟩
        · exact Or.inl (Or.inl ⟨a, rfl⟩)
        have hw : w ∈ range (discIncl h) ∪ range (rimIncl h) :=
          range_discIncl_union_range_rimIncl h ▸ mem_univ w
        rcases hw with ⟨d, rfl⟩ | ⟨e, rfl⟩
        · exact Or.inl (Or.inr ⟨ofRecharted _ _ d, rfl⟩)
        · exact Or.inr ⟨ofRecharted _ _ e, rfl⟩
      disc_eq_rim := fun x x' z p => by
        refine (eh.injective.eq_iff).trans ((glueInl_eq_glueInr hM.toIsPartialMatching).trans ?_)
        exact Iff.rfl
      old_eq_disc := fun a x z => by
        refine (glueInl_eq_glueInr hA.toIsPartialMatching).trans ⟨fun hab => ?_, fun hab => hab.2⟩
        exact ⟨norm_ne_zero_iff.1 hab.norm_ne_zero, hab⟩
      old_eq_rim := fun a x p => by
        refine (glueInl_eq_glueInr hA.toIsPartialMatching).trans ⟨fun hab => ?_, fun hab => hab.2⟩
        exact ⟨norm_ne_zero_iff.1 hab.norm_ne_zero, hab⟩ }
    lower_eq := fun _ _ => rfl
    upper_old := fun a _ => uold a
    upper_new := fun x y => unew (x, y)
    side_eq := fun _ _ _ => rfl }⟩⟩

end Cobordism

end Novikov.WallSurgery.Normal
