module

public import Novikov.WallSurgery.Tori.Signature.ClosureLift
public import Novikov.WallSurgery.Tori.Normal.ChartDeriv

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff NNReal

namespace Novikov.WallSurgery.Tori

open Novikov.HomotopySphere
open SmoothCobordism (closedModel)
open Novikov.LefschetzDuality

theorem injective_mfderiv_of_localDiffeo {E H E' H' X Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Z] [ChartedSpace H' Z] {f : X → Z}
    {x : X} (h : IsLocalDiffeomorphAt I J ∞ f x) : Injective (mfderiv I J f x) := by
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have e : h.localInverse (f x) = x := h.localInverse_left_inv h.localInverse_mem_target
  refine injective_mfderiv_of_leftInverse (g := h.localInverse) (h.contMDiffAt.mdifferentiableAt n)
    (h.contMDiffAt_localInverse.mdifferentiableAt n) ?_
  exact h.localInverse_eventuallyEq_left

namespace SeamData

variable {N : ℕ} {M Y : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (N + 1)) M]
  [IsManifold (manifoldModel (N + 1)) ∞ M] [TopologicalSpace Y] (D : SeamData N M Y)

abbrev Chart : Type := InteriorChart N M ⊕ FaceChart D ⊕ D.S

def chartMap : D.Chart → (Fin (N + 1) → ℝ) → D.Space
  | .inl c => D.interiorChart c
  | .inr (.inl c) => D.faceMap c ∘ D.faceEquiv
  | .inr (.inr a) => D.seamMap a ∘ D.seamEquiv

def Lifts (a b : D.Chart) (x y : Fin (N + 1) → ℝ) : Prop :=
  ∃ g : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ), ContDiffAt ℝ ∞ g x ∧ g x = y ∧
    ∀ᶠ u in 𝓝 x, D.chartMap b (g u) = D.chartMap a u

theorem isOpenEmbedding_chartMap (a : D.Chart) : IsOpenEmbedding (D.chartMap a) := by
  rcases a with c | c | a
  · exact D.isOpenEmbedding_interiorChart c
  · exact (D.isOpenEmbedding_faceMap c).1
  · exact (D.isOpenEmbedding_seamMap a).comp D.seamEquiv.toHomeomorph.isOpenEmbedding

theorem interiorLift_chart (a : D.Chart) (x : Fin (N + 1) → ℝ) {p : M}
    (hp : p ∉ (manifoldModel (N + 1)).boundary M) (h : D.chartMap a x = D.pt p) :
    D.InteriorLift (D.chartMap a) x p := by
  rcases a with c | c | a
  · exact D.interiorLift_interior c x hp h
  · exact D.interiorLift_face c x hp h
  · exact D.interiorLift_seam a x hp h

theorem lifts_interior (a b : D.Chart) (x y : Fin (N + 1) → ℝ) {p : M}
    (hp : p ∉ (manifoldModel (N + 1)).boundary M) (ha : D.chartMap a x = D.pt p)
    (hb : D.chartMap b y = D.pt p) : D.Lifts a b x y := by
  obtain ⟨⟨P, Ps, Px, Pe⟩, -⟩ := D.interiorLift_chart a x hp ha
  obtain ⟨-, ⟨Q, Qs, Qy, Qe⟩⟩ := D.interiorLift_chart b y hp hb
  refine ⟨Q ∘ P, ?_, ?_, ?_⟩
  · rw [← Px] at Qs
    exact (Qs.comp x Ps).contDiffAt
  · change Q (P x) = y
    rw [Px, Qy]
  · have c : Tendsto P (𝓝 x) (𝓝 p) := Px ▸ Ps.continuousAt
    filter_upwards [Pe, c.eventually Qe] with u hu hu'
    change D.chartMap b (Q (P u)) = _
    rw [hu', hu]

theorem face_boundary (c : FaceChart D) (x : Fin (N + 1) → ℝ) {p : M}
    (hp : p ∈ (manifoldModel (N + 1)).boundary M) (h : D.faceMap c (D.faceEquiv x) = D.pt p) :
    ∃ v, D.faceEquiv x = (v, 0) ∧ D.pt (D.upper (c.η v)) = D.pt p := by
  obtain ⟨v, r, hx⟩ : ∃ v r, D.faceEquiv x = (v, r) := ⟨_, _, rfl⟩
  have r0 : r = 0 := by
    by_contra r0
    have out : ∀ (z : (manifoldModel (N + 1)).boundary M) (s : ℝ), s ≠ 0 →
        D.pt (D.κ (z, timeLine (flatten D.ε |s|))) ≠ D.pt p := by
      intro z s hs e
      have p0 : 0 < flatten D.ε |s| := lt_of_le_of_ne
        (flatten_nonneg D.εpos.le (abs_nonneg s)) fun h =>
          hs (abs_eq_zero.1 ((flatten_eq_zero_iff D.εpos).1 h.symm))
      have n := D.κ_timeLine_notMem z p0 (lt_of_abs_lt (abs_flatten_lt D.εpos _))
      have e' := (D.pt_eq_of_interior n).1 e.symm
      exact n (e' ▸ hp)
    rw [hx] at h
    exact out _ r r0 h
  refine ⟨v, by rw [hx, r0], ?_⟩
  rw [hx, r0, D.faceMap_zero] at h
  rw [c.upper_η]
  exact h

theorem seam_boundary (a : D.S) (x : Fin (N + 1) → ℝ) {p : M}
    (hp : p ∈ (manifoldModel (N + 1)).boundary M) (h : D.seamMap a (D.seamEquiv x) = D.pt p) :
    ∃ w θ, 0 ≤ θ ∧ θ < D.ε ∧ D.seamEquiv x = (w, unsquash (D.ε ^ 2) ((θ : ℂ) ^ 2)) ∧
      D.pt (D.Θ a (w, θ)) = D.pt p := by
  obtain ⟨w, ζ, hx⟩ : ∃ w ζ, D.seamEquiv x = (w, ζ) := ⟨_, _, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = D.seamRoot ζ := ⟨_, rfl⟩
  have qb := D.seamRoot_bounds ζ
  rw [← hq] at qb
  have formula : D.seamMap a (w, ζ) = D.pt (D.κ (D.Θ a (w, q.re), timeLine q.im)) := by
    rw [hq]
    rfl
  rw [hx, formula] at h
  have n0 : 0 ≤ q.im := by
    rw [hq]
    exact upperRoot_im _
  have q0 : q.im = 0 := by
    by_contra c
    have n := D.κ_timeLine_notMem (D.Θ a (w, q.re)) (lt_of_le_of_ne n0 (Ne.symm c)) qb.2
    have e' := (D.pt_eq_of_interior n).1 h.symm
    exact n (e' ▸ hp)
  have re0 : 0 ≤ q.re := by
    rw [hq]
    refine upperRoot_re_nonneg_of_im ?_
    rw [hq] at q0
    exact q0
  have qq : (q.re : ℂ) = q := Complex.ext rfl (by rw [Complex.ofReal_im, q0])
  have zz : squash (D.ε ^ 2) ζ = (q.re : ℂ) ^ 2 := by
    rw [qq, hq, seamRoot, upperRoot_sq]
  refine ⟨w, q.re, re0, lt_of_abs_lt qb.1, ?_, ?_⟩
  · rw [hx, ← zz, unsquash_squash (pow_pos D.εpos 2)]
  · rw [q0, D.κ_timeLine_zero] at h
    exact h

theorem seam_side (a : D.S) (w : Fin D.j → ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ < D.ε) :
    ∃ q, D.lower q = (D.Θ a (w, -θ) : M) ∧ D.upper q = (D.Θ a (w, θ) : M) := by
  have h := D.fold a w (-θ) (by rwa [abs_neg, abs_of_nonneg h0]) (neg_nonpos.2 h0)
  rwa [neg_neg] at h

theorem seam_face (a : D.S) (c : FaceChart D) (w : Fin D.j → ℝ) {θ : ℝ} (h0 : 0 ≤ θ)
    (hθ : θ < D.ε) (v : Fin N → ℝ) (h : D.pt (D.upper (c.η v)) = D.pt (D.Θ a (w, θ))) :
    0 < θ ∧ c.χu v = D.Θ a (w, θ) := by
  obtain ⟨q, hl, hu⟩ := D.seam_side a w h0 hθ
  rw [← hu] at h
  have e := D.upper_eq_of_pt_eq h
  refine ⟨lt_of_le_of_ne h0 fun z => c.notMem v ?_, ?_⟩
  · rw [e]
    subst z
    rw [neg_zero] at hl
    exact ((D.gluing.eq_iff q q).1 (hl.trans hu.symm)).2
  · exact Subtype.ext (by rw [← c.upper_η, e, hu])

theorem χ_of_seam (a : D.S) (c : FaceChart D) (w : Fin D.j → ℝ) {θ : ℝ} (h0 : 0 < θ)
    (hθ : θ < D.ε) (v : Fin N → ℝ) (h : c.χu v = D.Θ a (w, θ)) : c.χl v = D.Θ a (w, -θ) := by
  obtain ⟨q, hl, hu⟩ := D.seam_side a w h0.le hθ
  have e : c.η v = q := D.gluing.injective_upper (by rw [c.upper_η, h, hu])
  exact Subtype.ext (by rw [← c.lower_η, e, hl])

theorem lifts_face_face (c c' : FaceChart D) (x y : Fin (N + 1) → ℝ) {p : M}
    (hp : p ∈ (manifoldModel (N + 1)).boundary M) (ha : D.faceMap c (D.faceEquiv x) = D.pt p)
    (hb : D.faceMap c' (D.faceEquiv y) = D.pt p) :
    D.Lifts (.inr (.inl c)) (.inr (.inl c')) x y := by
  obtain ⟨v, hx, ea⟩ := D.face_boundary c x hp ha
  obtain ⟨v', hy, eb⟩ := D.face_boundary c' y hp hb
  have e : c.η v = c'.η v' := D.upper_eq_of_pt_eq (ea.trans eb.symm)
  have χe : c'.χu v' = c.χu v := Subtype.ext (by rw [← c'.upper_η, ← c.upper_η, e])
  have d := c'.diffeou v'
  have li : d.localInverse (c.χu v) = v' := by
    rw [← χe]
    exact d.localInverse_left_inv d.localInverse_mem_target
  set h : (Fin N → ℝ) → (Fin N → ℝ) := fun u => d.localInverse (c.χu u) with hh
  have hs : ContDiffAt ℝ ∞ h v := by
    have g := d.contMDiffAt_localInverse
    rw [χe] at g
    exact (g.comp v (c.diffeou v).contMDiffAt).contDiffAt
  have pr : ∀ᶠ u in 𝓝 v, c'.χu (h u) = c.χu u := by
    have g := d.localInverse_eventuallyEq_right
    rw [χe] at g
    exact (c.diffeou v).contMDiffAt.continuousAt.eventually g
  refine ⟨fun u => D.faceEquiv.symm (h (D.faceEquiv u).1, (D.faceEquiv u).2), ?_, ?_, ?_⟩
  · have a₁ : ContDiffAt ℝ ∞ (fun u => h (D.faceEquiv u).1) x := by
      have g : ContDiffAt ℝ ∞ h (D.faceEquiv x).1 := by
        rw [hx]
        exact hs
      exact ContDiffAt.comp (g := h) (f := fun u => (D.faceEquiv u).1) x g
        (contDiff_fst.comp D.faceEquiv.contDiff).contDiffAt
    exact D.faceEquiv.symm.contDiff.contDiffAt.comp x
      (a₁.prodMk (contDiff_snd.comp D.faceEquiv.contDiff).contDiffAt)
  · change D.faceEquiv.symm (h (D.faceEquiv x).1, (D.faceEquiv x).2) = y
    rw [hx]
    change D.faceEquiv.symm (d.localInverse (c.χu v), 0) = y
    rw [li, ← hy, D.faceEquiv.symm_apply_apply]
  · have t : Tendsto (fun u => (D.faceEquiv u).1) (𝓝 x) (𝓝 v) := by
      have g := (continuous_fst.comp D.faceEquiv.continuous).tendsto x
      have e : (D.faceEquiv x).1 = v := by rw [hx]
      rwa [comp_apply, e] at g
    filter_upwards [t.eventually pr] with u hu
    have ηe : c'.η (h (D.faceEquiv u).1) = c.η (D.faceEquiv u).1 :=
      D.gluing.injective_upper (by rw [c'.upper_η, c.upper_η, hu])
    have le : c'.χl (h (D.faceEquiv u).1) = c.χl (D.faceEquiv u).1 :=
      Subtype.ext (by rw [← c'.lower_η, ← c.lower_η, ηe])
    change D.faceMap c' (D.faceEquiv (D.faceEquiv.symm _)) = D.faceMap c (D.faceEquiv u)
    rw [D.faceEquiv.apply_symm_apply]
    change D.pt (D.κ (if 0 ≤ (D.faceEquiv u).2 then c'.χu (h (D.faceEquiv u).1) else
      c'.χl (h (D.faceEquiv u).1), _)) = _
    rw [hu, le]
    rfl

theorem lifts_face_seam (c : FaceChart D) (a : D.S) (x y : Fin (N + 1) → ℝ) {p : M}
    (hp : p ∈ (manifoldModel (N + 1)).boundary M) (ha : D.faceMap c (D.faceEquiv x) = D.pt p)
    (hb : D.seamMap a (D.seamEquiv y) = D.pt p) :
    D.Lifts (.inr (.inl c)) (.inr (.inr a)) x y := by
  have ρpos : 0 < D.ε ^ 2 := pow_pos D.εpos 2
  obtain ⟨v, hx, ea⟩ := D.face_boundary c x hp ha
  obtain ⟨w, θ, h0, hθ, hy, eb⟩ := D.seam_boundary a y hp hb
  obtain ⟨θ0, χv⟩ := D.seam_face a c w h0 hθ v (ea.trans eb.symm)
  have θb : |θ| < D.ε := by rwa [abs_of_nonneg h0]
  have d := D.Θdiffeo a (w, θ) θb
  have li : d.localInverse (c.χu v) = (w, θ) := by
    rw [χv]
    exact d.localInverse_left_inv d.localInverse_mem_target
  set h : (Fin N → ℝ) → (Fin D.j → ℝ) × ℝ := fun u => d.localInverse (c.χu u) with hh
  have hv : h v = (w, θ) := li
  have hs : ContDiffAt ℝ ∞ h v := by
    have g := d.contMDiffAt_localInverse
    rw [← χv] at g
    exact (g.comp v (c.diffeou v).contMDiffAt).contDiffAt
  have pr : ∀ᶠ u in 𝓝 v, D.Θ a (h u) = c.χu u := by
    have g := d.localInverse_eventuallyEq_right
    rw [← χv] at g
    exact (c.diffeou v).contMDiffAt.continuousAt.eventually g
  set z : (Fin (N + 1) → ℝ) → ℂ := fun u =>
    (((h (D.faceEquiv u).1).2 : ℂ) + (flatten D.ε (D.faceEquiv u).2 : ℂ) * Complex.I) ^ 2 with hz
  have hsx : ContDiffAt ℝ ∞ (fun u => h (D.faceEquiv u).1) x := by
    have g : ContDiffAt ℝ ∞ h (D.faceEquiv x).1 := by
      rw [hx]
      exact hs
    exact ContDiffAt.comp (g := h) (f := fun u => (D.faceEquiv u).1) x g
      (contDiff_fst.comp D.faceEquiv.contDiff).contDiffAt
  have zs : ContDiffAt ℝ ∞ z x := by
    refine ContDiffAt.pow (ContDiffAt.add ?_ (ContDiffAt.mul ?_ contDiffAt_const)) 2
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_snd.comp x hsx)
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x ((contDiff_flatten D.ε).comp
        (contDiff_snd.comp D.faceEquiv.contDiff)).contDiffAt
  have zx : z x = (θ : ℂ) ^ 2 := by
    change (((h (D.faceEquiv x).1).2 : ℂ) + (flatten D.ε (D.faceEquiv x).2 : ℂ) * Complex.I) ^ 2 = _
    rw [hx]
    change (((h v).2 : ℂ) + (flatten D.ε 0 : ℂ) * Complex.I) ^ 2 = _
    rw [hv, (flatten_eq_zero_iff D.εpos).2 rfl, Complex.ofReal_zero, zero_mul, add_zero]
  have zn : ‖z x‖ < D.ε ^ 2 := by
    rw [zx, norm_pow, Complex.norm_of_nonneg h0]
    exact pow_lt_pow_left₀ hθ h0 two_ne_zero
  refine ⟨fun u => D.seamEquiv.symm ((h (D.faceEquiv u).1).1, unsquash (D.ε ^ 2) (z u)), ?_, ?_,
    ?_⟩
  · exact D.seamEquiv.symm.contDiff.contDiffAt.comp x
      ((contDiffAt_fst.comp x hsx).prodMk ((contDiffAt_unsquash ρpos zn).comp x zs))
  · apply D.seamEquiv.injective
    change D.seamEquiv (D.seamEquiv.symm _) = _
    rw [D.seamEquiv.apply_symm_apply, zx, hx, hy]
    change ((h v).1, _) = _
    rw [hv]
  · have t : Tendsto (fun u => (D.faceEquiv u).1) (𝓝 x) (𝓝 v) := by
      have g := (continuous_fst.comp D.faceEquiv.continuous).tendsto x
      have e : (D.faceEquiv x).1 = v := by rw [hx]
      rwa [comp_apply, e] at g
    have h₁ : ∀ᶠ u in 𝓝 x, 0 < (h (D.faceEquiv u).1).2 ∧ (h (D.faceEquiv u).1).2 < D.ε := by
      have c₁ := (continuousAt_snd.comp hsx.continuousAt)
      have e : (h (D.faceEquiv x).1).2 = θ := by
        rw [hx]
        change (h v).2 = θ
        rw [hv]
      exact (c₁.eventually_const_lt (show 0 < (h (D.faceEquiv x).1).2 by rw [e]; exact θ0)).and
        (c₁.eventually_lt_const (show (h (D.faceEquiv x).1).2 < D.ε by rw [e]; exact hθ))
    have h₂ : ∀ᶠ u in 𝓝 x, ‖z u‖ < D.ε ^ 2 := zs.continuousAt.norm.eventually_lt_const zn
    filter_upwards [t.eventually pr, h₁, h₂] with u hu hθu hzu
    obtain ⟨v1, r, hur⟩ : ∃ v1 r, D.faceEquiv u = (v1, r) := ⟨_, _, rfl⟩
    rw [hur] at hu hθu
    obtain ⟨w1, θ1, hwθ⟩ : ∃ w1 θ1, h v1 = (w1, θ1) := ⟨_, _, rfl⟩
    change D.Θ a (h v1) = c.χu v1 at hu
    change 0 < (h v1).2 ∧ (h v1).2 < D.ε at hθu
    rw [hwθ] at hu hθu
    have zu : z u = ((θ1 : ℂ) + (flatten D.ε r : ℂ) * Complex.I) ^ 2 := by
      change (((h (D.faceEquiv u).1).2 : ℂ) + (flatten D.ε (D.faceEquiv u).2 : ℂ) * Complex.I) ^ 2 = _
      rw [hur]
      change (((h v1).2 : ℂ) + (flatten D.ε r : ℂ) * Complex.I) ^ 2 = _
      rw [hwθ]
    have mk : ∀ s : ℝ, (⟨θ1, s⟩ : ℂ) = (θ1 : ℂ) + (s : ℂ) * Complex.I := fun s =>
      Complex.mk_eq_add_mul_I _ _
    have fl : |flatten D.ε r| < D.ε := abs_flatten_lt D.εpos r
    have small : θ1 ^ 2 + (flatten D.ε r) ^ 2 < D.ε ^ 2 := by
      have n := hzu
      rw [zu, ← mk, norm_pow, Complex.sq_norm, Complex.normSq_mk] at n
      rwa [sq, sq (flatten D.ε r)]
    change D.seamMap a (D.seamEquiv (D.seamEquiv.symm _)) = D.faceMap c (D.faceEquiv u)
    rw [D.seamEquiv.apply_symm_apply, zu, hur]
    change D.seamMap a ((h v1).1, _) = _
    rw [hwθ]
    rcases le_or_gt 0 r with rn | rn
    · have f0 : 0 ≤ flatten D.ε r := flatten_nonneg D.εpos.le rn
      rw [← mk, D.seam_formula a w1 f0 small, hu, D.faceMap_pos c v1 rn]
    · have f0 : 0 ≤ flatten D.ε (-r) := flatten_nonneg D.εpos.le (by linarith)
      have flip : ((θ1 : ℂ) + (flatten D.ε r : ℂ) * Complex.I) ^ 2 =
          (⟨-θ1, flatten D.ε (-r)⟩ : ℂ) ^ 2 := by
        have e : (⟨-θ1, flatten D.ε (-r)⟩ : ℂ) =
            -((θ1 : ℂ) + (flatten D.ε r : ℂ) * Complex.I) := by
          rw [Complex.mk_eq_add_mul_I, flatten_neg]
          push_cast
          ring
        rw [e, neg_sq]
      have small' : (-θ1) ^ 2 + (flatten D.ε (-r)) ^ 2 < D.ε ^ 2 := by
        rwa [flatten_neg, neg_sq, neg_sq]
      have χl := D.χ_of_seam a c w1 hθu.1 hθu.2 v1 hu.symm
      rw [flip, D.seam_formula a w1 f0 small', ← χl, D.faceMap_neg c v1 rn]

theorem lifts_seam_face (a : D.S) (c : FaceChart D) (x y : Fin (N + 1) → ℝ) {p : M}
    (hp : p ∈ (manifoldModel (N + 1)).boundary M) (ha : D.seamMap a (D.seamEquiv x) = D.pt p)
    (hb : D.faceMap c (D.faceEquiv y) = D.pt p) :
    D.Lifts (.inr (.inr a)) (.inr (.inl c)) x y := by
  have ρpos : 0 < D.ε ^ 2 := pow_pos D.εpos 2
  obtain ⟨w, θ, h0, hθ, hx, ea⟩ := D.seam_boundary a x hp ha
  obtain ⟨v, hy, eb⟩ := D.face_boundary c y hp hb
  obtain ⟨θ0, χv⟩ := D.seam_face a c w h0 hθ v (eb.trans ea.symm)
  have d := c.diffeou v
  have li : d.localInverse (D.Θ a (w, θ)) = v := by
    rw [← χv]
    exact d.localInverse_left_inv d.localInverse_mem_target
  have slit : (θ : ℂ) ^ 2 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_mem_slitPlane.2 (pow_pos θ0 2)
  set root : (Fin (N + 1) → ℝ) → ℂ := fun u =>
    (squash (D.ε ^ 2) (D.seamEquiv u).2) ^ (2⁻¹ : ℂ) with hroot
  have sqx : squash (D.ε ^ 2) (D.seamEquiv x).2 = (θ : ℂ) ^ 2 := by
    rw [hx]
    refine squash_unsquash ρpos ?_
    rw [norm_pow, Complex.norm_of_nonneg h0]
    exact pow_lt_pow_left₀ hθ h0 two_ne_zero
  have rootx : root x = (θ : ℂ) := by
    change (squash (D.ε ^ 2) (D.seamEquiv x).2) ^ (2⁻¹ : ℂ) = _
    rw [sqx, cpow_half_of_re_pos (by rwa [Complex.ofReal_re])]
  have sqs : ContDiffAt ℝ ∞ (fun u => squash (D.ε ^ 2) (D.seamEquiv u).2) x :=
    ((contDiff_squash _).comp (contDiff_snd.comp D.seamEquiv.contDiff)).contDiffAt
  have rs : ContDiffAt ℝ ∞ root x := by
    have g := contDiffAt_cpow_half slit
    rw [← sqx] at g
    exact ContDiffAt.comp x g sqs
  set arg : (Fin (N + 1) → ℝ) → (Fin D.j → ℝ) × ℝ := fun u => ((D.seamEquiv u).1, (root u).re)
    with harg
  have argx : arg x = (w, θ) := by
    change ((D.seamEquiv x).1, (root x).re) = _
    rw [rootx, hx, Complex.ofReal_re]
  have args : ContDiffAt ℝ ∞ arg x :=
    (contDiff_fst.comp D.seamEquiv.contDiff).contDiffAt.prodMk
      (Complex.reCLM.contDiff.contDiffAt.comp x rs)
  have θb : |θ| < D.ε := by rwa [abs_of_nonneg h0]
  have dΘ := D.Θdiffeo a (w, θ) θb
  have Θs : ContMDiffAt 𝓘(ℝ, Fin (N + 1) → ℝ) (closedModel N) ∞ (fun u => D.Θ a (arg u)) x := by
    refine ContMDiffAt.comp x ?_ args.contMDiffAt
    rw [argx]
    exact dΘ.contMDiffAt
  have Θx : D.Θ a (arg x) = D.Θ a (w, θ) := by rw [argx]
  set h : (Fin (N + 1) → ℝ) → (Fin N → ℝ) := fun u => d.localInverse (D.Θ a (arg u)) with hh
  have hs : ContDiffAt ℝ ∞ h x := by
    have g := d.contMDiffAt_localInverse
    rw [χv, ← Θx] at g
    exact (g.comp x Θs).contDiffAt
  have hhx : h x = v := by
    change d.localInverse (D.Θ a (arg x)) = v
    rw [Θx, li]
  have pr : ∀ᶠ u in 𝓝 x, c.χu (h u) = D.Θ a (arg u) := by
    have g := d.localInverse_eventuallyEq_right
    rw [χv, ← Θx] at g
    exact Θs.continuousAt.eventually g
  have imx : (root x).im = 0 := by rw [rootx, Complex.ofReal_im]
  have ims : ContDiffAt ℝ ∞ (fun u => (root u).im) x := Complex.imCLM.contDiff.contDiffAt.comp x rs
  have rr : ContDiffAt ℝ ∞ (fun u => unflatten D.ε (root u).im) x := by
    have g : ContDiffAt ℝ ∞ (unflatten D.ε) (root x).im := by
      rw [imx]
      exact contDiffAt_unflatten (by rw [abs_zero]; exact D.εpos)
    exact ContDiffAt.comp x g ims
  refine ⟨fun u => D.faceEquiv.symm (h u, unflatten D.ε (root u).im), ?_, ?_, ?_⟩
  · exact D.faceEquiv.symm.contDiff.contDiffAt.comp x (hs.prodMk rr)
  · apply D.faceEquiv.injective
    change D.faceEquiv (D.faceEquiv.symm _) = _
    rw [D.faceEquiv.apply_symm_apply, hy, hhx, imx, unflatten_zero]
  · have h₁ : ∀ᶠ u in 𝓝 x, 0 < (root u).re ∧ (root u).re < D.ε := by
      have c₁ : ContinuousAt (fun u => (root u).re) x :=
        Complex.continuous_re.continuousAt.comp rs.continuousAt
      have e : (root x).re = θ := by rw [rootx, Complex.ofReal_re]
      exact (c₁.eventually_const_lt (show 0 < (root x).re by rw [e]; exact θ0)).and
        (c₁.eventually_lt_const (show (root x).re < D.ε by rw [e]; exact hθ))
    have h₂ : ∀ᶠ u in 𝓝 x, |(root u).im| < D.ε := by
      have c₁ : ContinuousAt (fun u => |(root u).im|) x := ims.continuousAt.abs
      exact c₁.eventually_lt_const (show |(root x).im| < D.ε by rw [imx, abs_zero]; exact D.εpos)
    filter_upwards [pr, h₁, h₂] with u hu hre him
    obtain ⟨w1, ζ1, hu1⟩ : ∃ w1 ζ1, D.seamEquiv u = (w1, ζ1) := ⟨_, _, rfl⟩
    have au : arg u = (w1, (root u).re) := by
      change ((D.seamEquiv u).1, (root u).re) = _
      rw [hu1]
    rw [au] at hu
    have r2 : root u ^ 2 = squash (D.ε ^ 2) ζ1 := by
      change ((squash (D.ε ^ 2) (D.seamEquiv u).2) ^ (2⁻¹ : ℂ)) ^ 2 = _
      rw [cpow_half_sq, hu1]
    change D.faceMap c (D.faceEquiv (D.faceEquiv.symm _)) = D.seamMap a (D.seamEquiv u)
    rw [D.faceEquiv.apply_symm_apply, hu1]
    have lhs : D.seamMap a (w1, ζ1) =
        D.pt (D.κ (D.Θ a (w1, (D.seamRoot ζ1).re), timeLine (D.seamRoot ζ1).im)) := rfl
    rw [lhs]
    rcases le_or_gt 0 (root u).im with im | im
    · have e : D.seamRoot ζ1 = root u := by
        refine upperRoot_eq r2 ?_
        rcases eq_or_lt_of_le im with i | i
        · exact Or.inr ⟨i.symm, hre.1.le⟩
        · exact Or.inl i
      rw [e, D.faceMap_pos c (h u) (unflatten_nonneg im), flatten_unflatten D.εpos him, hu]
    · have e : D.seamRoot ζ1 = -root u := by
        refine upperRoot_eq (by rw [neg_sq, r2]) (Or.inl ?_)
        rw [Complex.neg_im]
        linarith
      have un : unflatten D.ε (root u).im < 0 := by
        have p := unflatten_pos (ε := D.ε) (neg_pos.2 im) (by
          rw [abs_of_neg im] at him
          exact him)
        rw [unflatten_neg] at p
        linarith
      have him' : |-(root u).im| < D.ε := by rwa [abs_neg]
      have χl := D.χ_of_seam a c w1 hre.1 hre.2 (h u) hu
      rw [e, Complex.neg_re, Complex.neg_im, D.faceMap_neg c (h u) un, ← unflatten_neg,
        flatten_unflatten D.εpos him', χl]

theorem lifts_seam_seam (a a' : D.S) (x y : Fin (N + 1) → ℝ) {p : M}
    (hp : p ∈ (manifoldModel (N + 1)).boundary M) (ha : D.seamMap a (D.seamEquiv x) = D.pt p)
    (hb : D.seamMap a' (D.seamEquiv y) = D.pt p) :
    D.Lifts (.inr (.inr a)) (.inr (.inr a')) x y := by
  have ρpos : 0 < D.ε ^ 2 := pow_pos D.εpos 2
  obtain ⟨w, θ, h0, hθ, hx, ea⟩ := D.seam_boundary a x hp ha
  obtain ⟨w', θ', h0', hθ', hy, eb⟩ := D.seam_boundary a' y hp hb
  obtain ⟨q, -, hu⟩ := D.seam_side a w h0 hθ
  obtain ⟨q', -, hu'⟩ := D.seam_side a' w' h0' hθ'
  have e : q = q' := D.upper_eq_of_pt_eq (by rw [hu, hu', ea, eb])
  have Θe : D.Θ a (w, θ) = D.Θ a' (w', θ') := Subtype.ext (by rw [← hu, ← hu', e])
  obtain ⟨θe, g, gs, gw, ge⟩ := D.compat a a' w θ w' θ' (by rwa [abs_of_nonneg h0])
    (by rwa [abs_of_nonneg h0']) Θe
  refine ⟨fun u => D.seamEquiv.symm (g (D.seamEquiv u).1, (D.seamEquiv u).2), ?_, ?_, ?_⟩
  · have a₁ : ContDiffAt ℝ ∞ (fun u => g (D.seamEquiv u).1) x := by
      have g' : ContDiffAt ℝ ∞ g (D.seamEquiv x).1 := by
        rw [hx]
        exact gs
      exact g'.comp x (contDiff_fst.comp D.seamEquiv.contDiff).contDiffAt
    exact D.seamEquiv.symm.contDiff.contDiffAt.comp x
      (a₁.prodMk (contDiff_snd.comp D.seamEquiv.contDiff).contDiffAt)
  · apply D.seamEquiv.injective
    change D.seamEquiv (D.seamEquiv.symm _) = _
    rw [D.seamEquiv.apply_symm_apply, hx, hy, ← θe]
    change (g w, _) = _
    rw [gw]
  · have t : Tendsto (fun u => (D.seamEquiv u).1) (𝓝 x) (𝓝 w) := by
      have g' := (continuous_fst.comp D.seamEquiv.continuous).tendsto x
      have e : (D.seamEquiv x).1 = w := by rw [hx]
      rwa [comp_apply, e] at g'
    filter_upwards [t.eventually ge] with u hu
    change D.seamMap a' (D.seamEquiv (D.seamEquiv.symm _)) = D.seamMap a (D.seamEquiv u)
    rw [D.seamEquiv.apply_symm_apply]
    have qb := D.seamRoot_bounds (D.seamEquiv u).2
    change D.pt (D.κ (D.Θ a' (g (D.seamEquiv u).1, (D.seamRoot (D.seamEquiv u).2).re), _)) =
      D.pt (D.κ (D.Θ a ((D.seamEquiv u).1, (D.seamRoot (D.seamEquiv u).2).re), _))
    rw [hu _ qb.1]

theorem interior_disjoint (c : InteriorChart N M) (x : Fin (N + 1) → ℝ) {p : M}
    (hp : p ∈ (manifoldModel (N + 1)).boundary M) (h : D.interiorChart c x = D.pt p) : False := by
  have e := (D.pt_eq_of_interior (c.interior x)).1 h.symm
  exact c.interior x (e ▸ hp)

theorem lifts (a b : D.Chart) (x y : Fin (N + 1) → ℝ) (h : D.chartMap a x = D.chartMap b y) :
    D.Lifts a b x y := by
  obtain ⟨p, hp⟩ : ∃ p, D.pt p = D.chartMap a x := Quot.mk_surjective _
  have ha : D.chartMap a x = D.pt p := hp.symm
  have hb : D.chartMap b y = D.pt p := h.symm.trans ha
  by_cases hi : p ∈ (manifoldModel (N + 1)).boundary M
  swap
  · exact D.lifts_interior a b x y hi ha hb
  rcases a with c | c | a
  · exact (D.interior_disjoint c x hi ha).elim
  · rcases b with c' | c' | a'
    · exact (D.interior_disjoint c' y hi hb).elim
    · exact D.lifts_face_face c c' x y hi ha hb
    · exact D.lifts_face_seam c a' x y hi ha hb
  · rcases b with c' | c' | a'
    · exact (D.interior_disjoint c' y hi hb).elim
    · exact D.lifts_seam_face a c' x y hi ha hb
    · exact D.lifts_seam_seam a a' x y hi ha hb

end SeamData

end Novikov.WallSurgery.Tori
