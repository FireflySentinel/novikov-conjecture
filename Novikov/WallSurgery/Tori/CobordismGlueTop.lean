module

public import Novikov.WallSurgery.Tori.CobordismUnfold
public import Novikov.WallSurgery.Tori.CobordismAtlas
public import Novikov.WallSurgery.Tori.CobordismPaste

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold)
open _root_.Novikov.WallSurgery.Normal (Glued glueInl glueInr glueSetoid IsPartialMatching
  glueInl_injective glueInr_injective glueInl_eq_glueInr range_glueInl_union_range_glueInr
  continuous_glueInl continuous_glueInr)

variable {k n : ℕ}

theorem coe_faceSphere (v : HandleSphere k) (σ : ℝ) :
    (faceSphere v σ : EuclideanSpace ℝ (Fin (k + 1))) = merPt (v : EuclideanSpace ℝ (Fin k)) σ 0 := by
  refine congrArg (WithLp.toLp 2) (congrArg₂ (fun a b => Fin.snoc (α := fun _ => ℝ) a b)
    (funext fun i => ?_) ?_)
  · ring
  · ring

theorem merSig_faceSphere (v : HandleSphere k) {σ : ℝ} (hσ : |σ| < 2) :
    merSig (faceSphere v σ : EuclideanSpace ℝ (Fin (k + 1))) = σ := by
  rw [coe_faceSphere, merSig_merPt (mem_sphere_zero_iff_norm.1 v.2) hσ two_pos]

theorem merDir_faceSphere (v : HandleSphere k) {σ : ℝ} (hσ : |σ| < 2) :
    merDir (faceSphere v σ : EuclideanSpace ℝ (Fin (k + 1))) = v := by
  rw [coe_faceSphere, merDir_merPt (mem_sphere_zero_iff_norm.1 v.2) hσ two_pos]

theorem faceSphere_mem_band (v : HandleSphere k) {σ : ℝ} (hσ : |σ| < 1 / 2) :
    faceSphere v σ ∈ equatorBand k := by
  change |(faceSphere v σ : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < Real.sin (Real.pi / 8)
  rw [coe_faceSphere, merPt_last, zero_div, sub_zero, one_mul]
  have hp := Real.pi_pos
  have h : |Real.pi * σ / 4| < Real.pi / 8 := by
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (h.le.trans (by linarith))]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [abs_nonneg (Real.pi * σ / 4)])
    (by linarith) h

theorem norm_discX_band {u : HandleSphere (k + 1)} (hu : u ∈ equatorBand k) :
    0 < ‖discX (u : EuclideanSpace ℝ (Fin (k + 1)))‖ := by
  refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
  have h1 := norm_sq_discX (u : EuclideanSpace ℝ (Fin (k + 1)))
  rw [← h, mem_sphere_zero_iff_norm.1 u.2, one_pow, zero_pow two_ne_zero, zero_add,
    ← sq_abs] at h1
  have h2 : |(u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h1.symm
  have h3 : |(u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < Real.sin (Real.pi / 8) := hu
  linarith [Real.sin_le_one (Real.pi / 8)]

def bandDir {u : HandleSphere (k + 1)} (hu : u ∈ equatorBand k) : HandleSphere k :=
  ⟨merDir (u : EuclideanSpace ℝ (Fin (k + 1))),
    mem_sphere_zero_iff_norm.2 (norm_merDir (norm_discX_band hu))⟩

theorem merPt_band {u : HandleSphere (k + 1)} (hu : u ∈ equatorBand k) :
    merPt (merDir (u : EuclideanSpace ℝ (Fin (k + 1))))
      (merSig (u : EuclideanSpace ℝ (Fin (k + 1)))) 0 = (u : EuclideanSpace ℝ (Fin (k + 1))) := by
  have h : merDep (u : EuclideanSpace ℝ (Fin (k + 1))) = 0 := by
    rw [merDep, mem_sphere_zero_iff_norm.1 u.2]
    ring
  conv_rhs => rw [← merPt_mer (norm_discX_band hu), h]

theorem abs_merSig_band {u : HandleSphere (k + 1)} (hu : u ∈ equatorBand k) :
    |merSig (u : EuclideanSpace ℝ (Fin (k + 1)))| < 1 / 2 := by
  set σ := merSig (u : EuclideanSpace ℝ (Fin (k + 1))) with hσ
  have h : |(u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < Real.sin (Real.pi / 8) := hu
  rw [← merPt_band hu, ← hσ, merPt_last, zero_div, sub_zero, one_mul] at h
  have hp := Real.pi_pos
  obtain ⟨h₁, h₂⟩ := angle_mem (abs_merSig_lt (u : EuclideanSpace ℝ (Fin (k + 1))))
  rw [← hσ] at h₁ h₂
  have h3 : |Real.pi * σ / 4| ≤ Real.pi / 2 := abs_le.2 ⟨h₁.le, h₂.le⟩
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (h3.trans (by linarith))] at h
  have h4 : |Real.pi * σ / 4| < Real.pi / 8 := by
    refine lt_of_not_ge fun c => ?_
    exact h.not_ge (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h3 c)
  rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4
  nlinarith

abbrev BandDomain (k n : ℕ) := collarDomain (k + 1) n (equatorBand k)

def bandPoint (v : HandleSphere k) (t : Fin n → ℝ) (σ s : ℝ) (hσ : |σ| < 1 / 2) (hs : 0 ≤ s)
    (hs1 : s < 1) : BandDomain k n :=
  ⟨(faceSphere v σ, t, ⟨s, hs, hs1.le⟩), faceSphere_mem_band v hσ, hs1⟩

def sig (a : BandDomain k n) : ℝ := merSig (a.1.1 : EuclideanSpace ℝ (Fin (k + 1)))

def dep (a : BandDomain k n) : ℝ := a.1.2.2

def dirn (a : BandDomain k n) : HandleSphere k := bandDir a.2.1

theorem abs_sig (a : BandDomain k n) : |sig a| < 1 / 2 := abs_merSig_band a.2.1

theorem dep_nonneg (a : BandDomain k n) : 0 ≤ dep a := a.1.2.2.2.1

theorem dep_lt (a : BandDomain k n) : dep a < 1 := a.2.2

theorem norm_dirn (a : BandDomain k n) : ‖(dirn a : EuclideanSpace ℝ (Fin k))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (dirn a).2

theorem bandPoint_eta (a : BandDomain k n) :
    bandPoint (dirn a) a.1.2.1 (sig a) (dep a) (abs_sig a) (dep_nonneg a) (dep_lt a) = a :=
  Subtype.ext (Prod.ext (Subtype.ext ((coe_faceSphere _ _).trans (merPt_band a.2.1))) rfl)

theorem sig_bandPoint (v : HandleSphere k) (t : Fin n → ℝ) (σ s : ℝ) (hσ : |σ| < 1 / 2)
    (hs : 0 ≤ s) (hs1 : s < 1) : sig (bandPoint v t σ s hσ hs hs1) = σ :=
  merSig_faceSphere v (hσ.trans (by norm_num))

theorem dirn_bandPoint (v : HandleSphere k) (t : Fin n → ℝ) (σ s : ℝ) (hσ : |σ| < 1 / 2)
    (hs : 0 ≤ s) (hs1 : s < 1) : dirn (bandPoint v t σ s hσ hs hs1) = v :=
  Subtype.ext (merDir_faceSphere v (hσ.trans (by norm_num)))

theorem collarPoint_fst (a : BandDomain k n) :
    ((collarPoint a.1).1 : EuclideanSpace ℝ (Fin (k + 1))) = merPt (dirn a) (sig a) (dep a) := by
  have h := congrArg (fun b : BandDomain k n =>
    ((collarPoint b.1).1 : EuclideanSpace ℝ (Fin (k + 1)))) (bandPoint_eta a)
  refine h.symm.trans ?_
  change (1 - dep a / 2) • (faceSphere (dirn a) (sig a) : EuclideanSpace ℝ (Fin (k + 1))) = _
  rw [coe_faceSphere]
  ext i
  induction i using Fin.lastCases with
  | last => simp [merPt]
  | cast i =>
    simp [merPt]
    ring

theorem abs_foldSig_band (a : BandDomain k n) : |foldSig (sig a) (dep a / 4)| < 1 / 2 :=
  abs_foldSig_lt (abs_sig a) (div_nonneg (dep_nonneg a) zero_le_four)
    (by linarith [dep_lt a])

theorem foldDep_band_nonneg (a : BandDomain k n) : 0 ≤ foldDep (sig a) (dep a / 4) :=
  foldDep_nonneg _ (div_nonneg (dep_nonneg a) zero_le_four)

theorem foldDep_band_le (a : BandDomain k n) : foldDep (sig a) (dep a / 4) ≤ 1 / 2 :=
  (foldDep_le _ (div_nonneg (dep_nonneg a) zero_le_four)).trans (by linarith [dep_lt a])

def phiBand (a : BandDomain k n) : BandDomain k n :=
  bandPoint (dirn a) a.1.2.1 (foldSig (sig a) (dep a / 4)) (foldDep (sig a) (dep a / 4))
    (abs_foldSig_band a) (foldDep_band_nonneg a)
    ((foldDep_band_le a).trans_lt (by norm_num))

theorem sig_phiBand (a : BandDomain k n) : sig (phiBand a) = foldSig (sig a) (dep a / 4) :=
  sig_bandPoint ..

theorem dep_phiBand (a : BandDomain k n) : dep (phiBand a) = foldDep (sig a) (dep a / 4) := rfl

def rootPt (a : BandDomain k n) : ℂ := halfRoot (sig a) (dep a)

def NearRoot (a : BandDomain k n) : Prop := (rootPt a).re < 1 / 4 ∧ |(rootPt a).im| < 1 / 2

theorem rootPt_nonneg (a : BandDomain k n) : 0 ≤ (rootPt a).re ∧ 0 ≤ (rootPt a).im :=
  halfRoot_re_nonneg_and_im (dep_nonneg a)

def unphiBand (ε : ℝ) (hε : |ε| = 1) (a : BandDomain k n) (h : NearRoot a) : BandDomain k n :=
  bandPoint (dirn a) a.1.2.1 (ε * (rootPt a).im) (4 * (rootPt a).re)
    (by rw [abs_mul, hε, one_mul]; exact h.2)
    (mul_nonneg zero_le_four (rootPt_nonneg a).1) (by linarith [h.1])

theorem phiBand_unphiBand (ε : ℝ) (hε : |ε| = 1) (a : BandDomain k n) (h : NearRoot a) :
    phiBand (unphiBand ε hε a h) = a := by
  have hs : sig (unphiBand ε hε a h) = ε * (rootPt a).im := sig_bandPoint ..
  have hd : dep (unphiBand ε hε a h) / 4 = (rootPt a).re :=
    mul_div_cancel_left₀ _ four_ne_zero
  have hv : dirn (unphiBand ε hε a h) = dirn a := dirn_bandPoint ..
  have e₁ : foldSig (ε * (rootPt a).im) (rootPt a).re = sig a := by
    have h1 : (ε * (rootPt a).im) ^ 2 = (-(rootPt a).im) ^ 2 := by
      rw [mul_pow, ← sq_abs ε, hε, one_pow, one_mul, neg_sq]
    rw [foldSig, h1, ← foldSig]
    exact foldSig_halfRoot _ _
  have e₂ : foldDep (ε * (rootPt a).im) (rootPt a).re = dep a := by
    have h1 : |ε * (rootPt a).im| = |(-(rootPt a).im)| := by rw [abs_mul, hε, one_mul, abs_neg]
    have h2 : (ε * (rootPt a).im) ^ 2 = (-(rootPt a).im) ^ 2 := by
      rw [← sq_abs, h1, sq_abs]
    rw [foldDep, h1, h2, ← foldDep]
    exact foldDep_halfRoot _ (dep_nonneg a)
  refine Eq.trans (Subtype.ext ?_) (bandPoint_eta a)
  refine Prod.ext ?_ (Prod.ext rfl (Subtype.ext ?_))
  · change faceSphere (dirn (unphiBand ε hε a h)) (foldSig _ _) = faceSphere (dirn a) (sig a)
    rw [hv, hs, hd, e₁]
  · change foldDep (sig (unphiBand ε hε a h)) (dep (unphiBand ε hε a h) / 4) = dep a
    rw [hs, hd, e₂]

theorem rootPt_phiBand (a : BandDomain k n) :
    (rootPt (phiBand a)).re = dep a / 4 ∧ (rootPt (phiBand a)).im = |sig a| := by
  have h := halfRoot_fold (σ := -|sig a|) (β := dep a / 4) (neg_nonpos.2 (abs_nonneg _))
    (div_nonneg (dep_nonneg a) zero_le_four)
  have e₁ : foldSig (-|sig a|) (dep a / 4) = foldSig (sig a) (dep a / 4) := by
    rw [foldSig, foldSig, neg_sq, sq_abs]
  have e₂ : foldDep (-|sig a|) (dep a / 4) = foldDep (sig a) (dep a / 4) := by
    rw [foldDep, foldDep, neg_sq, sq_abs, abs_neg, abs_abs]
  rw [e₁, e₂, neg_neg] at h
  rw [rootPt, sig_phiBand, dep_phiBand]
  exact h

theorem nearRoot_phiBand (a : BandDomain k n) : NearRoot (phiBand a) := by
  obtain ⟨h₁, h₂⟩ := rootPt_phiBand a
  refine ⟨by rw [h₁]; linarith [dep_lt a], by rw [h₂, abs_abs]; exact abs_sig a⟩

theorem unphiBand_phiBand (ε : ℝ) (hε : |ε| = 1) (a : BandDomain k n)
    (hs : ε * |sig a| = sig a) :
    unphiBand ε hε (phiBand a) (nearRoot_phiBand a) = a := by
  obtain ⟨h₁, h₂⟩ := rootPt_phiBand a
  refine Eq.trans (Subtype.ext ?_) (bandPoint_eta a)
  refine Prod.ext ?_ (Prod.ext rfl (Subtype.ext ?_))
  · change faceSphere (dirn (phiBand a)) (ε * (rootPt (phiBand a)).im) =
      faceSphere (dirn a) (sig a)
    rw [show dirn (phiBand a) = dirn a from dirn_bandPoint .., h₂, hs]
  · change 4 * (rootPt (phiBand a)).re = dep a
    rw [h₁]
    ring

structure GlueData {y y' y'' : StructureRep k n} (c : Cobordism y y') (c' : Cobordism y' y'') where
  m : c.Marking
  m' : c'.Marking
  κ : y'.manifold × unitInterval → c.data.2.manifold
  hκ : m.IsFaceCollar κ
  κ' : y'.manifold × unitInterval → c'.data.2.manifold
  hκ' : m'.reverse.IsFaceCollar κ'

namespace GlueData

variable {y y' y'' : StructureRep k n} {c : Cobordism y y'} {c' : Cobordism y' y''}
  (D : GlueData c c')

abbrev Left := c.data.2.manifold

abbrev Right := c'.data.2.manifold

def u : y'.manifold → Left (c := c) := D.m.upper

def l : y'.manifold → Right (c' := c') := D.m'.lower

theorem u_injective : Injective D.u := D.m.isSmoothEmbedding_upper.isEmbedding.injective

theorem l_injective : Injective D.l := D.m'.isSmoothEmbedding_lower.isEmbedding.injective

theorem continuous_u : Continuous D.u := D.m.isSmoothEmbedding_upper.isEmbedding.continuous

theorem continuous_l : Continuous D.l := D.m'.isSmoothEmbedding_lower.isEmbedding.continuous

def Rel (p : c.data.2.manifold) (p' : c'.data.2.manifold) : Prop := ∃ q, p = D.u q ∧ p' = D.l q

theorem matching : IsPartialMatching D.Rel where
  right_unique := by
    rintro a b b' ⟨q, ha, hb⟩ ⟨q', ha', hb'⟩
    obtain rfl := D.u_injective (ha.symm.trans ha')
    rw [hb, hb']
  left_unique := by
    rintro a a' b ⟨q, ha, hb⟩ ⟨q', ha', hb'⟩
    obtain rfl := D.l_injective (hb.symm.trans hb')
    rw [ha, ha']

abbrev Space : Type := Glued D.matching

def inl : c.data.2.manifold → D.Space := glueInl D.matching

def inr : c'.data.2.manifold → D.Space := glueInr D.matching

theorem inl_injective : Injective D.inl := glueInl_injective _

theorem inr_injective : Injective D.inr := glueInr_injective _

theorem continuous_inl : Continuous D.inl := continuous_glueInl _

theorem continuous_inr : Continuous D.inr := continuous_glueInr _

theorem inl_eq_inr {w : c.data.2.manifold} {w' : c'.data.2.manifold} :
    D.inl w = D.inr w' ↔ ∃ q, w = D.u q ∧ w' = D.l q := glueInl_eq_glueInr _

theorem inl_u (q : y'.manifold) : D.inl (D.u q) = D.inr (D.l q) :=
  D.inl_eq_inr.2 ⟨q, rfl, rfl⟩

theorem inl_or_inr (x : D.Space) : (∃ w, D.inl w = x) ∨ ∃ w', D.inr w' = x := by
  have h : x ∈ range (glueInl D.matching) ∪ range (glueInr D.matching) :=
    range_glueInl_union_range_glueInr D.matching ▸ mem_univ x
  exact h

theorem isOpen_iff {S : Set D.Space} : IsOpen S ↔ IsOpen (D.inl ⁻¹' S) ∧ IsOpen (D.inr ⁻¹' S) :=
  isOpen_coinduced.trans isOpen_sum_iff

theorem isClosed_iff {S : Set D.Space} :
    IsClosed S ↔ IsClosed (D.inl ⁻¹' S) ∧ IsClosed (D.inr ⁻¹' S) := by
  rw [← isOpen_compl_iff, D.isOpen_iff, preimage_compl, preimage_compl, isOpen_compl_iff,
    isOpen_compl_iff]

theorem isClosedMap_inl : IsClosedMap D.inl := fun S hS => by
  refine D.isClosed_iff.2 ⟨by rwa [D.inl_injective.preimage_image], ?_⟩
  have e : D.inr ⁻¹' (D.inl '' S) = D.l '' (D.u ⁻¹' S) := by
    ext w'
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨q, rfl, rfl⟩ := D.inl_eq_inr.1 h
      exact ⟨q, hw, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hq, D.inl_u q⟩
  rw [e]
  exact (((hS.preimage D.continuous_u).isCompact).image D.continuous_l).isClosed

theorem isClosedMap_inr : IsClosedMap D.inr := fun S hS => by
  refine D.isClosed_iff.2 ⟨?_, by rwa [D.inr_injective.preimage_image]⟩
  have e : D.inl ⁻¹' (D.inr '' S) = D.u '' (D.l ⁻¹' S) := by
    ext w
    constructor
    · rintro ⟨w', hw, h⟩
      obtain ⟨q, rfl, rfl⟩ := D.inl_eq_inr.1 h.symm
      exact ⟨q, hw, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hq, (D.inl_u q).symm⟩
  rw [e]
  exact (((hS.preimage D.continuous_l).isCompact).image D.continuous_u).isClosed

instance : CompactSpace D.Space := by
  refine ⟨?_⟩
  have h : (univ : Set D.Space) = range D.inl ∪ range D.inr :=
    (range_glueInl_union_range_glueInr D.matching).symm
  rw [h]
  exact (isCompact_range D.continuous_inl).union (isCompact_range D.continuous_inr)

def pre (x : D.Space) : Set (c.data.2.manifold ⊕ c'.data.2.manifold) :=
  Sum.elim D.inl D.inr ⁻¹' {x}

instance : T2Space D.Space := by
  refine ⟨fun x y hxy => ?_⟩
  set q : c.data.2.manifold ⊕ c'.data.2.manifold → D.Space := Sum.elim D.inl D.inr with hq
  have hcont : Continuous q := D.continuous_inl.sumElim D.continuous_inr
  have hclosed : IsClosedMap q := by
    intro S hS
    have e : q '' S = D.inl '' (Sum.inl ⁻¹' S) ∪ D.inr '' (Sum.inr ⁻¹' S) := by
      ext z
      constructor
      · rintro ⟨w | w, hw, rfl⟩
        exacts [Or.inl ⟨w, hw, rfl⟩, Or.inr ⟨w, hw, rfl⟩]
      · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        exacts [⟨Sum.inl w, hw, rfl⟩, ⟨Sum.inr w, hw, rfl⟩]
    rw [e]
    exact (D.isClosedMap_inl _ (hS.preimage _root_.continuous_inl)).union
      (D.isClosedMap_inr _ (hS.preimage _root_.continuous_inr))
  have hsurj : Surjective q := fun z => by
    rcases D.inl_or_inr z with ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [⟨Sum.inl w, rfl⟩, ⟨Sum.inr w, rfl⟩]
  have hpt : ∀ z : D.Space, IsClosed (q ⁻¹' {z}) := fun z => by
    obtain ⟨w, rfl⟩ := hsurj z
    have := hclosed _ (isClosed_singleton (x := w))
    rw [image_singleton] at this
    exact this.preimage hcont
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := normal_separation (hpt x) (hpt y)
    (disjoint_left.2 fun w hwx hwy => hxy (hwx.symm.trans hwy))
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hclosed _ hU.isClosed_compl).isOpen_compl,
    (hclosed _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨w, hw, e⟩
    exact hw (hxU e)
  · rintro ⟨w, hw, e⟩
    exact hw (hyV e)
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨w, rfl⟩ := hsurj z
    have h1 : w ∈ U := not_not.1 fun c => hz ⟨w, c, rfl⟩
    have h2 : w ∈ V := not_not.1 fun c => hz' ⟨w, c, rfl⟩
    exact disjoint_left.1 hUV h1 h2

end GlueData

end Novikov.WallSurgery.Tori
