module

public import Novikov.WallSurgery.Tori.CobordismOfEquivDepth
public import Novikov.WallSurgery.Tori.CobordismAtlas
public import Novikov.WallSurgery.Realization.Rounding
public import Novikov.SmoothStructure.Concordance.BoundaryProduct

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold closedModel)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal
  (ProjectionBundle StableFraming appendStab liftTo contMDiffAt_liftTo ModelEmbedding Recharted
    toRecharted ofRecharted injective_mfderiv_of_eventually contMDiffAt_interval)

variable {k n : ℕ} (y : StructureRep k n)

theorem continuous_faceSphere {Y : Type*} [TopologicalSpace Y] {v : Y → HandleSphere k}
    {σ : Y → ℝ} (hv : Continuous v) (hσ : Continuous σ) :
    Continuous fun w => faceSphere (v w) (σ w) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
  refine Continuous.finSnoc (A := fun _ => ℝ) (continuous_pi fun i => ?_)
    (Real.continuous_sin.comp ((continuous_const.mul hσ).div_const 4))
  exact (Real.continuous_cos.comp ((continuous_const.mul hσ).div_const 4)).mul
    ((PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp hv))

def faceWindow (k : ℕ) {n : ℕ} (c : Fin n → ℝ) : Opens (BandDomain k n) :=
  ⟨⋂ i, {a | |a.1.2.1 i - c i| < 1 / 2}, isOpen_iInter_of_finite fun i =>
    isOpen_lt (((continuous_apply i).comp (continuous_fst.comp
      (continuous_snd.comp continuous_subtype_val))).sub continuous_const).abs continuous_const⟩

theorem sig_sq_add_lt (a : BandDomain k n) : sig a ^ 2 + dep a / 16 < 5 / 16 := by
  have h1 := abs_lt.1 (abs_sig a)
  have h2 : sig a ^ 2 < (1 / 2) ^ 2 := sq_lt_sq' h1.1 h1.2
  have h3 := dep_lt a
  linarith

theorem sig_sq_add_nonneg (a : BandDomain k n) : 0 ≤ sig a ^ 2 + dep a / 16 :=
  add_nonneg (sq_nonneg _) (div_nonneg (dep_nonneg a) (by norm_num))

def faceArg (a : BandDomain k n) : collarDomain k n ⊤ :=
  ⟨(dirn a, a.1.2.1, ⟨sig a ^ 2 + dep a / 16, sig_sq_add_nonneg a,
    (sig_sq_add_lt a).le.trans (by norm_num)⟩), trivial,
    (sig_sq_add_lt a).trans (by norm_num)⟩

theorem contMDiffAt_dirnSphere (a : BandDomain k n) :
    ContMDiffAt (collarModel (k + 1) n) (𝓡 (k - 1)) ∞ (dirn (k := k) (n := n)) a := by
  cases k with
  | zero => exact isEmptyElim (dirn a)
  | succ p =>
    classical
    set z : BandDomain (p + 1) n → EuclideanSpace ℝ (Fin (p + 1)) := fun b =>
      (dirn b : EuclideanSpace ℝ (Fin (p + 1))) with hz
    have hz0 : ∀ b, z b ≠ 0 := fun b => by
      rw [← norm_ne_zero_iff, hz, norm_dirn]
      exact one_ne_zero
    let Ω : Opens (EuclideanSpace ℝ (Fin (p + 1))) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
    let y0 : Ω := ⟨z a, hz0 a⟩
    refine ((contMDiff_normalizeSphere (k := p)).contMDiffAt.comp a
      (contMDiffAt_liftTo Ω y0 (contMDiffAt_dirn a) (hz0 a))).congr_of_eventuallyEq
      (Eventually.of_forall fun b => ?_)
    have e : (liftTo Ω y0 z b : EuclideanSpace ℝ (Fin (p + 1))) = z b := by
      rw [liftTo, dite_eq_left (show z b ∈ Ω from hz0 b)]
    refine Subtype.ext ?_
    change z b = ‖(liftTo Ω y0 z b : EuclideanSpace ℝ (Fin (p + 1)))‖⁻¹ •
      (liftTo Ω y0 z b : EuclideanSpace ℝ (Fin (p + 1)))
    rw [e, show ‖z b‖ = 1 from norm_dirn b, inv_one, one_smul]

theorem contMDiffAt_sigSq (a : BandDomain k n) :
    ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ) ∞ (fun b : BandDomain k n => sig b ^ 2 + dep b / 16)
      a := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 / 16) :=
    (contDiff_fst.pow 2).add (contDiff_snd.div_const 16)
  exact h.contMDiff.contMDiffAt.comp a
    ((contMDiffAt_sig a).prodMk_space contMDiff_dep.contMDiffAt)

theorem contMDiff_faceArg :
    ContMDiff (collarModel (k + 1) n) (collarModel k n) ∞ (faceArg (k := k) (n := n)) := by
  intro a
  refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
  have h : ContMDiffAt (collarModel (k + 1) n) (𝓡∂ 1) ∞ (fun b => (faceArg b).1.2.2) a :=
    contMDiffAt_interval (contMDiffAt_sigSq a)
  exact (contMDiffAt_dirnSphere a).prodMk (contMDiff_bandT.contMDiffAt.prodMk h)

theorem faceDepth_faceArg (a : BandDomain k n) :
    faceDepth y (y.collar.toFun (faceArg a)) = sig a ^ 2 + dep a / 16 :=
  faceDepth_collar y _

def FaceProduct : Type := {p : y.manifold × ℝ // p.2 ^ 2 ≤ faceHeight y p.1}

instance : TopologicalSpace (FaceProduct y) :=
  inferInstanceAs (TopologicalSpace {p : y.manifold × ℝ // p.2 ^ 2 ≤ faceHeight y p.1})

instance : T2Space (FaceProduct y) :=
  inferInstanceAs (T2Space {p : y.manifold × ℝ // p.2 ^ 2 ≤ faceHeight y p.1})

instance : SecondCountableTopology (FaceProduct y) :=
  (Topology.IsEmbedding.subtypeVal (p := fun p : y.manifold × ℝ =>
    p.2 ^ 2 ≤ faceHeight y p.1)).secondCountableTopology

instance : CompactSpace (FaceProduct y) := by
  refine isCompact_iff_compactSpace.1 ?_
  refine IsCompact.of_isClosed_subset (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ))
    (b := 1))) (isClosed_le (continuous_snd.pow 2)
      ((continuous_faceHeight y).comp continuous_fst)) fun p hp => ⟨mem_univ _, ?_⟩
  have h : p.2 ^ 2 ≤ 1 := le_trans hp (faceHeight_le_one y p.1)
  exact ⟨by nlinarith, by nlinarith⟩

def FaceProduct.val (p : FaceProduct y) : y.manifold × ℝ := Subtype.val p

theorem FaceProduct.continuous_val : Continuous (FaceProduct.val y) :=
  continuous_subtype_val

theorem FaceProduct.injective_val : Injective (FaceProduct.val y) := Subtype.val_injective

theorem FaceProduct.sq_le (p : FaceProduct y) :
    (p.val y).2 ^ 2 ≤ faceHeight y (p.val y).1 := Subtype.prop p

def faceEmbed (a : BandDomain k n) : FaceProduct y :=
  ⟨(y.collar.toFun (faceArg a), sig a), by
    change sig a ^ 2 ≤ faceWeight (faceDepth y (y.collar.toFun (faceArg a)))
    rw [faceDepth_faceArg]
    refine le_trans (le_add_of_nonneg_right (div_nonneg (dep_nonneg a) (by norm_num)))
      (le_faceWeight ((sig_sq_add_lt a).le.trans (by norm_num)))⟩

theorem faceHeight_faceArg (a : BandDomain k n) :
    faceHeight y (y.collar.toFun (faceArg a)) = sig a ^ 2 + dep a / 16 := by
  rw [faceHeight, faceDepth_faceArg,
    faceWeight_of_le ((sig_sq_add_lt a).le.trans (by norm_num))]

theorem continuous_faceEmbed : Continuous (faceEmbed y) :=
  Continuous.subtype_mk ((y.collar.isLocalDiffeomorph.contMDiff.continuous.comp
    contMDiff_faceArg.continuous).prodMk GlueData.continuous_sig) _

theorem faceArg_bandPoint (v : HandleSphere k) (t : Fin n → ℝ) (σ s : ℝ) (hσ : |σ| < 1 / 2)
    (hs : 0 ≤ s) (hs1 : s < 1) (b : collarDomain k n ⊤) (hv : b.1.1 = v) (ht : b.1.2.1 = t)
    (hd : (b.1.2.2 : ℝ) = σ ^ 2 + s / 16) :
    faceArg (bandPoint v t σ s hσ hs hs1) = b := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (Subtype.ext ?_)))
  · exact (dirn_bandPoint v t σ s hσ hs hs1).trans hv.symm
  · exact ht.symm
  · change sig (bandPoint v t σ s hσ hs hs1) ^ 2 + dep (bandPoint v t σ s hσ hs hs1) / 16 =
      b.1.2.2
    rw [sig_bandPoint, hd]
    rfl

theorem faceEmbed_bandPoint (b : collarDomain k n ⊤) {τ : ℝ} (hτ : |τ| < 1 / 2)
    (h1 : τ ^ 2 ≤ b.1.2.2) (h2 : (b.1.2.2 : ℝ) < τ ^ 2 + 1 / 16) :
    (faceEmbed y (bandPoint b.1.1 b.1.2.1 τ (16 * (b.1.2.2 - τ ^ 2)) hτ (by linarith)
      (by linarith))).val y = (y.collar.toFun b, τ) := by
  refine Prod.ext (congrArg y.collar.toFun (faceArg_bandPoint _ _ _ _ _ _ _ b rfl rfl
    (by ring))) ?_
  exact sig_bandPoint _ _ _ _ _ _ _

theorem isOpenMap_faceEmbed : IsOpenMap (faceEmbed y) := by
  intro O hO
  set ψ : collarDomain k n ⊤ × ℝ → HandleSphere (k + 1) × (Fin n → ℝ) × unitInterval :=
    fun q => (faceSphere q.1.1.1 q.2, q.1.1.2.1,
      projIcc 0 1 zero_le_one (16 * ((q.1.1.2.2 : ℝ) - q.2 ^ 2))) with hψ
  have hb : Continuous fun q : collarDomain k n ⊤ × ℝ => (q.1.1.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst)))
  have hψc : Continuous ψ :=
    (continuous_faceSphere (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
      continuous_snd).prodMk ((continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst))).prodMk (continuous_projIcc.comp
          (continuous_const.mul (hb.sub (continuous_snd.pow 2)))))
  set T : Set (collarDomain k n ⊤ × ℝ) :=
    {q | |q.2| < 1 / 2} ∩ {q | (q.1.1.2.2 : ℝ) - q.2 ^ 2 < 1 / 16} ∩ ψ ⁻¹' (Subtype.val '' O)
    with hT
  have hTo : IsOpen T :=
    ((isOpen_lt continuous_snd.abs continuous_const).inter
      (isOpen_lt (hb.sub (continuous_snd.pow 2)) continuous_const)).inter
        (((collarDomain (k + 1) n (equatorBand k)).isOpen.isOpenMap_subtype_val O hO).preimage
          hψc)
  have hΨ : IsOpenMap (Prod.map y.collar.toFun (id : ℝ → ℝ)) :=
    y.collar.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id
  have e : faceEmbed y '' O =
      FaceProduct.val y ⁻¹' (Prod.map y.collar.toFun (id : ℝ → ℝ) '' T) := by
    ext p
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨(faceArg a, sig a), ⟨⟨abs_sig a, ?_⟩, a, ha, ?_⟩, rfl⟩
      · change sig a ^ 2 + dep a / 16 - sig a ^ 2 < 1 / 16
        have := dep_lt a
        linarith
      · have h1 : faceSphere (dirn a) (sig a) = a.1.1 :=
          congrArg (fun b : BandDomain k n => b.1.1) (bandPoint_eta a)
        have h2 : 16 * (sig a ^ 2 + dep a / 16 - sig a ^ 2) = dep a := by ring
        refine Prod.ext h1.symm (Prod.ext rfl ?_)
        change a.1.2.2 = projIcc 0 1 zero_le_one (16 * (sig a ^ 2 + dep a / 16 - sig a ^ 2))
        rw [h2]
        exact (projIcc_val zero_le_one a.1.2.2).symm
    · rintro ⟨⟨b, τ⟩, ⟨⟨hτ, h2⟩, a, ha, hψa⟩, hp⟩
      change |τ| < 1 / 2 at hτ
      change (b.1.2.2 : ℝ) - τ ^ 2 < 1 / 16 at h2
      have hp1 : (p.val y).1 = y.collar.toFun b := (congrArg Prod.fst hp).symm
      have hp2 : (p.val y).2 = τ := (congrArg Prod.snd hp).symm
      have hb5 : (b.1.2.2 : ℝ) ≤ 1 / 2 := by
        have h3 := abs_lt.1 hτ
        have h4 : τ ^ 2 < (1 / 2) ^ 2 := sq_lt_sq' h3.1 h3.2
        linarith
      have h1 : τ ^ 2 ≤ b.1.2.2 := by
        have h := p.sq_le y
        rwa [hp1, hp2, faceHeight, faceDepth_collar, faceWeight_of_le hb5] at h
      set a' := bandPoint b.1.1 b.1.2.1 τ (16 * (b.1.2.2 - τ ^ 2)) hτ (by linarith)
        (by linarith) with ha'
      have haa : a = a' := by
        refine Subtype.ext (hψa.trans (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))))
        change ((projIcc (0 : ℝ) 1 zero_le_one (16 * ((b.1.2.2 : ℝ) - τ ^ 2)) : unitInterval) :
          ℝ) = 16 * (b.1.2.2 - τ ^ 2)
        rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
      refine ⟨a, ha, FaceProduct.injective_val y ?_⟩
      rw [haa, ha', faceEmbed_bandPoint y b hτ h1 (by linarith)]
      exact Prod.ext hp1.symm hp2.symm
  rw [e]
  exact (hΨ T hTo).preimage (FaceProduct.continuous_val y)

theorem isOpenEmbedding_faceEmbed (c : Fin n → ℝ) :
    IsOpenEmbedding fun a : faceWindow k c => faceEmbed y a.1 := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((continuous_faceEmbed y).comp continuous_subtype_val) (fun a b h => ?_)
    ((isOpenMap_faceEmbed y).comp (faceWindow k c).isOpen.isOpenMap_subtype_val)
  have h1 : y.collar.toFun (faceArg a.1) = y.collar.toFun (faceArg b.1) :=
    congrArg (fun p => (p.val y).1) h
  have h2 : sig a.1 = sig b.1 := congrArg (fun p => (p.val y).2) h
  obtain ⟨h3, h4, h5⟩ := (y.collar.eq_iff _ _).1 h1
  have h6 : dep a.1 = dep b.1 := by
    have h := congrArg (fun q : unitInterval => (q : ℝ)) h5
    change sig a.1 ^ 2 + dep a.1 / 16 = sig b.1 ^ 2 + dep b.1 / 16 at h
    rw [h2] at h
    linarith
  have h7 : a.1.1.2.1 = b.1.1.2.1 := by
    funext i
    have ha := abs_lt.1 (show |a.1.1.2.1 i - c i| < 1 / 2 from mem_iInter.1 a.2 i)
    have hb := abs_lt.1 (show |b.1.1.2.1 i - c i| < 1 / 2 from mem_iInter.1 b.2 i)
    have h8 : ((a.1.1.2.1 i : ℝ) : AddCircle (1 : ℝ)) = (b.1.1.2.1 i : AddCircle (1 : ℝ)) :=
      congrFun h4 i
    have h12 : ((a.1.1.2.1 i - b.1.1.2.1 i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, h8, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h12
    rw [zsmul_eq_mul, mul_one] at hm
    have h9 : |(m : ℝ)| < 1 := by
      rw [hm, abs_lt]
      exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    have h10 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h9)
    rw [h10, Int.cast_zero] at hm
    linarith
  refine Subtype.ext ?_
  rw [← bandPoint_eta a.1, ← bandPoint_eta b.1]
  have h11 : dirn a.1 = dirn b.1 := h3
  exact Subtype.ext (Prod.ext (congrArg₂ faceSphere h11 h2)
    (Prod.ext h7 (Subtype.ext h6)))

abbrev FaceInterior : Type :=
  ManifoldInterior (manifoldModel (k + n)) y.manifold × unitInterval

theorem faceHeight_pos_of_interior (x : ManifoldInterior (manifoldModel (k + n)) y.manifold) :
    0 < faceHeight y x.val := by
  refine lt_of_le_of_ne (faceHeight_nonneg y _) fun h => ?_
  have h1 : (manifoldModel (k + n)).IsBoundaryPoint x.val :=
    (faceHeight_eq_zero_iff y x.val).1 h.symm
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 h1 x.val_mem

theorem mem_interior_of_faceHeight_pos {x : y.manifold} (h : 0 < faceHeight y x) :
    x ∈ (manifoldModel (k + n)).interior y.manifold := by
  by_contra h1
  have h2 : (manifoldModel (k + n)).IsBoundaryPoint x :=
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 h1
  exact h.ne' ((faceHeight_eq_zero_iff y x).2 h2)

def interiorEmbed (p : FaceInterior y) : FaceProduct y :=
  ⟨(p.1.val, (2 * (p.2 : ℝ) - 1) * Real.sqrt (faceHeight y p.1.val)), by
    change ((2 * (p.2 : ℝ) - 1) * Real.sqrt (faceHeight y p.1.val)) ^ 2 ≤ faceHeight y p.1.val
    rw [mul_pow, Real.sq_sqrt (faceHeight_nonneg y _)]
    refine mul_le_of_le_one_left (faceHeight_nonneg y _) ?_
    nlinarith [p.2.2.1, p.2.2.2]⟩

theorem continuous_interiorEmbed : Continuous (interiorEmbed y) := by
  have h : Continuous fun p : FaceInterior y => p.1.val :=
    ManifoldInterior.continuous_val.comp continuous_fst
  exact Continuous.subtype_mk (h.prodMk (((continuous_const.mul
    (continuous_subtype_val.comp continuous_snd)).sub continuous_const).mul
      (Real.continuous_sqrt.comp ((continuous_faceHeight y).comp h)))) _

theorem unit_of_sq_le {τ h : ℝ} (hh : 0 < h) (hτ : τ ^ 2 ≤ h) :
    (τ / Real.sqrt h + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have h1 : |τ| ≤ Real.sqrt h := Real.abs_le_sqrt hτ
  have h2 : |τ / Real.sqrt h| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]
    exact h1
  have h3 := abs_le.1 h2
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

theorem interiorEmbed_of (p : FaceProduct y) (h : 0 < faceHeight y (p.val y).1) :
    interiorEmbed y (ManifoldInterior.mk (p.val y).1 (mem_interior_of_faceHeight_pos y h),
      projIcc 0 1 zero_le_one (((p.val y).2 / Real.sqrt (faceHeight y (p.val y).1) + 1) / 2)) =
      p := by
  refine FaceProduct.injective_val y (Prod.ext rfl ?_)
  change (2 * ((projIcc (0 : ℝ) 1 zero_le_one
    (((p.val y).2 / Real.sqrt (faceHeight y (p.val y).1) + 1) / 2) : unitInterval) : ℝ) - 1) *
      Real.sqrt (faceHeight y (p.val y).1) = (p.val y).2
  rw [projIcc_of_mem zero_le_one (unit_of_sq_le h (p.sq_le y))]
  have hs : Real.sqrt (faceHeight y (p.val y).1) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  change (2 * (((p.val y).2 / Real.sqrt (faceHeight y (p.val y).1) + 1) / 2) - 1) *
    Real.sqrt (faceHeight y (p.val y).1) = (p.val y).2
  field_simp
  ring

theorem injective_interiorEmbed : Injective (interiorEmbed y) := by
  intro p q h
  have h1 : p.1.val = q.1.val := congrArg (fun z => (z.val y).1) h
  have h2 : (2 * (p.2 : ℝ) - 1) * Real.sqrt (faceHeight y p.1.val) =
      (2 * (q.2 : ℝ) - 1) * Real.sqrt (faceHeight y q.1.val) := congrArg (fun z => (z.val y).2) h
  rw [h1] at h2
  have h3 := mul_right_cancel₀ (Real.sqrt_pos.2 (faceHeight_pos_of_interior y q.1)).ne' h2
  exact Prod.ext (ManifoldInterior.val_injective h1) (Subtype.ext (by linarith))

theorem isOpenEmbedding_interiorEmbed : IsOpenEmbedding (interiorEmbed y) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_interiorEmbed y)
    (injective_interiorEmbed y) fun O hO => ?_
  set A : Set (FaceProduct y) := {p | 0 < faceHeight y (p.val y).1} with hA
  have hAo : IsOpen A := isOpen_lt continuous_const
    ((continuous_faceHeight y).comp (continuous_fst.comp (FaceProduct.continuous_val y)))
  have hmem : ∀ p : A, (p.1.val y).1 ∈ (manifoldModel (k + n)).interior y.manifold :=
    fun p => mem_interior_of_faceHeight_pos y p.2
  set g : A → FaceInterior y := fun p => (ManifoldInterior.mk (p.1.val y).1 (hmem p),
    projIcc 0 1 zero_le_one
      (((p.1.val y).2 / Real.sqrt (faceHeight y (p.1.val y).1) + 1) / 2)) with hg
  have hv : Continuous fun p : A => p.1.val y :=
    (FaceProduct.continuous_val y).comp continuous_subtype_val
  have hgc : Continuous g := by
    refine Continuous.prodMk ?_ (continuous_projIcc.comp ?_)
    · exact ManifoldInterior.isOpenEmbedding_val.isInducing.continuous_iff.2
        (continuous_fst.comp hv)
    · refine (((continuous_snd.comp hv).div (Real.continuous_sqrt.comp
      ((continuous_faceHeight y).comp (continuous_fst.comp hv))) fun p => ?_).add
        continuous_const).div_const 2
      exact (Real.sqrt_pos.2 p.2).ne'
  have e : interiorEmbed y '' O = Subtype.val '' (g ⁻¹' O) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have h : 0 < faceHeight y q.1.val := faceHeight_pos_of_interior y q.1
      refine ⟨⟨interiorEmbed y q, h⟩, ?_, rfl⟩
      have h1 : g ⟨interiorEmbed y q, h⟩ = q :=
        injective_interiorEmbed y (interiorEmbed_of y (interiorEmbed y q) h)
      rwa [mem_preimage, h1]
    · rintro ⟨p, hp, rfl⟩
      exact ⟨g p, hp, interiorEmbed_of y p.1 p.2⟩
  rw [e]
  exact hAo.isOpenMap_subtype_val _ (hO.preimage hgc)

def bandClamp (a₀ : BandDomain k n) (v : HandleSphere k) (t : Fin n → ℝ) (σ s : ℝ) :
    BandDomain k n :=
  if h : |σ| < 1 / 2 ∧ 0 ≤ s ∧ s < 1 then bandPoint v t σ s h.1 h.2.1 h.2.2 else a₀

theorem bandClamp_of (a₀ : BandDomain k n) (v : HandleSphere k) (t : Fin n → ℝ) {σ s : ℝ}
    (hσ : |σ| < 1 / 2) (hs : 0 ≤ s) (hs1 : s < 1) :
    bandClamp a₀ v t σ s = bandPoint v t σ s hσ hs hs1 :=
  dite_eq_left ⟨hσ, hs, hs1⟩

theorem contMDiffAt_bandClamp {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (a₀ : BandDomain k n) {v : M → HandleSphere k} {t : M → Fin n → ℝ} {σ s : M → ℝ} {x : M}
    (hv : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      (fun w => (v w : EuclideanSpace ℝ (Fin k))) x)
    (ht : ContMDiffAt J 𝓘(ℝ, Fin n → ℝ) ∞ t x) (hσ : ContMDiffAt J 𝓘(ℝ) ∞ σ x)
    (hs : ContMDiffAt J 𝓘(ℝ) ∞ s x)
    (h : ∀ᶠ w in 𝓝 x, |σ w| < 1 / 2 ∧ 0 ≤ s w ∧ s w < 1) :
    ContMDiffAt J (collarModel (k + 1) n) ∞
      (fun w => bandClamp a₀ (v w) (t w) (σ w) (s w)) x := by
  refine contMDiffAt_bandCoord hv ht hσ hs ?_
  filter_upwards [h] with w hw
  rw [bandClamp_of a₀ _ _ hw.1 hw.2.1 hw.2.2]
  refine ⟨?_, rfl⟩
  rw [collarPoint_fst, dirn_bandPoint, sig_bandPoint]
  rfl

theorem faceEmbed_eq_of_shift {a b : BandDomain k n} (hu : a.1.1 = b.1.1)
    (ht : torusMk a.1.2.1 = torusMk b.1.2.1) (hs : a.1.2.2 = b.1.2.2) :
    faceEmbed y a = faceEmbed y b := by
  have h1 : dirn a = dirn b := by
    unfold dirn
    exact Subtype.ext (congrArg (fun u : HandleSphere (k + 1) =>
      merDir (u : EuclideanSpace ℝ (Fin (k + 1)))) hu)
  have h2 : sig a = sig b := by
    unfold sig
    rw [hu]
  have h3 : dep a = dep b := by
    unfold dep
    rw [hs]
  refine FaceProduct.injective_val y (Prod.ext ((y.collar.eq_iff _ _).2
    ⟨h1, ht, Subtype.ext ?_⟩) h2)
  change sig a ^ 2 + dep a / 16 = sig b ^ 2 + dep b / 16
  rw [h2, h3]

def bandShift (m : Fin n → ℝ) (a : BandDomain k n) : BandDomain k n :=
  ⟨(a.1.1, a.1.2.1 + m, a.1.2.2), a.2⟩

theorem contMDiff_bandShift (m : Fin n → ℝ) :
    ContMDiff (collarModel (k + 1) n) (collarModel (k + 1) n) ∞ (bandShift (k := k) m) := by
  intro a
  refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
  have h0 : ContMDiff (collarModel (k + 1) n) (collarModel (k + 1) n) ∞
      (Subtype.val : BandDomain k n → _) := contMDiff_subtype_val
  have h1 : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun b : BandDomain k n => b.1.2.1 + m) := contMDiff_bandT.add contMDiff_const
  exact (contMDiff_fst.comp h0).contMDiffAt.prodMk (h1.contMDiffAt.prodMk
    ((contMDiff_snd.comp (contMDiff_snd.comp h0)).contMDiffAt))

theorem exists_transition_band (c c' : Fin n → ℝ) (x : faceWindow k c) (x' : faceWindow k c')
    (h : faceEmbed y x.1 = faceEmbed y x'.1) :
    ∃ g : faceWindow k c → faceWindow k c',
      ContMDiffAt (collarModel (k + 1) n) (collarModel (k + 1) n) ∞ g x ∧
        ∀ᶠ w in 𝓝 x, faceEmbed y (g w).1 = faceEmbed y w.1 := by
  have h1 : y.collar.toFun (faceArg x.1) = y.collar.toFun (faceArg x'.1) :=
    congrArg (fun p => (p.val y).1) h
  have h2 : sig x.1 = sig x'.1 := congrArg (fun p => (p.val y).2) h
  obtain ⟨h3, h4, h5⟩ := (y.collar.eq_iff _ _).1 h1
  have h6 : dep x.1 = dep x'.1 := by
    have h := congrArg (fun q : unitInterval => (q : ℝ)) h5
    change sig x.1 ^ 2 + dep x.1 / 16 = sig x'.1 ^ 2 + dep x'.1 / 16 at h
    rw [h2] at h
    linarith
  set m : Fin n → ℝ := x'.1.1.2.1 - x.1.1.2.1 with hm
  have hmt : ∀ t : Fin n → ℝ, torusMk (t + m) = torusMk t := by
    intro t
    funext i
    have h8 : ((x.1.1.2.1 i : ℝ) : AddCircle (1 : ℝ)) = (x'.1.1.2.1 i : AddCircle (1 : ℝ)) :=
      congrFun h4 i
    change ((t i + (x'.1.1.2.1 i - x.1.1.2.1 i) : ℝ) : AddCircle (1 : ℝ)) =
      (t i : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add, AddCircle.coe_sub, h8, sub_self, add_zero]
  have hx : bandShift m x.1 ∈ faceWindow k c' := by
    have e : (bandShift m x.1).1.2.1 = x'.1.1.2.1 := add_sub_cancel _ _
    refine mem_iInter.2 fun i => ?_
    change |(bandShift m x.1).1.2.1 i - c' i| < 1 / 2
    rw [e]
    exact mem_iInter.1 x'.2 i
  classical
  set f : faceWindow k c → BandDomain k n := fun w => bandShift m w.1 with hf
  have hfs : ContMDiffAt (collarModel (k + 1) n) (collarModel (k + 1) n) ∞ f x :=
    ((contMDiff_bandShift m).comp contMDiff_subtype_val).contMDiffAt
  refine ⟨liftTo (faceWindow k c') x' f, contMDiffAt_liftTo _ _ hfs hx, ?_⟩
  filter_upwards [hfs.continuousAt.preimage_mem_nhds ((faceWindow k c').isOpen.mem_nhds hx)]
    with w hw
  have e : (liftTo (faceWindow k c') x' f w).1 = f w := by
    rw [liftTo, dite_eq_left (show f w ∈ faceWindow k c' from hw)]
  rw [e]
  exact faceEmbed_eq_of_shift y rfl (hmt _) rfl

theorem exists_transition_interior_band (c : Fin n → ℝ) (x : FaceInterior y)
    (a : faceWindow k c) (h : interiorEmbed y x = faceEmbed y a.1) :
    ∃ g : FaceInterior y → faceWindow k c,
      ContMDiffAt ((closedModel (k + n)).prod (𝓡∂ 1)) (collarModel (k + 1) n) ∞ g x ∧
        ∀ᶠ w in 𝓝 x, faceEmbed y (g w).1 = interiorEmbed y w := by
  have h1 : x.1.val = y.collar.toFun (faceArg a.1) := congrArg (fun p => (p.val y).1) h
  have h2 : (2 * (x.2 : ℝ) - 1) * Real.sqrt (faceHeight y x.1.val) = sig a.1 :=
    congrArg (fun p => (p.val y).2) h
  set b := faceArg a.1 with hb
  have hl := y.collar.isLocalDiffeomorph b
  set inv := hl.localInverse with hinv
  set z : FaceInterior y → y.manifold := fun w => w.1.val with hz
  have hzs : ContMDiffAt ((closedModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + n)) ∞ z x :=
    (ManifoldInterior.contMDiff_val.comp contMDiff_fst).contMDiffAt
  have hzx : z x = y.collar.toFun b := h1
  have hbx : inv (z x) = b := by
    rw [hzx]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hws : ContMDiffAt ((closedModel (k + n)).prod (𝓡∂ 1)) (collarModel k n) ∞
      (fun w => inv (z w)) x :=
    (hzx ▸ hl.contMDiffAt_localInverse :).comp x hzs
  set τ : FaceInterior y → ℝ := fun w =>
    (2 * (w.2 : ℝ) - 1) * Real.sqrt (faceHeight y (z w)) with hτ
  set s : FaceInterior y → ℝ := fun w => 16 * (((inv (z w)).1.2.2 : ℝ) - τ w ^ 2) with hs
  have hτs : ContMDiffAt ((closedModel (k + n)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ τ x := by
    have h3 : ContMDiffAt ((closedModel (k + n)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
        (fun w : FaceInterior y => (w.2 : ℝ)) x :=
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt
    have h4 : ContMDiffAt ((closedModel (k + n)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
        (fun w => faceHeight y (z w)) x :=
      (contMDiff_faceHeight y).contMDiffAt.comp x hzs
    have h5 : ContDiff ℝ ∞ (fun q : ℝ => 2 * q - 1) :=
      (contDiff_const.mul contDiff_id).sub contDiff_const
    exact (h5.contMDiff.contMDiffAt.comp x h3).mul
      (((Real.contDiffAt_sqrt (faceHeight_pos_of_interior y x.1).ne').contMDiffAt).comp x h4)
  have hds : ContMDiffAt ((closedModel (k + n)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun w => ((inv (z w)).1.2.2 : ℝ)) x := by
    have h0 : ContMDiff (collarModel k n) 𝓘(ℝ) ∞
        (fun b : collarDomain k n ⊤ => (b.1.2.2 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp
        (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_subtype_val))
    exact h0.contMDiffAt.comp x hws
  have hss : ContMDiffAt ((closedModel (k + n)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ s x := by
    have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 16 * (p.1 - p.2 ^ 2)) :=
      contDiff_const.mul (contDiff_fst.sub (contDiff_snd.pow 2))
    exact h3.contMDiff.contMDiffAt.comp x (hds.prodMk_space hτs)
  have hτx : τ x = sig a.1 := h2
  have hbs : ((inv (z x)).1.2.2 : ℝ) = sig a.1 ^ 2 + dep a.1 / 16 := by
    rw [hbx]
    rfl
  have hsx : s x = dep a.1 := by
    change 16 * (((inv (z x)).1.2.2 : ℝ) - τ x ^ 2) = dep a.1
    rw [hbs, hτx]
    ring
  have hright : ∀ᶠ w in 𝓝 x, y.collar.toFun (inv (z w)) = z w := by
    have h3 := hl.localInverse_eventuallyEq_right
    rw [← hzx] at h3
    exact hzs.continuousAt.eventually h3
  have hsmall : ∀ᶠ w in 𝓝 x, ((inv (z w)).1.2.2 : ℝ) < 1 / 2 := by
    refine hds.continuousAt.eventually (gt_mem_nhds ?_)
    change ((inv (z x)).1.2.2 : ℝ) < 1 / 2
    rw [hbs]
    have := sig_sq_add_lt a.1
    linarith
  have hgood : ∀ᶠ w in 𝓝 x, |τ w| < 1 / 2 ∧ 0 ≤ s w ∧ s w < 1 := by
    have h3 : ∀ᶠ w in 𝓝 x, |τ w| < 1 / 2 :=
      hτs.continuousAt.abs.eventually (gt_mem_nhds (show |τ x| < 1 / 2 by
        rw [hτx]
        exact abs_sig a.1))
    have h4 : ∀ᶠ w in 𝓝 x, s w < 1 :=
      hss.continuousAt.eventually (gt_mem_nhds (show s x < 1 by
        rw [hsx]
        exact dep_lt a.1))
    filter_upwards [h3, h4, hsmall, hright] with w hw1 hw2 hw3 hw4
    refine ⟨hw1, ?_, hw2⟩
    have h5 : τ w ^ 2 ≤ faceHeight y (z w) := (interiorEmbed y w).sq_le y
    have h6 : faceDepth y (z w) = (inv (z w)).1.2.2 := by
      conv_lhs => rw [← hw4]
      exact faceDepth_collar y _
    rw [faceHeight, h6, faceWeight_of_le hw3.le] at h5
    exact mul_nonneg (by norm_num) (sub_nonneg.2 h5)
  set f : FaceInterior y → BandDomain k n := fun w =>
    bandClamp a.1 (inv (z w)).1.1 (inv (z w)).1.2.1 (τ w) (s w) with hf
  have hfs : ContMDiffAt ((closedModel (k + n)).prod (𝓡∂ 1)) (collarModel (k + 1) n) ∞ f x := by
    have h0 : ContMDiff (collarModel k n) (collarModel k n) ∞
        (Subtype.val : collarDomain k n ⊤ → _) := contMDiff_subtype_val
    refine contMDiffAt_bandClamp a.1 ?_ ?_ hτs hss hgood
    · exact ((contMDiff_coe_handleSphere k).comp (contMDiff_fst.comp h0)).contMDiffAt.comp x hws
    · exact (contMDiff_fst.comp (contMDiff_snd.comp h0)).contMDiffAt.comp x hws
  have hfx : f x = a.1 := by
    have h3 := hgood.self_of_nhds
    change bandClamp a.1 (inv (z x)).1.1 (inv (z x)).1.2.1 (τ x) (s x) = a.1
    rw [bandClamp_of a.1 _ _ h3.1 h3.2.1 h3.2.2]
    conv_rhs => rw [← bandPoint_eta a.1]
    have h4 : (inv (z x)).1.1 = dirn a.1 := by
      rw [hbx]
      rfl
    have h5 : (inv (z x)).1.2.1 = a.1.1.2.1 := by
      rw [hbx]
      rfl
    exact Subtype.ext (Prod.ext (congrArg₂ faceSphere h4 hτx)
      (Prod.ext h5 (Subtype.ext hsx)))
  have hfm : f x ∈ faceWindow k c := by
    rw [hfx]
    exact a.2
  classical
  refine ⟨liftTo (faceWindow k c) a f, contMDiffAt_liftTo _ _ hfs hfm, ?_⟩
  filter_upwards [hfs.continuousAt.preimage_mem_nhds ((faceWindow k c).isOpen.mem_nhds hfm),
    hgood, hright, hsmall] with w hw hg hr hsm
  have e : (liftTo (faceWindow k c) a f w).1 = f w := by
    rw [liftTo, dite_eq_left (show f w ∈ faceWindow k c from hw)]
  rw [e]
  have e' : f w = bandPoint (inv (z w)).1.1 (inv (z w)).1.2.1 (τ w) (s w) hg.1 hg.2.1 hg.2.2 :=
    bandClamp_of a.1 _ _ hg.1 hg.2.1 hg.2.2
  rw [e']
  have h3 := faceArg_bandPoint (inv (z w)).1.1 (inv (z w)).1.2.1 (τ w) (s w) hg.1 hg.2.1 hg.2.2
    (inv (z w)) rfl rfl (by rw [hs]; ring)
  refine FaceProduct.injective_val y (Prod.ext ?_ (sig_bandPoint _ _ _ _ _ _ _))
  change y.collar.toFun (faceArg _) = z w
  rw [h3]
  exact hr

open scoped Classical in
def interiorClamp (x₀ : ManifoldInterior (manifoldModel (k + n)) y.manifold) (z : y.manifold) :
    ManifoldInterior (manifoldModel (k + n)) y.manifold :=
  if h : z ∈ (manifoldModel (k + n)).interior y.manifold then ManifoldInterior.mk z h else x₀

theorem interiorClamp_of (x₀ : ManifoldInterior (manifoldModel (k + n)) y.manifold)
    {z : y.manifold} (h : z ∈ (manifoldModel (k + n)).interior y.manifold) :
    interiorClamp y x₀ z = ManifoldInterior.mk z h :=
  dite_eq_left h

theorem exists_transition_band_interior (c : Fin n → ℝ) (a : faceWindow k c)
    (x : FaceInterior y) (h : faceEmbed y a.1 = interiorEmbed y x) :
    ∃ g : faceWindow k c → FaceInterior y,
      ContMDiffAt (collarModel (k + 1) n) ((closedModel (k + n)).prod (𝓡∂ 1)) ∞ g a ∧
        ∀ᶠ w in 𝓝 a, interiorEmbed y (g w) = faceEmbed y w.1 := by
  set z : faceWindow k c → y.manifold := fun w => y.collar.toFun (faceArg w.1) with hz
  have h1 : z a = x.1.val := congrArg (fun p => (p.val y).1) h
  have hzs : ContMDiffAt (collarModel (k + 1) n) (manifoldModel (k + n)) ∞ z a :=
    (y.collar.isLocalDiffeomorph.contMDiff.comp
      (contMDiff_faceArg.comp contMDiff_subtype_val)).contMDiffAt
  set H : faceWindow k c → ℝ := fun w => faceHeight y (z w) with hH
  have hHs : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ) ∞ H a :=
    (contMDiff_faceHeight y).contMDiffAt.comp a hzs
  have hHa : 0 < H a := by
    change 0 < faceHeight y (z a)
    rw [h1]
    exact faceHeight_pos_of_interior y x.1
  have hpos : ∀ᶠ w in 𝓝 a, 0 < H w := hHs.continuousAt.eventually (lt_mem_nhds hHa)
  set q : faceWindow k c → ℝ := fun w => (sig w.1 / Real.sqrt (H w) + 1) / 2 with hq
  have hsig : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ) ∞ (fun w : faceWindow k c => sig w.1)
      a :=
    (contMDiffAt_sig a.1).comp a contMDiff_subtype_val.contMDiffAt
  have hqs : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ) ∞ q a := by
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1 / Real.sqrt p.2 + 1) / 2)
        (sig a.1, H a) :=
      ((contDiffAt_fst.div (ContDiffAt.comp (sig a.1, H a) (g := Real.sqrt) (f := Prod.snd)
        (Real.contDiffAt_sqrt hHa.ne') contDiffAt_snd)
        (Real.sqrt_pos.2 hHa).ne').add contDiffAt_const).div_const 2
    exact h3.contMDiffAt.comp a (hsig.prodMk_space hHs)
  set g : faceWindow k c → FaceInterior y := fun w =>
    (interiorClamp y x.1 (z w), projIcc 0 1 zero_le_one (q w)) with hg
  have hmem : ∀ w : faceWindow k c, 0 < H w →
      z w ∈ (manifoldModel (k + n)).interior y.manifold := fun w hw =>
    mem_interior_of_faceHeight_pos y hw
  have hunit : ∀ w : faceWindow k c, 0 < H w → q w ∈ Icc (0 : ℝ) 1 := fun w hw =>
    unit_of_sq_le hw ((faceEmbed y w.1).sq_le y)
  refine ⟨g, ?_, ?_⟩
  · refine ContMDiffAt.prodMk ?_ (contMDiffAt_interval (hqs.congr_of_eventuallyEq ?_))
    · refine ManifoldInterior.contMDiffAt_iff_val.2 (hzs.congr_of_eventuallyEq ?_)
      filter_upwards [hpos] with w hw
      change (interiorClamp y x.1 (z w)).val = z w
      rw [interiorClamp_of y x.1 (hmem w hw)]
      rfl
    · filter_upwards [hpos] with w hw
      rw [projIcc_of_mem zero_le_one (hunit w hw)]
  · filter_upwards [hpos] with w hw
    have h3 := interiorEmbed_of y (faceEmbed y w.1) hw
    change interiorEmbed y (interiorClamp y x.1 (z w), projIcc 0 1 zero_le_one (q w)) = _
    rw [interiorClamp_of y x.1 (hmem w hw)]
    exact h3

def interiorModel (k n : ℕ) :
    ModelEmbedding ((closedModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) :=
  Novikov.WallSurgery.Realization.modelEmbeddingOfEquiv
    ((Nat.add_right_comm k n 1) ▸ Novikov.Concordance.collarEquiv (k + n))

def bandModel (k n : ℕ) : ModelEmbedding (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) :=
  Novikov.WallSurgery.Realization.modelEmbeddingOfEquiv (collarEquiv (Nat.succ_pos k) n)

def FacePiece (i : Unit ⊕ (Fin n → ℝ)) : Type :=
  Sum.elim (fun _ => Recharted (interiorModel k n) (FaceInterior y))
    (fun c => Recharted (bandModel k n) (faceWindow k c)) i

instance (i : Unit ⊕ (Fin n → ℝ)) : TopologicalSpace (FacePiece y i) := by
  rcases i with u | c
  · exact inferInstanceAs (TopologicalSpace (Recharted (interiorModel k n) (FaceInterior y)))
  · exact inferInstanceAs (TopologicalSpace (Recharted (bandModel k n) (faceWindow k c)))

instance (i : Unit ⊕ (Fin n → ℝ)) :
    ChartedSpace (ManifoldHalfSpace (k + 1 + n)) (FacePiece y i) := by
  rcases i with u | c
  · exact inferInstanceAs (ChartedSpace (ManifoldHalfSpace (k + 1 + n))
      (Recharted (interiorModel k n) (FaceInterior y)))
  · exact inferInstanceAs (ChartedSpace (ManifoldHalfSpace (k + 1 + n))
      (Recharted (bandModel k n) (faceWindow k c)))

instance (i : Unit ⊕ (Fin n → ℝ)) :
    IsManifold (manifoldModel (k + 1 + n)) ∞ (FacePiece y i) := by
  rcases i with u | c
  · exact inferInstanceAs (IsManifold (manifoldModel (k + 1 + n)) ∞
      (Recharted (interiorModel k n) (FaceInterior y)))
  · exact inferInstanceAs (IsManifold (manifoldModel (k + 1 + n)) ∞
      (Recharted (bandModel k n) (faceWindow k c)))

def faceChartMap : (i : Unit ⊕ (Fin n → ℝ)) → FacePiece y i → FaceProduct y
  | .inl _, x => interiorEmbed y (ofRecharted (interiorModel k n) (FaceInterior y) x)
  | .inr c, x => faceEmbed y (ofRecharted (bandModel k n) (faceWindow k c) x).1

theorem isOpenEmbedding_faceChartMap (i : Unit ⊕ (Fin n → ℝ)) :
    IsOpenEmbedding (faceChartMap y i) := by
  rcases i with u | c
  · exact isOpenEmbedding_interiorEmbed y
  · exact isOpenEmbedding_faceEmbed y c

theorem exists_mem_range_faceChartMap (p : FaceProduct y) :
    ∃ i, p ∈ range (faceChartMap y i) := by
  by_cases h : 0 < faceHeight y (p.val y).1
  · exact ⟨.inl (), _, interiorEmbed_of y p h⟩
  have h0 : faceHeight y (p.val y).1 = 0 :=
    le_antisymm (not_lt.1 h) (faceHeight_nonneg y _)
  have h1 : faceDepth y (p.val y).1 = 0 :=
    (faceDepth_eq_zero_iff y _).2 ((faceHeight_eq_zero_iff y _).1 h0)
  have h2 : (p.val y).2 = 0 := by
    have h3 := p.sq_le y
    rw [h0] at h3
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
  obtain ⟨b, hb, hbd⟩ := exists_collar_of_faceDepth_lt y (h1.trans_lt one_pos)
  rw [h1] at hbd
  have hτ : |(0 : ℝ)| < 1 / 2 := by norm_num
  have h4 : (0 : ℝ) ^ 2 ≤ b.1.2.2 := by
    rw [hbd, zero_pow two_ne_zero]
  have h5 : (b.1.2.2 : ℝ) < (0 : ℝ) ^ 2 + 1 / 16 := by
    rw [hbd, zero_pow two_ne_zero]
    norm_num
  have h6 := faceEmbed_bandPoint y b hτ h4 h5
  set a := bandPoint b.1.1 b.1.2.1 0 (16 * ((b.1.2.2 : ℝ) - 0 ^ 2)) hτ (by linarith)
    (by linarith) with ha
  have hm : a ∈ faceWindow k b.1.2.1 := by
    refine mem_iInter.2 fun i => ?_
    change |b.1.2.1 i - b.1.2.1 i| < 1 / 2
    rw [sub_self, abs_zero]
    norm_num
  refine ⟨.inr b.1.2.1, (⟨a, hm⟩ : faceWindow k b.1.2.1), FaceProduct.injective_val y ?_⟩
  change (faceEmbed y a).val y = p.val y
  rw [h6, hb]
  exact Prod.ext rfl h2.symm

theorem exists_isManifold_faceProduct :
    ∃ (_ : ChartedSpace (ManifoldHalfSpace (k + 1 + n)) (FaceProduct y))
      (_ : IsManifold (manifoldModel (k + 1 + n)) ∞ (FaceProduct y)),
      ∀ i, IsLocalDiffeomorph (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞
        (faceChartMap y i) := by
  refine exists_isManifold_of_family (faceChartMap y) (isOpenEmbedding_faceChartMap y)
    (exists_mem_range_faceChartMap y) ?_
  have lift : ∀ {E H E' H' A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
      {I₀ : ModelWithCorners ℝ E H} {I₀' : ModelWithCorners ℝ E' H'} [TopologicalSpace A]
      [ChartedSpace H A] [IsManifold I₀ ∞ A] [TopologicalSpace B] [ChartedSpace H' B]
      [IsManifold I₀' ∞ B] (κ : ModelEmbedding I₀ (manifoldModel (k + 1 + n)))
      (κ' : ModelEmbedding I₀' (manifoldModel (k + 1 + n))) (jA : A → FaceProduct y)
      (jB : B → FaceProduct y) (x : A) (g : A → B), ContMDiffAt I₀ I₀' ∞ g x →
      (∀ᶠ w in 𝓝 x, jB (g w) = jA w) →
      ∃ g' : Recharted κ A → Recharted κ' B,
        ContMDiffAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ g'
          (toRecharted κ A x) ∧
          ∀ᶠ w in 𝓝 (toRecharted κ A x),
            jB (ofRecharted κ' B (g' w)) = jA (ofRecharted κ A w) := by
    intro E H E' H' A B _ _ _ _ _ _ I₀ I₀' _ _ _ _ _ _ κ κ' jA jB x g hg he
    refine ⟨fun w => toRecharted κ' B (g (ofRecharted κ A w)), ?_, he⟩
    exact (Novikov.WallSurgery.Normal.contMDiff_toRecharted κ' B).contMDiffAt.comp _
      (hg.comp (toRecharted κ A x)
        (Novikov.WallSurgery.Normal.contMDiff_ofRecharted κ A).contMDiffAt)
  rintro (u | c) (u' | c') x x' h
  · have e : x = x' := injective_interiorEmbed y h
    exact ⟨id, contMDiffAt_id, Eventually.of_forall fun _ => rfl⟩
  · obtain ⟨g, hg, he⟩ := exists_transition_interior_band y c' _ _ h
    exact lift (interiorModel k n) (bandModel k n) (interiorEmbed y)
      (fun a : faceWindow k c' => faceEmbed y a.1) _ g hg he
  · obtain ⟨g, hg, he⟩ := exists_transition_band_interior y c _ _ h
    exact lift (bandModel k n) (interiorModel k n) (fun a : faceWindow k c => faceEmbed y a.1)
      (interiorEmbed y) _ g hg he
  · obtain ⟨g, hg, he⟩ := exists_transition_band y c c' _ _ h
    exact lift (bandModel k n) (bandModel k n) (fun a : faceWindow k c => faceEmbed y a.1)
      (fun a : faceWindow k c' => faceEmbed y a.1) _ g hg he

instance : ChartedSpace (ManifoldHalfSpace (k + 1 + n)) (FaceProduct y) :=
  (exists_isManifold_faceProduct y).choose

instance : IsManifold (manifoldModel (k + 1 + n)) ∞ (FaceProduct y) :=
  (exists_isManifold_faceProduct y).choose_spec.choose

end Novikov.WallSurgery.Tori
