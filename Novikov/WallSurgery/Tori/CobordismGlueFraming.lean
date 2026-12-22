module

public import Novikov.WallSurgery.Tori.CobordismGlueBoundary
public import Novikov.WallSurgery.Tori.CobordismGlueFrameMap
public import Novikov.WallSurgery.Tori.CobordismGlueShift

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab)
open _root_.Novikov.WallSurgery.Odd (lastReflection)

variable {k n : ℕ}

def uMap (k n : ℕ) : C(Target (k + 1) n, Target (k + 1) n) :=
  ⟨fun z => (⟨unfoldPt (downPt z.1.1), mem_closedBall_zero_iff.2 (norm_unfoldPt_le
      (by rw [norm_downPt]; exact mem_closedBall_zero_iff.1 z.1.2))⟩, z.2),
    (Continuous.subtype_mk (continuousOn_univ.1 continuousOn_unfoldPt |>.comp
      (continuous_downPt.comp (continuous_subtype_val.comp continuous_fst))) _).prodMk
        continuous_snd⟩

theorem uMap_targetReflection (z : Target (k + 1) n) :
    uMap k n (targetReflection k n z) = uMap k n z := by
  have h : downPt (targetReflection k n z).1.1 = downPt z.1.1 := by
    change downPt (lastReflection k z.1.1) = _
    refine disc_ext ?_ ?_
    · ext i
      simp [downPt, discX, Novikov.WallSurgery.Odd.lastReflection_apply, Fin.castSucc_ne_last]
    · simp [downPt, Novikov.WallSurgery.Odd.lastReflection_apply]
  exact Prod.ext (Subtype.ext (congrArg unfoldPt h)) rfl

theorem uMap_collarPoint (b : BandDomain k n) :
    uMap k n (collarPoint b.1) = collarPoint (phiBand b).1 := by
  refine Prod.ext (Subtype.ext ?_) rfl
  have h : dirn (phiBand b) = dirn b := dirn_bandPoint ..
  change unfoldPt (downPt ((collarPoint b.1).1 : EuclideanSpace ℝ (Fin (k + 1)))) =
    ((collarPoint (phiBand b).1).1 : EuclideanSpace ℝ (Fin (k + 1)))
  rw [collarPoint_fst, collarPoint_fst, h, sig_phiBand, dep_phiBand]
  exact unfoldPt_downPt_merPt (norm_dirn b) (abs_sig b).le (dep_nonneg b) (dep_lt b).le

theorem uMap_mem_coreImage {z : Target (k + 1) n}
    (hz : z ∈ coreImage (k + 1) n (equatorBand k)) :
    uMap k n z ∈ coreImage (k + 1) n (equatorBand k) := by
  obtain ⟨u, hu, r, hr, h⟩ := hz
  choose t ht using fun i => QuotientAddGroup.mk_surjective (z.2 i)
  have hr1 : r ≤ 1 := hr.2
  have hr2 := hr.1
  set a : BandDomain k n := ⟨(u, t, ⟨2 * (1 - r), by linarith, by linarith⟩), hu,
    show 2 * (1 - r) < 1 by linarith⟩ with ha
  have e : collarPoint a.1 = z := by
    refine Prod.ext (Subtype.ext ?_) (funext ht)
    change (1 - (2 * (1 - r)) / 2) • (u : EuclideanSpace ℝ (Fin (k + 1))) = z.1.1
    rw [h]
    congr 1
    ring
  rw [← e, uMap_collarPoint]
  have hd : dep (phiBand a) ≤ 1 / 2 := by
    rw [dep_phiBand]
    have h1 := foldDep_le (sig a) (div_nonneg (dep_nonneg a) zero_le_four)
    linarith [dep_lt a]
  refine ⟨(phiBand a).1.1, (phiBand a).2.1, 1 - dep (phiBand a) / 2,
    ⟨by linarith, by linarith [dep_nonneg (phiBand a)]⟩, rfl⟩

def glueCoefficient (η : Coefficient (k + 1) n (equatorBand k)) :
    Coefficient (k + 1) n (equatorBand k) where
  bundle := η.bundle.pullback (uMap k n)
  triv := η.triv.comp (uMap k n)
  triv_proj z w := η.triv_proj (uMap k n z) w
  bijOn_triv z hz := η.bijOn_triv (uMap k n z) (uMap_mem_coreImage hz)

namespace GlueData

variable {y y' y'' : StructureRep k n} {c : Cobordism y y'} {c' : Cobordism y' y''}
  (D : GlueData c c')

theorem exists_shift (η : Coefficient (k + 1) n (equatorBand k)) :
    ∃ u : C(Target (k + 1) n, (Fin η.bundle.amb → ℝ) →L[ℝ] (Fin η.bundle.amb → ℝ)),
      (∀ z v, η.bundle.proj z (u z v) = u z (η.bundle.proj (uMap k n (D.foldT z)) v)) ∧
      (∀ z, BijOn (u z) {v | η.bundle.proj (uMap k n (D.foldT z)) v = v}
        {v | η.bundle.proj z v = v}) ∧
      ∀ z, uMap k n (D.foldT z) = z → u z = 1 := by
  set f : C(Target (k + 1) n, Target (k + 1) n) := (uMap k n).comp D.foldT with hf
  have hfz : ∀ z, (f z).2 = z.2 := fun _ => rfl
  have hm : ∀ p : unitInterval × Target (k + 1) n,
      (1 - (p.1 : ℝ)) • ((f p.2).1 : EuclideanSpace ℝ (Fin (k + 1))) +
        (p.1 : ℝ) • (p.2.1 : EuclideanSpace ℝ (Fin (k + 1))) ∈ closedBall 0 1 := fun p =>
    (convex_closedBall _ _) (f p.2).1.2 p.2.1.2 (sub_nonneg.2 p.1.2.2) p.1.2.1
      (sub_add_cancel _ _)
  have ht : Continuous fun p : unitInterval × Target (k + 1) n => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  let G : C(unitInterval × Target (k + 1) n, Target (k + 1) n) :=
    ⟨fun p => (⟨_, hm p⟩, p.2.2), ((((continuous_const.sub ht).smul
      (continuous_subtype_val.comp (continuous_fst.comp (f.continuous.comp continuous_snd)))).add
        (ht.smul (continuous_subtype_val.comp (continuous_fst.comp
          continuous_snd)))).subtype_mk _).prodMk (continuous_snd.comp continuous_snd)⟩
  have G₀ : ∀ z, G (0, z) = f z := fun z => Prod.ext (Subtype.ext (by
    change (1 - (0 : ℝ)) • ((f z).1 : EuclideanSpace ℝ (Fin (k + 1))) + (0 : ℝ) • _ = _
    rw [sub_zero, one_smul, zero_smul, add_zero])) (hfz z).symm
  have G₁ : ∀ z, G (1, z) = z := fun z => Prod.ext (Subtype.ext (by
    change (1 - (1 : ℝ)) • ((f z).1 : EuclideanSpace ℝ (Fin (k + 1))) + (1 : ℝ) • _ = _
    rw [sub_self, zero_smul, zero_add, one_smul])) rfl
  obtain ⟨u, h₁, h₂, h₃⟩ := exists_intertwining_transport (η.bundle.proj.comp G)
    fun q v => DFunLike.congr_fun (η.bundle.idem (G q)) v
  refine ⟨u, fun z v => ?_, fun z => ?_, fun z hz => h₃ z fun t => ?_⟩
  · have h := h₁ z v
    change η.bundle.proj (G (1, z)) (u z v) = u z (η.bundle.proj (G (0, z)) v) at h
    rwa [G₁, G₀] at h
  · have h := h₂ z
    change BijOn (u z) {v | η.bundle.proj (G (0, z)) v = v}
      {v | η.bundle.proj (G (1, z)) v = v} at h
    rwa [G₀, G₁] at h
  · change η.bundle.proj (G (t, z)) = η.bundle.proj (G (0, z))
    have e : ∀ s, G (s, z) = z := fun s => Prod.ext (Subtype.ext (by
      change (1 - (s : ℝ)) • ((f z).1 : EuclideanSpace ℝ (Fin (k + 1))) + (s : ℝ) • _ = _
      rw [show f z = z from hz, ← add_smul, sub_add_cancel, one_smul])) rfl
    rw [e, e]

def shift (η : Coefficient (k + 1) n (equatorBand k)) :
    C(Target (k + 1) n, (Fin η.bundle.amb → ℝ) →L[ℝ] (Fin η.bundle.amb → ℝ)) :=
  (D.exists_shift η).choose

theorem proj_shift (η : Coefficient (k + 1) n (equatorBand k)) (z : Target (k + 1) n)
    (v : Fin η.bundle.amb → ℝ) :
    η.bundle.proj z (D.shift η z v) = D.shift η z (η.bundle.proj (uMap k n (D.foldT z)) v) :=
  (D.exists_shift η).choose_spec.1 z v

theorem bijOn_shift (η : Coefficient (k + 1) n (equatorBand k)) (z : Target (k + 1) n) :
    BijOn (D.shift η z) {v | η.bundle.proj (uMap k n (D.foldT z)) v = v}
      {v | η.bundle.proj z v = v} :=
  (D.exists_shift η).choose_spec.2.1 z

theorem shift_of_fixed (η : Coefficient (k + 1) n (equatorBand k)) {z : Target (k + 1) n}
    (h : uMap k n (D.foldT z) = z) : D.shift η z = 1 :=
  (D.exists_shift η).choose_spec.2.2 z h

theorem foldT_collarPoint_of_nonpos {b : BandDomain k n} (h : sig b ≤ 0) :
    D.foldT (collarPoint (phiBand b).1) = collarPoint b.1 := by
  rw [← D.fV_γ b, D.γ_of_nonpos h, D.fV_inl, D.map_C]

theorem foldT_collarPoint_of_nonneg {b : BandDomain k n} (h : 0 ≤ sig b) :
    D.foldT (collarPoint (phiBand b).1) = targetReflection k n (collarPoint b.1) := by
  have e := D.fV_γ b
  rw [D.γ_of_nonneg h, D.fV_inr] at e
  change targetReflection k n (D.foldT (targetReflection k n (c'.data.2.map (D.C' (phiBand b))))) =
    _ at e
  rw [D.map_C'_reflect] at e
  rw [← e, targetReflection_targetReflection]

theorem uMap_foldT_collarPoint (b : BandDomain k n) :
    uMap k n (D.foldT (collarPoint (phiBand b).1)) = collarPoint (phiBand b).1 := by
  rcases le_total (sig b) 0 with h | h
  · rw [D.foldT_collarPoint_of_nonpos h, uMap_collarPoint]
  · rw [D.foldT_collarPoint_of_nonneg h, uMap_targetReflection, uMap_collarPoint]

end GlueData

end Novikov.WallSurgery.Tori
