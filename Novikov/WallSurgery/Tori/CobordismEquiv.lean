module

public import Novikov.WallSurgery.Tori.CobordismDegree
public import Novikov.WallSurgery.Tori.Normal.DoubleMain
public import Novikov.WallSurgery.Tori.CornerCobordismFinal
public import Novikov.WallSurgery.Tori.CobordismOfEquiv
public import Novikov.WallSurgery.Tori.CollarGerm
public import Novikov.WallSurgery.Tori.Target
public import Novikov.WallSurgery.Realization.Reverse
public import Novikov.WallSurgery.Normal.Compose
public import Novikov.SmoothCobordism.SCobordism
public import Novikov.SmoothCobordism.Slide.CoverHomology
public import Novikov.WhiteheadGroup.BassHellerSwan
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.Instances.Icc

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism)
open _root_.Novikov.Wall (OddLGroup)
open _root_.Novikov.WallSurgery.Normal (NormalMap NormalBordant)
open _root_.Novikov.WallSurgery.Even (DegreeOneData IsFramingOrientation)

variable {k n : ℕ} {y y' : StructureRep k n}

theorem homotopicRel_halfCollar (f g : C(y.manifold, Target k n))
    (hfg : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 →
      f (y.collar.toFun a) = g (y.collar.toFun a))
    (h : f.HomotopicRel g (collarBoundary y)) :
    f.HomotopicRel g (y.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2}) := by
  obtain ⟨H⟩ := h
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have lift : ∀ i : Fin n, ∃ L : C(unitInterval × y.manifold, ℝ), (∀ x, L (0, x) = 0) ∧
      ∀ t x, (L (t, x) : AddCircle (1 : ℝ)) = (H (t, x)).2 i - (f x).2 i := fun i => by
    let D : C(unitInterval × y.manifold, AddCircle (1 : ℝ)) :=
      ⟨fun p => (H p).2 i - (f p.2).2 i,
        ((continuous_apply i).comp (continuous_snd.comp H.continuous)).sub
          ((continuous_apply i).comp (continuous_snd.comp (f.continuous.comp continuous_snd)))⟩
    have D0 : ∀ x, D (0, x) = ((0 : ℝ) : AddCircle (1 : ℝ)) := fun x => by
      change (H (0, x)).2 i - (f x).2 i = 0
      rw [H.apply_zero, sub_self]
    refine ⟨cov.liftHomotopy D (ContinuousMap.const _ 0) D0, fun x => ?_, fun t x => ?_⟩
    · exact cov.liftHomotopy_zero D (ContinuousMap.const _ 0) D0 x
    · exact congrFun (cov.liftHomotopy_lifts D (ContinuousMap.const _ 0) D0) (t, x)
  choose L L0 Ls using lift
  have boundary : ∀ i, ∀ x ∈ collarBoundary y, L i (1, x) = 0 := fun i x hx => by
    have const := cov.const_of_comp (A := unitInterval)
      ((L i).continuous.comp (continuous_id.prodMk continuous_const) :
        Continuous fun t => L i (t, x)) (fun t t' => by
          change (L i (t, x) : AddCircle (1 : ℝ)) = L i (t', x)
          rw [Ls, Ls, H.eq_fst t hx, H.eq_fst t' hx]) 1 0
    exact const.trans (L0 i x)
  have collar : ∀ i, ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 →
      L i (1, y.collar.toFun a) = 0 := fun i a ha => by
    have hs : ∀ t : unitInterval, ((t * a.1.2.2 : unitInterval) : ℝ) < 1 := fun t => by
      have h₁ : (a.1.2.2 : ℝ) < 1 := a.2.2
      exact lt_of_le_of_lt (mul_le_of_le_one_left a.1.2.2.2.1 t.2.2) h₁
    let γ : unitInterval → collarDomain k n ⊤ := fun t =>
      ⟨(a.1.1, a.1.2.1, t * a.1.2.2), a.2.1, hs t⟩
    have half : ∀ t, ((γ t).1.2.2 : ℝ) ≤ 1 / 2 := fun t =>
      (mul_le_of_le_one_left a.1.2.2.2.1 t.2.2).trans ha
    have γc : Continuous γ :=
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_mul_const a.1.2.2))).subtype_mk _
    have const := cov.const_of_comp (A := unitInterval)
      ((L i).continuous.comp (continuous_const.prodMk
        (y.collar.isLocalDiffeomorph.contMDiff.continuous.comp γc)) :
        Continuous fun t => L i (1, y.collar.toFun (γ t))) (fun t t' => by
          change (L i (1, y.collar.toFun (γ t)) : AddCircle (1 : ℝ)) =
            L i (1, y.collar.toFun (γ t'))
          rw [Ls, Ls, H.apply_one, H.apply_one, hfg _ (half t), hfg _ (half t'), sub_self,
            sub_self]) 1 0
    have h₁ : γ 1 = a := Subtype.ext (Prod.ext rfl (Prod.ext rfl (one_mul _)))
    have h₀ : y.collar.toFun (γ 0) ∈ collarBoundary y :=
      ⟨γ 0, congrArg Subtype.val (zero_mul a.1.2.2), rfl⟩
    change L i (1, y.collar.toFun (γ 1)) = L i (1, y.collar.toFun (γ 0)) at const
    rw [h₁] at const
    exact const.trans (boundary i _ h₀)
  have mem : ∀ (t : unitInterval) (x : y.manifold),
      (1 - (t : ℝ)) • ((f x).1 : EuclideanSpace ℝ (Fin k)) +
        (t : ℝ) • ((g x).1 : EuclideanSpace ℝ (Fin k)) ∈
          closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := fun t x =>
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) (f x).1.2 (g x).1.2
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
  let K : C(unitInterval × y.manifold, Target k n) :=
    ⟨fun p => (⟨_, mem p.1 p.2⟩, fun i =>
      (f p.2).2 i + ((p.1 * L i (1, p.2) : ℝ) : AddCircle (1 : ℝ))), by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_pi fun i => ?_)
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (continuous_fst.comp
            (f.continuous.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp (continuous_fst.comp
              (g.continuous.comp continuous_snd))))
      · exact ((continuous_apply i).comp (continuous_snd.comp
          (f.continuous.comp continuous_snd))).add ((AddCircle.continuous_mk' 1).comp
          ((continuous_subtype_val.comp continuous_fst).mul
            ((L i).continuous.comp (continuous_const.prodMk continuous_snd))))⟩
  refine ⟨{ toContinuousMap := K, map_zero_left := fun x => ?_, map_one_left := fun x => ?_,
            prop' := fun t x hx => ?_ }⟩
  · refine Prod.ext (Subtype.ext ?_) (funext fun i => ?_)
    · change (1 - (0 : ℝ)) • ((f x).1 : EuclideanSpace ℝ (Fin k)) + (0 : ℝ) • _ = _
      rw [sub_zero, one_smul, zero_smul, add_zero]
    · change (f x).2 i + (((0 : ℝ) * L i (1, x) : ℝ) : AddCircle (1 : ℝ)) = _
      rw [zero_mul, AddCircle.coe_zero, add_zero]
  · refine Prod.ext (Subtype.ext ?_) (funext fun i => ?_)
    · change (1 - (1 : ℝ)) • _ + (1 : ℝ) • ((g x).1 : EuclideanSpace ℝ (Fin k)) = _
      rw [sub_self, zero_smul, one_smul, zero_add]
    · change (f x).2 i + (((1 : ℝ) * L i (1, x) : ℝ) : AddCircle (1 : ℝ)) = _
      rw [one_mul, Ls, H.apply_one, add_sub_cancel]
  · obtain ⟨a, ha, rfl⟩ := hx
    refine Prod.ext (Subtype.ext ?_) (funext fun i => ?_)
    · change (1 - (t : ℝ)) • ((f _).1 : EuclideanSpace ℝ (Fin k)) + (t : ℝ) • _ = _
      rw [← hfg a ha, ← add_smul, sub_add_cancel, one_smul]
    · change (f _).2 i + (((t : ℝ) * L i (1, _) : ℝ) : AddCircle (1 : ℝ)) = _
      rw [collar i a ha, mul_zero, AddCircle.coe_zero, add_zero]

def stretchPoint (φ : ℝ → ℝ) (hφ : MapsTo φ (Ico 0 1) (Ico 0 1)) (a : collarDomain k n ⊤) :
    collarDomain k n ⊤ :=
  ⟨(a.1.1, a.1.2.1, projIcc 0 1 zero_le_one (φ a.1.2.2)), a.2.1, by
    have h := hφ ⟨a.1.2.2.2.1, a.2.2⟩
    change (projIcc (0 : ℝ) 1 zero_le_one (φ a.1.2.2) : ℝ) < 1
    rw [projIcc_of_mem zero_le_one ⟨h.1, h.2.le⟩]
    exact h.2⟩

theorem coe_stretchPoint {φ : ℝ → ℝ} (hφ : MapsTo φ (Ico 0 1) (Ico 0 1))
    (a : collarDomain k n ⊤) : ((stretchPoint φ hφ a).1.2.2 : ℝ) = φ a.1.2.2 := by
  have h := hφ ⟨a.1.2.2.2.1, a.2.2⟩
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨h.1, h.2.le⟩)

theorem stretchPoint_eq_self {φ : ℝ → ℝ} (hφ : MapsTo φ (Ico 0 1) (Ico 0 1))
    (a : collarDomain k n ⊤) (h : φ a.1.2.2 = a.1.2.2) : stretchPoint φ hφ a = a :=
  Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext ((coe_stretchPoint hφ a).trans h))))

theorem contMDiff_stretchPoint {φ : ℝ → ℝ} (hφ : MapsTo φ (Ico 0 1) (Ico 0 1))
    (hs : ContDiff ℝ ∞ φ) (h1 : φ 1 = 1) :
    ContMDiff (collarModel k n) (collarModel k n) ∞
      (stretchPoint φ hφ : collarDomain k n ⊤ → collarDomain k n ⊤) := by
  have mem : ∀ t : unitInterval, φ t ∈ Icc (0 : ℝ) 1 := fun t => by
    rcases t.2.2.lt_or_eq with h | h
    · exact Ico_subset_Icc_self (hφ ⟨t.2.1, h⟩)
    · rw [h, h1]
      exact ⟨zero_le_one, le_rfl⟩
  have third : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞
      fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (φ t) :=
    contMDiffOn_projIcc.comp_contMDiff (hs.contMDiff.comp contMDiff_subtypeVal_Icc) mem
  have value : ContMDiff (collarModel k n) (collarModel k n) ∞
      fun a : collarDomain k n ⊤ => (stretchPoint φ hφ a).1 := by
    have v : ContMDiff (collarModel k n) (collarModel k n) ∞
        (Subtype.val : collarDomain k n ⊤ → _) := contMDiff_subtype_val
    exact (contMDiff_fst.comp v).prodMk ((contMDiff_fst.comp (contMDiff_snd.comp v)).prodMk
      (third.comp (contMDiff_snd.comp (contMDiff_snd.comp v))))
  intro a
  have h := isLocalDiffeomorphAt_opensVal (I := collarModel k n) (collarDomain k n ⊤)
    (stretchPoint φ hφ a)
  refine (h.contMDiffAt_localInverse.comp a value.contMDiffAt).congr_of_eventuallyEq ?_
  have hc : Continuous (stretchPoint φ hφ : collarDomain k n ⊤ → collarDomain k n ⊤) :=
    IsInducing.subtypeVal.continuous_iff.2 value.continuous
  filter_upwards [hc.continuousAt.eventually h.localInverse_eventuallyEq_left] with b hb
  exact hb.symm

def pushCollar (y : StructureRep k n) (φ : ℝ → ℝ) (hφ : MapsTo φ (Ico 0 1) (Ico 0 1))
    (q : y.manifold) : y.manifold :=
  open Classical in
  if h : q ∈ range y.collar.toFun then y.collar.toFun (stretchPoint φ hφ h.choose) else q

theorem pushCollar_collar {φ : ℝ → ℝ} (hφ : MapsTo φ (Ico 0 1) (Ico 0 1))
    (a : collarDomain k n ⊤) :
    pushCollar y φ hφ (y.collar.toFun a) = y.collar.toFun (stretchPoint φ hφ a) := by
  have h : y.collar.toFun a ∈ range y.collar.toFun := mem_range_self a
  refine (dite_eq_left h).trans ((y.collar.eq_iff _ _).2 ?_)
  obtain ⟨h₁, h₂, h₃⟩ := (y.collar.eq_iff _ _).1 h.choose_spec
  refine ⟨h₁, h₂, Subtype.ext ?_⟩
  rw [coe_stretchPoint, coe_stretchPoint, h₃]

theorem pushCollar_eventually {φ : ℝ → ℝ} (hφ : MapsTo φ (Ico 0 1) (Ico 0 1))
    (hid : ∀ s, 3 / 4 ≤ s → φ s = s) {q : y.manifold}
    (hq : ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ < 5 / 8) :
    ∀ᶠ p in 𝓝 q, pushCollar y φ hφ p = p := by
  have o : IsOpen {p : y.manifold | ‖((y.map p).1 : EuclideanSpace ℝ (Fin k))‖ < 5 / 8} :=
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp
      (continuous_fst.comp y.map.continuous))) continuous_const
  filter_upwards [o.mem_nhds hq] with p hp
  by_cases h : p ∈ range y.collar.toFun
  · obtain ⟨a, rfl⟩ := h
    have e : ‖((y.map (y.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k))‖ =
        1 - (a.1.2.2 : ℝ) / 2 := by rw [y.collar.map_toFun, norm_collarPoint]
    have hs : 3 / 4 ≤ (a.1.2.2 : ℝ) := by
      change ‖((y.map (y.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k))‖ < 5 / 8 at hp
      linarith
    rw [pushCollar_collar, stretchPoint_eq_self hφ a (hid _ hs)]
  · exact dite_eq_right h

theorem contMDiff_pushCollar {φ : ℝ → ℝ} (hφ : MapsTo φ (Ico 0 1) (Ico 0 1))
    (hs : ContDiff ℝ ∞ φ) (hid : ∀ s, 3 / 4 ≤ s → φ s = s) :
    ContMDiff (manifoldModel (k + n)) (manifoldModel (k + n)) ∞ (pushCollar y φ hφ) := by
  intro q
  rcases lt_or_ge ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ (5 / 8) with hq | hq
  · exact contMDiffAt_id.congr_of_eventuallyEq (pushCollar_eventually hφ hid hq)
  obtain ⟨a, rfl⟩ := exists_collar_eq y (lt_of_lt_of_le (by norm_num) hq)
  have h := y.collar.isLocalDiffeomorph a
  have ha : h.localInverse (y.collar.toFun a) = a :=
    h.localInverse_eventuallyEq_left.self_of_nhds
  refine ((y.collar.isLocalDiffeomorph.contMDiff.comp
    (contMDiff_stretchPoint hφ hs (hid 1 (by norm_num)))).contMDiffAt.comp _
    h.contMDiffAt_localInverse).congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse_eventuallyEq_right] with p hp
  change y.collar.toFun (h.localInverse p) = p at hp
  change pushCollar y φ hφ p =
    y.collar.toFun (stretchPoint φ hφ (h.localInverse p))
  rw [← pushCollar_collar, hp]

theorem continuous_pushCollar (φ : unitInterval → ℝ → ℝ)
    (hφ : ∀ τ, MapsTo (φ τ) (Ico 0 1) (Ico 0 1)) (hid : ∀ τ s, 3 / 4 ≤ s → φ τ s = s)
    (hc : Continuous fun p : unitInterval × ℝ => φ p.1 p.2) :
    Continuous fun p : unitInterval × y.manifold => pushCollar y (φ p.1) (hφ p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨τ, q⟩ => ?_
  rcases lt_or_ge ‖((y.map q).1 : EuclideanSpace ℝ (Fin k))‖ (5 / 8) with hq | hq
  · refine continuous_snd.continuousAt.congr ?_
    have o : IsOpen {p : y.manifold | ‖((y.map p).1 : EuclideanSpace ℝ (Fin k))‖ < 5 / 8} :=
      isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp
        (continuous_fst.comp y.map.continuous))) continuous_const
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (o.mem_nhds hq)] with p hp
    exact (pushCollar_eventually (hφ p.1) (hid p.1) hp).self_of_nhds.symm
  obtain ⟨a, rfl⟩ := exists_collar_eq y (lt_of_lt_of_le (by norm_num) hq)
  have h := y.collar.isLocalDiffeomorph a
  have joint : Continuous fun p : unitInterval × collarDomain k n ⊤ =>
      stretchPoint (φ p.1) (hφ p.1) p.2 := by
    have v : Continuous fun p : unitInterval × collarDomain k n ⊤ => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    refine Continuous.subtype_mk ((continuous_fst.comp v).prodMk
      ((continuous_fst.comp (continuous_snd.comp v)).prodMk ?_)) _
    exact continuous_projIcc.comp (hc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp v)))))
  have li : ContinuousAt (fun p : unitInterval × y.manifold => h.localInverse p.2)
      (τ, y.collar.toFun a) :=
    ContinuousAt.comp_of_eq h.contMDiffAt_localInverse.continuousAt continuous_snd.continuousAt rfl
  have main : ContinuousAt (fun p : unitInterval × y.manifold =>
      y.collar.toFun (stretchPoint (φ p.1) (hφ p.1) (h.localInverse p.2)))
      (τ, y.collar.toFun a) :=
    y.collar.isLocalDiffeomorph.contMDiff.continuous.continuousAt.comp
      (joint.continuousAt.comp (continuous_fst.continuousAt.prodMk li))
  refine main.congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually h.localInverse_eventuallyEq_right]
    with p hp
  change y.collar.toFun (h.localInverse p.2) = p.2 at hp
  rw [← pushCollar_collar, hp]

theorem exists_collarStretch {φ ψ : ℝ → ℝ} (hφ : MapsTo φ (Ico 0 1) (Ico 0 1))
    (hψ : MapsTo ψ (Ico 0 1) (Ico 0 1)) (sφ : ContDiff ℝ ∞ φ) (sψ : ContDiff ℝ ∞ ψ)
    (hid : ∀ s, 3 / 4 ≤ s → φ s = s) (hid' : ∀ s, 3 / 4 ≤ s → ψ s = s)
    (left : LeftInverse ψ φ) (right : RightInverse ψ φ) (h0 : φ 0 = 0) :
    ∃ E : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (k + n)⟯ y.manifold,
      (∀ a, E (y.collar.toFun a) = y.collar.toFun (stretchPoint φ hφ a)) ∧
        (ContinuousMap.id y.manifold).HomotopicRel ⟨E, E.continuous⟩ (collarBoundary y) := by
  have cancel : ∀ (f g : ℝ → ℝ) (hf : MapsTo f (Ico 0 1) (Ico 0 1))
      (hg : MapsTo g (Ico 0 1) (Ico 0 1)), (∀ s, 3 / 4 ≤ s → f s = s) →
      (∀ s, 3 / 4 ≤ s → g s = s) → LeftInverse g f →
      LeftInverse (pushCollar y g hg) (pushCollar y f hf) := fun f g hf hg fid gid inv q => by
    by_cases h : q ∈ range y.collar.toFun
    · obtain ⟨a, rfl⟩ := h
      rw [pushCollar_collar, pushCollar_collar]
      exact congrArg y.collar.toFun (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext (by
        rw [coe_stretchPoint, coe_stretchPoint, inv])))))
    · have e : ∀ (u : ℝ → ℝ) (hu : MapsTo u (Ico 0 1) (Ico 0 1)), pushCollar y u hu q = q :=
        fun u hu => dite_eq_right h
      rw [e, e]
  let E : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (k + n)⟯ y.manifold :=
    { toEquiv := ⟨pushCollar y φ hφ, pushCollar y ψ hψ, cancel φ ψ hφ hψ hid hid' left,
        cancel ψ φ hψ hφ hid' hid right⟩
      contMDiff_toFun := contMDiff_pushCollar hφ sφ hid
      contMDiff_invFun := contMDiff_pushCollar hψ sψ hid' }
  refine ⟨E, fun a => pushCollar_collar hφ a, ?_⟩
  let Φ : unitInterval → ℝ → ℝ := fun τ s => (1 - (τ : ℝ)) * s + (τ : ℝ) * φ s
  have hΦ : ∀ τ, MapsTo (Φ τ) (Ico 0 1) (Ico 0 1) := fun τ s hs =>
    (convex_Ico (0 : ℝ) 1) hs (hφ hs) (sub_nonneg.2 τ.2.2) τ.2.1 (sub_add_cancel 1 (τ : ℝ))
  have Φid : ∀ τ s, 3 / 4 ≤ s → Φ τ s = s := fun τ s hs => by
    change (1 - (τ : ℝ)) * s + (τ : ℝ) * φ s = s
    rw [hid s hs]
    ring
  have Φc : Continuous fun p : unitInterval × ℝ => Φ p.1 p.2 :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).mul (sφ.continuous.comp continuous_snd))
  have fixed : ∀ (u : ℝ → ℝ) (hu : MapsTo u (Ico 0 1) (Ico 0 1)), u 0 = 0 →
      ∀ q ∈ collarBoundary y, pushCollar y u hu q = q := by
    rintro u hu u0 q ⟨a, ha, rfl⟩
    change (a.1.2.2 : ℝ) = 0 at ha
    rw [pushCollar_collar, stretchPoint_eq_self hu a (by rw [ha, u0])]
  have at0 : ∀ q, pushCollar y (Φ 0) (hΦ 0) q = q := fun q => by
    by_cases h : q ∈ range y.collar.toFun
    · obtain ⟨a, rfl⟩ := h
      rw [pushCollar_collar, stretchPoint_eq_self]
      change (1 - (0 : ℝ)) * _ + (0 : ℝ) * _ = _
      ring
    · exact dite_eq_right h
  have e1 : Φ 1 = φ := funext fun s => by
    change (1 - (1 : ℝ)) * s + (1 : ℝ) * φ s = φ s
    ring
  have at1 : ∀ q, pushCollar y (Φ 1) (hΦ 1) q = E q := fun q => by
    change _ = pushCollar y φ hφ q
    congr 1
  refine ⟨{ toFun := fun p => pushCollar y (Φ p.1) (hΦ p.1) p.2
            continuous_toFun := continuous_pushCollar Φ hΦ Φid Φc
            map_zero_left := at0
            map_one_left := at1
            prop' := fun τ q hq => ?_ }⟩
  refine fixed (Φ τ) (hΦ τ) ?_ q hq
  change (1 - (τ : ℝ)) * 0 + (τ : ℝ) * φ 0 = 0
  rw [h0, mul_zero, mul_zero, add_zero]

def stretchProfile (ε s : ℝ) : ℝ := s * (ε + (1 - ε) * Real.smoothTransition (4 * s - 2))

theorem stretchProfile_of_le {ε s : ℝ} (hs : s ≤ 1 / 2) : stretchProfile ε s = ε * s := by
  rw [stretchProfile, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero,
    mul_comm]

theorem stretchProfile_of_ge {ε s : ℝ} (hs : 3 / 4 ≤ s) : stretchProfile ε s = s := by
  rw [stretchProfile, Real.smoothTransition.one_of_one_le (by linarith), mul_one,
    add_sub_cancel, mul_one]

theorem exists_stretchProfile {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ ψ : ℝ → ℝ, MapsTo φ (Ico 0 1) (Ico 0 1) ∧ MapsTo ψ (Ico 0 1) (Ico 0 1) ∧
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ (∀ s, 3 / 4 ≤ s → φ s = s) ∧
      (∀ s, 3 / 4 ≤ s → ψ s = s) ∧ LeftInverse ψ φ ∧ RightInverse ψ φ ∧ φ 0 = 0 ∧
      ∀ s ∈ Icc (0 : ℝ) (1 / 2), φ s ≤ δ := by
  set ε := min δ 1 with hε
  have ε0 : 0 < ε := lt_min hδ one_pos
  have ε1 : ε ≤ 1 := min_le_right _ _
  set g : ℝ → ℝ := fun s => ε + (1 - ε) * Real.smoothTransition (4 * s - 2) with hg
  have gmono : Monotone g := fun a b hab =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.smoothTransition.monotone (by linarith)) (sub_nonneg.2 ε1))
  have gε : ∀ s, ε ≤ g s := fun s =>
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 ε1) (Real.smoothTransition.nonneg _))
  have gpos : ∀ s, 0 < g s := fun s => ε0.trans_le (gε s)
  have gs : ContDiff ℝ ∞ g := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have fs : ContDiff ℝ ∞ (stretchProfile ε) := contDiff_id.mul gs
  have f0 : stretchProfile ε 0 = 0 := zero_mul _
  have f1 : stretchProfile ε 1 = 1 := stretchProfile_of_ge (by norm_num)
  have mono : StrictMono (stretchProfile ε) := fun a b hab => by
    change a * g a < b * g b
    rcases lt_or_ge a 0 with ha | ha
    · rcases lt_or_ge b 0 with hb | hb
      · have ea : a * g a = ε * a := stretchProfile_of_le (by linarith)
        have eb : b * g b = ε * b := stretchProfile_of_le (by linarith)
        rw [ea, eb]
        exact mul_lt_mul_of_pos_left hab ε0
      · exact (mul_neg_of_neg_of_pos ha (gpos a)).trans_le (mul_nonneg hb (gpos b).le)
    · exact (mul_le_mul_of_nonneg_left (gmono hab.le) ha).trans_lt
        (mul_lt_mul_of_pos_right hab (gpos b))
  have surj : Surjective (stretchProfile ε) := fun t => by
    rcases le_or_gt t 0 with ht | ht
    · refine ⟨t / ε, ?_⟩
      have h : t / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht ε0.le
      rw [stretchProfile_of_le (h.trans (by norm_num)), mul_div_cancel₀ _ ε0.ne']
    rcases le_or_gt (3 / 4) t with ht' | ht'
    · exact ⟨t, stretchProfile_of_ge ht'⟩
    have h := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3 / 4) fs.continuous.continuousOn
    rw [f0, stretchProfile_of_ge le_rfl] at h
    obtain ⟨s, -, hs⟩ := h ⟨ht.le, ht'.le⟩
    exact ⟨s, hs⟩
  have deriv_ne : ∀ s, deriv (stretchProfile ε) s ≠ 0 := fun s => by
    refine ne_of_gt ?_
    rcases lt_or_ge s (1 / 2) with hs | hs
    · have h : stretchProfile ε =ᶠ[𝓝 s] fun t => ε * t := by
        filter_upwards [Iio_mem_nhds hs] with t ht
        exact stretchProfile_of_le (le_of_lt ht)
      rw [h.deriv_eq, deriv_const_mul_field, deriv_id'', mul_one]
      exact ε0
    · have h : HasDerivAt (stretchProfile ε) (1 * g s + s * deriv g s) s :=
        (hasDerivAt_id s).mul (gs.differentiable (by simp) s).hasDerivAt
      rw [h.deriv, one_mul]
      exact add_pos_of_pos_of_nonneg (gpos s)
        (mul_nonneg (le_trans (by norm_num) hs) gmono.deriv_nonneg)
  let e : ℝ ≃ₜ ℝ := (mono.orderIsoOfSurjective _ surj).toHomeomorph
  have left : LeftInverse e.symm (stretchProfile ε) := fun s => e.symm_apply_apply s
  have right : RightInverse e.symm (stretchProfile ε) := fun s => e.apply_symm_apply s
  have es : ContDiff ℝ ∞ e.symm :=
    e.contDiff_symm_deriv deriv_ne (fun s => (fs.differentiable (by simp) s).hasDerivAt) fs
  refine ⟨stretchProfile ε, e.symm, fun s hs => ?_, fun s hs => ?_, fs, es,
    fun s hs => stretchProfile_of_ge hs, fun s hs => ?_, left, right, f0, fun s hs => ?_⟩
  · exact ⟨f0 ▸ mono.monotone hs.1, f1 ▸ mono hs.2⟩
  · refine ⟨mono.le_iff_le.1 ?_, mono.lt_iff_lt.1 ?_⟩
    · rw [f0, right]
      exact hs.1
    · rw [f1, right]
      exact hs.2
  · conv_lhs => rw [← stretchProfile_of_ge (ε := ε) hs]
    exact left s
  · rw [stretchProfile_of_le hs.2]
    exact (mul_le_mul_of_nonneg_left (hs.2.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) ε0.le).trans
      ((mul_one ε).le.trans (min_le_left _ _))

theorem exists_diffeomorph_collar_eq
    (G : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (k + n)⟯ y'.manifold)
    (hG : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) = 0 →
      G (y.collar.toFun a) = y'.collar.toFun a) :
    ∃ G' : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (k + n)⟯ y'.manifold,
      (∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 →
        G' (y.collar.toFun a) = y'.collar.toFun a) ∧
        (⟨G', G'.continuous⟩ : C(y.manifold, y'.manifold)).HomotopicRel ⟨G, G.continuous⟩
          (collarBoundary y) := by
  obtain ⟨D, ⟨δ, hδ, hD⟩, ⟨KD⟩⟩ := exists_diffeomorph_collar_germ G hG
  obtain ⟨φ, ψ, hφ, hψ, sφ, sψ, hid, hid', left, right, h0, small⟩ := exists_stretchProfile hδ
  obtain ⟨E₁, h₁, ⟨H₁⟩⟩ := exists_collarStretch (y := y) hφ hψ sφ sψ hid hid' left right h0
  obtain ⟨E₂, h₂, ⟨H₂⟩⟩ := exists_collarStretch (y := y') hφ hψ sφ sψ hid hid' left right h0
  refine ⟨(E₁.trans D).trans E₂.symm, fun a ha => ?_, ?_⟩
  · change E₂.symm (D (E₁ (y.collar.toFun a))) = y'.collar.toFun a
    have hs : ((stretchPoint φ hφ a).1.2.2 : ℝ) ≤ δ := by
      rw [coe_stretchPoint]
      exact small _ ⟨a.1.2.2.2.1, ha⟩
    rw [h₁, hD _ hs, ← h₂, E₂.symm_apply_apply]
  have boundary : ∀ q ∈ collarBoundary y, D q ∈ collarBoundary y' := by
    rintro _ ⟨a, ha, rfl⟩
    change (a.1.2.2 : ℝ) = 0 at ha
    exact ⟨a, ha, (hD a (by rw [ha]; exact hδ.le)).symm⟩
  have first : (⟨fun q => D (E₁ q), D.continuous.comp E₁.continuous⟩ :
      C(y.manifold, y'.manifold)).HomotopicRel ⟨D, D.continuous⟩ (collarBoundary y) :=
    ContinuousMap.HomotopicRel.symm
      ⟨{ toFun := fun p => D (H₁ p)
         continuous_toFun := D.continuous.comp H₁.continuous
         map_zero_left := fun q => congrArg D (H₁.apply_zero q)
         map_one_left := fun q => congrArg D (H₁.apply_one q)
         prop' := fun t q hq => congrArg D (H₁.eq_fst t hq) }⟩
  have second : (⟨(E₁.trans D).trans E₂.symm, ((E₁.trans D).trans E₂.symm).continuous⟩ :
      C(y.manifold, y'.manifold)).HomotopicRel
        ⟨fun q => D (E₁ q), D.continuous.comp E₁.continuous⟩ (collarBoundary y) := by
    refine ⟨{ toFun := fun p => E₂.symm (H₂ (p.1, D (E₁ p.2)))
              continuous_toFun := E₂.symm.continuous.comp (H₂.continuous.comp
                (continuous_fst.prodMk (D.continuous.comp (E₁.continuous.comp continuous_snd))))
              map_zero_left := fun q => ?_
              map_one_left := fun q => ?_
              prop' := fun t q hq => ?_ }⟩
    · change E₂.symm (H₂ (0, D (E₁ q))) = E₂.symm (D (E₁ q))
      rw [H₂.apply_zero]
      rfl
    · change E₂.symm (H₂ (1, D (E₁ q))) = D (E₁ q)
      rw [H₂.apply_one]
      exact E₂.symm_apply_apply _
    · have e : E₁ q = q := (H₁.apply_one q).symm.trans (H₁.eq_fst 1 hq)
      have hm : D (E₁ q) ∈ collarBoundary y' := e.symm ▸ boundary q hq
      change E₂.symm (H₂ (t, D (E₁ q))) = E₂.symm (D (E₁ q))
      rw [H₂.eq_fst t hm]
      rfl
  exact (second.trans first).trans ⟨KD⟩

theorem sEquiv_of_eq_on_collarBoundary
    (G : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (k + n)⟯ y'.manifold)
    (hG : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) = 0 →
      G (y.collar.toFun a) = y'.collar.toFun a)
    (hm : (y'.map.comp ⟨G, G.continuous⟩).HomotopicRel y.map (collarBoundary y)) :
    SEquiv y y' := by
  obtain ⟨G', hG', ⟨K⟩⟩ := exists_diffeomorph_collar_eq G hG
  have first : (y'.map.comp ⟨G', G'.continuous⟩).HomotopicRel (y'.map.comp ⟨G, G.continuous⟩)
      (collarBoundary y) :=
    ⟨{ toFun := fun p => y'.map (K p)
       continuous_toFun := y'.map.continuous.comp K.continuous
       map_zero_left := fun x => congrArg y'.map (K.apply_zero x)
       map_one_left := fun x => congrArg y'.map (K.apply_one x)
       prop' := fun t x hx => congrArg y'.map (K.eq_fst t hx) }⟩
  refine ⟨G', hG', homotopicRel_halfCollar _ _ (fun a ha => ?_) (first.trans hm)⟩
  change y'.map (G' (y.collar.toFun a)) = y.map (y.collar.toFun a)
  rw [hG' a ha, y'.collar.map_toFun, y.collar.map_toFun]

theorem exists_diffeomorph_of_isHCobordism_of_side {p : ℕ} (hp : 4 ≤ p)
    {V V' : CompactManifold.{0} (manifoldModel (p + 1))}
    {B : CompactManifold.{0} (closedModel p)} (rc : RelativeCobordism V V' B)
    [ConnectedSpace rc.total] (hc : rc.IsHCobordism) (x : rc.total)
    (wh : Subsingleton (WhiteheadGroup (FundamentalGroup rc.total x))) {Z : Type*}
    [TopologicalSpace Z] (F : C(rc.total, Z))
    (hF : ∀ b t, F (rc.side (b, t)) = F (rc.lower (rc.boundary₀ b))) :
    ∃ G : V ≃ₘ⟮manifoldModel (p + 1), manifoldModel (p + 1)⟯ V',
      (∀ b, G (rc.boundary₀ b) = rc.boundary₁ b) ∧
        ∃ f g : C(V, Z), (∀ v, f v = F (rc.upper (G v))) ∧ (∀ v, g v = F (rc.lower v)) ∧
          f.HomotopicRel g (range rc.boundary₀) := by
  obtain ⟨Φ, h0, hs, h1⟩ := SmoothCobordism.sCobordism hp rc hc x wh
  have ex : ∀ v : V, ∃ v' : V', rc.upper v' = Φ (v, 1) := fun v => by
    have h : Φ (v, 1) ∈ range fun v => Φ (v, 1) := mem_range_self v
    rwa [h1] at h
  have ex' : ∀ v' : V', ∃ v : V, Φ (v, 1) = rc.upper v' := fun v' => by
    have h : rc.upper v' ∈ range rc.upper := mem_range_self v'
    rwa [← h1] at h
  choose g hg using ex
  choose gi hgi using ex'
  have inj := rc.upper_isSmoothEmbedding.isEmbedding.injective
  have left : LeftInverse gi g := fun v =>
    congrArg Prod.fst (Φ.injective ((hgi (g v)).trans (hg v)))
  have right : RightInverse gi g := fun v' => inj ((hg (gi v')).trans (hgi v'))
  have top : ContMDiff (manifoldModel (p + 1)) (cobordismModel (p + 1)) ∞
      fun v : V => Φ (v, 1) :=
    Φ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have gc : Continuous g := rc.upper_isSmoothEmbedding.isEmbedding.continuous_iff.2
    (top.continuous.congr fun v => (hg v).symm)
  have gs : ContMDiff (manifoldModel (p + 1)) (manifoldModel (p + 1)) ∞ g := fun v => by
    refine (ContMDiffAt.iff_comp_isImmersionAtOfComplement
      (rc.upper_isSmoothEmbedding.isImmersion.isImmersionOfComplement_complement (g v))).2
      ⟨gc.continuousAt, ?_⟩
    rw [show rc.upper ∘ g = fun v => Φ (v, 1) from funext hg]
    exact top v
  have gis : ContMDiff (manifoldModel (p + 1)) (manifoldModel (p + 1)) ∞ gi := by
    have h : gi = fun v' => (Φ.symm (rc.upper v')).1 := funext fun v' => by
      rw [← hgi v', Φ.symm_apply_apply]
    rw [h]
    exact contMDiff_fst.comp (Φ.symm.contMDiff.comp rc.upper_isSmoothEmbedding.contMDiff)
  have bdry : ∀ b, g (rc.boundary₀ b) = rc.boundary₁ b := fun b =>
    inj ((hg _).trans ((hs b 1).trans (rc.side_one b)))
  refine ⟨⟨⟨g, gi, left, right⟩, gs, gis⟩, bdry, ?_⟩
  have lc := rc.lower_isSmoothEmbedding.isEmbedding.continuous
  have uc := rc.upper_isSmoothEmbedding.isEmbedding.continuous
  refine ⟨F.comp ⟨fun v => rc.upper (g v), uc.comp gc⟩, F.comp ⟨rc.lower, lc⟩,
    fun _ => rfl, fun _ => rfl, ?_⟩
  refine ⟨{ toFun := fun q => F (Φ (q.2, unitInterval.symm q.1))
            continuous_toFun := F.continuous.comp (Φ.continuous.comp
              (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst)))
            map_zero_left := fun v => ?_
            map_one_left := fun v => ?_
            prop' := fun t v hv => ?_ }⟩
  · change F (Φ (v, unitInterval.symm 0)) = F (rc.upper (g v))
    rw [unitInterval.symm_zero, hg]
  · change F (Φ (v, unitInterval.symm 1)) = F (rc.lower v)
    rw [unitInterval.symm_one, h0]
  · obtain ⟨b, rfl⟩ := hv
    change F (Φ (rc.boundary₀ b, unitInterval.symm t)) = F (rc.upper (g (rc.boundary₀ b)))
    rw [hs, hF, bdry, ← rc.side_one, hF]

theorem subsingleton_whiteheadGroup_of_homotopyEquiv_target {X : Type} [TopologicalSpace X]
    (e : ContinuousMap.HomotopyEquiv X (Target k n)) (x : X) :
    Subsingleton (WhiteheadGroup (FundamentalGroup X x)) := by
  let := targetAction k n
  have cov := isQuotientCoveringMap_target k n
  obtain ⟨z, hz⟩ := cov.surjective (e.toFun x)
  let a : FreeAbelian n ≃* FundamentalGroup X x :=
    (MulOpposite.opMulEquiv.trans (cov.fundamentalGroupEquiv ⟨z, hz⟩).symm).trans
      (MulEquiv.ofBijective (FundamentalGroup.map e.toFun x)
        (SmoothCobordism.Slide.bijective_fundamentalGroup_map_of_homotopyEquiv e x)).symm
  let : CommGroup (FundamentalGroup X x) :=
    { (inferInstance : Group (FundamentalGroup X x)) with
      mul_comm := fun b c => by
        have h := congrArg a (mul_comm (a.symm b) (a.symm c))
        simpa only [map_mul, MulEquiv.apply_symm_apply] using h }
  refine ⟨fun b c => ?_⟩
  rw [WhiteheadGroup.eq_zero_of_mulEquiv a (WhiteheadGroup.freeAbelian_eq_zero n) b,
    WhiteheadGroup.eq_zero_of_mulEquiv a (WhiteheadGroup.freeAbelian_eq_zero n) c]

theorem Cobordism.sEquiv_of_zero (h : 5 ≤ k + n) (c : Cobordism y y')
    (hc : c.HasObstruction 0) : SEquiv y y' := by
  obtain ⟨j, h₁, h₂, a, ⟨P, hP, Q, hPQ, hQ⟩, h₀⟩ := hc
  have ha : a = 0 := (oddWall (FreeAbelian n) h₂).injective (h₀.symm.trans (map_zero _).symm)
  have hX := isPoincarePair_targetChain (j := k + 1) (n := n) (N := 2 * j) (by omega) (by omega)
  obtain ⟨R, hQR, e, hR⟩ := (Odd.hasInvariant_eq_zero_iff (k := j) (by omega) hX Q hQ).1 ha
  have hb := Normal.NormalBordant.trans hPQ hQR
  rw [hP] at hb
  obtain ⟨p, hp⟩ : ∃ p, k + n = p + 1 := ⟨k + n - 1, by omega⟩
  obtain ⟨V, V', d, d', B, rc, F, hcob, hl, hu, hs, hbd⟩ :=
    c.exists_hCobordism_of_normalBordant h₁ R.toNormalMap hb e hR hp
  obtain ⟨w, hw⟩ := y.isHomotopyEquiv
  obtain ⟨l, hl'⟩ := hcob.lower
  let E : ContinuousMap.HomotopyEquiv rc.total (Target k n) :=
    (l.symm.trans d.toHomeomorph.symm.toHomotopyEquiv).trans w
  have : PathConnectedSpace (Target k n) := by
    have : PathConnectedSpace (Disc k) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1).isPathConnected
        ⟨0, mem_closedBall_self zero_le_one⟩)
    infer_instance
  have : PathConnectedSpace rc.total := pathConnectedSpace_of_homotopyEquiv E
  obtain ⟨x⟩ : Nonempty rc.total := inferInstance
  obtain ⟨G, hG, f, g, hf, hg, ⟨H⟩⟩ := exists_diffeomorph_of_isHCobordism_of_side (by omega) rc
    hcob x (subsingleton_whiteheadGroup_of_homotopyEquiv_target E x) F hs
  let G₀ : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (k + n)⟯ y'.manifold :=
    (d.trans G).trans d'.symm
  have hG₀ : ∀ z, d' (G₀ z) = G (d z) := fun z => d'.apply_symm_apply _
  refine sEquiv_of_eq_on_collarBoundary G₀ (fun b hb0 => ?_) ?_
  · obtain ⟨q, hq, hq'⟩ := hbd b hb0
    refine d'.injective ?_
    change d' (G₀ (y.collar.toFun b)) = d' (y'.collar.toFun b)
    rw [hG₀, ← hq, hG, hq']
  · refine ⟨{ toFun := fun q => H (q.1, d q.2)
              continuous_toFun := H.continuous.comp
                (continuous_fst.prodMk (d.continuous.comp continuous_snd))
              map_zero_left := fun z => ?_
              map_one_left := fun z => ?_
              prop' := fun t z hz => ?_ }⟩
    · change H (0, d z) = y'.map (G₀ z)
      rw [H.apply_zero, hf, ← hG₀, hu]
    · change H (1, d z) = y.map z
      rw [H.apply_one, hg, hl]
    · obtain ⟨b, hb0, rfl⟩ := hz
      obtain ⟨q, hq, -⟩ := hbd b hb0
      change H (t, d (y.collar.toFun b)) = y'.map (G₀ (y.collar.toFun b))
      rw [H.eq_fst t ⟨q, hq⟩, hf, ← hG₀, hu]

theorem Cobordism.hasObstruction_zero_of_homotopyEquiv (h : 5 ≤ k + n) (he : Even (k + n))
    (c : Cobordism y y')
    (w : ContinuousMap.HomotopyEquiv c.data.2.manifold (Target (k + 1) n))
    (hw : ⇑w.toFun = c.data.2.map) : c.HasObstruction 0 := by
  obtain ⟨j, hj⟩ := he
  have h₁ : k + 1 + n = 2 * j + 1 := by omega
  obtain ⟨o, hf⟩ := c.exists_degreeOneData h h₁
  have hX := isPoincarePair_targetChain (j := k + 1) (n := n) (N := 2 * j) (by omega) (by omega)
  let P : Odd.DegreeOneNormalMap.{0} (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n)
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)) c.data.1.bundle j
      (targetChain (k + 1) n (2 * j)) :=
    { toNormalMap := h₁ ▸ c.normalMap, degreeOne := o, isFramingOrientation := hf }
  have cast : ∀ {a b : ℕ} (hab : a = b) (N : NormalMap.{0} c.data.1.bundle a),
      (∃ u : ContinuousMap.HomotopyEquiv N.manifold (Target (k + 1) n), ⇑u.toFun = N.map) →
      ∃ u : ContinuousMap.HomotopyEquiv (hab ▸ N : NormalMap.{0} c.data.1.bundle b).manifold
        (Target (k + 1) n), ⇑u.toFun = (hab ▸ N : NormalMap.{0} c.data.1.bundle b).map := by
    rintro a b rfl N hN
    exact hN
  obtain ⟨u, hu⟩ := cast h₁ c.normalMap ⟨w, hw⟩
  obtain ⟨θ, Q, hPQ, hQ⟩ := Odd.exists_hasObstruction (k := j) (by omega) hX P
  have hθ : θ = 0 := (Odd.hasInvariant_eq_zero_iff (k := j) (by omega) hX Q hQ).2
    ⟨P, Normal.NormalBordant.symm hPQ, u, hu⟩
  refine ⟨j, h₁, by omega, 0, ⟨P, rfl, Q, hPQ, hθ ▸ hQ⟩, (map_zero _).symm⟩

theorem Cobordism.of_sEquiv (h : 5 ≤ k + n) (he : Even (k + n)) (e : SEquiv y y') :
    ∃ c : Cobordism y y', c.HasObstruction 0 := by
  obtain ⟨c, w, hw⟩ := Cobordism.exists_homotopyEquiv_of_sEquiv y e
  exact ⟨c, c.hasObstruction_zero_of_homotopyEquiv h he w hw⟩

end Novikov.WallSurgery.Tori
