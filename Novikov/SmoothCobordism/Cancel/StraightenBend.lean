module

public import Novikov.SmoothCobordism.Cancel.StraightenOrient
import Novikov.SmoothCobordism.Cancel.Glue
import Novikov.SmoothCobordism.Slide.Critical
import Novikov.SmoothCobordism.Uniqueness
import Novikov.SmoothCobordism.Whitney.GlobalFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.SeparatedMap

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric MeasureTheory Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Cancel

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

namespace Ends

variable {ξ : f.GradientLikeField} {p q : c.total} {l m : ℕ} {a : ℝ} {L : f.Level a}
  (En : Ends ξ p q l m L)

def B0 : Set (ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) :=
  Ioo (-En.md.e0) (En.md.τ + En.md.e0) ×ˢ ball 0 En.boxRadius

theorem isOpen_B0 : IsOpen En.B0 :=
  isOpen_Ioo.prod isOpen_ball

theorem boxemb :
    ∀ (Ψ : ℝ → c.total → c.total),
      ContMDiff (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞ (uncurry Ψ) → (∀ y, Ψ 0 y = y) →
      (∀ s t y, Ψ s (Ψ t y) = Ψ (s + t) y) →
      (∀ y t, HasDerivAt (fun t => f (Ψ t y)) (En.md.κ (f (Ψ t y))) t) →
      ContMDiffOn 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) (cobordismModel (k + 1)) ∞
          (fun z => Ψ z.1 (En.gp (En.md.P z.2))) En.B0 ∧
        (∀ z ∈ En.B0, f (Ψ z.1 (En.gp (En.md.P z.2))) = En.md.c₁ + z.1) ∧
        InjOn (fun z => Ψ z.1 (En.gp (En.md.P z.2))) En.B0 ∧
        ∀ z ∈ En.B0, (show ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
            (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) (cobordismModel (k + 1))
            (fun z => Ψ z.1 (En.gp (En.md.P z.2))) z).IsInvertible := by
  set I := cobordismModel (k + 1) with hIdef
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have hm : l + m = k + 1 := En.dim
  set x := En.x
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gp : Model l m → c.total := En.gp
  set Op : Set (Model l m) := En.Op
  have hOpo : IsOpen Op := En.chart_p.isOpen
  have hgps : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gp Op := En.chart_p.smooth
  have hgpi : InjOn gp Op := En.chart_p.injOn
  have hgpinv : ∀ u ∈ Op, (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gp u).IsInvertible := En.chart_p.invertible
  set F : Model l m → ℝ := En.md.F with hF
  have hfgp : ∀ u ∈ Op, f (gp u) = F u := En.chart_p.value
  set c₁ := En.md.c₁
  set c₂ := En.md.c₂
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set κ : ℝ → ℝ := En.md.κ
  set h : c.total → ℝ := En.levelRate with hh
  have level_ode : ∀ (φ : ℝ → ℝ) (s0 lo hi : ℝ), lo ≤ 0 → 0 ≤ hi → c₁ - e0 ≤ s0 + lo →
      s0 + hi ≤ c₂ + e0 → (∀ t ∈ Icc lo hi, HasDerivAt φ (κ (φ t)) t) → φ 0 = s0 →
      ∀ t ∈ Icc lo hi, φ t = s0 + t := En.md.eq_add_of_hasDerivAt_κ
  set Θm : Model l m → ℝ → Model l m := En.md.flow
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  set rw₀ := En.boxRadius
  have hrw₀ : 0 < rw₀ := En.boxRadius_pos
  have hbox : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) rw₀, ‖w‖ < ρ / 2 ∧
      (∀ t ∈ Icc (-(τ + e0)) (τ + e0), ‖Θm (P w) t‖ < 10) ∧ (Θm (P w) τ).1 < 1 ∧
      1 - d < (Θm (P w) τ).1 ∧ ‖(Θm (P w) τ).2‖ < ρ / 2 := En.boxRadius_spec
  have gpsm : ∀ u ∈ Op, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gp u := fun u hu =>
    hgps.contMDiffAt (hOpo.mem_nhds hu)
  set B0 : Set (ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) := En.B0
  have hB0o : IsOpen B0 := En.isOpen_B0
  have boxemb : ∀ (Ψ : ℝ → c.total → c.total),
      ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry Ψ) → (∀ y, Ψ 0 y = y) →
      (∀ s t y, Ψ s (Ψ t y) = Ψ (s + t) y) →
      (∀ y t, HasDerivAt (fun t => f (Ψ t y)) (κ (f (Ψ t y))) t) →
      ContMDiffOn 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I ∞
          (fun z => Ψ z.1 (gp (P z.2))) B0 ∧
        (∀ z ∈ B0, f (Ψ z.1 (gp (P z.2))) = c₁ + z.1) ∧
        InjOn (fun z => Ψ z.1 (gp (P z.2))) B0 ∧
        ∀ z ∈ B0, (show ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
            (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I
            (fun z => Ψ z.1 (gp (P z.2))) z).IsInvertible := by
    intro Ψ Ψs Ψ0 Ψg Ψd
    have mem : ∀ z ∈ B0, ‖z.2‖ < ρ / 2 := fun z hz => (hbox _ hz.2).1
    have sm : ∀ z ∈ B0, ContMDiffAt
        𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I ∞
        (fun z => Ψ z.1 (gp (P z.2))) z := by
      intro z hz
      obtain ⟨p1, -, p3, -⟩ := Pfacts z.2 (mem z hz)
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I ∞
          (fun z => gp (P z.2)) z := by
        have h2 : ContMDiffAt 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))
            𝓘(ℝ, Model l m) ∞ (fun z => P z.2) z :=
          (ContDiffAt.comp (f := Prod.snd) z p3 contDiffAt_snd).contMDiffAt
        exact ContMDiffAt.comp (g := gp) (f := fun z : ℝ × (EuclideanSpace ℝ (Fin l) ×
          EuclideanSpace ℝ (Fin m)) => P z.2) z (gpsm _ p1) h2
      have h3 : ContMDiffAt 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))
          𝓘(ℝ) ∞ (fun z => z.1) z := contDiffAt_fst.contMDiffAt
      exact (Ψs.contMDiffAt).comp z (h3.prodMk h1)
    have lev : ∀ z ∈ B0, f (Ψ z.1 (gp (P z.2))) = c₁ + z.1 := by
      intro z hz
      obtain ⟨p1, p2, -⟩ := Pfacts z.2 (mem z hz)
      have h3 : f (gp (P z.2)) = c₁ := (hfgp _ p1).trans p2
      have h4 := level_ode (fun t => f (Ψ t (gp (P z.2)))) c₁ (min z.1 0) (max z.1 0)
        (min_le_right _ _) (le_max_right _ _) (by
          rcases le_total z.1 0 with h | h
          · rw [min_eq_left h]
            linarith [hz.1.1]
          · rw [min_eq_right h]
            linarith) (by
          rcases le_total z.1 0 with h | h
          · rw [max_eq_right h]
            linarith [c12]
          · rw [max_eq_left h]
            linarith [hz.1.2, c12]) (fun s _ => Ψd _ s) (by rw [Ψ0, h3])
        z.1 ⟨min_le_left _ _, le_max_left _ _⟩
      exact h4
    have Ψinj : ∀ t y y', Ψ t y = Ψ t y' → y = y' := fun t y y' h => by
      have := congrArg (Ψ (-t)) h
      rwa [Ψg, Ψg, neg_add_cancel, Ψ0, Ψ0] at this
    refine ⟨fun z hz => (sm z hz).contMDiffWithinAt, lev, fun z hz z' hz' h => ?_,
      fun z hz => ?_⟩
    · have ht : z.1 = z'.1 := by
        have := congrArg f h
        simp only [lev z hz, lev z' hz'] at this
        exact add_left_cancel this
      have h2 : gp (P z.2) = gp (P z'.2) := by
        refine Ψinj z.1 _ _ ?_
        change Ψ z.1 (gp (P z.2)) = Ψ z'.1 (gp (P z'.2)) at h
        rw [← ht] at h
        exact h
      have h3 := hgpi (Pfacts z.2 (mem z hz)).1 (Pfacts z'.2 (mem z' hz')).1 h2
      exact Prod.ext ht (show (P z.2).2 = (P z'.2).2 from congrArg Prod.snd h3)
    · set G : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → c.total :=
        fun z => Ψ z.1 (gp (P z.2)) with hG
      set D : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
          (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
        mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I G z with hD
      have hGd : MDifferentiableAt
          𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I G z :=
        (sm z hz).mdifferentiableAt (by simp)
      have inj : Injective D := by
        refine (injective_iff_map_eq_zero D).mpr fun w hw => ?_
        have h1 : w.1 = 0 := by
          have hfd : MDifferentiableAt I 𝓘(ℝ) f (G z) := (f.contMDiff _).mdifferentiableAt (by simp)
          have h2 := mfderiv_comp z hfd hGd
          have e : (f.toFun ∘ G) =ᶠ[𝓝 z] fun z => c₁ + z.1 := by
            filter_upwards [hB0o.mem_nhds hz] with y hy using lev y hy
          have e' : mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) 𝓘(ℝ)
              (f.toFun ∘ G) z = ContinuousLinearMap.fst ℝ ℝ _ := by
            rw [e.mfderiv_eq, mfderiv_eq_fderiv]
            exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_add c₁).fderiv
          have h3 := DFunLike.congr_fun (e'.symm.trans h2) w
          change w.1 = mfderiv I 𝓘(ℝ) f (G z) (D w) at h3
          rw [h3, hw]
          exact map_zero _
        have h2 : w = (0, w.2) := Prod.ext h1 rfl
        have h3 : D (0, w.2) = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) I
            (fun y => Ψ z.1 (gp (P y))) z.2 w.2 := by
          have h4 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))
              𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))
              (fun y => (z.1, y)) z.2 (ContinuousLinearMap.inr ℝ ℝ _) :=
            (hasFDerivAt_prodMk_right z.1 z.2).hasMFDerivAt
          have h5 := (show HasMFDerivAt
            𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I G (z.1, z.2) D
            from hGd.hasMFDerivAt).comp z.2 h4
          exact (DFunLike.congr_fun h5.mfderiv w.2).symm
        obtain ⟨p1, -, p3, -⟩ := Pfacts z.2 (mem z hz)
        have dP : HasFDerivAt P (fderiv ℝ P z.2) z.2 := (p3.differentiableAt (by simp)).hasFDerivAt
        have d1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) I
            (gp ∘ P) z.2 := ((gpsm _ p1).comp z.2 p3.contMDiffAt).mdifferentiableAt (by simp)
        have d2 : ∀ t, MDifferentiable I I (Ψ t) := fun t =>
          (show ContMDiff I I ∞ (Ψ t) from Ψs.comp (contMDiff_const.prodMk contMDiff_id)
            ).mdifferentiable (by simp)
        have c1 := mfderiv_comp z.2 (d2 z.1 _) d1
        have c2 := mfderiv_comp z.2 (I' := 𝓘(ℝ, Model l m))
          ((gpsm _ p1).mdifferentiableAt (by simp)) dP.differentiableAt.mdifferentiableAt
        have injP : Injective (fderiv ℝ P z.2) := by
          have h1 : HasFDerivAt (fun y => (P y).2)
              ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))
                ).comp (fderiv ℝ P z.2)) z.2 := dP.snd
          have h2 : HasFDerivAt (fun y => (P y).2) (ContinuousLinearMap.id ℝ _) z.2 :=
            hasFDerivAt_id z.2
          intro a b hab
          have e := h1.unique h2
          have ea := DFunLike.congr_fun e a
          have eb := DFunLike.congr_fun e b
          change (fderiv ℝ P z.2 a).2 = a at ea
          change (fderiv ℝ P z.2 b).2 = b at eb
          rw [← ea, ← eb, hab]
        have injΨ : ∀ y, Injective (mfderiv I I (Ψ z.1) y) := by
          intro y a b hab
          have h1 := mfderiv_comp y (d2 (-z.1) _) (d2 z.1 y)
          rw [show Ψ (-z.1) ∘ Ψ z.1 = id from funext fun x => by
            change Ψ (-z.1) (Ψ z.1 x) = x
            rw [Ψg, neg_add_cancel, Ψ0], mfderiv_id] at h1
          have ea := DFunLike.congr_fun h1 a
          have eb := DFunLike.congr_fun h1 b
          exact ea.trans ((congrArg _ hab).trans eb.symm)
        have h6 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) I
            (Ψ z.1 ∘ (gp ∘ P)) z.2 w.2 = 0 := by
          change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) I
            (fun y => Ψ z.1 (gp (P y))) z.2 w.2 = 0
          rw [← h3, ← h2]
          exact hw
        rw [c1] at h6
        have h7 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) I
            (gp ∘ P) z.2 w.2 = 0 := injΨ _ (h6.trans (map_zero _).symm)
        rw [c2, mfderiv_eq_fderiv] at h7
        obtain ⟨e, he⟩ := hgpinv _ p1
        have h8 : fderiv ℝ P z.2 w.2 = 0 := by
          refine e.injective ?_
          have e' := DFunLike.congr_fun he
          exact (e' _).trans (h7.trans (map_zero e).symm)
        have h9 : w.2 = 0 := injP (h8.trans (map_zero _).symm)
        exact h2.trans (Prod.ext rfl h9)
      have hdim : finrank ℝ (ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) =
          finrank ℝ ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) := by
        rw [finrank_prod, finrank_prod, finrank_prod, finrank_self, finrank_euclideanSpace_fin,
          finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_fin_fun]
        omega
      refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap inj hdim
        ).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  exact boxemb

structure Bend (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) (U : Set c.total) where
  R : ℝ
  ρs : ℝ
  J : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)
  I : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)
  ξ₁ : f.GradientLikeField
  Θ₁ : ℝ → c.total → c.total
  R_pos : 0 < R
  ρs_pos : 0 < ρs
  ρs_lt : ρs < En.boxRadius
  good : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ρs →
    ‖w‖ < En.boxRadius ∧ ‖w‖ < En.md.ρ / 2 ∧
    En.levelFlow En.md.τ (En.gp (En.md.P w)) = En.gr Al Bm (En.md.Q (En.hh₁ Al Bm w)) ∧
    En.kk₁ Al Bm (En.hh₁ Al Bm w) = w ∧
    ‖En.k' (En.hh₁ Al Bm w)‖ < R ∧ En.h' (En.k' (En.hh₁ Al Bm w)) = En.hh₁ Al Bm w ∧
    ‖En.hh₁ Al Bm w‖ < En.md.ρ / 2 ∧ ∀ t ∈ Icc (0 : ℝ) En.md.τ, En.box (t, w) ∈ U
  norm_J : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ρs → ‖J w‖ ≤ ρs
  J_zero : J 0 = 0
  I_zero : I 0 = 0
  I_J : ∀ w, I (J w) = w
  J_eventually : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)), J w = En.jm Al Bm w
  no_intersection : ∀ x : EuclideanSpace ℝ (Fin l), ‖x‖ < R → (I (En.jm Al Bm (x, 0))).1 = 0 → x = 0
  rate_eq : ∀ x, Rearrange.rate ξ₁ x = Rearrange.rate ξ x
  off : ∀ x ∉ En.box '' (Icc (En.md.τ / 4) (3 * En.md.τ / 4) ×ˢ closedBall 0 ρs),
    ξ₁.toFun x = ξ.toFun x
  Θ₁_zero : ∀ y, Θ₁ 0 y = y
  Θ₁_add : ∀ s t y, Θ₁ s (Θ₁ t y) = Θ₁ (s + t) y
  Θ₁_smooth : ContMDiff (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞ (uncurry Θ₁)
  Θ₁_curve : ∀ y, IsMIntegralCurve (fun t => Θ₁ t y) (Rearrange.scaled ξ₁ En.levelRate)
  Θ₁_low : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ρs → ∀ t ∈ Ioo (-En.md.e0) (En.md.τ + En.md.e0),
    t ≤ En.md.τ / 4 → Θ₁ t (En.gp (En.md.P w)) = En.box (t, w)
  Θ₁_high : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ρs → ∀ t ∈ Ioo (-En.md.e0) (En.md.τ + En.md.e0),
    3 * En.md.τ / 4 ≤ t → Θ₁ t (En.gp (En.md.P w)) = En.box (t, J w)
  Θ₁_mem : ∀ t ∈ Icc (0 : ℝ) En.md.τ, Θ₁ t (En.gp (En.md.P 0)) ∈ U

theorem exists_bend (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (hdet : 0 < LinearMap.det (fderiv ℝ (En.jm Al Bm) 0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))))
    (hblock : 0 < LinearMap.det (blockP (fderiv ℝ (En.jm Al Bm) 0) :
      EuclideanSpace ℝ (Fin l) →ₗ[ℝ] EuclideanSpace ℝ (Fin l)))
    {U : Set c.total} (hU : IsOpen U) (htraj : ξ.trajectory p q ⊆ U)
    (hUs : Disjoint U (range c.side)) :
    Nonempty (En.Bend Al Bm U) := by
  set I := cobordismModel (k + 1) with hIdef
  obtain ⟨hpc, hip⟩ := En.hp
  obtain ⟨hqc, hiq⟩ := En.hq
  have hpq : f p < f q := En.hpq
  have hfp0 : 0 < f p := En.hfp0
  have hfq1 : f q < 1 := En.hfq1
  have nocrit : ∀ y, f p < f y → f y < f q → y ∉ f.criticalPoints := En.nocrit
  have hm : l + m = k + 1 := En.dim
  set x := En.x
  set x0 := L.incl x with hx0def
  have hx : L.incl ⁻¹' ξ.rightHandSet p ∩ L.incl ⁻¹' ξ.leftHandSet q = {x} := En.hx
  have hxS : x ∈ L.incl ⁻¹' ξ.rightHandSet p ∩ L.incl ⁻¹' ξ.leftHandSet q := by
    rw [hx]
    rfl
  have hx0R : x0 ∈ ξ.rightHandSet p := hxS.1
  have hx0L : x0 ∈ ξ.leftHandSet q := hxS.2
  have hfx0 : f x0 = a := En.value_x
  set d := En.d
  have hd0 : 0 < d := En.d_pos
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  have hρd : ρ < d := En.md.ρ_lt
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  set gp : Model l m → c.total := En.gp
  set Op : Set (Model l m) := En.Op
  set Oq : Set (Model l m) := En.Oq
  have hOpo : IsOpen Op := En.chart_p.isOpen
  have hgps : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gp Op := En.chart_p.smooth
  set F : Model l m → ℝ := En.md.F with hF
  have hfgp : ∀ u ∈ Op, f (gp u) = F u := En.chart_p.value
  set c₁ := En.md.c₁
  have hc₁ : c₁ = f p + ρ ^ 2 := rfl
  set c₂ := En.md.c₂
  have hc₂ : c₂ = f q - ρ ^ 2 := rfl
  have hc1a : c₁ < a := En.c₁_lt
  have hac2 : a < c₂ := En.lt_c₂
  set τ := En.md.τ
  have hτ0 : 0 < τ := En.md.τ_pos
  set e0 := En.md.e0
  have he00 : 0 < e0 := En.md.e0_pos
  set κ : ℝ → ℝ := En.md.κ
  have κ1 : ∀ t ∈ Icc (c₁ - e0) (c₂ + e0), κ t = 1 := En.md.κ_eq_one
  have rate_pos' : ∀ y, κ (f y) ≠ 0 → 0 < Rearrange.rate ξ y := En.rate_pos_of_κ_ne_zero
  set h : c.total → ℝ := En.levelRate with hh
  have hsm : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ h := En.contMDiff_levelRate
  have hmul : ∀ y, h y * Rearrange.rate ξ y = κ (f y) := En.levelRate_mul_rate
  have h01 : ∀ y, f y = 0 ∨ f y = 1 → h y = 0 := En.levelRate_eq_zero_of_boundary
  set Y : Π y : c.total, TangentSpace (cobordismModel (k + 1)) y := Rearrange.scaled ξ h
  set Θ : ℝ → c.total → c.total := En.levelFlow
  have Θs : ContMDiff (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞ (uncurry Θ) :=
    En.contMDiff_levelFlow
  have Θ0 : ∀ y, Θ 0 y = y := En.levelFlow_zero
  have Θg : ∀ s t y, Θ s (Θ t y) = Θ (s + t) y := En.levelFlow_levelFlow
  have Θi : ∀ y, IsMIntegralCurve (fun t => Θ t y) Y := En.isMIntegralCurve_levelFlow
  have Θc : Continuous (uncurry Θ) := En.continuous_levelFlow
  have Θd : ∀ y t, HasDerivAt (fun t => f (Θ t y)) (κ (f (Θ t y))) t := En.hasDerivAt_value_levelFlow
  set Φ := Rearrange.flow ξ
  have Φg : ∀ s t y, Φ s (Φ t y) = Φ (s + t) y := Rearrange.flow_flow ξ
  have band : ∀ y, f y ∈ Icc c₁ c₂ → f y ∈ Ioo (0 : ℝ) 1 ∧ f y ∈ Icc (c₁ - e0) (c₂ + e0) ∧
      κ (f y) = 1 := En.band
  have Θorbit : ∀ y t, f y ∈ Icc c₁ c₂ → f y + t ∈ Icc c₁ c₂ → ∃ s, Θ t y = Φ s y :=
    En.exists_levelFlow_eq_flow
  have flowR : ∀ y t, f y ∈ Ioo (0 : ℝ) 1 → y ∈ ξ.rightHandSet p → Φ t y ∈ ξ.rightHandSet p :=
    fun y t hy hr => mem_rightHandSet_flow ξ En.hpc hy hr t
  have flowL : ∀ y t, f y ∈ Ioo (0 : ℝ) 1 → y ∈ ξ.leftHandSet q → Φ t y ∈ ξ.leftHandSet q :=
    fun y t hy hl => mem_leftHandSet_flow ξ En.hqc hy hl t
  have hx0band : f x0 ∈ Icc c₁ c₂ := En.value_x_mem
  set Θm : Model l m → ℝ → Model l m := En.md.flow
  have Θm0 : ∀ u, Θm u 0 = u := En.md.flow_zero
  have Θmc : Continuous (uncurry Θm) := En.md.continuous_flow
  have Θmg : ∀ u s t, Θm (Θm u s) t = Θm u (s + t) := En.md.flow_flow
  have model_level : ∀ u t, F u ∈ Icc (c₁ - e0) (c₂ + e0) → F u + t ∈ Icc (c₁ - e0) (c₂ + e0) →
      (∀ s ∈ uIcc 0 t, ‖Θm u s‖ ≤ 10) → F (Θm u t) = F u + t := En.md.F_flow
  have axis_norm : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t, ‖Θm (s, 0) t‖ < 5 := En.md.norm_flow_axis_lt
  have h1ρI : 1 - ρ ∈ Ioo (0 : ℝ) 1 := En.md.one_sub_ρ_mem_Ioo
  have Fρ : F (ρ, 0) = c₁ := En.md.F_start
  have c1band : c₁ ∈ Icc (c₁ - e0) (c₂ + e0) := En.md.c₁_mem_band
  have c2band : c₂ ∈ Icc (c₁ - e0) (c₂ + e0) := En.md.c₂_mem_band
  have c12 : c₁ + τ = c₂ := En.md.c₁_add_τ
  have axis_τ : Θm (ρ, 0) τ = (1 - ρ, 0) := En.md.flow_start_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have Pc : Continuous P := En.md.continuous_P
  have Qc : Continuous Q := En.md.continuous_Q
  have P0 : P 0 = (ρ, 0) := En.md.P_zero
  have Q0' : Q 0 = (1 - ρ, 0) := En.md.Q_zero
  have levelP : ∀ u : Model l m, F u = c₁ → 0 < u.1 → u.1 ≤ d → u = P u.2 := En.md.eq_P
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  have Qfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      Q w ∈ Oq ∧ F (Q w) = c₂ ∧ ContDiffAt ℝ ∞ Q w := En.Q_facts
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))‖ < ρ / 2 := by
    rw [norm_zero]
    linarith
  have hy0O : (ρ, 0) ∈ Op := P0 ▸ (Pfacts 0 hn0).1
  have fy0 : f (gp (ρ, 0)) = c₁ := (hfgp _ hy0O).trans Fρ
  have y0Θ : gp (ρ, 0) = Θ (c₁ - a) x0 := En.gp_eq_levelFlow
  set rw₀ := En.boxRadius
  have hrw₀ : 0 < rw₀ := En.boxRadius_pos
  have nhds0 : ∀ r : ℝ, 0 < r → ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)), w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) r := fun _ hr =>
    Metric.ball_mem_nhds _ hr
  have gpsm : ∀ u ∈ Op, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gp u := fun u hu =>
    hgps.contMDiffAt (hOpo.mem_nhds hu)
  set hh₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.hh
  set kk₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.kk
  have hhs : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), ContDiffAt ℝ ∞ hh₀ w := En.hh_smooth
  have hhc : ContinuousAt hh₀ 0 := hhs.self_of_nhds.continuousAt
  have hk : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), hh₀ (kk₀ w) = w := En.hh_kk
  set Tm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := turn Al Bm
  set gr : Model l m → c.total := En.gr Al Bm
  set hh₁ : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.hh₁ Al Bm
  set kk₁ : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.kk₁ Al Bm
  have fwd1 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      Θ τ (gp (P w)) = gr (Q (hh₁ w)) := En.box_eq_gr Al Bm
  have kh1 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      kk₁ (hh₁ w) = w := En.kk₁_hh₁ Al Bm
  have hh10 : hh₁ 0 = 0 := En.hh₁_zero Al Bm
  set h' : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.h'
  set k' : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.k'
  have k'c : Continuous k' := En.continuous_k'
  have k'0 : k' 0 = 0 := En.k'_zero
  set jm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.jm Al Bm
  have jm0 : jm 0 = 0 := En.jm_zero Al Bm
  set B0 : Set (ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) := En.B0
  have hB0o : IsOpen B0 := En.isOpen_B0
  have boxemb : ∀ (Ψ : ℝ → c.total → c.total),
      ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry Ψ) → (∀ y, Ψ 0 y = y) →
      (∀ s t y, Ψ s (Ψ t y) = Ψ (s + t) y) →
      (∀ y t, HasDerivAt (fun t => f (Ψ t y)) (κ (f (Ψ t y))) t) →
      ContMDiffOn 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I ∞
          (fun z => Ψ z.1 (gp (P z.2))) B0 ∧
        (∀ z ∈ B0, f (Ψ z.1 (gp (P z.2))) = c₁ + z.1) ∧
        InjOn (fun z => Ψ z.1 (gp (P z.2))) B0 ∧
        ∀ z ∈ B0, (show ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
            (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I
            (fun z => Ψ z.1 (gp (P z.2))) z).IsInvertible := En.boxemb
  have jms := En.contDiffAt_jm Al Bm
  obtain ⟨Uj, hUj, hUjo, h0Uj⟩ := _root_.eventually_nhds_iff.mp jms
  obtain ⟨R, hR, h56⟩ := exists_local_isotopy (P := EuclideanSpace ℝ (Fin l))
    (Q := EuclideanSpace ℝ (Fin m)) jm hUjo h0Uj
    (fun w hw => (hUj w hw).contDiffWithinAt) jm0 hdet hblock
  set E : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → c.total := fun z =>
    Θ z.1 (gp (P z.2)) with hEd
  have hEU : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      ∀ t ∈ Icc (0 : ℝ) τ, E (t, w) ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) × ℝ =>
        E (z.2, z.1)) (0, t) := by
      have h1 : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) × ℝ =>
          gp (P z.1)) (0, t) :=
        ContinuousAt.comp (f := fun z : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) × ℝ =>
          z.1) (g := fun w => gp (P w))
          ((gpsm _ (Pfacts 0 hn0).1).continuousAt.comp_of_eq Pc.continuousAt rfl)
          continuousAt_fst
      exact Θc.continuousAt.comp (continuousAt_snd.prodMk h1)
    refine hc.preimage_mem_nhds (hU.mem_nhds ?_)
    have h1 : E (t, 0) ∈ ξ.trajectory p q := by
      have hfy : f (gp (ρ, 0)) ∈ Icc c₁ c₂ := fy0.symm ▸ ⟨le_rfl, (hc1a.trans hac2).le⟩
      have hft : f (gp (ρ, 0)) + t ∈ Icc c₁ c₂ := by
        rw [fy0]
        exact ⟨by linarith [ht.1], by linarith [ht.2, c12]⟩
      obtain ⟨s', hs'⟩ := Θorbit (gp (ρ, 0)) t hfy hft
      obtain ⟨s'', hs''⟩ := Θorbit x0 (c₁ - a) hx0band (by
        rw [hfx0, show a + (c₁ - a) = c₁ by ring]
        exact ⟨le_rfl, (hc1a.trans hac2).le⟩)
      have e : E (t, 0) = Φ (s' + s'') x0 := by
        change Θ t (gp (P 0)) = _
        rw [P0, hs', y0Θ, hs'', Φg]
      have hx01 : f x0 ∈ Ioo (0 : ℝ) 1 := (band x0 hx0band).1
      rw [e]
      exact Or.inr (Or.inr ⟨flowR _ _ hx01 hx0R, flowL _ _ hx01 hx0L⟩)
    exact htraj h1
  have hgood : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      ‖w‖ < rw₀ ∧ ‖w‖ < ρ / 2 ∧ Θ τ (gp (P w)) = gr (Q (hh₁ w)) ∧ kk₁ (hh₁ w) = w ∧
      ‖k' (hh₁ w)‖ < R ∧ h' (k' (hh₁ w)) = hh₁ w ∧ ‖hh₁ w‖ < ρ / 2 ∧
      ∀ t ∈ Icc (0 : ℝ) τ, E (t, w) ∈ U := by
    have hh1c : ContinuousAt hh₁ 0 := Tm.symm.continuous.continuousAt.comp hhc
    have h1 : Tendsto hh₁ (𝓝 0) (𝓝 0) := by
      have h := hh1c.tendsto
      rwa [hh10] at h
    have h2 : Tendsto (fun w => k' (hh₁ w)) (𝓝 0) (𝓝 0) := by
      have h := (k'c.tendsto 0).comp h1
      rwa [k'0] at h
    have h'k' : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
        h' (k' w) = w := by
      have hk'P : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
          Θm (Q w) (-τ) = P (k' w) := by
        have h3 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
            (∀ s ∈ Icc (-τ) 0, ‖Θm (Q w) s‖ < 10) := by
          refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
          have hc : Continuous fun z : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) × ℝ =>
              ‖Θm (Q z.1) z.2‖ := (Θmc.comp ((Qc.comp continuous_fst).prodMk continuous_snd)).norm
          refine hc.continuousAt.eventually_lt_const ?_
          change ‖Θm (Q 0) s‖ < 10
          rw [Q0']
          exact (axis_norm _ h1ρI s).trans (by norm_num)
        have h4 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
            0 < (Θm (Q w) (-τ)).1 ∧ (Θm (Q w) (-τ)).1 < d := by
          have hc : Continuous fun w => (Θm (Q w) (-τ)).1 :=
            continuous_fst.comp (Θmc.comp (Qc.prodMk continuous_const))
          have e : (Θm (Q 0) (-τ)).1 = ρ := by
            rw [Q0', ← axis_τ, Θmg, add_neg_cancel, Θm0]
          refine (hc.continuousAt.eventually_const_lt ?_).and
            (hc.continuousAt.eventually_lt_const ?_)
          · change 0 < (Θm (Q 0) (-τ)).1
            rw [e]
            exact hρ0
          · change (Θm (Q 0) (-τ)).1 < d
            rw [e]
            exact hρd
        filter_upwards [h3, h4, nhds0 _ (half_pos hρ0)] with w h3 h4 hw
        have hn : ‖w‖ < ρ / 2 := mem_ball_zero_iff.mp hw
        have hF : F (Θm (Q w) (-τ)) = c₁ := by
          have e := (Qfacts w hn).2.1
          have he : F (Q w) + -τ = c₁ := by
            rw [e, ← c12]
            ring
          rw [model_level (Q w) (-τ) (e.symm ▸ c2band) (he.symm ▸ c1band) (fun s hs => ?_), he]
          rw [uIcc_of_ge (neg_nonpos.mpr hτ0.le)] at hs
          exact (h3 s hs).le
        exact levelP _ hF h4.1 h4.2.le
      filter_upwards [hk'P] with w hw
      change (Θm (P (k' w)) τ).2 = w
      rw [← hw, Θmg, neg_add_cancel, Θm0]
      rfl
    have h3 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
        ‖k' (hh₁ w)‖ < R := by
      filter_upwards [h2.eventually (nhds0 R hR)] with w hw
      exact mem_ball_zero_iff.mp hw
    have h4 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
        ‖hh₁ w‖ < ρ / 2 := by
      filter_upwards [h1.eventually (nhds0 _ (half_pos hρ0))] with w hw
      exact mem_ball_zero_iff.mp hw
    filter_upwards [nhds0 _ hrw₀, nhds0 _ (half_pos hρ0), fwd1, kh1, h3, h1.eventually h'k', h4,
      hEU] with w a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨mem_ball_zero_iff.mp a1, mem_ball_zero_iff.mp a2, a3, a4, a5, a6, a7, a8⟩
  obtain ⟨ρ₁, hρ₁, hg1⟩ := Metric.eventually_nhds_iff.mp hgood
  set ρs := ρ₁ / 2 with hρs
  have hρs0 : 0 < ρs := half_pos hρ₁
  have good : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ρs →
      ‖w‖ < rw₀ ∧ ‖w‖ < ρ / 2 ∧ Θ τ (gp (P w)) = gr (Q (hh₁ w)) ∧ kk₁ (hh₁ w) = w ∧
      ‖k' (hh₁ w)‖ < R ∧ h' (k' (hh₁ w)) = hh₁ w ∧ ‖hh₁ w‖ < ρ / 2 ∧
      ∀ t ∈ Icc (0 : ℝ) τ, E (t, w) ∈ U := fun w hw =>
    hg1 (by
      rw [dist_zero_right]
      exact hw.trans_lt (half_lt_self hρ₁))
  have hρsr : ρs < rw₀ := by
    have h := (good (ρs • 0) (by rw [smul_zero, norm_zero]; exact hρs0.le)).1
    by_contra hc
    have : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ = ρs → False :=
      fun w hw => hc (hw ▸ (good w hw.le).1)
    by_cases hl0 : l = 0
    · have hm0 : m ≠ 0 := by omega
      refine this (0, ρs • EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hm0⟩ 1) ?_
      rw [Prod.norm_def, norm_zero, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg hρs0.le, max_eq_right hρs0.le]
    · refine this (ρs • EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hl0⟩ 1, 0) ?_
      rw [Prod.norm_def, norm_zero, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg hρs0.le, max_eq_left hρs0.le]
  obtain ⟨Iso, hIso, hNoInt⟩ := h56 ρs hρs0
  obtain ⟨Jso, hJI, hIJ⟩ := Iso.exists_reverse hρs0.le
  have Jj : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      Jso.map w = jm w := by
    filter_upwards [hIso] with w hw
    have := hJI (jm w)
    rwa [hw] at this
  have J0 : Jso.map 0 = 0 := by
    rw [Jj.self_of_nhds, jm0]
  have I0 : Iso.map 0 = 0 := by
    have := hIso.self_of_nhds
    rwa [jm0] at this
  set β : ℝ → ℝ := fun t => Real.smoothTransition (2 * t / τ - 1 / 2) with hβ
  have βs : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)
  have β0 : ∀ t ≤ τ / 4, β t = 0 := by
    intro t ht
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : 2 * t / τ ≤ 1 / 2 := by
      rw [div_le_iff₀ hτ0]
      linarith
    linarith
  have β1 : ∀ t, 3 * τ / 4 ≤ t → β t = 1 := by
    intro t ht
    refine Real.smoothTransition.one_of_one_le ?_
    have : 3 / 2 ≤ 2 * t / τ := by
      rw [le_div_iff₀ hτ0]
      linarith
    linarith
  have β' : ∀ t, deriv β t ≠ 0 → t ∈ Icc (τ / 4) (3 * τ / 4) := by
    intro t ht
    by_contra h
    refine ht ?_
    rcases not_and_or.mp h with h | h
    · have e : β =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (lt_of_not_ge h)] with s hs
        exact β0 s (le_of_lt hs)
      rw [e.deriv_eq, deriv_const]
    · have e : β =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with s hs
        exact β1 s (le_of_lt hs)
      rw [e.deriv_eq, deriv_const]
  obtain ⟨Es, Elev, Einj, Einv⟩ := boxemb Θ Θs Θ0 Θg Θd
  set Wf : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →
      ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := fun z =>
    (0, deriv β z.1 • Jso.field (β z.1, z.2)) with hWf
  have Wfs : ContDiff ℝ ∞ Wf :=
    contDiff_const.prodMk ((((contDiff_infty_iff_deriv.mp βs).2).comp contDiff_fst).smul
      (Jso.contDiff_field.comp ((βs.comp contDiff_fst).prodMk contDiff_snd)))
  set K : Set (ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) :=
    Icc (τ / 4) (3 * τ / 4) ×ˢ closedBall 0 ρs with hKd
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKB : K ⊆ B0 := prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (closedBall_subset_ball hρsr)
  have WfK : ∀ z ∉ K, Wf z = 0 := by
    intro z hz
    refine Prod.ext rfl ?_
    change deriv β z.1 • Jso.field (β z.1, z.2) = 0
    by_contra h
    refine hz ⟨β' _ (left_ne_zero_of_smul h), mem_closedBall_zero_iff.mpr ?_⟩
    exact (Jso.field_supp _ _ (right_ne_zero_of_smul h)).2
  obtain ⟨Z, Zs, Z0', ZE⟩ := exists_pushforward hB0o Einj Es Einv Wfs hK hKB WfK
  have EKf : ∀ x ∈ E '' K, c₁ + τ / 4 ≤ f x ∧ f x ≤ c₂ - τ / 4 := by
    rintro _ ⟨z, hz, rfl⟩
    have h := Elev z (hKB hz)
    change f (E z) = c₁ + z.1 at h
    rw [h]
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2, c12]⟩
  have EKU : E '' K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (good z.2 (mem_closedBall_zero_iff.mp hz.2)).2.2.2.2.2.2.2 z.1
      ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have EKc : IsClosed (E '' K) :=
    (hK.image_of_continuousOn (Es.continuousOn.mono hKB)).isClosed
  have dfZ : ∀ x, (show ℝ from mfderiv I 𝓘(ℝ) f x (Z x)) = 0 := by
    intro x
    by_cases hx : x ∈ E '' K
    swap
    · rw [Z0' x hx]
      exact map_zero _
    obtain ⟨z, hz, rfl⟩ := hx
    have hzB := hKB hz
    rw [ZE z hzB]
    have hEd : MDifferentiableAt
        𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I E z :=
      (Es.contMDiffAt (hB0o.mem_nhds hzB)).mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt I 𝓘(ℝ) f (E z) := (f.contMDiff _).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp z hfd hEd
    have e : (f.toFun ∘ E) =ᶠ[𝓝 z] fun z => c₁ + z.1 := by
      filter_upwards [hB0o.mem_nhds hzB] with y hy using Elev y hy
    have e' : mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) 𝓘(ℝ)
        (f.toFun ∘ E) z = ContinuousLinearMap.fst ℝ ℝ _ := by
      rw [e.mfderiv_eq, mfderiv_eq_fderiv]
      exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_add c₁).fderiv
    have h3 := DFunLike.congr_fun (e'.symm.trans h2) (Wf z)
    exact h3.symm
  set ξ₁f : Π x : c.total, TangentSpace I x := fun x => ξ.toFun x + Rearrange.rate ξ x • Z x
    with hξ₁f
  have rate1 : ∀ x, (show ℝ from mfderiv I 𝓘(ℝ) f x (ξ₁f x)) = Rearrange.rate ξ x := by
    intro x
    change (show ℝ from mfderiv I 𝓘(ℝ) f x (ξ.toFun x + Rearrange.rate ξ x • Z x)) = _
    rw [map_add, map_smul]
    change Rearrange.rate ξ x + Rearrange.rate ξ x * (show ℝ from mfderiv I 𝓘(ℝ) f x (Z x)) = _
    rw [dfZ, mul_zero, add_zero]
  have ξ₁s : ContMDiff I I.tangent ∞ fun x => (⟨x, ξ₁f x⟩ : TangentBundle I c.total) :=
    ContMDiff.add_section ξ.contMDiff
      (ContMDiff.smul_section (Rearrange.contMDiff_rate ξ) Zs)
  have ξoff : ∀ x ∉ E '' K, ξ₁f x = ξ.toFun x := by
    intro x hx
    change ξ.toFun x + Rearrange.rate ξ x • Z x = ξ.toFun x
    rw [Z0' x hx, smul_zero, add_zero]
  have EKcrit : ∀ x ∈ f.criticalPoints, x ∉ E '' K := by
    intro x hx h
    have := EKf x h
    exact nocrit x (lt_of_lt_of_le (by linarith [show f p < c₁ by rw [hc₁]; linarith]) this.1)
      (lt_of_le_of_lt this.2 (by linarith [show c₂ < f q by rw [hc₂]; linarith])) hx
  set ξ₁ : f.GradientLikeField :=
    { toFun := ξ₁f
      contMDiff := ξ₁s
      pos := fun x hx => by
        change (0 : ℝ) < (show ℝ from mfderiv I 𝓘(ℝ) f x (ξ₁f x))
        rw [rate1]
        exact Rearrange.rate_pos ξ hx
      criticalChart := fun x hx => by
        obtain ⟨C₀⟩ := ξ.criticalChart x hx
        obtain ⟨D₀, -⟩ := restrictChart (g := f) (X' := ξ₁f) C₀ EKc.isOpen_compl (EKcrit x hx)
          (fun _ _ => rfl) ξoff
        exact ⟨D₀⟩
      side := fun b t => by
        obtain ⟨w, hw, hfield⟩ := ξ.side b t
        refine ⟨w, hw, ?_⟩
        rw [ξoff _ fun h => disjoint_left.mp hUs (EKU h) (mem_range_self _)]
        exact hfield } with hξ₁
  have ξ₁v : ∀ x, ξ₁.toFun x = ξ₁f x := fun _ => rfl
  have rate1' : ∀ x, Rearrange.rate ξ₁ x = Rearrange.rate ξ x := rate1
  set Y₁ : Π y : c.total, TangentSpace I y := Rearrange.scaled ξ₁ h with hY₁
  have hY₁s : Rearrange.IsSmoothField Y₁ := Rearrange.isSmoothField_scaled ξ₁ hsm
  have hY₁t : Rearrange.IsBoundaryTangent Y₁ := Rearrange.isBoundaryTangent_scaled ξ₁ h01
  obtain ⟨Θ₁, Θ₁s, Θ₁0, Θ₁g, Θ₁i⟩ := Rearrange.exists_flow hY₁s hY₁t
  have Θ₁d : ∀ y t, HasDerivAt (fun t => f (Θ₁ t y)) (κ (f (Θ₁ t y))) t := by
    intro y t
    refine (hasDerivAt_comp_curve f.contMDiff (Θ₁i y) t).congr_deriv ?_
    change (show ℝ from mfderiv I 𝓘(ℝ) f (Θ₁ t y) (h (Θ₁ t y) • ξ₁.toFun (Θ₁ t y))) = _
    rw [map_smul]
    exact (congrArg (h (Θ₁ t y) * ·) (rate1 _)).trans (hmul _)
  have level_h : ∀ y, f y ∈ Icc (c₁ - e0) (c₂ + e0) →
      0 < h y ∧ h y * Rearrange.rate ξ y = 1 := by
    intro y hy
    have hk : κ (f y) = 1 := κ1 _ hy
    have hr : 0 < Rearrange.rate ξ y := rate_pos' y (by rw [hk]; exact one_ne_zero)
    refine ⟨?_, by rw [hmul, hk]⟩
    change 0 < κ (f y) / Rearrange.rate ξ y
    rw [hk]
    exact div_pos one_pos hr
  have Θ₁E : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ρs →
      ∀ t ∈ Ioo (-e0) (τ + e0), Θ₁ t (gp (P w)) = E (t, Jso.flow (β t, w)) := by
    intro w hw t ht
    have hzm : ∀ s ∈ Ioo (-e0) (τ + e0), ((s, Jso.flow (β s, w)) :
        ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) ∈ B0 := fun s hs =>
      ⟨hs, mem_ball_zero_iff.mpr ((ballIsotopy_flow_norm_le Jso hw _).trans_lt hρsr)⟩
    have hcur : ∀ s ∈ Ioo (-e0) (τ + e0),
        HasMFDerivAt 𝓘(ℝ) I (fun s => E (s, Jso.flow (β s, w))) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Y₁ (E (s, Jso.flow (β s, w))))) := by
      intro s hs
      have hzB := hzm s hs
      set z : ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
        (s, Jso.flow (β s, w)) with hz
      set W := deriv β s • Jso.field (β s, Jso.flow (β s, w)) with hW
      have hEd' : HasMFDerivAt 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I
          E z (mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I E z) :=
        ((Es.contMDiffAt (hB0o.mem_nhds hzB)).mdifferentiableAt (by simp)).hasMFDerivAt
      have hfl : HasDerivAt (fun s => Jso.flow (β s, w)) W s :=
        (Jso.hasDerivAt_flow w (β s)).scomp s ((βs.differentiable (by simp) s).hasDerivAt)
      have hzd : HasDerivAt (fun s => ((s, Jso.flow (β s, w)) :
          ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))) (1, W) s :=
        (hasDerivAt_id s).prodMk hfl
      have hx : E z = Θ s (gp (P z.2)) := rfl
      have fx : f (E z) ∈ Icc (c₁ - e0) (c₂ + e0) := by
        have h1 : f (E z) = c₁ + s := Elev z hzB
        rw [h1]
        exact ⟨by linarith [hs.1], by linarith [hs.2, c12]⟩
      have a1 : (show ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
            (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I E z)
            (((1 : ℝ), (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))) =
          h (E z) • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ξ.toFun (E z)) := by
        have h₂ : HasFDerivAt (fun t : ℝ => ((t, z.2) :
            ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))))
            (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))
            s := hasFDerivAt_prodMk_left s z.2
        have h₃ := (show HasMFDerivAt
          𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I E (s, z.2)
          (mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I E z)
          from hEd').comp s h₂.hasMFDerivAt
        have h₄ := hasMFDerivAt_unique
          (f := E ∘ fun t : ℝ => ((t, z.2) :
            ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))) h₃ (Θi (gp (P z.2)) s)
        exact (DFunLike.congr_fun h₄ (1 : ℝ)).trans (one_smul ℝ _)
      have a2 : (show ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
            (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I E z) (Wf z) =
          (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from Z (E z)) := (ZE z hzB).symm
      have key : (show ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
            (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I E z) (1, W) =
          h (E z) • ((show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ξ.toFun (E z)) +
            Rearrange.rate ξ (E z) •
              (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from Z (E z))) := by
        have e1 : (((1 : ℝ), W) :
            ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) =
            ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) + Wf z := by
          refine Prod.ext ?_ ?_
          · change (1 : ℝ) = 1 + 0
            rw [add_zero]
          · change W = 0 + W
            rw [zero_add]
        rw [e1, map_add, a1, a2, smul_add, smul_smul, (level_h _ fx).2, one_smul]
      refine (hEd'.comp s hzd.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
      refine ContinuousLinearMap.ext_ring ?_
      change (show ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
          (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) I E z)
          ((1 : ℝ) • (1, W)) = (1 : ℝ) • Y₁ (E z)
      rw [one_smul, one_smul]
      exact key
    have h0 : Θ₁ 0 (gp (P w)) = E (0, Jso.flow (β 0, w)) := by
      rw [Θ₁0, β0 0 (by linarith), Jso.flow_zero]
      exact (Θ0 _).symm
    have h1 : ∀ s, HasMFDerivAt 𝓘(ℝ) I (fun t => Θ₁ t (gp (P w))) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Y₁ (Θ₁ s (gp (P w))))) := Θ₁i (gp (P w))
    rcases le_or_gt 0 t with htn | htn
    · have c₁' : IsMIntegralCurveOn (fun t => Θ₁ t (gp (P w))) Y₁ (Icc 0 t) := fun s _ =>
        (h1 s).hasMFDerivWithinAt
      have c₂' : IsMIntegralCurveOn (fun s => E (s, Jso.flow (β s, w))) Y₁ (Icc 0 t) :=
        fun s hs => (hcur s ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩).hasMFDerivWithinAt
      exact eqOn_Icc_of_isMIntegralCurveOn hY₁s c₁' c₂' h0 (right_mem_Icc.mpr htn)
    · have c₁' : IsMIntegralCurveOn (fun t => Θ₁ t (gp (P w))) Y₁ (Icc (-(-t)) (-t)) := fun s _ =>
        (h1 s).hasMFDerivWithinAt
      have c₂' : IsMIntegralCurveOn (fun s => E (s, Jso.flow (β s, w))) Y₁ (Icc (-(-t)) (-t)) :=
        fun s hs => (hcur s ⟨by linarith [hs.1, ht.1],
          by linarith [hs.2, ht.1]⟩).hasMFDerivWithinAt
      exact curve_eqOn_symm hY₁s c₁' c₂' h0 ⟨by rw [neg_neg], by linarith⟩
  have Θ₁p : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ρs →
      ∀ t ∈ Ioo (-e0) (τ + e0), t ≤ τ / 4 → Θ₁ t (gp (P w)) = E (t, w) := by
    intro w hw t ht htle
    rw [Θ₁E w hw t ht, β0 t htle, Jso.flow_zero]
  have Θ₁q : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ ≤ ρs →
      ∀ t ∈ Ioo (-e0) (τ + e0), 3 * τ / 4 ≤ t → Θ₁ t (gp (P w)) = E (t, Jso.map w) := by
    intro w hw t ht htge
    rw [Θ₁E w hw t ht, β1 t htge]
    rfl
  have Θ₁mem : ∀ t ∈ Icc (0 : ℝ) τ, Θ₁ t (gp (P 0)) ∈ U := by
    intro t ht
    rw [Θ₁E 0 (by rw [norm_zero]; exact hρs0.le) t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    have h2 : ‖Jso.flow (β t, (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))‖ ≤ ρs :=
      ballIsotopy_flow_norm_le Jso (by rw [norm_zero]; exact hρs0.le) _
    exact (good _ h2).2.2.2.2.2.2.2 t ht
  exact ⟨{
    R := R
    ρs := ρs
    J := Jso.map
    I := Iso.map
    ξ₁ := ξ₁
    Θ₁ := Θ₁
    R_pos := hR
    ρs_pos := hρs0
    ρs_lt := hρsr
    good := good
    norm_J := fun w hw => ballIsotopy_flow_norm_le Jso hw 1
    J_zero := J0
    I_zero := I0
    I_J := hIJ
    J_eventually := Jj
    no_intersection := hNoInt
    rate_eq := rate1
    off := ξoff
    Θ₁_zero := Θ₁0
    Θ₁_add := Θ₁g
    Θ₁_smooth := Θ₁s
    Θ₁_curve := Θ₁i
    Θ₁_low := Θ₁p
    Θ₁_high := Θ₁q
    Θ₁_mem := Θ₁mem }⟩

end Ends

end Novikov.SmoothCobordism.Cancel
