module

public import Novikov.SmoothCobordism.Cancel.StraightenTransverse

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

def turn (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
  Al.toContinuousLinearEquiv.prodCongr Bm.toContinuousLinearEquiv

def turnModel (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) : Model l m ≃L[ℝ] Model l m :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (turn Al Bm)

def gr (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) : Model l m → c.total :=
  En.gq ∘ turnModel Al Bm

def Or' (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) : Set (Model l m) :=
  turnModel Al Bm ⁻¹' En.Oq

def hh₁ (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) :=
  (turn Al Bm).symm (En.hh w)

def kk₁ (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) :=
  En.kk (turn Al Bm w)

def h' (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) :=
  (En.md.flow (En.md.P w) En.md.τ).2

def k' (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) :=
  (En.md.flow (En.md.Q w) (-En.md.τ)).2

def jm (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) :=
  En.kk₁ Al Bm (En.h' w)

theorem isOpen_Or (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsOpen (En.Or' Al Bm) := by
  set Oq : Set (Model l m) := En.Oq
  have hOqo : IsOpen Oq := En.chart_q.isOpen
  set S : Model l m ≃L[ℝ] Model l m := turnModel Al Bm
  set Or' : Set (Model l m) := En.Or' Al Bm
  have hOro : IsOpen Or' := hOqo.preimage S.continuous
  exact hOro

theorem contMDiffOn_gr (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ (En.gr Al Bm) (En.Or' Al Bm) := by
  set I := cobordismModel (k + 1) with hIdef
  set gq : Model l m → c.total := En.gq
  set Oq : Set (Model l m) := En.Oq
  have hgqs : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gq Oq := En.chart_q.smooth
  set S : Model l m ≃L[ℝ] Model l m := turnModel Al Bm
  set gr : Model l m → c.total := En.gr Al Bm
  set Or' : Set (Model l m) := En.Or' Al Bm
  have hgrs : ContMDiffOn 𝓘(ℝ, Model l m) I ∞ gr Or' :=
    hgqs.comp (s := Or') S.contDiff.contMDiff.contMDiffOn fun u hu => hu
  exact hgrs

theorem injOn_gr (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    InjOn (En.gr Al Bm) (En.Or' Al Bm) := by
  set gq : Model l m → c.total := En.gq
  set Oq : Set (Model l m) := En.Oq
  have hgqi : InjOn gq Oq := En.chart_q.injOn
  set h : c.total → ℝ := En.levelRate with hh
  set S : Model l m ≃L[ℝ] Model l m := turnModel Al Bm
  set gr : Model l m → c.total := En.gr Al Bm
  set Or' : Set (Model l m) := En.Or' Al Bm
  have hgri : InjOn gr Or' := fun u hu u' hu' h => S.injective (hgqi hu hu' h)
  exact hgri

theorem F_turnModel (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∀ u, En.md.F ((turnModel Al Bm) u) = En.md.F u := by
  set F : Model l m → ℝ := En.md.F with hF
  set Iv : ℝ → ℝ := En.md.Iv
  set S : Model l m ≃L[ℝ] Model l m := turnModel Al Bm
  have FS : ∀ u, F (S u) = F u := by
    intro u
    change f p + 2 * Iv u.1 - ‖Al u.2.1‖ ^ 2 + ‖Bm u.2.2‖ ^ 2 =
      f p + 2 * Iv u.1 - ‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2
    rw [Al.norm_map, Bm.norm_map]
  exact FS

theorem value_gr (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∀ u ∈ (En.Or' Al Bm), f ((En.gr Al Bm) u) = En.md.F u := by
  set gq : Model l m → c.total := En.gq
  set Oq : Set (Model l m) := En.Oq
  set F : Model l m → ℝ := En.md.F with hF
  have hfgq : ∀ u ∈ Oq, f (gq u) = F u := En.chart_q.value
  set S : Model l m ≃L[ℝ] Model l m := turnModel Al Bm
  set gr : Model l m → c.total := En.gr Al Bm
  set Or' : Set (Model l m) := En.Or' Al Bm
  have FS : ∀ u, F (S u) = F u := En.F_turnModel Al Bm
  have hfgr : ∀ u ∈ Or', f (gr u) = F u := fun u hu => (hfgq _ hu).trans (FS u)
  exact hfgr

theorem hasMFDerivAt_gr (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∀ u ∈ (En.Or' Al Bm), HasMFDerivAt 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) (En.gr Al Bm) u
      ((mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) En.gq ((turnModel Al Bm) u)).comp ((turnModel Al Bm) : Model l m →L[ℝ] Model l m)) := by
  set I := cobordismModel (k + 1) with hIdef
  set gq : Model l m → c.total := En.gq
  set Oq : Set (Model l m) := En.Oq
  have hOqo : IsOpen Oq := En.chart_q.isOpen
  have hgqs : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gq Oq := En.chart_q.smooth
  have gqsm : ∀ u ∈ Oq, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ gq u := fun u hu =>
    hgqs.contMDiffAt (hOqo.mem_nhds hu)
  set S : Model l m ≃L[ℝ] Model l m := turnModel Al Bm
  set gr : Model l m → c.total := En.gr Al Bm
  set Or' : Set (Model l m) := En.Or' Al Bm
  have dgr : ∀ u ∈ Or', HasMFDerivAt 𝓘(ℝ, Model l m) I gr u
      ((mfderiv 𝓘(ℝ, Model l m) I gq (S u)).comp (S : Model l m →L[ℝ] Model l m)) := by
    intro u hu
    have h1 : HasMFDerivAt 𝓘(ℝ, Model l m) 𝓘(ℝ, Model l m) S u (S : Model l m →L[ℝ] Model l m) :=
      (show HasFDerivAt S (S : Model l m →L[ℝ] Model l m) u from S.hasFDerivAt).hasMFDerivAt
    exact ((gqsm _ hu).mdifferentiableAt (by simp)).hasMFDerivAt.comp u h1
  exact dgr

theorem isInvertible_gr (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∀ u ∈ (En.Or' Al Bm), (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) (En.gr Al Bm) u).IsInvertible := by
  set I := cobordismModel (k + 1) with hIdef
  set gq : Model l m → c.total := En.gq
  set Oq : Set (Model l m) := En.Oq
  have hgqinv : ∀ u ∈ Oq, (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gq u).IsInvertible := En.chart_q.invertible
  set S : Model l m ≃L[ℝ] Model l m := turnModel Al Bm
  set gr : Model l m → c.total := En.gr Al Bm
  set Or' : Set (Model l m) := En.Or' Al Bm
  have dgr : ∀ u ∈ Or', HasMFDerivAt 𝓘(ℝ, Model l m) I gr u
      ((mfderiv 𝓘(ℝ, Model l m) I gq (S u)).comp (S : Model l m →L[ℝ] Model l m)) := En.hasMFDerivAt_gr Al Bm
  have hgrinv : ∀ u ∈ Or', (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) I gr u).IsInvertible := by
    intro u hu
    rw [(dgr u hu).mfderiv]
    exact (hgqinv _ hu).comp (show (S : _ →L[ℝ] _).IsInvertible from ⟨S, rfl⟩)
  exact hgrinv

theorem field_gr (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∀ u ∈ (En.Or' Al Bm), mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) (En.gr Al Bm) u (modelField En.v u) = ξ.toFun ((En.gr Al Bm) u) := by
  set I := cobordismModel (k + 1) with hIdef
  set v := En.v
  set gq : Model l m → c.total := En.gq
  set Oq : Set (Model l m) := En.Oq
  have gqη : ∀ u ∈ Oq, mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gq u (modelField v u) = ξ.toFun (gq u) :=
    En.chart_q.field
  set S : Model l m ≃L[ℝ] Model l m := turnModel Al Bm
  set gr : Model l m → c.total := En.gr Al Bm
  set Or' : Set (Model l m) := En.Or' Al Bm
  have dgr : ∀ u ∈ Or', HasMFDerivAt 𝓘(ℝ, Model l m) I gr u
      ((mfderiv 𝓘(ℝ, Model l m) I gq (S u)).comp (S : Model l m →L[ℝ] Model l m)) := En.hasMFDerivAt_gr Al Bm
  have Sη : ∀ u : Model l m, S (modelField v u) = modelField v (S u) := by
    intro u
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change Al (-u.2.1) = -(Al u.2.1)
    rw [map_neg]
  have grη : ∀ u ∈ Or', mfderiv 𝓘(ℝ, Model l m) I gr u (modelField v u) = ξ.toFun (gr u) := by
    intro u hu
    rw [(dgr u hu).mfderiv]
    change mfderiv 𝓘(ℝ, Model l m) I gq (S u) (S (modelField v u)) = ξ.toFun (gq (S u))
    rw [Sη]
    exact gqη _ hu
  exact grη

theorem gr_Q (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∀ w, (En.gr Al Bm) (En.md.Q ((turn Al Bm).symm w)) = En.gq (En.md.Q w) := by
  set ρ := En.md.ρ
  set gq : Model l m → c.total := En.gq
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  set Tm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := turn Al Bm
  set S : Model l m ≃L[ℝ] Model l m := turnModel Al Bm
  have Sv : ∀ u : Model l m, S u = (u.1, Tm u.2) := fun _ => rfl
  set gr : Model l m → c.total := En.gr Al Bm
  have grQ : ∀ w, gr (Q (Tm.symm w)) = gq (Q w) := by
    intro w
    have e : S (Q (Tm.symm w)) = Q w := by
      rw [Sv]
      refine Prod.ext ?_ (Tm.apply_symm_apply w)
      change 1 - Real.sqrt (ρ ^ 2 - ‖Al.symm w.1‖ ^ 2 + ‖Bm.symm w.2‖ ^ 2) =
        1 - Real.sqrt (ρ ^ 2 - ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
      rw [Al.symm.norm_map, Bm.symm.norm_map]
    change gq (S (Q (Tm.symm w))) = _
    rw [e]
  exact grQ

theorem box_eq_gr (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      En.levelFlow En.md.τ (En.gp (En.md.P w)) = (En.gr Al Bm) (En.md.Q ((En.hh₁ Al Bm) w)) := by
  set gp : Model l m → c.total := En.gp
  set gq : Model l m → c.total := En.gq
  set Oq : Set (Model l m) := En.Oq
  set τ := En.md.τ
  set h : c.total → ℝ := En.levelRate with hh
  set Θ : ℝ → c.total → c.total := En.levelFlow
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  set hh₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.hh
  have fwd : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), Θ τ (gp (P w)) = gq (Q (hh₀ w)) ∧ Q (hh₀ w) ∈ Oq := En.hh_fwd
  set Tm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := turn Al Bm
  set gr : Model l m → c.total := En.gr Al Bm
  set hh₁ : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.hh₁ Al Bm
  have grQ : ∀ w, gr (Q (Tm.symm w)) = gq (Q w) := En.gr_Q Al Bm
  have fwd1 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      Θ τ (gp (P w)) = gr (Q (hh₁ w)) := by
    filter_upwards [fwd] with w hw
    change _ = gr (Q (Tm.symm (hh₀ w)))
    rw [grQ]
    exact hw.1
  exact fwd1

theorem kk₁_hh₁ (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      (En.kk₁ Al Bm) ((En.hh₁ Al Bm) w) = w := by
  set h : c.total → ℝ := En.levelRate with hh
  set hh₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.hh
  set kk₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.kk
  have kh : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), kk₀ (hh₀ w) = w := En.kk_hh
  set Tm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := turn Al Bm
  set hh₁ : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.hh₁ Al Bm
  set kk₁ : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.kk₁ Al Bm
  have kh1 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      kk₁ (hh₁ w) = w := by
    filter_upwards [kh] with w hw
    change kk₀ (Tm (Tm.symm (hh₀ w))) = w
    rw [Tm.apply_symm_apply, hw]
  exact kh1

theorem hh₁_zero (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    (En.hh₁ Al Bm) 0 = 0 := by
  set h : c.total → ℝ := En.levelRate with hh
  set hh₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.hh
  have hh0 : hh₀ 0 = 0 := En.hh_zero
  set Tm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := turn Al Bm
  set hh₁ : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.hh₁ Al Bm
  have hh10 : hh₁ 0 = 0 := by
    change Tm.symm (hh₀ 0) = 0
    rw [hh0, map_zero]
  exact hh10

theorem kk₁_zero (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    (En.kk₁ Al Bm) 0 = 0 := by
  set kk₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.kk
  have kk0 : kk₀ 0 = 0 := En.kk_zero
  set Tm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := turn Al Bm
  set kk₁ : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.kk₁ Al Bm
  have kk10 : kk₁ 0 = 0 := by
    change kk₀ (Tm 0) = 0
    rw [map_zero, kk0]
  exact kk10

theorem continuous_h' :
    Continuous En.h' := by
  set Θm : Model l m → ℝ → Model l m := En.md.flow
  have Θmc : Continuous (uncurry Θm) := En.md.continuous_flow
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  have Pc : Continuous P := En.md.continuous_P
  set h' : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.h'
  have h'c : Continuous h' := continuous_snd.comp (Θmc.comp (Pc.prodMk continuous_const))
  exact h'c

theorem continuous_k' :
    Continuous En.k' := by
  set Θm : Model l m → ℝ → Model l m := En.md.flow
  have Θmc : Continuous (uncurry Θm) := En.md.continuous_flow
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have Qc : Continuous Q := En.md.continuous_Q
  set k' : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.k'
  have k'c : Continuous k' := continuous_snd.comp (Θmc.comp (Qc.prodMk continuous_const))
  exact k'c

theorem h'_zero :
    En.h' 0 = 0 := by
  set ρ := En.md.ρ
  set τ := En.md.τ
  set Θm : Model l m → ℝ → Model l m := En.md.flow
  have axis_τ : Θm (ρ, 0) τ = (1 - ρ, 0) := En.md.flow_start_τ
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  have P0 : P 0 = (ρ, 0) := En.md.P_zero
  set h' : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.h'
  have h'0 : h' 0 = 0 := by
    change (Θm (P 0) τ).2 = 0
    rw [P0, axis_τ]
  exact h'0

theorem k'_zero :
    En.k' 0 = 0 := by
  set ρ := En.md.ρ
  set τ := En.md.τ
  set Θm : Model l m → ℝ → Model l m := En.md.flow
  have Θm0 : ∀ u, Θm u 0 = u := En.md.flow_zero
  have Θmg : ∀ u s t, Θm (Θm u s) t = Θm u (s + t) := En.md.flow_flow
  have axis_τ : Θm (ρ, 0) τ = (1 - ρ, 0) := En.md.flow_start_τ
  set Q : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.Q
  have Q0' : Q 0 = (1 - ρ, 0) := En.md.Q_zero
  set k' : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.k'
  have k'0 : k' 0 = 0 := by
    change (Θm (Q 0) (-τ)).2 = 0
    rw [Q0', ← axis_τ, Θmg, add_neg_cancel, Θm0]
  exact k'0

theorem exists_hasFDerivAt_h' :
    ∃ a0 > (0 : ℝ), HasFDerivAt En.h'
      ((a0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin l))).prodMap
        (a0⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))) 0 := by
  set τ := En.md.τ
  set cf : Model l m → ℝ := En.md.cf
  have cfs : ContDiff ℝ ∞ cf := En.md.contDiff_cf
  set Θm : Model l m → ℝ → Model l m := En.md.flow
  have Θmc : Continuous (uncurry Θm) := En.md.continuous_flow
  have yz : ∀ u t, (Θm u t).2.1 = Real.exp (-∫ s in (0 : ℝ)..t, cf (Θm u s)) • u.2.1 ∧
      (Θm u t).2.2 = Real.exp (∫ s in (0 : ℝ)..t, cf (Θm u s)) • u.2.2 := En.md.flow_snd
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  have Pc : Continuous P := En.md.continuous_P
  set h' : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.h'
  set CC : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → ℝ := fun w =>
    ∫ s in (0 : ℝ)..τ, cf (Θm (P w) s) with hCC
  have CCc : Continuous CC := by
    have hc : Continuous (uncurry fun (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))
        (s : ℝ) => cf (Θm (P w) s)) :=
      cfs.continuous.comp (Θmc.comp ((Pc.comp continuous_fst).prodMk continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 τ
  set a0 := Real.exp (-CC 0) with ha0
  have a00 : 0 < a0 := Real.exp_pos _
  have h'v : ∀ w, h' w = (Real.exp (-CC w) • w.1, Real.exp (CC w) • w.2) := by
    intro w
    obtain ⟨h1, h2⟩ := yz (P w) τ
    exact Prod.ext h1 h2
  set Dh : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
    (a0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin l))).prodMap
      (a0⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) with hDhd
  have h'd : HasFDerivAt h' Dh 0 := by
    have key : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
        (T : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ] G)
        (b : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → ℝ), ContinuousAt b 0 →
        HasFDerivAt (fun w => b w • T w) (b 0 • T) 0 := by
      intro G _ _ T b hb
      refine HasFDerivAt.of_isLittleO ?_
      have e : (fun w => b w • T w - b 0 • T 0 - (b 0 • T) (w - 0)) =
          fun w => (b w - b 0) • T w := by
        funext w
        rw [map_zero, smul_zero, sub_zero, sub_zero, smul_apply, sub_smul]
      rw [e]
      have h1 : (fun w => b w - b 0) =o[𝓝 0]
          fun _ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) => (1 : ℝ) := by
        rw [Asymptotics.isLittleO_one_iff]
        have := hb.tendsto.sub_const (b 0)
        rwa [sub_self] at this
      have h2 : (fun w => T w) =O[𝓝 0] fun w => w - 0 := by
        simp only [sub_zero]
        exact T.isBigO_id _
      have := h1.smul_isBigO h2
      simpa only [one_smul] using this
    have e : h' = fun w => (Real.exp (-CC w) • (ContinuousLinearMap.fst ℝ _ _) w,
        Real.exp (CC w) • (ContinuousLinearMap.snd ℝ _ _) w) := funext h'v
    have h1 := key (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin l))
      (EuclideanSpace ℝ (Fin m))) (fun w => Real.exp (-CC w))
      (Real.continuous_exp.comp CCc.neg).continuousAt
    have h2 := key (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin l))
      (EuclideanSpace ℝ (Fin m))) (fun w => Real.exp (CC w))
      (Real.continuous_exp.comp CCc).continuousAt
    rw [e]
    refine (h1.prodMk h2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w => Prod.ext rfl ?_
    change Real.exp (CC 0) • w.2 = a0⁻¹ • w.2
    rw [ha0, ← Real.exp_neg, neg_neg]
  exact ⟨a0, a00, h'd⟩

theorem jm_zero (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    (En.jm Al Bm) 0 = 0 := by
  set kk₁ : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.kk₁ Al Bm
  have kk10 : kk₁ 0 = 0 := En.kk₁_zero Al Bm
  set h' : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.h'
  have h'0 : h' 0 = 0 := En.h'_zero
  set jm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.jm Al Bm
  have jm0 : jm 0 = 0 := by
    change kk₁ (h' 0) = 0
    rw [h'0, kk10]
  exact jm0

theorem contDiffAt_h' :
    ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < En.md.ρ / 2 →
      ContDiffAt ℝ ∞ En.h' w := by
  set d := En.d
  set ρ := En.md.ρ
  set Op : Set (Model l m) := En.Op
  set F : Model l m → ℝ := En.md.F with hF
  set c₁ := En.md.c₁
  set τ := En.md.τ
  set Θm : Model l m → ℝ → Model l m := En.md.flow
  have Θms : ContDiff ℝ ∞ (uncurry Θm) := En.md.contDiff_flow
  set P : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → Model l m := En.md.P
  have Pfacts : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      P w ∈ Op ∧ F (P w) = c₁ ∧ ContDiffAt ℝ ∞ P w ∧ (P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ d ^ 2 := En.P_facts
  set h' : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.h'
  have h'sm : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      ContDiffAt ℝ ∞ h' w := by
    intro w hw
    have h1 : ContDiffAt ℝ ∞ (fun w => Θm (P w) τ) w :=
      (Θms.contDiffAt.comp w ((Pfacts w hw).2.2.1.prodMk contDiffAt_const))
    exact contDiffAt_snd.comp w h1
  exact h'sm

theorem contDiffAt_jm (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      ContDiffAt ℝ ∞ (En.jm Al Bm) w := by
  set ρ := En.md.ρ
  have hρ0 : 0 < ρ := En.md.ρ_pos
  set h : c.total → ℝ := En.levelRate with hh
  have nhds0 : ∀ r : ℝ, 0 < r → ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)), w ∈ ball (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) r := fun _ hr =>
    Metric.ball_mem_nhds _ hr
  set kk₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.kk
  have kks : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), ContDiffAt ℝ ∞ kk₀ w := En.kk_smooth
  set Tm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := turn Al Bm
  set h' : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.h'
  have h'c : Continuous h' := En.continuous_h'
  have h'0 : h' 0 = 0 := En.h'_zero
  set jm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.jm Al Bm
  have h'sm : ∀ w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m), ‖w‖ < ρ / 2 →
      ContDiffAt ℝ ∞ h' w := En.contDiffAt_h'
  have jms : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      ContDiffAt ℝ ∞ jm w := by
    have h1 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
        ContDiffAt ℝ ∞ kk₀ (Tm (h' w)) := by
      have hc : Tendsto (fun w => Tm (h' w)) (𝓝 0) (𝓝 0) := by
        have h := (Tm.continuous.comp h'c).tendsto 0
        rwa [comp_apply, h'0, map_zero] at h
      exact hc.eventually kks
    filter_upwards [h1, nhds0 _ (half_pos hρ0)] with w hw hw2
    exact ContDiffAt.comp (g := kk₀) (f := fun w => Tm (h' w)) w hw
      ((Tm.contDiff.contDiffAt).comp w (h'sm w (mem_ball_zero_iff.mp hw2)))
  exact jms

theorem hasFDerivAt_jm (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
    (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (Dh : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))
    (h'd : HasFDerivAt En.h' Dh 0) :
    HasFDerivAt (En.jm Al Bm)
      (((fderiv ℝ En.kk 0).comp
        (turn Al Bm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))).comp Dh) 0 := by
  set kk₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.kk
  have kks : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), ContDiffAt ℝ ∞ kk₀ w := En.kk_smooth
  set N0 := fderiv ℝ kk₀ 0
  have kkd : HasFDerivAt kk₀ N0 0 := (kks.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  set Tm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := turn Al Bm
  set kk₁ : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.kk₁ Al Bm
  set h' : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.h'
  have h'0 : h' 0 = 0 := En.h'_zero
  set jm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.jm Al Bm
  set N : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
    N0.comp (Tm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ] _)
  have jmd : HasFDerivAt jm (N.comp Dh) 0 := by
    have h1 : HasFDerivAt kk₁ N 0 := by
      have h2 : HasFDerivAt kk₀ N0 (Tm 0) := by
        rw [map_zero]
        exact kkd
      exact h2.comp 0 Tm.hasFDerivAt
    exact HasFDerivAt.comp 0 (show HasFDerivAt kk₁ N (h' 0) by rw [h'0]; exact h1) h'd
  exact jmd

theorem exists_turn :
    ∃ (Al : EuclideanSpace ℝ (Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin l))
      (Bm : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)),
      0 < LinearMap.det (fderiv ℝ (En.jm Al Bm) 0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) ∧
      0 < LinearMap.det (blockP (fderiv ℝ (En.jm Al Bm) 0) :
        EuclideanSpace ℝ (Fin l) →ₗ[ℝ] EuclideanSpace ℝ (Fin l)) := by
  set h : c.total → ℝ := En.levelRate with hh
  set hh₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.hh
  set kk₀ : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) := En.kk
  have kk0 : kk₀ 0 = 0 := En.kk_zero
  have hhs : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), ContDiffAt ℝ ∞ hh₀ w := En.hh_smooth
  have kks : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), ContDiffAt ℝ ∞ kk₀ w := En.kk_smooth
  have hk : ∀ᶠ w in 𝓝 (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))), hh₀ (kk₀ w) = w := En.hh_kk
  set M0 := fderiv ℝ hh₀ 0
  set N0 := fderiv ℝ kk₀ 0
  have hhd : HasFDerivAt hh₀ M0 0 := (hhs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have kkd : HasFDerivAt kk₀ N0 0 := (kks.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have MN : M0.comp N0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := by
    have h1 : HasFDerivAt (hh₀ ∘ kk₀) (M0.comp N0) 0 :=
      HasFDerivAt.comp 0 (show HasFDerivAt hh₀ M0 (kk₀ 0) from kk0.symm ▸ hhd) kkd
    have h2 : HasFDerivAt (hh₀ ∘ kk₀) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) 0 :=
      (hasFDerivAt_id (0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))).congr_of_eventuallyEq hk
    exact h1.unique h2
  have MNv : ∀ w, M0 (N0 w) = w := fun w => DFunLike.congr_fun MN w
  have Mdet : LinearMap.det
      (M0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) ≠ 0 := En.det_fderiv_hh_ne_zero
  set i₂ := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))
  set p₂ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))
  have zz : Injective (p₂.comp (M0.comp i₂)) := En.transverse
  set zz0 : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (p₂.comp (M0.comp i₂)).toLinearMap
  have zzdet : LinearMap.det zz0 ≠ 0 := by
    have : Function.Injective zz0 := zz
    have h := (LinearEquiv.ofInjectiveEndo zz0 this).isUnit_det'
    exact h.ne_zero
  set εB : ℝ := if 0 < LinearMap.det zz0 then 1 else -1 with hεB
  set εA : ℝ := (if 0 < LinearMap.det
      (M0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) then 1 else -1) * εB with hεA
  have εB1 : εB = 1 ∨ εB = -1 := by
    rw [hεB]
    split_ifs
    exacts [Or.inl rfl, Or.inr rfl]
  have εA1 : εA = 1 ∨ εA = -1 := by
    rw [hεA]
    rcases εB1 with h | h <;> rw [h] <;> split_ifs <;> norm_num
  obtain ⟨Bm, hBm⟩ := exists_isometry_det m εB1 (fun hm0 => by
    have : LinearMap.det zz0 = 1 :=
      LinearMap.det_eq_one_of_finrank_eq_zero (by rw [finrank_euclideanSpace_fin, hm0]) _
    rw [hεB, this]
    exact ite_eq_left one_pos)
  obtain ⟨Al, hAl⟩ := exists_isometry_det l εA1 (fun hl0 => by
    have hdet := det_block_inverse
      (M0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _) N0.toLinearMap
      (LinearMap.ext MNv)
    have h1 : LinearMap.det ((LinearMap.fst ℝ (EuclideanSpace ℝ (Fin l))
        (EuclideanSpace ℝ (Fin m))).comp (N0.toLinearMap.comp
        (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))))) = 1 :=
      LinearMap.det_eq_one_of_finrank_eq_zero (by rw [finrank_euclideanSpace_fin, hl0]) _
    rw [h1, one_mul] at hdet
    have e : LinearMap.det
        (M0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _) =
        LinearMap.det zz0 := hdet
    rw [hεA, hεB, e]
    split_ifs <;> norm_num)
  refine ⟨Al, Bm, ?_⟩
  set Tm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := turn Al Bm
  have Tv : ∀ w, Tm w = (Al w.1, Bm w.2) := fun _ => rfl
  set jm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) := En.jm Al Bm
  set M : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
    (Tm.symm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ] _).comp M0
  set N : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
    N0.comp (Tm : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ] _)
  have MNv1 : ∀ w, M (N w) = w := by
    intro w
    change Tm.symm (M0 (N0 (Tm w))) = w
    rw [MNv, Tm.symm_apply_apply]
  obtain ⟨a0, a00, h'd⟩ := En.exists_hasFDerivAt_h'
  set Dh : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
    (a0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin l))).prodMap
      (a0⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) with hDhd
  have jmd : HasFDerivAt jm (N.comp Dh) 0 := En.hasFDerivAt_jm Al Bm Dh h'd
  have detM : LinearMap.det (M : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _)
      * (εA * εB) = LinearMap.det
      (M0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _) := by
    have e1 : (M0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _) =
        (Tm.toLinearEquiv.toLinearMap).comp
          (M : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _) := by
      refine LinearMap.ext fun w => ?_
      change M0 w = Tm (Tm.symm (M0 w))
      rw [Tm.apply_symm_apply]
    have e2 : LinearMap.det (Tm.toLinearEquiv.toLinearMap) = εA * εB := by
      have e3 : Tm.toLinearEquiv.toLinearMap =
          (Al.toLinearEquiv.toLinearMap).prodMap (Bm.toLinearEquiv.toLinearMap) :=
        LinearMap.ext fun _ => rfl
      rw [e3, LinearMap.det_prodMap, hAl, hBm]
    rw [e1, LinearMap.det_comp, e2, mul_comm]
  have zzM : ((LinearMap.snd ℝ (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp
      ((M : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _).comp
        (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))))) =
      (Bm.symm.toLinearEquiv.toLinearMap).comp zz0 := LinearMap.ext fun _ => rfl
  have εsq : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ε * ε = 1 := by
    rintro ε (rfl | rfl) <;> norm_num
  have detMpos : 0 < LinearMap.det
      (M : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _) := by
    have h1 : LinearMap.det (M : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _) =
        LinearMap.det (M0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _) *
          (εA * εB) := by
      rw [← detM, mul_assoc, show εA * εB * (εA * εB) = εA * εA * (εB * εB) by ring,
        εsq _ εA1, εsq _ εB1, one_mul, mul_one]
    have h2 : εA * εB = if 0 < LinearMap.det
        (M0 : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _) then 1 else -1 := by
      rw [hεA, mul_assoc, εsq _ εB1, mul_one]
    rw [h1, h2]
    split_ifs with h
    · rwa [mul_one]
    · rw [mul_neg_one, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp h) Mdet
  have zzpos : 0 < LinearMap.det ((Bm.symm.toLinearEquiv.toLinearMap).comp zz0) := by
    have e1 : zz0 = (Bm.toLinearEquiv.toLinearMap).comp
        ((Bm.symm.toLinearEquiv.toLinearMap).comp zz0) := by
      refine LinearMap.ext fun w => ?_
      change zz0 w = Bm (Bm.symm (zz0 w))
      rw [Bm.apply_symm_apply]
    have h1 := congrArg LinearMap.det e1
    rw [LinearMap.det_comp (Bm.toLinearEquiv.toLinearMap), hBm] at h1
    have h2 : LinearMap.det ((Bm.symm.toLinearEquiv.toLinearMap).comp zz0) =
        εB * LinearMap.det zz0 := by
      rw [h1, ← mul_assoc, εsq _ εB1, one_mul]
    rw [h2, hεB]
    split_ifs with h
    · rwa [one_mul]
    · rw [neg_one_mul, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp h) zzdet
  set N11 := (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp
    ((N : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _).comp
      (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m)))) with hN11
  have N11pos : 0 < LinearMap.det N11 := by
    have h := det_block_inverse
      (M : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _) N.toLinearMap
      (LinearMap.ext MNv1)
    change LinearMap.det N11 * _ = _ at h
    rw [zzM] at h
    exact pos_of_mul_pos_left (h ▸ zzpos) detMpos.le
  have hdet : 0 < LinearMap.det (fderiv ℝ jm 0 :
      (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _) := by
    rw [jmd.fderiv]
    change 0 < LinearMap.det (N.toLinearMap.comp Dh.toLinearMap)
    rw [LinearMap.det_comp]
    refine mul_pos ?_ ?_
    · have h := congrArg (fun T : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) => LinearMap.det T)
        (show M.toLinearMap.comp N.toLinearMap = LinearMap.id from
          LinearMap.ext fun w => MNv1 w)
      simp only [LinearMap.det_comp, LinearMap.det_id] at h
      exact pos_of_mul_pos_right (h.symm ▸ one_pos) detMpos.le
    · have e : (Dh : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] _) =
          (a0 • LinearMap.id).prodMap (a0⁻¹ • LinearMap.id) := LinearMap.ext fun _ => rfl
      rw [e, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id,
        LinearMap.det_id, mul_one, mul_one]
      exact mul_pos (pow_pos a00 _) (pow_pos (inv_pos.mpr a00) _)
  have hblock : 0 < LinearMap.det (blockP (fderiv ℝ jm 0) :
      EuclideanSpace ℝ (Fin l) →ₗ[ℝ] EuclideanSpace ℝ (Fin l)) := by
    have e : (blockP (fderiv ℝ jm 0) : EuclideanSpace ℝ (Fin l) →ₗ[ℝ] EuclideanSpace ℝ (Fin l)) =
        a0 • N11 := by
      rw [jmd.fderiv]
      refine LinearMap.ext fun y => ?_
      change (N (a0 • y, a0⁻¹ • (0 : EuclideanSpace ℝ (Fin m)))).1 = a0 • (N (y, 0)).1
      rw [smul_zero]
      have e1 : ((a0 • y, 0) : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) =
          a0 • (y, 0) := by rw [Prod.smul_mk, smul_zero]
      rw [e1, map_smul]
      rfl
    rw [e, LinearMap.det_smul]
    exact mul_pos (pow_pos a00 _) N11pos
  exact ⟨hdet, hblock⟩

end Ends

end Novikov.SmoothCobordism.Cancel
