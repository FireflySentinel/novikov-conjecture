module

public import Novikov.WallSurgery.Normal.Basic
public import Novikov.WallSurgery.Normal.Surgery
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff InnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (CompactManifold)

universe u

section Projection

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem isUnit_adjoint_comp_self {A : V →L[ℝ] W} (hA : Injective A) :
    IsUnit (A.adjoint.comp A) := by
  have hinj : Injective (A.adjoint.comp A) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => hA ?_
    rw [map_zero]
    have h : ⟪A v, A v⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left,
        show A.adjoint (A v) = 0 from hv, inner_zero_left]
    exact inner_self_eq_zero.1 h
  refine ⟨(LinearEquiv.ofInjectiveEndo (A.adjoint.comp A).toLinearMap hinj
    |>.toContinuousLinearEquiv.toUnit), ContinuousLinearMap.ext fun v => rfl⟩

theorem starProjection_range_eq {A : V →L[ℝ] W} (hA : Injective A) :
    (LinearMap.range A.toLinearMap).starProjection =
      A.comp ((Ring.inverse (A.adjoint.comp A)).comp A.adjoint) := by
  have h := Ring.mul_inverse_cancel _ (isUnit_adjoint_comp_self hA)
  refine ContinuousLinearMap.ext fun v => ?_
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨_, rfl⟩ ?_
  rintro _ ⟨w, rfl⟩
  change ⟪v - A (Ring.inverse (A.adjoint.comp A) (A.adjoint v)), A w⟫_ℝ = 0
  rw [← ContinuousLinearMap.adjoint_inner_left, map_sub]
  have e : A.adjoint (A (Ring.inverse (A.adjoint.comp A) (A.adjoint v))) = A.adjoint v :=
    DFunLike.congr_fun h (A.adjoint v)
  rw [e, sub_self, inner_zero_left]

theorem continuousOn_starProjection_range {X : Type*} [TopologicalSpace X] {A : X → V →L[ℝ] W}
    {s : Set X} (hA : ContinuousOn A s) (hi : ∀ x ∈ s, Injective (A x)) :
    ContinuousOn (fun x => (LinearMap.range (A x).toLinearMap).starProjection) s := by
  have hadj : ContinuousOn (fun x => (A x).adjoint) s :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := W)).continuous.comp_continuousOn hA
  have hsq : ContinuousOn (fun x => (A x).adjoint.comp (A x)) s := hadj.clm_comp hA
  have hinv : ContinuousOn (fun x => Ring.inverse ((A x).adjoint.comp (A x))) s := by
    intro x hx
    obtain ⟨a, ha⟩ := isUnit_adjoint_comp_self (hi x hx)
    have h := NormedRing.inverse_continuousAt a
    rw [ha] at h
    exact h.comp_continuousWithinAt (f := fun y => (A y).adjoint.comp (A y)) (hsq x hx)
  exact (hA.clm_comp (hinv.clm_comp hadj)).congr fun x hx => starProjection_range_eq (hi x hx)

end Projection

section Rechart

def euclideanEmbedding (m : ℕ) :
    ModelEmbedding 𝓘(ℝ, Fin (m + 1) → ℝ) (manifoldModel (m + 1)) where
  toOpenPartialHomeomorph := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
    (E := Fin (m + 1) → ℝ) (F := (Fin m → ℝ) × ℝ) (by
      rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_self])
    ).toHomeomorph.toOpenPartialHomeomorph.trans (halfExp m)
  source_eq := by
    change (univ : Set _) ∩ _ ⁻¹' (univ : Set _) = univ
    rw [preimage_univ, inter_univ]
  smooth p := by
    set L := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
      (E := Fin (m + 1) → ℝ) (F := (Fin m → ℝ) × ℝ) (by
        rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_self])
    refine contMDiffAt_of_model (manifoldModel (m + 1)) ?_
    have hL : ContDiff ℝ ∞ fun p : Fin (m + 1) → ℝ =>
        (Fin.cons (Real.exp (L p).2) (L p).1 : Fin (m + 1) → ℝ) := by
      refine contDiff_pi.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Real.contDiff_exp.comp (contDiff_snd.comp L.contDiff)
      · exact (contDiff_pi.1 contDiff_id j).comp (contDiff_fst.comp L.contDiff)
    exact hL.contMDiff.contMDiffAt
  smooth_symm y hy := by
    set L := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
      (E := Fin (m + 1) → ℝ) (F := (Fin m → ℝ) × ℝ) (by
        rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_self])
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hpos : 0 < y.1 0 := hy.1
    have hI : ContMDiffAt (manifoldModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
        (fun z : ManifoldHalfSpace (m + 1) => z.1) y :=
      (manifoldModel (m + 1)).contMDiff.contMDiffAt
    have hf : ContDiffAt ℝ ∞ (fun v : Fin (m + 1) → ℝ =>
        L.symm (Fin.tail v, Real.log (v 0))) y.1 := by
      refine L.symm.contDiff.contDiffAt.comp _ (ContDiffAt.prodMk ?_ ?_)
      · exact (contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id i.succ).contDiffAt
      · exact (contDiff_pi.1 contDiff_id 0).contDiffAt.log hpos.ne'
    exact hf.contMDiffAt.comp y hI

end Rechart

theorem exists_normalMap_of_closed (m : ℕ) (N : Type u) [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [SecondCountableTopology N] [ChartedSpace (Fin (m + 1) → ℝ) N]
    [IsManifold 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ N] :
    ∃ (η : ProjectionBundle N) (L : NormalMap.{u} η (m + 1))
      (d : Diffeomorph (manifoldModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) L.manifold N ∞),
        ∀ x, d x = L.map x := by
  set I := 𝓘(ℝ, Fin (m + 1) → ℝ) with hI
  obtain ⟨n, f, hf, -, hfi⟩ := exists_embedding_euclidean_of_compact (I := I) (M := N)
  set a := m + 1 + n with ha
  let e : EuclideanSpace ℝ (Fin a) ≃L[ℝ] (Fin a → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  let inc : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin a) :=
    e.symm.toContinuousLinearMap.comp ((appendStab (m + 1) n).toContinuousLinearMap.comp
      ((ContinuousLinearMap.inr ℝ (Fin (m + 1) → ℝ) (Fin n → ℝ)).comp
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).toContinuousLinearMap))
  have hinc : Injective inc := by
    intro x y h
    have h' := (appendStab (m + 1) n).injective (e.symm.injective h)
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).injective (Prod.ext_iff.1 h').2
  let F : N → EuclideanSpace ℝ (Fin a) := inc ∘ f
  have hF : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞ F := inc.contMDiff.comp hf
  have hFd : ∀ y, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) F y =
      inc.comp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f y) := by
    intro y
    rw [mfderiv_comp y inc.differentiableAt.mdifferentiableAt
      (hf.mdifferentiableAt (by simp)), inc.mfderiv_eq]
    rfl
  have hFi : ∀ y, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) F y) := by
    intro y
    rw [hFd]
    exact hinc.comp (hfi y)
  let D : N → (Fin (m + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin a) := fun y =>
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) F y
  let R : N → Submodule ℝ (EuclideanSpace ℝ (Fin a)) := fun y => LinearMap.range (D y).toLinearMap
  have hR : ∀ y, finrank ℝ (R y) = m + 1 := fun y =>
    (LinearMap.finrank_range_of_inj (f := (D y).toLinearMap) (hFi y)).trans (finrank_fin_fun ℝ)
  have hPc : Continuous fun y => (R y).starProjection := by
    refine continuous_iff_continuousAt.2 fun y₀ => ?_
    set c := chartAt (Fin (m + 1) → ℝ) y₀ with hc
    let G : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin a) := F ∘ c.symm
    have hG : ContDiffOn ℝ ∞ G c.target := by
      refine contMDiffOn_iff_contDiffOn.1 (hF.comp_contMDiffOn ?_)
      exact contMDiffOn_chart_symm
    have hGd : ContinuousOn (fderiv ℝ G) c.target :=
      hG.continuousOn_fderiv_of_isOpen c.open_target (by simp)
    have hchain : ∀ y ∈ c.source, D y =
        (fderiv ℝ G (c y)).comp (mfderiv I I c y) ∧ Surjective (mfderiv I I c y) ∧
          Injective (fderiv ℝ G (c y)) := by
      intro y hy
      have hcd : MDifferentiableAt I I c y :=
        mdifferentiableAt_atlas (chart_mem_atlas _ y₀) hy
      have hGat : DifferentiableAt ℝ G (c y) :=
        ((hG.contDiffAt (c.open_target.mem_nhds (c.map_source hy))).differentiableAt (by simp))
      have he : F =ᶠ[𝓝 y] G ∘ c := by
        filter_upwards [c.open_source.mem_nhds hy] with z hz
        change F z = F (c.symm (c z))
        rw [c.left_inv hz]
      have h₁ : D y = (fderiv ℝ G (c y)).comp (mfderiv I I c y) := by
        change mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) F y = _
        rw [he.mfderiv_eq, mfderiv_comp y hGat.mdifferentiableAt hcd, mfderiv_eq_fderiv]
        rfl
      have h₂ : Surjective (mfderiv I I c y) := by
        have hmem : c ∈ atlas (Fin (m + 1) → ℝ) N := chart_mem_atlas _ y₀
        exact ((mdifferentiable_of_mem_atlas (I := I) hmem).mfderiv_bijective hy).2
      refine ⟨h₁, h₂, ?_⟩
      have h₃ : Injective ((fderiv ℝ G (c y)).comp (mfderiv I I c y)) := h₁ ▸ hFi y
      intro u v huv
      obtain ⟨u', rfl⟩ := h₂ u
      obtain ⟨v', rfl⟩ := h₂ v
      exact congrArg _ (h₃ huv)
    have hloc : ContinuousOn (fun y => (LinearMap.range (fderiv ℝ G (c y)).toLinearMap
        |>.starProjection)) c.source := by
      let ε : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
        PiLp.continuousLinearEquiv 2 ℝ _
      have h := continuousOn_starProjection_range
        (A := fun y => (fderiv ℝ G (c y)).comp ε.toContinuousLinearMap) (s := c.source)
        ((hGd.comp c.continuousOn c.mapsTo).clm_comp continuousOn_const)
        (fun y hy => (hchain y hy).2.2.comp ε.injective)
      refine h.congr fun y _ => ?_
      have e : LinearMap.range ((fderiv ℝ G (c y)).comp ε.toContinuousLinearMap).toLinearMap =
          LinearMap.range (fderiv ℝ G (c y)).toLinearMap :=
        LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range ε.toLinearEquiv)
      simp only [e]
    have hmem : c.source ∈ 𝓝 y₀ := c.open_source.mem_nhds (mem_chart_source _ y₀)
    refine (hloc.continuousAt hmem).congr ?_
    filter_upwards [hmem] with y hy
    have e : R y = LinearMap.range (fderiv ℝ G (c y)).toLinearMap := by
      change LinearMap.range (D y).toLinearMap = _
      rw [(hchain y hy).1]
      exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (hchain y hy).2.1)
    simp only [e]
  let Q : N → (Fin a → ℝ) →L[ℝ] (Fin a → ℝ) := fun y =>
    e.toContinuousLinearMap.comp
      (((R y)ᗮ.starProjection).comp e.symm.toContinuousLinearMap)
  have hQc : Continuous Q := by
    have h : Continuous fun y => (R y)ᗮ.starProjection := by
      have e' : (fun y => (R y)ᗮ.starProjection) =
          fun y => ContinuousLinearMap.id ℝ _ - (R y).starProjection :=
        funext fun y => Submodule.starProjection_orthogonal (R y)
      rw [e']
      exact continuous_const.sub hPc
    exact continuous_const.clm_comp (h.clm_comp continuous_const)
  have hQ : ∀ y (w : Fin a → ℝ), Q y w = w ↔ e.symm w ∈ (R y)ᗮ := by
    intro y w
    change e ((R y)ᗮ.starProjection (e.symm w)) = w ↔ _
    rw [← Submodule.starProjection_eq_self_iff]
    exact ⟨fun h => e.injective (h.trans (e.apply_symm_apply w).symm),
      fun h => by rw [h, e.apply_symm_apply]⟩
  have hQQ : ∀ y w, Q y (Q y w) = Q y w := by
    intro y w
    rw [hQ]
    change e.symm (e _) ∈ _
    rw [e.symm_apply_apply]
    exact Submodule.starProjection_apply_mem _ _
  have hQr : ∀ y, finrank ℝ (LinearMap.range (Q y).toLinearMap) = n := by
    intro y
    have h₁ : LinearMap.range (Q y).toLinearMap = (R y)ᗮ.map e.toLinearEquiv.toLinearMap := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨w, rfl⟩
        exact ⟨_, Submodule.starProjection_apply_mem _ _, rfl⟩
      · rintro _ ⟨u, hu, rfl⟩
        refine ⟨e u, ?_⟩
        refine (hQ y (e u)).2 ?_
        rw [e.symm_apply_apply]
        exact hu
    rw [h₁, LinearEquiv.finrank_map_eq]
    have h₂ := Submodule.finrank_add_finrank_orthogonal (R y)
    rw [hR, finrank_euclideanSpace_fin] at h₂
    omega
  let η : ProjectionBundle N :=
    { amb := a
      rank := n
      proj := ⟨Q, hQc⟩
      idem := fun y => ContinuousLinearMap.ext fun w => hQQ y w
      finrank_range := hQr }
  let κ := euclideanEmbedding m
  let V : CompactManifold.{u} (manifoldModel (m + 1)) :=
    { carrier := Recharted κ N
      compact := inferInstanceAs (CompactSpace N) }
  let d : Diffeomorph (manifoldModel (m + 1)) I V N ∞ := (rechartedDiffeomorph κ N).symm
  let φ : C(V, N) := ⟨d, d.continuous⟩
  let S := (appendStab (m + 1) n).symm
  let T : (x : V) → (TangentSpace (manifoldModel (m + 1)) x × (Fin a → ℝ) × (Fin 0 → ℝ)) →L[ℝ]
      (Fin (m + 1) → ℝ) × (Fin n → ℝ) × (Fin 0 → ℝ) := fun x =>
    let A : TangentSpace (manifoldModel (m + 1)) x →L[ℝ] (Fin a → ℝ) :=
      e.toContinuousLinearMap.comp
        (mfderiv (manifoldModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) (F ∘ d) x)
    let B : (TangentSpace (manifoldModel (m + 1)) x × (Fin a → ℝ) × (Fin 0 → ℝ)) →L[ℝ]
        (Fin a → ℝ) :=
      A.comp (ContinuousLinearMap.fst ℝ _ _) + (Q (d x)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    (ContinuousLinearEquiv.prodAssoc ℝ (Fin (m + 1) → ℝ) (Fin n → ℝ)
        (Fin 0 → ℝ)).toContinuousLinearMap.comp
      ((S.toContinuousLinearMap.comp B).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hT : ∀ (x : V) v w c, T x (v, w, c) =
      ((S (e (mfderiv (manifoldModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) (F ∘ d) x v) +
          Q (d x) w)).1,
        (S (e (mfderiv (manifoldModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) (F ∘ d) x v) +
          Q (d x) w)).2, c) := fun _ _ _ _ => rfl
  have hFd' : ∀ x : V, mfderiv (manifoldModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) (F ∘ d) x =
      (D (d x)).comp (mfderiv (manifoldModel (m + 1)) I d x) := fun x =>
    mfderiv_comp x (hF.mdifferentiableAt (by simp)) (d.mdifferentiable (by simp) x)
  have hdb : ∀ x : V, Bijective (mfderiv (manifoldModel (m + 1)) I d x) := by
    intro x
    have h := (d.mfderivToContinuousLinearEquiv (n := ∞) (by simp) x).bijective
    rw [← d.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact h
  let fr : StableFraming (manifoldModel (m + 1)) (η.pullback φ) 0 :=
    { toFun := T
      continuous := by
        have hFd1 : ContMDiff (manifoldModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞ (F ∘ d) :=
          hF.comp d.contMDiff
        have h₁ : Continuous fun p : TangentBundle (manifoldModel (m + 1)) V =>
            mfderiv (manifoldModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) (F ∘ d) p.proj p.2 := by
          have h := ContMDiff.continuous_tangentMap (n := ∞) hFd1 (by simp)
          exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph
            𝓘(ℝ, EuclideanSpace ℝ (Fin a))).continuous.comp h)
        have h₂ : Continuous fun p : TangentBundle (manifoldModel (m + 1)) V ×
            (Fin a → ℝ) × (Fin 0 → ℝ) =>
            e (mfderiv (manifoldModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) (F ∘ d)
              p.1.proj p.1.2) + Q (d p.1.proj) p.2.1 :=
          (e.continuous.comp (h₁.comp continuous_fst)).add
            ((hQc.comp (d.continuous.comp
              ((FiberBundle.continuous_proj _ _).comp continuous_fst))).clm_apply
                (continuous_fst.comp continuous_snd))
        have h₃ := S.continuous.comp h₂
        have h₄ : Continuous fun p : TangentBundle (manifoldModel (m + 1)) V ×
            (Fin a → ℝ) × (Fin 0 → ℝ) => p.2.2 := continuous_snd.comp continuous_snd
        exact ((continuous_fst.comp h₃).prodMk ((continuous_snd.comp h₃).prodMk h₄)).congr
          fun p => (hT p.1.proj p.1.2 p.2.1 p.2.2).symm
      apply_proj := fun x v w u => by
        refine (hT x v _ u).trans (Eq.trans ?_ (hT x v w u).symm)
        have hw : Q (d x) ((η.pullback φ).proj x w) = Q (d x) w := hQQ (d x) w
        rw [hw]
      bijOn := fun x => by
        refine ⟨fun _ _ => mem_univ _, ?_, ?_⟩
        · rintro ⟨v, w, c⟩ hw ⟨v', w', c'⟩ hw' h
          change Q (d x) w = w at hw
          change Q (d x) w' = w' at hw'
          replace h := (hT x v w c).symm.trans (h.trans (hT x v' w' c'))
          obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
          obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
          have h₄ := S.injective (Prod.ext h₁ h₂)
          rw [hw, hw', hFd'] at h₄
          set u := mfderiv (manifoldModel (m + 1)) I d x v with hu
          set u' := mfderiv (manifoldModel (m + 1)) I d x v' with hu'
          have h₅ : D (d x) u + e.symm w = D (d x) u' + e.symm w' := by
            refine e.injective ((map_add _ _ _).trans (Eq.trans ?_ (map_add _ _ _).symm))
            exact (congrArg (e (D (d x) u) + ·) (e.apply_symm_apply w)).trans
              (h₄.trans (congrArg (e (D (d x) u') + ·) (e.apply_symm_apply w')).symm)
          have hk : D (d x) u - D (d x) u' = e.symm w' - e.symm w := by
            rw [sub_eq_sub_iff_add_eq_add, h₅, add_comm]
          have hR₁ : D (d x) u - D (d x) u' ∈ R (d x) := sub_mem ⟨u, rfl⟩ ⟨u', rfl⟩
          have hR₂ : D (d x) u - D (d x) u' ∈ (R (d x))ᗮ :=
            hk ▸ sub_mem ((hQ _ _).1 hw') ((hQ _ _).1 hw)
          have h0 : D (d x) u - D (d x) u' = 0 :=
            inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hR₂ _ hR₁)
          have huu : u = u' := hFi (d x) (sub_eq_zero.1 h0)
          have hww : w = w' := by
            rw [h0, eq_comm, sub_eq_zero] at hk
            exact (e.symm.injective hk).symm
          exact Prod.ext ((hdb x).1 huu) (Prod.ext hww h₃)
        · rintro ⟨y₁, y₂, c⟩ _
          set z := e.symm (S.symm (y₁, y₂)) with hz
          obtain ⟨u, hu⟩ := (R (d x)).starProjection_apply_mem z
          obtain ⟨v, hv⟩ := (hdb x).2 u
          have hmem : z - (R (d x)).starProjection z ∈ (R (d x))ᗮ :=
            Submodule.sub_starProjection_mem_orthogonal z
          have hw : Q (d x) (e (z - (R (d x)).starProjection z)) =
              e (z - (R (d x)).starProjection z) :=
            (hQ _ _).2 (by rw [e.symm_apply_apply]; exact hmem)
          refine ⟨(v, e (z - (R (d x)).starProjection z), c), hw, ?_⟩
          have hsum : e (mfderiv (manifoldModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a))
              (F ∘ d) x v) + Q (d x) (e (z - (R (d x)).starProjection z)) = S.symm (y₁, y₂) := by
            have h₁ : mfderiv (manifoldModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a))
                (F ∘ d) x v = (R (d x)).starProjection z := by
              rw [hFd']
              change D (d x) (mfderiv (manifoldModel (m + 1)) I d x v) = _
              rw [hv]
              exact hu
            rw [hw, h₁, ← map_add, add_sub_cancel, hz, e.apply_symm_apply]
          refine (hT x v _ c).trans ?_
          rw [hsum, S.apply_symm_apply]
          rfl }
  exact ⟨η, { manifold := V, map := φ, stab := 0, framing := fr }, d, fun _ => rfl⟩

end Novikov.WallSurgery.Odd
