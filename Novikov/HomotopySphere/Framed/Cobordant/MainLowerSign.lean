module

public import Novikov.HomotopySphere.Framed.Cobordant.MainBase

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace
open CategoryTheory AlgebraicTopology
open OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.HomotopySphere

universe u


open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding)

namespace CobordantStep

set_option maxHeartbeats 40000000

theorem hΔ₀ {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    ∀ (_ : (∞ : WithTop ℕ∞) ≠ 0),
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (_ : ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ j₀),
    ∀ (_ : Function.Injective j₀),
    ∀ (_ : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := ((ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let ek : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) := (EuclideanSpace.equiv (Fin (n + 2)) ℝ);
    let H₀ : M₀.space → (AmbientSpace (n + (n + 2))) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) := (fun x =>
    (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))).comp
      ((fderiv ℝ F.datum.map (j₀ x)).comp yV));
    let Dv : M₀.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := (fun x =>
    fderiv ℝ (fun v => F.cubeTube (x, v)) 0);
    let Had : M₀.space → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun x =>
    ContinuousLinearMap.adjoint (H₀ x));
    let A₀ : M₀.space → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun x =>
    (Had x).comp (Ring.inverse (Framed.gram (Had x))));
    ∀ (_ : Continuous j₀),
    let b₀ : M₀.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := (fun x =>
    yV.comp ((A₀ x).comp (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))));
    let S := (appendCoordinates n (n + 2));
    ∀ (_ : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ)),
    ∀ (_ : ℝ),
    let γu : ℤ := (relativeGeneratorSign.{u} n);
    ∀ (_ : γu * γu = 1),
    ∀ (_ : ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₀.space, ∀ y ∈ φ.source,
      Framed.splitDet S (Framed.chartDeriv j₀ φ y) (b₀ y) =
        Framed.splitDet S (Framed.chartDeriv j₀ φ y) (Dv y)),
    ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₀.space, IsPositiveChart M₀ φ →
      ∀ y ∈ φ.source, 0 < Framed.splitDet S (Framed.chartDeriv j₀ φ y) (b₀ y) := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro h1inf _ _ j₀ hj₀ hj₀inj E T _ _ _ Dv _ _ hj₀c b₀ S b' ρ γu hγ2 hΔ₀shear
  have hγu : γu = (relativeGeneratorSign.{u} n) := rfl
  set f : c.total → (AmbientSpace (n + (n + 2))) := fun w => T (E.embed w)
  set Ψ : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ :=
    fun p =>
    E.j₁ p.1 + b' p.1 (Framed.cubeBox (n + 2) 0 ρ p.2)
  set cc :=
    (isOpenEmbedding_cubeCoords (n + (n + 2))).toOpenPartialHomeomorph
    (cubeCoords (n + (n + 2)))
  set tube : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := fun p => cc.symm (Ψ p) with htube
  set e₀ : M₀.space ≃ₜ range j₀ := (hj₀c.isClosedEmbedding hj₀inj).isEmbedding.toHomeomorph
  have : CompactSpace (range j₀) := e₀.compactSpace
  set N₀ := transported M₀ e₀
  intro φ hφ hpφ y hy
  obtain ⟨ψ, hψ, hyψ, hpψ, hdet⟩ := F.positive y
  have h1 : 0 < Framed.splitDet S (Framed.chartDeriv j₀ ψ y) (b₀ y) := by
    rw [hΔ₀shear ψ hψ y hyψ]
    set t : (Fin n → ℝ) × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ :=
      fun q => F.tube (ψ.symm q.1, q.2) with ht
    have htd : DifferentiableAt ℝ t (ψ y, 0) := by
      have h1 : ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × (Fin (n + 2) → ℝ))
          ((closedModel n).prod 𝓘(ℝ, Fin (n + 2) → ℝ)) ∞
          (fun q : (Fin n → ℝ) × (Fin (n + 2) → ℝ) => (ψ.symm q.1, q.2))
          (ψ.target ×ˢ univ) := by
        refine ContMDiffOn.prodMk ?_ contDiff_snd.contMDiff.contMDiffOn
        exact (contMDiffOn_symm_of_mem_maximalAtlas hψ).comp
          contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1
      have h2 : ContDiffOn ℝ ∞ t (ψ.target ×ˢ univ) := contMDiffOn_iff_contDiffOn.1
        (F.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.comp_contMDiffOn h1)
      exact (h2.contDiffAt ((ψ.open_target.prod isOpen_univ).mem_nhds
        ⟨ψ.map_source hyψ, mem_univ _⟩)).differentiableAt h1inf
    set Dt := fderiv ℝ t (ψ y, 0) with hDt
    have htube : (fun w => tubeInChart F.tube ψ w) = t ∘ (S.symm :
        (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin (n + 2) → ℝ)) := rfl
    have hSapp : S.symm (Fin.append (ψ y) 0) = (ψ y, 0) := by
      rw [← show S (ψ y, 0) = Fin.append (ψ y) 0 from rfl, S.symm_apply_apply]
    have hfd : fderiv ℝ (tubeInChart F.tube ψ) (Fin.append (ψ y) 0) = Dt.comp (S.symm :
        (Fin (n + (n + 2)) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin (n + 2) → ℝ)) := by
      have h := (S.symm : (Fin (n + (n + 2)) → ℝ) →L[ℝ]
        (Fin n → ℝ) × (Fin (n + 2) → ℝ)).hasFDerivAt (x := Fin.append (ψ y) 0)
      have h' : HasFDerivAt t Dt ((S.symm : (Fin (n + (n + 2)) → ℝ) →L[ℝ]
          (Fin n → ℝ) × (Fin (n + 2) → ℝ)) (Fin.append (ψ y) 0)) := by
        change HasFDerivAt t Dt (S.symm (Fin.append (ψ y) 0))
        rw [hSapp]
        exact htd.hasFDerivAt
      exact (h'.comp _ h).fderiv
    set Dcc := cubeCoordsDeriv (n + (n + 2)) (F.tube (y, 0)) with hDcc
    have hty : t (ψ y, 0) = F.tube (y, 0) := by
      change F.tube (ψ.symm (ψ y), 0) = F.tube (y, 0)
      rw [ψ.left_inv hyψ]
    have hcomp : HasFDerivAt (fun q : (Fin n → ℝ) × (Fin (n + 2) → ℝ) =>
        F.cubeTube (ψ.symm q.1, q.2)) (Dcc.comp Dt) (ψ y, 0) := by
      have h := hasFDerivAt_cubeCoords (n + (n + 2)) (t (ψ y, 0))
      rw [hty] at h
      have h' : HasFDerivAt (cubeCoords (n + (n + 2))) Dcc (t (ψ y, 0)) := by
        rw [hty]
        exact h
      exact h'.comp (f := t) (ψ y, 0) htd.hasFDerivAt
    have hC : Framed.chartDeriv j₀ ψ y =
        (Dcc.comp Dt).comp (ContinuousLinearMap.inl ℝ _ _) := by
      have h := hcomp.comp (f := fun a : Fin n → ℝ => (a, (0 : Fin (n + 2) → ℝ))) (ψ y)
        ((hasFDerivAt_id (ψ y)).prodMk (hasFDerivAt_const (0 : Fin (n + 2) → ℝ) (ψ y)))
      exact h.fderiv
    have hV' : Dv y = (Dcc.comp Dt).comp (ContinuousLinearMap.inr ℝ _ _) := by
      have h := hcomp.comp (f := fun a : Fin (n + 2) → ℝ => (ψ y, a)) 0
        ((hasFDerivAt_const (ψ y) (0 : Fin (n + 2) → ℝ)).prodMk
          (hasFDerivAt_id (0 : Fin (n + 2) → ℝ)))
      have e : (fun a : Fin (n + 2) → ℝ => F.cubeTube (ψ.symm (ψ y), a)) =
          fun a => F.cubeTube (y, a) := by rw [ψ.left_inv hyψ]
      change HasFDerivAt (fun a : Fin (n + 2) → ℝ => F.cubeTube (ψ.symm (ψ y), a)) _ 0 at h
      rw [e] at h
      exact h.fderiv
    have hsplit : Framed.splitDet S (Framed.chartDeriv j₀ ψ y) (Dv y) =
        Dcc.det * (fderiv ℝ (tubeInChart F.tube ψ) (Fin.append (ψ y) 0)).det := by
      rw [hfd]
      have hco : (Framed.chartDeriv j₀ ψ y).coprod (Dv y) = Dcc.comp Dt := by
        rw [hC, hV']
        refine ContinuousLinearMap.ext fun q => ?_
        change (Dcc.comp Dt) (q.1, 0) + (Dcc.comp Dt) (0, q.2) = (Dcc.comp Dt) q
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      unfold Framed.splitDet
      rw [hco]
      have e : ((S.symm : (Fin (n + (n + 2)) → ℝ) →L[ℝ]
            (Fin n → ℝ) × (Fin (n + 2) → ℝ)).comp (Dcc.comp Dt)).toLinearMap =
          (S.symm.toLinearEquiv : (Fin (n + (n + 2)) → ℝ) →ₗ[ℝ]
            (Fin n → ℝ) × (Fin (n + 2) → ℝ)) ∘ₗ
            (Dcc.toLinearMap ∘ₗ (Dt.comp (S.symm : (Fin (n + (n + 2)) → ℝ) →L[ℝ]
              (Fin n → ℝ) × (Fin (n + 2) → ℝ))).toLinearMap) ∘ₗ
            (S.symm.toLinearEquiv.symm : (Fin n → ℝ) × (Fin (n + 2) → ℝ) →ₗ[ℝ]
              (Fin (n + (n + 2)) → ℝ)) := by
        refine LinearMap.ext fun q => ?_
        change S.symm (Dcc (Dt q)) = S.symm (Dcc (Dt (S.symm (S q))))
        rw [S.symm_apply_apply]
      rw [e, LinearMap.det_conj, LinearMap.det_comp]
    rw [hsplit]
    exact mul_pos (det_cubeCoordsDeriv_pos _ _) hdet
  have htr := det_chartTransition_ne_zero hφ hψ hy hyψ
  have hfun : ((transportChart M₀ e₀ φ).symm.trans (transportChart M₀ e₀ ψ) :
      (Fin n → ℝ) → (Fin n → ℝ)) = φ.symm.trans ψ := by
    funext w
    change ψ (e₀.symm (e₀ (φ.symm w))) = ψ (φ.symm w)
    rw [e₀.symm_apply_apply]
  have hpt : transportChart M₀ e₀ φ (e₀ y) = φ y := by
    change φ (e₀.symm (e₀ y)) = φ y
    rw [e₀.symm_apply_apply]
  have h2 := chartSign_of_fderiv_transition N₀ (transportChart M₀ e₀ φ)
    (transportChart M₀ e₀ ψ) (e₀ y) (mem_transportChart_source M₀ e₀ hy)
    (mem_transportChart_source M₀ e₀ hyψ) (fderiv ℝ (φ.symm.trans ψ) (φ y))
    ((congrArg (fun g => fderiv ℝ g (transportChart M₀ e₀ φ (e₀ y))) hfun).trans
      (congrArg (fderiv ℝ (φ.symm.trans ψ)) hpt)) htr
  rw [chartSign_of_isPositiveChart M₀ e₀ φ hpφ hy, chartSign_of_isPositiveChart M₀ e₀ ψ hpψ hyψ,
    ← hγu] at h2
  have h3 : (SignType.sign (fderiv ℝ (φ.symm.trans ψ) (φ y)).det : ℤ) = 1 := by
    have h4 := congrArg (· * γu) h2
    simp only [mul_assoc, hγ2, mul_one] at h4
    exact h4.symm
  have h4 : 0 < (fderiv ℝ (φ.symm.trans ψ) (φ y)).det := by
    rcases lt_or_gt_of_ne htr with h | h
    · rw [sign_neg h] at h3
      exact absurd h3 (by decide)
    · exact h
  rw [Framed.chartDeriv_transition hj₀ hφ hψ hy hyψ, Framed.splitDet_comp_left]
  exact mul_pos h1 h4

end CobordantStep

end Novikov.HomotopySphere
