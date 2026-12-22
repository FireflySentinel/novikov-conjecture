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

theorem hj₀d {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (_ : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    ∀ (_ : (∞ : WithTop ℕ∞) ≠ 0),
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ x (v : TangentSpace (closedModel n) x),
      mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j₀ x v = 0 → v = 0 := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro h1inf _ x v hv
  have hl := F.isSmoothOpenEmbedding.isLocalDiffeomorph (x, 0)
  set g : M₀.space → Fin (n + (n + 2)) → ℝ := fun y => F.tube (y, 0) with hg
  have hgs : ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ g :=
    F.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.comp
      (contMDiff_id.prodMk contMDiff_const)
  have hgd : MDifferentiableAt (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) g x :=
    (hgs x).mdifferentiableAt h1inf
  have h1 := mfderiv_comp (I' := 𝓘(ℝ, Fin (n + (n + 2)) → ℝ)) x
    ((contDiff_cubeCoords (n + (n + 2))).contMDiff.contMDiffAt.mdifferentiableAt h1inf) hgd
  change mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ)
    (cubeCoords (n + (n + 2)) ∘ g) x v = 0 at hv
  rw [h1, mfderiv_eq_fderiv, (hasFDerivAt_cubeCoords _ _).fderiv] at hv
  have h2 : mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) g x v = 0 := by
    have hinj : Function.Injective (cubeCoordsDeriv (n + (n + 2)) (g x)) := by
      have h := (det_cubeCoordsDeriv_pos (n + (n + 2)) (g x)).ne'
      exact ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
        (isUnit_iff_ne_zero.2 h))).1
    exact hinj (hv.trans (map_zero _).symm)
  have hinv : MDifferentiableAt 𝓘(ℝ, Fin (n + (n + 2)) → ℝ)
      ((closedModel n).prod 𝓘(ℝ, Fin (n + 2) → ℝ)) hl.localInverse (g x) :=
    hl.contMDiffAt_localInverse.mdifferentiableAt h1inf
  set q : (Fin (n + (n + 2)) → ℝ) → M₀.space := fun w => (hl.localInverse w).1 with hq
  have hqd : MDifferentiableAt 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) (closedModel n) q (g x) :=
    (contMDiff_fst.contMDiffAt.mdifferentiableAt h1inf).comp (g x) hinv
  have hid : q ∘ g =ᶠ[𝓝 x] id := by
    have h3 : ∀ᶠ y in 𝓝 x, (y, (0 : Fin (n + 2) → ℝ)) ∈ hl.localInverse.target :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hl.localInverse.open_target.mem_nhds hl.localInverse_mem_target)
    filter_upwards [h3] with y hy
    exact congrArg Prod.fst (hl.localInverse_left_inv hy)
  have h4 := mfderiv_comp (I' := 𝓘(ℝ, Fin (n + (n + 2)) → ℝ)) x hqd hgd
  rw [hid.mfderiv_eq, mfderiv_id] at h4
  have h5 := DFunLike.congr_fun h4 v
  change v = mfderiv 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) (closedModel n) q (g x)
    (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) g x v) at h5
  rw [h2, map_zero] at h5
  exact h5

theorem htan {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    ∀ (_ : (∞ : WithTop ℕ∞) ≠ 0),
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := ((ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let tV : (AmbientSpace (n + (n + 2))) →L[ℝ] ℝ := ((ContinuousLinearMap.snd ℝ (Fin (n + (n + 2)) → ℝ) ℝ).comp
      (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    ∀ (_ : ∀ u : (AmbientSpace (n + (n + 2))), T (yV u, tV u) = u),
    ∀ (_ : ∀ a, yV (T a) = a.1),
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    ∀ (_ : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) ∞ f),
    let D : c.total → (Fin (n + 1) → ℝ) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w =>
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w);
    ∀ (_ : ∀ w, Function.Injective (D w)),
    ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
      [IsManifold (closedModel n) ∞ X] (cl : X × EuclideanHalfSpace 1 → c.total),
      IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) cl →
      ∀ (j : X → Fin (n + (n + 2)) → ℝ),
      ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ j →
      (∀ x (v : TangentSpace (closedModel n) x),
        mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j x v = 0 → v = 0) →
      (∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ → (E.embed (cl (x, s))).1 = j x) →
      ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ → ∀ u : (AmbientSpace (n + (n + 2))),
        u ∈ LinearMap.range (D (cl (x, s))).toLinearMap ↔
          yV u ∈ range (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j x) := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro h1inf _ _ _ E T yV tV hTyt hyT f hfs D hDinj X _ _ _ cl hcl j hjs hji hemb x s hs
  set R := LinearMap.range (mfderiv (closedModel n)
    𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j x).toLinearMap with hR
  set S : Submodule ℝ (AmbientSpace (n + (n + 2))) := R.comap yV.toLinearMap with hS
  have hle : LinearMap.range (D (cl (x, s))).toLinearMap ≤ S := by
    rintro _ ⟨v, rfl⟩
    change yV (D (cl (x, s)) v) ∈ R
    have hld := hcl.isLocalDiffeomorph (x, s)
    have hinv : MDifferentiableAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1))
        hld.localInverse (cl (x, s)) := hld.contMDiffAt_localInverse.mdifferentiableAt h1inf
    have hcld : MDifferentiableAt ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) cl
        (x, s) := (hcl.isLocalDiffeomorph.contMDiff _).mdifferentiableAt h1inf
    have hinveq : hld.localInverse (cl (x, s)) = (x, s) :=
      hld.localInverse_left_inv hld.localInverse_mem_target
    set q : c.total → X := fun w => (hld.localInverse w).1 with hq
    have hqd : MDifferentiableAt (manifoldModel (n + 1)) (closedModel n) q (cl (x, s)) :=
      (contMDiff_fst.contMDiffAt.mdifferentiableAt h1inf).comp (cl (x, s)) hinv
    have hqx : q (cl (x, s)) = x := congrArg Prod.fst hinveq
    have heq : (fun w => yV (f w)) =ᶠ[𝓝 (cl (x, s))] j ∘ q := by
      have h2 : ∀ᶠ w in 𝓝 (cl (x, s)), (hld.localInverse w).2.1 0 < E.δ := by
        have h3 : ContinuousAt (fun w => (hld.localInverse w).2.1 0) (cl (x, s)) :=
          (Framed.continuous_height.comp continuous_snd).continuousAt.comp
            hld.continuousAt_localInverse
        refine h3.eventually_lt_const ?_
        change (hld.localInverse (cl (x, s))).2.1 0 < E.δ
        rw [hinveq]
        exact hs
      filter_upwards [h2, hld.localInverse_open_source.mem_nhds
        hld.localInverse_mem_source] with w hw hws
      have h4 : cl (hld.localInverse w) = w := hld.localInverse_right_inv hws
      change yV (T (E.embed w)) = j (q w)
      rw [hyT]
      conv_lhs => rw [← h4]
      exact hemb _ _ hw
    have hfd : MDifferentiableAt (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f (cl (x, s)) :=
      (hfs _).mdifferentiableAt h1inf
    have h5 := mfderiv_comp (I' := 𝓘(ℝ, (AmbientSpace (n + (n + 2))))) (cl (x, s))
      yV.differentiableAt.mdifferentiableAt hfd
    rw [mfderiv_eq_fderiv, yV.fderiv] at h5
    have hjd : MDifferentiableAt (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j
        (q (cl (x, s))) := (hjs _).mdifferentiableAt h1inf
    have h6 := mfderiv_comp (I' := closedModel n) (cl (x, s)) hjd hqd
    have h7 : mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) (fun w => yV (f w))
        (cl (x, s)) = mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) (j ∘ q)
        (cl (x, s)) := heq.mfderiv_eq
    change mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) (yV ∘ f) (cl (x, s)) =
      _ at h7
    rw [h5, h6, hqx] at h7
    have h8 := DFunLike.congr_fun h7 v
    exact ⟨mfderiv (manifoldModel (n + 1)) (closedModel n) q (cl (x, s)) v, h8.symm⟩
  have hfinS : finrank ℝ S ≤ n + 1 := by
    have hRfin : finrank ℝ R = n := by
      rw [LinearMap.finrank_range_of_inj (show Function.Injective (mfderiv (closedModel n)
        𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j x).toLinearMap from
          (injective_iff_map_eq_zero _).2 fun v hv => hji x v hv)]
      exact finrank_fin_fun ℝ
    let Φ : S →ₗ[ℝ] R × ℝ :=
      ((yV.toLinearMap.comp S.subtype).codRestrict R fun u => u.2).prod
        (tV.toLinearMap.comp S.subtype)
    have hΦ : Function.Injective Φ := by
      intro a b h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h1' : yV a.1 = yV b.1 := congrArg Subtype.val h1
      refine Subtype.ext ?_
      rw [← hTyt a.1, ← hTyt b.1, h1', show tV a.1 = tV b.1 from h2]
    refine (LinearMap.finrank_le_finrank_of_injective hΦ).trans_eq ?_
    rw [finrank_prod, hRfin, finrank_self]
  have heqS : LinearMap.range (D (cl (x, s))).toLinearMap = S := by
    refine Submodule.eq_of_le_of_finrank_le hle (hfinS.trans_eq ?_)
    rw [LinearMap.finrank_range_of_inj (hDinj _), finrank_fin_fun]
  intro u
  rw [heqS]
  rfl

end CobordantStep

end Novikov.HomotopySphere
