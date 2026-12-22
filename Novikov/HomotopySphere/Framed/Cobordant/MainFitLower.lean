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

theorem hfit₀ {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    ∀ (_ : (∞ : WithTop ℕ∞) ≠ 0),
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (_ : ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ j₀),
    ∀ (hj₀inj : Function.Injective j₀),
    ∀ (_ : ∀ x (v : TangentSpace (closedModel n) x),
      mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j₀ x v = 0 → v = 0),
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let yV : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := ((ContinuousLinearMap.fst ℝ _ ℝ).comp (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let tV : (AmbientSpace (n + (n + 2))) →L[ℝ] ℝ := ((ContinuousLinearMap.snd ℝ (Fin (n + (n + 2)) → ℝ) ℝ).comp
      (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ));
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    ∀ (hfinj : Function.Injective f),
    ∀ (hfc : Continuous f),
    let D : c.total → (Fin (n + 1) → ℝ) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w =>
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w);
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
      E.embed (E.collar₀ (x, s)) = (j₀ x, s.1 0)),
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ → ∀ u : (AmbientSpace (n + (n + 2))),
      u ∈ LinearMap.range (D (E.collar₀ (x, s))).toLinearMap ↔
        yV u ∈ range (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) j₀ x)),
    let ek : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) := (EuclideanSpace.equiv (Fin (n + 2)) ℝ);
    let H₀ : M₀.space → (AmbientSpace (n + (n + 2))) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) := (fun x =>
    (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))).comp
      ((fderiv ℝ F.datum.map (j₀ x)).comp yV));
    let Had : M₀.space → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun x =>
    ContinuousLinearMap.adjoint (H₀ x));
    let A₀ : M₀.space → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun x =>
    (Had x).comp (Ring.inverse (Framed.gram (Had x))));
    ∀ (hj₀c : Continuous j₀),
    ∀ (B : c.total → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2)))),
    ∀ (_ : ∀ x, B (i₀ x) = A₀ x),
    let b₀ : M₀.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := (fun x =>
    yV.comp ((A₀ x).comp (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))));
    ∀ (_ : ∀ x a, tV (B (i₀ x) a) = 0),
    ∀ (_ : ∀ (w : c.total) (a : EuclideanSpace ℝ (Fin (n + 2))),
      B w a ∈ LinearMap.range (D w).toLinearMap → a = 0),
    let S := (appendCoordinates n (n + 2));
    let e₀ : M₀.space ≃ₜ range j₀ := ((hj₀c.isClosedEmbedding hj₀inj).isEmbedding.toHomeomorph);
    haveI : CompactSpace (range j₀) := e₀.compactSpace;
    let η : c.total ≃ₜ range f := ((hfc.isClosedEmbedding hfinj).isEmbedding.toHomeomorph);
    haveI : CompactSpace (range f) := η.compactSpace;
    ∀ (_ : ∀ z, j₀ (e₀.symm z) = z.1),
    let γu : ℤ := (relativeGeneratorSign.{u} n);
    let z₀ := (fundamentalCycle M₀ e₀);
    ∀ (_ : ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₀.space, IsPositiveChart M₀ φ →
      ∀ y ∈ φ.source, 0 < Framed.splitDet S (Framed.chartDeriv j₀ φ y) (b₀ y)),
    let δ' : ℝ := (E.δ / 2);
    ∀ (_ : δ' < E.δ),
    let collar₀' : range j₀ × EuclideanHalfSpace 1 → range f := (fun p =>
    η (E.collar₀ (e₀.symm p.1, p.2)));
    ∀ (hco₀ : IsOpenEmbedding collar₀'),
    let Fo : range f → (Fin (n + (n + 2)) → ℝ) × ℝ := (fun w => T.symm w.1);
    let Bo : range f → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ := (fun w =>
    (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ).comp
      ((B (η.symm w)).comp (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))));
    ∀ (_ : ∀ y, Fo (η y) = E.embed y),
    let d₀ : Framed.BoundaryData n (n + 2) (Fin (n + (n + 2)) → ℝ) (range f) (range j₀) := (
    { collar := collar₀'
      isOpenEmbedding_collar := hco₀
      j := Subtype.val
      base := 0
      slope := 1
      normal := fun z => b₀ (e₀.symm z)
      cycle := z₀
      cycle_mem := fundamentalCycle_mem M₀ e₀ });
    let γunit : ℤˣ := ((isUnit_relativeGeneratorSign.{u} n).unit);
    ∀ (_ : (γunit : ℤ) = γu),
    d₀.Fits Fo Bo δ' S γunit := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro h1inf i₀ _ j₀ hj₀ _ hj₀d E T yV _ f _ _ D hcoll₀ htan₀ ek _ _ A₀ _ B hB₀ b₀ htB₀ hcompl S e₀
    η he₀s γu z₀ hΔ₀ _ hδ'lt collar₀' _ Fo Bo hFoη _ _ hγunitv
  have : CompactSpace (range j₀) := e₀.compactSpace
  have : CompactSpace (range f) := η.compactSpace
  refine ⟨fun z s hs => ?_, fun z => ?_, fun z => ?_⟩
  · change Fo (η (E.collar₀ (e₀.symm z, s))) = (z.1, 0 + ((1 : ℤ) : ℝ) * s.1 0)
    rw [hFoη, hcoll₀ _ _ (hs.trans_lt hδ'lt), he₀s, Int.cast_one, one_mul, zero_add]
  · have h1 : η.symm (collar₀' (z, halfLine 0 le_rfl)) = i₀ (e₀.symm z) := by
      change η.symm (η (E.collar₀ (e₀.symm z, halfLine 0 le_rfl))) = _
      rw [η.symm_apply_apply, E.collar₀_zero]
    refine ContinuousLinearMap.ext fun a => ?_
    change T.symm (B (η.symm (collar₀' (z, halfLine 0 le_rfl))) (ek.symm a)) =
      (b₀ (e₀.symm z) a, 0)
    rw [h1]
    refine Prod.ext ?_ (htB₀ _ _)
    change yV (B (i₀ (e₀.symm z)) (ek.symm a)) = yV (A₀ (e₀.symm z) (ek.symm a))
    rw [hB₀]
  · set x := e₀.symm z with hx
    obtain ⟨φ, hφ, hxφ, hpφ, -⟩ := F.positive x
    set φ' := transportChart M₀ e₀ φ with hφ'
    have hzφ : z ∈ φ'.source := by
      have h := mem_transportChart_source M₀ e₀ hxφ
      rwa [hx, e₀.apply_symm_apply] at h
    obtain ⟨ρ₀, hρ₀, hbox, g, hg, hg0, hgv, hgm, hcl⟩ := exists_box M₀ e₀ φ' z hzφ univ
      isOpen_univ (mem_univ _)
    set y : (Fin n → ℝ) → M₀.space := fun u => φ.symm (Framed.cubeBox n (φ' z) ρ₀ u) with hy
    have hbt : ∀ u, Framed.cubeBox n (φ' z) ρ₀ u ∈ φ.target := fun u => (hbox u).2.1
    have hyS : ∀ u, y u ∈ φ.source := fun u => φ.map_target (hbt u)
    have hφy : ∀ u, φ (y u) = Framed.cubeBox n (φ' z) ρ₀ u := fun u => φ.right_inv (hbt u)
    have hgy : ∀ u, g u = e₀ (y u) := fun u => hgv u
    have hjg : (Subtype.val ∘ g : (Fin n → ℝ) → Fin (n + (n + 2)) → ℝ) =
        (j₀ ∘ φ.symm) ∘ Framed.cubeBox n (φ' z) ρ₀ := by
      funext u
      change (g u).1 = j₀ (y u)
      rw [hgy]
      rfl
    have hjd : ∀ u, HasFDerivAt (Subtype.val ∘ g)
        ((Framed.chartDeriv j₀ φ (y u)).comp (Framed.cubeBoxDeriv ρ₀ u)) u := by
      intro u
      rw [hjg]
      refine HasFDerivAt.comp u ?_ (Framed.hasFDerivAt_cubeBox _ _ _)
      unfold Framed.chartDeriv
      rw [hφy]
      exact (((Framed.contDiffOn_comp_chart_symm hj₀ hφ).contDiffAt
        (φ.open_target.mem_nhds (hbt u))).differentiableAt h1inf).hasFDerivAt
    have hbinj : ∀ u : Fin n → ℝ, Function.Injective (Framed.cubeBoxDeriv ρ₀ u) := fun u =>
      ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
        (isUnit_iff_ne_zero.2 (Framed.det_cubeBoxDeriv_pos hρ₀ u).ne'))).1
    refine ⟨g, 1, hg, hg0, ?_, fun u => ?_, fun hm => ?_, fun u => ?_, ?_⟩
    · change ContDiff ℝ 1 (Subtype.val ∘ g)
      rw [hjg, contDiff_iff_contDiffAt]
      intro u
      refine ContDiffAt.comp u (((Framed.contDiffOn_comp_chart_symm hj₀ hφ).contDiffAt
        (φ.open_target.mem_nhds (hbt u))).of_le (by exact_mod_cast le_top))
        (((Framed.contDiff_cubeBox _ _).of_le (by exact_mod_cast le_top)).contDiffAt)
    · change Function.Injective (fderiv ℝ (Subtype.val ∘ g) u)
      rw [(hjd u).fderiv]
      exact (Framed.injective_chartDeriv hj₀ hj₀d hφ (hyS u)).comp (hbinj u)
    · have hsg : chartSign (transported M₀ e₀) φ' z hzφ = γu := by
        have h := chartSign_of_isPositiveChart M₀ e₀ φ hpφ hxφ
        have key : ∀ (w : range j₀) (hw : w ∈ φ'.source), w = e₀ x →
            chartSign (transported M₀ e₀) φ' w hw = γu := by
          rintro w hw rfl
          exact h
        exact key z hzφ (by rw [hx, e₀.apply_symm_apply])
      rw [hsg] at hcl
      have key : ∀ (w : range j₀) (hw : g 0 = w) (hm' : MapsTo g ({0}ᶜ : Set (Fin n → ℝ))
          ({w}ᶜ : Set (range j₀))), pointClass n z₀ (fundamentalCycle_mem M₀ e₀) w =
            γu • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({w}ᶜ : Set (range j₀)) g
              hm').homologyMap n (localStandardClass n) →
          pointClass n z₀ (fundamentalCycle_mem M₀ e₀) (g 0) =
            γu • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({g 0}ᶜ : Set (range j₀)) g
              hm).homologyMap n (localStandardClass n) := by
        rintro w rfl hm' h
        exact h
      rw [mul_one, hγunitv]
      exact key z hg0 hgm hcl
    · change 0 < (((1 : ℤˣ) : ℤ) : ℝ) * Framed.splitDet S (fderiv ℝ (Subtype.val ∘ g) u)
        (b₀ (e₀.symm (g u)))
      have h1 : e₀.symm (g u) = y u := by rw [hgy, e₀.symm_apply_apply]
      rw [Units.val_one, Int.cast_one, one_mul, h1, (hjd u).fderiv, Framed.splitDet_comp_left]
      exact mul_pos (hΔ₀ φ hφ hpφ _ (hyS u)) (Framed.det_cubeBoxDeriv_pos hρ₀ u)
    · intro u s hs a v r h
      change Bo (η (E.collar₀ (e₀.symm (g u), s))) a =
        (fderiv ℝ (Subtype.val ∘ g) u v, r) at h
      have h1 : e₀.symm (g u) = y u := by rw [hgy, e₀.symm_apply_apply]
      rw [h1, (hjd u).fderiv] at h
      have h2 : yV (B (E.collar₀ (y u, s)) (ek.symm a)) =
          Framed.chartDeriv j₀ φ (y u) (Framed.cubeBoxDeriv ρ₀ u v) := by
        have h3 := congrArg Prod.fst h
        change yV (B (η.symm (η (E.collar₀ (y u, s)))) (ek.symm a)) = _ at h3
        rwa [η.symm_apply_apply] at h3
      have h3 : B (E.collar₀ (y u, s)) (ek.symm a) ∈
          LinearMap.range (D (E.collar₀ (y u, s))).toLinearMap := by
        rw [htan₀ (y u) s (hs.trans_lt hδ'lt), h2,
          ← Framed.range_chartDeriv hj₀ hφ (hyS u)]
        exact mem_range_self _
      exact ek.symm.injective ((hcompl _ _ h3).trans (map_zero _).symm)

end CobordantStep

end Novikov.HomotopySphere
