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

theorem hfit₁ {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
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
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    ∀ (hfinj : Function.Injective f),
    ∀ (hfc : Continuous f),
    let D : c.total → (Fin (n + 1) → ℝ) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w =>
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w);
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
      E.embed (E.collar₁ (x, s)) = (E.j₁ x, 1 - s.1 0)),
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ → ∀ u : (AmbientSpace (n + (n + 2))),
      u ∈ LinearMap.range (D (E.collar₁ (x, s))).toLinearMap ↔
        yV u ∈ range (mfderiv (closedModel n) 𝓘(ℝ, Fin (n + (n + 2)) → ℝ) E.j₁ x)),
    let ek : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) := (EuclideanSpace.equiv (Fin (n + 2)) ℝ);
    ∀ (B : c.total → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2)))),
    let b₁ : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) := (fun x =>
    yV.comp ((B (i₁ x)).comp
      (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))));
    ∀ (_ : Continuous b₁),
    ∀ (_ : ∀ x a, tV (B (i₁ x) a) = 0),
    ∀ (_ : ∀ (w : c.total) (a : EuclideanSpace ℝ (Fin (n + 2))),
      B w a ∈ LinearMap.range (D w).toLinearMap → a = 0),
    let S := (appendCoordinates n (n + 2));
    ∀ (_ : ∀ x : M₁.space, chartAt (Fin n → ℝ) x ∈
      IsManifold.maximalAtlas (closedModel n) ∞ M₁.space),
    let e₁ : M₁.space ≃ₜ range E.j₁ := ((E.contMDiff_j₁.continuous.isClosedEmbedding E.injective_j₁).isEmbedding.toHomeomorph);
    haveI : CompactSpace (range E.j₁) := e₁.compactSpace;
    let η : c.total ≃ₜ range f := ((hfc.isClosedEmbedding hfinj).isEmbedding.toHomeomorph);
    haveI : CompactSpace (range f) := η.compactSpace;
    let N₁ := (transported M₁ e₁);
    ∀ (_ : ∀ z, E.j₁ (e₁.symm z) = z.1),
    let γu : ℤ := (relativeGeneratorSign.{u} n);
    let s₁ : M₁.space → ℤ := (fun x =>
    chartSign N₁ (transportChart M₁ e₁ (chartAt (Fin n → ℝ) x)) (e₁ x)
        (mem_transportChart_source M₁ e₁ (mem_chart_source _ x)) *
      (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ (chartAt (Fin n → ℝ) x) x)
        (b₁ x)) : ℤ));
    ∀ (_ : ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, ∀ (x : M₁.space)
      (hx : x ∈ φ.source), s₁ x =
        chartSign N₁ (transportChart M₁ e₁ φ) (e₁ x) (mem_transportChart_source M₁ e₁ hx) *
          (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x)) : ℤ)),
    ∀ (_ : ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, ∀ x ∈ φ.source,
      Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x) ≠ 0),
    ∀ (_ : ∀ a : ℝ, a ≠ 0 → IsUnit (SignType.sign a : ℤ)),
    let τ : range E.j₁ → ℤ := (fun z => γu * s₁ (e₁.symm z));
    let z₁ := (fundamentalCycle M₁ e₁);
    ∀ (Tw : (m : ℕ) → Chains ℤ (range E.j₁) m →ₗ[ℤ] Chains ℤ (range E.j₁) m),
    let tw := (Tw n);
    let z₁' := (tw z₁);
    ∀ (hz₁'mem : z₁' ∈ (singularComplex ℤ (range E.j₁)).cycles n),
    ∀ (_ : ∀ z : range E.j₁, pointClass n z₁' hz₁'mem z =
      τ z • pointClass n z₁ (fundamentalCycle_mem M₁ e₁) z),
    let δ' : ℝ := (E.δ / 2);
    ∀ (_ : δ' < E.δ),
    let collar₁' : range E.j₁ × EuclideanHalfSpace 1 → range f := (fun p =>
    η (E.collar₁ (e₁.symm p.1, p.2)));
    ∀ (hco₁ : IsOpenEmbedding collar₁'),
    let Fo : range f → (Fin (n + (n + 2)) → ℝ) × ℝ := (fun w => T.symm w.1);
    let Bo : range f → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ := (fun w =>
    (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ).comp
      ((B (η.symm w)).comp (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))));
    ∀ (_ : ∀ y, Fo (η y) = E.embed y),
    let d₁ : Framed.BoundaryData n (n + 2) (Fin (n + (n + 2)) → ℝ) (range f) (range E.j₁) := (
    { collar := collar₁'
      isOpenEmbedding_collar := hco₁
      j := Subtype.val
      base := 1
      slope := -1
      normal := fun z => b₁ (e₁.symm z)
      cycle := z₁'
      cycle_mem := hz₁'mem });
    let γunit : ℤˣ := ((isUnit_relativeGeneratorSign.{u} n).unit);
    ∀ (_ : (γunit : ℤ) = γu),
    d₁.Fits Fo Bo δ' S γunit := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro h1inf _ i₁ _ E T yV _ f _ _ D hcoll₁ htan₁ ek B b₁ hb₁c htB₁ hcompl S hmax e₁ η N₁ he₁s γu
    s₁ hs₁φ hΔ₁ hsignunit τ _ _ _ z₁' hz₁'mem htwpoint _ hδ'lt collar₁' _ Fo Bo hFoη _ γunit hγunitv
  have : CompactSpace (range E.j₁) := e₁.compactSpace
  have : CompactSpace (range f) := η.compactSpace
  refine ⟨fun z s hs => ?_, fun z => ?_, fun z => ?_⟩
  · change Fo (η (E.collar₁ (e₁.symm z, s))) = (z.1, 1 + ((-1 : ℤ) : ℝ) * s.1 0)
    rw [hFoη, hcoll₁ _ _ (hs.trans_lt hδ'lt), he₁s, Int.cast_neg, Int.cast_one, neg_one_mul,
      ← sub_eq_add_neg]
  · have h1 : η.symm (collar₁' (z, halfLine 0 le_rfl)) = i₁ (e₁.symm z) := by
      change η.symm (η (E.collar₁ (e₁.symm z, halfLine 0 le_rfl))) = _
      rw [η.symm_apply_apply, E.collar₁_zero]
    refine ContinuousLinearMap.ext fun a => ?_
    change T.symm (B (η.symm (collar₁' (z, halfLine 0 le_rfl))) (ek.symm a)) =
      (b₁ (e₁.symm z) a, 0)
    rw [h1]
    exact Prod.ext rfl (htB₁ _ _)
  · set x := e₁.symm z with hx
    set φ := chartAt (Fin n → ℝ) x with hφdef
    have hφ := hmax x
    have hxφ : x ∈ φ.source := mem_chart_source _ x
    set φ' := transportChart M₁ e₁ φ with hφ'
    have hzφ : z ∈ φ'.source := by
      have h := mem_transportChart_source M₁ e₁ hxφ
      rwa [hx, e₁.apply_symm_apply] at h
    obtain ⟨ρ₀, hρ₀, hbox, g, hg, hg0, hgv, hgm, hcl⟩ := exists_box M₁ e₁ φ' z hzφ univ
      isOpen_univ (mem_univ _)
    set y : (Fin n → ℝ) → M₁.space := fun u => φ.symm (Framed.cubeBox n (φ' z) ρ₀ u) with hy
    have hbt : ∀ u, Framed.cubeBox n (φ' z) ρ₀ u ∈ φ.target := fun u => (hbox u).2.1
    have hyS : ∀ u, y u ∈ φ.source := fun u => φ.map_target (hbt u)
    have hφy : ∀ u, φ (y u) = Framed.cubeBox n (φ' z) ρ₀ u := fun u => φ.right_inv (hbt u)
    have hgy : ∀ u, g u = e₁ (y u) := fun u => hgv u
    have hjg : (Subtype.val ∘ g : (Fin n → ℝ) → Fin (n + (n + 2)) → ℝ) =
        (E.j₁ ∘ φ.symm) ∘ Framed.cubeBox n (φ' z) ρ₀ := by
      funext u
      change (g u).1 = E.j₁ (y u)
      rw [hgy]
      rfl
    have hjd : ∀ u, HasFDerivAt (Subtype.val ∘ g)
        ((Framed.chartDeriv E.j₁ φ (y u)).comp (Framed.cubeBoxDeriv ρ₀ u)) u := by
      intro u
      rw [hjg]
      refine HasFDerivAt.comp u ?_ (Framed.hasFDerivAt_cubeBox _ _ _)
      unfold Framed.chartDeriv
      rw [hφy]
      exact (((Framed.contDiffOn_comp_chart_symm E.contMDiff_j₁ hφ).contDiffAt
        (φ.open_target.mem_nhds (hbt u))).differentiableAt h1inf).hasFDerivAt
    have hbinj : ∀ u : Fin n → ℝ, Function.Injective (Framed.cubeBoxDeriv ρ₀ u) := fun u =>
      ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
        (isUnit_iff_ne_zero.2 (Framed.det_cubeBoxDeriv_pos hρ₀ u).ne'))).1
    set δf : (Fin n → ℝ) → ℝ := fun u =>
      Framed.splitDet S (Framed.chartDeriv E.j₁ φ (y u)) (b₁ (y u)) with hδf
    have hyc : Continuous y := by
      refine φ.symm.continuousOn.comp_continuous (Framed.contDiff_cubeBox _ _).continuous ?_
      exact hbt
    have hδfc : Continuous δf := by
      refine continuousOn_univ.1 (Framed.continuousOn_splitDet ?_ ?_)
      · exact ((Framed.continuousOn_chartDeriv E.contMDiff_j₁ hφ).comp_continuous hyc
          hyS).continuousOn
      · exact (hb₁c.comp hyc).continuousOn
    have hδf0 : ∀ u, δf u ≠ 0 := fun u => hΔ₁ φ hφ _ (hyS u)
    have hy0 : y 0 = x := by
      change φ.symm (Framed.cubeBox n (φ' z) ρ₀ 0) = x
      rw [Framed.cubeBox_zero]
      have h : φ' z = φ x := rfl
      rw [h, φ.left_inv hxφ]
    have he : IsUnit (SignType.sign (δf 0) : ℤ) := hsignunit _ (hδf0 0)
    set e : ℤˣ := he.unit with hedef
    have hev : (e : ℤ) = SignType.sign (δf 0) := rfl
    have hepos : ∀ u, 0 < ((e : ℤ) : ℝ) * δf u := by
      intro u
      refine Framed.pos_mul_of_continuous_of_ne_zero (s := univ) isPreconnected_univ
        hδfc.continuousOn (fun w _ => hδf0 w) (mem_univ 0) (mem_univ u) ?_
      rw [hev]
      rcases lt_or_gt_of_ne (hδf0 0) with h | h
      · rw [sign_neg h]
        change 0 < ((-1 : ℤ) : ℝ) * δf 0
        rw [Int.cast_neg, Int.cast_one, neg_one_mul]
        exact neg_pos.2 h
      · rw [sign_pos h]
        change 0 < ((1 : ℤ) : ℝ) * δf 0
        rwa [Int.cast_one, one_mul]
    refine ⟨g, e, hg, hg0, ?_, fun u => ?_, fun hm => ?_, fun u => ?_, ?_⟩
    · change ContDiff ℝ 1 (Subtype.val ∘ g)
      rw [hjg, contDiff_iff_contDiffAt]
      intro u
      refine ContDiffAt.comp u (((Framed.contDiffOn_comp_chart_symm E.contMDiff_j₁ hφ).contDiffAt
        (φ.open_target.mem_nhds (hbt u))).of_le (by exact_mod_cast le_top))
        (((Framed.contDiff_cubeBox _ _).of_le (by exact_mod_cast le_top)).contDiffAt)
    · change Function.Injective (fderiv ℝ (Subtype.val ∘ g) u)
      rw [(hjd u).fderiv]
      exact (Framed.injective_chartDeriv E.contMDiff_j₁ E.immersion_j₁ hφ (hyS u)).comp (hbinj u)
    · have hsg : τ z * chartSign (transported M₁ e₁) φ' z hzφ = ((γunit * e : ℤˣ) : ℤ) := by
        have h1 : chartSign (transported M₁ e₁) φ' z hzφ =
            chartSign N₁ φ' (e₁ x) (mem_transportChart_source M₁ e₁ hxφ) := by
          have key : ∀ (w : range E.j₁) (hw : w ∈ φ'.source), w = e₁ x →
              chartSign (transported M₁ e₁) φ' w hw =
                chartSign N₁ φ' (e₁ x) (mem_transportChart_source M₁ e₁ hxφ) := by
            rintro w hw rfl
            rfl
          exact key z hzφ (by rw [hx, e₁.apply_symm_apply])
        have h2 := hs₁φ φ hφ x hxφ
        have h3 : (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ φ x) (b₁ x)) : ℤ) =
            e := by
          rw [hev]
          change _ = (SignType.sign (Framed.splitDet S (Framed.chartDeriv E.j₁ φ (y 0))
            (b₁ (y 0))) : ℤ)
          rw [hy0]
        have h2' : s₁ x = chartSign (transported M₁ e₁) φ' z hzφ * (e : ℤ) :=
          h2.trans (by
            rw [h3]
            exact congrArg (· * (e : ℤ)) h1.symm)
        have h4 : chartSign (transported M₁ e₁) φ' z hzφ *
            chartSign (transported M₁ e₁) φ' z hzφ = 1 := by
          rcases Int.isUnit_iff.1 (isUnit_chartSign (transported M₁ e₁) φ' z hzφ) with h | h <;>
            rw [h] <;> rfl
        change γu * s₁ x * _ = _
        rw [Units.val_mul, hγunitv, h2']
        linear_combination (γu * (e : ℤ)) * h4
      have hcl' : pointClass n z₁' hz₁'mem z = ((γunit * e : ℤˣ) : ℤ) •
          (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({z}ᶜ : Set (range E.j₁)) g
            hgm).homologyMap n (localStandardClass n) := by
        rw [htwpoint, hcl, smul_smul, hsg]
      have key : ∀ (w : range E.j₁) (hw : g 0 = w) (hm' : MapsTo g ({0}ᶜ : Set (Fin n → ℝ))
          ({w}ᶜ : Set (range E.j₁))), pointClass n z₁' hz₁'mem w =
            ((γunit * e : ℤˣ) : ℤ) • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ))
              ({w}ᶜ : Set (range E.j₁)) g hm').homologyMap n (localStandardClass n) →
          pointClass n z₁' hz₁'mem (g 0) = ((γunit * e : ℤˣ) : ℤ) •
            (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({g 0}ᶜ : Set (range E.j₁)) g
              hm).homologyMap n (localStandardClass n) := by
        rintro w rfl hm' h
        exact h
      exact key z hg0 hgm hcl'
    · change 0 < ((e : ℤ) : ℝ) * Framed.splitDet S (fderiv ℝ (Subtype.val ∘ g) u)
        (b₁ (e₁.symm (g u)))
      have h1 : e₁.symm (g u) = y u := by rw [hgy, e₁.symm_apply_apply]
      rw [h1, (hjd u).fderiv, Framed.splitDet_comp_left, ← mul_assoc]
      exact mul_pos (hepos u) (Framed.det_cubeBoxDeriv_pos hρ₀ u)
    · intro u s hs a v r h
      change Bo (η (E.collar₁ (e₁.symm (g u), s))) a =
        (fderiv ℝ (Subtype.val ∘ g) u v, r) at h
      have h1 : e₁.symm (g u) = y u := by rw [hgy, e₁.symm_apply_apply]
      rw [h1, (hjd u).fderiv] at h
      have h2 : yV (B (E.collar₁ (y u, s)) (ek.symm a)) =
          Framed.chartDeriv E.j₁ φ (y u) (Framed.cubeBoxDeriv ρ₀ u v) := by
        have h3 := congrArg Prod.fst h
        change yV (B (η.symm (η (E.collar₁ (y u, s)))) (ek.symm a)) = _ at h3
        rwa [η.symm_apply_apply] at h3
      have h3 : B (E.collar₁ (y u, s)) (ek.symm a) ∈
          LinearMap.range (D (E.collar₁ (y u, s))).toLinearMap := by
        rw [htan₁ (y u) s (hs.trans_lt hδ'lt), h2,
          ← Framed.range_chartDeriv E.contMDiff_j₁ hφ (hyS u)]
        exact mem_range_self _
      exact ek.symm.injective ((hcompl _ _ h3).trans (map_zero _).symm)

end CobordantStep

end Novikov.HomotopySphere
