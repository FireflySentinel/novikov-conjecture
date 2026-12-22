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

theorem hparam {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (hj₀inj : Function.Injective j₀),
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    ∀ (_ : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) ∞ f),
    ∀ (hfinj : Function.Injective f),
    ∀ (hfc : Continuous f),
    let D : c.total → (Fin (n + 1) → ℝ) →L[ℝ] (AmbientSpace (n + (n + 2))) := (fun w =>
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (AmbientSpace (n + (n + 2)))) f w);
    let ek : EuclideanSpace ℝ (Fin (n + 2)) ≃L[ℝ] (Fin (n + 2) → ℝ) := (EuclideanSpace.equiv (Fin (n + 2)) ℝ);
    ∀ (hj₀c : Continuous j₀),
    ∀ (B : c.total → EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] (AmbientSpace (n + (n + 2)))),
    ∀ (_ : ∀ (w : c.total) (a : EuclideanSpace ℝ (Fin (n + 2))),
      B w a ∈ LinearMap.range (D w).toLinearMap → a = 0),
    let S := (appendCoordinates n (n + 2));
    let e₀ : M₀.space ≃ₜ range j₀ := ((hj₀c.isClosedEmbedding hj₀inj).isEmbedding.toHomeomorph);
    let e₁ : M₁.space ≃ₜ range E.j₁ := ((E.contMDiff_j₁.continuous.isClosedEmbedding E.injective_j₁).isEmbedding.toHomeomorph);
    haveI : CompactSpace (range j₀) := e₀.compactSpace;
    haveI : CompactSpace (range E.j₁) := e₁.compactSpace;
    let η : c.total ≃ₜ range f := ((hfc.isClosedEmbedding hfinj).isEmbedding.toHomeomorph);
    haveI : CompactSpace (range f) := η.compactSpace;
    let collar₀' : range j₀ × EuclideanHalfSpace 1 → range f := (fun p =>
    η (E.collar₀ (e₀.symm p.1, p.2)));
    let collar₁' : range E.j₁ × EuclideanHalfSpace 1 → range f := (fun p =>
    η (E.collar₁ (e₁.symm p.1, p.2)));
    ∀ (hco₀ : IsOpenEmbedding collar₀'),
    ∀ (hco₁ : IsOpenEmbedding collar₁'),
    let Fo : range f → (Fin (n + (n + 2)) → ℝ) × ℝ := (fun w => T.symm w.1);
    let Bo : range f → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ := (fun w =>
    (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ).comp
      ((B (η.symm w)).comp (ek.symm : (Fin (n + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))));
    let ι₀ : C(range j₀, range f) := (⟨fun z => collar₀' (z, halfLine 0 le_rfl),
    hco₀.continuous.comp (continuous_id.prodMk continuous_const)⟩);
    let ι₁ : C(range E.j₁, range f) := (⟨fun z => collar₁' (z, halfLine 0 le_rfl),
    hco₁.continuous.comp (continuous_id.prodMk continuous_const)⟩);
    ∀ (_ : ∀ x, ι₀ (e₀ x) = η (i₀ x)),
    ∀ (_ : ∀ x, ι₁ (e₁ x) = η (i₁ x)),
    ∀ (_ : ∀ z : range f, η.symm z ∈ (manifoldModel (n + 1)).boundary c.total →
      z ∈ range ι₀ ∪ range ι₁),
    ∀ (_ : ∀ y : c.total, y ∉ (manifoldModel (n + 1)).boundary c.total →
      ∃ r > (0 : ℝ), ball (extChartAt (manifoldModel (n + 1)) y y) r ⊆
          (extChartAt (manifoldModel (n + 1)) y).target ∩
            interior (range (manifoldModel (n + 1))) ∧
        ∀ a ∈ ball (extChartAt (manifoldModel (n + 1)) y y) r,
          (extChartAt (manifoldModel (n + 1)) y).symm a ∉
            (manifoldModel (n + 1)).boundary c.total),
    ∀ (_ : ∀ (y : c.total) (a : Fin (n + 1) → ℝ),
      a ∈ (extChartAt (manifoldModel (n + 1)) y).target ∩
        interior (range (manifoldModel (n + 1))) →
      DifferentiableAt ℝ (f ∘ (extChartAt (manifoldModel (n + 1)) y).symm) a ∧
      LinearMap.range (fderiv ℝ (f ∘ (extChartAt (manifoldModel (n + 1)) y).symm) a).toLinearMap =
        LinearMap.range (D ((extChartAt (manifoldModel (n + 1)) y).symm a)).toLinearMap ∧
      Function.Injective (fderiv ℝ (f ∘ (extChartAt (manifoldModel (n + 1)) y).symm) a)),
    let Jm : Fin 2 → Set (Fin (n + (n + 2)) → ℝ) := (![range j₀, range E.j₁]);
    haveI : ∀ i, CompactSpace (Jm i) := Fin.forall_fin_two.2
        ⟨inferInstanceAs (CompactSpace (range j₀)), inferInstanceAs (CompactSpace (range E.j₁))⟩;
    let ι : ∀ i, C(Jm i, range f) := (fun i => match i with
    | 0 => ι₀
    | 1 => ι₁);
    ∀ z : range f, z ∉ ⋃ i, range (ι i) →
      ∃ π : (Fin (n + 1) → ℝ) → ↥((⋃ i, range (ι i))ᶜ),
        Framed.IsParam (Framed.splitFrame S : (Fin (n + (n + 2)) → ℝ) × ℝ →L[ℝ]
          (Fin (n + 1) → ℝ) × (Fin (n + 2) → ℝ)) Fo Bo π ∧ (π 0).1 = z := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro _ _ j₀ _ E T f hfs _ _ D ek _ B hcompl S e₀ e₁ η _ _ _ _ Fo _ _ _ hι₀e hι₁e hrange hchartint
    hparamD Jm ι
  have : CompactSpace (range j₀) := e₀.compactSpace
  have : CompactSpace (range E.j₁) := e₁.compactSpace
  have : CompactSpace (range f) := η.compactSpace
  have : ∀ i, CompactSpace (Jm i) := Fin.forall_fin_two.2
        ⟨inferInstanceAs (CompactSpace (range j₀)), inferInstanceAs (CompactSpace (range E.j₁))⟩
  intro z hz
  set y := η.symm z with hy
  have hyb : y ∉ (manifoldModel (n + 1)).boundary c.total := by
    intro h
    rcases hrange z h with h | h
    · exact hz (mem_iUnion.2 ⟨0, h⟩)
    · exact hz (mem_iUnion.2 ⟨1, h⟩)
  obtain ⟨r, hr, hball, hnb⟩ := hchartint y hyb
  set ψ := extChartAt (manifoldModel (n + 1)) y with hψ
  set box := Framed.cubeBox (n + 1) (ψ y) r with hbox
  have hbm : ∀ u, box u ∈ ball (ψ y) r := fun u => Framed.cubeBox_mem_ball _ hr u
  have hbc : Continuous box := (Framed.contDiff_cubeBox _ _).continuous
  set q : (Fin (n + 1) → ℝ) → c.total := fun u => ψ.symm (box u) with hq
  have hqc : Continuous q :=
    (continuousOn_extChartAt_symm (I := manifoldModel (n + 1)) y).comp_continuous hbc
      fun u => (hball (hbm u)).1
  have hqinj : Function.Injective q := by
    intro a b h
    have h1 := congrArg ψ h
    rw [hq] at h1
    dsimp only at h1
    rw [ψ.right_inv (hball (hbm a)).1, ψ.right_inv (hball (hbm b)).1] at h1
    exact (Framed.isOpenEmbedding_cubeBox _ hr).injective h1
  have hqo : IsOpenMap q := by
    intro U hU
    have h1 : q '' U = (chartAt (ManifoldHalfSpace (n + 1)) y).source ∩
        chartAt (ManifoldHalfSpace (n + 1)) y ⁻¹' (manifoldModel (n + 1) ⁻¹' (box '' U)) := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        have h2 := (hball (hbm u)).1
        have h3 : q u ∈ ψ.source := ψ.map_target h2
        rw [hψ, extChartAt_source] at h3
        refine ⟨h3, u, hu, ?_⟩
        exact (ψ.right_inv h2).symm
      · rintro ⟨hw, u, hu, h⟩
        refine ⟨u, hu, ?_⟩
        have hw' : w ∈ ψ.source := by rwa [hψ, extChartAt_source]
        change ψ.symm (box u) = w
        rw [h]
        exact ψ.left_inv hw'
    rw [h1]
    exact (chartAt (ManifoldHalfSpace (n + 1)) y).isOpen_inter_preimage
      (((Framed.isOpenEmbedding_cubeBox _ hr).isOpenMap _ hU).preimage
        (manifoldModel (n + 1)).continuous)
  have hqe : IsOpenEmbedding q := IsOpenEmbedding.of_continuous_injective_isOpenMap hqc hqinj hqo
  have hmemc : ∀ u, η (q u) ∈ (⋃ i, range (ι i))ᶜ := by
    intro u h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    refine hnb _ (hbm u) ?_
    rw [c.boundary_total]
    revert hi
    match i with
    | 0 =>
      rintro ⟨w, hw⟩
      obtain ⟨x, rfl⟩ := e₀.surjective w
      refine Or.inl ⟨x, η.injective ?_⟩
      exact (hι₀e x).symm.trans hw
    | 1 =>
      rintro ⟨w, hw⟩
      obtain ⟨x, rfl⟩ := e₁.surjective w
      refine Or.inr ⟨x, η.injective ?_⟩
      exact (hι₁e x).symm.trans hw
  set π : (Fin (n + 1) → ℝ) → ↥((⋃ i, range (ι i))ᶜ) := fun u => ⟨η (q u), hmemc u⟩ with hπ
  have hπe : IsOpenEmbedding π := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((η.continuous.comp hqc).subtype_mk _)
      (fun a b h => hqinj (η.injective (congrArg Subtype.val h))) fun U hU => ?_
    have h1 : π '' U = Subtype.val ⁻¹' (η '' (q '' U)) := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨q u, ⟨u, hu, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
        exact ⟨u, hu, Subtype.ext h⟩
    rw [h1]
    exact (η.isOpenMap _ (hqo _ hU)).preimage continuous_subtype_val
  have hFπ : (fun u => Fo (π u).1) = (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ) ∘
      ((f ∘ ψ.symm) ∘ box) := by
    funext u
    change T.symm (η (q u)).1 = _
    rfl
  have hd : ∀ u, HasFDerivAt (fun u => Fo (π u).1)
      ((T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ).comp
        ((fderiv ℝ (f ∘ ψ.symm) (box u)).comp (Framed.cubeBoxDeriv r u))) u := by
    intro u
    rw [hFπ]
    exact (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ).hasFDerivAt.comp u
      ((hparamD y (box u) (hball (hbm u))).1.hasFDerivAt.comp u
        (Framed.hasFDerivAt_cubeBox _ _ _))
  have hcd : ContDiff ℝ 1 fun u => Fo (π u).1 := by
    rw [hFπ]
    refine (T.symm : (AmbientSpace (n + (n + 2))) →L[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ).contDiff.comp ?_
    have h1 : ContDiffOn ℝ ∞ (f ∘ ψ.symm) ψ.target :=
      contMDiffOn_iff_contDiffOn.1 (hfs.comp_contMDiffOn (contMDiffOn_extChartAt_symm y))
    refine contDiffOn_univ.1 ((h1.of_le (by exact_mod_cast le_top)).comp
      ((Framed.contDiff_cubeBox _ _).of_le (by exact_mod_cast le_top)).contDiffOn
      fun u _ => (hball (hbm u)).1)
  refine ⟨π, ⟨hπe, hcd, fun u => ?_⟩, ?_⟩
  · rw [(hd u).fderiv]
    refine Framed.frameDet_ne_zero (Framed.splitFrame S) fun v a hva => ?_
    obtain ⟨-, hrange', hinj'⟩ := hparamD y (box u) (hball (hbm u))
    have hbinj : Function.Injective (Framed.cubeBoxDeriv r u) :=
      ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
        (isUnit_iff_ne_zero.2 (Framed.det_cubeBoxDeriv_pos hr u).ne'))).1
    set d := fderiv ℝ (f ∘ ψ.symm) (box u) (Framed.cubeBoxDeriv r u v) with hd'
    have hπv : η.symm (π u).1 = q u := η.symm_apply_apply _
    have h1 : T.symm (d + B (q u) (ek.symm a)) = 0 := by
      rw [map_add]
      change T.symm d + T.symm (B (η.symm (π u).1) (ek.symm a)) = 0 at hva
      rwa [hπv] at hva
    have h2 : d + B (q u) (ek.symm a) = 0 := T.symm.injective (h1.trans (map_zero _).symm)
    have h3 : B (q u) (ek.symm a) ∈ LinearMap.range (D (q u)).toLinearMap := by
      have h4 : d ∈ LinearMap.range (D (q u)).toLinearMap := by
        change d ∈ LinearMap.range (D (ψ.symm (box u))).toLinearMap
        rw [← hrange']
        exact ⟨_, rfl⟩
      rw [show B (q u) (ek.symm a) = -d from eq_neg_of_add_eq_zero_right h2]
      exact Submodule.neg_mem _ h4
    have ha : ek.symm a = 0 := hcompl _ _ h3
    refine ⟨?_, ek.symm.injective (ha.trans (map_zero _).symm)⟩
    rw [ha, map_zero, add_zero] at h2
    exact hbinj ((hinj' (h2.trans (map_zero _).symm)).trans (map_zero _).symm)
  · change η (q 0) = z
    have h : q 0 = y := by
      change ψ.symm (box 0) = y
      rw [hbox, Framed.cubeBox_zero]
      exact extChartAt_to_inv y
    rw [h, hy, η.apply_symm_apply]

end CobordantStep

end Novikov.HomotopySphere
