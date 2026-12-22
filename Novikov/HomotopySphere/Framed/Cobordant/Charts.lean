module

public import Novikov.HomotopySphere.PontryaginThom
public import Novikov.HomotopySphere.Framed.Generator
public import Novikov.HomotopySphere.Framed.Cobordant.LocalTransfer
public import Novikov.HomotopySphere.Framed.Cobordant.Orientation

@[expose] public section

noncomputable section

open Set Function Metric Topology CategoryTheory
open scoped Manifold ContDiff
open OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.HomotopySphere

universe u

variable {n : ℕ} (M : OrientedHomotopySphere.{u} n) {Z : Type} [TopologicalSpace Z] [T2Space Z]
  [CompactSpace Z] [SecondCountableTopology Z] (e : M.space ≃ₜ Z)

@[implicit_reducible]
def chartedSpaceTransport : ChartedSpace (Fin n → ℝ) Z where
  atlas := (fun c => e.symm.toOpenPartialHomeomorph.trans c) '' atlas (Fin n → ℝ) M.space
  chartAt z := e.symm.toOpenPartialHomeomorph.trans (chartAt (Fin n → ℝ) (e.symm z))
  mem_chart_source z := ⟨mem_univ _, mem_chart_source (Fin n → ℝ) (e.symm z)⟩
  chart_mem_atlas z := mem_image_of_mem _ (chart_mem_atlas (Fin n → ℝ) (e.symm z))

def transported : ClosedOrientedManifold.{0} n where
  space := TopCat.of Z
  hausdorff := inferInstanceAs (T2Space Z)
  compact := inferInstanceAs (CompactSpace Z)
  secondCountable := inferInstanceAs (SecondCountableTopology Z)
  charts := chartedSpaceTransport M e
  fundamentalClass := integralHomologyCongr (X := M.space) (Y := TopCat.of Z) e n M.fundamentalClass
  localOrientation z := by
    obtain ⟨f, hf⟩ := M.localOrientation (e.symm z)
    let h := localHomologyCongr (X := M.space) (Y := TopCat.of Z) e (e.symm z) z
      (e.apply_symm_apply z) n
    let b : localIntegralHomology (TopCat.of Z) z n ≃+ ℤ := h.symm.trans f.toAddEquiv
    let g : localIntegralHomology (TopCat.of Z) z n ≃ₗ[ℤ] ℤ :=
      { b with
        map_smul' := fun m x => by
          rw [RingHom.id_apply]
          exact (congrArg b (int_smul_eq_zsmul _ m x)).trans (map_zsmul b m x) }
    refine ⟨g, ?_⟩
    change f (h.symm (localIntegralHomologyMap (TopCat.of Z) z n _)) = 1
    rw [← localHomologyCongr_toLocal e (e.symm z) z (e.apply_symm_apply z),
      AddEquiv.symm_apply_apply]
    exact hf

def fundamentalCycle : Chains ℤ Z n :=
  ((singularComplex ℤ Z).exists_representative n
    (integralAbsoluteHomologyEquiv (TopCat.of Z) n (transported M e).fundamentalClass)).choose

theorem fundamentalCycle_mem : fundamentalCycle M e ∈ (singularComplex ℤ Z).cycles n :=
  ((singularComplex ℤ Z).exists_representative n
    (integralAbsoluteHomologyEquiv (TopCat.of Z) n
      (transported M e).fundamentalClass)).choose_spec.choose

theorem cycleClass_fundamentalCycle :
    (singularComplex ℤ Z).cycleClass (fundamentalCycle M e) (fundamentalCycle_mem M e) =
      integralAbsoluteHomologyEquiv (TopCat.of Z) n (transported M e).fundamentalClass :=
  ((singularComplex ℤ Z).exists_representative n
    (integralAbsoluteHomologyEquiv (TopCat.of Z) n
      (transported M e).fundamentalClass)).choose_spec.choose_spec

theorem pointClass_eq_chartSign (φ : OpenPartialHomeomorph Z (Fin n → ℝ)) (x : Z)
    (hx : x ∈ φ.source) (g : C(Fin n → ℝ, Z))
    (hgm : MapsTo g ({0}ᶜ : Set (Fin n → ℝ)) ({x}ᶜ : Set Z))
    (hcl : relativeEquivChains (TopCat.of Z) ({x}ᶜ : Set Z) n (chartLocalClass n φ x hx) =
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({x}ᶜ : Set Z) g hgm).homologyMap n
        (localStandardClass n)) :
    pointClass n (fundamentalCycle M e) (fundamentalCycle_mem M e) x =
      chartSign (transported M e) φ x hx •
        (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({x}ᶜ : Set Z) g hgm).homologyMap n
          (localStandardClass n) := by
  have h1 := manifoldLocalClass_eq_chartSign_smul (transported M e) φ x hx
  have h2 := (congrArg (fun a => relativeEquivChains (TopCat.of Z) ({x}ᶜ : Set Z) n a) h1).trans
    (map_zsmul (relativeEquivChains (TopCat.of Z) ({x}ᶜ : Set Z) n)
      (chartSign (transported M e) φ x hx) (chartLocalClass n φ x hx))
  replace h2 := h2.trans (congrArg (fun a => chartSign (transported M e) φ x hx • a) hcl)
  refine Eq.trans ?_ h2
  change _ = relativeEquivChains (TopCat.of Z) ({x}ᶜ : Set Z) n
    (manifoldLocalClass (transported M e) x)
  refine Eq.trans ?_ (relativeEquivChains_eq_local (TopCat.of Z) x n
    (manifoldLocalClass (transported M e) x)).symm
  change _ = integralLocalHomologyEquiv (TopCat.of Z) x n
    (HomologicalComplex.homologyMap (RealLocalHomology.Cycles.localChainsIso (TopCat.of Z) x).hom n
      (manifoldLocalClass (transported M e) x))
  have h3 : HomologicalComplex.homologyMap
      (RealLocalHomology.Cycles.localChainsIso (TopCat.of Z) x).hom n
        (manifoldLocalClass (transported M e) x) =
      localIntegralHomologyMap (TopCat.of Z) x n (transported M e).fundamentalClass :=
    ConcreteCategory.congr_hom ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) n).mapIso
        (RealLocalHomology.Cycles.localChainsIso (TopCat.of Z) x)).inv_hom_id _
  refine Eq.trans ?_ ((congrArg (integralLocalHomologyEquiv (TopCat.of Z) x n) h3).trans
    (integralLocalHomologyEquiv_projection (TopCat.of Z) x n
      (transported M e).fundamentalClass)).symm
  unfold pointClass
  rw [cycleClass_fundamentalCycle]

def relativeGeneratorSign (n : ℕ) : ℤ :=
  RealLocalHomology.Cycles.topEquiv n
    (relativeTransfer (X := TopCat.of (ULift.{u} (Fin n → ℝ))) (Z := TopCat.of (Fin n → ℝ))
      Homeomorph.ulift (ULift.up 0) (0 : Fin n → ℝ) rfl n (localGenerator.{u} n))

theorem relativeTransfer_localGenerator (n : ℕ) :
    relativeTransfer (X := TopCat.of (ULift.{u} (Fin n → ℝ))) (Z := TopCat.of (Fin n → ℝ))
      Homeomorph.ulift (ULift.up 0) (0 : Fin n → ℝ) rfl n (localGenerator.{u} n) =
      relativeGeneratorSign.{u} n • localStandardClass n := by
  refine (RealLocalHomology.Cycles.topEquiv n).injective ?_
  rw [map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  rfl

theorem isUnit_relativeGeneratorSign (n : ℕ) : IsUnit (relativeGeneratorSign.{u} n) := by
  set t := (relativeTransfer (X := TopCat.of (ULift.{u} (Fin n → ℝ)))
    (Z := TopCat.of (Fin n → ℝ)) Homeomorph.ulift (ULift.up 0) (0 : Fin n → ℝ) rfl n).trans
      (RealLocalHomology.Cycles.topEquiv n).toAddEquiv with ht
  obtain ⟨f, hf⟩ := (exists_localGenerator.{u} n).choose_spec
  change f (localGenerator.{u} n) = 1 at hf
  set a := t.symm 1 with ha
  have h1 : a = f a • localGenerator.{u} n := by
    refine f.injective ?_
    rw [map_zsmul, hf, smul_eq_mul, mul_one]
  have h2 := congrArg t h1
  rw [map_zsmul, ha, AddEquiv.apply_symm_apply] at h2
  exact IsUnit.of_mul_eq_one_right (f (t.symm 1)) h2.symm

theorem cubeBox_eq_add {p : ℕ} (c : Fin p → ℝ) (ρ : ℝ) (u : Fin p → ℝ) :
    Framed.cubeBox p c ρ u = c + Framed.cubeBox p 0 ρ u := by
  unfold Framed.cubeBox
  rw [zero_add]

theorem cubeBox_standardClass {p : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hm : MapsTo (⟨Framed.cubeBox p 0 ρ, (Framed.contDiff_cubeBox 0 ρ).continuous⟩ :
      C(Fin p → ℝ, Fin p → ℝ)) ({0}ᶜ : Set (Fin p → ℝ)) ({0}ᶜ : Set (Fin p → ℝ))) :
    (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin p → ℝ)) ({0}ᶜ : Set (Fin p → ℝ))
      ⟨Framed.cubeBox p 0 ρ, (Framed.contDiff_cubeBox 0 ρ).continuous⟩ hm).homologyMap p
        (localStandardClass p) = localStandardClass p := by
  have hid : MapsTo (ContinuousMap.id (Fin p → ℝ)) ({0}ᶜ : Set (Fin p → ℝ))
      ({0}ᶜ : Set (Fin p → ℝ)) := fun _ h => h
  let T : ContinuousMap.Homotopy (ContinuousMap.id (Fin p → ℝ))
      (⟨Framed.cubeBox p 0 ρ, (Framed.contDiff_cubeBox 0 ρ).continuous⟩ :
        C(Fin p → ℝ, Fin p → ℝ)) :=
    { toFun := fun q => (1 - (q.1 : ℝ)) • q.2 + (q.1 : ℝ) • Framed.cubeBox p 0 ρ q.2
      continuous_toFun := ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).smul continuous_snd).add
          ((continuous_subtype_val.comp continuous_fst).smul
            ((Framed.contDiff_cubeBox 0 ρ).continuous.comp continuous_snd))
      map_zero_left := fun y => by simp
      map_one_left := fun y => by simp }
  rw [← relative_homologyMap_eq_of_homotopy T ({0}ᶜ : Set (Fin p → ℝ))
    ({0}ᶜ : Set (Fin p → ℝ)) hid hm
    (fun t y hy => Framed.cubeBox_zero_segment_ne y hρ hy t) p (localStandardClass p)]
  have key : ∀ c : Relative.Homology ℤ ({0}ᶜ : Set (Fin p → ℝ)) p,
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin p → ℝ)) ({0}ᶜ : Set (Fin p → ℝ))
        (ContinuousMap.id (Fin p → ℝ)) hid).homologyMap p c = c := by
    intro c
    obtain ⟨z, hz, rfl⟩ := exists_relative_chain ({0}ᶜ : Set (Fin p → ℝ)) p c
    exact congrArg ((Relative.complex ℤ ({0}ᶜ : Set (Fin p → ℝ))).quotientMap p)
      (Subtype.ext (congrArg ((Chains.supportedComplex ℤ
        ({0}ᶜ : Set (Fin p → ℝ))).projection.f p) (push_id ℤ p z)))
  exact key _

theorem exists_box (φ : OpenPartialHomeomorph Z (Fin n → ℝ)) (x : Z) (hx : x ∈ φ.source)
    (O : Set (Fin n → ℝ)) (hO : IsOpen O) (hxO : φ x ∈ O) :
    ∃ ρ > (0 : ℝ), (∀ u, Framed.cubeBox n (φ x) ρ u ∈ O ∩ φ.target) ∧
      ∃ g : C(Fin n → ℝ, Z), IsOpenEmbedding g ∧ g 0 = x ∧
        (∀ u, g u = φ.symm (Framed.cubeBox n (φ x) ρ u)) ∧
        ∃ hgm : MapsTo g ({0}ᶜ : Set (Fin n → ℝ)) ({x}ᶜ : Set Z),
          pointClass n (fundamentalCycle M e) (fundamentalCycle_mem M e) x =
            chartSign (transported M e) φ x hx •
              (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({x}ᶜ : Set Z) g hgm).homologyMap n
                (localStandardClass n) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hO.inter φ.open_target) (φ x)
    ⟨hxO, φ.map_source hx⟩
  have hb : ∀ u, Framed.cubeBox n (φ x) ρ u ∈ O ∩ φ.target := fun u =>
    hball (Framed.cubeBox_mem_ball _ hρ u)
  have hge : IsOpenEmbedding fun u => φ.symm (Framed.cubeBox n (φ x) ρ u) := by
    have h1 : IsOpenEmbedding fun u =>
        (⟨Framed.cubeBox n (φ x) ρ u, (hb u).2⟩ : φ.target) :=
      (φ.open_target.isOpenEmbedding_subtypeVal.of_comp_iff _).1
        (Framed.isOpenEmbedding_cubeBox _ hρ)
    exact φ.symm.isOpenEmbedding_restrict.comp h1
  set g : C(Fin n → ℝ, Z) := ⟨fun u => φ.symm (Framed.cubeBox n (φ x) ρ u), hge.continuous⟩
    with hg
  have hg0 : g 0 = x := by
    change φ.symm (Framed.cubeBox n (φ x) ρ 0) = x
    rw [Framed.cubeBox_zero]
    exact φ.left_inv hx
  have hgm : MapsTo g ({0}ᶜ : Set (Fin n → ℝ)) ({x}ᶜ : Set Z) := fun u hu h =>
    hu (hge.injective (h.trans hg0.symm))
  refine ⟨ρ, hρ, hb, g, hge, hg0, fun _ => rfl, hgm, ?_⟩
  set ψ := (hge.toOpenPartialHomeomorph g).symm with hψ
  have hxψ : x ∈ ψ.source := by
    change x ∈ (hge.toOpenPartialHomeomorph g).target
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨0, hg0⟩
  have hcl := relativeEquivChains_embedding (p := n) g hge x hg0 hgm hxψ
  rw [pointClass_eq_chartSign M e ψ x hxψ g hgm hcl]
  refine congrArg (fun s : ℤ => s • _) ?_
  have hψx : ψ x = 0 := by
    change (hge.toOpenPartialHomeomorph g).symm x = 0
    rw [← hg0]
    exact hge.toOpenPartialHomeomorph_left_inv g
  have hτ : (ψ.symm.trans φ : (Fin n → ℝ) → (Fin n → ℝ)) = Framed.cubeBox n (φ x) ρ := by
    funext u
    change φ (φ.symm (Framed.cubeBox n (φ x) ρ u)) = _
    exact φ.right_inv (hb u).2
  have hd : fderiv ℝ (ψ.symm.trans φ) (ψ x) = Framed.cubeBoxDeriv ρ 0 := by
    rw [hψx, hτ]
    exact (Framed.hasFDerivAt_cubeBox _ _ _).fderiv
  have hpos := Framed.det_cubeBoxDeriv_pos hρ (0 : Fin n → ℝ)
  have h := chartSign_transition (transported M e) ψ φ x hxψ hx
    (ne_of_eq_of_ne (congrArg ContinuousLinearMap.det hd) hpos.ne')
  have hs : ((SignType.sign (fderiv ℝ (ψ.symm.trans φ) (ψ x)).det : SignType) : ℤ) = 1 := by
    have h1 : (fderiv ℝ (ψ.symm.trans φ) (ψ x)).det = (Framed.cubeBoxDeriv ρ (0 : Fin n → ℝ)).det :=
      congrArg ContinuousLinearMap.det hd
    exact (congrArg (fun t : ℝ => ((SignType.sign t : SignType) : ℤ)) h1).trans
      (by rw [sign_pos hpos]; rfl)
  exact (h.trans ((congrArg (fun t : ℤ => t * chartSign (transported M e) ψ x hxψ) hs).trans
    (one_mul _))).symm

def transportChart (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) :
    OpenPartialHomeomorph Z (Fin n → ℝ) :=
  e.symm.toOpenPartialHomeomorph.trans φ

omit [T2Space Z] [CompactSpace Z] [SecondCountableTopology Z] in
theorem mem_transportChart_source {φ : OpenPartialHomeomorph M.space (Fin n → ℝ)} {x : M.space}
    (hx : x ∈ φ.source) : e x ∈ (transportChart M e φ).source := by
  refine ⟨mem_univ _, ?_⟩
  change e.symm (e x) ∈ φ.source
  rwa [e.symm_apply_apply]

theorem chart_local_formula (φ : OpenPartialHomeomorph M.space (Fin n → ℝ))
    (x : (⟨φ.source, φ.open_source⟩ : TopologicalSpace.Opens M.space))
    (c : localIntegralHomology
      (TopCat.of (⟨φ.source, φ.open_source⟩ : TopologicalSpace.Opens M.space)) x n)
    (hc : injectiveLocalHomologyMap (Y := M.space)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) Subtype.val_injective x n c =
      localIntegralHomologyMap M.space x.1 n M.fundamentalClass)
    (f : TopCat.of (⟨φ.source, φ.open_source⟩ : TopologicalSpace.Opens M.space) ⟶
      TopCat.of (ULift.{u} (Fin n → ℝ)))
    (hfv : ∀ v, f v = ULift.up (φ v.1 - φ x.1)) (hf : Injective f) :
    relativeTransfer (X := TopCat.of (ULift.{u} (Fin n → ℝ))) (Z := TopCat.of (Fin n → ℝ))
        Homeomorph.ulift (f x) (0 : Fin n → ℝ) (by
          rw [hfv]
          exact sub_self (φ x.1)) n (injectiveLocalHomologyMap f hf x n c) =
      chartSign (transported M e) (transportChart M e φ) (e x.1)
        (mem_transportChart_source M e x.2) • localStandardClass n := by
  set U : Set Z := e '' φ.source with hU
  have hUo : IsOpen U := e.isOpenMap _ φ.open_source
  let eU : (TopCat.of (⟨φ.source, φ.open_source⟩ : TopologicalSpace.Opens M.space)) ≃ₜ
      TopCat.of U := e.image φ.source
  set x₀ : U := eU x with hx₀
  set φ' := transportChart M e φ with hφ'
  have hx' : e x.1 ∈ φ'.source := mem_transportChart_source M e x.2
  have hφx : φ' (e x.1) = φ x.1 := by
    change φ (e.symm (e x.1)) = φ x.1
    rw [e.symm_apply_apply]
  obtain ⟨ρ, hρ, hb, g, hg, hg0, hgv, hgm, hcl⟩ := exists_box M e φ' (e x.1) hx' univ isOpen_univ
    (mem_univ _)
  have hsrc : ∀ u, g u ∈ U := fun u => by
    have h1 := (hb u).2
    have h2 := φ'.map_target h1
    rw [← hgv] at h2
    refine ⟨e.symm (g u), h2.2, e.apply_symm_apply _⟩
  let g' : C(Fin n → ℝ, U) := ⟨fun u => ⟨g u, hsrc u⟩, g.continuous.subtype_mk _⟩
  have hg'0 : g' 0 = x₀ := Subtype.ext hg0
  have hg'm : MapsTo g' ({0}ᶜ : Set (Fin n → ℝ)) ({x₀}ᶜ : Set U) := fun u hu h =>
    hu (hg.injective ((congrArg Subtype.val h).trans hg0.symm))
  let ι : C(U, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  have hιm : MapsTo ι ({x₀}ᶜ : Set U) ({e x.1}ᶜ : Set Z) := fun y hy h => hy (Subtype.ext h)
  set c₀ := relativeTransfer (Z := TopCat.of U) eU x x₀ rfl n c with hc₀
  have h1 : (Relative.inducedMap ℤ ({x₀}ᶜ : Set U) ({e x.1}ᶜ : Set Z) ι hιm).homologyMap n c₀ =
      pointClass n (fundamentalCycle M e) (fundamentalCycle_mem M e) (e x.1) := by
    have h := relativeTransfer_injective (X' := M.space) (Z := TopCat.of U) (Z' := TopCat.of Z) eU e
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) Subtype.val_injective
      (TopCat.ofHom ι) Subtype.val_injective (fun _ => rfl) x x₀ rfl (e x.1) rfl rfl hιm n c
    refine h.symm.trans ?_
    rw [hc]
    erw [relativeTransfer_toLocal]
    unfold pointClass
    rw [cycleClass_fundamentalCycle]
    rfl
  have hq : (Relative.inducedMap ℤ ({x₀}ᶜ : Set U) ({e x.1}ᶜ : Set Z) ι hιm).QuasiIso := by
    refine relativeExcision_of_preimage ι (Set.ext fun y => ?_) hιm isOpen_compl_singleton
      hUo.isOpenEmbedding_subtypeVal (eq_univ_of_forall fun z => ?_)
    · exact ⟨fun hy h => hy (Subtype.ext h), fun hy h => hy (congrArg Subtype.val h)⟩
    · by_cases hz : z = e x.1
      · exact Or.inl ⟨x₀, hz.symm⟩
      · exact Or.inr hz
  have h2 : c₀ = chartSign (transported M e) φ' (e x.1) hx' •
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({x₀}ᶜ : Set U) g' hg'm).homologyMap n
        (localStandardClass n) := by
    refine (hq n).1 ?_
    rw [h1, hcl, map_zsmul, relativeInducedMap_comp]
    rfl
  let ψ₀ : C(U, Fin n → ℝ) := ⟨fun w => φ (e.symm w.1) - φ x.1, by
    have h3 : Continuous fun w : U => e.symm w.1 := e.symm.continuous.comp continuous_subtype_val
    refine (φ.continuousOn.comp_continuous h3 fun w => ?_).sub continuous_const
    obtain ⟨y, hy, hyw⟩ := w.2
    rw [← hyw, e.symm_apply_apply]
    exact hy⟩
  have hψm : MapsTo ψ₀ ({x₀}ᶜ : Set U) ({0}ᶜ : Set (Fin n → ℝ)) := by
    intro w hw h
    refine hw (Subtype.ext ?_)
    obtain ⟨y, hy, hyw⟩ := w.2
    have h3 : φ (e.symm w.1) = φ x.1 := sub_eq_zero.1 h
    rw [← hyw, e.symm_apply_apply] at h3
    change w.1 = e x.1
    rw [← hyw, φ.injOn hy x.2 h3]
  have hψinj : Injective (TopCat.ofHom ψ₀) := by
    intro a b h
    obtain ⟨y, hy, hya⟩ := a.2
    obtain ⟨y', hy', hyb⟩ := b.2
    have h5 : φ (e.symm a.1) - φ x.1 = φ (e.symm b.1) - φ x.1 := h
    have h6 := sub_left_injective h5
    rw [← hya, ← hyb, e.symm_apply_apply, e.symm_apply_apply] at h6
    exact Subtype.ext (by rw [← hya, ← hyb, φ.injOn hy hy' h6])
  have hψh : ∀ v, (Homeomorph.ulift : ULift.{u} (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (f v) =
      TopCat.ofHom ψ₀ (eU v) := by
    intro v
    have h1 : (eU v).1 = e v.1 := rfl
    change (f v).down = φ (e.symm (eU v).1) - φ x.1
    rw [hfv, h1, e.symm_apply_apply]
  have hz₀ : (Homeomorph.ulift : ULift.{u} (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (f x) =
      (0 : Fin n → ℝ) := by
    change (f x).down = 0
    rw [hfv]
    exact sub_self (φ x.1)
  have hz₁ : TopCat.ofHom ψ₀ x₀ = (0 : Fin n → ℝ) := by
    have h1 : x₀.1 = e x.1 := rfl
    change φ (e.symm x₀.1) - φ x.1 = 0
    rw [h1, e.symm_apply_apply, sub_self]
  have h3 := relativeTransfer_injective
    (X := TopCat.of (⟨φ.source, φ.open_source⟩ : TopologicalSpace.Opens M.space))
    (X' := TopCat.of (ULift.{u} (Fin n → ℝ))) (Z := TopCat.of U) (Z' := TopCat.of (Fin n → ℝ))
    eU Homeomorph.ulift f hf (TopCat.ofHom ψ₀) hψinj hψh x x₀ rfl (0 : Fin n → ℝ) hz₀ hz₁ hψm n c
  have hcomp : ψ₀.comp g' = ⟨Framed.cubeBox n 0 ρ, (Framed.contDiff_cubeBox 0 ρ).continuous⟩ := by
    refine ContinuousMap.ext fun v => ?_
    change φ (e.symm (g v)) - φ x.1 = Framed.cubeBox n 0 ρ v
    have h4 : φ (e.symm (g v)) = Framed.cubeBox n (φ' (e x.1)) ρ v := by
      rw [hgv]
      exact φ'.right_inv (hb v).2
    rw [h4, cubeBox_eq_add, hφx, add_sub_cancel_left]
  have key : ∀ (a : C(Fin n → ℝ, Fin n → ℝ))
      (ha : MapsTo a ({0}ᶜ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ))),
      a = ⟨Framed.cubeBox n 0 ρ, (Framed.contDiff_cubeBox 0 ρ).continuous⟩ →
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({0}ᶜ : Set (Fin n → ℝ)) a
        ha).homologyMap n (localStandardClass n) = localStandardClass n := by
    rintro a ha rfl
    exact cubeBox_standardClass hρ ha
  have h4 : (Relative.inducedMap ℤ ({x₀}ᶜ : Set U) ({0}ᶜ : Set (Fin n → ℝ)) ψ₀ hψm).homologyMap n
      c₀ = chartSign (transported M e) φ' (e x.1) hx' • localStandardClass n := by
    rw [h2, map_zsmul]
    refine congrArg _ ?_
    exact (relativeInducedMap_comp g' ψ₀ hg'm hψm n _).trans (key _ _ hcomp)
  exact h3.trans h4

theorem chartSign_of_isPositiveChart (φ : OpenPartialHomeomorph M.space (Fin n → ℝ))
    (h : IsPositiveChart M φ) {x : M.space} (hx : x ∈ φ.source) :
    chartSign (transported M e) (transportChart M e φ) (e x)
      (mem_transportChart_source M e hx) = relativeGeneratorSign.{u} n := by
  obtain ⟨c, hc, hg⟩ := h ⟨x, hx⟩
  have key := chart_local_formula M e φ ⟨x, hx⟩ c hc
    (TopCat.ofHom ⟨fun v => ULift.up (φ v.1 - φ x),
      continuous_uliftUp.comp
        ((φ.continuousOn.comp_continuous continuous_subtype_val fun v => v.2).sub
          continuous_const)⟩) (fun _ => rfl)
    (fun a b h => Subtype.ext (φ.injOn a.2 b.2 (sub_left_injective (congrArg ULift.down h))))
  have gen : ∀ (p : ULift.{u} (Fin n → ℝ)) (hp : p.down = 0)
      (a : localIntegralHomology (TopCat.of (ULift.{u} (Fin n → ℝ))) p n),
      HEq a (localGenerator.{u} n) →
      relativeTransfer (X := TopCat.of (ULift.{u} (Fin n → ℝ))) (Z := TopCat.of (Fin n → ℝ))
        Homeomorph.ulift p (0 : Fin n → ℝ) hp n a = relativeGeneratorSign.{u} n • localStandardClass n := by
    intro p hp a ha
    obtain ⟨p⟩ := p
    change p = 0 at hp
    subst hp
    rw [eq_of_heq ha]
    exact relativeTransfer_localGenerator n
  have h2 := gen _ (sub_self (φ x)) _ hg
  have h3 := key.symm.trans h2
  have h4 := congrArg (RealLocalHomology.Cycles.topEquiv n) h3
  simpa only [map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, smul_eq_mul,
    mul_one] using h4

theorem isPositiveChart_of_chartSign (φ : OpenPartialHomeomorph M.space (Fin n → ℝ))
    (h : ∀ (x : M.space) (hx : x ∈ φ.source),
      chartSign (transported M e) (transportChart M e φ) (e x)
        (mem_transportChart_source M e hx) = relativeGeneratorSign.{u} n) : IsPositiveChart M φ := by
  intro x
  have hval : Injective (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
      C((⟨φ.source, φ.open_source⟩ : TopologicalSpace.Opens M.space), M.space))) :=
    Subtype.val_injective
  obtain ⟨c, hc⟩ : ∃ c : localIntegralHomology
      (TopCat.of (⟨φ.source, φ.open_source⟩ : TopologicalSpace.Opens M.space)) x n,
      injectiveLocalHomologyMap (Y := M.space)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) Subtype.val_injective x n c =
        localIntegralHomologyMap M.space x.1 n M.fundamentalClass := by
    set U : Set Z := e '' φ.source with hU
    have hUo : IsOpen U := e.isOpenMap _ φ.open_source
    let eU : (TopCat.of (⟨φ.source, φ.open_source⟩ : TopologicalSpace.Opens M.space)) ≃ₜ
        TopCat.of U := e.image φ.source
    set x₀ : U := eU x with hx₀
    let ι : C(U, Z) := ⟨Subtype.val, continuous_subtype_val⟩
    have hιm : MapsTo ι ({x₀}ᶜ : Set U) ({e x.1}ᶜ : Set Z) := fun y hy h => hy (Subtype.ext h)
    have hq : (Relative.inducedMap ℤ ({x₀}ᶜ : Set U) ({e x.1}ᶜ : Set Z) ι hιm).QuasiIso := by
      refine relativeExcision_of_preimage ι (Set.ext fun y => ?_) hιm isOpen_compl_singleton
        hUo.isOpenEmbedding_subtypeVal (eq_univ_of_forall fun z => ?_)
      · exact ⟨fun hy h => hy (Subtype.ext h), fun hy h => hy (congrArg Subtype.val h)⟩
      · by_cases hz : z = e x.1
        · exact Or.inl ⟨x₀, hz.symm⟩
        · exact Or.inr hz
    set a := relativeTransfer (X := M.space) (Z := TopCat.of Z) e x.1 (e x.1) rfl n
      (localIntegralHomologyMap M.space x.1 n M.fundamentalClass) with ha
    obtain ⟨c₀, hc₀⟩ := (hq n).2 a
    refine ⟨(relativeTransfer (Z := TopCat.of U) eU x x₀ rfl n).symm c₀, ?_⟩
    refine (relativeTransfer (X := M.space) (Z := TopCat.of Z) e x.1 (e x.1) rfl n).injective ?_
    have h := relativeTransfer_injective (X' := M.space) (Z := TopCat.of U) (Z' := TopCat.of Z) eU e
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) Subtype.val_injective
      (TopCat.ofHom ι) Subtype.val_injective (fun _ => rfl) x x₀ rfl (e x.1) rfl rfl hιm n
      ((relativeTransfer (Z := TopCat.of U) eU x x₀ rfl n).symm c₀)
    rw [AddEquiv.apply_symm_apply] at h
    exact h.trans hc₀
  refine ⟨c, hc, ?_⟩
  have key := chart_local_formula M e φ x c hc
    (TopCat.ofHom ⟨fun v => ULift.up (φ v.1 - φ x.1),
      continuous_uliftUp.comp
        ((φ.continuousOn.comp_continuous continuous_subtype_val fun v => v.2).sub
          continuous_const)⟩) (fun _ => rfl)
    (fun a b h => Subtype.ext (φ.injOn a.2 b.2 (sub_left_injective (congrArg ULift.down h))))
  rw [h x.1 x.2] at key
  have gen : ∀ (p : ULift.{u} (Fin n → ℝ)) (hp : p.down = 0)
      (a : localIntegralHomology (TopCat.of (ULift.{u} (Fin n → ℝ))) p n),
      relativeTransfer (X := TopCat.of (ULift.{u} (Fin n → ℝ))) (Z := TopCat.of (Fin n → ℝ))
        Homeomorph.ulift p (0 : Fin n → ℝ) hp n a = relativeGeneratorSign.{u} n • localStandardClass n →
      HEq a (localGenerator.{u} n) := by
    intro p hp a ha
    obtain ⟨p⟩ := p
    change p = 0 at hp
    subst hp
    refine heq_of_eq ?_
    exact (relativeTransfer (X := TopCat.of (ULift.{u} (Fin n → ℝ))) (Z := TopCat.of (Fin n → ℝ))
      Homeomorph.ulift (ULift.up 0) (0 : Fin n → ℝ) rfl n).injective
        (ha.trans (relativeTransfer_localGenerator n).symm)
  exact gen _ (sub_self (φ x.1)) _ key

end Novikov.HomotopySphere
