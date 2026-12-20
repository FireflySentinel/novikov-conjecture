module

public import Novikov.RelativeChains
public import Novikov.FiberLinear
public import Novikov.FiberDetection

@[expose] public section

noncomputable section

open Set Function Module Metric CategoryTheory
open OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped unitInterval Topology

namespace Novikov

def UnitDisk.origin (k : ℕ) : UnitDisk k := ⟨0,by simp⟩

theorem UnitDisk.punctured_eq (k : ℕ) : UnitDisk.punctured k = {UnitDisk.origin k}ᶜ := by
  ext c
  exact Subtype.coe_ne_coe (b := UnitDisk.origin k)

def diskEmbed (k : ℕ) : C(UnitDisk k, Fin k → ℝ) :=
  ⟨fun w => EuclideanSpace.equiv (Fin k) ℝ w.1,
    (EuclideanSpace.equiv (Fin k) ℝ).continuous.comp continuous_subtype_val⟩

theorem diskEmbed_openEmbedding (k : ℕ) : Topology.IsOpenEmbedding (diskEmbed k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).toHomeomorph.isOpenEmbedding.comp
    (IsOpen.isOpenEmbedding_subtypeVal (isOpen_lt continuous_norm continuous_const))

theorem diskEmbed_origin (k : ℕ) : diskEmbed k (UnitDisk.origin k) = 0 :=
  map_zero (EuclideanSpace.equiv (Fin k) ℝ)

theorem localPointClass_congr {X : Type} [TopologicalSpace X] {d : ℕ} (p : X)
    {a b : Chains ℤ X (d+1)} (ha : Chains.boundary ℤ d a ∈ Chains.supportedIn ℤ {p}ᶜ d)
    (hb : Chains.boundary ℤ d b ∈ Chains.supportedIn ℤ {p}ᶜ d) (h : Congruent {p}ᶜ a b) :
    localPointClass p a ha = localPointClass p b hb := by
  refine congrArg (RealLocalHomology.Cycles.localEquivRelative _ _ _).symm ?_
  refine (Complex.cycleClass_eq_iff _ (point_cycle p ha) (point_cycle p hb)).mpr ?_
  obtain ⟨w,hw⟩ := h
  refine ⟨(Chains.supportedIn ℤ {p}ᶜ (d+2)).mkQ w,?_⟩
  change (Chains.supportedIn ℤ {p}ᶜ (d+1)).mkQ (Chains.boundary ℤ (d+1) w) =
    (Chains.supportedIn ℤ {p}ᶜ (d+1)).mkQ (a - b)
  exact ((Submodule.Quotient.eq _).mpr hw).symm

theorem localEquivRelative_inv (X : TopCat.{0}) (x : X) (n : ℕ)
    (a : localIntegralHomology X x n) :
    RealLocalHomology.Cycles.localEquivRelative X x n
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).mapIso
        (RealLocalHomology.Cycles.localChainsIso X x)).inv a) =
      integralLocalHomologyEquiv X x n a := by
  exact congrArg (integralLocalHomologyEquiv X x n) (Iso.inv_hom_id_apply
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).mapIso
      (RealLocalHomology.Cycles.localChainsIso X x)) a)

theorem localClass_fundamental {m : ℕ} (M : ClosedOrientedManifold.{0} (m+1))
    (z : Chains ℤ M.space (m+1)) (hz : z ∈ (singularComplex ℤ M.space).cycles (m+1))
    (hfund : integralAbsoluteHomologyEquiv M.space (m+1) M.fundamentalClass =
      (singularComplex ℤ M.space).cycleClass z hz) (x : M.space)
    (hzx : Chains.boundary ℤ m z ∈ Chains.supportedIn ℤ {x}ᶜ m) :
    manifoldLocalClass M x = localPointClass x z hzx := by
  refine (RealLocalHomology.Cycles.localEquivRelative M.space x (m+1)).injective ?_
  have h2 : RealLocalHomology.Cycles.localEquivRelative M.space x (m+1) (localPointClass x z hzx) =
      (Relative.complex ℤ ({x}ᶜ : Set M.space)).cycleClass _ (point_cycle x hzx) :=
    LinearEquiv.apply_symm_apply _ _
  refine Eq.trans ?_ h2.symm
  unfold manifoldLocalClass
  rw [localEquivRelative_inv,integralLocalHomologyEquiv_projection,hfund]
  exact ChainMap.homologyMap_cycleClass ..

theorem exists_disk_degree {m : ℕ} (ζ : LocalCycle m) :
    ∃ a : ℤ, a ≠ 0 ∧ ∀ h : Chains.boundary ℤ m (Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain) ∈
      Chains.supportedIn ℤ {0}ᶜ m,
      localPointClass 0 (Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain) h =
        a • (RealLocalHomology.Cycles.topIso (m+1)).inv (1 : ℤ) := by
  have hmaps : MapsTo (diskEmbed (m+1)) (UnitDisk.punctured (m+1)) {0}ᶜ := fun c hc h => by
    rw [UnitDisk.punctured_eq] at hc
    exact hc ((diskEmbed_openEmbedding (m+1)).injective
      (h.trans (diskEmbed_origin (m+1)).symm))
  have hb : Chains.boundary ℤ m (Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain) ∈
      Chains.supportedIn ℤ {0}ᶜ m := by
    rw [← Chains.push_boundary]
    exact chains_push_supported _ hmaps ζ.boundary_mem
  obtain ⟨a,ha⟩ : ∃ a : ℤ, (RealLocalHomology.Cycles.topIso (m+1)).hom
      (localPointClass 0 (Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain) hb) = a := ⟨_,rfl⟩
  have hval : localPointClass 0 (Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain) hb =
      a • (RealLocalHomology.Cycles.topIso (m+1)).inv (1 : ℤ) := by
    have h1 := ConcreteCategory.congr_hom (RealLocalHomology.Cycles.topIso (m+1)).hom_inv_id
      (localPointClass 0 (Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain) hb)
    change (RealLocalHomology.Cycles.topIso (m+1)).inv ((RealLocalHomology.Cycles.topIso (m+1)).hom
      (localPointClass 0 _ hb)) = localPointClass 0 _ hb at h1
    rw [ha] at h1
    rw [← h1,← map_zsmul (RealLocalHomology.Cycles.topIso (m+1)).inv.hom,smul_eq_mul,mul_one]
  refine ⟨a,fun h0 => ?_,fun _ => hval⟩
  have h1 : Congruent {0}ᶜ (Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain) 0 := by
    have h00 : Chains.boundary ℤ m ((0:ℤ) • Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain) ∈
        Chains.supportedIn ℤ {0}ᶜ m := by
      rw [map_zsmul,zero_zsmul]
      exact Submodule.zero_mem _
    have h : Congruent {0}ᶜ (Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain)
        ((0:ℤ) • Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain) := by
      refine congruent_of_pointClass_eq 0 hb h00 ?_
      rw [localPointClass_zsmul 0 0 _ hb h00,hval,h0,zero_zsmul,zero_zsmul]
    rwa [zero_zsmul] at h
  have hb' : Chains.boundary ℤ m ζ.chain ∈
      Chains.supportedIn ℤ {UnitDisk.origin (m+1)}ᶜ m := by
    rw [← UnitDisk.punctured_eq]
    exact ζ.boundary_mem
  rw [← diskEmbed_origin (m+1)] at h1
  obtain ⟨w,hw⟩ := congruent_excision (diskEmbed (m+1)) (diskEmbed_openEmbedding (m+1))
    (UnitDisk.origin (m+1)) ζ.chain hb' h1
  rw [sub_zero,← UnitDisk.punctured_eq] at hw
  have h2 := ζ.eval_punctured _ (rationalChains_supported _ _ hw)
  rw [map_sub,rationalChains_boundary,map_sub,ζ.eval_boundary,sub_zero,ζ.eval_chain] at h2
  exact one_ne_zero h2

theorem congruent_fundamental {m : ℕ} (M : ClosedOrientedManifold.{0} (m+1))
    (z : Chains ℤ M.space (m+1)) (hz : z ∈ (singularComplex ℤ M.space).cycles (m+1))
    (hfund : integralAbsoluteHomologyEquiv M.space (m+1) M.fundamentalClass =
      (singularComplex ℤ M.space).cycleClass z hz)
    (ζ : LocalCycle m) (a : ℤ)
    (ha : ∀ h : Chains.boundary ℤ m (Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain) ∈
      Chains.supportedIn ℤ {0}ᶜ m,
      localPointClass 0 (Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain) h =
        a • (RealLocalHomology.Cycles.topIso (m+1)).inv (1 : ℤ))
    (e : OpenPartialHomeomorph M.space (Fin (m+1) → ℝ)) (x : M.space) (hx : x ∈ e.source)
    {ρ : ℝ} (hρ : 0 < ρ) (κ : C(UnitDisk (m+1), M.space)) (hκ : Topology.IsOpenEmbedding κ)
    (hκs : ∀ w, κ w ∈ e.source) (hκe : ∀ w, e (κ w) = e x + ρ • diskEmbed (m+1) w) :
    Congruent {x}ᶜ (a • z)
      (chartSign M e x hx • Chains.push ℤ κ (m+1) ζ.chain) := by
  have := M.hausdorff
  have hκ0 : κ (UnitDisk.origin (m+1)) = x := by
    refine e.injOn (hκs _) hx ?_
    rw [hκe,diskEmbed_origin,smul_zero,add_zero]
  have hz0 : Chains.boundary ℤ m z = 0 := (Complex.mem_cycles_succ ..).mp hz
  have hzx : Chains.boundary ℤ m z ∈ Chains.supportedIn ℤ {x}ᶜ m := by
    rw [hz0]
    exact Submodule.zero_mem _
  obtain ⟨z',hz',hzz⟩ := congruent_localize hκ.isOpen_range x ⟨_,hκ0⟩ z hzx
  let k : UnitDisk (m+1) ≃ₜ range κ := hκ.isEmbedding.toHomeomorph
  obtain ⟨w,hw⟩ : ∃ w : Chains ℤ (UnitDisk (m+1)) (m+1),
      w = Chains.push ℤ (k.symm : C(range κ, UnitDisk (m+1))) (m+1) z' := ⟨_,rfl⟩
  have hkw : Chains.push ℤ (k : C(UnitDisk (m+1), range κ)) (m+1) w = z' := by
    have e : (k : C(UnitDisk (m+1), range κ)).comp (k.symm : C(range κ, UnitDisk (m+1))) =
        ContinuousMap.id _ := ContinuousMap.ext k.apply_symm_apply
    rw [hw,push_push,e]
    exact OAI.Topology.SingularHomology.push_id ..
  have hκw : Chains.push ℤ κ (m+1) w =
      Chains.push ℤ (Chains.inclusion (range κ)) (m+1) z' := by
    have e : (Chains.inclusion (range κ)).comp (k : C(UnitDisk (m+1), range κ)) = κ :=
      ContinuousMap.ext fun _ => rfl
    rw [← hkw,push_push,e]
  have hwz : Congruent {x}ᶜ (Chains.push ℤ κ (m+1) w) z := by
    rw [hκw]
    exact hzz
  have hwb : Chains.boundary ℤ m w ∈ Chains.supportedIn ℤ {UnitDisk.origin (m+1)}ᶜ m := by
    rw [hw,← Chains.push_boundary]
    refine chains_push_supported (k.symm : C(range κ, UnitDisk (m+1)))
      (A := {u : range κ | u.1 ≠ x}) (B := {UnitDisk.origin (m+1)}ᶜ)
      (fun u (hu : u.1 ≠ x) h => hu ?_) hz'
    have h1 := congrArg k h
    change k (k.symm u) = k (UnitDisk.origin (m+1)) at h1
    rw [k.apply_symm_apply] at h1
    exact (congrArg Subtype.val h1).trans hκ0
  have hκmaps : MapsTo κ {UnitDisk.origin (m+1)}ᶜ {x}ᶜ := fun u hu h =>
    hu (hκ.injective (h.trans hκ0.symm))
  have hκwb : Chains.boundary ℤ m (Chains.push ℤ κ (m+1) w) ∈ Chains.supportedIn ℤ {x}ᶜ m := by
    rw [← Chains.push_boundary]
    exact chains_push_supported _ hκmaps hwb
  have hjmaps : MapsTo (diskEmbed (m+1)) {UnitDisk.origin (m+1)}ᶜ {0}ᶜ := fun u hu h =>
    hu ((diskEmbed_openEmbedding (m+1)).injective (h.trans (diskEmbed_origin (m+1)).symm))
  have hjw : Chains.boundary ℤ m (Chains.push ℤ (diskEmbed (m+1)) (m+1) w) ∈
      Chains.supportedIn ℤ {0}ᶜ m := by
    rw [← Chains.push_boundary]
    exact chains_push_supported _ hjmaps hwb
  have hζb : Chains.boundary ℤ m ζ.chain ∈
      Chains.supportedIn ℤ {UnitDisk.origin (m+1)}ᶜ m := by
    rw [← UnitDisk.punctured_eq]
    exact ζ.boundary_mem
  have hjζ : Chains.boundary ℤ m (Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain) ∈
      Chains.supportedIn ℤ {0}ᶜ m := by
    rw [← Chains.push_boundary]
    exact chains_push_supported _ hjmaps hζb
  have hxU : x ∈ range κ := ⟨_,hκ0⟩
  have hsub : range κ ⊆ (centeredChart (m+1) e x).source := by
    rintro _ ⟨u,rfl⟩
    exact hκs u
  have hz'x : Chains.boundary ℤ m z' ∈
      Chains.supportedIn ℤ {(⟨x,hxU⟩ : range κ)}ᶜ m :=
    chains_supportedIn_mono (show {u : range κ | u.1 ≠ x} ⊆ {(⟨x,hxU⟩ : range κ)}ᶜ from
      fun u hu h => hu (congrArg Subtype.val h)) hz'
  have hz'e : Chains.boundary ℤ m (Chains.push ℤ (Chains.inclusion (range κ)) (m+1) z') ∈
      Chains.supportedIn ℤ {x}ᶜ m := by
    rw [← hκw]
    exact hκwb
  have hincl : MapsTo (Chains.inclusion (range κ)) {(⟨x,hxU⟩ : range κ)}ᶜ {x}ᶜ :=
    fun u hu h => hu (Subtype.ext h)
  let R : C(range κ, Fin (m+1) → ℝ) :=
    (LocalChartMaps.Cycles.openPartialRestrictionMap (X := TopCat.of M.space)
      (Y := TopCat.of (Fin (m+1) → ℝ)) (centeredChart (m+1) e x) (range κ) hsub).hom
  have hR : MapsTo R {(⟨x,hxU⟩ : range κ)}ᶜ {0}ᶜ := fun u hu h => by
    refine hu (Subtype.ext ?_)
    change e u.1 - e x = 0 at h
    exact e.injOn (hsub u.2) hx (sub_eq_zero.mp h)
  let μ : (Fin (m+1) → ℝ) ≃L[ℝ] (Fin (m+1) → ℝ) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 ρ hρ.ne')
  have hRμ : Chains.push ℤ R (m+1) z' =
      Chains.push ℤ (μ : C((Fin (m+1) → ℝ), (Fin (m+1) → ℝ))) (m+1)
        (Chains.push ℤ (diskEmbed (m+1)) (m+1) w) := by
    rw [← hkw,push_push,push_push]
    refine congrArg (fun g : C(UnitDisk (m+1), Fin (m+1) → ℝ) => Chains.push ℤ g (m+1) w)
      (ContinuousMap.ext fun u => ?_)
    change e (κ u) - e x = ρ • diskEmbed (m+1) u
    rw [hκe,add_sub_cancel_left]
  have hRb : Chains.boundary ℤ m (Chains.push ℤ R (m+1) z') ∈ Chains.supportedIn ℤ {0}ᶜ m := by
    rw [← Chains.push_boundary]
    exact chains_push_supported _ hR hz'x
  have hdet : 0 < ((1 : ℤ) : ℝ) *
      (μ : (Fin (m+1) → ℝ) →L[ℝ] (Fin (m+1) → ℝ)).det := by
    have h : (μ : (Fin (m+1) → ℝ) →L[ℝ] (Fin (m+1) → ℝ)).det = ρ^(m+1) := by
      change LinearMap.det (ρ • LinearMap.id : (Fin (m+1) → ℝ) →ₗ[ℝ] (Fin (m+1) → ℝ)) = _
      rw [LinearMap.det_smul,LinearMap.det_id,mul_one,Module.finrank_fin_fun]
    rw [h,Int.cast_one,one_mul]
    exact pow_pos hρ _
  have hμ := congruent_linear μ _ hjw 1 (Or.inl rfl) hdet
  rw [one_zsmul,← hRμ] at hμ
  have hchart : (chartIso (m+1) e x hx (m+1)).hom (manifoldLocalClass M x) =
      localPointClass 0 (Chains.push ℤ (diskEmbed (m+1)) (m+1) w) hjw := by
    have h1 : manifoldLocalClass M x = localPointClass x _ hz'e := by
      refine (localClass_fundamental M z hz hfund x hzx).trans (localPointClass_congr x hzx hz'e ?_)
      exact hzz.symm
    have h2 : HomologicalComplex.homologyMap
        (LocalExcision.Cycles.localExcisionChainMap (TopCat.of M.space) (range κ) x hxU) (m+1)
          (localPointClass (⟨x,hxU⟩ : range κ) z' hz'x) = localPointClass x _ hz'e :=
      localPointClass_push (Chains.inclusion (range κ)) hincl z' hz'x hz'e
    have h3 := ConcreteCategory.congr_hom
      (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_restriction
        (X := TopCat.of M.space) (Y := TopCat.of (Fin (m+1) → ℝ))
        (centeredChart (m+1) e x) (range κ) hsub x 0 hxU (centeredChart_at_point (m+1) e x) (m+1))
      (localPointClass (⟨x,hxU⟩ : range κ) z' hz'x)
    have h4 : (chartIso (m+1) e x hx (m+1)).hom (localPointClass x _ hz'e) =
        localPointClass 0 (Chains.push ℤ R (m+1) z') hRb := by
      rw [← h2]
      refine h3.trans ?_
      exact localPointClass_push R hR z' hz'x hRb
    rw [h1,h4]
    exact localPointClass_congr 0 hRb hjw hμ
  have hsign : (chartIso (m+1) e x hx (m+1)).hom (manifoldLocalClass M x) =
      chartSign M e x hx • (RealLocalHomology.Cycles.topIso (m+1)).inv (1 : ℤ) := by
    rw [manifoldLocalClass_eq_chartSign_smul M e x hx]
    refine (map_zsmul (chartIso (m+1) e x hx (m+1)).hom.hom _ _).trans (congrArg _ ?_)
    exact ConcreteCategory.congr_hom (chartIso (m+1) e x hx (m+1)).inv_hom_id _
  have haw : Chains.boundary ℤ m (a • Chains.push ℤ (diskEmbed (m+1)) (m+1) w) ∈
      Chains.supportedIn ℤ {0}ᶜ m := by
    rw [map_zsmul]
    exact Submodule.smul_of_tower_mem _ a hjw
  have hsζ : Chains.boundary ℤ m (chartSign M e x hx •
      Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain) ∈ Chains.supportedIn ℤ {0}ᶜ m := by
    rw [map_zsmul]
    exact Submodule.smul_of_tower_mem _ (chartSign M e x hx) hjζ
  have heq : Congruent {0}ᶜ (a • Chains.push ℤ (diskEmbed (m+1)) (m+1) w)
      (chartSign M e x hx • Chains.push ℤ (diskEmbed (m+1)) (m+1) ζ.chain) := by
    refine congruent_of_pointClass_eq 0 haw hsζ ?_
    rw [localPointClass_zsmul 0 a _ hjw,localPointClass_zsmul 0 _ _ hjζ,← hchart,hsign,ha hjζ,
      smul_smul,smul_smul,mul_comm]
  have hdisk : Congruent {UnitDisk.origin (m+1)}ᶜ (a • w) (chartSign M e x hx • ζ.chain) := by
    have h0 : Congruent {diskEmbed (m+1) (UnitDisk.origin (m+1))}ᶜ
        (Chains.push ℤ (diskEmbed (m+1)) (m+1) (a • w - chartSign M e x hx • ζ.chain)) 0 := by
      rw [diskEmbed_origin,map_sub,map_zsmul,map_zsmul]
      obtain ⟨y,hy⟩ := heq
      exact ⟨y,by rwa [sub_zero]⟩
    have hb : Chains.boundary ℤ m (a • w - chartSign M e x hx • ζ.chain) ∈
        Chains.supportedIn ℤ {UnitDisk.origin (m+1)}ᶜ m := by
      rw [map_sub,map_zsmul,map_zsmul]
      exact Submodule.sub_mem _ (Submodule.smul_of_tower_mem _ a hwb)
        (Submodule.smul_of_tower_mem _ (chartSign M e x hx) hζb)
    obtain ⟨y,hy⟩ := congruent_excision _ (diskEmbed_openEmbedding (m+1)) _ _ hb h0
    exact ⟨y,by rwa [sub_zero] at hy⟩
  have h := hdisk.push κ hκmaps
  rw [map_zsmul,map_zsmul] at h
  exact (hwz.zsmul a).symm.trans h

variable {r q : ℕ}

theorem transferAt_supported {B : Type} [TopologicalSpace B] (n : ℕ)
    (t : ∀ τ : C(Simplex n, OrientedPlane q (r+2)), Chains ℤ (PlaneDisk τ) (r+2+n))
    (P : C(B, OrientedPlane q (r+2))) (S : Set B) (c : Chains ℤ B n)
    (hc : c ∈ Chains.supportedIn ℤ S n) :
    transferAt n t P c ∈ Chains.supportedIn ℤ {e : PlaneDisk P | e.1.1 ∈ S} (r+2+n) := by
  refine (Chains.supported_le (R := ℤ) (S := Chains.simplicesIn S n)
    (M := (Chains.supportedIn ℤ {e : PlaneDisk P | e.1.1 ∈ S} (r+2+n)).comap (transferAt n t P))
    fun σ₀ hσ => ?_) hc
  change transferAt n t P (Chains.generator σ₀) ∈ Chains.supportedIn ℤ _ (r+2+n)
  rw [transferAt_generator]
  exact chains_push_supported _ (A := univ) (fun p _ => hσ p.1.1) (Chains.mem_supportedIn_univ _)

def frameInto {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
    (A : C(B, Frame q (r+2))) (h : ∀ b, P b = Quotient.mk _ (A b)) :
    C(B × UnitDisk (r+2), PlaneDisk P) :=
  ⟨fun p => ⟨(p.1,frameMap (A p.1).1 p.2.1),by
      rw [h]
      change frameProjection (A p.1).1 (frameMap (A p.1).1 p.2.1) = frameMap (A p.1).1 p.2.1
      exact congrArg (frameMap (A p.1).1) (frameProjection_transpose (A p.1).2 p.2.1),
      (norm_frameMap (A p.1).2 _).trans_lt p.2.2⟩,by
    refine Continuous.subtype_mk (continuous_fst.prodMk ?_) _
    have h : Continuous fun b => frameMap (A b).1 :=
      continuous_frameMap.comp (continuous_subtype_val.comp A.continuous)
    exact (h.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)⟩

theorem transferAt_model (γ : Chains ℤ (UnitDisk (r+2)) (r+2)) {B : Type} [TopologicalSpace B]
    (P : C(B, OrientedPlane q (r+2))) (A : C(B, Frame q (r+2)))
    (h : ∀ b, P b = Quotient.mk _ (A b)) (n : ℕ) (c : Chains ℤ B n) :
    transferAt n (fiberChains γ n) P c =
      Chains.push ℤ (frameInto P A h) (r+2+n) (fiberModelChain γ A n c) := by
  obtain rfl : P = framePlane A := ContinuousMap.ext h
  change _ = Chains.push ℤ (frameEmbed A) (r+2+n) (Chains.push ℤ (frameCoords A) (r+2+n)
    (transferAt n (fiberChains γ n) (framePlane A) c))
  rw [push_push,frameEmbed_coords]
  exact (OAI.Topology.SingularHomology.push_id ..).symm

theorem frameInto_injective {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
    (A : C(B, Frame q (r+2))) (h : ∀ b, P b = Quotient.mk _ (A b)) :
    Function.Injective (frameInto P A h) := by
  intro a b e
  have h1 : a.1 = b.1 := congrArg (fun p : PlaneDisk P => p.1.1) e
  have h2 : frameMap (A a.1).1 a.2.1 = frameMap (A b.1).1 b.2.1 :=
    congrArg (fun p : PlaneDisk P => p.1.2) e
  rw [← h1] at h2
  have h3 := congrArg (frameMap (A a.1).1.transpose) h2
  rw [frameProjection_transpose (A a.1).2,frameProjection_transpose (A a.1).2] at h3
  exact Prod.ext h1 (Subtype.ext h3)

theorem lift_openEmbedding {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    (P : C(B, OrientedPlane q (r+2))) (g : C(B', B)) (hg : Topology.IsOpenEmbedding g) :
    Topology.IsOpenEmbedding (PlaneDisk.lift P g) :=
  (hg.prodMap (Topology.IsOpenEmbedding.id (X := EuclideanSpace ℝ (Fin q)))).restrictPreimage
    {p : B × EuclideanSpace ℝ (Fin q) | (P p.1).projection p.2 = p.2 ∧ ‖p.2‖ < 1}

theorem frameInto_openEmbedding {B : Type} [TopologicalSpace B]
    (P : C(B, OrientedPlane q (r+2))) (A : C(B, Frame q (r+2)))
    (h : ∀ b, P b = Quotient.mk _ (A b)) : Topology.IsOpenEmbedding (frameInto P A h) := by
  obtain rfl : P = framePlane A := ContinuousMap.ext h
  let e : B × UnitDisk (r+2) ≃ₜ PlaneDisk (framePlane A) :=
    { toFun := frameEmbed A
      invFun := frameCoords A
      left_inv := DFunLike.congr_fun (frameCoords_embed A)
      right_inv := DFunLike.congr_fun (frameEmbed_coords A)
      continuous_toFun := (frameEmbed A).continuous
      continuous_invFun := (frameCoords A).continuous }
  exact e.isOpenEmbedding

theorem frameInto_surjective {B : Type} [TopologicalSpace B]
    (P : C(B, OrientedPlane q (r+2))) (A : C(B, Frame q (r+2)))
    (h : ∀ b, P b = Quotient.mk _ (A b)) : Function.Surjective (frameInto P A h) := by
  obtain rfl : P = framePlane A := ContinuousMap.ext h
  exact fun p => ⟨frameCoords A p,DFunLike.congr_fun (frameEmbed_coords A) p⟩

theorem fiberModelChain_frame_invariant (γ : Chains ℤ (UnitDisk (r+2)) (r+2))
    (hγ : Chains.boundary ℤ (r+1) γ ∈ Chains.supportedIn ℤ (UnitDisk.punctured (r+2)) (r+1))
    {m : ℕ} (hq : r+2 < q) (E : Frame q (r+2)) (A : C(UnitDisk (m+1), Frame q (r+2)))
    (ζ : LocalCycle m) :
    Congruent {(UnitDisk.origin (m+1),UnitDisk.origin (r+2))}ᶜ
      (fiberModelChain γ A (m+1) ζ.chain)
      (fiberModelChain γ (constFrame (UnitDisk (m+1)) E) (m+1) ζ.chain) := by
  have hset : diskPunctured (UnitDisk (m+1)) (r+2) ∪ {p | p.1 ∈ UnitDisk.punctured (m+1)} ⊆
      {(UnitDisk.origin (m+1),UnitDisk.origin (r+2))}ᶜ := by
    rintro p (hp | hp) h
    · exact hp (congrArg (fun p : UnitDisk (m+1) × UnitDisk (r+2) => p.2.1) h)
    · exact hp (congrArg (fun p : UnitDisk (m+1) × UnitDisk (r+2) => p.1.1) h)
  have step (H : C(I × UnitDisk (m+1), Frame q (r+2))) :
      Congruent {(UnitDisk.origin (m+1),UnitDisk.origin (r+2))}ᶜ
        (fiberModelChain γ (H.comp (.prodMk (.const _ 1) (.id _))) (m+1) ζ.chain)
        (fiberModelChain γ (H.comp (.prodMk (.const _ 0) (.id _))) (m+1) ζ.chain) := by
    obtain ⟨w,hw⟩ := fiberModelChain_homotopy γ H hγ (UnitDisk.punctured (m+1)) m ζ.chain
      ζ.boundary_mem
    exact ⟨w,chains_supportedIn_mono hset hw⟩
  obtain ⟨p⟩ := joined_frame hq E (A (UnitDisk.origin (m+1)))
  let H1 : C(I × UnitDisk (m+1), Frame q (r+2)) := ⟨fun x => p x.1,p.continuous.comp continuous_fst⟩
  let c : C(I × UnitDisk (m+1), UnitDisk (m+1)) :=
    ⟨fun x => ⟨(x.1:ℝ) • x.2.1,by
      rw [norm_smul,Real.norm_of_nonneg x.1.2.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) x.1.2.2) x.2.2⟩,by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)⟩
  have h1 := step H1
  have h2 := step (A.comp c)
  have e1 : H1.comp (.prodMk (.const _ 0) (.id _)) = constFrame (UnitDisk (m+1)) E :=
    ContinuousMap.ext fun _ => p.source
  have e2 : H1.comp (.prodMk (.const _ 1) (.id _)) =
      (A.comp c).comp (.prodMk (.const _ 0) (.id _)) := by
    refine ContinuousMap.ext fun w => p.target.trans (congrArg A (Subtype.ext ?_))
    exact (zero_smul ℝ w.1).symm
  have e3 : (A.comp c).comp (.prodMk (.const _ 1) (.id _)) = A :=
    ContinuousMap.ext fun w => congrArg A (Subtype.ext (one_smul ℝ w.1))
  rw [e3] at h2
  rw [← e2] at h2
  rw [e1] at h1
  exact h2.trans h1

theorem exists_multiple_punctured {p : ℕ} (hp : 1 ≤ p) (s u : Chains ℤ (Fin (p+1) → ℝ) (p+1))
    (hs : Chains.boundary ℤ p s ∈ Chains.supportedIn ℤ {0}ᶜ p)
    (hu : Chains.boundary ℤ p u ∈ Chains.supportedIn ℤ {0}ᶜ p)
    (hne : ∀ k : ℤ, k ≠ 0 → ¬ Congruent {0}ᶜ (k • u) 0) :
    ∃ α β : ℤ, β ≠ 0 ∧ Congruent {0}ᶜ (β • s) (α • u) := by
  obtain ⟨p',rfl⟩ : ∃ p', p = p'+1 := ⟨p-1,by omega⟩
  exact exists_multiple_of_punctured (Z := Fin (p'+1+1) → ℝ) (m := p') {0}ᶜ
    (Homeomorph.refl _) s u hs hu fun k hk w h => hne k hk ⟨w,by rwa [sub_zero]⟩

end Novikov
