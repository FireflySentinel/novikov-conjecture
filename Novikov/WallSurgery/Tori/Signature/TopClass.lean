module

public import Novikov.CollarSign
public import Novikov.IntegralLocalHomologyComparison
public import Novikov.HomotopySphere.Framed.Cobordant.Main
public import Novikov.WallSurgery.Tori.Signature.Symmetric
public import OAI.GeometricTopology.InvarianceOfDomain.Embeddings

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov

theorem isOpenEmbedding_of_injective_chartedSpace {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M] (g : (Fin d → ℝ) → M) (hc : Continuous g) (hi : Injective g) :
    IsOpenEmbedding g := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi fun U hU => ?_
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  set e := chartAt (Fin d → ℝ) (g v) with he
  have hW : IsOpen (U ∩ g ⁻¹' e.source) := hU.inter (e.open_source.preimage hc)
  have h := OAI.GeometricTopology.InvarianceOfDomain.open_eqdim (X := Fin d → ℝ) (J := Fin d → ℝ)
    rfl (f := e ∘ g) (W := U ∩ g ⁻¹' e.source)
    (e.continuousOn.comp hc.continuousOn fun _ hx => hx.2)
    (fun a ha b hb h => hi (e.injOn ha.2 hb.2 h)) hW
  have hmem : g v ∈ e.source := mem_chart_source _ _
  refine Filter.mem_of_superset ((e.isOpen_inter_preimage h).mem_nhds ⟨hmem, v, ⟨hv, hmem⟩, rfl⟩) ?_
  rintro y ⟨hy, w, hw, hwy⟩
  exact ⟨w, hw.1, e.injOn hw.2 hy hwy⟩

def localRestriction {M : Type} [TopologicalSpace M] (d : ℕ) (x : M) :
    Homology ℤ M d →ₗ[ℤ] Relative.Homology ℤ ({x}ᶜ : Set M) d :=
  (Chains.supportedComplex ℤ ({x}ᶜ : Set M)).projection.homologyMap d

theorem eq_zero_of_localRestriction_eq_zero {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [PreconnectedSpace M] [ChartedSpace (Fin d → ℝ) M] (a : Homology ℤ M d)
    (x0 : M) (h : localRestriction d x0 a = 0) : a = 0 := by
  obtain ⟨u, hu, rfl⟩ := (singularComplex ℤ M).exists_representative d a
  have hZo : IsOpen {y : M | pointClass d u hu y = 0} :=
    isOpen_iff_mem_nhds.2 fun x hx => by
      obtain ⟨N, hN, hc⟩ := exists_nhds_pointClass_eq_zero_iff d u hu x
      exact Filter.mem_of_superset hN fun y hy => (hc y hy).2 hx
  have hZc : IsOpen {y : M | pointClass d u hu y = 0}ᶜ :=
    isOpen_iff_mem_nhds.2 fun x hx => by
      obtain ⟨N, hN, hc⟩ := exists_nhds_pointClass_eq_zero_iff d u hu x
      exact Filter.mem_of_superset hN fun y hy hy0 => hx ((hc y hy).1 hy0)
  have hall : {y : M | pointClass d u hu y = 0} = univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.1 hZc, hZo⟩ ⟨x0, h⟩
  have h0 : (0 : Chains ℤ M d) ∈ (singularComplex ℤ M).cycles d := Submodule.zero_mem _
  obtain ⟨e, he⟩ := exists_boundary_of_pointClass_eq d u 0 hu h0 fun x => by
    have hx : pointClass d u hu x = 0 := hall.ge (mem_univ x)
    have h00 : pointClass d (0 : Chains ℤ M d) h0 x = 0 :=
      (congrArg _ (show (singularComplex ℤ M).cycleClass 0 h0 = 0 from
        map_zero ((singularComplex ℤ M).quotientMap d))).trans (map_zero _)
    rw [hx, h00]
  rw [zero_add] at he
  exact ((singularComplex ℤ M).cycleClass_eq_zero_iff hu).2 ⟨e, he.symm⟩

theorem eq_zsmul_of_localGenerator {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [PreconnectedSpace M] [ChartedSpace (Fin d → ℝ) M] (μ a : Homology ℤ M d)
    (x0 : M) (φ : Relative.Homology ℤ ({x0}ᶜ : Set M) d ≃ₗ[ℤ] ℤ)
    (hφ : φ (localRestriction d x0 μ) = 1) : a = φ (localRestriction d x0 a) • μ := by
  refine sub_eq_zero.1 (eq_zero_of_localRestriction_eq_zero _ x0 (φ.injective ?_))
  rw [map_sub, map_zsmul, map_sub, map_zsmul, hφ, map_zero, smul_eq_mul, mul_one, sub_self]

theorem localRestriction_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf : Injective f) (d : ℕ) (x : X) (a : Homology ℤ X d) :
    (Relative.inducedMap ℤ ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) f
        (mapsTo_compl_point f hf x)).homologyMap d (localRestriction d x a) =
      localRestriction d (f x) ((inducedMap ℤ f).homologyMap d a) := by
  obtain ⟨u, hu, rfl⟩ := (singularComplex ℤ X).exists_representative d a
  unfold localRestriction
  erw [ChainMap.homologyMap_cycleClass]

def ClosedOrientedManifold.homologyClass {d : ℕ} (M : ClosedOrientedManifold.{0} d) :
    Homology ℤ M.space d :=
  integralAbsoluteHomologyEquiv M.space d M.fundamentalClass

theorem ClosedOrientedManifold.exists_localGenerator {d : ℕ} (M : ClosedOrientedManifold.{0} d)
    (x : M.space) : ∃ φ : Relative.Homology ℤ ({x}ᶜ : Set M.space) d ≃ₗ[ℤ] ℤ,
      φ (localRestriction d x M.homologyClass) = 1 := by
  obtain ⟨e, he⟩ := M.localOrientation x
  refine ⟨(integralLocalHomologyEquiv M.space x d).symm.trans e, ?_⟩
  have h : (integralLocalHomologyEquiv M.space x d).symm (localRestriction d x M.homologyClass) =
      localIntegralHomologyMap M.space x d M.fundamentalClass :=
    (integralLocalHomologyEquiv M.space x d).symm_apply_eq.2
      (integralLocalHomologyEquiv_projection M.space x d M.fundamentalClass).symm
  rw [LinearEquiv.trans_apply, h, he]

theorem orientationPreserving_iff {d : ℕ} (M M' : ClosedOrientedManifold.{0} d)
    (ψ : ContinuousMap.HomotopyEquiv M'.space M.space) :
    OrientationPreserving M M' ψ ↔
      (inducedMap ℤ ψ.toFun).homologyMap d M'.homologyClass = M.homologyClass := by
  have h := HomotopySphere.integralAbsoluteHomologyEquiv_natural (TopCat.ofHom ψ.toFun) d M'.fundamentalClass
  change integralHomologyMap (TopCat.ofHom ψ.toFun) d M'.fundamentalClass = M.fundamentalClass ↔
    (inducedMap ℤ ψ.toFun).homologyMap d M'.homologyClass = M.homologyClass
  rw [show (inducedMap ℤ ψ.toFun).homologyMap d M'.homologyClass =
    integralAbsoluteHomologyEquiv M.space d
      (integralHomologyMap (TopCat.ofHom ψ.toFun) d M'.fundamentalClass) from h.symm]
  exact (integralAbsoluteHomologyEquiv M.space d).injective.eq_iff.symm

theorem unitOrientation_homologyClass {d : ℕ} (M : ClosedOrientedManifold.{0} d) (e : ℤ)
    (he : IsUnit e) : (unitOrientation M e he).homologyClass = e • M.homologyClass :=
  map_zsmul (integralAbsoluteHomologyEquiv M.space d) e M.fundamentalClass

theorem pathConnectedSpace_of_homotopyEquivalence {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    PathConnectedSpace X := by
  have back (x : X) : Joined (e.invFun (e.toFun x)) x := by
    obtain ⟨H⟩ := e.left_inv
    exact ⟨⟨⟨fun t => H (t, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.apply_zero x, H.apply_one x⟩⟩
  refine ⟨⟨e.invFun (Classical.arbitrary Y)⟩, fun a b => ?_⟩
  have h : Joined (e.invFun (e.toFun a)) (e.invFun (e.toFun b)) :=
    ⟨(PathConnectedSpace.somePath (e.toFun a) (e.toFun b)).map e.invFun.continuous⟩
  exact (back a).symm.trans (h.trans (back b))

theorem exists_isUnit_homologyClass {d : ℕ} (M N : ClosedOrientedManifold.{0} d)
    [PreconnectedSpace M.space] [PreconnectedSpace N.space] [Nonempty N.space]
    (ψ : ContinuousMap.HomotopyEquiv M.space N.space) :
    ∃ m : ℤ, IsUnit m ∧
      (inducedMap ℤ ψ.toFun).homologyMap d M.homologyClass = m • N.homologyClass := by
  have : T2Space M.space := M.hausdorff
  have : CompactSpace M.space := M.compact
  have : T2Space N.space := N.hausdorff
  have : CompactSpace N.space := N.compact
  let := M.charts
  let := N.charts
  set y : N.space := Classical.arbitrary N.space with hy
  set x : M.space := ψ.invFun y with hx
  obtain ⟨φ, hφ⟩ := N.exists_localGenerator y
  obtain ⟨φ', hφ'⟩ := M.exists_localGenerator x
  set ψs := (inducedMap ℤ ψ.toFun).homologyMap d with hψs
  obtain ⟨b, hb⟩ : ∃ b, ψs b = N.homologyClass :=
    (oaiHomologyHomotopyEquiv ℤ ψ d).surjective N.homologyClass
  set m : ℤ := φ (localRestriction d y (ψs M.homologyClass)) with hm
  have h₁ : ψs M.homologyClass = m • N.homologyClass :=
    eq_zsmul_of_localGenerator N.homologyClass (ψs M.homologyClass) y φ hφ
  have h₂ := eq_zsmul_of_localGenerator M.homologyClass b x φ' hφ'
  set m' : ℤ := φ' (localRestriction d x b) with hm'
  have h₃ : N.homologyClass = (m' * m) • N.homologyClass := by
    conv_lhs => rw [← hb, h₂, map_zsmul, h₁, smul_smul]
  have h₄ : (1 : ℤ) = m' * m := by
    have h := congrArg (fun a => φ (localRestriction d y a)) h₃
    simp only [map_zsmul] at h
    rwa [hφ, smul_eq_mul, mul_one] at h
  exact ⟨m, IsUnit.of_mul_eq_one m' ((mul_comm m m').trans h₄.symm), h₁⟩

theorem orientationPreserving_unitOrientation {d : ℕ} (M N : ClosedOrientedManifold.{0} d)
    (ψ : ContinuousMap.HomotopyEquiv M.space N.space) (a b : ℤ) (ha : IsUnit a) (hb : IsUnit b)
    (h : a • (inducedMap ℤ ψ.toFun).homologyMap d M.homologyClass = b • N.homologyClass) :
    OrientationPreserving (unitOrientation N b hb) (unitOrientation M a ha) ψ := by
  refine (orientationPreserving_iff (unitOrientation N b hb) (unitOrientation M a ha) ψ).2 ?_
  change (inducedMap ℤ ψ.toFun).homologyMap d (unitOrientation M a ha).homologyClass =
    (unitOrientation N b hb).homologyClass
  rw [unitOrientation_homologyClass, unitOrientation_homologyClass]
  exact (map_zsmul ((inducedMap ℤ ψ.toFun).homologyMap d) a M.homologyClass).trans h

end Novikov
