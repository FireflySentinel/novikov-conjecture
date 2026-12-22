module

public import Novikov.WallSurgery.Odd.Transfer
public import Novikov.HomotopySphere.Collar
public import Novikov.WallSurgery.Tori.Signature.ChainFilling

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric Novikov.CollarPinch
open scoped Manifold ContDiff NNReal

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold BoundaryParametrization closedModel)
open _root_.Novikov.WallSurgery.Odd (pointBoundaries germChain exists_germ
  nonempty_chartedSpace_of_germs squashChart squashChart_zero)

def halfSpaceLine : ℝ≥0 ≃ₜ EuclideanHalfSpace 1 where
  toFun r := HomotopySphere.halfLine r r.coe_nonneg
  invFun q := ⟨q.1 0, q.2⟩
  left_inv r := NNReal.eq rfl
  right_inv q := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [Subsingleton.elim i 0]
    rfl
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => NNReal.continuous_coe)) _
  continuous_invFun := Continuous.subtype_mk
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val) _

theorem exists_endCollarOpen {n : ℕ} (B : CompactManifold.{0} (closedModel n))
    (V : CompactManifold.{0} (manifoldModel (n + 1))) (β : BoundaryParametrization B V) :
    ∃ κ : B × ℝ≥0 → V, IsOpenEmbedding κ ∧ ∀ b, κ (b, 0) = β.toFun b := by
  rcases isEmpty_or_nonempty B with hB | hB
  · exact ⟨fun p => isEmptyElim p.1, .of_isEmpty _, fun b => isEmptyElim b⟩
  obtain ⟨c, hc, h0⟩ := HomotopySphere.exists_collar β.isSmoothEmbedding β.range_eq.le
  refine ⟨c ∘ (Homeomorph.refl B).prodCongr halfSpaceLine,
    hc.isOpenEmbedding.comp ((Homeomorph.refl B).prodCongr halfSpaceLine).isOpenEmbedding,
    fun b => h0 b⟩

theorem nonempty_chartedSpace_of_interior {M : Type} [TopologicalSpace M] {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    [ChartedSpace H M] [IsManifold J ∞ M] {N : ℕ} (T : (Fin N → ℝ) ≃L[ℝ] E) (S : Set M)
    (hS : ∀ x, x ∈ S ↔ J.IsInteriorPoint x) : Nonempty (ChartedSpace (Fin N → ℝ) S) := by
  refine nonempty_chartedSpace_of_germs fun x => ?_
  obtain ⟨δ, hδ, g, hg, h⟩ := exists_germ J ((hS x.1).1 x.2) T
  have hm (u) : g u ∈ S := (hS _).2 (h u).2.1
  refine ⟨⟨fun u => ⟨g u, hm u⟩, g.continuous.subtype_mk _⟩, ?_, Subtype.ext ?_⟩
  · refine .of_continuous_injective_isOpenMap (g.continuous.subtype_mk _)
      (fun a b e => hg.injective (congrArg Subtype.val e)) fun U hU => ?_
    have e : (fun u => (⟨g u, hm u⟩ : S)) '' U = Subtype.val ⁻¹' (g '' U) := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, e⟩
        exact ⟨u, hu, Subtype.ext e⟩
    change IsOpen ((fun u => (⟨g u, hm u⟩ : S)) '' U)
    rw [e]
    exact (hg.isOpenMap U hU).preimage continuous_subtype_val
  · change g 0 = x.1
    refine (extChartAt J x.1).injOn ?_ (mem_extChartAt_source _) ?_
    · rw [extChartAt_source]
      exact (h 0).1
    · rw [(h 0).2.2, squashChart_zero, map_zero, smul_zero, add_zero]

theorem exists_generator_of_sub_mem {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ}
    (u : Chains ℤ M (n + 1)) (g : C(Fin (n + 1) → ℝ, M)) (hg : IsOpenEmbedding g) (k : ℤ)
    (hk : IsUnit k) (h : u - k • germChain g ∈ pointBoundaries (g 0) n)
    (hu : (supportedComplex ℤ ({g 0}ᶜ : Set M)).projection.f (n + 1) u ∈
      (Relative.complex ℤ ({g 0}ᶜ : Set M)).cycles (n + 1)) :
    ∃ e : Relative.Homology ℤ ({g 0}ᶜ : Set M) (n + 1) ≃ₗ[ℤ] ℤ,
      e ((Relative.complex ℤ ({g 0}ᶜ : Set M)).cycleClass _ hu) = 1 := by
  have hcls : (Relative.complex ℤ ({g 0}ᶜ : Set M)).cycleClass _ hu =
      k • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) ({g 0}ᶜ : Set M) g
        (mapsTo_compl_point g hg.injective 0)).homologyMap (n + 1) (localStandardClass (n + 1)) := by
    have hm : (supportedComplex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).projection.f (n + 1)
        (modelChain (n + 1)) ∈ (Relative.complex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).cycles (n + 1) :=
      modelChain_cycle (n + 1)
    have hstd : (Relative.complex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).cycleClass _ hm =
        localStandardClass (n + 1) :=
      (exists_relative_chain _ (n + 1) (localStandardClass (n + 1))).choose_spec.choose_spec
    have hmap : (supportedComplex ℤ ({g 0}ᶜ : Set M)).projection.f (n + 1) (germChain g) ∈
        (Relative.complex ℤ ({g 0}ᶜ : Set M)).cycles (n + 1) :=
      (supportedComplex ℤ ({g 0}ᶜ : Set M)).projection_mem_cycles.2 (by
        change boundary ℤ n (push ℤ g (n + 1) (modelChain (n + 1))) ∈ _
        rw [← push_boundary]
        exact push_supportedIn ℤ g (mapsTo_compl_point g hg.injective 0) n
          ((supportedComplex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).projection_mem_cycles.1 hm))
    have hgerm : (Relative.complex ℤ ({g 0}ᶜ : Set M)).cycleClass _ hmap =
        (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) ({g 0}ᶜ : Set M) g
          (mapsTo_compl_point g hg.injective 0)).homologyMap (n + 1)
            (localStandardClass (n + 1)) := by
      rw [← hstd, ChainMap.homologyMap_cycleClass]
      rfl
    have hpt : (Relative.complex ℤ ({g 0}ᶜ : Set M)).cycleClass _ hu =
        k • (Relative.complex ℤ ({g 0}ᶜ : Set M)).cycleClass _ hmap := by
      obtain ⟨_, ⟨x, rfl⟩, s, hs, e⟩ := Submodule.mem_sup.1 h
      have e' : u = k • germChain g + boundary ℤ (n + 1) x + s := by
        rw [add_assoc, e, add_sub_cancel]
      have hs0 : (supportedComplex ℤ ({g 0}ᶜ : Set M)).projection.f (n + 1) s = 0 :=
        (supportedComplex ℤ ({g 0}ᶜ : Set M)).projection_eq_zero_iff.2 hs
      refine (?_ : _ = (Relative.complex ℤ ({g 0}ᶜ : Set M)).quotientMap (n + 1)
        (k • ⟨_, hmap⟩)).trans (map_zsmul _ k _)
      refine (Submodule.Quotient.eq _).2 ?_
      change (supportedComplex ℤ ({g 0}ᶜ : Set M)).projection.f (n + 1) u -
          k • (supportedComplex ℤ ({g 0}ᶜ : Set M)).projection.f (n + 1) (germChain g) ∈
        (Relative.complex ℤ ({g 0}ᶜ : Set M)).boundaries (n + 1)
      refine ⟨(supportedComplex ℤ ({g 0}ᶜ : Set M)).projection.f (n + 2) x, ?_⟩
      have hb : (supportedComplex ℤ ({g 0}ᶜ : Set M)).projection.f (n + 1)
          (boundary ℤ (n + 1) x) = (Relative.complex ℤ ({g 0}ᶜ : Set M)).d (n + 1)
            ((supportedComplex ℤ ({g 0}ᶜ : Set M)).projection.f (n + 2) x) :=
        (supportedComplex ℤ ({g 0}ᶜ : Set M)).projection.comm (n + 1) x
      have hu' : (supportedComplex ℤ ({g 0}ᶜ : Set M)).projection.f (n + 1) u =
          k • (supportedComplex ℤ ({g 0}ᶜ : Set M)).projection.f (n + 1) (germChain g) +
            (supportedComplex ℤ ({g 0}ᶜ : Set M)).projection.f (n + 1)
              (boundary ℤ (n + 1) x) := by
        refine (congrArg _ e').trans ?_
        refine (LinearMap.map_add _ _ _).trans ?_
        refine (congrArg₂ (· + ·) rfl hs0).trans ((add_zero _).trans ?_)
        refine (LinearMap.map_add _ _ _).trans (congrArg₂ (· + ·) ?_ rfl)
        exact map_zsmul ((supportedComplex ℤ ({g 0}ᶜ : Set M)).projection.f (n + 1)) k
          (germChain g)
      rw [← hb, hu']
      exact (add_sub_cancel_left _ _).symm
    rw [hpt, hgerm]
  obtain ⟨τ, hτ⟩ := exists_openEmbedding_iso g hg
  refine ⟨(τ.symm.trans (RealLocalHomology.Cycles.topEquiv (n + 1))).trans
    (LinearEquiv.smulOfUnit hk.unit), ?_⟩
  rw [hcls, ← hτ, LinearEquiv.trans_apply, LinearEquiv.trans_apply, map_zsmul, τ.symm_apply_apply,
    map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply]
  change hk.unit • (k • (1 : ℤ)) = 1
  rw [Units.smul_def, IsUnit.unit_spec, smul_eq_mul, smul_eq_mul, mul_one]
  rcases Int.isUnit_iff.1 hk with rfl | rfl <;> rfl

theorem locallyConnectedSpace_of_cobordismChart (M : Type) [TopologicalSpace M] (n : ℕ)
    [ChartedSpace (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) M] :
    LocallyConnectedSpace M := by
  have hc (d : ℕ) : LocallyPathConnectedSpace {v : Fin d → ℝ | ∀ i : Fin d, i.val = 0 → 0 ≤ v i} := by
    have h : Convex ℝ {v : Fin d → ℝ | ∀ i : Fin d, i.val = 0 → 0 ≤ v i} := by
      intro a ha b hb s t hs ht _ i hi
      exact add_nonneg (mul_nonneg hs (ha i hi)) (mul_nonneg ht (hb i hi))
    exact h.locallyPathConnectedSpace
  have h₁ : LocallyPathConnectedSpace (ManifoldHalfSpace (n + 1)) := hc (n + 1)
  have h₂ : LocallyPathConnectedSpace (EuclideanHalfSpace 1) := by
    have h : Convex ℝ {v : EuclideanSpace ℝ (Fin 1) | 0 ≤ v 0} := by
      intro a ha b hb s t hs ht _
      exact add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
    exact h.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyPathConnectedSpace (ManifoldHalfSpace (n + 1) × EuclideanHalfSpace 1))
  exact ChartedSpace.locallyConnectedSpace
    (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) M

theorem exists_lift_supportedIn {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf : IsInducing f) (n : ℕ) (c : Chains ℤ Y n)
    (hc : c ∈ supportedIn ℤ (range f) n) : ∃ d : Chains ℤ X n, push ℤ f n d = c := by
  have h : (supportedIn ℤ (univ : Set X) n).map (push ℤ f n) = supportedIn ℤ (range f) n := by
    rw [map_supportedIn ℤ f hf, image_univ]
  rw [← h] at hc
  obtain ⟨d, -, hd⟩ := hc
  exact ⟨d, hd⟩

end Novikov.WallSurgery.Tori
