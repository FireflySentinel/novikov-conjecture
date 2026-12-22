module

public import Novikov.CollaredLocalBoundary
public import Novikov.CollaredFundamentalClass
public import Novikov.CollaredBoundaryClass
public import Novikov.LefschetzDuality.Statements
public import Novikov.WallSurgery.Even.Duality
public import Novikov.WallSurgery.Odd.Transfer
public import Novikov.WallSurgery.Tori.ObstructionBase

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped unitInterval

namespace Novikov.WallSurgery.Tori

open Novikov.LefschetzDuality
open _root_.Novikov.WallSurgery.Even (UniversalCover Cover Orientation BundleOrientation
  IsNormalFrame IsFramingOrientation twistRelations twistedCap)
open _root_.Novikov.WallSurgery.Odd (frameAt isNormalFrame_frameAt)

theorem two_zsmul_targetChain_notMem {j n N : ℕ} (hj : 0 < j) (hN : N + 1 = j + n) :
    (2 : ℤ) • push ℤ (targetCover j n).proj (N + 1) (targetChain j n N) ∉
      LinearMap.range (boundary ℤ (N + 1)) ⊔
        supportedIn ℤ (targetBoundary j n : Set (Target j n)) (N + 1) := by
  intro hmem
  set U := targetCover j n
  set z := targetChain j n N
  set A : Set (Target j n) := (targetBoundary j n : Set (Target j n))
  have hP := isPoincarePair_targetChain hj hN
  obtain ⟨D, hD⟩ := hP.toIsDualityPair.relative 0 (N + 1) (Nat.zero_add _)
  obtain ⟨u₀⟩ : Nonempty U.space := PathConnectedSpace.nonempty
  set σ₀ : C(Simplex 0, U.space) := ContinuousMap.const _ u₀
  have h₀ : generator σ₀ ∈ (singularComplex ℤ U.space).cycles 0 :=
    (singularComplex ℤ U.space).mem_cycles_zero _
  obtain ⟨ψ, hψ⟩ := Submodule.mkQ_surjective _
    (D.symm ((singularComplex ℤ U.space).cycleClass _ h₀))
  replace hψ : equivariantClass ℤ (FreeAbelian n) ψ =
      D.symm ((singularComplex ℤ U.space).cycleClass _ h₀) := hψ
  obtain ⟨hc, hcap⟩ := hD ψ
  rw [hψ, D.apply_symm_apply, eq_comm] at hcap
  have hcap' := ((singularComplex ℤ U.space).cycleClass_eq_iff hc h₀).1 hcap
  obtain ⟨e, he⟩ := hcap'
  replace he : boundary ℤ 0 e =
      twistedCap (1 : FreeAbelian n →* ℤˣ) 0 (N + 1) (N + 1) (Nat.zero_add _) ψ.1 z -
        generator σ₀ := he
  have haugcap : augment ℤ (twistedCap (1 : FreeAbelian n →* ℤˣ) 0 (N + 1) (N + 1) (Nat.zero_add _)
      ψ.1 z) = 1 := by
    have h := augment_boundary ℤ e
    rw [he, map_sub, augment_generator, sub_eq_zero] at h
    exact h
  let ε : MonoidAlgebra ℤ (FreeAbelian n) →ₐ[ℤ] ℤ := MonoidAlgebra.lift ℤ ℤ (FreeAbelian n) 1
  have hε : ∀ g c, ε (MonoidAlgebra.single g c) = c := fun g c => by
    change MonoidAlgebra.lift ℤ ℤ (FreeAbelian n) 1 (MonoidAlgebra.single g c) = c
    rw [MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]
  have hdeck : ∀ (a : MonoidAlgebra ℤ (FreeAbelian n)) (ζ : C(Simplex 0, U.space)),
      augment ℤ (deckSum ℤ (FreeAbelian n) 0 a (generator ζ)) = ε a := by
    intro a ζ
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
    | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add]
    | single g c =>
      have e : deckSum ℤ (FreeAbelian n) 0 (MonoidAlgebra.single g c) (generator ζ) =
          c • push ℤ (translate (FreeAbelian n) g⁻¹) 0 (generator ζ) := by
        change Finsupp.linearCombination ℤ
          (fun g : FreeAbelian n => push ℤ (translate (FreeAbelian n) (E := U.space) g⁻¹) 0)
          (Finsupp.single g c) (generator ζ) = _
        rw [Finsupp.linearCombination_single, LinearMap.smul_apply]
      rw [e, map_zsmul, push_generator, augment_generator, hε, smul_eq_mul, mul_one]
  let χ : Chains ℤ U.space (N + 1) →ₗ[ℤ] ℤ := ε.toLinearMap.comp ψ.1
  have hback : LefschetzDuality.backFace (N + 1) (N + 1) le_rfl =
      ContinuousMap.id (Simplex (N + 1)) := by
    have e : (fun i : Fin (N + 1 + 1) => (⟨N + 1 - (N + 1) + i.val, by omega⟩ : Fin (N + 1 + 1))) =
        id := funext fun i => Fin.ext (by simp)
    refine ContinuousMap.ext fun a => ?_
    change OAI.Analysis.FunctionSimplex.stdSimplex.map _ a = a
    rw [e, OAI.Analysis.FunctionSimplex.stdSimplex.map_id_apply]
  have hχ : χ z = 1 := by
    have e : (augment ℤ).comp (twistedCap (1 : FreeAbelian n →* ℤˣ) 0 (N + 1) (N + 1) (Nat.zero_add _)
        ψ.1) = χ := by
      refine Finsupp.lhom_ext' fun ζ => LinearMap.ext_ring ?_
      change augment ℤ (twistedCap (1 : FreeAbelian n →* ℤˣ) 0 (N + 1) (N + 1) (Nat.zero_add _)
        ψ.1 (generator ζ)) = χ (generator ζ)
      rw [_root_.Novikov.WallSurgery.Even.twistedCap_one, groupCapAt, linearExtend_generator,
        hdeck, hback, ContinuousMap.comp_id]
      rfl
    rw [← e]
    exact haugcap
  have hinv : ∀ (g : FreeAbelian n) c, χ (push ℤ (translate (FreeAbelian n) g) (N + 1) c) = χ c := by
    intro g c
    change ε (ψ.1 (push ℤ (translate (FreeAbelian n) g) (N + 1) c)) = ε (ψ.1 c)
    rw [ψ.2.1.1 g c, map_mul, hε, one_mul]
  have hsc : ∀ m, SimplyConnectedSpace (Simplex m) := fun m =>
    have : ContractibleSpace (Simplex m) :=
      (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (m + 1))).contractibleSpace
        ⟨_, (OAI.Analysis.FunctionSimplex.stdSimplex.vertex (0 : Fin (m + 1))).2⟩
    SimplyConnectedSpace.ofContractible _
  have hlc : ∀ m, LocallyPathConnectedSpace (Simplex m) := fun m =>
    (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (m + 1))).locallyPathConnectedSpace
  have hlift : ∀ ζ : C(Simplex (N + 1), Target j n), ∃ τ : C(Simplex (N + 1), U.space),
      U.proj.comp τ = ζ := by
    intro ζ
    obtain ⟨x, hx⟩ := U.isQuotientCoveringMap.surjective (ζ (vertex 0))
    obtain ⟨τ, ⟨-, hτ⟩, -⟩ :=
      U.isQuotientCoveringMap.isCoveringMap.existsUnique_continuousMap_lifts ζ (vertex 0) x hx
    exact ⟨τ, ContinuousMap.ext (congrFun hτ)⟩
  choose lift hlift using hlift
  let L : Chains ℤ (Target j n) (N + 1) →ₗ[ℤ] Chains ℤ U.space (N + 1) :=
    linearExtend fun ζ => generator (lift ζ)
  have hχL : χ.comp (L.comp (push ℤ U.proj (N + 1))) = χ := by
    refine Finsupp.lhom_ext' fun ζ => LinearMap.ext_ring ?_
    change χ (L (push ℤ U.proj (N + 1) (generator ζ))) = χ (generator ζ)
    rw [push_generator, linearExtend_generator]
    set τ := lift (U.proj.comp ζ) with hτ
    have hτζ : U.proj.comp τ = U.proj.comp ζ := hlift _
    obtain ⟨g, hg⟩ := U.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
      (DFunLike.congr_fun hτζ (vertex 0))
    have e : τ = (translate (FreeAbelian n) g).comp ζ := by
      refine ContinuousMap.ext (congrFun
        (U.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq τ.continuous
          ((translate (FreeAbelian n) g).comp ζ).continuous (funext fun a => ?_) (vertex 0)
          hg.symm))
      change U.proj (τ a) = U.proj (g • ζ a)
      rw [U.proj_smul]
      exact DFunLike.congr_fun hτζ a
    rw [e, ← push_generator]
    exact hinv g _
  have hpL : (push ℤ U.proj (N + 1)).comp L = LinearMap.id := by
    refine Finsupp.lhom_ext' fun ζ => LinearMap.ext_ring ?_
    change push ℤ U.proj (N + 1) (L (generator ζ)) = generator ζ
    rw [linearExtend_generator, push_generator, hlift]
  obtain ⟨a, ⟨w, rfl⟩, s, hs, hsum⟩ := Submodule.mem_sup.1 hmem
  have h₁ : χ (L (boundary ℤ (N + 1) w)) = 0 := by
    set w' : Chains ℤ U.space (N + 2) :=
      linearExtend (fun ζ : C(Simplex (N + 2), Target j n) => generator
        ((U.isQuotientCoveringMap.isCoveringMap.existsUnique_continuousMap_lifts ζ (vertex 0)
          (U.isQuotientCoveringMap.surjective (ζ (vertex 0))).choose
          (U.isQuotientCoveringMap.surjective (ζ (vertex 0))).choose_spec).choose)) w with hw'
    have hpw : push ℤ U.proj (N + 2) w' = w := by
      have e : (push ℤ U.proj (N + 2)).comp (linearExtend
          (fun ζ : C(Simplex (N + 2), Target j n) => generator
            ((U.isQuotientCoveringMap.isCoveringMap.existsUnique_continuousMap_lifts ζ (vertex 0)
              (U.isQuotientCoveringMap.surjective (ζ (vertex 0))).choose
              (U.isQuotientCoveringMap.surjective (ζ (vertex 0))).choose_spec).choose))) =
          LinearMap.id := by
        refine Finsupp.lhom_ext' fun ζ => LinearMap.ext_ring ?_
        change push ℤ U.proj (N + 2) (linearExtend _ (generator ζ)) = generator ζ
        rw [linearExtend_generator, push_generator]
        exact congrArg _ (ContinuousMap.ext (congrFun
          (U.isQuotientCoveringMap.isCoveringMap.existsUnique_continuousMap_lifts ζ (vertex 0)
            (U.isQuotientCoveringMap.surjective (ζ (vertex 0))).choose
            (U.isQuotientCoveringMap.surjective (ζ (vertex 0))).choose_spec).choose_spec.1.2))
      exact LinearMap.congr_fun e w
    rw [← hpw, ← push_boundary]
    refine (LinearMap.congr_fun hχL _).trans ?_
    change ε (ψ.1 (boundary ℤ (N + 1) w')) = 0
    rw [show ψ.1 (boundary ℤ (N + 1) w') = 0 from LinearMap.congr_fun ψ.2.2 w', map_zero]
  have h₂ : χ (L s) = 0 := by
    have hL : L s ∈ supportedIn ℤ (U.proj ⁻¹' A) (N + 1) := by
      have hle : supportedIn ℤ A (N + 1) ≤
          (supportedIn ℤ (U.proj ⁻¹' A) (N + 1)).comap L := by
        refine Finsupp.supported_eq_span_single (R := ℤ) _ |>.le.trans (Submodule.span_le.2 ?_)
        rintro _ ⟨ζ, hζ, rfl⟩
        change L (generator ζ) ∈ supportedIn ℤ (U.proj ⁻¹' A) (N + 1)
        rw [linearExtend_generator]
        refine generator_mem_supported fun a => ?_
        rw [mem_preimage, ← ContinuousMap.comp_apply, hlift]
        exact hζ a
      exact hle hs
    change ε (ψ.1 (L s)) = 0
    rw [ψ.2.1.2 _ hL, map_zero]
  have h₃ := congrArg (fun c => χ (L c)) hsum
  have h₄ : χ (L (push ℤ (targetCover j n).proj (N + 1) z)) = 1 :=
    (LinearMap.congr_fun hχL z).trans hχ
  simp only [map_add, map_zsmul, h₁, h₂, add_zero] at h₃
  rw [h₄] at h₃
  exact absurd h₃ (by norm_num)

theorem exists_orientation_unit {π : Type} [Group π] {Y : Type} [TopologicalSpace Y]
    {M : Type} [TopologicalSpace M] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold J (⊤ : ℕ∞) M] {ξ : _root_.Novikov.WallSurgery.Normal.ProjectionBundle Y}
    {φ : C(M, Y)} {s : ℕ} {U : UniversalCover π Y}
    (F : _root_.Novikov.WallSurgery.Normal.StableFraming J (ξ.pullback φ) s)
    {o o' : Orientation J 1 U φ} (ho : IsFramingOrientation U F o)
    (ho' : IsFramingOrientation U F o') : ∃ δ : ℤˣ, ∀ x, o'.sign x = δ * o.sign x := by
  obtain ⟨ε, hε⟩ := ho
  obtain ⟨ε', hε'⟩ := ho'
  set d : U.space → ℤˣ := fun u =>
    ε.sign u (frameAt (ξ := ξ) (U.proj u)) * ε'.sign u (frameAt (ξ := ξ) (U.proj u)) with hd
  have hind : ∀ u β, IsNormalFrame ξ (U.proj u) β → d u = ε.sign u β * ε'.sign u β := by
    intro u β hβ
    have h₀ := isNormalFrame_frameAt (ξ := ξ) (U.proj u)
    obtain ⟨g, hg⟩ := _root_.Novikov.WallSurgery.Odd.exists_frame_change h₀ hβ
    have hg0 : LinearMap.det g.toContinuousLinearMap.toLinearMap ≠ 0 :=
      (LinearEquiv.isUnit_det' g.toLinearEquiv).ne_zero
    refine Units.ext ?_
    rw [hd, Units.val_mul, Units.val_mul, hg, ε.frame_change _ _ g h₀, ε'.frame_change _ _ g h₀]
    have h := _root_.Novikov.WallSurgery.Odd.signType_coe_mul_self hg0
    linear_combination (-(((ε.sign u (frameAt (ξ := ξ) (U.proj u))) : ℤ) *
      (ε'.sign u (frameAt (ξ := ξ) (U.proj u)) : ℤ))) * h
  have hloc : IsLocallyConstant d := by
    refine (IsLocallyConstant.iff_eventually_eq d).2 fun u₀ => ?_
    set β₀ := frameAt (ξ := ξ) (U.proj u₀) with hβ₀
    have h₀ : IsNormalFrame ξ (U.proj u₀) β₀ := isNormalFrame_frameAt _
    let β : U.space → (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ) :=
      fun u => (ξ.proj (U.proj u)).comp β₀
    have hβc : Continuous β :=
      (ξ.proj.continuous.comp U.proj.continuous).clm_comp continuous_const
    have hβ₀' : β u₀ = β₀ := ContinuousLinearMap.ext fun v => h₀.2 v
    have hframe : ∀ᶠ u in 𝓝 u₀, IsNormalFrame ξ (U.proj u) (β u) := by
      have h : {f : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ) | Injective f} ∈ 𝓝 (β u₀) := by
        rw [hβ₀']
        exact ContinuousLinearMap.isOpen_injective.mem_nhds h₀.1
      filter_upwards [hβc.continuousAt h] with u hu
      exact ⟨hu, fun v => DFunLike.congr_fun (ξ.idem (U.proj u)) (β₀ v)⟩
    have hsign : ∀ η : BundleOrientation 1 U ξ, ∀ᶠ u in 𝓝 u₀, η.sign u (β u) = η.sign u₀ β₀ := by
      intro η
      let S := {p : U.space × ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
        IsNormalFrame ξ (U.proj p.1) p.2}
      have h := η.isLocallyConstant.eventually_eq (⟨(u₀, β₀), h₀⟩ : S)
      rw [nhds_subtype_eq_comap, eventually_comap] at h
      have ht : Tendsto (fun u => (u, β u)) (𝓝 u₀) (𝓝 (u₀, β₀)) := by
        have h₂ := (continuous_id.prodMk hβc).continuousAt (x := u₀)
        rwa [ContinuousAt, id_eq, hβ₀'] at h₂
      filter_upwards [ht.eventually h, hframe] with u hu hu'
      exact hu ⟨(u, β u), hu'⟩ rfl
    filter_upwards [hframe, hsign ε, hsign ε'] with u hu h₁ h₂
    rw [hind u (β u) hu, h₁, h₂]
  obtain ⟨u₀⟩ : Nonempty U.space := PathConnectedSpace.nonempty
  refine ⟨d u₀, fun x => Units.ext ?_⟩
  have hβ := isNormalFrame_frameAt (ξ := ξ) (φ x.1.1)
  have hβ' : IsNormalFrame ξ (U.proj x.1.2) (frameAt (ξ := ξ) (φ x.1.1)) := x.2 ▸ hβ
  rw [hloc.apply_eq_of_preconnectedSpace u₀ x.1.2, hind _ _ hβ', Units.val_mul, Units.val_mul,
    hε x _ hβ, hε' x _ hβ]
  have h := congrArg Units.val (Int.units_mul_self (ε.sign x.1.2 (frameAt (ξ := ξ) (φ x.1.1))))
  rw [Units.val_mul, Units.val_one] at h
  linear_combination (-((ε'.sign x.1.2 (frameAt (ξ := ξ) (φ x.1.1)) : ℤ) *
    (SignType.sign (LinearMap.det (_root_.Novikov.WallSurgery.Even.framingAt F x.1.1
      (frameAt (ξ := ξ) (φ x.1.1)))) : ℤ))) * h

end Novikov.WallSurgery.Tori
