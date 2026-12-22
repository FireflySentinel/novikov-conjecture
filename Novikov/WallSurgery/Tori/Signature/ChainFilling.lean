module

public import Novikov.TopologicalBordism.BordismFilling
public import Novikov.TransverseFilling
public import Novikov.TopologicalBordism.PointClass
public import Novikov.SymmetricSignatureAssemblyPreimage

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped unitInterval

namespace Novikov.CollarPinch

open ManifoldCollar

theorem push_sub_push_mem_range {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) (u : Chains ℤ X n)
    (hu : u ∈ (singularComplex ℤ X).cycles n) :
    push ℤ f n u - push ℤ g n u ∈ LinearMap.range (boundary ℤ n) := by
  obtain ⟨T⟩ := h
  exact ⟨prismOperator T n u, prismHomotopy_boundary_cycle T n u hu⟩

theorem mem_range_boundary_of_mem_sup {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {d : ℕ} [ChartedSpace (Fin (d + 1) → ℝ) M] (S : Set M) (hd : Dense Sᶜ)
    (u : Chains ℤ M (d + 1)) (hu : boundary ℤ d u = 0)
    (h : u ∈ LinearMap.range (boundary ℤ (d + 1)) ⊔ supportedIn ℤ S (d + 1)) :
    u ∈ LinearMap.range (boundary ℤ (d + 1)) := by
  obtain ⟨_, ⟨b, rfl⟩, s, hs, rfl⟩ := Submodule.mem_sup.mp h
  have hsc : s ∈ (singularComplex ℤ M).cycles (d + 1) := by
    have h0 : boundary ℤ d (boundary ℤ (d + 1) b) = 0 := (singularComplex ℤ M).d_sq d b
    rw [map_add, h0, zero_add] at hu
    exact ((singularComplex ℤ M).mem_cycles_succ d s).mpr hu
  have hpt (x : M) (hx : x ∈ Sᶜ) : pointClass (d + 1) s hsc x = 0 := by
    have h0 : (supportedComplex ℤ ({x}ᶜ : Set M)).projection.f (d + 1) s = 0 := by
      refine (supportedComplex ℤ ({x}ᶜ : Set M)).projection_eq_zero_iff.mpr ?_
      have hsub : supportedIn ℤ S (d + 1) ≤ supportedIn ℤ ({x}ᶜ : Set M) (d + 1) :=
        Finsupp.supported_mono fun f hf a (ha : f a = x) => hx (ha ▸ hf a)
      exact hsub hs
    unfold pointClass
    refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
    refine (congrArg ((Relative.complex ℤ ({x}ᶜ : Set M)).quotientMap (d + 1))
      (show (⟨_, _⟩ : (Relative.complex ℤ ({x}ᶜ : Set M)).cycles (d + 1)) = 0 from
        Subtype.ext h0)).trans (map_zero _)
  have hz : (0 : Chains ℤ M (d + 1)) ∈ (singularComplex ℤ M).cycles (d + 1) := Submodule.zero_mem _
  have h00 (x : M) : pointClass (d + 1) (0 : Chains ℤ M (d + 1)) hz x = 0 := by
    unfold pointClass
    refine (congrArg _ (show (singularComplex ℤ M).cycleClass 0 hz = 0 from
      map_zero ((singularComplex ℤ M).quotientMap (d + 1)))).trans (map_zero _)
  obtain ⟨e, he⟩ := exists_boundary_of_pointClass_eq (d + 1) s 0 hsc hz fun x =>
    (pointClass_eq_zero_of_dense (d + 1) s hsc Sᶜ hd hpt x).trans (h00 x).symm
  refine ⟨b + e, ?_⟩
  rw [map_add, he, zero_add]

theorem exists_generator_pointClass {d : ℕ} (M : ClosedOrientedManifold.{0} d)
    (w : Chains ℤ M.space d) (hw : w ∈ (singularComplex ℤ M.space).cycles d)
    (hfund : integralAbsoluteHomologyEquiv M.space d M.fundamentalClass =
      (singularComplex ℤ M.space).cycleClass w hw) (x : M.space) :
    ∃ e : Relative.Homology ℤ ({x}ᶜ : Set M.space) d ≃ₗ[ℤ] ℤ, e (pointClass d w hw x) = 1 := by
  obtain ⟨e, he⟩ := M.localOrientation x
  refine ⟨(integralLocalHomologyEquiv M.space x d).symm.trans e, ?_⟩
  have h := integralLocalHomologyEquiv_projection M.space x d M.fundamentalClass
  rw [hfund] at h
  change e ((integralLocalHomologyEquiv M.space x d).symm (pointClass d w hw x)) = 1
  unfold pointClass
  rw [← h, LinearEquiv.symm_apply_apply]
  exact he

theorem exists_openEmbedding_iso {X : Type} [TopologicalSpace X] [T2Space X] {d : ℕ}
    (χ : C(Fin d → ℝ, X)) (hχ : IsOpenEmbedding χ) :
    ∃ sg : Relative.Homology ℤ ({0}ᶜ : Set (Fin d → ℝ)) d ≃ₗ[ℤ]
        Relative.Homology ℤ ({χ 0}ᶜ : Set X) d,
      ∀ b, sg b = (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin d → ℝ)) ({χ 0}ᶜ : Set X) χ
        (mapsTo_compl_point χ hχ.injective 0)).homologyMap d b := by
  have hpre : ({0}ᶜ : Set (Fin d → ℝ)) = χ ⁻¹' ({χ 0}ᶜ : Set X) := by
    ext v
    exact not_congr hχ.injective.eq_iff.symm
  have hcov : range χ ∪ ({χ 0}ᶜ : Set X) = univ := by
    refine eq_univ_of_forall fun b => ?_
    by_cases hb : b = χ 0
    · exact Or.inl ⟨0, hb.symm⟩
    · exact Or.inr hb
  have hq := relativeExcision_of_preimage χ hpre (mapsTo_compl_point χ hχ.injective 0)
    isOpen_compl_singleton hχ hcov
  exact ⟨(Relative.inducedMap ℤ ({0}ᶜ : Set (Fin d → ℝ)) ({χ 0}ᶜ : Set X) χ
    (mapsTo_compl_point χ hχ.injective 0)).homologyEquiv hq d, fun _ => rfl⟩

theorem exists_generator_halfSpace {m : ℕ} {W : TopCat.{0}} [T2Space W] {A : Set W}
    (g : C(NNReal × (Fin (m + 1) → ℝ), W)) (hg : IsOpenEmbedding g)
    (sg : C(Fin (m + 1) → ℝ, A)) (hsg : ∀ u, (sg u).1 = g (0, u))
    (hgA : ∀ t u, g (t, u) ∈ A → t = 0) (hsgi : Injective sg)
    (c : Chains ℤ W (m + 2)) (z : Chains ℤ A (m + 1)) (hz : z ∈ (singularComplex ℤ A).cycles (m + 1))
    (hc : boundary ℤ (m + 1) c = push ℤ (inclusion A) (m + 1) z) (k : ℤ) (hk : IsUnit k)
    (hkz : pointClass (m + 1) z hz (sg 0) = k • (Relative.inducedMap ℤ
      ({0}ᶜ : Set (Fin (m + 1) → ℝ)) ({sg 0}ᶜ : Set A) sg
      (mapsTo_compl_point sg hsgi 0)).homologyMap (m + 1) (localStandardClass (m + 1)))
    (hx : boundary ℤ (m + 1) c ∈ supportedIn ℤ ({g (1/4, 0)}ᶜ : Set W) (m + 1)) :
    ∃ e : Relative.Homology ℤ ({g (1/4, 0)}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
      e (integralRelativeChainClass c ({g (1/4, 0)}ᶜ : Set W) hx) = 1 := by
  have h := integralRelativeChainClass_halfSpace g hg sg hsg hgA hsgi c z hz hc k hkz hx
  obtain ⟨G, hG, hG0, -, -, hGm, hGcl⟩ := exists_halfSpace_box g hg
  have h1 := hGcl (halfCoordinates_mapsTo g hg.injective)
  have hgen : ∃ e : Relative.Homology ℤ ({g (1/4, 0)}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
      e ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (m + 2) → ℝ)) ({g (1/4, 0)}ᶜ : Set W)
        (halfCoordinates g) (halfCoordinates_mapsTo g hg.injective)).homologyMap (m + 2)
          (localStandardClass (m + 2))) = 1 := by
    rw [← h1]
    have transport : ∀ z, G 0 = z → ∀ hm : MapsTo G ({0}ᶜ : Set (Fin (m + 2) → ℝ)) ({z}ᶜ : Set W),
        ∃ e : Relative.Homology ℤ ({z}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
          e ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (m + 2) → ℝ)) ({z}ᶜ : Set W) G hm).homologyMap
            (m + 2) (localStandardClass (m + 2))) = 1 := by
      rintro z rfl hm
      obtain ⟨τ, hτ⟩ := exists_openEmbedding_iso G hG
      refine ⟨τ.symm.trans (RealLocalHomology.Cycles.topEquiv (m + 2)), ?_⟩
      rw [← hτ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, localStandardClass,
        LinearEquiv.apply_symm_apply]
    exact transport _ hG0 hGm
  rw [h]
  exact exists_generator_smul hgen (hk.mul (isUnit_collarSign _))

theorem exists_generator_of_dense {m : ℕ} {W : TopCat.{0}} [T2Space W] {A : Set W} (hA : IsClosed A)
    [ChartedSpace (Fin (m + 2) → ℝ) (↥(Aᶜ))] (c : Chains ℤ W (m + 2))
    (hc : ∀ x ∉ A, boundary ℤ (m + 1) c ∈ supportedIn ℤ ({x}ᶜ : Set W) (m + 1))
    (hcA : boundary ℤ (m + 1) c ∈ supportedIn ℤ A (m + 1)) (S : Set W) (hS : Aᶜ ⊆ closure S)
    (h : ∀ y ∈ S, ∀ hy : y ∉ A,
      ∃ e : Relative.Homology ℤ ({y}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
        e (integralRelativeChainClass c ({y}ᶜ : Set W) (hc y hy)) = 1)
    (x : W) (hx : x ∉ A) :
    ∃ e : Relative.Homology ℤ ({x}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
      e (integralRelativeChainClass c ({x}ᶜ : Set W) (hc x hx)) = 1 := by
  obtain ⟨j₀, hj₀, hx₀⟩ := exists_openEmbedding_centered (E := Fin (m + 2) → ℝ)
    (Z := ↥(Aᶜ)) ⟨x, hx⟩
  let j : C(Fin (m + 2) → ℝ, W) := ⟨fun v => (j₀ v).1, continuous_subtype_val.comp j₀.continuous⟩
  have hj : IsOpenEmbedding j := hA.isOpen_compl.isOpenEmbedding_subtypeVal.comp hj₀
  have hj0 : j 0 = x := congrArg Subtype.val hx₀
  have hmem : x ∈ closure S := hS hx
  obtain ⟨y, ⟨v, hv, hvy⟩, hyS⟩ := mem_closure_iff.mp hmem (j '' Metric.ball 0 1)
    (hj.isOpenMap _ Metric.isOpen_ball) ⟨0, Metric.mem_ball_self one_pos, hj0⟩
  have hv' : ‖v‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  let B : Set W := (embeddedClosedBall j 1)ᶜ
  have hAB : A ⊆ B := by
    rintro a ha ⟨u, -, rfl⟩
    exact (j₀ u).2 ha
  have hcB : boundary ℤ (m + 1) c ∈ supportedIn ℤ B (m + 1) :=
    Finsupp.supported_mono (show simplicesIn A (m + 1) ⊆ simplicesIn B (m + 1) from
      fun _ hf t => hAB (hf t)) hcA
  have compare (u : Fin (m + 2) → ℝ) (hu : ‖u‖ < 1) (hu' : j u ∉ A) :
      ∃ ρ : Relative.Homology ℤ B (m + 2) ≃ₗ[ℤ] Relative.Homology ℤ ({j u}ᶜ : Set W) (m + 2),
        ρ (integralRelativeChainClass c B hcB) =
          integralRelativeChainClass c ({j u}ᶜ : Set W) (hc _ hu') := by
    refine ⟨(Relative.inducedMap ℤ B ({j u}ᶜ : Set W) (ContinuousMap.id W) _).homologyEquiv
      (embeddedClosedBall_specialize_quasiIso j hj ℤ 1 u hu) (m + 2), ?_⟩
    change (Relative.inducedMap ℤ B ({j u}ᶜ : Set W) (ContinuousMap.id W) _).homologyMap (m + 2)
      (integralRelativeChainClass c B hcB) = _
    unfold integralRelativeChainClass
    refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
    refine congrArg ((Relative.complex ℤ ({j u}ᶜ : Set W)).quotientMap (m + 2)) (Subtype.ext ?_)
    change (supportedComplex ℤ ({j u}ᶜ : Set W)).projection.f (m + 2)
      (push ℤ (ContinuousMap.id W) (m + 2) c) = _
    rw [push_id]
  have hvA : j v ∉ A := (j₀ v).2
  obtain ⟨ρ, hρ⟩ := compare v hv' hvA
  have h0A : j 0 ∉ A := (j₀ 0).2
  obtain ⟨ρ₀, hρ₀⟩ := compare 0 (by rw [norm_zero]; exact one_pos) h0A
  subst hvy
  obtain ⟨e, he⟩ := h (j v) hyS hvA
  have key : ∃ e : Relative.Homology ℤ ({j 0}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
      e (integralRelativeChainClass c ({j 0}ᶜ : Set W) (hc _ h0A)) = 1 := by
    refine ⟨ρ₀.symm.trans (ρ.trans e), ?_⟩
    rw [← hρ₀, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply, hρ]
    exact he
  have transport : ∀ z, z = x → ∀ h0 : z ∉ A,
      (∃ e : Relative.Homology ℤ ({z}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
        e (integralRelativeChainClass c ({z}ᶜ : Set W) (hc z h0)) = 1) →
      ∃ e : Relative.Homology ℤ ({x}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
        e (integralRelativeChainClass c ({x}ᶜ : Set W) (hc x hx)) = 1 := by
    rintro z rfl h0 key
    exact key
  exact transport (j 0) hj0 h0A key

theorem nonempty_topologicalFilling_of_propagation {m : ℕ} {Y : TopCat.{0}} {W : Type}
    [TopologicalSpace W] [T2Space W] [CompactSpace W] [SecondCountableTopology W] (A : Set W)
    (collar : ManifoldCollar (TopCat.of W) A) [ChartedSpace (Fin (m + 2) → ℝ) (↥(Aᶜ))]
    {ι : Type} [Fintype ι] (M : ι → ClosedOrientedManifold.{0} (m + 1)) (ε : ι → ℤ)
    (hε : ∀ i, IsUnit (ε i)) (β : ∀ i, C((M i).space, W))
    (hβ : Injective fun x : Σ i, (M i).space => β x.1 x.2)
    (hβA : range (fun x : Σ i, (M i).space => β x.1 x.2) = A)
    (w : ∀ i, Chains ℤ (M i).space (m + 1)) (hw : ∀ i, boundary ℤ m (w i) = 0)
    (hfund : ∀ i, integralAbsoluteHomologyEquiv (M i).space (m + 1) (M i).fundamentalClass =
      (singularComplex ℤ (M i).space).cycleClass (w i)
        (((singularComplex ℤ (M i).space).mem_cycles_succ m (w i)).mpr (hw i)))
    (hsum : ∑ i, ε i • push ℤ (β i) (m + 1) (w i) ∈ LinearMap.range (boundary ℤ (m + 1)))
    (S : Set W)
    (hprop : ∀ (c : Chains ℤ (TopCat.of W) (m + 2))
      (hc : ∀ x ∉ A, boundary ℤ (m + 1) c ∈ supportedIn ℤ ({x}ᶜ : Set W) (m + 1)),
      boundary ℤ (m + 1) c ∈ supportedIn ℤ A (m + 1) →
      (∀ y ∈ S, ∀ hy : y ∉ A,
        ∃ e : Relative.Homology ℤ ({y}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
          e (integralRelativeChainClass (W := TopCat.of W) c ({y}ᶜ : Set W) (hc y hy)) = 1) →
      ∀ x (hx : x ∉ A), ∃ e : Relative.Homology ℤ ({x}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
        e (integralRelativeChainClass (W := TopCat.of W) c ({x}ᶜ : Set W) (hc x hx)) = 1)
    (hhalf : ∀ y ∈ S, ∃ (i : ι) (χ : C(Fin (m + 1) → ℝ, (M i).space))
      (g : C(NNReal × (Fin (m + 1) → ℝ), W)), IsOpenEmbedding χ ∧ IsOpenEmbedding g ∧
        (∀ u, g (0, u) = β i (χ u)) ∧ (∀ t u, g (t, u) ∈ A → t = 0) ∧ g (1/4, 0) = y)
    (F : C(W, Y)) (f : ∀ i, (M i).space ⟶ Y) (hF : ∀ i x, F (β i x) = f i x) :
    Nonempty (TopologicalFilling (Y := Y) M ε f) := by
  have (i : ι) : CompactSpace (M i).space := (M i).compact
  have (i : ι) : T2Space (M i).space := (M i).hausdorff
  have hA : IsClosed A := by
    rw [← hβA]
    exact (isCompact_range (continuous_sigma fun i => (β i).continuous)).isClosed
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  let b (i : ι) : C((M i).space, A) :=
    ⟨fun x => ⟨β i x, hβA ▸ ⟨⟨i, x⟩, rfl⟩⟩, (β i).continuous.subtype_mk _⟩
  have hb : Bijective fun x : Σ i, (M i).space => b x.1 x.2 := by
    refine ⟨fun x y h => hβ (congrArg Subtype.val h), fun a => ?_⟩
    have ha : a.1 ∈ range fun x : Σ i, (M i).space => β x.1 x.2 := hβA.symm ▸ a.2
    obtain ⟨x, hx⟩ := ha
    exact ⟨x, Subtype.ext hx⟩
  let e : (Σ i, (M i).space) ≃ₜ A := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hb) (continuous_sigma fun i => (b i).continuous)
  have hbinj (i : ι) : Injective (b i) := fun x y h =>
    eq_of_heq (Sigma.mk.inj (hb.injective (a₁ := ⟨i, x⟩) (a₂ := ⟨i, y⟩) h)).2
  have hwc (i : ι) : w i ∈ (singularComplex ℤ (M i).space).cycles (m + 1) :=
    ((singularComplex ℤ (M i).space).mem_cycles_succ m (w i)).mpr (hw i)
  have hpc (i : ι) : push ℤ (b i) (m + 1) (w i) ∈ (singularComplex ℤ A).cycles (m + 1) := by
    refine ((singularComplex ℤ A).mem_cycles_succ m _).mpr ?_
    change boundary ℤ m (push ℤ (b i) (m + 1) (w i)) = 0
    rw [← push_boundary, hw, map_zero]
  let zc (i : ι) : (singularComplex ℤ A).cycles (m + 1) := ⟨_, hpc i⟩
  let edge : Chains ℤ A (m + 1) := ∑ i, ε i • push ℤ (b i) (m + 1) (w i)
  have hedge : edge = (∑ i, ε i • zc i).1 := by
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  have hec : edge ∈ (singularComplex ℤ A).cycles (m + 1) := hedge ▸ (∑ i, ε i • zc i).2
  obtain ⟨c, hc⟩ := hsum
  have hce : boundary ℤ (m + 1) c = push ℤ (inclusion A) (m + 1) edge := by
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, push_comp]
    rfl
  have hcA : boundary ℤ (m + 1) c ∈ supportedIn ℤ A (m + 1) := by
    rw [hce]
    refine push_supportedIn ℤ (inclusion A) (A := univ) (fun a _ => a.2) (m + 1)
      (mem_supportedIn_univ edge)
  have hcx (x : W) (hx : x ∉ A) :
      boundary ℤ (m + 1) c ∈ supportedIn ℤ ({x}ᶜ : Set W) (m + 1) :=
    integralRelativeChainClass_cycle (W := TopCat.of W) (A := A) c edge hce x hx
  have hgen (y : W) (hyS : y ∈ S) (hy : y ∉ A) :
      ∃ e : Relative.Homology ℤ ({y}ᶜ : Set W) (m + 2) ≃ₗ[ℤ] ℤ,
        e (integralRelativeChainClass (W := TopCat.of W) c ({y}ᶜ : Set W) (hcx y hy)) = 1 := by
    obtain ⟨i, χ, g, hχ, hg, hg0, hgA, rfl⟩ := hhalf y hyS
    let sg : C(Fin (m + 1) → ℝ, A) := (b i).comp χ
    have hsgi : Injective sg := (hbinj i).comp hχ.injective
    obtain ⟨τ, hτ⟩ := exists_openEmbedding_iso χ hχ
    have : T2Space (M i).space := (M i).hausdorff
    let k : ℤ := RealLocalHomology.Cycles.topEquiv (m + 1)
      (τ.symm (pointClass (m + 1) (w i) (hwc i) (χ 0)))
    have hk0 : τ.symm (pointClass (m + 1) (w i) (hwc i) (χ 0)) =
        k • localStandardClass (m + 1) := by
      refine (RealLocalHomology.Cycles.topEquiv (m + 1)).injective ?_
      rw [map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    have hpt : pointClass (m + 1) (w i) (hwc i) (χ 0) =
        k • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (m + 1) → ℝ)) ({χ 0}ᶜ : Set (M i).space) χ
          (mapsTo_compl_point χ hχ.injective 0)).homologyMap (m + 1)
            (localStandardClass (m + 1)) := by
      rw [← hτ, ← map_zsmul, ← hk0, LinearEquiv.apply_symm_apply]
    have hk : IsUnit k := by
      obtain ⟨e₁, he₁⟩ := exists_generator_pointClass (M i) (w i) (hwc i) (hfund i) (χ 0)
      rw [hpt, map_zsmul, smul_eq_mul] at he₁
      exact IsUnit.of_mul_eq_one _ he₁
    have hsmul : pointClass (m + 1) edge hec (sg 0) =
        ε i • pointClass (m + 1) (push ℤ (b i) (m + 1) (w i)) (hpc i) (b i (χ 0)) := by
      have h1 : pointClass (m + 1) edge hec (sg 0) =
          ∑ j, ε j • pointClass (m + 1) (push ℤ (b j) (m + 1) (w j)) (hpc j) (sg 0) := by
        unfold pointClass
        rw [show (singularComplex ℤ A).cycleClass edge hec =
            (singularComplex ℤ A).quotientMap (m + 1) (∑ j, ε j • zc j) from
          congrArg ((singularComplex ℤ A).quotientMap (m + 1)) (Subtype.ext hedge), map_sum,
          map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, map_zsmul]
        rfl
      rw [h1]
      refine Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h
      have h0 := pointClass_push_of_notMem (m + 1) (b j) (w j) (hpc j) (sg 0) (by
        rintro ⟨x, hx⟩
        exact hj (Sigma.mk.inj (hb.injective (a₁ := ⟨j, x⟩) (a₂ := ⟨i, χ 0⟩) hx)).1)
      exact (congrArg (ε j • ·) h0).trans (smul_zero _)
    refine exists_generator_halfSpace (W := TopCat.of W) g hg sg (fun u => (hg0 u).symm) hgA hsgi
      c edge hec hce (ε i * k) ((hε i).mul hk) ?_ _
    rw [hsmul, pointClass_push (m + 1) (b i) (hbinj i) (w i) (hwc i) (hpc i) (χ 0), hpt,
      map_zsmul, smul_smul]
    refine congrArg ((ε i * k) • ·) ?_
    exact relativeInducedMap_comp χ (b i) (mapsTo_compl_point χ hχ.injective 0)
      (mapsTo_compl_point (b i) (hbinj i) (χ 0)) (m + 1) (localStandardClass (m + 1))
  have hloc := hprop c hcx hcA hgen
  have hfree (i : ι) := exists_boundary_fundamentalFreeCycle m (M i) (w i) (hw i) (hfund i)
  choose bM hbM using hfree
  refine ⟨{ total := TopCat.of W
            hausdorff := inferInstanceAs (T2Space W)
            compact := inferInstanceAs (CompactSpace W)
            secondCountable := inferInstanceAs (SecondCountableTopology W)
            boundary := A
            charts := inferInstanceAs (ChartedSpace (Fin (m + 2) → ℝ) (↥(Aᶜ)))
            collar := collar
            boundaryIso := e
            cycle := ⟨hA, c, edge, hce, hloc⟩
            edgeChain := ∑ i, ε i • freeSimplicialMap (TopCat.toSSet.map
              (TopCat.ofHom (b i) : (M i).space ⟶ TopCat.of A)) (m + 1 + 1) (bM i)
            edge_fundamental := ?_
            map := TopCat.ofHom F
            map_boundary := hF }⟩
  have hbd (i : ι) : freeSimplicialMap (TopCat.toSSet.map
        (TopCat.ofHom (b i) : (M i).space ⟶ TopCat.of A)) (m + 1) (M i).fundamentalFreeCycle =
      oaiIntegralChainToRationalFree (TopCat.of A) (m + 1) (push ℤ (b i) (m + 1) (w i)) +
        freeSimplicialBoundary _ (m + 1) (freeSimplicialMap (TopCat.toSSet.map
          (TopCat.ofHom (b i) : (M i).space ⟶ TopCat.of A)) (m + 1 + 1) (bM i)) := by
    have h := oaiIntegralChainToRationalFree_map
      (TopCat.ofHom (b i) : (M i).space ⟶ TopCat.of A) (m + 1) (w i)
    change oaiIntegralChainToRationalFree (TopCat.of A) (m + 1) (push ℤ (b i) (m + 1) (w i)) =
      _ at h
    rw [h, freeSimplicialMap_boundary, hbM, map_sub, add_sub_cancel]
  change ∑ i, ε i • freeSimplicialMap (TopCat.toSSet.map
        (TopCat.ofHom (b i) : (M i).space ⟶ TopCat.of A)) (m + 1) (M i).fundamentalFreeCycle =
    oaiIntegralChainToRationalFree (TopCat.of A) (m + 1) edge +
      freeSimplicialBoundary _ (m + 1) (∑ i, ε i • freeSimplicialMap (TopCat.toSSet.map
        (TopCat.ofHom (b i) : (M i).space ⟶ TopCat.of A)) (m + 1 + 1) (bM i))
  simp only [hbd, smul_add, Finset.sum_add_distrib, edge, map_sum, map_zsmul]

theorem nonempty_topologicalFilling_of_halfSpaces {m : ℕ} {Y : TopCat.{0}} {W : Type}
    [TopologicalSpace W] [T2Space W] [CompactSpace W] [SecondCountableTopology W] (A : Set W)
    (collar : ManifoldCollar (TopCat.of W) A) [ChartedSpace (Fin (m + 2) → ℝ) (↥(Aᶜ))]
    {ι : Type} [Fintype ι] (M : ι → ClosedOrientedManifold.{0} (m + 1)) (ε : ι → ℤ)
    (hε : ∀ i, IsUnit (ε i)) (β : ∀ i, C((M i).space, W))
    (hβ : Injective fun x : Σ i, (M i).space => β x.1 x.2)
    (hβA : range (fun x : Σ i, (M i).space => β x.1 x.2) = A)
    (w : ∀ i, Chains ℤ (M i).space (m + 1)) (hw : ∀ i, boundary ℤ m (w i) = 0)
    (hfund : ∀ i, integralAbsoluteHomologyEquiv (M i).space (m + 1) (M i).fundamentalClass =
      (singularComplex ℤ (M i).space).cycleClass (w i)
        (((singularComplex ℤ (M i).space).mem_cycles_succ m (w i)).mpr (hw i)))
    (hsum : ∑ i, ε i • push ℤ (β i) (m + 1) (w i) ∈ LinearMap.range (boundary ℤ (m + 1)))
    (S : Set W) (hS : Aᶜ ⊆ closure S)
    (hhalf : ∀ y ∈ S, ∃ (i : ι) (χ : C(Fin (m + 1) → ℝ, (M i).space))
      (g : C(NNReal × (Fin (m + 1) → ℝ), W)), IsOpenEmbedding χ ∧ IsOpenEmbedding g ∧
        (∀ u, g (0, u) = β i (χ u)) ∧ (∀ t u, g (t, u) ∈ A → t = 0) ∧ g (1/4, 0) = y)
    (F : C(W, Y)) (f : ∀ i, (M i).space ⟶ Y) (hF : ∀ i x, F (β i x) = f i x) :
    Nonempty (TopologicalFilling (Y := Y) M ε f) := by
  have hA : IsClosed A := by
    have (i : ι) : CompactSpace (M i).space := (M i).compact
    rw [← hβA]
    exact (isCompact_range (continuous_sigma fun i => (β i).continuous)).isClosed
  exact nonempty_topologicalFilling_of_propagation A collar M ε hε β hβ hβA w hw hfund hsum S
    (fun c hc hcA h => exists_generator_of_dense (W := TopCat.of W) hA c hc hcA S hS h) hhalf F f hF

def manifoldCollarOfEmbedding {W E : Type} [TopologicalSpace W] [T2Space W] [TopologicalSpace E]
    [CompactSpace E] [T2Space E] (A : Set W) (K : C(E × I, W)) (hK : Injective K)
    (hA : range (fun e => K (e, 0)) = A) (ho : IsOpen (K '' {z | z.2 < 1})) :
    ManifoldCollar (TopCat.of W) A := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp
    (hA ▸ isCompact_range (K.continuous.comp (continuous_id.prodMk continuous_const)))
  let f : E → A := fun e => ⟨K (e, 0), hA ▸ mem_range_self e⟩
  have hf : Bijective f := by
    refine ⟨fun a b h => (Prod.ext_iff.mp (hK (congrArg Subtype.val h))).1, fun a => ?_⟩
    have ha : a.1 ∈ range fun e => K (e, 0) := hA.symm ▸ a.2
    obtain ⟨x, hx⟩ := ha
    exact ⟨x, Subtype.ext hx⟩
  let e₀ : E ≃ₜ A := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((K.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  have hKe : IsEmbedding K := (K.continuous.isClosedEmbedding hK).isEmbedding
  let chart : A × I ≃ₜ range K :=
    (e₀.symm.prodCongr (Homeomorph.refl I)).trans hKe.toHomeomorph
  refine
    { carrier := range K
      closed_carrier := (isCompact_range K.continuous).isClosed
      chart := chart
      zero_apply := fun a => congrArg Subtype.val (e₀.apply_symm_apply a)
      open_initial := ?_ }
  have h : (Subtype.val ∘ chart) '' {p : A × I | (p.2 : ℝ) < 1} = K '' {z | z.2 < 1} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(e₀.symm p.1, p.2), hp, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(e₀ z.1, z.2), hz, ?_⟩
      change K (e₀.symm (e₀ z.1), z.2) = K z
      rw [e₀.symm_apply_apply]
  change IsOpen ((Subtype.val ∘ chart) '' {p : A × I | (p.2 : ℝ) < 1})
  rw [h]
  exact ho

theorem nonempty_chartedSpace_of_isOpen {W H : Type*} [TopologicalSpace W] [TopologicalSpace H]
    (U : Set W) (hU : IsOpen U)
    (h : ∀ y ∈ U, ∃ φ : OpenPartialHomeomorph W H, y ∈ φ.source) : Nonempty (ChartedSpace H U) := by
  have key (y : U) : ∃ ψ : OpenPartialHomeomorph U H, y ∈ ψ.source := by
    obtain ⟨φ, hφ⟩ := h y.1 y.2
    let s : Opens W := ⟨U, hU⟩
    have hs : Nonempty s := ⟨⟨y.1, y.2⟩⟩
    refine ⟨φ.subtypeRestr hs, ?_⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hφ
  choose ψ hψ using key
  exact ⟨⟨range ψ, ψ, hψ, fun y => mem_range_self y⟩⟩

theorem exists_chart_of_isOpenEmbedding {W Z H : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    [TopologicalSpace H] (e : Z → W) (he : IsOpenEmbedding e) (φ : OpenPartialHomeomorph Z H)
    (z : Z) (hz : z ∈ φ.source) : ∃ ψ : OpenPartialHomeomorph W H, e z ∈ ψ.source := by
  have : Nonempty Z := ⟨z⟩
  refine ⟨(he.toOpenPartialHomeomorph e).symm.trans φ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.symm_source, he.toOpenPartialHomeomorph_target]
    exact mem_range_self z
  · change (he.toOpenPartialHomeomorph e).symm (e z) ∈ φ.source
    rw [he.toOpenPartialHomeomorph_left_inv]
    exact hz

end Novikov.CollarPinch
