module

public import Novikov.WallSurgery.Odd.LagrangianEvenDefs
public import Novikov.WallSurgery.Odd.RelativeHurewicz
public import Novikov.WallSurgery.Odd.RepresentingTubes
public import Novikov.HomotopySphere.OddSurgery.Parity.Boundary
public import Novikov.HomotopySphere.EvenSurgery.SelfIntersection
public import Novikov.HomotopySphere.EvenSurgery.SphereEmbedding
public import Novikov.WallSurgery.Odd.LagrangianEvenSphereSmooth
public import Novikov.WallSurgery.Odd.LagrangianEvenSphereDual
public import Novikov.WallSurgery.Odd.LagrangianEvenSphereFrame

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)
open Novikov.HomotopySphere.EvenSurgery
open Novikov.SmoothCobordism

universe u v

variable {π : Type} [Group π] {k : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M] {Y : Type v} [TopologicalSpace Y] [T2Space Y]
  [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {U : UniversalCover π Y} {φ : C(M, Y)} {ξ : ProjectionBundle Y} {ι : Type} [Finite ι]
  {g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), M)}

omit [Finite ι] in
theorem exists_even_dual (hk : 2 ≤ k) (hodd : Odd k) (T : HandleTrace.{u} φ ξ g)
    (hT : IsConnectedMap (k + 1) T.map) (z : Homology ℤ (Cover U T.map) (k + 1))
    (hz : (inducedMap ℤ (Cover.map U T.map)).homologyMap (k + 1) z = 0) :
    ∃ (μ : FundamentalFamily (coverBoundary U (2 * k + 1) T.map) (2 * k + 1))
      (ψ : compactCocycles ℤ (coverBoundary U (2 * k + 1) T.map) (k + 1))
      (c : (singularComplex ℤ (Cover U T.map)).cycles (k + 1)),
      (singularComplex ℤ (Cover U T.map)).cycleClass c.1 c.2 = z ∧ IsDualClass μ ψ z ∧
        Even (ψ.1 c.1) := by
  have hbc : IsClosed ((cobordismModel (2 * k + 1)).boundary T.total.carrier) :=
    Novikov.HomotopySphere.OddSurgery.Parity.isClosed_boundary_cobordism (m := 2 * k) T.total
  have hWc : IsCollaredManifold (2 * k + 1)
      ((cobordismModel (2 * k + 1)).boundary T.total.carrier) :=
    Novikov.HomotopySphere.OddSurgery.Parity.isCollaredManifold_boundary_cobordism (m := 2 * k)
      T.total
  set A : Set (Cover U T.map) := coverBoundary U (2 * k + 1) T.map with hAd
  have hA : IsClosed A := isClosed_coverBoundary U T.map hbc
  have hq := Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base U T.map
  have : T2Space (Cover U T.map) := t2Space_of_isQuotientCoveringMap hq
  have : SimplyConnectedSpace (Cover U T.map) :=
    simplyConnectedSpace_cover_of_isConnectedMap U T.map (by omega) hT
  have : SecondCountableTopology (Cover U T.map) :=
    secondCountableTopology_of_isCoveringMap hq.isCoveringMap hq.surjective
  have hcol : IsCollaredManifold (2 * k + 1) A :=
    isCollaredManifold_coverBoundary U T.map hWc hbc
  obtain ⟨⟨C⟩, -⟩ := hcol.exists_collar
  let := coverChartedSpace (n := 2 * k + 1) U T.map hbc
  have := isManifold_coverInterior (n := 2 * k + 1) U T.map hbc
  have : SimplyConnectedSpace (CoverInterior (n := 2 * k + 1) U T.map) :=
    (C.interiorHomotopyEquiv.symm.simplyConnectedSpace :)
  have : SecondCountableTopology (CoverInterior (n := 2 * k + 1) U T.map) := inferInstance
  have : Small.{0} Y := small_of_finite_cwComplex Y
  have : Small.{0} T.total.carrier := by
    obtain ⟨e, he⟩ := TopologicalSpace.exists_isInducing_l_infty T.total.carrier
    exact small_of_injective he.injective
  obtain ⟨α, hα⟩ := exists_sphereDatum_of_homologyMap_eq_zero U T.map (j := k) (by omega) hT z hz
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 2 := ⟨k - 2, by omega⟩
  let f₀ : C(HandleSphere (q + 4), CoverInterior (n := 2 * (q + 2) + 1) U T.map) :=
    ⟨fun s => ⟨C.pushIn (α.sphere s), C.pushIn_notMem _⟩,
      (C.pushIn.continuous.comp α.sphere.continuous).subtype_mk _⟩
  have hdim : Module.finrank ℝ (Fin (2 * (q + 2) + 1 + 1) → ℝ) = 2 * (q + 3) := by
    rw [Module.finrank_fin_fun]
    omega
  obtain ⟨f, hf₀, hfs, hfi, hfd⟩ := exists_embedding_homotopic (q := q) hdim f₀
  let j : C(CoverInterior (n := 2 * (q + 2) + 1) U T.map, Cover U T.map) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hjf : (j.comp f).Homotopic α.sphere := by
    refine ((ContinuousMap.Homotopic.refl j).comp hf₀).symm.trans (ContinuousMap.Homotopic.symm ?_)
    exact ⟨{ toFun := fun p => C.pushHomotopy (p.1, α.sphere p.2)
             continuous_toFun := C.pushHomotopy.continuous.comp
               (continuous_fst.prodMk (α.sphere.continuous.comp continuous_snd))
             map_zero_left := fun s => C.pushHomotopy_zero _
             map_one_left := fun _ => rfl }⟩
  have hs : Nonempty (HandleSphere (q + 4)) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have : Nonempty (CoverInterior (n := 2 * (q + 2) + 1) U T.map) := hs.map f
  obtain ⟨Am⟩ := SmoothCobordism.Whitney.nonempty_ambient (Fin (2 * (q + 2) + 1 + 1) → ℝ)
    (CoverInterior (n := 2 * (q + 2) + 1) U T.map)
  obtain ⟨hbs, hbb⟩ := contMDiff_coverInterior_base (n := 2 * (q + 2) + 1) U T.map hbc
  let ρ : C(HandleSphere (q + 4), Y) :=
    (U.proj.comp (Cover.map U T.map)).comp (j.comp f)
  have hnull : (Cover.map U T.map).comp α.sphere |>.Nullhomotopic := by
    refine ⟨α.disc ⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩
    have hb (p : unitInterval × HandleSphere (q + 4)) :
        (1 - (p.1 : ℝ)) • p.2.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (q + 4))) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 p.2.2, mul_one,
        Real.norm_of_nonneg (by linarith [p.1.2.2])]
      linarith [p.1.2.1]
    exact ⟨{ toFun := fun p => α.disc ⟨(1 - (p.1 : ℝ)) • p.2.1, hb p⟩
             continuous_toFun := α.disc.continuous.comp
               (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
                 (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
             map_zero_left := fun s => by
               refine Eq.trans (congrArg α.disc (Subtype.ext ?_)) (α.disc_sphere s)
               change (1 - (0 : ℝ)) • s.1 = s.1
               rw [sub_zero, one_smul]
             map_one_left := fun s => by
               refine congrArg α.disc (Subtype.ext ?_)
               change (1 - (1 : ℝ)) • s.1 = 0
               rw [sub_self, zero_smul] }⟩
  have hρ : ρ.Nullhomotopic := by
    obtain ⟨y, hy⟩ := hnull
    have h1 : ρ.Homotopic ((U.proj.comp (Cover.map U T.map)).comp α.sphere) :=
      (ContinuousMap.Homotopic.refl _).comp hjf
    have h2 := (ContinuousMap.Homotopic.refl U.proj).comp hy
    exact ⟨U.proj y, h1.trans h2⟩
  obtain ⟨r, hr⟩ := hasFrame_prod_of_stableFraming Am ξ T.map T.framing
    (fun v : CoverInterior (n := 2 * (q + 2) + 1) U T.map => Cover.base U T.map v.1) hbs hbb f ρ
    (fun s => (f s).1.2.symm) hρ
  obtain ⟨μ⟩ := nonempty_fundamentalFamily_of_collar C (2 * (q + 2) + 1)
  let Ω : TopologicalSpace.Opens (Cover U T.map) := ⟨Aᶜ, hA.isOpen_compl⟩
  have hΩ : Disjoint (Ω : Set (Cover U T.map)) A := disjoint_compl_left
  obtain ⟨μV, hμV⟩ := exists_fundamentalFamily_restrict_relative μ Ω hΩ
  have hdeg : q + 2 + 1 + (q + 2 + 1) = 2 * (q + 2) + 1 + 1 := by omega
  obtain ⟨DV, hDV⟩ := exists_relativeDuality ℤ
    (isCollaredManifold_empty_of_charted (n := 2 * (q + 2) + 1)
      (X := CoverInterior (n := 2 * (q + 2) + 1) U T.map)) μV (q + 2 + 1) (q + 2 + 1) hdeg
  set σ : Homology ℤ (HandleSphere (q + 4)) (q + 2 + 1) :=
    Novikov.WallSurgery.Even.sphereClass (q + 2 + 1) with hσ
  obtain ⟨φV, hφV⟩ : ∃ φV : compactCocycles ℤ
      (∅ : Set (CoverInterior (n := 2 * (q + 2) + 1) U T.map)) (q + 2 + 1),
      compactClass ℤ φV = DV.symm (Homology.map ℤ f (q + 2 + 1) σ) :=
    Submodule.Quotient.mk_surjective _ _
  have hDφ : DV (compactClass ℤ φV) = Homology.map ℤ f (q + 2 + 1) σ := by
    rw [hφV, DV.apply_symm_apply]
  obtain ⟨K, hK, hφK⟩ := φV.2.1.2
  obtain ⟨hc, hcD⟩ := hDV φV K hK hφK
  obtain ⟨w, hw, hwσ⟩ := (singularComplex ℤ (CoverInterior (n := 2 * (q + 2) + 1) U T.map)).exists_representative
    (q + 2 + 1) (Homology.map ℤ f (q + 2 + 1) σ)
  change Chains ℤ (CoverInterior (n := 2 * (q + 2) + 1) U T.map) (q + 2 + 1) at w
  have heven : Even (φV.1 w) :=
    even_selfIntersection_of_stablyFramed (m := q + 2 + 1) (n := 2 * (q + 2) + 1) (r := r)
      (by omega) hodd.add_one hdeg f hfi hfs hfd Am hr μV φV K hK hφK σ hc
      (hcD.symm.trans hDφ) ⟨w, hw⟩ hwσ
  have hjo : IsOpenEmbedding j := hA.isOpen_compl.isOpenEmbedding_subtypeVal
  have hB : Disjoint (range j) A := by
    rw [disjoint_left]
    rintro _ ⟨v, rfl⟩ h
    exact v.2 h
  obtain ⟨Φ, χ, hC, hΦK, hχK, hdiff, hclass⟩ := exists_extension_dual_relative
    (p := q + 2 + 1) (k := q + 2) hdeg hjo μV μ hB hμV φV K hK hφK hc
  have hjσ : Homology.map ℤ j (q + 2 + 1) (Homology.map ℤ f (q + 2 + 1) σ) = z := by
    rw [← LinearMap.comp_apply, ← Homology.map_comp, Homology.map_eq_of_homotopic ℤ hjf]
    exact hα
  have hcls : (singularComplex ℤ (Cover U T.map)).cycleClass _ hC = z := by
    rw [hclass, ← hcD, hDφ, hjσ]
  obtain ⟨D, hD⟩ := exists_relativeDuality ℤ hcol μ (q + 2 + 1) (q + 2 + 1) hdeg
  obtain ⟨ψ, hψ⟩ : ∃ ψ : compactCocycles ℤ A (q + 2 + 1), compactClass ℤ ψ = D.symm z :=
    Submodule.Quotient.mk_surjective _ _
  have hDψ : D (compactClass ℤ ψ) = z := by rw [hψ, D.apply_symm_apply]
  have hdual : IsDualClass μ ψ z := fun K' hK' hψK => by
    obtain ⟨hc', e⟩ := hD ψ K' hK' hψK
    exact ⟨hc', e.symm.trans hDψ⟩
  have hΦψ : compactClass ℤ Φ = compactClass ℤ ψ := by
    refine D.injective ?_
    obtain ⟨c1, e1⟩ := hD Φ (j '' K) (hK.image j.continuous) hΦK
    rw [e1, hDψ]
    exact hcls
  have hcyc : push ℤ j (q + 2 + 1) w ∈ (singularComplex ℤ (Cover U T.map)).cycles (q + 2 + 1) :=
    (inducedMap ℤ j).maps_cycles hw
  have hw0 : Chains.boundary ℤ (q + 2) w = 0 :=
    ((singularComplex ℤ (CoverInterior (n := 2 * (q + 2) + 1) U T.map)).mem_cycles_succ
      (q + 2) _).1 hw
  have hψw : ψ.1 (push ℤ j (q + 2 + 1) w) = φV.1 w := by
    have h1 : Φ.1 (push ℤ j (q + 2 + 1) w) = ψ.1 (push ℤ j (q + 2 + 1) w) := by
      have h := (Submodule.Quotient.eq _).1 hΦψ
      change Φ.1 - ψ.1 ∈ compactCoboundaries ℤ A (q + 2 + 1) at h
      obtain ⟨θ, -, hθ⟩ := h
      have h0 := LinearMap.congr_fun hθ (push ℤ j (q + 2 + 1) w)
      change θ (Chains.boundary ℤ (q + 2) (push ℤ j (q + 2 + 1) w)) =
        Φ.1 (push ℤ j (q + 2 + 1) w) - ψ.1 (push ℤ j (q + 2 + 1) w) at h0
      rw [← push_boundary, hw0, map_zero, map_zero, eq_comm, sub_eq_zero] at h0
      exact h0
    have h2 := LinearMap.congr_fun hdiff w
    change Φ.1 (push ℤ j (q + 2 + 1) w) - φV.1 w = χ (Chains.boundary ℤ (q + 2) w) at h2
    rw [hw0, map_zero, sub_eq_zero] at h2
    rw [← h1, h2]
  refine ⟨μ, ψ, ⟨push ℤ j (q + 2 + 1) w, hcyc⟩, ?_, hdual, ?_⟩
  · refine ((inducedMap ℤ j).homologyMap_cycleClass hw).symm.trans ?_
    exact (congrArg (Homology.map ℤ j (q + 2 + 1)) hwσ).trans hjσ
  · change Even (ψ.1 (push ℤ j (q + 2 + 1) w))
    rw [hψw]
    exact heven

end Novikov.WallSurgery.Odd
