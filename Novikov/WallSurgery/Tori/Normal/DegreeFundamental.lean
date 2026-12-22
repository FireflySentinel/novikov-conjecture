module

public import Novikov.WallSurgery.Tori.Normal.DegreeFar

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Set Function Metric Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped unitInterval Manifold

section Torus

variable (n K : ℕ)

theorem mapsTo_infty_point (p : Torus n × Fibre K) :
    MapsTo (ContinuousMap.id (OnePoint (Torus n × Fibre K))) {OnePoint.infty}
      {(p : OnePoint (Torus n × Fibre K))}ᶜ := fun _ hx h =>
  OnePoint.coe_ne_infty p (h.symm.trans hx)

def resAt (p : Torus n × Fibre K) (N : ℕ) :
    Relative.Homology ℤ ({OnePoint.infty} : Set (OnePoint (Torus n × Fibre K))) N →ₗ[ℤ]
      Relative.Homology ℤ ({(p : OnePoint (Torus n × Fibre K))}ᶜ) N :=
  relMap (ContinuousMap.id _) (mapsTo_infty_point n K p) N

theorem exists_generator (p : Torus n × Fibre K) :
    ∃ (ε : Relative.Homology ℤ ({(p : OnePoint (Torus n × Fibre K))}ᶜ) (K + n) ≃ₗ[ℤ] ℤ)
      (z : Relative.Homology ℤ ({OnePoint.infty} : Set (OnePoint (Torus n × Fibre K))) (K + n)),
      ε (resAt n K p (K + n) z) = 1 := by
  let := productCharted n K
  have hR : 0 < ‖p.2‖ + 1 := by positivity
  set F := farTorus n K (‖p.2‖ + 1) with hF
  have hp : p ∈ F := ⟨mem_univ _, mem_closedBall_zero_iff.2 (by linarith)⟩
  obtain ⟨a, ha, -⟩ := existsUnique_orientedFundamentalClass (K + n)
    (M := Torus n × Fibre K) (productCharted_positivelyOriented n K) F (isCompact_farTorus n K _)
  set b := relativeEquivChains (TopCat.of (Torus n × Fibre K)) Fᶜ (K + n) a with hb
  have hFp : MapsTo (ContinuousMap.id (Torus n × Fibre K)) Fᶜ {p}ᶜ :=
    fun q hq (h : q = p) => hq (h ▸ hp)
  have hloc : relMap (ContinuousMap.id (Torus n × Fibre K)) hFp (K + n) b =
      relativeEquivChains (TopCat.of (Torus n × Fibre K)) {p}ᶜ (K + n)
        (orientedLocalClass (K + n) p) := by
    rw [← ha p hp]
    exact relativeEquivChains_toPoint (K + n) F p hp a
  let ε₀ := (relativeEquivChains (TopCat.of (Torus n × Fibre K)) {p}ᶜ (K + n)).symm.trans
    (chartCoordinate (K + n) (chartAt (Fin (K + n) → ℝ) p) p (mem_chart_source _ p))
  have hε₀ : ε₀ (relMap (ContinuousMap.id (Torus n × Fibre K)) hFp (K + n) b) = 1 := by
    rw [hloc]
    change chartCoordinate (K + n) (chartAt (Fin (K + n) → ℝ) p) p (mem_chart_source _ p)
      ((relativeEquivChains (TopCat.of (Torus n × Fibre K)) {p}ᶜ (K + n)).symm
        (relativeEquivChains (TopCat.of (Torus n × Fibre K)) {p}ᶜ (K + n)
          (orientedLocalClass (K + n) p))) = 1
    rw [LinearEquiv.symm_apply_apply]
    exact chartCoordinate_class (K + n) _ p _
  obtain ⟨z, hz⟩ := (bijective_res_far n K hR (K + n)).2
    (relMap (coeTorus n K) (mapsTo_coe_far n K _) (K + n) b)
  refine ⟨(LinearEquiv.ofBijective _ (bijective_coe_point n K p (K + n))).symm.trans ε₀, z, ?_⟩
  have hV : MapsTo (ContinuousMap.id (OnePoint (Torus n × Fibre K))) (coeTorus n K '' F)ᶜ
      {(p : OnePoint (Torus n × Fibre K))}ᶜ :=
    fun x hx (h : x = p) => hx ⟨p, hp, h.symm⟩
  have h : resAt n K p (K + n) z =
      relMap (coeTorus n K) (mapsTo_coe_point n K p) (K + n)
        (relMap (ContinuousMap.id (Torus n × Fibre K)) hFp (K + n) b) := by
    have h₁ : resAt n K p (K + n) z = relMap (ContinuousMap.id _) hV (K + n)
        (relMap (ContinuousMap.id _) (mapsTo_infty_far n K _) (K + n) z) :=
      (relMap_id_id _ hV (mapsTo_infty_point n K p) _ _).symm
    rw [h₁, hz, relMap_comp, relMap_comp]
    exact relMap_congr (ContinuousMap.ext fun _ => rfl) _ _ _ _
  rw [h, LinearEquiv.trans_apply]
  exact (congrArg ε₀ ((LinearEquiv.ofBijective _
    (bijective_coe_point n K p (K + n))).symm_apply_apply _)).trans hε₀

theorem injective_resAt (p₀ : Torus n × Fibre K) : Injective (resAt n K p₀ (K + n)) := by
  let := productCharted n K
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  set S := {p : Torus n × Fibre K | resAt n K p (K + n) a = 0} with hS
  have key (p : Torus n × Fibre K) : ∃ U : Set (Torus n × Fibre K), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, (q ∈ S ↔ p ∈ S) := by
    set x₀ := (splitHomeo K n).symm (0, (toFibre K).symm p.2) with hx₀
    have hp : nearChart n K p.1 x₀ = p := nearChart_split n K p.1 p.2
    set C := closedBall x₀ 1 with hC
    refine ⟨nearChart n K p.1 '' ball x₀ 1, (isOpenEmbedding_nearChart n K p.1).isOpenMap _
      isOpen_ball, ⟨x₀, mem_ball_self one_pos, hp⟩, ?_⟩
    have hinf : MapsTo (ContinuousMap.id (OnePoint (Torus n × Fibre K))) {OnePoint.infty}
        (nearPoint n K p.1 '' C)ᶜ := by
      rintro _ rfl ⟨x, -, hx⟩
      exact OnePoint.coe_ne_infty _ hx
    have iff (x) (hx : x ∈ C) : nearChart n K p.1 x ∈ S ↔
        relMap (ContinuousMap.id _) hinf (K + n) a = 0 := by
      have h : MapsTo (ContinuousMap.id (OnePoint (Torus n × Fibre K)))
          (nearPoint n K p.1 '' C)ᶜ {nearPoint n K p.1 x}ᶜ :=
        fun z hz (e : z = nearPoint n K p.1 x) => hz ⟨x, hx, e.symm⟩
      have e : resAt n K (nearChart n K p.1 x) (K + n) a =
          relMap (ContinuousMap.id _) h (K + n) (relMap (ContinuousMap.id _) hinf (K + n) a) :=
        (relMap_id_id hinf h (mapsTo_infty_point n K (nearChart n K p.1 x)) _ _).symm
      change resAt n K (nearChart n K p.1 x) (K + n) a = 0 ↔ _
      rw [e]
      exact map_eq_zero_iff _ (bijective_res_near n K p.1 C (isCompact_closedBall _ _)
        (convex_closedBall _ _) x hx h (K + n)).1
    rintro _ ⟨x, hx, rfl⟩
    have h₀ := iff x₀ (mem_closedBall_self zero_le_one)
    rw [hp] at h₀
    exact (iff x (ball_subset_closedBall hx)).trans h₀.symm
  have hSu : S = univ := by
    refine IsClopen.eq_univ ⟨isOpen_compl_iff.1 ?_, ?_⟩ ⟨p₀, ha⟩
    · refine isOpen_iff_forall_mem_open.2 fun p hp => ?_
      obtain ⟨U, hU, hpU, h⟩ := key p
      exact ⟨U, fun q hq => fun hqS => hp ((h q hq).1 hqS), hU, hpU⟩
    · refine isOpen_iff_forall_mem_open.2 fun p hp => ?_
      obtain ⟨U, hU, hpU, h⟩ := key p
      exact ⟨U, fun q hq => (h q hq).2 hp, hU, hpU⟩
  set F := farTorus n K 1 with hF
  obtain ⟨b, hb⟩ := (bijective_coe_far n K 1 (K + n)).2
    (relMap (ContinuousMap.id _) (mapsTo_infty_far n K 1) (K + n) a)
  have hloc (x : Torus n × Fibre K) (hx : x ∈ F)
      (h : MapsTo (ContinuousMap.id (Torus n × Fibre K)) Fᶜ {x}ᶜ) :
      relMap (ContinuousMap.id (Torus n × Fibre K)) h (K + n) b = 0 := by
    refine (bijective_coe_point n K x (K + n)).1 ?_
    have hV : MapsTo (ContinuousMap.id (OnePoint (Torus n × Fibre K))) (coeTorus n K '' F)ᶜ
        {(x : OnePoint (Torus n × Fibre K))}ᶜ :=
      fun z hz (e : z = x) => hz ⟨x, hx, e.symm⟩
    have e : relMap (coeTorus n K) (mapsTo_coe_point n K x) (K + n)
          (relMap (ContinuousMap.id (Torus n × Fibre K)) h (K + n) b) =
        relMap (ContinuousMap.id _) hV (K + n)
          (relMap (coeTorus n K) (mapsTo_coe_far n K 1) (K + n) b) := by
      rw [relMap_comp, relMap_comp]
      exact relMap_congr (ContinuousMap.ext fun _ => rfl) _ _ _ _
    have hx' : resAt n K x (K + n) a = 0 := by
      change x ∈ S
      rw [hSu]
      exact mem_univ _
    rw [map_zero, e, hb, relMap_id_id _ hV (mapsTo_infty_point n K x)]
    exact hx'
  have hc : (relativeEquivChains (TopCat.of (Torus n × Fibre K)) Fᶜ (K + n)).symm b = 0 := by
    refine ManifoldCompactSupport.Cycles.realManifold_compactSupport_point_ext (K + n) F
      (isCompact_farTorus n K 1) fun x hx => ?_
    refine (relativeEquivChains (TopCat.of (Torus n × Fibre K)) {x}ᶜ (K + n)).injective ?_
    rw [← relativeEquivChains_toPoint (K + n) F x hx, ← relativeEquivChains_toPoint (K + n) F x hx,
      LinearEquiv.apply_symm_apply, map_zero, map_zero]
    exact hloc x hx _
  have hb0 : b = 0 := (LinearEquiv.map_eq_zero_iff _).1 hc
  rw [hb0, map_zero] at hb
  exact (map_eq_zero_iff _ (bijective_res_far n K one_pos (K + n)).1).1 hb.symm

theorem bijective_resAt (p : Torus n × Fibre K) : Bijective (resAt n K p (K + n)) := by
  refine ⟨injective_resAt n K p, fun w => ?_⟩
  obtain ⟨ε, z, hz⟩ := exists_generator n K p
  refine ⟨ε w • z, ε.injective ?_⟩
  rw [map_zsmul, map_zsmul, hz, smul_eq_mul, mul_one]

end Torus

end Novikov.WallSurgery.Tori
