module

public import Novikov.HomotopySphere.OddSurgery.Linking.Main
public import Novikov.HomotopySphere.OddSurgery.Primitive
public import Novikov.HomotopySphere.EvenSurgery.FundamentalChain

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval AddSubgroup
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.OddSurgery

open SmoothCobordism (closedModel cobordismModel CompactManifold SurgeryTube Surgery HandleSphere
  openUnitBall RelativeCobordism)
open WallSurgery.Normal (SurgeryTrace ProjectionBundle StableFraming)

universe u

lemma clutch_baseVector {k : ℕ} (a b : ℕ) :
    clutch a b (baseVector k).1 = (1 : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (k + 1))) := by
  have h : baseReflect k * baseReflect k = 1 := baseReflect_mul_self
  change alternating (baseReflect k) (baseReflect k) a b = 1
  unfold alternating
  rw [h, one_pow, one_pow, one_mul]

section Dual

variable {m : ℕ} {V : CompactManifold.{u} (manifoldModel (2 * (m + 2) + 1))}
  (T : SurgeryTube V (m + 2 + 1) (m + 2))

local notation "S" => HandleSphere (m + 2 + 1)
local notation "E" => EuclideanSpace ℝ (Fin (m + 2 + 1))

lemma exists_dual_sign {A : Set V} (hAU : ∀ ρ : ℝ, A ⊆ tubeOutside T ρ)
    (z : Chains ℤ V (2 * (m + 2) + 1)) (hz : IsFundamentalChain A (2 * (m + 2)) z)
    {w : Homology ℤ S (m + 2)} (hw : zmultiples w = ⊤)
    (cw : (singularComplex ℤ S).cycles (m + 2))
    (u₀ : S)
    (θ : Cochain ℤ V (m + 2 + 1)) (hθ : coboundary ℤ (m + 2 + 1) θ = 0)
    (hθfar : ∀ c ∈ supportedIn ℤ (tubeFar T) (m + 2 + 1), θ c = 0)
    (Δ : Chains ℤ (closedBall (0 : E) (1 / 2)) (m + 2 + 1))
    (hΔ : Chains.boundary ℤ (m + 2) Δ =
      push ℤ (⟨fun y : S => ⟨(1 / 2 : ℝ) • (y : E), mem_closedBall_zero_iff.2
        (norm_half_sphere y).le⟩, (continuous_subtype_val.const_smul (1 / 2 : ℝ)).subtype_mk _⟩ :
          C(S, closedBall (0 : E) (1 / 2))) (m + 2) cw.1)
    (hθΔ : θ (push ℤ (⟨fun v => T.toFun (u₀, v.1), (tubeMap T).continuous.comp
        (continuous_const.prodMk continuous_subtype_val)⟩ :
          C(closedBall (0 : E) (1 / 2), V)) (m + 2 + 1) Δ) = 1)
    (hc : capAt ℤ (m + 2) (m + 2 + 1) (2 * (m + 2) + 1) (by omega) θ z ∈
      (singularComplex ℤ V).cycles (m + 2)) :
    ∃ ε : ℤ, ε * ε = 1 ∧ (singularComplex ℤ V).cycleClass _ hc =
      ε • homologyHom (coreMap T) (m + 2) w := by
  obtain ⟨zT, hzT, hsharp⟩ := exists_tubeFundamentalChain (j := m + 1) T A hAU z hz
  obtain ⟨DT, hDT⟩ := exists_lefschetzDuality_relative ℤ
    (isCollaredManifold_tubeRim (k := m + 2)) hzT (m + 2) (m + 2 + 1) (by omega)
  let ι : C(ClosedTube (m + 2), V) := (tubeMap T).comp (tubeInclusion (m + 2))
  have hrim : MapsTo ι (tubeRim (m + 2)) (tubeFar T) := fun p hp => by
    refine mem_tubeFar T p.1 ?_
    have h : ‖p.2.1‖ = 1 / 2 := hp
    rw [h]
    norm_num
  let θT : compactCocycles ℤ (tubeRim (m + 2)) (m + 2 + 1) :=
    ⟨θ.comp (push ℤ ι (m + 2 + 1)), ⟨fun c hc => hθfar _ (push_mem_supportedIn ι hrim hc),
      univ, isCompact_univ, vanishes_compl_univ ℤ _⟩, LinearMap.ext fun d => by
        change θ (push ℤ ι (m + 2 + 1) (Chains.boundary ℤ (m + 2 + 1) d)) = 0
        rw [push_boundary]
        exact LinearMap.congr_fun hθ _⟩
  let a : C(S, ClosedTube (m + 2)) :=
    ⟨fun y => (y, ⟨0, mem_closedBall_self (by norm_num)⟩),
      continuous_id.prodMk continuous_const⟩
  let b : C(ClosedTube (m + 2), S) := ⟨Prod.fst, continuous_fst⟩
  have hab : (a.comp b).Homotopic (ContinuousMap.id _) := by
    have hmem (t : I) (q : ClosedTube (m + 2)) : (t : ℝ) • q.2.1 ∈
        closedBall (0 : E) (1 / 2) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (mem_closedBall_zero_iff.1 q.2.2)
    refine ⟨{ toFun := fun z => (z.2.1, ⟨(z.1 : ℝ) • z.2.2.1, hmem z.1 z.2⟩)
              continuous_toFun := ?_
              map_zero_left := fun q => ?_
              map_one_left := fun q => ?_ }⟩
    · refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _)
      exact (continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    · exact Prod.ext rfl (Subtype.ext (zero_smul ℝ _))
    · exact Prod.ext rfl (Subtype.ext (one_smul ℝ _))
  have hgen (y : Homology ℤ (ClosedTube (m + 2)) (m + 2)) :
      ∃ n : ℤ, y = n • homologyHom a (m + 2) w := by
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_generator m hw (homologyHom b (m + 2) y)
    refine ⟨n, ?_⟩
    rw [← map_zsmul (homologyHom a (m + 2)), ← hn, homologyHom_comp_apply,
      homologyHom_congr hab, homologyHom_id_apply]
  obtain ⟨n, hn⟩ := hgen (DT (compactClass ℤ θT))
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (DT.symm (homologyHom a (m + 2) w))
  have hφ' : compactClass ℤ φ = DT.symm (homologyHom a (m + 2) w) := hφ
  have hcls : compactClass ℤ θT = compactClass ℤ (n • φ) := by
    apply DT.injective
    rw [hn, map_zsmul (compactClass ℤ), map_zsmul DT, hφ', DT.apply_symm_apply]
  obtain ⟨ψ, hψ, e⟩ := (Submodule.Quotient.eq _).1 hcls
  change coboundary ℤ (m + 2) ψ = θT.1 - (n • φ).1 at e
  have hunit : n * n = 1 := by
    let s : C(closedBall (0 : E) (1 / 2), ClosedTube (m + 2)) :=
      ⟨fun v => (u₀, v), continuous_const.prodMk continuous_id⟩
    let ΔT := push ℤ s (m + 2 + 1) Δ
    have h0 : ψ (Chains.boundary ℤ (m + 2) ΔT) = 0 := by
      refine hψ.1 _ ?_
      simp only [ΔT]
      rw [← push_boundary, hΔ]
      exact push_mem_supportedIn s (A := {v | ‖v.1‖ = 1 / 2}) (fun _ h => h)
        (push_mem_supportedIn _ (A := univ) (fun y _ => norm_half_sphere y)
          (mem_supportedIn_univ cw.1))
    have h1 : θT.1 ΔT = 1 := by
      change θ (push ℤ ι (m + 2 + 1) (push ℤ s (m + 2 + 1) Δ)) = 1
      rw [push_comp]
      exact hθΔ
    have h2 := LinearMap.congr_fun e ΔT
    change ψ (Chains.boundary ℤ (m + 2) ΔT) = θT.1 ΔT - (n • φ).1 ΔT at h2
    have h3 : (n • φ).1 ΔT = n * φ.1 ΔT := by
      rw [Submodule.coe_smul_of_tower, LinearMap.smul_apply, smul_eq_mul]
    rw [h0, h1, h3, eq_comm, sub_eq_zero] at h2
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h2.symm) with h | h <;> rw [h] <;> norm_num
  refine ⟨n, hunit, ?_⟩
  obtain ⟨hcT, hDθ⟩ := hDT θT
  have cast (p : ℕ) {Y : Type} [TopologicalSpace Y] (d : Chains ℤ Y p) : intCast ℤ p d = d :=
    Finsupp.ext fun _ => rfl
  let cT := capAt ℤ (m + 2) (m + 2 + 1) (2 * (m + 2) + 1) (by omega) θT.1 zT
  have ecT : capAt ℤ (m + 2) (m + 2 + 1) (2 * (m + 2) + 1) (by omega) θT.1
      (intCast ℤ (2 * (m + 2) + 1) zT) = cT := by rw [cast]
  have hcT' : cT ∈ (singularComplex ℤ (ClosedTube (m + 2))).cycles (m + 2) := ecT ▸ hcT
  have htube : (singularComplex ℤ (ClosedTube (m + 2))).cycleClass cT hcT' =
      n • homologyHom a (m + 2) w := by
    rw [← hn, hDθ]
    congr 1
    exact ecT.symm
  have hpush := congrArg (homologyHom ι (m + 2)) htube
  rw [map_zsmul (homologyHom ι (m + 2)), homologyHom_comp_apply,
    show ι.comp a = coreMap T from rfl] at hpush
  obtain ⟨W', hW'⟩ := hsharp (1 / 4) (by norm_num)
  obtain ⟨β, hβ⟩ := EvenSurgery.exists_boundary_capAt_boundary (m + 2) (m + 2 + 1)
    (2 * (m + 2) + 1) (by omega) θ hθ W'
  obtain ⟨r, hr⟩ : ∃ r, r = push ℤ ι (2 * (m + 2) + 1) zT - z -
      Chains.boundary ℤ (2 * (m + 2) + 1) W' := ⟨_, rfl⟩
  have hr0 : capAt ℤ (m + 2) (m + 2 + 1) (2 * (m + 2) + 1) (by omega) θ r = 0 :=
    capAt_eq_zero_of_supportedIn _ θ hθfar r (hr ▸ hW')
  have hsum : push ℤ ι (m + 2) cT =
      capAt ℤ (m + 2) (m + 2 + 1) (2 * (m + 2) + 1) (by omega) θ z +
        Chains.boundary ℤ (m + 2) β := by
    have h1 := EvenSurgery.cap_push ι (m + 2) (m + 2 + 1) (2 * (m + 2) + 1) (by omega) θ zT
    change _ = push ℤ ι (m + 2) cT at h1
    have e1 : push ℤ ι (2 * (m + 2) + 1) zT =
        z + Chains.boundary ℤ (2 * (m + 2) + 1) W' + r := by
      rw [hr]
      abel
    rw [← h1, ← hβ, e1, map_add, map_add, hr0, add_zero]
  rw [← hpush]
  refine (((singularComplex ℤ V).cycleClass_eq_iff
    ((inducedMap ℤ ι).maps_cycles hcT') hc).2 ⟨β, ?_⟩).symm ▸ ?_
  · change Chains.boundary ℤ (m + 2) β = push ℤ ι (m + 2) cT - _
    rw [hsum, add_sub_cancel_left]
  · rfl

end Dual

section Orders

variable {m : ℕ} {V W : CompactManifold.{u} (manifoldModel (2 * (m + 2) + 1))}
  (T : SurgeryTube V (m + 2 + 1) (m + 2)) (a b : ℕ)
  (s : Surgery (twistTube T a b) W)

local notation "S" => HandleSphere (m + 2 + 1)
local notation "E" => EuclideanSpace ℝ (Fin (m + 2 + 1))

lemma tubeFar_subset_complement_twistTube :
    tubeFar T ⊆ ((twistTube T a b).complement : Set V) := by
  intro v hv hcore
  obtain ⟨p, hp⟩ := hcore
  refine hv ⟨(p, 0), ⟨mem_univ _, mem_closedBall_self (by norm_num)⟩, ?_⟩
  exact (twistTube_zero T a b p).symm.trans hp

def farOld : C(tubeFar T, W) :=
  ⟨fun v => s.old ⟨v.1, tubeFar_subset_complement_twistTube T a b v.2⟩,
    s.old_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (continuous_subtype_val.subtype_mk _)⟩

lemma isOpenEmbedding_farOld : IsOpenEmbedding (farOld T a b s) :=
  s.old_isSmoothOpenEmbedding.isOpenEmbedding.comp
    (IsOpenEmbedding.inclusion (tubeFar_subset_complement_twistTube T a b)
      ((isOpen_tubeOutside T (1 / 4)).preimage continuous_subtype_val))

lemma farOld_eq_new (v : tubeFar T) (x : openUnitBall (m + 2 + 1)) (y : S) (u : S)
    (hx0 : (x : E) ≠ 0) (hu : (x : E) = ‖(x : E)‖ • (u : E))
    (hv : (v : V) = T.toFun (u, clutch a b u.1 (‖(x : E)‖ • (y : E)))) :
    farOld T a b s v = s.new (x, y) :=
  (s.old_eq_new ⟨v.1, tubeFar_subset_complement_twistTube T a b v.2⟩ x y).2 ⟨hx0, u, hu, hv⟩

lemma halfSphere_mem_ball (u : S) : (1 / 2 : ℝ) • (u : E) ∈ ball (0 : E) 1 := by
  rw [mem_ball_zero_iff, norm_half_sphere]
  norm_num

lemma norm_half_sphere_ne_zero (u : S) : (1 / 2 : ℝ) • (u : E) ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_half_sphere]; norm_num)

lemma farOld_parallel (y : S) (hy : y = baseVector (m + 2)) (u : S) :
    farOld T a b s (farParallel T (clutchMap (k := m + 2) a b) u) =
      s.new (⟨(1 / 2 : ℝ) • (u : E), halfSphere_mem_ball u⟩, y) := by
  subst hy
  refine farOld_eq_new T a b s _ _ _ u (norm_half_sphere_ne_zero u) ?_ ?_
  · change (1 / 2 : ℝ) • (u : E) = ‖(1 / 2 : ℝ) • (u : E)‖ • (u : E)
    rw [norm_half_sphere]
  · change T.toFun (u, (1 / 2 : ℝ) • clutch a b u.1 (baseVector (m + 2)).1) =
      T.toFun (u, clutch a b u.1 (‖(1 / 2 : ℝ) • (u : E)‖ • (baseVector (m + 2)).1))
    rw [norm_half_sphere, map_smul]

lemma farOld_meridian (y : S) :
    farOld T a b s (farMeridian T (baseVector (m + 2)) y) =
      s.new (⟨(1 / 2 : ℝ) • (baseVector (m + 2)).1, halfSphere_mem_ball _⟩, y) := by
  refine farOld_eq_new T a b s _ _ _ (baseVector (m + 2)) (norm_half_sphere_ne_zero _) ?_ ?_
  · change (1 / 2 : ℝ) • (baseVector (m + 2)).1 =
      ‖(1 / 2 : ℝ) • (baseVector (m + 2)).1‖ • (baseVector (m + 2)).1
    rw [norm_half_sphere]
  · change T.toFun (baseVector (m + 2), (1 / 2 : ℝ) • (y : E)) =
      T.toFun (baseVector (m + 2), clutch a b (baseVector (m + 2)).1
        (‖(1 / 2 : ℝ) • (baseVector (m + 2)).1‖ • (y : E)))
    rw [norm_half_sphere, clutch_baseVector]
    rfl

lemma homologyHom_beltMap (g : Homology ℤ S (m + 2)) :
    homologyHom (beltMap s) (m + 2) g =
      homologyHom (farOld T a b s) (m + 2)
        (homologyHom (farMeridian T (baseVector (m + 2))) (m + 2) g) := by
  have hmem (t : I) : (t : ℝ) • (1 / 2 : ℝ) • (baseVector (m + 2)).1 ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt
      (mem_ball_zero_iff.1 (halfSphere_mem_ball _))
  have h : (beltMap s).Homotopic
      ((farOld T a b s).comp (farMeridian T (baseVector (m + 2)))) := by
    refine ⟨{ toFun := fun p => s.new (⟨_, hmem p.1⟩, p.2)
              continuous_toFun := ?_
              map_zero_left := fun y => ?_
              map_one_left := fun y => ?_ }⟩
    · refine s.new_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
        ((Continuous.subtype_mk ?_ _).prodMk continuous_snd)
      exact (continuous_subtype_val.comp continuous_fst).smul continuous_const
    · exact congrArg (fun q => s.new (q, y)) (Subtype.ext (zero_smul ℝ _))
    · change _ = farOld T a b s (farMeridian T (baseVector (m + 2)) y)
      rw [farOld_meridian]
      exact congrArg (fun q => s.new (q, y)) (Subtype.ext (one_smul ℝ _))
  rw [homologyHom_comp_apply]
  exact homologyHom_congr h (m + 2) g

lemma homologyHom_farOld_parallel (g : Homology ℤ S (m + 2)) :
    homologyHom (farOld T a b s) (m + 2)
      (homologyHom (farParallel T (clutchMap (k := m + 2) a b)) (m + 2) g) = 0 := by
  have hmem (t : I) (u : S) : (t : ℝ) • (1 / 2 : ℝ) • (u : E) ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt
      (mem_ball_zero_iff.1 (halfSphere_mem_ball _))
  let y := baseVector (m + 2)
  have h : (ContinuousMap.const S (s.new (⟨0, mem_ball_self one_pos⟩, y))).Homotopic
      ((farOld T a b s).comp (farParallel T (clutchMap (k := m + 2) a b))) := by
    refine ⟨{ toFun := fun p => s.new (⟨_, hmem p.1 p.2⟩, y)
              continuous_toFun := ?_
              map_zero_left := fun u => ?_
              map_one_left := fun u => ?_ }⟩
    · refine s.new_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
        ((Continuous.subtype_mk ?_ _).prodMk continuous_const)
      exact (continuous_subtype_val.comp continuous_fst).smul
        ((continuous_subtype_val.comp continuous_snd).const_smul (1 / 2 : ℝ))
    · exact congrArg (fun q => s.new (q, y)) (Subtype.ext (zero_smul ℝ _))
    · change _ = farOld T a b s (farParallel T (clutchMap (k := m + 2) a b) u)
      rw [farOld_parallel T a b s y rfl]
      exact congrArg (fun q => s.new (q, y)) (Subtype.ext (one_smul ℝ _))
  rw [homologyHom_comp_apply, ← homologyHom_congr h, homologyHom_const]

lemma exists_eq_zsmul_parallel_of_farOld_eq_zero {g : Homology ℤ S (m + 2)}
    (hg : zmultiples g = ⊤) (z : Homology ℤ (tubeFar T) (m + 2))
    (hz : homologyHom (farOld T a b s) (m + 2) z = 0) :
    ∃ q : ℤ, z = q • homologyHom (farParallel T (clutchMap (k := m + 2) a b)) (m + 2) g := by
  let N := openUnitBall (m + 2 + 1) × S
  let f : C(N, W) := ⟨s.new, s.new_isSmoothOpenEmbedding.isOpenEmbedding.continuous⟩
  have hf : IsOpenEmbedding f := s.new_isSmoothOpenEmbedding.isOpenEmbedding
  let U : Set W := range (farOld T a b s)
  have hU : IsOpen U := (isOpenEmbedding_farOld T a b s).isOpen_range
  have hcover : range f ∪ U = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases (show x ∈ range s.old ∪ range s.new from s.covers ▸ mem_univ x) with ⟨c, rfl⟩ | h
    · by_cases hc : c.1 ∈ tubeFar T
      · exact Or.inr ⟨⟨c.1, hc⟩, rfl⟩
      · obtain ⟨⟨u, v⟩, ⟨-, hv⟩, h⟩ := not_not.1 hc
        have hv' : ‖v‖ ≤ 1 / 4 := mem_closedBall_zero_iff.1 hv
        have hv0 : v ≠ 0 := by
          rintro rfl
          exact c.2 ⟨u, (twistTube_zero T a b u).trans h⟩
        have hw : clutch b a u.1 v ≠ 0 := fun h0 => hv0 (by
          have := congrArg (clutch a b u.1) h0
          rwa [clutch_clutch (norm_sphere u), map_zero] at this)
        have hnw : ‖clutch b a u.1 v‖ = ‖v‖ := norm_clutch b a (norm_sphere u) v
        let y : S := ⟨‖v‖⁻¹ • clutch b a u.1 v, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, hnw,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]⟩
        have hxn : ‖‖v‖ • (u : E)‖ = ‖v‖ := by rw [norm_smul, norm_norm, norm_sphere, mul_one]
        have hx : ‖v‖ • (u : E) ∈ ball (0 : E) 1 := by
          rw [mem_ball_zero_iff, hxn]
          linarith
        refine Or.inl ⟨(⟨‖v‖ • (u : E), hx⟩, y), ?_⟩
        refine ((s.old_eq_new c ⟨‖v‖ • (u : E), hx⟩ y).2 ⟨?_, u, ?_, ?_⟩).symm
        · exact norm_ne_zero_iff.1 (by rw [hxn]; exact norm_ne_zero_iff.2 hv0)
        · change ‖v‖ • (u : E) = ‖‖v‖ • (u : E)‖ • (u : E)
          rw [hxn]
        · change c.1 = T.toFun (u, clutch a b u.1 (‖‖v‖ • (u : E)‖ • ‖v‖⁻¹ • clutch b a u.1 v))
          rw [hxn, smul_inv_smul₀ (norm_ne_zero_iff.2 hv0), clutch_clutch (norm_sphere u)]
          exact h.symm
    · exact Or.inl h
  have hP (p : N) : p ∈ f ⁻¹' U ↔ 1 / 4 < ‖(p.1 : E)‖ := by
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨hx0, u, hu, h⟩ := (s.old_eq_new ⟨v.1, tubeFar_subset_complement_twistTube T a b v.2⟩
        p.1 p.2).1 hv
      have h1 : v.1 ∈ tubeFar T := v.2
      have h2 : v.1 = T.toFun (u, clutch a b u.1 (‖(p.1 : E)‖ • (p.2 : E))) := h
      have h3 : ‖clutch a b u.1 (‖(p.1 : E)‖ • (p.2 : E))‖ = ‖(p.1 : E)‖ := by
        rw [norm_clutch a b (norm_sphere u), norm_smul, norm_norm, norm_sphere, mul_one]
      refine lt_of_not_ge fun hle => h1 ?_
      exact ⟨(u, clutch a b u.1 (‖(p.1 : E)‖ • (p.2 : E))),
        ⟨mem_univ _, mem_closedBall_zero_iff.2 (h3.le.trans hle)⟩, h2.symm⟩
    · intro h
      have h0 : ‖(p.1 : E)‖ ≠ 0 := by linarith
      let u : S := ⟨‖(p.1 : E)‖⁻¹ • (p.1 : E), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]⟩
      have h3 : ‖clutch a b u.1 (‖(p.1 : E)‖ • (p.2 : E))‖ = ‖(p.1 : E)‖ := by
        rw [norm_clutch a b (norm_sphere u), norm_smul, norm_norm, norm_sphere, mul_one]
      have hv : T.toFun (u, clutch a b u.1 (‖(p.1 : E)‖ • (p.2 : E))) ∈ tubeFar T :=
        mem_tubeFar T u (h.trans_eq h3.symm)
      refine ⟨⟨_, hv⟩, farOld_eq_new T a b s ⟨_, hv⟩ p.1 p.2 u (norm_ne_zero_iff.1 h0) ?_ rfl⟩
      exact (smul_inv_smul₀ h0 _).symm
  let P : Set N := f ⁻¹' U
  have h0 (p : P) : ‖(p.1.1 : E)‖ ≠ 0 := by
    have := (hP p.1).1 p.2
    linarith
  have hr1 (p : P) : ‖(p.1.1 : E)‖⁻¹ • (p.1.1 : E) ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h0 p)]
  have hx : Continuous fun p : P => (p.1.1 : E) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hrc : Continuous fun p : P => ‖(p.1.1 : E)‖⁻¹ • (p.1.1 : E) := (hx.norm.inv₀ h0).smul hx
  let r : C(P, S × S) := ⟨fun p => (⟨_, hr1 p⟩, p.1.2),
    (hrc.subtype_mk hr1).prodMk (continuous_snd.comp continuous_subtype_val)⟩
  have hsc (q : S × S) : ((⟨(1 / 2 : ℝ) • (q.1 : E), halfSphere_mem_ball q.1⟩, q.2) : N) ∈ P :=
    (hP _).2 (quarter_lt_half_sphere q.1)
  let sc : C(S × S, P) := ⟨fun q => ⟨_, hsc q⟩, Continuous.subtype_mk
    ((Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).const_smul (1 / 2 : ℝ))
      _).prodMk continuous_snd) _⟩
  have hscr : (sc.comp r).Homotopic (ContinuousMap.id P) := by
    let c (t : I) (p : P) : ℝ := (1 - (t : ℝ)) * ((1 / 2) * ‖(p.1.1 : E)‖⁻¹) + t
    have hn (t : I) (p : P) : ‖c t p • (p.1.1 : E)‖ =
        (1 - (t : ℝ)) * (1 / 2) + t * ‖(p.1.1 : E)‖ := by
      have hc : 0 ≤ c t p := add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2)
        (mul_nonneg (by norm_num) (inv_nonneg.2 (norm_nonneg _)))) t.2.1
      rw [norm_smul, Real.norm_of_nonneg hc]
      simp only [c]
      rw [add_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ (h0 p), mul_one]
    have hlt (t : I) (p : P) : ‖c t p • (p.1.1 : E)‖ < 1 ∧ 1 / 4 < ‖c t p • (p.1.1 : E)‖ := by
      have h1 : ‖(p.1.1 : E)‖ < 1 := mem_ball_zero_iff.1 p.1.1.2
      have h2 := (hP p.1).1 p.2
      have ht0 := t.2.1
      have ht1 := t.2.2
      rw [hn]
      constructor <;> nlinarith
    have hmem (t : I) (p : P) :
        ((⟨c t p • (p.1.1 : E), mem_ball_zero_iff.2 (hlt t p).1⟩, p.1.2) : N) ∈ P :=
      (hP _).2 (hlt t p).2
    refine ⟨{ toFun := fun q => ⟨_, hmem q.1 q.2⟩
              continuous_toFun := ?_
              map_zero_left := fun p => ?_
              map_one_left := fun p => ?_ }⟩
    · have hx' : Continuous fun q : I × P => (q.2.1.1 : E) := hx.comp continuous_snd
      have hc : Continuous fun q : I × P => c q.1 q.2 := by
        have ht : Continuous fun q : I × P => (q.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        exact ((continuous_const.sub ht).mul (continuous_const.mul
          (hx'.norm.inv₀ fun q => h0 q.2))).add ht
      refine Continuous.subtype_mk ((Continuous.subtype_mk (hc.smul hx') _).prodMk ?_) _
      exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    · refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
      change c 0 p • (p.1.1 : E) = (1 / 2 : ℝ) • ‖(p.1.1 : E)‖⁻¹ • (p.1.1 : E)
      simp only [c, Set.Icc.coe_zero, sub_zero, one_mul, add_zero, smul_smul]
    · refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
      change c 1 p • (p.1.1 : E) = (p.1.1 : E)
      simp only [c, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_smul]
  let e : tubeFar T ≃ₜ U := (isOpenEmbedding_farOld T a b s).isEmbedding.toHomeomorph
  let eC : C(tubeFar T, U) := e
  have hinc : (Chains.inclusion U).comp eC = farOld T a b s := rfl
  have hez : homologyHom (Chains.inclusion U) (m + 2) (homologyHom eC (m + 2) z) = 0 := by
    rw [homologyHom_comp_apply, hinc, hz]
  obtain ⟨x, hx0, hxe⟩ := exists_eq_boundary_of_inclusion_eq_zero f hU hf hcover (m + 2) _ hez
  let y₀ := baseVector (m + 2)
  let prS : C(N, S) := ⟨Prod.snd, continuous_snd⟩
  have h2 : homologyHom (⟨Prod.snd, continuous_snd⟩ : C(S × S, S)) (m + 2)
      (homologyHom r (m + 2) x) = 0 := by
    rw [homologyHom_comp_apply,
      show (⟨Prod.snd, continuous_snd⟩ : C(S × S, S)).comp r = prS.comp (Chains.inclusion P) from
        rfl, ← homologyHom_comp_apply, hx0, map_zero]
  obtain ⟨q, hq⟩ := exists_eq_zsmul_of_generator m hg
    (homologyHom (prodFst S S) (m + 2) (homologyHom r (m + 2) x))
  have hxq : x = q • homologyHom (sc.comp (sphereFirst m y₀)) (m + 2) g := by
    have h := homology_sphere_prod_eq m y₀ (homologyHom r (m + 2) x)
    rw [h2, map_zero, add_zero, hq, map_zsmul (homologyHom (sphereFirst m y₀) (m + 2))] at h
    have h' := congrArg (homologyHom sc (m + 2)) h
    rwa [homologyHom_comp_apply sc r, homologyHom_congr hscr, homologyHom_id_apply,
      map_zsmul (homologyHom sc (m + 2)), homologyHom_comp_apply] at h'
  have hg' : (f.restrictPreimage U).comp (sc.comp (sphereFirst m y₀)) =
      eC.comp (farParallel T (clutchMap (k := m + 2) a b)) := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    exact (farOld_parallel T a b s y₀ rfl u).symm
  refine ⟨q, ?_⟩
  have hinj : Injective (homologyHom eC (m + 2)) :=
    injective_of_retraction eC (e.symm : C(U, tubeFar T)) (by
      rw [show (e.symm : C(U, tubeFar T)).comp eC = ContinuousMap.id _ from
        ContinuousMap.ext e.symm_apply_apply]) (m + 2)
  apply hinj
  rw [map_zsmul (homologyHom eC (m + 2)), ← hxe, hxq,
    map_zsmul (homologyHom (f.restrictPreimage U) (m + 2)), homologyHom_comp_apply, hg',
    homologyHom_comp_apply]

end Orders

lemma relation_smul {G : Type*} [AddCommGroup G] (l d q : ℤ) (p μ : G)
    (h : l • p = q • μ) : (l * d + q) • μ = l • (p + d • μ) := by
  rw [add_zsmul, zsmul_add, h, smul_smul, add_comm]

lemma relation_map {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (q r d : ℤ)
    (μ p : G) (hμ : f μ = 0) (h : q • μ = r • (p + d • μ)) : r • f p = 0 := by
  have := congrArg f h
  rw [map_zsmul, map_zsmul, map_add, map_zsmul, hμ, zsmul_zero, zsmul_zero, add_zero] at this
  exact this.symm

lemma relation_sub {G : Type*} [AddCommGroup G] (q c l r k : ℤ) (μ w : G) (hr : q • μ = r • w)
    (hk : r = l * k) (hrel : c • μ = l • w) : (q - c * k) • μ = 0 := by
  rw [sub_smul, hr, hk, mul_comm c, mul_smul k, hrel, smul_smul, mul_comm k, sub_self]

lemma relation_dvd {G H : Type*} [AddCommGroup G] [AddCommGroup H] (g : G →+ H) (c l k : ℤ)
    (μ w : G) (hrel : c • μ = l • w) (hw : g w = 0) : (c * k) • g μ = 0 := by
  rw [mul_comm, mul_smul, ← map_zsmul g c, hrel, map_zsmul, hw, zsmul_zero, zsmul_zero]

section Main

variable {m : ℕ}

local notation "S" => HandleSphere (m + 2 + 1)
local notation "E" => EuclideanSpace ℝ (Fin (m + 2 + 1))

theorem exists_linkingForm_surgery (hodd : Odd (m + 2))
    (M : OrientedHomotopySphere.{u} (2 * (m + 2))) (V : Filling (m + 2) M.toCompactManifold)
    (h : IsConnectedBelow (m + 2) V.total) [Finite V.homology] :
    ∃ L : V.homology →+ V.homology →+ AddCircle (1 : ℚ),
      (∀ x y, L x y = L y x) ∧ (∀ x, (∀ y, L x y = 0) → x = 0) ∧
      ∀ x : V.homology, ∃ l' : ℤ,
        L x x = ((l' / addOrderOf x : ℚ) : AddCircle (1 : ℚ)) ∧
        ∀ j : ℤ, Even j →
          ∃ (T : SurgeryTube V.total (m + 2 + 1) (m + 2))
            (W : CompactManifold.{u} (manifoldModel (2 * (m + 2) + 1))) (s : Surgery T W),
            IsParallelizable W ∧ coreClasses T = zmultiples x ∧
            (∃ y, beltClasses s = zmultiples y ∧
              addOrderOf y = (l' - addOrderOf x * j).natAbs) ∧
            ∃ (B : CompactManifold.{u} (closedModel (2 * (m + 2))))
              (c : RelativeCobordism V.total W B) (_ : SurgeryTrace T s c)
              (η : ProjectionBundle c.total) (n : ℕ), η.amb = 0 ∧ η.rank = 0 ∧
                Nonempty (StableFraming (cobordismModel (2 * (m + 2) + 1)) η n) := by
  have := h.1
  have hsphere : PathConnectedSpace M.space :=
    pathConnectedSpace_homotopySphere (by omega) M
  have : Nonempty M.toCompactManifold := inferInstanceAs (Nonempty M.space)
  have : SimplyConnectedSpace V.total :=
    EvenSurgery.simplyConnectedSpace_of_subsingleton_pi (h.2 1 one_pos (by omega))
  let β := V.boundary
  have hβ : Continuous β.toFun := β.isSmoothEmbedding.isEmbedding.continuous
  let A : Set V.total := range β.toFun
  have : PathConnectedSpace A := by
    have : PathConnectedSpace M.toCompactManifold := hsphere
    exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_range hβ)
  have hcol := isCollaredManifold_range_boundaryParametrization β
  obtain ⟨z, hz⟩ : ∃ z : Chains ℤ V.total (2 * (m + 2) + 1),
      IsFundamentalChain A (2 * (m + 2)) z :=
    EvenSurgery.exists_relativeFundamentalChain (n := 2 * m + 3) β
  have hlow (i : ℕ) (h0 : 0 < i) (hi : i < m + 1 + 1) : Subsingleton (Homology ℤ V.total i) := by
    obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
    exact EvenSurgery.subsingleton_homology_of_homotopyGroup (m + 2) h.2 p hi
  have hA (i : ℕ) (h0 : 0 < i) (hi : i < m + 1 + 2) : Subsingleton (Homology ℤ A i) := by
    have := EvenSurgery.subsingleton_homology_of_homotopySphere M (j := i) h0 (by omega)
    let e : M.space ≃ₜ A := β.isSmoothEmbedding.isEmbedding.toHomeomorph
    have hinj := injective_of_retraction (e.symm : C(A, M.space)) (e : C(M.space, A))
      (by
        rw [show (e : C(M.space, A)).comp (e.symm : C(A, M.space)) = ContinuousMap.id _ from
          ContinuousMap.ext e.apply_symm_apply]) i
    exact ⟨fun a b => hinj (Subsingleton.elim (α := Homology ℤ M.space i) _ _)⟩
  let eV := homologyEquiv V.total (m + 2)
  have : Finite (integralHomology (TopCat.of V.total) (m + 2)) :=
    inferInstanceAs (Finite V.homology)
  have : Finite (Homology ℤ V.total (m + 1 + 1)) := Finite.of_equiv _ eV.toEquiv
  obtain ⟨D, hD⟩ := exists_lefschetzDuality_relative ℤ hcol hz (m + 2) (m + 1 + 2) (by omega)
  have cast (p : ℕ) (d : Chains ℤ V.total p) : intCast ℤ p d = d := Finsupp.ext fun _ => rfl
  have hD' (φ : compactCocycles ℤ A (m + 1 + 2)) :
      ∃ hc : capAt ℤ (m + 1 + 1) (m + 1 + 2) (2 * (m + 2) + 1) (by omega) φ.1 z ∈
          (singularComplex ℤ V.total).cycles (m + 1 + 1),
        D (compactClass ℤ φ) = (singularComplex ℤ V.total).cycleClass _ hc := by
    obtain ⟨hc, e⟩ := hD φ
    have ec : capAt ℤ (m + 2) (m + 1 + 2) (2 * (m + 2) + 1) (by omega) φ.1
        (intCast ℤ (2 * (m + 2) + 1) z) =
        capAt ℤ (m + 2) (m + 1 + 2) (2 * (m + 2) + 1) (by omega) φ.1 z := by rw [cast]
    exact ⟨ec ▸ hc, e.trans (by congr 1)⟩
  obtain ⟨L0, hsymm, hnd, hlink⟩ := exists_linkingForm_of_duality (X := V.total) A (m + 1)
    (2 * (m + 2)) (by omega) hodd hlow hA z hz.boundary_mem D hD'
  let L : V.homology →+ V.homology →+ AddCircle (1 : ℚ) :=
    (L0.compl₂ eV.toAddEquiv.toAddMonoidHom).comp eV.toAddEquiv.toAddMonoidHom
  have hL (x y : V.homology) : L x y = L0 (eV x) (eV y) := rfl
  refine ⟨L, fun x y => hsymm _ _, fun x hx => ?_, fun x => ?_⟩
  · refine eV.map_eq_zero_iff.1 (hnd _ fun y => ?_)
    have := hx (eV.symm y)
    rwa [hL, eV.apply_symm_apply] at this
  obtain ⟨T, g, hg, hcore, hs⟩ :=
    exists_framedSurgery_of_homologyClass (by omega) M V h x
  change homologyHom (coreMap T) (m + 2) g = eV x at hcore
  obtain ⟨cg, hcg, hcgg⟩ := (singularComplex ℤ S).exists_representative (m + 2) g
  let u₀ := baseVector (m + 2)
  obtain ⟨θ, Δ, hθ, hθfar, -, hΔ, hθΔ⟩ := exists_fibre_cochain T hg ⟨cg, hcg⟩ hcgg u₀
  have hAfar : A ⊆ tubeFar T := subset_tubeOutside_range T β _
  let θc : compactCocycles ℤ A (m + 1 + 2) :=
    ⟨θ, ⟨fun c hc => hθfar c (supportedComplex_mono hAfar _ hc), univ, isCompact_univ,
      vanishes_compl_univ ℤ _⟩, hθ⟩
  let discT : C(closedBall (0 : E) (1 / 2), V.total) :=
    ⟨fun v => T.toFun (u₀, v.1), (tubeMap T).continuous.comp
      (continuous_const.prodMk continuous_subtype_val)⟩
  let halfB : C(S, closedBall (0 : E) (1 / 2)) :=
    ⟨fun y => ⟨(1 / 2 : ℝ) • (y : E), mem_closedBall_zero_iff.2 (norm_half_sphere y).le⟩,
      (continuous_subtype_val.const_smul (1 / 2 : ℝ)).subtype_mk _⟩
  let μm : C(S, tubeFar T) := farMeridian T u₀
  let μp : C(S, tubeFar T) := farParallel T (ContinuousMap.const S u₀)
  let inc := Chains.inclusion (tubeFar T)
  let mμ : Chains ℤ (tubeFar T) (m + 2) := push ℤ μm (m + 2) cg
  let mp : Chains ℤ (tubeFar T) (m + 2) := push ℤ μp (m + 2) cg
  have hmμ : mμ ∈ (singularComplex ℤ (tubeFar T)).cycles (m + 2) :=
    (inducedMap ℤ μm).maps_cycles hcg
  have hmp : mp ∈ (singularComplex ℤ (tubeFar T)).cycles (m + 2) :=
    (inducedMap ℤ μp).maps_cycles hcg
  let μ : Homology ℤ (tubeFar T) (m + 2) := homologyHom μm (m + 2) g
  let p : Homology ℤ (tubeFar T) (m + 2) := homologyHom μp (m + 2) g
  have hμc : (singularComplex ℤ (tubeFar T)).cycleClass mμ hmμ = μ := by
    change _ = homologyHom μm (m + 2) g
    rw [← hcgg]
    rfl
  have hpc : (singularComplex ℤ (tubeFar T)).cycleClass mp hmp = p := by
    change _ = homologyHom μp (m + 2) g
    rw [← hcgg]
    rfl
  have hipx : homologyHom inc (m + 2) p = eV x :=
    (inclusion_farParallel T u₀ g).trans hcore
  have hiμ : homologyHom inc (m + 2) μ = 0 := inclusion_farMeridian T u₀ g
  let Δ' : Chains ℤ V.total (m + 2 + 1) := push ℤ discT (m + 2 + 1) Δ
  have hΔ' : Chains.boundary ℤ (m + 2) Δ' = push ℤ inc (m + 2) mμ := by
    have key (w : Chains ℤ S (m + 2)) :
        push ℤ discT (m + 2) (push ℤ halfB (m + 2) w) = push ℤ inc (m + 2) (push ℤ μm (m + 2) w) := by
      simp only [push_comp]
      rfl
    change Chains.boundary ℤ (m + 2) (push ℤ discT (m + 2 + 1) Δ) = _
    rw [← push_boundary, hΔ]
    exact key cg
  have hθinc (e : Chains ℤ (tubeFar T) (m + 2 + 1)) : θ (push ℤ inc (m + 2 + 1) e) = 0 :=
    hθfar _ (push_inclusion_mem ℤ (tubeFar T) e)
  have hDθ0 : ∃ N : ℕ, N ≠ 0 ∧ N • D (compactClass ℤ θc) = 0 :=
    ⟨_, (Nat.card_pos (α := Homology ℤ V.total (m + 1 + 1))).ne', card_nsmul_eq_zero'⟩
  have hθcyc (ζ : Chains ℤ V.total (m + 2 + 1)) (hζ : Chains.boundary ℤ (m + 2) ζ = 0) :
      θ ζ = 0 := by
    obtain ⟨N, hN, hND⟩ := hDθ0
    have h0 : compactClass ℤ ((N : ℤ) • θc) = 0 := by
      apply D.injective
      rw [map_zsmul (compactClass ℤ), map_zsmul D, map_zero, natCast_zsmul]
      exact hND
    obtain ⟨ψ, -, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
    change coboundary ℤ (m + 2) ψ = (N : ℤ) • θ at e
    have h1 := LinearMap.congr_fun e ζ
    change ψ (Chains.boundary ℤ (m + 2) ζ) = (N : ℤ) • θ ζ at h1
    rw [hζ, map_zero, smul_eq_mul, eq_comm, mul_eq_zero] at h1
    exact h1.resolve_left (Int.natCast_ne_zero.2 hN)
  have hμinf (q : ℤ) (hq : q • μ = 0) : q = 0 := by
    have h0 := (cycleClass_zsmul (singularComplex ℤ (tubeFar T)) (m + 2) q mμ _ hmμ
      (((singularComplex ℤ (tubeFar T)).cycles (m + 2)).smul_mem q hmμ) rfl).trans
      (show q • (singularComplex ℤ (tubeFar T)).cycleClass mμ hmμ = 0 by rw [hμc, hq])
    obtain ⟨e, he⟩ := ((singularComplex ℤ (tubeFar T)).cycleClass_eq_zero_iff _).1 h0
    change Chains.boundary ℤ (m + 2) e = q • mμ at he
    change Chains ℤ (tubeFar T) (m + 2 + 1) at e
    have h1 := hθcyc (q • Δ' - push ℤ inc (m + 2 + 1) e) (by
      rw [map_sub, map_zsmul, hΔ', ← push_boundary, he, map_zsmul, sub_self])
    have h2 : θ Δ' = 1 := hθΔ
    rwa [map_sub, map_zsmul, h2, hθinc, sub_zero, smul_eq_mul, mul_one] at h1
  have hl : 0 < addOrderOf x := addOrderOf_pos x
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℤ, (addOrderOf x : ℤ) • p = q₀ • μ := by
    refine exists_eq_zsmul_farMeridian T u₀ hg _ ?_
    rw [map_zsmul (homologyHom inc (m + 2)), hipx, natCast_zsmul, ← map_nsmul eV,
      addOrderOf_nsmul_eq_zero, map_zero]
  have hLθ : L0 (D (compactClass ℤ θc)) (eV x) =
      ((q₀ : ℚ) / addOrderOf x : ℚ) := by
    have h0 : (singularComplex ℤ (tubeFar T)).cycleClass
        ((addOrderOf x : ℤ) • mp - q₀ • mμ)
        (sub_mem (((singularComplex ℤ (tubeFar T)).cycles (m + 2)).smul_mem _ hmp)
          (((singularComplex ℤ (tubeFar T)).cycles (m + 2)).smul_mem _ hmμ)) = 0 := by
      have e1 := cycleClass_zsmul (singularComplex ℤ (tubeFar T)) (m + 2) (addOrderOf x : ℤ) mp _
        hmp (((singularComplex ℤ (tubeFar T)).cycles (m + 2)).smul_mem _ hmp) rfl
      have e2 := cycleClass_zsmul (singularComplex ℤ (tubeFar T)) (m + 2) q₀ mμ _
        hmμ (((singularComplex ℤ (tubeFar T)).cycles (m + 2)).smul_mem _ hmμ) rfl
      rw [hpc] at e1
      rw [hμc, ← hq₀, ← e1] at e2
      exact (((singularComplex ℤ (tubeFar T)).cycleClass_eq_zero_iff _).2
        (((singularComplex ℤ (tubeFar T)).cycleClass_eq_iff _ _).1 e2.symm))
    obtain ⟨e, he⟩ := ((singularComplex ℤ (tubeFar T)).cycleClass_eq_zero_iff _).1 h0
    change Chains.boundary ℤ (m + 2) e = (addOrderOf x : ℤ) • mp - q₀ • mμ at he
    change Chains ℤ (tubeFar T) (m + 2 + 1) at e
    let η : Chains ℤ V.total (m + 2) := push ℤ inc (m + 2) mp
    have hη : η ∈ (singularComplex ℤ V.total).cycles (m + 1 + 1) :=
      (inducedMap ℤ inc).maps_cycles hmp
    have hηx : (singularComplex ℤ V.total).cycleClass η hη = eV x := by
      rw [← hipx, ← hpc]
      rfl
    have hc : Chains.boundary ℤ (m + 2) (push ℤ inc (m + 2 + 1) e + q₀ • Δ') =
        addOrderOf x • η := by
      rw [map_add, map_zsmul, hΔ', ← push_boundary, he, map_sub, map_zsmul, map_zsmul,
        sub_add_cancel, natCast_zsmul]
    have h1 := hlink θc (addOrderOf x) (push ℤ inc (m + 2 + 1) e + q₀ • Δ') ⟨η, hη⟩ hl.ne' hc
    have h2 : θ (push ℤ inc (m + 2 + 1) e + q₀ • Δ') = q₀ := by
      have h3 : θ Δ' = 1 := hθΔ
      rw [map_add, map_zsmul, h3, hθinc, zero_add, smul_eq_mul, mul_one]
    rw [hηx] at h1
    exact h1.trans (by rw [show θc.1 = θ from rfl, h2])
  obtain ⟨ε, hε, hDθ⟩ : ∃ ε : ℤ, ε * ε = 1 ∧ D (compactClass ℤ θc) = ε • eV x := by
    obtain ⟨hc, e⟩ := hD' θc
    obtain ⟨ε, hε, h1⟩ := exists_dual_sign T (subset_tubeOutside_range T β) z hz hg ⟨cg, hcg⟩ u₀ θ
      hθ hθfar Δ hΔ hθΔ hc
    exact ⟨ε, hε, e.trans (h1.trans (by rw [hcore]))⟩
  have hLxx : L x x = (((ε * q₀ : ℤ) : ℚ) / addOrderOf x : ℚ) := by
    have h1 : ε • L x x = (((q₀ : ℚ) / addOrderOf x : ℚ) : AddCircle (1 : ℚ)) := by
      rw [← hLθ, hDθ, map_zsmul L0, hL]
      rfl
    have h2 := congrArg (ε • ·) h1
    simp only [smul_smul, hε, one_smul] at h2
    rw [h2, ← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_mul, mul_div_assoc]
  refine ⟨ε * q₀, hLxx, fun j hj => ?_⟩
  obtain ⟨t, rfl⟩ := hj
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, (a = 0 ∨ b = 0) ∧ (a : ℤ) - b = -ε * t := by
    refine ⟨(-ε * t).toNat, (-(-ε * t)).toNat, by omega, by omega⟩
  obtain ⟨hab0, hab⟩ := hab
  obtain ⟨W, s, hpar, B, c, τ, η, n, ha, hr, hG⟩ := hs a b
  have hcoremap : coreMap (twistTube T a b) = coreMap T :=
    ContinuousMap.ext fun z => twistTube_zero T a b z
  have hcoreC : coreClasses (twistTube T a b) = zmultiples x := by
    have hr : (homologyHom (coreMap T) (m + 2)).toAddMonoidHom.range =
        (zmultiples x).map eV.toAddEquiv.toAddMonoidHom := by
      rw [AddMonoidHom.map_zmultiples, AddMonoidHom.range_eq_map, ← hg,
        AddMonoidHom.map_zmultiples]
      exact congrArg zmultiples hcore
    change sphereClasses (m + 2) (coreMap (twistTube T a b)) = _
    rw [hcoremap]
    exact AddSubgroup.map_injective eV.injective ((sphereClasses_map (coreMap T)).trans hr)
  let eW := homologyEquiv W (m + 2)
  let y : integralHomology (TopCat.of W) (m + 2) := eW.symm (homologyHom (beltMap s) (m + 2) g)
  have hbelt : beltClasses s = zmultiples y := by
    have hr : (homologyHom (beltMap s) (m + 2)).toAddMonoidHom.range =
        (zmultiples y).map eW.toAddEquiv.toAddMonoidHom := by
      rw [AddMonoidHom.map_zmultiples, AddMonoidHom.range_eq_map, ← hg,
        AddMonoidHom.map_zmultiples]
      exact congrArg zmultiples (eW.apply_symm_apply _).symm
    exact AddSubgroup.map_injective eW.injective ((sphereClasses_map (beltMap s)).trans hr)
  have hpar' : homologyHom (farParallel T (clutchMap (k := m + 2) a b)) (m + 2) g =
      p + (2 * ((a : ℤ) - b)) • μ :=
    homology_farParallel T u₀ _ g _ (homologyHom_clutchMap m hodd g a b hab0)
  let d : ℤ := 2 * ((a : ℤ) - b)
  have hker (w : Homology ℤ (tubeFar T) (m + 2))
      (hw : homologyHom (farOld T a b s) (m + 2) w = 0) : ∃ r : ℤ, w = r • (p + d • μ) := by
    obtain ⟨r, hr⟩ := exists_eq_zsmul_parallel_of_farOld_eq_zero T a b s hg w hw
    exact ⟨r, hr.trans (by rw [hpar'])⟩
  have hzero : homologyHom (farOld T a b s) (m + 2) (p + d • μ) = 0 := by
    rw [← hpar']
    exact homologyHom_farOld_parallel T a b s g
  have horder (q : ℤ) : q • homologyHom (farOld T a b s) (m + 2) μ = 0 ↔
      (addOrderOf x * d + q₀) ∣ q := by
    have hrel : (addOrderOf x * d + q₀) • μ = (addOrderOf x : ℤ) • (p + d • μ) :=
      relation_smul _ d q₀ p μ hq₀
    constructor
    · intro hq
      obtain ⟨r, hr⟩ := hker (q • μ) (by rw [map_zsmul (homologyHom (farOld T a b s) (m + 2)), hq])
      have h1 : r • eV x = 0 := by
        rw [← hipx]
        exact relation_map (homologyHom inc (m + 2)).toAddMonoidHom q r d μ p hiμ hr
      obtain ⟨k, hk⟩ : (addOrderOf x : ℤ) ∣ r := by
        refine addOrderOf_dvd_iff_zsmul_eq_zero.2 (eV.injective ?_)
        rw [map_zsmul eV, h1, map_zero]
      exact ⟨k, sub_eq_zero.1 (hμinf _ (relation_sub q _ (addOrderOf x) r k μ _ hr hk hrel))⟩
    · rintro ⟨k, rfl⟩
      exact relation_dvd (homologyHom (farOld T a b s) (m + 2)).toAddMonoidHom _ (addOrderOf x) k
        μ _ hrel hzero
  have hordery : addOrderOf y = (ε * q₀ - addOrderOf x * (t + t)).natAbs := by
    have h1 : addOrderOf y = addOrderOf (homologyHom (farOld T a b s) (m + 2) μ) := by
      rw [← homologyHom_beltMap]
      exact addOrderOf_injective eW.symm.toAddEquiv.toAddMonoidHom eW.symm.injective _
    have h2 : (addOrderOf x * d + q₀).natAbs = (ε * q₀ - addOrderOf x * (t + t)).natAbs := by
      have h3 : ε * q₀ - addOrderOf x * (t + t) = ε * (addOrderOf x * d + q₀) := by
        have h4 : ε * d = -(t + t) := by
          simp only [d]
          rw [hab]
          linear_combination (-2 * t) * hε
        linear_combination (-(addOrderOf x : ℤ)) * h4
      rw [h3, Int.natAbs_mul,
        show ε.natAbs = 1 from by
          rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hε) with h | h <;> rw [h] <;> rfl,
        one_mul]
    rw [h1, ← h2]
    refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero ?_) ?_
    · rw [← natCast_zsmul]
      exact (horder _).2 (Int.dvd_natAbs.2 dvd_rfl)
    · have h3 := (horder _).1 ((natCast_zsmul _ _).trans
        (addOrderOf_nsmul_eq_zero (homologyHom (farOld T a b s) (m + 2) μ)))
      exact Int.natAbs_dvd_natAbs.2 h3 |>.trans (by rw [Int.natAbs_natCast])
  exact ⟨twistTube T a b, W, s, hpar, hcoreC, ⟨y, hbelt, hordery⟩, B, c, τ, η, n, ha, hr, hG⟩

end Main

end Novikov.HomotopySphere.OddSurgery
