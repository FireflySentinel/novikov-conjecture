module

public import Novikov.WallSurgery.Tori.Normal.NovikovSlice

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology Matrix
open Novikov.PontryaginDef
open scoped Manifold ContDiff Topology

namespace Novikov.WallSurgery.Tori

theorem mfderiv_torus_eq_fderiv {n : ℕ} {ψ : (Fin n → ℝ) → Torus n} {z : Fin n → ℝ}
    (hψ : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ψ z) (a : Fin n → ℝ)
    (ha : ψ z ∈ (torusBaseChart a).source) (v : Fin n → ℝ) :
    (show Fin n → ℝ from mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ψ z v) =
      fderiv ℝ (fun w => torusBaseChart a (ψ w)) z v := by
  have e : (show (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) from
      mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ψ z) =
      fderiv ℝ (fun w => torusBaseChart (torusBase (ψ z)) (ψ w)) z := by
    refine hψ.mfderiv.trans ?_
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  set b := torusBase (ψ z) with hb
  have mb : ψ z ∈ (torusBaseChart b).source := mem_torusBaseChart_source (ψ z)
  have hz : torusBaseChart a (ψ z) ∈ ((torusBaseChart a).symm.trans (torusBaseChart b)).source := by
    refine ⟨(torusBaseChart a).map_source ha, ?_⟩
    change (torusBaseChart a).symm (torusBaseChart a (ψ z)) ∈ (torusBaseChart b).source
    rw [(torusBaseChart a).left_inv ha]
    exact mb
  obtain ⟨t, ht⟩ := torusTransition_eventually a b hz
  have cont : ContinuousAt (fun w => torusBaseChart a (ψ w)) z :=
    ((torusBaseChart a).continuousAt ha).comp hψ.continuousAt
  have ev : (fun w => torusBaseChart b (ψ w)) =ᶠ[𝓝 z]
      fun w => torusBaseChart a (ψ w) + t := by
    filter_upwards [cont.eventually ht, hψ.continuousAt.eventually_mem
      ((torusBaseChart a).open_source.mem_nhds ha)] with w hw hs
    refine Eq.trans ?_ hw
    change torusBaseChart b (ψ w) =
      torusBaseChart b ((torusBaseChart a).symm (torusBaseChart a (ψ w)))
    rw [(torusBaseChart a).left_inv hs]
  refine (DFunLike.congr_fun e v).trans ?_
  rw [ev.fderiv_eq, fderiv_add_const]

theorem continuousOn_torusTangent {n : ℕ} {φ : OpenPartialHomeomorph (Torus n) (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ (Torus n)) (v : Fin n → ℝ) :
    ContinuousOn (fun x => (show Fin n → ℝ from
      mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ.symm (φ x) v)) φ.source := by
  intro x₀ hx₀
  set a := torusBase x₀ with ha
  have ma : x₀ ∈ (torusBaseChart a).source := mem_torusBaseChart_source x₀
  have hs : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ φ.symm φ.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hφ
  set U := φ.target ∩ φ.symm ⁻¹' (torusBaseChart a).source with hU
  have Uo : IsOpen U :=
    φ.symm.continuousOn.isOpen_inter_preimage φ.open_target (torusBaseChart a).open_source
  have smooth : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (torusBaseChart a)
      (torusBaseChart a).source := contMDiffOn_chart (H := Fin n → ℝ) (x := x₀)
  have g : ContDiffOn ℝ ∞ (fun w => torusBaseChart a (φ.symm w)) U :=
    contMDiffOn_iff_contDiffOn.1 (smooth.comp (hs.mono inter_subset_left) fun w hw => hw.2)
  have d : ContinuousOn (fun w => fderiv ℝ (fun w => torusBaseChart a (φ.symm w)) w v) U :=
    (g.continuousOn_fderiv_of_isOpen Uo (by simp)).clm_apply continuousOn_const
  have mem : φ x₀ ∈ U := ⟨φ.map_source hx₀, by
    change φ.symm (φ x₀) ∈ (torusBaseChart a).source
    rwa [φ.left_inv hx₀]⟩
  have c := (d.continuousAt (Uo.mem_nhds mem)).comp (φ.continuousAt hx₀)
  refine (c.congr ?_).continuousWithinAt
  filter_upwards [φ.open_source.mem_nhds hx₀,
    (φ.continuousAt hx₀).eventually_mem (Uo.mem_nhds mem)] with x hx hxU
  have md : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ.symm (φ x) :=
    (hs.contMDiffAt (φ.open_target.mem_nhds hxU.1)).mdifferentiableAt (by simp)
  exact (mfderiv_torus_eq_fderiv md a hxU.2 v).symm

theorem isSmoothRationalPontryagin_torusManifold (n j : ℕ)
    (c : LinearStableCochain (4*(j+1))) (hc : IsLinearStableCocycle c)
    (hn : LinearNormalizedPontryagin j c) :
    IsSmoothRationalPontryagin (torusManifold n) j 0 := by
  refine ⟨c, hc, hn, ?_⟩
  have hP (Y : Type) [TopologicalSpace Y] :
      IsProjField (n+0) (fun _ : Y => (1 : Matrix (Fin (n+0)) (Fin (n+0)) ℝ)) :=
    ⟨continuous_const, fun _ => transpose_one, fun _ => Matrix.one_mul 1,
      fun _ => by rw [trace_one, Fintype.card_fin]⟩
  have ha : IsFrameClass (X := Torus n) (d := n+0)
      (fun _ => (1 : Matrix (Fin (n+0)) (Fin (n+0)) ℝ)) c 0 := by
    obtain ⟨b, hb⟩ := exists_isFrameClass (c := c) (hP (Torus 0))
    have hb0 : b = 0 := eq_zero_of_dim_lt (torusManifold 0) (by omega) b
    have h := hb.comp (ContinuousMap.const (Torus n) (fun _ => 0 : Torus 0))
    rwa [hb0, map_zero] at h
  let D : (x : Torus n) → ((Fin n → ℝ) × (Fin 0 → ℝ)) →L[ℝ] (Fin (n+0) → ℝ) :=
    fun _ => ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin 0 → ℝ)
  have hi : ∀ x, Injective (D x) := fun _ u v e => Prod.ext e (Subsingleton.elim _ _)
  refine isSmoothTangentPullback_of_isFrameClass (d := n) (r := 0) (j := 4*j+3)
    (torusManifold n) (isSmoothAtlas_torusManifold n) D ?_ hi
    (fun _ => 1) (hP (Torus n)) (fun _ _ => Matrix.one_mulVec _) hc ha
  intro φ hφ v _
  exact continuousOn_torusTangent hφ v

theorem hirzebruch_top (X : TopCat.{0}) (j : ℕ)
    (p : ∀ i : Fin (j+1), rationalCohomology X (4*(i.val+1)))
    (low : ∀ i : Fin (j+1), i.val < j → p i = 0) :
    hirzebruchClassFromPontryagin X (j+1) (j+1) p =
      (hirzebruchLPolynomial (j+1) (j+1)).coeff (Finsupp.single (Fin.last j) 1) •
        p (Fin.last j) := by
  refine LinearMap.ext fun z => ?_
  unfold hirzebruchClassFromPontryagin
  rw [characteristicClassOfPolynomial_eval,
    Finset.sum_eq_single (Finsupp.single (Fin.last j) 1)]
  · have value : (∏ k, evenClass X (p k) ^ (Finsupp.single (Fin.last j) 1) k) =
        evenClass X (p (Fin.last j)) := by
      rw [Finset.prod_eq_single (Fin.last j)]
      · rw [Finsupp.single_eq_same, pow_one]
      · intro k _ hk
        rw [Finsupp.single_eq_of_ne hk, pow_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [value, ← apply_eq_evenEvaluation X (n := 2 * (j + 1)) (by omega)]
    rfl
  · intro d hd ne
    rcases hirzebruchLPolynomial_support_linear_or_lower (j + 1) (Fin.last j) d hd with h | lower
    · exact absurd h ne
    have nz : d ≠ 0 := by
      rintro rfl
      have w := hirzebruchLPolynomial_weightedHomogeneous (j + 1) (j + 1)
        (MvPolynomial.mem_support_iff.mp hd)
      rw [map_zero] at w
      omega
    obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr nz
    have : (∏ k, evenClass X (p k) ^ d k) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      have zeroClass : evenClass X (0 : rationalCohomology X (4 * (k.val + 1))) = 0 := by
        rw [evenClass_of X (n := 2 * (k.val + 1)) (by omega)]
        have cast0 : ∀ (a b : ℕ) (h : a = b), (h ▸ (0 : rationalCohomology X a)) =
            (0 : rationalCohomology X b) := by
          rintro a _ rfl
          rfl
        rw [cast0]
        exact map_zero _
      rw [low k (lower k hk), zeroClass, zero_pow (Finsupp.mem_support_iff.mp hk)]
    rw [this, map_zero, mul_zero]
  · intro h
    rw [MvPolynomial.notMem_support_iff.mp h, zero_mul]

theorem eq_zero_of_tangentPullback_torus {n : ℕ} (M : ClosedOrientedManifold.{0} n)
    (hM : PontryaginDef.IsSmoothAtlas M)
    (h : ContinuousMap.HomotopyEquiv M.space (torusManifold n).space)
    (ho : OrientationPreserving (torusManifold n) M h)
    (α : ∀ j : ℕ, rationalCohomology (TopCat.of (Torus n)) (4*(j+1)))
    (c : ∀ j : ℕ, LinearStableCochain (4*(j+1))) (hc : ∀ j, IsLinearStableCocycle (c j))
    (hn : ∀ j, LinearNormalizedPontryagin j (c j))
    (hT : ∀ j, IsSmoothTangentPullback M (4*(j+1)-1) (c j)
      (rationalCohomologyMap (TopCat.ofHom h.toFun) (4*(j+1)) (α j))) :
    ∀ j, α j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hdim : n < 4*(j+1)
  · exact eq_zero_of_dim_lt (torusManifold n) hdim (α j)
  let H (i : ℕ) := rationalCohomologyEquivOfHomotopy (X := M.space)
    (Y := (torusManifold n).space) h i
  let p (i : Fin (j+1)) : rationalCohomology M.space (4*(i.val+1)) :=
    H (4*(i.val+1)) (α i.val)
  have hp (i : Fin (j+1)) : IsSmoothRationalPontryagin M i.val (p i) :=
    ⟨c i.val, hc i.val, hn i.val, hT i.val⟩
  have low (i : Fin (j+1)) (hi : i.val < j) : p i = 0 := by
    change H (4*(i.val+1)) (α i.val) = 0
    rw [ih i.val hi]
    exact map_zero _
  have LM : IsSmoothHirzebruchLClass M (j+1)
      (hirzebruchClassFromPontryagin M.space (j+1) (j+1) p) := ⟨p, hp, rfl⟩
  have LT : IsSmoothHirzebruchLClass (torusManifold n) (j+1) 0 :=
    ⟨fun _ => 0, fun i => isSmoothRationalPontryagin_torusManifold n i.val (c i.val) (hc i.val)
      (hn i.val), (hirzebruch_zero _ _ _).symm⟩
  have top : p (Fin.last j) = 0 := by
    have hdeg : n - 4*(j+1) + 4*(j+1) = n := by omega
    have pair (w : rationalCohomology M.space (n - 4*(j+1))) :
        rationalCupProduct M.space (n - 4*(j+1)) (4*(j+1)) n hdeg w (p (Fin.last j))
          M.rationalFundamentalClass = 0 := by
      let f : (torusManifold n).space ⟶ classifyingSpace (FreeAbelian n) :=
        TopCat.ofHom (torusClassifying n)
      let r : classifyingSpace (FreeAbelian n) ⟶ (torusManifold n).space :=
        TopCat.ofHom (classifyingRetraction n)
      let v : rationalCohomology (torusManifold n).space (n - 4*(j+1)) :=
        (H (n - 4*(j+1))).symm w
      let x := rationalCohomologyMap r (n - 4*(j+1)) v
      have fx : rationalCohomologyMap f (n - 4*(j+1)) x = v := by
        refine (rationalCohomologyMap_map f r _ v).trans ?_
        refine Eq.trans ?_ (cohomologyMap_id _ _ v)
        exact HomotopySphere.rationalCohomologyMap_homotopic (classifyingRetraction_comp_homotopic n) _ v
      have pull : rationalCohomologyMap (TopCat.ofHom h.toFun ≫ f) (n - 4*(j+1)) x = w := by
        rw [cohomologyMap_comp, fx]
        exact (H (n - 4*(j+1))).apply_symm_apply w
      have key := (smoothNovikov (FreeAbelian n) n (torusManifold n) M
        (isSmoothAtlas_torusManifold n) hM h ho f (j+1) (by omega) x).2.2 _ _ LT LM
      unfold cupCharacteristicNumber at key
      rw [pull, cup_zero_right, LinearMap.zero_apply,
        hirzebruch_top M.space j p low, rationalCupProduct_smul_right,
        LinearMap.smul_apply] at key
      exact (smul_eq_zero.1 key).resolve_left
        (hirzebruchLPolynomial_linearCoeff_ne_zero (j+1) (Fin.last j))
    let e := M.rationalPoincareDualityEquiv (n - 4*(j+1)) (4*(j+1)) hdeg
    refine (map_eq_zero_iff e e.injective).1 ?_
    refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun w => ?_
    rw [M.rationalPoincareDualityEquiv_apply, rationalCapProduct_pairing]
    exact pair w
  exact (map_eq_zero_iff (H (4*(j+1))) (H (4*(j+1))).injective).1 top

end Novikov.WallSurgery.Tori
