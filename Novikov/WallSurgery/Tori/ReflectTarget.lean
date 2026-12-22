module

public import Novikov.WallSurgery.Tori.CobordismReverse
public import Novikov.WallSurgery.Tori.ObstructionBase
public import Novikov.WallSurgery.Tori.TargetDegree
public import Novikov.WallSurgery.Odd.Germ
public import Novikov.WallSurgery.Odd.Transfer
public import Novikov.WallSurgery.Odd.Reflect
public import Novikov.TransverseAdEdge
public import Novikov.FiberModel

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Even (UniversalCover IsPoincarePair twistRelations)
open _root_.Novikov.WallSurgery.Odd (TargetReflection germChain germClass relativeClass
  germClass_eq_relativeClass mem_pointBoundaries_of_relativeClass_eq pointBoundaries
  squashChart isOpenEmbedding_squashChart squashChart_apply boundary_germChain
  relativeEquivChains_germ_eq_sign_smul push_mem_pointBoundaries exists_liftChains lastReflection
  relativeClass_eq_of_mem_pointBoundaries relativeClass_eq_zero_iff
)
open _root_.Novikov (det_reflectionEquiv reflectionEquiv)
open _root_.Novikov.StableSmoothing (TorusCover)

theorem germClass_eq_sign_smul_at {X : Type} [TopologicalSpace X] [T2Space X] {m : ℕ}
    (e : OpenPartialHomeomorph X (Fin (m + 1) → ℝ)) (g : C(Fin (m + 1) → ℝ, X))
    (hg : IsOpenEmbedding g) (x : X) (hx : g 0 = x) (hm : MapsTo g {0}ᶜ {x}ᶜ)
    (h0 : x ∈ e.source) (L : (Fin (m + 1) → ℝ) →L[ℝ] Fin (m + 1) → ℝ)
    (hL : HasFDerivAt (e ∘ g) L 0) (hdet : L.det ≠ 0) :
    germClass g hm = (SignType.sign L.det : ℤ) •
      relativeEquivChains (TopCat.of X) ({x}ᶜ : Set X) (m + 1)
        (chartLocalClass (m + 1) e x h0) := by
  subst hx
  exact relativeEquivChains_germ_eq_sign_smul e g hg hm h0 L hL hdet

theorem germChain_comp_add_mem {X : Type} [TopologicalSpace X] [T2Space X] {m : ℕ}
    (g : C(Fin (m + 1) → ℝ, X)) (hg : IsOpenEmbedding g)
    (R : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (hR : (R : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)).det = -1) :
    germChain (g.comp ⟨R, R.continuous⟩) + germChain g ∈ pointBoundaries (g 0) m := by
  have hgR : IsOpenEmbedding (g.comp ⟨R, R.continuous⟩) :=
    hg.comp R.toHomeomorph.isOpenEmbedding
  have h0 : (g.comp ⟨R, R.continuous⟩) 0 = g 0 := congrArg g (map_zero R)
  have hm : MapsTo g {0}ᶜ {g 0}ᶜ := fun u hu e => hu (hg.injective e)
  have hmR : MapsTo (g.comp ⟨R, R.continuous⟩) {0}ᶜ {g 0}ᶜ := fun u hu e =>
    hu (R.injective ((hg.injective e).trans (map_zero R).symm))
  set E := (hg.toOpenPartialHomeomorph g).symm with hE
  have hx : g 0 ∈ E.source := by
    rw [hE, OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact mem_range_self _
  have hinv : ∀ u, E (g u) = u := fun u => hg.toOpenPartialHomeomorph_left_inv g
  have h1 : HasFDerivAt (E ∘ g) (ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ)) 0 :=
    (hasFDerivAt_id (0 : Fin (m + 1) → ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall hinv)
  have h2 : HasFDerivAt (E ∘ (g.comp ⟨R, R.continuous⟩))
      (R : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) 0 :=
    (R : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun u => hinv (R u))
  have hid : (ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ)).det = 1 := LinearMap.det_id
  have c1 := germClass_eq_sign_smul_at E g hg (g 0) rfl hm hx _ h1
    (by rw [hid]; exact one_ne_zero)
  have c2 := germClass_eq_sign_smul_at E _ hgR (g 0) h0 hmR hx _ h2
    (by rw [hR]; norm_num)
  rw [hid, sign_one, SignType.coe_one, one_smul] at c1
  rw [hR, Left.sign_neg, sign_one, SignType.coe_neg, SignType.coe_one, neg_smul, one_smul,
    ← c1, germClass_eq_relativeClass, germClass_eq_relativeClass] at c2
  have h := mem_pointBoundaries_of_relativeClass_eq (x := g 0) (-1)
    (boundary_germChain _ hmR) (boundary_germChain g hm) (by rw [neg_one_zsmul]; exact c2)
  rwa [neg_one_zsmul, sub_neg_eq_add] at h

variable {k n N : ℕ}

theorem exists_reflected_germ (h : k + 1 + n = N + 1) :
    ∃ (g : C(Fin (N + 1) → ℝ, Target (k + 1) n))
      (R : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ)),
      IsOpenEmbedding g ∧
        (R : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)).det = -1 ∧
        (targetReflection k n).comp g = g.comp ⟨R, R.continuous⟩ ∧
        g 0 ∉ (targetBoundary (k + 1) n : Set (Target (k + 1) n)) := by
  let L : (Fin (N + 1) → ℝ) ≃L[ℝ] TorusCover (k + 1) n :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
        Module.finrank_fin_fun, h])
  let R : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ) :=
    L.trans ((flipCoord k n).trans L.symm)
  let half : ∀ m : ℕ, (Fin m → ℝ) → (Fin m → ℝ) := fun m v => (1 / 2 : ℝ) • squashChart m v
  have hhalf : ∀ m, IsOpenEmbedding (half m) := fun m =>
    (Homeomorph.smulOfNeZero (α := Fin m → ℝ) (1 / 2 : ℝ) (by norm_num)).isOpenEmbedding.comp
      (isOpenEmbedding_squashChart m)
  have hbound : ∀ m (v : Fin m → ℝ) i, |half m v i| < 1 / 2 := by
    intro m v i
    change |1 / 2 * _root_.Novikov.WallSurgery.Odd.squash (v i)| < 1 / 2
    have := _root_.Novikov.WallSurgery.Odd.abs_squash_lt_one (v i)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  let q : (Fin (N + 1) → ℝ) → TorusCover (k + 1) n := fun u =>
    Prod.map (half (k + 1)) (half n) (L u)
  have hq : IsOpenEmbedding q :=
    ((hhalf (k + 1)).prodMap (hhalf n)).comp L.toHomeomorph.isOpenEmbedding
  let P := intParam (k := k + 1) (n := n) fun _ => -(1 / 2 : ℝ)
  have hsource : ∀ u, q u ∈ P.source := by
    intro u
    refine mem_intParam_source.2 ⟨?_, fun i => ?_⟩
    · change ‖WithLp.toLp 2 (half (k + 1) (L u).1)‖ < modelRadius (k + 1)
      have h1 : ‖WithLp.toLp 2 (half (k + 1) (L u).1)‖ ≤ (k + 1 : ℕ) := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
        have h2 : ∑ i, ‖(WithLp.toLp 2 (half (k + 1) (L u).1)) i‖ ^ 2 ≤ (k + 1 : ℕ) := by
          refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans (by simp)
          change ‖half (k + 1) (L u).1 i‖ ^ 2 ≤ 1
          have h3 := hbound (k + 1) (L u).1 i
          rw [Real.norm_eq_abs]
          exact pow_le_one₀ (abs_nonneg _) (h3.le.trans (by norm_num))
        refine h2.trans (le_self_pow₀ ?_ two_ne_zero)
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      refine h1.trans_lt ?_
      unfold modelRadius
      push_cast
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    · have := abs_lt.1 (hbound n (L u).2 i)
      exact ⟨this.1, this.2.trans_le (by norm_num)⟩
  have hc : Continuous fun u => P (q u) :=
    P.continuousOn.comp_continuous hq.continuous hsource
  let g : C(Fin (N + 1) → ℝ, Target (k + 1) n) := ⟨fun u => P (q u), hc⟩
  have hg : IsOpenEmbedding g := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc (fun a b e => ?_) fun V hV => ?_
    · exact hq.injective (P.injOn (hsource a) (hsource b) e)
    · have e : g '' V = P '' (q '' V) := by
        rw [image_image]
        rfl
      rw [e]
      refine P.isOpen_image_of_subset_source (hq.isOpenMap V hV) ?_
      rintro _ ⟨u, -, rfl⟩
      exact hsource u
  refine ⟨g, R, hg, ?_, ?_, ?_⟩
  · have e : ((R : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)) :
        (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)) =
        L.toLinearEquiv.symm.toLinearMap ∘ₗ (flipCoord k n).toLinearEquiv.toLinearMap ∘ₗ
          L.toLinearEquiv.toLinearMap := rfl
    have e' : ((flipCoord k n).toLinearEquiv.toLinearMap :
        TorusCover (k + 1) n →ₗ[ℝ] TorusCover (k + 1) n) =
        (reflectionEquiv k).toLinearEquiv.toLinearMap.prodMap LinearMap.id := rfl
    change LinearMap.det ((R : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ)) :
      (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)) = -1
    rw [e]
    have h3 := LinearMap.det_conj (flipCoord k n).toLinearEquiv.toLinearMap L.toLinearEquiv.symm
    rw [LinearEquiv.symm_symm] at h3
    rw [h3, e', LinearMap.det_prodMap, det_reflectionEquiv, LinearMap.det_id, mul_one]
  · refine ContinuousMap.ext fun u => ?_
    change targetReflection k n (P (q u)) = P (q (R u))
    have hR : L (R u) = flipCoord k n (L u) := L.apply_symm_apply _
    have hodd : ∀ t, _root_.Novikov.WallSurgery.Odd.squash (-t) =
        -_root_.Novikov.WallSurgery.Odd.squash t := fun t => by
      unfold _root_.Novikov.WallSurgery.Odd.squash
      rw [neg_sq, neg_div]
    have hflip : q (R u) = flipCoord k n (q u) := by
      change Prod.map (half (k + 1)) (half n) (L (R u)) = _
      rw [hR]
      refine Prod.ext ?_ rfl
      change half (k + 1) (reflectionEquiv k (L u).1) = reflectionEquiv k (half (k + 1) (L u).1)
      rw [_root_.Novikov.HomotopySphere.OddSurgery.reflectionEquiv_apply,
        _root_.Novikov.HomotopySphere.OddSurgery.reflectionEquiv_apply]
      funext i
      by_cases hi : i = Fin.last k
      · subst hi
        rw [Function.update_self]
        change 1 / 2 * _root_.Novikov.WallSurgery.Odd.squash (Function.update (L u).1 (Fin.last k)
          (-(L u).1 (Fin.last k)) (Fin.last k)) =
            -(1 / 2 * _root_.Novikov.WallSurgery.Odd.squash ((L u).1 (Fin.last k)))
        rw [Function.update_self, hodd, mul_neg]
      · rw [Function.update_of_ne hi]
        change 1 / 2 * _root_.Novikov.WallSurgery.Odd.squash (Function.update (L u).1 (Fin.last k)
          (-(L u).1 (Fin.last k)) i) = 1 / 2 * _root_.Novikov.WallSurgery.Odd.squash ((L u).1 i)
        rw [Function.update_of_ne hi]
    have hs : q u ∈ P.source := hsource u
    have hs' : q (R u) ∈ P.source := hsource (R u)
    refine Prod.ext (Subtype.ext ?_) ?_
    · have h1 := norm_scaled_lt (k := k + 1) (mem_intParam_source.1 hs).1
      have h2 := norm_scaled_lt (k := k + 1) (mem_intParam_source.1 hs').1
      change lastReflection k (discPoint ((modelRadius (k + 1))⁻¹ • WithLp.toLp 2 (q u).1)).1 =
        (discPoint ((modelRadius (k + 1))⁻¹ • WithLp.toLp 2 (q (R u)).1)).1
      rw [discPoint_of_le h1.le, discPoint_of_le h2.le, map_smul]
      refine congrArg _ (WithLp.ofLp_injective 2 ?_)
      rw [_root_.Novikov.WallSurgery.Odd.ofLp_lastReflection]
      exact (congrArg Prod.fst hflip).symm
    · change (P (q u)).2 = (P (q (R u))).2
      rw [hflip]
      rfl
  · intro hmem
    have h1 : g 0 ∈ P.target := P.map_source (hsource 0)
    exact (mem_intParam_target.1 h1).1.ne hmem

theorem push_targetReflection_fundamental (h : k + 1 + n = N + 1)
    {z : Chains ℤ (Target (k + 1) n) (N + 1)}
    (hz : IsFundamentalChain (targetBoundary (k + 1) n : Set (Target (k + 1) n)) N z) :
    push ℤ (targetReflection k n) (N + 1) z + z ∈
      LinearMap.range (boundary ℤ (N + 1)) ⊔
        supportedIn ℤ (targetBoundary (k + 1) n : Set (Target (k + 1) n)) (N + 1) := by
  have hρA : MapsTo (targetReflection k n)
      (targetBoundary (k + 1) n : Set (Target (k + 1) n))
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)) := fun x hx => by
    change ‖((targetReflection k n x).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1
    rw [targetReflection_fst, LinearIsometryEquiv.norm_map]
    exact hx
  have hb : boundary ℤ N (push ℤ (targetReflection k n) (N + 1) z) ∈
      supportedIn ℤ (targetBoundary (k + 1) n : Set (Target (k + 1) n)) N := by
    rw [← push_boundary]
    exact push_supportedIn ℤ _ hρA _ hz.boundary_mem
  obtain ⟨l, hl⟩ := exists_sub_zsmul_mem (isCollaredManifold_targetBoundary h) hz _ hb
  obtain ⟨g, R, hg, hR, hcomm, hx⟩ := exists_reflected_germ (k := k) (n := n) h
  have hm : MapsTo g {0}ᶜ {g 0}ᶜ := fun u hu e => hu (hg.injective e)
  have hSP : LinearMap.range (boundary ℤ (N + 1)) ⊔
      supportedIn ℤ (targetBoundary (k + 1) n : Set (Target (k + 1) n)) (N + 1) ≤
      pointBoundaries (g 0) N := by
    have hsub : (targetBoundary (k + 1) n : Set (Target (k + 1) n)) ⊆ {g 0}ᶜ :=
      fun a ha e => hx (by rwa [mem_singleton_iff.1 e] at ha)
    exact sup_le_sup_left (fun c hc => _root_.Novikov.chains_supportedIn_mono hsub hc) _
  obtain ⟨hcyc, E, hE⟩ := hz.isLocalGenerator (g 0) hx
  set E' := (hg.toOpenPartialHomeomorph g).symm with hE'
  have hx0 : g 0 ∈ E'.source := by
    rw [hE', OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact mem_range_self _
  have h1 : HasFDerivAt (E' ∘ g) (ContinuousLinearMap.id ℝ (Fin (N + 1) → ℝ)) 0 :=
    (hasFDerivAt_id (0 : Fin (N + 1) → ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => hg.toOpenPartialHomeomorph_left_inv g)
  have hid : (ContinuousLinearMap.id ℝ (Fin (N + 1) → ℝ)).det = 1 := LinearMap.det_id
  have c1 := germClass_eq_sign_smul_at E' g hg (g 0) rfl hm hx0 _ h1
    (by rw [hid]; exact one_ne_zero)
  rw [hid, sign_one, SignType.coe_one, one_smul, germClass_eq_relativeClass] at c1
  obtain ⟨F, hF⟩ := exists_chartLocalClass_generator (N + 1) E' (g 0) hx0
  rw [← c1] at hF
  have hz0 : boundary ℤ N z ∈ supportedIn ℤ ({g 0}ᶜ : Set (Target (k + 1) n)) N := by
    have hsub : (targetBoundary (k + 1) n : Set (Target (k + 1) n)) ⊆ {g 0}ᶜ :=
      fun a ha e => hx (by rwa [mem_singleton_iff.1 e] at ha)
    exact _root_.Novikov.chains_supportedIn_mono hsub hz.boundary_mem
  have hE1 : E (relativeClass z hz0) = 1 := hE
  have hcl : relativeClass z hz0 = F (relativeClass z hz0) •
      relativeClass (germChain g) (boundary_germChain g hm) :=
    F.injective (by rw [map_zsmul, hF, smul_eq_mul, mul_one])
  have hzg := mem_pointBoundaries_of_relativeClass_eq (x := g 0) _ hz0
    (boundary_germChain g hm) hcl
  have hρ0 : targetReflection k n (g 0) = g 0 :=
    (DFunLike.congr_fun hcomm 0).trans (congrArg g (map_zero R))
  have hρP : ∀ c ∈ pointBoundaries (g 0) N,
      push ℤ (targetReflection k n) (N + 1) c ∈ pointBoundaries (g 0) N := fun c hc =>
    push_mem_pointBoundaries _ (fun a ha => by
      have e := congrArg (targetReflection k n) (ha.trans hρ0.symm)
      rwa [targetReflection_targetReflection, targetReflection_targetReflection] at e) hc
  have hgerm : push ℤ (targetReflection k n) (N + 1) (germChain g) + germChain g ∈
      pointBoundaries (g 0) N := by
    have e : germChain (g.comp ⟨R, R.continuous⟩) =
        push ℤ (targetReflection k n) (N + 1) (germChain g) := by
      rw [germChain, germChain, push_comp, hcomm]
    rw [← e]
    exact germChain_comp_add_mem g hg R hR
  have hneg : push ℤ (targetReflection k n) (N + 1) z + z ∈ pointBoundaries (g 0) N := by
    set m := F (relativeClass z hz0)
    have e : push ℤ (targetReflection k n) (N + 1) z + z =
        push ℤ (targetReflection k n) (N + 1) (z - m • germChain g) +
          m • (push ℤ (targetReflection k n) (N + 1) (germChain g) + germChain g) +
            (z - m • germChain g) := by
      rw [map_sub, map_zsmul, smul_add]
      abel
    rw [e]
    exact add_mem (add_mem (hρP _ hzg) (Submodule.smul_mem _ _ hgerm)) hzg
  have hl1 : (l + 1) • z ∈ pointBoundaries (g 0) N := by
    have e : (l + 1) • z = (push ℤ (targetReflection k n) (N + 1) z + z) -
        (push ℤ (targetReflection k n) (N + 1) z - l • z) := by
      rw [add_zsmul, one_zsmul]
      abel
    rw [e]
    exact sub_mem hneg (hSP hl)
  have hl0 : l + 1 = 0 := by
    have hz' : boundary ℤ N ((l + 1) • z) ∈
        supportedIn ℤ ({g 0}ᶜ : Set (Target (k + 1) n)) N := by
      rw [map_zsmul]
      exact Submodule.smul_mem _ _ hz0
    have h2 : relativeClass ((l + 1) • z) hz' = (l + 1) • relativeClass z hz0 :=
      relativeClass_eq_of_mem_pointBoundaries (l + 1) hz' hz0 (by
        rw [sub_self]
        exact zero_mem _)
    have h3 : (l + 1) • relativeClass z hz0 = 0 :=
      h2.symm.trans ((relativeClass_eq_zero_iff hz').2 hl1)
    have h7 := congrArg E h3
    rwa [map_zsmul, hE1, map_zero, smul_eq_mul, mul_one] at h7
  have hlv : l = -1 := by omega
  rwa [hlv, neg_one_zsmul, sub_neg_eq_add] at hl

def reflectionLift (k n : ℕ) : (targetCover (k + 1) n).space ≃ₜ (targetCover (k + 1) n).space :=
  (discReflection k).prodCongr (Homeomorph.refl (Fin n → ℝ))

def reflectionTarget (k n : ℕ) : Target (k + 1) n ≃ₜ Target (k + 1) n where
  toFun := targetReflection k n
  invFun := targetReflection k n
  left_inv := targetReflection_targetReflection
  right_inv := targetReflection_targetReflection
  continuous_toFun := (targetReflection k n).continuous
  continuous_invFun := (targetReflection k n).continuous

theorem push_reflectionLift_targetChain (h : k + 1 + n = N + 1) (hN : 1 ≤ N) :
    push ℤ (reflectionLift k n : C((targetCover (k + 1) n).space,
        (targetCover (k + 1) n).space)) (N + 1) (targetChain (k + 1) n N) +
      targetChain (k + 1) n N ∈
    LinearMap.range (boundary ℤ (N + 1)) ⊔
      supportedIn ℤ ((targetCover (k + 1) n).proj ⁻¹'
        (targetBoundary (k + 1) n : Set (Target (k + 1) n))) (N + 1) ⊔
      twistRelations (E := (targetCover (k + 1) n).space) (1 : FreeAbelian n →* ℤˣ) (N + 1) := by
  have hP := isPoincarePair_targetChain (j := k + 1) (n := n) (N := N) (Nat.succ_pos k)
    (by omega)
  obtain ⟨z, hz⟩ := exists_isFundamentalChain_target (k := k) (n := n) h hN
  have : Nonempty (targetBoundary (k + 1) n : Set (Target (k + 1) n)) :=
    ⟨⟨(⟨EuclideanSpace.single 0 1, mem_closedBall_zero_iff.2 (by simp)⟩, torusMk 0), by
      change ‖EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)‖ = 1
      simp⟩⟩
  obtain ⟨e, he, hsub⟩ := exists_sign_sub_push_target h hN hP
    (M := Target (k + 1) n) (isCollaredManifold_targetBoundary h) hz (ContinuousMap.id _)
    (ContinuousMap.HomotopyEquiv.refl _) (fun _ => rfl)
  rw [push_id] at hsub
  set p := (targetCover (k + 1) n).proj with hp
  set T := targetChain (k + 1) n N with hT
  set ρ := targetReflection k n with hρ
  have hρA : MapsTo ρ (targetBoundary (k + 1) n : Set (Target (k + 1) n))
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)) := fun x hx => by
    change ‖((targetReflection k n x).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1
    rw [targetReflection_fst, LinearIsometryEquiv.norm_map]
    exact hx
  have hρS : ∀ c ∈ LinearMap.range (boundary ℤ (N + 1)) ⊔
      supportedIn ℤ (targetBoundary (k + 1) n : Set (Target (k + 1) n)) (N + 1),
      push ℤ ρ (N + 1) c ∈ LinearMap.range (boundary ℤ (N + 1)) ⊔
        supportedIn ℤ (targetBoundary (k + 1) n : Set (Target (k + 1) n)) (N + 1) := by
    intro c hc
    obtain ⟨_, ⟨a, rfl⟩, s, hs, rfl⟩ := Submodule.mem_sup.1 hc
    rw [map_add, push_boundary]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (push_supportedIn ℤ ρ hρA _ hs)
  have down : push ℤ ρ (N + 1) (push ℤ p (N + 1) T) + push ℤ p (N + 1) T ∈
      LinearMap.range (boundary ℤ (N + 1)) ⊔
        supportedIn ℤ (targetBoundary (k + 1) n : Set (Target (k + 1) n)) (N + 1) := by
    have e1 : push ℤ ρ (N + 1) (push ℤ p (N + 1) T) + push ℤ p (N + 1) T =
        e • (push ℤ ρ (N + 1) z + z) -
          (push ℤ ρ (N + 1) (e • z - push ℤ p (N + 1) T) +
            (e • z - push ℤ p (N + 1) T)) := by
      rw [map_sub, map_zsmul, smul_add]
      abel
    rw [e1]
    exact sub_mem (Submodule.smul_mem _ _ (push_targetReflection_fundamental h hz))
      (add_mem (hρS _ hsub) hsub)
  set ρ' : C((targetCover (k + 1) n).space, (targetCover (k + 1) n).space) :=
    (reflectionLift k n : C((targetCover (k + 1) n).space, (targetCover (k + 1) n).space))
    with hρ'
  have hcomm : ρ.comp p = p.comp ρ' := ContinuousMap.ext fun _ => rfl
  obtain ⟨L, -, hL2, hL3⟩ := exists_liftChains (targetCover (k + 1) n).isQuotientCoveringMap
    (N + 1)
  rw [push_comp, hcomm, ← push_comp, ← map_add] at down
  obtain ⟨_, ⟨a, rfl⟩, s, hs, has⟩ := Submodule.mem_sup.1 down
  obtain ⟨La, hLa, -, -⟩ := exists_liftChains (targetCover (k + 1) n).isQuotientCoveringMap
    (N + 2)
  have ht1 := hL2 (push ℤ ρ' (N + 1) T + T)
  have ht2 := hL2 (boundary ℤ (N + 1) (La a))
  rw [push_boundary, hLa] at ht2
  rw [← has, map_add] at ht1
  have e : push ℤ ρ' (N + 1) T + T = boundary ℤ (N + 1) (La a) + L s +
      (((push ℤ ρ' (N + 1) T + T) - (L (boundary ℤ (N + 1) a) + L s)) -
        (boundary ℤ (N + 1) (La a) - L (boundary ℤ (N + 1) a))) := by
    abel
  rw [e]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
    (hL3 _ _ hs)) (sub_mem ht1 ht2)

def targetReflectionData (h : k + 1 + n = N + 1) (hN : 1 ≤ N) :
    TargetReflection (FreeAbelian n) (Target (k + 1) n) (targetCover (k + 1) n)
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)) N (targetChain (k + 1) n N) where
  target := reflectionTarget k n
  lift := reflectionLift k n
  proj_lift _ := rfl
  lift_smul _ _ := rfl
  mapsTo x hx := by
    change ‖((targetReflection k n x).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1
    rw [targetReflection_fst, LinearIsometryEquiv.norm_map]
    exact hx
  mapsTo_symm x hx := by
    change ‖((targetReflection k n x).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1
    rw [targetReflection_fst, LinearIsometryEquiv.norm_map]
    exact hx
  push_add := push_reflectionLift_targetChain h hN

theorem targetReflectionData_target (h : k + 1 + n = N + 1) (hN : 1 ≤ N)
    (x : Target (k + 1) n) :
    (targetReflectionData h hN).target x = targetReflection k n x := rfl

end Novikov.WallSurgery.Tori
