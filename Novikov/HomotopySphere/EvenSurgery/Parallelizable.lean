module

public import Novikov.HomotopySphere.EvenSurgery.Wedge
public import Novikov.HomotopySphere.EvenSurgery.Closing.Surgery
public import Novikov.HomotopySphere.EvenSurgery.Hurewicz
public import Novikov.WallSurgery.Normal.Complete
public import Novikov.Fibering.ChapterVI.Homology
public import Novikov.Fibering.Finiteness.Domination

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval Module Bundle TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere
  IsSmoothOpenEmbedding)
open Framed (HasFrame IsFrameOf)

universe u

theorem exists_sphere_map_based {k : ℕ} {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (f : C(HandleSphere (k + 1), X)) (x₀ : X) :
    ∃ f' : C(HandleSphere (k + 1), X), f' (bouquetSouth k) = x₀ ∧ f.Homotopic f' := by
  set a : EuclideanSpace ℝ (Fin (k + 1)) := (bouquetSouth k : EuclideanSpace ℝ (Fin (k + 1)))
    with haa
  have ha : ‖a‖ = 1 := mem_sphere_zero_iff_norm.1 (bouquetSouth k).2
  set c : HandleSphere (k + 1) → ℝ := fun u => ⟪a, (u : EuclideanSpace ℝ (Fin (k + 1)))⟫ with hc
  have hcc : Continuous c := continuous_const.inner continuous_subtype_val
  have hu (u : HandleSphere (k + 1)) : ‖(u : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 u.2
  set R : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun u => a - (2 * min (c u) 0) • (u : EuclideanSpace ℝ (Fin (k + 1))) with hR
  have hRc : Continuous R := continuous_const.sub
    ((continuous_const.mul (hcc.min continuous_const)).smul continuous_subtype_val)
  have hRpos (u : HandleSphere (k + 1)) (h : 0 ≤ c u) : R u = a := by
    rw [hR]
    change a - (2 * min (c u) 0) • (u : EuclideanSpace ℝ (Fin (k + 1))) = a
    rw [min_eq_right h, mul_zero, zero_smul, sub_zero]
  have hRn (u : HandleSphere (k + 1)) : ‖R u‖ = 1 := by
    rcases le_total 0 (c u) with h | h
    · rw [hRpos u h, ha]
    have e : R u = a - (2 * c u) • (u : EuclideanSpace ℝ (Fin (k + 1))) := by
      change a - (2 * min (c u) 0) • (u : EuclideanSpace ℝ (Fin (k + 1))) = _
      rw [min_eq_left h]
    have h2 : ‖R u‖ ^ 2 = 1 := by
      rw [e, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        ha, hu]
      change 1 ^ 2 - 2 * (2 * c u * c u) + (2 * c u) ^ 2 * 1 ^ 2 = 1
      ring
    exact (sq_eq_one_iff.1 h2).resolve_right fun h => by
      linarith [norm_nonneg (R u)]
  let ρ : C(HandleSphere (k + 1), HandleSphere (k + 1)) :=
    ⟨fun u => ⟨R u, mem_sphere_zero_iff_norm.2 (hRn u)⟩, hRc.subtype_mk _⟩
  have hseg (t : I) (u : HandleSphere (k + 1)) :
      (1 - (t : ℝ)) • (u : EuclideanSpace ℝ (Fin (k + 1))) + (t : ℝ) • R u ≠ 0 := by
    intro h0
    have h1 : (1 - (t : ℝ)) • (u : EuclideanSpace ℝ (Fin (k + 1))) = -((t : ℝ) • R u) :=
      eq_neg_of_add_eq_zero_left h0
    have h2 := congrArg norm h1
    rw [norm_neg, norm_smul, norm_smul, hu, hRn, mul_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 t.2.2), Real.norm_of_nonneg t.2.1] at h2
    have ht : (t : ℝ) = 1 / 2 := by linarith
    rw [ht, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← smul_add,
      smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h0
    have h3 : a = (2 * min (c u) 0 - 1) • (u : EuclideanSpace ℝ (Fin (k + 1))) := by
      rw [sub_smul, one_smul]
      change (u : EuclideanSpace ℝ (Fin (k + 1))) +
        (a - (2 * min (c u) 0) • (u : EuclideanSpace ℝ (Fin (k + 1)))) = 0 at h0
      rw [← sub_eq_zero, ← h0]
      abel
    have h4 : c u = 2 * min (c u) 0 - 1 := by
      have e := congrArg (fun v => ⟪v, (u : EuclideanSpace ℝ (Fin (k + 1)))⟫) h3
      change c u = ⟪(2 * min (c u) 0 - 1) • (u : EuclideanSpace ℝ (Fin (k + 1))),
        (u : EuclideanSpace ℝ (Fin (k + 1)))⟫ at e
      rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at e
    have h5 : |c u| ≤ 1 := by
      have := abs_real_inner_le_norm a (u : EuclideanSpace ℝ (Fin (k + 1)))
      rwa [ha, hu, mul_one] at this
    rcases le_total (c u) 0 with h | h
    · rw [min_eq_left h] at h4
      linarith
    · rw [min_eq_right h] at h4
      linarith
  have hρ : (ContinuousMap.id (HandleSphere (k + 1))).Homotopic ρ := by
    have hw : Continuous fun p : I × HandleSphere (k + 1) =>
        (1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin (k + 1))) + (p.1 : ℝ) • R p.2 :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (hRc.comp continuous_snd))
    refine ⟨{ toFun := fun p => ⟨‖(1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin (k + 1))) +
                  (p.1 : ℝ) • R p.2‖⁻¹ • ((1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin (k + 1))) +
                  (p.1 : ℝ) • R p.2), mem_sphere_zero_iff_norm.2 (by
                    rw [norm_smul, norm_inv, norm_norm,
                      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hseg _ _))])⟩
              continuous_toFun := ((hw.norm.inv₀ fun p => norm_ne_zero_iff.2 (hseg _ _)).smul
                hw).subtype_mk _
              map_zero_left := fun u => Subtype.ext ?_
              map_one_left := fun u => Subtype.ext ?_ }⟩
    · change ‖(1 - (0 : ℝ)) • (u : EuclideanSpace ℝ (Fin (k + 1))) + (0 : ℝ) • R u‖⁻¹ •
        ((1 - (0 : ℝ)) • (u : EuclideanSpace ℝ (Fin (k + 1))) + (0 : ℝ) • R u) = u
      rw [sub_zero, one_smul, zero_smul, add_zero, hu, inv_one, one_smul]
    · change ‖(1 - (1 : ℝ)) • (u : EuclideanSpace ℝ (Fin (k + 1))) + (1 : ℝ) • R u‖⁻¹ •
        ((1 - (1 : ℝ)) • (u : EuclideanSpace ℝ (Fin (k + 1))) + (1 : ℝ) • R u) = R u
      rw [sub_self, zero_smul, one_smul, zero_add, hRn, inv_one, one_smul]
  obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ (f (bouquetSouth k))
  have hfρ (u : HandleSphere (k + 1)) (h : 0 ≤ c u) : f (ρ u) = f (bouquetSouth k) :=
    congrArg f (Subtype.ext (hRpos u h))
  let H : I × HandleSphere (k + 1) → X := fun p =>
    if c p.2 ≤ 0 then f (ρ p.2) else γ.extend (1 - (1 - (p.1 : ℝ)) * c p.2)
  have hH : Continuous H := by
    refine Continuous.if_le (f.continuous.comp (ρ.continuous.comp continuous_snd))
      (γ.continuous_extend.comp (continuous_const.sub ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul (hcc.comp continuous_snd))))
      (hcc.comp continuous_snd) continuous_const fun p hp => ?_
    rw [hfρ p.2 hp.ge, hp, mul_zero, sub_zero, γ.extend_one]
  let f' : C(HandleSphere (k + 1), X) :=
    ⟨fun u => H (0, u), hH.comp (continuous_const.prodMk continuous_id)⟩
  have h1 : (fun u => H (1, u)) = f ∘ ρ := funext fun u => by
    change ite (c u ≤ 0) (f (ρ u)) (γ.extend (1 - (1 - (1 : ℝ)) * c u)) = f (ρ u)
    split_ifs with h
    · rfl
    · rw [sub_self, zero_mul, sub_zero, γ.extend_one, hfρ u (le_of_not_ge h)]
  refine ⟨f', ?_, ?_⟩
  · have hs : c (bouquetSouth k) = 1 := by
      change ⟪a, a⟫ = 1
      rw [real_inner_self_eq_norm_sq, ha, one_pow]
    change ite (c (bouquetSouth k) ≤ 0) (f (ρ (bouquetSouth k)))
      (γ.extend (1 - (1 - (0 : ℝ)) * c (bouquetSouth k))) = x₀
    rw [ite_eq_right (by rw [hs]; norm_num), hs, sub_zero, one_mul, sub_self, γ.extend_zero]
  · have h₁ : f.Homotopic (f.comp ρ) := (ContinuousMap.Homotopic.refl f).comp hρ
    refine h₁.trans (ContinuousMap.Homotopic.symm ⟨{
      toContinuousMap := ⟨H, hH⟩
      map_zero_left := fun _ => rfl
      map_one_left := fun u => congrFun h1 u }⟩)

variable {n k : ℕ}

theorem hasFrame_tangentProjection_comp {V W : CompactManifold.{u} (manifoldModel (n + 1))}
    (hV : IsParallelizable V) (U : Opens V) (ι : U → W)
    (hι : IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) ι) {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J : W → F}
    (hJ : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, F) ∞ J)
    (hJi : ∀ x (v : TangentSpace (manifoldModel (n + 1)) x),
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) J x v = 0 → v = 0) :
    HasFrame (Fin (n + 1) → ℝ) fun x : U => Closing.tangentProjection J (ι x) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨Φ, hΦ, hΦl⟩ := hV
  set g : V → F := extend (Subtype.val : U → V) (J ∘ ι) 0 with hg
  have hgv : g ∘ (Subtype.val : U → V) = J ∘ ι :=
    funext fun x => Subtype.val_injective.extend_apply _ _ x
  have hJι : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, F) ∞ (J ∘ ι) :=
    hJ.comp hι.isLocalDiffeomorph.contMDiff
  have hgs : ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, F) ∞ g U := fun y hy => by
    refine ContMDiffAt.contMDiffWithinAt
      ((contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : U))).1 ?_)
    change ContMDiffAt _ _ _ (g ∘ (Subtype.val : U → V)) _
    rw [hgv]
    exact hJι.contMDiffAt
  let φ : V → (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) := fun y => IsLinearMap.mk' _ (hΦl y)
  have hφ (y : V) (v : Fin (n + 1) → ℝ) : Φ ⟨y, v⟩ = (y, φ y v) := Prod.ext (hΦ ⟨y, v⟩) rfl
  have hφinj (y : V) : Injective (φ y) := fun v w hvw => by
    have e : Φ ⟨y, v⟩ = Φ ⟨y, w⟩ := by rw [hφ, hφ, hvw]
    exact eq_of_heq (TotalSpace.mk.inj (Φ.injective e)).2
  let ψ : V → (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) := fun y =>
    (LinearEquiv.ofInjectiveEndo (φ y) (hφinj y)).symm
  have hψ (y : V) (w : Fin (n + 1) → ℝ) : Φ.symm (y, w) = ⟨y, ψ y w⟩ := by
    rw [Φ.symm_apply_eq, hφ]
    refine Prod.ext rfl ?_
    change w = φ y ((LinearEquiv.ofInjectiveEndo (φ y) (hφinj y)).symm w)
    exact ((LinearEquiv.ofInjectiveEndo (φ y) (hφinj y)).apply_symm_apply w).symm
  let dg : U → (Fin (n + 1) → ℝ) →L[ℝ] F := fun x =>
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) g x.1
  let A : U → (Fin (n + 1) → ℝ) →L[ℝ] F := fun x =>
    (dg x).comp ((ψ x.1).toContinuousLinearEquiv :
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
  have hAc : Continuous A := by
    refine continuous_clm_apply.2 fun w => ?_
    have h1 := hgs.continuousOn_tangentMapWithin (mod_cast le_top) U.isOpen.uniqueMDiffOn
    have h2 : Continuous fun x : U => Φ.symm (x.1, w) :=
      Φ.symm.continuous.comp (continuous_subtype_val.prodMk continuous_const)
    have h3 := h1.comp_continuous h2 fun x => by
      rw [hψ]
      exact x.2
    have h4 := continuous_snd.comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp h3)
    refine h4.congr fun x => ?_
    change mfderivWithin (manifoldModel (n + 1)) 𝓘(ℝ, F) g U (Φ.symm (x.1, w)).proj
      (Φ.symm (x.1, w)).2 = dg x (ψ x.1 w)
    rw [hψ]
    exact DFunLike.congr_fun (mfderivWithin_of_isOpen U.isOpen x.2) (ψ x.1 w)
  have key (x : U) : Injective (dg x) ∧ range (dg x) =
      range (show (Fin (n + 1) → ℝ) →L[ℝ] F from
        mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) J (ι x)) := by
    set dv : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
      mfderiv (manifoldModel (n + 1)) (manifoldModel (n + 1)) (Subtype.val : U → V) x with hdv
    set di : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
      mfderiv (manifoldModel (n + 1)) (manifoldModel (n + 1)) ι x with hdi
    set dJ : (Fin (n + 1) → ℝ) →L[ℝ] F :=
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) J (ι x) with hdJ
    have hv : Bijective dv := Novikov.WallSurgery.Normal.bijective_mfderiv_val U x
    have hi : Bijective di :=
      ((hι.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv hne).bijective
    have hJinj : Injective dJ := fun a b hab => sub_eq_zero.1 (hJi (ι x) (a - b) (by
      change dJ (a - b) = 0
      rw [map_sub, hab, sub_self]))
    have hgx : MDifferentiableAt (manifoldModel (n + 1)) 𝓘(ℝ, F) g x.1 :=
      (hgs.contMDiffAt (U.isOpen.mem_nhds x.2)).mdifferentiableAt hne
    have e : (dg x).comp dv = dJ.comp di := by
      have hsv : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
          (Subtype.val : U → V) x := contMDiff_subtype_val.contMDiffAt
      have h1 := mfderiv_comp x hgx (hsv.mdifferentiableAt hne)
      have h2 := mfderiv_comp x (hJ.contMDiffAt.mdifferentiableAt hne)
        ((hι.isLocalDiffeomorph.contMDiff x).mdifferentiableAt hne)
      rw [hgv] at h1
      exact h1.symm.trans h2
    have e' (v : Fin (n + 1) → ℝ) : dg x (dv v) = dJ (di v) := DFunLike.congr_fun e v
    refine ⟨fun a b hab => ?_, Subset.antisymm ?_ ?_⟩
    · obtain ⟨a, rfl⟩ := hv.surjective a
      obtain ⟨b, rfl⟩ := hv.surjective b
      rw [e', e'] at hab
      rw [hi.injective (hJinj hab)]
    · rintro _ ⟨a, rfl⟩
      obtain ⟨a, rfl⟩ := hv.surjective a
      exact ⟨_, (e' a).symm⟩
    · rintro _ ⟨b, rfl⟩
      obtain ⟨a, rfl⟩ := hi.surjective b
      exact ⟨_, e' a⟩
  refine ⟨A, hAc, fun x => (key x).1.comp (ψ x.1).injective, fun x => ?_⟩
  have h1 : range (A x) = range (dg x) := (ψ x.1).surjective.range_comp (dg x)
  rw [h1, (key x).2]
  have h := Closing.tangentProjection_properties J hJi (ι x)
  apply Subset.antisymm
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, h.2.2.1 v⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, h.2.2.2.1 v⟩

theorem isParallelizable_of_sphere_basis (hk : 2 ≤ k) (hn : 1 ≤ n)
    {B : CompactManifold.{u} (closedModel n)} [Nonempty B]
    {V W : CompactManifold.{u} (manifoldModel (n + 1))} (β : BoundaryParametrization B W)
    (hV : IsParallelizable V) (U : Opens V) [PathConnectedSpace U] (ι : U → W)
    (hι : IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) ι)
    [SimplyConnectedSpace W] {r : ℕ} (f : Fin r → C(HandleSphere (k + 1), U))
    (b : Basis (Fin r) ℤ (Homology ℤ W k))
    (w : Fin r → Homology ℤ (HandleSphere (k + 1)) k)
    (hw : ∀ i, AddSubgroup.zmultiples (w i) = ⊤)
    (hf : ∀ i, Homology.map ℤ
      ((⟨ι, hι.isOpenEmbedding.continuous⟩ : C(U, W)).comp (f i)) k (w i) = b i)
    (hH : ∀ i, 0 < i → i ≠ k → Subsingleton (Homology ℤ W i)) : IsParallelizable W := by
  let ιc : C(U, W) := ⟨ι, hι.isOpenEmbedding.continuous⟩
  obtain ⟨x₀⟩ : Nonempty U := inferInstance
  choose f' hf'0 hf' using fun i => exists_sphere_map_based (f i) x₀
  obtain ⟨Φ, hΦ⟩ := exists_bouquetLift f' x₀ hf'0
  have := small_of_secondCountable W
  let W₀ := Shrink.{0} W
  let : TopologicalSpace W₀ := TopologicalSpace.induced (equivShrink W).symm inferInstance
  let e : W₀ ≃ₜ W := (equivShrink W).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : SimplyConnectedSpace W₀ := e.toHomotopyEquiv.simplyConnectedSpace
  have : CompactSpace W₀ := e.symm.compactSpace
  have : T2Space W₀ := e.symm.t2Space
  have : PathConnectedSpace (HandleSphere (k + 1)) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < k + 1)) 0 zero_le_one)
  have := simplyConnectedSpace_sphereBouquet (r := r) hk
  let h₀ : C(SphereBouquet r k, W₀) := (e.symm : C(W, W₀)).comp (ιc.comp Φ)
  have hΦi (i : Fin r) : Homology.map ℤ (ιc.comp Φ) k
      (Homology.map ℤ (bouquetInclusion i) k (w i)) = b i := by
    rw [← hf i, ← LinearMap.comp_apply, ← Homology.map_comp, ContinuousMap.comp_assoc, hΦ i]
    exact LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ
      ((ContinuousMap.Homotopic.refl ιc).comp (hf' i).symm) k) (w i)
  obtain ⟨p, hp⟩ : ∃ p, k = p + 2 := ⟨k - 2, by omega⟩
  have hbq (j : ℕ) (hj : 0 < j) (hjk : j ≠ k) :
      Subsingleton (Homology ℤ (SphereBouquet r k) j) := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    cases m with
    | zero =>
      refine subsingleton_homology_of_homotopyGroup 2 (fun i h0 hi x => ?_) 0 (by omega)
      obtain rfl : i = 1 := by omega
      exact (HomotopyGroup.pi1EquivFundamentalGroup (X := SphereBouquet r k) (x := x)).subsingleton
    | succ q =>
      have hS : Subsingleton (Homology ℤ (HandleSphere (k + 1)) (q + 2)) := by
        obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
        exact _root_.Novikov.HomotopySphere.subsingleton_homology_sphere a (q + 1) (by omega)
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨c, hc⟩ := exists_sum_bouquetInclusion q x
      rw [hc]
      exact Finset.sum_eq_zero fun i _ => by rw [Subsingleton.elim (c i) 0, map_zero]
  have hbij (j : ℕ) : Bijective (Homology.map ℤ (ιc.comp Φ) j) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Homology.bijective_map_zero ℤ _
    by_cases hjk : j = k
    swap
    · have := hbq j hj hjk
      have := hH j hj hjk
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    subst j
    have hsum (c : Fin r → ℤ) : Homology.map ℤ (ιc.comp Φ) k
        (∑ i, c i • Homology.map ℤ (bouquetInclusion i) k (w i)) = ∑ i, c i • b i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hΦi]
    have hgen (x : Homology ℤ (SphereBouquet r k) k) :
        ∃ c : Fin r → ℤ, x = ∑ i, c i • Homology.map ℤ (bouquetInclusion i) k (w i) := by
      have h : ∃ d : Fin r → Homology ℤ (HandleSphere (k + 1)) k,
          x = ∑ i, Homology.map ℤ (bouquetInclusion i) k (d i) := by
        clear hsum
        subst hp
        exact exists_sum_bouquetInclusion p x
      obtain ⟨d, hd⟩ := h
      have hc (i : Fin r) : ∃ c : ℤ, c • w i = d i :=
        AddSubgroup.mem_zmultiples_iff.1 (hw i ▸ AddSubgroup.mem_top _)
      choose c hc using hc
      refine ⟨c, hd.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
      rw [← hc i, map_zsmul]
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨c, rfl⟩ := hgen x
      rw [hsum] at hx
      have h0 := Fintype.linearIndependent_iff.1 b.linearIndependent c hx
      exact Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_smul]
    · refine ⟨_, (hsum (b.repr y)).trans (b.sum_repr y)⟩
  have hENR : IsEuclideanNeighborhoodRetract W₀ := by
    obtain ⟨N, O, hO, i, q, hq⟩ :=
      Novikov.Fibering.Finiteness.isEuclideanNeighborhoodRetract_compactManifold_halfSpace (M := W)
        (k := n)
    exact ⟨N, O, hO, i.comp (e : C(W₀, W)), (e.symm : C(W, W₀)).comp q, fun x => by
      change e.symm (q (i (e x))) = x
      rw [hq, e.symm_apply_apply]⟩
  let pe : Novikov.Fibering.Whitehead.PullbackCover h₀ (ContinuousMap.id W₀) ≃ₜ
      SphereBouquet r k :=
    { toFun := fun z => z.1.1
      invFun := fun x => ⟨(x, h₀ x), rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl z.2)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk h₀.continuous).subtype_mk _ }
  have : SimplyConnectedSpace
      (Novikov.Fibering.Whitehead.PullbackCover h₀ (ContinuousMap.id W₀)) :=
    pe.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨η, hη⟩ := Novikov.Fibering.Whitehead.exists_homotopyEquiv_of_cover h₀
    (ContinuousMap.id W₀)
    (isLocalHomeomorph_iff_isCoveringMap.1 (Homeomorph.refl W₀).isLocalHomeomorph)
    isEuclideanNeighborhoodRetract_sphereBouquet hENR (by
      refine Novikov.Fibering.ChapterVI.isHomologyIso_of_bijective _ fun j => ?_
      have e1 : Novikov.Fibering.Whitehead.pullbackSnd h₀ (ContinuousMap.id W₀) =
          h₀.comp (pe : C(_, SphereBouquet r k)) := ContinuousMap.ext fun z => z.2.symm
      have hb (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (g : X ≃ₜ Y) :
          Bijective (Homology.map ℤ (g : C(X, Y)) j) :=
        ⟨injective_homology_of_homeomorph g.symm j, fun y =>
          ⟨Homology.map ℤ (g.symm : C(Y, X)) j y, by
            rw [← LinearMap.comp_apply, ← Homology.map_comp,
              show (g : C(X, Y)).comp (g.symm : C(Y, X)) = ContinuousMap.id Y from
                ContinuousMap.ext g.apply_symm_apply, Homology.map_id, LinearMap.id_apply]⟩⟩
      have he : Bijective (Homology.map ℤ (e.symm : C(W, W₀)) j) :=
        ⟨injective_homology_of_homeomorph e j, fun y =>
          ⟨Homology.map ℤ (e : C(W₀, W)) j y, by
            rw [← LinearMap.comp_apply, ← Homology.map_comp,
              show (e.symm : C(W, W₀)).comp (e : C(W₀, W)) = ContinuousMap.id W₀ from
                ContinuousMap.ext e.symm_apply_apply, Homology.map_id, LinearMap.id_apply]⟩⟩
      rw [e1, Homology.map_comp, Homology.map_comp]
      exact (he.comp (hbij j)).comp (hb _ _ pe))
  obtain ⟨q, hq⟩ : ∃ q : C(W, SphereBouquet r k),
      ((ιc.comp Φ).comp q).Homotopic (ContinuousMap.id W) := by
    refine ⟨(η.invFun : C(W₀, SphereBouquet r k)).comp (e.symm : C(W, W₀)), ?_⟩
    have h := ((ContinuousMap.Homotopic.refl (e : C(W₀, W))).comp η.right_inv).comp
      (ContinuousMap.Homotopic.refl (e.symm : C(W, W₀)))
    have e1 : ((e : C(W₀, W)).comp (η.toFun.comp η.invFun)).comp (e.symm : C(W, W₀)) =
        (ιc.comp Φ).comp ((η.invFun : C(W₀, SphereBouquet r k)).comp (e.symm : C(W, W₀))) :=
      ContinuousMap.ext fun x => by
        change e (η.toFun (η.invFun (e.symm x))) = ιc (Φ (η.invFun (e.symm x)))
        rw [hη]
        exact e.apply_symm_apply _
    have e2 : ((e : C(W₀, W)).comp (ContinuousMap.id W₀)).comp (e.symm : C(W, W₀)) =
        ContinuousMap.id W := ContinuousMap.ext e.apply_symm_apply
    rwa [e1, e2] at h
  obtain ⟨N, J, hJ, hJi⟩ := Closing.exists_immersion_codim (n := n) W
  set Q : W → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Closing.tangentProjection J with hQ
  have hQc : Continuous Q := continuous_const.sub
    (Framed.continuous_normalProjection (manifoldModel (n + 1)) hJ hJi)
  have hQi (x : W) : Q x * Q x = Q x :=
    ContinuousLinearMap.ext fun v => (Closing.tangentProjection_properties J hJi x).1 v
  have hQfr : HasFrame (Fin (n + 1) → ℝ) Q := by
    obtain ⟨A, hA⟩ := hasFrame_tangentProjection_comp hV U ι hι hJ hJi
    obtain ⟨H⟩ := hq
    let P : C(I × W, EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
      ⟨fun p => Q (H p), hQc.comp H.continuous⟩
    have h0 : HasFrame (Fin (n + 1) → ℝ) fun y => P (0, y) := by
      refine ⟨fun y => A (Φ (q y)), hA.continuous.comp (Φ.continuous.comp q.continuous),
        fun y => hA.injective _, fun y => ?_⟩
      change range (A (Φ (q y))) = range (Q (H (0, y)))
      rw [H.apply_zero]
      exact hA.range_eq _
    have e1 : (fun y => P (1, y)) = Q := funext fun y => congrArg Q (H.apply_one y)
    exact e1 ▸ HasFrame.of_homotopy P (fun p => hQi _) h0
  obtain ⟨A, hA⟩ := hQfr
  obtain ⟨E⟩ : Nonempty (EuclideanSpace ℝ (Fin (n + 1 + (0 + 1))) ≃L[ℝ]
      (Fin (n + 1) → ℝ) × (Fin (0 + 1) → ℝ)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_fin_fun,
        Module.finrank_fin_fun])
  refine Closing.isParallelizable_of_hasFrame_tangent (s := 0) hn β hJ hJi
    ⟨fun x => ((A x).prodMap (ContinuousLinearMap.id ℝ (Fin (0 + 1) → ℝ))).comp
      (E : EuclideanSpace ℝ (Fin (n + 1 + (0 + 1))) →L[ℝ]
        (Fin (n + 1) → ℝ) × (Fin (0 + 1) → ℝ)), ?_,
      fun x => (hA.injective x |>.prodMap injective_id).comp E.injective, fun x => ?_⟩
  · have h : Continuous fun x => (A x).prodMap (ContinuousLinearMap.id ℝ (Fin (0 + 1) → ℝ)) := by
      have := hA.continuous
      exact (ContinuousLinearMap.prodMapL ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin N))
        (Fin (0 + 1) → ℝ) (Fin (0 + 1) → ℝ)).continuous.comp (this.prodMk continuous_const)
    exact h.clm_comp continuous_const
  · change range (Prod.map (A x) id ∘ E) = range (Prod.map (Q x) id)
    rw [E.surjective.range_comp, Set.range_prodMap, Set.range_prodMap, hA.range_eq x]

end Novikov.HomotopySphere.EvenSurgery
