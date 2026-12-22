module

public import Novikov.WallSurgery.Odd.RelativeHurewicz
public import Novikov.WallSurgery.Odd.TubeChart
public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.WallSurgery.Normal.ImmersionClass
public import Novikov.HomotopySphere.OddSurgery.Representation.Embedding

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover Orientation FramingExtendsIn baseDatum
  sphereSign sphereSplit)
open Novikov.SmoothCobordism (HandleSphere CompactManifold IsSmoothOpenEmbedding SurgeryTube)
open Novikov.HomotopySphere.OddSurgery
open Novikov.HomotopySphere.OddSurgery.Representation (norm_fibreScale_lt
  fibreScale_injective isLocalDiffeomorph_fibreScale isLocalDiffeomorphAt_prodMap_id
  exists_surgeryTube_regularHomotopic_disjoint)

universe u v

section Sign

variable {k : ℕ} {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {M : Type u}
  [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
  {U : UniversalCover π Y} {φ : C(M, Y)}
  [IsManifold (manifoldModel (2 * k + 1)) ∞ M]

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => Fin (2 * k + 1) → ℝ

omit [TopologicalSpace Y] [TopologicalSpace M] in
theorem det_sphereFrame_ne_zero (a : HandleSphere (k + 1)) :
    LinearMap.det (sphereSplit k ∘ₗ (LinearMap.toSpanSingleton ℝ F₁ (a : F₁)).coprod
      (show F₂ →L[ℝ] F₁ from
        mvfderiv (𝓡 k) ((↑) : HandleSphere (k + 1) → F₁) a).toLinearMap) ≠ 0 := by
  have : Fact (finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  set C : F₂ →L[ℝ] F₁ := mvfderiv (𝓡 k) ((↑) : HandleSphere (k + 1) → F₁) a with hC
  set N₀ : (ℝ × F₂) →ₗ[ℝ] (ℝ × F₂) :=
    sphereSplit k ∘ₗ (LinearMap.toSpanSingleton ℝ F₁ (a : F₁)).coprod C.toLinearMap with hN₀
  have hi : Injective N₀ := by
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    have hsplit : Injective (sphereSplit k) := fun x z hxz => by
      refine PiLp.ext fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · exact congrArg Prod.fst hxz
      · exact congrArg (fun q : ℝ × F₂ => q.2 i) hxz
    have h₀ : q.1 • (a : F₁) + C q.2 = 0 := (map_eq_zero_iff _ hsplit).1 hq
    have horth : inner ℝ (a : F₁) (C q.2) = 0 := by
      have hm : C q.2 ∈ (ℝ ∙ (a : F₁))ᗮ := by
        have hr := range_mvfderiv_subtypeVal (n := k) a
        exact (SetLike.ext_iff.1 hr (C q.2)).1 ⟨q.2, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hm
    have hna : inner ℝ (a : F₁) (a : F₁) = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 a.2, one_pow]
    have h1 : q.1 = 0 := by
      have h2 := congrArg (fun z : F₁ => inner ℝ (a : F₁) z) h₀
      simpa only [inner_add_right, inner_smul_right, horth, hna, mul_one, add_zero,
        inner_zero_right] using h2
    rw [h1, zero_smul, zero_add] at h₀
    have h2 : q.2 = 0 := injective_mvfderiv_subtypeVal_sphere (n := k) a
      (h₀.trans (map_zero _).symm)
    exact Prod.ext h1 h2
  exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective N₀
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hi⟩)).ne_zero

theorem tubeSign_eq_tubeSign (hk : 1 ≤ k) (o : Orientation (manifoldModel (2 * k + 1)) w U φ)
    (f : FramedTube U φ k)
    (hf : IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (f p).1.1) (a b : HandleSphere (k + 1)) :
    tubeSign o (oddCoordinates k) f a = tubeSign o (oddCoordinates k) f b := by
  have : Fact (finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨c, hca, hcb⟩ : ∃ c : HandleSphere (k + 1), a ≠ -c ∧ b ≠ -c := by
    have hc : IsPreconnected (sphere (0 : F₁) 1) := by
      refine (isConnected_sphere ?_ 0 zero_le_one).isPreconnected
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.succ_lt_succ hk
    have hinf : (sphere (0 : F₁) 1).Infinite := by
      refine hc.infinite_of_nontrivial ⟨a.1, a.2, (-a).1, (-a).2, fun h => ?_⟩
      exact ne_neg_of_mem_unit_sphere ℝ a (Subtype.ext h)
    have : Infinite (HandleSphere (k + 1)) := hinf.to_subtype
    obtain ⟨c, hc⟩ := (Set.toFinite {-a, -b}).exists_notMem
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hc
    exact ⟨c, fun h => hc.1 (by rw [h, neg_neg]), fun h => hc.2 (by rw [h, neg_neg])⟩
  set χ := extChartAt (𝓡 k) c with hχ
  have htgt : χ.target = univ := by
    rw [hχ, extChartAt_target]
    change _ ∩ range (id : F₂ → F₂) = univ
    rw [range_id, inter_univ]
    change (stereographic' k (-c)).target = univ
    exact stereographic'_target _
  have hsrc : ∀ d : HandleSphere (k + 1), d ≠ -c → d ∈ χ.source := fun d hd => by
    rw [hχ, extChartAt_source]
    change d ∈ (stereographic' k (-c)).source
    rw [stereographic'_source]
    exact hd
  set σ : F₂ → HandleSphere (k + 1) := ⇑χ.symm with hσ
  have hσs : ContMDiff (𝓡 k) (𝓡 k) ∞ σ := by
    rw [← contMDiffOn_univ, ← htgt]
    exact contMDiffOn_extChartAt_symm c
  have hσd : ∀ y : F₂, (show F₂ →L[ℝ] F₂ from mfderiv (𝓡 k) (𝓡 k) σ y).IsInvertible := by
    intro y
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 k) (x := c) (y := y)
      (by rw [← hχ, htgt]; exact mem_univ _)
    have e : range (𝓡 k) = univ := (𝓡 k).range_eq_univ
    rw [e, mfderivWithin_univ] at h
    exact h
  set Q := (splitTube k).toContinuousLinearEquiv with hQ
  set ψ : V → HandleSphere (k + 1) × F₁ := fun y => (σ (Q y).1, (Q y).2) with hψ
  have hψs : ContMDiff 𝓘(ℝ, V) (tubeModel (k + 1) k) ∞ ψ :=
    (hσs.comp (contDiff_fst.comp Q.contDiff).contMDiff).prodMk
      (contDiff_snd.comp Q.contDiff).contMDiff
  set g : HandleSphere (k + 1) × F₁ → M := fun p => (f p).1.1 with hg
  have hψd : ∀ (y h : V), mfderiv 𝓘(ℝ, V) (tubeModel (k + 1) k) ψ y h =
      ((show F₂ →L[ℝ] F₂ from mfderiv (𝓡 k) (𝓡 k) σ (Q y).1) (Q h).1, (Q h).2) := by
    intro y h
    have h₁ : HasMFDerivAt 𝓘(ℝ, V) (𝓡 k) (fun y => σ (Q y).1) y
        ((mfderiv (𝓡 k) (𝓡 k) σ (Q y).1).comp
          ((ContinuousLinearMap.fst ℝ F₂ F₁).comp (Q : V →L[ℝ] F₂ × F₁))) :=
      ((hσs.mdifferentiableAt (by simp)).hasMFDerivAt).comp y
        ((ContinuousLinearMap.fst ℝ F₂ F₁).comp (Q : V →L[ℝ] F₂ × F₁)).hasFDerivAt.hasMFDerivAt
    have h₂ : HasMFDerivAt 𝓘(ℝ, V) (𝓡 (k + 1)) (fun y => (Q y).2) y
        ((ContinuousLinearMap.snd ℝ F₂ F₁).comp (Q : V →L[ℝ] F₂ × F₁)) :=
      ((ContinuousLinearMap.snd ℝ F₂ F₁).comp
        (Q : V →L[ℝ] F₂ × F₁)).hasFDerivAt.hasMFDerivAt
    exact DFunLike.congr_fun (h₁.prodMk h₂).mfderiv h
  have hfd : ∀ y, mfderiv 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) (g ∘ ψ) y =
      (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) g (ψ y)).comp
        (mfderiv 𝓘(ℝ, V) (tubeModel (k + 1) k) ψ y) := fun y =>
    mfderiv_comp y (hf.contMDiff.mdifferentiableAt (by simp))
      (hψs.mdifferentiableAt (by simp))
  have hG : IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ (g ∘ ψ) := by
    refine isLocalDiffeomorph_of_bijective_mfderiv (hf.contMDiff.comp hψs) (fun y => ?_)
      fun y => ((hf (ψ y)).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
    have hψb : Bijective (mfderiv 𝓘(ℝ, V) (tubeModel (k + 1) k) ψ y) := by
      obtain ⟨E, hE⟩ := hσd (Q y).1
      have e : ⇑(mfderiv 𝓘(ℝ, V) (tubeModel (k + 1) k) ψ y) =
          Prod.map E id ∘ Q := funext fun h => by
        refine (hψd y h).trans (Prod.ext ?_ rfl)
        exact (DFunLike.congr_fun hE (Q h).1).symm
      change Bijective ⇑(mfderiv 𝓘(ℝ, V) (tubeModel (k + 1) k) ψ y)
      rw [e]
      exact (E.bijective.prodMap bijective_id).comp Q.bijective
    have hgb : Bijective (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) g (ψ y)) :=
      ((hf (ψ y)).mfderivToContinuousLinearEquiv (by simp)).bijective
    change Bijective ⇑(mfderiv 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) (g ∘ ψ) y)
    rw [hfd]
    exact hgb.comp hψb
  set G : C(V, M) := ⟨g ∘ ψ, hG.contMDiff.continuous⟩ with hGdef
  set lam : C(V, Cover U φ) := f.comp ⟨ψ, hψs.continuous⟩ with hlam
  set h : F₂ → F₁ := fun y => (σ y : F₁) with hh
  have hhs : ContDiff ℝ ∞ h := (contMDiff_coe_sphere.comp hσs).contDiff
  set N : F₂ → (ℝ × F₂) →L[ℝ] (ℝ × F₂) := fun y =>
    (sphereSplit k).toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ ℝ F₂).smulRight (h y) +
        (fderiv ℝ h y).comp (ContinuousLinearMap.snd ℝ ℝ F₂)) with hN
  have hNc : Continuous fun y => (N y).det := by
    refine ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp ?_)
    exact (isBoundedBilinearMap_smulRight.continuous.comp
      (continuous_const.prodMk hhs.continuous)).add
      ((hhs.continuous_fderiv (by simp)).clm_comp continuous_const)
  set T : V ≃ₗ[ℝ] F₂ × F₁ :=
    (oddCoordinates k).symm.toLinearEquiv.trans (tubeSplitEquiv k).toLinearEquiv with hT
  set κ : F₂ × F₁ →ₗ[ℝ] F₂ × F₁ := Q.toLinearEquiv.toLinearMap ∘ₗ T.symm.toLinearMap with hκ
  have key : ∀ y : F₂, tubeSign o (oddCoordinates k) f (σ y) *
        (SignType.sign (LinearMap.det κ) : ℤ) =
      (o.sign (lam (Q.symm (y, 0))) : ℤ) *
        (SignType.sign (LinearMap.det (chartDeriv G (Q.symm (y, 0))).toLinearMap) : ℤ) *
          (SignType.sign (N y).det : ℤ) ∧ (N y).det ≠ 0 := by
    intro y
    set p : V := Q.symm (y, 0) with hp
    have hQp : Q p = (y, 0) := Q.apply_symm_apply _
    have hψp : ψ p = (σ y, 0) := by
      change (σ (Q p).1, (Q p).2) = _
      rw [hQp]
    set S : F₂ →L[ℝ] F₂ := mfderiv (𝓡 k) (𝓡 k) σ y with hS
    set D : F₂ × F₁ →L[ℝ] V :=
      mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) g (σ y, 0) with hD
    set C : F₂ →L[ℝ] F₁ := mvfderiv (𝓡 k) ((↑) : HandleSphere (k + 1) → F₁) (σ y) with hC
    set N₀ : (ℝ × F₂) →ₗ[ℝ] (ℝ × F₂) := sphereSplit k ∘ₗ
      (LinearMap.toSpanSingleton ℝ F₁ (σ y : F₁)).coprod C.toLinearMap with hN₀
    have hsphere : sphereSign k (σ y) = (SignType.sign (LinearMap.det N₀) : ℤ) := rfl
    have hfderiv : fderiv ℝ h y = C.comp S := by
      have h₁ := mfderiv_comp y (I' := 𝓡 k)
        ((contMDiff_coe_sphere (n := k) (E := F₁) (m := ∞)).mdifferentiableAt (by simp))
        (hσs.mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 k) (𝓡 k) σ y)
      rw [mfderiv_eq_fderiv] at h₁
      exact h₁
    have hNN : (N y).toLinearMap = N₀ ∘ₗ LinearMap.id.prodMap S.toLinearMap := by
      refine LinearMap.ext fun q => ?_
      change sphereSplit k (q.1 • h y + fderiv ℝ h y q.2) =
        sphereSplit k (q.1 • (σ y : F₁) + C (S q.2))
      rw [hfderiv]
      rfl
    have hdetN : (N y).det = LinearMap.det N₀ * LinearMap.det S.toLinearMap := by
      change LinearMap.det (N y).toLinearMap = _
      rw [hNN, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    have hcd : (chartDeriv G p).toLinearMap =
        D.toLinearMap ∘ₗ S.toLinearMap.prodMap LinearMap.id ∘ₗ Q.toLinearEquiv.toLinearMap := by
      refine LinearMap.ext fun q => ?_
      change mfderiv 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) (g ∘ ψ) p q = _
      rw [hfd]
      change mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) g (ψ p)
        (mfderiv 𝓘(ℝ, V) (tubeModel (k + 1) k) ψ p q) = _
      rw [hψd, hψp, hQp]
      rfl
    set TD : F₂ × F₁ →ₗ[ℝ] F₂ × F₁ := T.toLinearMap ∘ₗ D.toLinearMap with hTD
    have hdet : LinearMap.det (chartDeriv G p).toLinearMap =
        LinearMap.det TD * LinearMap.det S.toLinearMap * LinearMap.det κ := by
      have e : T.conj (chartDeriv G p).toLinearMap =
          TD ∘ₗ S.toLinearMap.prodMap LinearMap.id ∘ₗ κ := by
        rw [hcd]
        rfl
      have h₁ : LinearMap.det (T.conj (chartDeriv G p).toLinearMap) =
          LinearMap.det (chartDeriv G p).toLinearMap := LinearMap.det_conj _ T
      rw [← h₁, e, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_prodMap,
        LinearMap.det_id, mul_one, mul_assoc]
    have hne : LinearMap.det (chartDeriv G p).toLinearMap ≠ 0 := det_chartDeriv_ne_zero hG p
    have hSne : LinearMap.det S.toLinearMap ≠ 0 := by
      rw [hdet] at hne
      exact right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hN₀ne : LinearMap.det N₀ ≠ 0 := det_sphereFrame_ne_zero (σ y)
    refine ⟨?_, hdetN ▸ mul_ne_zero hN₀ne hSne⟩
    have hpt : lam p = f (σ y, 0) := congrArg f hψp
    have hsq : ∀ r : ℝ, r ≠ 0 → (SignType.sign r : ℤ) * (SignType.sign r : ℤ) = 1 := by
      intro r hr
      rcases hr.lt_or_gt with hr | hr
      · rw [sign_neg hr]
        rfl
      · rw [sign_pos hr]
        rfl
    have hκne : LinearMap.det κ ≠ 0 := by
      rw [hdet] at hne
      exact right_ne_zero_of_mul hne
    have htube : tubeSign o (oddCoordinates k) f (σ y) =
        (o.sign (f (σ y, 0)) : ℤ) * (SignType.sign (LinearMap.det N₀) : ℤ) *
          (SignType.sign (LinearMap.det TD) : ℤ) := rfl
    rw [htube, hpt, hdet, hdetN]
    simp only [sign_mul, SignType.coe_mul]
    linear_combination (-((o.sign (f (σ y, 0)) : ℤ) * (SignType.sign (LinearMap.det N₀) : ℤ) *
      (SignType.sign (LinearMap.det TD) : ℤ) * (SignType.sign (LinearMap.det κ) : ℤ))) *
      hsq _ hSne
  have hconst : ∀ y y' : F₂, tubeSign o (oddCoordinates k) f (σ y) =
      tubeSign o (oddCoordinates k) f (σ y') := by
    intro y y'
    have hsgn : SignType.sign (N y).det = SignType.sign (N y').det := by
      have no : ∀ z z' : F₂, (N z).det < 0 → 0 < (N z').det → False := fun z z' h₁ h₂ => by
        obtain ⟨m, hm⟩ := mem_range_of_exists_le_of_exists_ge hNc ⟨z, h₁.le⟩ ⟨z', h₂.le⟩
        exact (key m).2 hm
      rcases (key y).2.lt_or_gt with h₁ | h₁ <;> rcases (key y').2.lt_or_gt with h₂ | h₂
      · rw [sign_neg h₁, sign_neg h₂]
      · exact (no y y' h₁ h₂).elim
      · exact (no y' y h₂ h₁).elim
      · rw [sign_pos h₁, sign_pos h₂]
    have hκne : (SignType.sign (LinearMap.det κ) : ℤ) ≠ 0 := by
      have h₁ : LinearMap.det κ ≠ 0 := by
        have e : κ = (T.symm.trans Q.toLinearEquiv : (F₂ × F₁) ≃ₗ[ℝ] (F₂ × F₁)).toLinearMap := rfl
        rw [e]
        exact (LinearEquiv.isUnit_det' _).ne_zero
      rcases h₁.lt_or_gt with h | h
      · rw [sign_neg h]
        decide
      · rw [sign_pos h]
        decide
    refine mul_right_cancel₀ hκne ?_
    rw [(key y).1, (key y').1, hsgn,
      chartSign_eq hG lam (fun _ => rfl) o (Q.symm (y, 0)) (Q.symm (y', 0))]
  have ha : σ (χ a) = a := χ.left_inv (hsrc a hca)
  have hb : σ (χ b) = b := χ.left_inv (hsrc b hcb)
  rw [← ha, ← hb]
  exact hconst _ _

end Sign

section Fibre

variable {k s : ℕ} {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
  [IsManifold (manifoldModel (2 * k + 1)) ∞ M] {U : UniversalCover π Y} {φ : C(M, Y)}
  {ξ : ProjectionBundle Y}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => Fin (2 * k + 1) → ℝ

omit [IsManifold (manifoldModel (2 * k + 1)) ∞ M] in
theorem mfderiv_comp_fibreMap (g : HandleSphere (k + 1) × F₁ → M)
    (hg : ContMDiff (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞ g)
    (R : F₁ ≃ₗᵢ[ℝ] F₁) (ρ : F₁ → F₁) (hρ : HasFDerivAt ρ
      (R.toContinuousLinearEquiv : F₁ →L[ℝ] F₁) 0) (hρ0 : ρ 0 = 0)
    (a : HandleSphere (k + 1)) (v : F₂) (e : F₁) :
    mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) (g ∘ Prod.map id ρ) (a, 0)
        (v, e) =
      mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) g (a, 0) (v, R e) := by
  have hρm : HasMFDerivAt (𝓡 (k + 1)) (𝓡 (k + 1)) ρ 0
      (R.toContinuousLinearEquiv : F₁ →L[ℝ] F₁) := hρ.hasMFDerivAt
  have hq := (hasMFDerivAt_id (I := 𝓡 (k + 1 - 1)) a).prodMap (p := (a, 0)) hρm
  have h₀ : (Prod.map id ρ) (a, (0 : F₁)) = (a, (0 : F₁)) := Prod.ext rfl hρ0
  have hgd : HasMFDerivAt (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) g
      ((Prod.map id ρ) (a, (0 : F₁)))
      (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) g (a, 0)) := by
    rw [h₀]
    exact (hg.mdifferentiableAt (by simp)).hasMFDerivAt
  refine (DFunLike.congr_fun (hgd.comp (a, 0) hq).mfderiv (v, e)).trans ?_
  change mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) g (a, 0)
    (mfderiv (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) id a v,
      mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) ρ 0 e) = _
  rw [mfderiv_id, hρm.mfderiv]
  rfl

theorem framingExtendsIn_comp_fibreMap
    (F : StableFraming (manifoldModel (2 * k + 1)) (ξ.pullback φ) s)
    (g : HandleSphere (k + 1) × F₁ → M)
    (hg : ContMDiff (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞ g)
    (R : F₁ ≃ₗᵢ[ℝ] F₁) (ρ : F₁ → F₁) (hρ : HasFDerivAt ρ
      (R.toContinuousLinearEquiv : F₁ →L[ℝ] F₁) 0) (hρ0 : ρ 0 = 0)
    (β : C(closedBall (0 : F₁) 1, Y)) (h : FramingExtendsIn F g β) :
    FramingExtendsIn F (g ∘ Prod.map id ρ) β := by
  obtain ⟨j, Φ, hc, hp, hb, he⟩ := h
  let RR := (R.toContinuousLinearEquiv : F₁ →L[ℝ] F₁)
  let L : ((F₁ × F₁) × (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)) →L[ℝ]
      ((F₁ × F₁) × (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)) :=
    ((ContinuousLinearMap.id ℝ F₁).prodMap RR).prodMap
      (ContinuousLinearMap.id ℝ ((Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)))
  refine ⟨j, fun x => (Φ x).comp L, hc.clm_comp continuous_const,
    fun x h w c => hp x (h.1, R h.2) w c, fun x => ?_, fun z v r e w c => ?_⟩
  · have hL : BijOn L {p | ξ.proj (β x) p.2.1 = p.2.1} {p | ξ.proj (β x) p.2.1 = p.2.1} := by
      let inv : ((F₁ × F₁) × (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)) →
          ((F₁ × F₁) × (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ)) :=
        fun q => ((q.1.1, R.symm q.1.2), q.2)
      have h₁ : ∀ q, inv (L q) = q := fun q =>
        Prod.ext (Prod.ext rfl (R.symm_apply_apply _)) rfl
      have h₂ : ∀ q, L (inv q) = q := fun q =>
        Prod.ext (Prod.ext rfl (R.apply_symm_apply _)) rfl
      refine ⟨fun q hq => hq, fun a _ b _ hab => ?_, fun q hq => ⟨inv q, hq, h₂ q⟩⟩
      rw [← h₁ a, ← h₁ b, hab]
    exact (hb x).comp hL
  intro y
  have hy : y = F.toFun (g (z, 0))
      (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) g (z, 0) (v, R e), w,
        fun i => c (Fin.castAdd j i)) := by
    have h0 : (g ∘ Prod.map id ρ) (z, 0) = g (z, 0) :=
      congrArg g (Prod.ext rfl hρ0)
    dsimp only [y]
    rw [h0]
    exact congrArg (fun q => F.toFun (g (z, 0)) (q, w, fun i => c (Fin.castAdd j i)))
      (mfderiv_comp_fibreMap g hg R ρ hρ hρ0 z v e)
  rw [hy]
  exact he z v r (R e) w c

omit [IsManifold (manifoldModel (2 * k + 1)) ∞ M] in
theorem tubeSign_comp_fibreMap (o : Orientation (manifoldModel (2 * k + 1)) w U φ)
    (f : FramedTube U φ k)
    (hf : ContMDiff (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞ fun p => (f p).1.1)
    (R : F₁ ≃ₗᵢ[ℝ] F₁) (ρ : C(F₁, F₁)) (hρ : HasFDerivAt ρ
      (R.toContinuousLinearEquiv : F₁ →L[ℝ] F₁) 0) (hρ0 : ρ 0 = 0)
    (a : HandleSphere (k + 1)) :
    tubeSign o (oddCoordinates k) (f.comp ((ContinuousMap.id _).prodMap ρ)) a =
      tubeSign o (oddCoordinates k) f a *
        (SignType.sign (LinearMap.det (R.toLinearEquiv : F₁ →ₗ[ℝ] F₁)) : ℤ) := by
  set D : F₂ × F₁ →L[ℝ] V :=
    mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) (fun p => (f p).1.1) (a, 0) with hD
  set D' : F₂ × F₁ →L[ℝ] V :=
    mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
      (fun p => ((f.comp ((ContinuousMap.id _).prodMap ρ)) p).1.1) (a, 0) with hD'
  set T : V →ₗ[ℝ] F₂ × F₁ :=
    tubeSplit k ∘ₗ (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap with hT
  have h : (T ∘ₗ D'.toLinearMap) = (T ∘ₗ D.toLinearMap) ∘ₗ
      (LinearMap.id : F₂ →ₗ[ℝ] F₂).prodMap (R.toLinearEquiv : F₁ →ₗ[ℝ] F₁) := by
    refine LinearMap.ext fun q => congrArg T ?_
    exact mfderiv_comp_fibreMap (fun p => (f p).1.1) hf R ρ hρ hρ0 a q.1 q.2
  have hdet : LinearMap.det (T ∘ₗ D'.toLinearMap) = LinearMap.det (T ∘ₗ D.toLinearMap) *
      LinearMap.det (R.toLinearEquiv : F₁ →ₗ[ℝ] F₁) := by
    rw [h, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  have hpt : (f.comp ((ContinuousMap.id _).prodMap ρ)) (a, 0) = f (a, 0) :=
    congrArg f (Prod.ext rfl hρ0)
  change (o.sign ((f.comp ((ContinuousMap.id _).prodMap ρ)) (a, 0)) : ℤ) * sphereSign k a *
      (SignType.sign (LinearMap.det (T ∘ₗ D'.toLinearMap)) : ℤ) =
    (o.sign (f (a, 0)) : ℤ) * sphereSign k a *
      (SignType.sign (LinearMap.det (T ∘ₗ D.toLinearMap)) : ℤ) * _
  rw [hpt, hdet, sign_mul, SignType.coe_mul]
  ring

theorem hasFDerivAt_fibreScale_zero {m : ℕ} (c : ℝ) :
    HasFDerivAt (Representation.fibreScale (m := m) c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) 0 := by
  have h : DifferentiableAt ℝ
      (fun v : EuclideanSpace ℝ (Fin m) => (Real.sqrt (1 + c ^ 2 * ‖v‖ ^ 2))⁻¹) 0 := by
    have h₁ : DifferentiableAt ℝ
        (fun v : EuclideanSpace ℝ (Fin m) => 1 + c ^ 2 * ‖v‖ ^ 2) 0 :=
      (differentiableAt_const _).add
        ((differentiableAt_id.norm_sq ℝ).const_mul _)
    have h₂ : (1 + c ^ 2 * ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2) ≠ 0 := by
      rw [norm_zero]
      norm_num
    exact (h₁.sqrt h₂).inv
      (Novikov.HomotopySphere.OddSurgery.Representation.sqrt_fibreScale_pos c 0).ne'
  have h' := h.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin m)))
  refine h'.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp

end Fibre

theorem small_of_finite_cwComplex (Y : Type v) [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)] : Small.{0} Y := by
  have : ∀ n, Finite (RelCWComplex.cell (univ : Set Y) n) := fun n =>
    RelCWComplex.FiniteType.finite_cell n
  refine small_of_surjective
    (f := fun p : Σ n, RelCWComplex.cell (univ : Set Y) n × (Fin n → ℝ) =>
      RelCWComplex.map (C := (univ : Set Y)) p.1 p.2.1 p.2.2) fun y => ?_
  have h : y ∈ ⋃ (n : ℕ) (i : RelCWComplex.cell (univ : Set Y) n),
      RelCWComplex.closedCell n i := by
    rw [CWComplex.union]
    exact mem_univ y
  obtain ⟨n, hn⟩ := mem_iUnion.1 h
  obtain ⟨i, x, -, hx⟩ := mem_iUnion.1 hn
  exact ⟨⟨n, i, x⟩, hx⟩

theorem exists_tubeSystem_of_immersed {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v}
    [TopologicalSpace Y] {A : Set Y} {U : UniversalCover π Y}
    {ξ : ProjectionBundle Y} {j : ℕ} {z : Chains ℤ U.space (2 * (j + 1) + 1)} {ι : Type*}
    [Finite ι] (hk : 2 ≤ j + 1) (P : DegreeOneNormalMap.{u} w U A ξ (j + 1) z)
    (α : ι → SphereDatum (Cover.map U P.map) (j + 1 + 1))
    (T : ι → HandleSphere (j + 1 + 1) × EuclideanSpace ℝ (Fin (j + 1 + 1)) → P.manifold)
    (hTo : ∀ i, IsOpenEmbedding (T i))
    (hTc : ∀ i, InImmersionClass P.framing (baseDatum (α i)) (T i))
    (hd : ∀ i l, i ≠ l → ∀ x y, T i (x, 0) ≠ T l (y, 0)) :
    ∃ (f : ι → FramedTube U P.map (j + 1)), P.IsTubeSystem f ∧
      (∀ i, coreClass f i = sphereImage (α i).sphere) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∃ R : EuclideanSpace ℝ (Fin (j + 1 + 1)) ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ (Fin (j + 1 + 1)),
        ∀ p, (f i p).1.1 = T i (p.1, R (Representation.fibreScale ε⁻¹ p.2)) := by
  have hTl (i : ι) : IsLocalDiffeomorph (tubeModel (j + 1 + 1) (j + 1))
      (manifoldModel (2 * (j + 1) + 1)) ∞ (T i) := (hTc i).1
  have : CompactSpace (HandleSphere (j + 1 + 1)) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have shrink : ∃ ε : ℝ, 0 < ε ∧ Pairwise fun i l => Disjoint
      (T i '' (univ ×ˢ ball 0 ε)) (T l '' (univ ×ˢ ball 0 ε)) := by
    let K : ι → Set P.manifold := fun i => range fun x => T i (x, 0)
    have hK (i : ι) : IsCompact (K i) :=
      isCompact_range ((hTo i).continuous.comp (continuous_id.prodMk continuous_const))
    have hKd : Pairwise (Disjoint on K) := fun i l hil => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact hd i l hil x y hy.symm
    have sep : ∃ O : ι → Set P.manifold, (∀ i, IsOpen (O i) ∧ K i ⊆ O i) ∧
        Pairwise (Disjoint on O) := by
      have pair : ∀ i l : ι, ∃ a b : Set P.manifold, IsOpen a ∧ IsOpen b ∧ K i ⊆ a ∧
          K l ⊆ b ∧ (i ≠ l → Disjoint a b) := by
        intro i l
        by_cases h : i = l
        · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
            fun hne => (hne h).elim⟩
        · obtain ⟨a, b, ha, hb, hKa, hKb, hab⟩ :=
            SeparatedNhds.of_isCompact_isCompact (hK i) (hK l) (hKd h)
          exact ⟨a, b, ha, hb, hKa, hKb, fun _ => hab⟩
      choose a b ha hb hKa hKb hab using pair
      refine ⟨fun i => ⋂ l, a i l ∩ b l i, fun i =>
        ⟨isOpen_iInter_of_finite fun l => (ha i l).inter (hb l i),
          subset_iInter fun l => subset_inter (hKa i l) (hKb l i)⟩, fun i l hil => ?_⟩
      exact (hab i l hil).mono ((iInter_subset _ l).trans inter_subset_left)
        ((iInter_subset _ i).trans inter_subset_right)
    obtain ⟨O, hO, hOd⟩ := sep
    have near : ∀ᶠ y : EuclideanSpace ℝ (Fin (j + 1 + 1)) in 𝓝 0,
        ∀ i x, T i (x, y) ∈ O i := by
      refine eventually_all.2 fun i => ?_
      have h := (isCompact_univ (X := HandleSphere (j + 1 + 1))).eventually_forall_of_forall_eventually
        (x₀ := (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))))
        (P := fun y x => T i (x, y) ∈ O i) fun x _ => by
          have hc : Continuous fun q : EuclideanSpace ℝ (Fin (j + 1 + 1)) ×
              HandleSphere (j + 1 + 1) => T i (q.2, q.1) :=
            (hTo i).continuous.comp (continuous_snd.prodMk continuous_fst)
          exact hc.continuousAt.preimage_mem_nhds
            ((hO i).1.mem_nhds ((hO i).2 ⟨x, rfl⟩))
      exact h.mono fun y hy x => hy x (mem_univ x)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 near
    refine ⟨ε, hε, fun i l hil => (hOd hil).mono ?_ ?_⟩
    · rintro _ ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩
      exact hball y hy i x
    · rintro _ ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩
      exact hball y hy l x
  obtain ⟨ε, hε, hdisj⟩ := shrink
  have final : ∀ i, ∃ f : FramedTube U P.map (j + 1),
      IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates (j + 1)) f ∧
      (range fun p => (f p).1.1) ⊆ T i '' (univ ×ˢ ball 0 ε) ∧
      sphereImage (f.comp (coreSphere (j + 1))) = sphereImage (α i).sphere ∧
      ∃ R : EuclideanSpace ℝ (Fin (j + 1 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (j + 1 + 1)),
        ∀ p, (f p).1.1 = T i (p.1, R (Representation.fibreScale ε⁻¹ p.2)) := by
    intro i
    obtain ⟨-, β, ⟨S, D, hS0, hS1, -, -, -⟩, hβ, hF⟩ := hTc i
    have cov : IsCoveringMap (Cover.base U P.map) :=
      (Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base U P.map).isCoveringMap
    have hS0' : ∀ x, S (0, x) = Cover.base U P.map ((α i).sphere x) := hS0
    let Γ := cov.liftHomotopy S (α i).sphere hS0'
    have hΓ : ∀ q, Cover.base U P.map (Γ q) = S q := fun q =>
      congrFun (cov.liftHomotopy_lifts S (α i).sphere hS0') q
    have hΓ0 : ∀ x, Γ (0, x) = (α i).sphere x := fun x =>
      cov.liftHomotopy_zero S (α i).sphere hS0' x
    let γ : C(HandleSphere (j + 1 + 1), Cover U P.map) :=
      Γ.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
    have hγ : ∀ x, Cover.base U P.map (γ x) = T i (x, 0) := fun x =>
      (hΓ (1, x)).trans ((hS1 x).trans (hβ x))
    have hclass : sphereImage γ = sphereImage (α i).sphere := by
      have h : (α i).sphere.Homotopic γ :=
        ⟨⟨Γ, hΓ0, fun _ => rfl⟩⟩
      exact (LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ h (j + 1))
        (Novikov.WallSurgery.Even.sphereClass (j + 1))).symm
    let H : C(unitInterval × (HandleSphere (j + 1 + 1) × EuclideanSpace ℝ (Fin (j + 1 + 1))),
        P.manifold) :=
      ⟨fun q => T i (q.2.1, (q.1 : ℝ) • q.2.2), (hTo i).continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_snd.comp continuous_snd)))⟩
    let γ' : C(HandleSphere (j + 1 + 1) × EuclideanSpace ℝ (Fin (j + 1 + 1)),
        Cover U P.map) := γ.comp ContinuousMap.fst
    have hH0 : ∀ p, H (0, p) = Cover.base U P.map (γ' p) := fun p => by
      change T i (p.1, ((0 : unitInterval) : ℝ) • p.2) = _
      rw [Set.Icc.coe_zero, zero_smul]
      exact (hγ p.1).symm
    let Λ := cov.liftHomotopy H γ' hH0
    let f₀ : FramedTube U P.map (j + 1) :=
      Λ.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
    have hf₀ : (fun p => (f₀ p).1.1) = T i := funext fun p => by
      refine (congrFun (cov.liftHomotopy_lifts H γ' hH0) (1, p)).trans ?_
      change T i (p.1, ((1 : unitInterval) : ℝ) • p.2) = T i p
      rw [Set.Icc.coe_one, one_smul]
    have hf₀c : ∀ x, f₀ (x, 0) = γ x := fun x => by
      have h : (fun t => Λ (t, (x, 0))) = fun _ => γ x := by
        refine cov.eq_of_comp_eq (Λ.continuous.comp (continuous_id.prodMk continuous_const))
          continuous_const (funext fun t => ?_) 0 (cov.liftHomotopy_zero H γ' hH0 (x, 0))
        refine (congrFun (cov.liftHomotopy_lifts H γ' hH0) (t, (x, 0))).trans ?_
        change T i (x, (t : ℝ) • (0 : EuclideanSpace ℝ (Fin (j + 1 + 1)))) =
          Cover.base U P.map (γ x)
        rw [smul_zero]
        exact (hγ x).symm
      exact congrFun h 1
    have hf₀l : IsLocalDiffeomorph (tubeModel (j + 1 + 1) (j + 1))
        (manifoldModel (2 * (j + 1) + 1)) ∞ fun p => (f₀ p).1.1 := hf₀ ▸ hTl i
    have sgn : ∃ R : EuclideanSpace ℝ (Fin (j + 1 + 1)) ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ (Fin (j + 1 + 1)),
        ∀ a, tubeSign P.degreeOne.orientation (oddCoordinates (j + 1)) f₀ a *
          (SignType.sign (LinearMap.det (R.toLinearEquiv :
            EuclideanSpace ℝ (Fin (j + 1 + 1)) →ₗ[ℝ] _)) : ℤ) = 1 := by
      have unit : ∀ a, tubeSign P.degreeOne.orientation (oddCoordinates (j + 1)) f₀ a = 1 ∨
          tubeSign P.degreeOne.orientation (oddCoordinates (j + 1)) f₀ a = -1 := by
        intro a
        have hdet : LinearMap.det (tubeSplit (j + 1) ∘ₗ
            (oddCoordinates (j + 1)).symm.toContinuousLinearMap.toLinearMap ∘ₗ
            (mfderiv (tubeModel (j + 1 + 1) (j + 1)) (manifoldModel (2 * (j + 1) + 1))
              (fun p => (f₀ p).1.1) (a, 0)).toLinearMap) ≠ 0 := by
          let E := (hf₀l (a, 0)).mfderivToContinuousLinearEquiv (by simp)
          let T₁ := (oddCoordinates (j + 1)).symm.toLinearEquiv.trans
            (tubeSplitEquiv (j + 1)).toLinearEquiv
          exact (LinearEquiv.isUnit_det' (E.toLinearEquiv.trans T₁)).ne_zero
        have hsgn : ∀ r : ℝ, r ≠ 0 →
            (SignType.sign r : ℤ) = 1 ∨ (SignType.sign r : ℤ) = -1 := by
          intro r hr
          rcases hr.lt_or_gt with hr | hr
          · rw [sign_neg hr]
            exact Or.inr rfl
          · rw [sign_pos hr]
            exact Or.inl rfl
        have key : ∀ x y z : ℤ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (z = 1 ∨ z = -1) →
            x * y * z = 1 ∨ x * y * z = -1 := by
          rintro x y z (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> decide
        refine key _ _ _ ?_ (hsgn _ (det_sphereFrame_ne_zero a)) (hsgn _ hdet)
        rcases Int.units_eq_one_or (P.degreeOne.orientation.sign (f₀ (a, 0))) with h | h
        · exact Or.inl (by rw [h]; rfl)
        · exact Or.inr (by rw [h]; rfl)
      have const := fun a => tubeSign_eq_tubeSign (by omega : 1 ≤ j + 1)
        P.degreeOne.orientation f₀ hf₀l a (basePoint (j + 1))
      rcases unit (basePoint (j + 1)) with h | h
      · refine ⟨LinearIsometryEquiv.refl ℝ _, fun a => ?_⟩
        have e : ((LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (j + 1 + 1)))).toLinearEquiv :
            EuclideanSpace ℝ (Fin (j + 1 + 1)) →ₗ[ℝ] _) = LinearMap.id := rfl
        rw [const a, h, e, LinearMap.det_id, sign_one]
        rfl
      · refine ⟨lastReflection (j + 1), fun a => ?_⟩
        rw [const a, h, det_lastReflection, sign_neg (by norm_num : (-1 : ℝ) < 0)]
        rfl
    obtain ⟨R, hR⟩ := sgn
    let ρ : C(EuclideanSpace ℝ (Fin (j + 1 + 1)), EuclideanSpace ℝ (Fin (j + 1 + 1))) :=
      ⟨fun y => R (Representation.fibreScale ε⁻¹ y), R.continuous.comp
        (isLocalDiffeomorph_fibreScale (inv_nonneg.2 hε.le)).contMDiff.continuous⟩
    have hρd : HasFDerivAt ρ (R.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin (j + 1 + 1)) →L[ℝ] _) 0 := by
      exact R.toContinuousLinearEquiv.hasFDerivAt.comp 0
        (hasFDerivAt_fibreScale_zero (m := j + 1 + 1) ε⁻¹)
    have hρ0 : ρ 0 = 0 := by
      change R (Representation.fibreScale ε⁻¹ 0) = 0
      have h : Representation.fibreScale ε⁻¹ (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) = 0 := smul_zero _
      rw [h, map_zero]
    have hρl : IsLocalDiffeomorph (𝓡 (j + 1 + 1)) (𝓡 (j + 1 + 1)) ∞ ρ := fun y =>
      (isLocalDiffeomorph_fibreScale (inv_nonneg.2 hε.le) y).comp (𝓡 (j + 1 + 1)) _
        (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)
    have hρo : IsOpenEmbedding ρ := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap ρ.continuous ?_
        hρl.isOpenMap
      exact R.injective.comp (fibreScale_injective (inv_pos.2 hε))
    set q : C(HandleSphere (j + 1 + 1) × EuclideanSpace ℝ (Fin (j + 1 + 1)),
        HandleSphere (j + 1 + 1) × EuclideanSpace ℝ (Fin (j + 1 + 1))) :=
      (ContinuousMap.id _).prodMap ρ with hq
    have hqo : IsOpenEmbedding q := IsOpenEmbedding.id.prodMap hρo
    have hql : IsLocalDiffeomorph (tubeModel (j + 1 + 1) (j + 1))
        (tubeModel (j + 1 + 1) (j + 1)) ∞ q := fun p =>
      isLocalDiffeomorphAt_prodMap_id (hρl p.2)
    have hq0 : ∀ x, q (x, 0) = (x, 0) := fun x => Prod.ext rfl hρ0
    have hfun : (fun p => (f₀.comp q p).1.1) = T i ∘ q := funext fun p => congrFun hf₀ (q p)
    refine ⟨f₀.comp q, ⟨⟨?_, ?_⟩, fun p => ?_, ?_, fun a => ?_⟩, ?_, ?_,
      R, fun p => congrFun hfun p⟩
    · rw [hfun]
      exact (hTo i).comp hqo
    · rw [hfun]
      exact fun p => (hql p).comp (K := manifoldModel (2 * (j + 1) + 1)) (P := P.manifold)
        (hTl i (q p))
    · rw [congrFun hfun p]
      exact ((hTl i (q p)).isInteriorPoint_iff (by simp)).1
        BoundarylessManifold.isInteriorPoint
    · refine ⟨β, fun x => ?_, ?_⟩
      · refine (hβ x).trans ?_
        rw [congrFun hfun (x, 0), comp_apply, hq0]
      · rw [hfun]
        exact framingExtendsIn_comp_fibreMap P.framing (T i) (hTl i).contMDiff R ρ hρd hρ0
          β.disc hF
    · exact (tubeSign_comp_fibreMap P.degreeOne.orientation f₀ hf₀l.contMDiff R ρ hρd hρ0
        a).trans (hR a)
    · rintro _ ⟨p, rfl⟩
      refine ⟨q p, ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, (congrFun hfun p).symm⟩
      change ‖R (Representation.fibreScale ε⁻¹ p.2)‖ < ε
      rw [R.norm_map]
      exact norm_fibreScale_lt hε _
    · rw [← hclass]
      refine congrArg sphereImage (ContinuousMap.ext fun x => ?_)
      change f₀ (q (x, 0)) = γ x
      rw [hq0, hf₀c]
  choose f hf hr hc hR using final
  exact ⟨f, ⟨hf, fun i l hil => (hdisj hil).mono (hr i) (hr l)⟩, hc, ε, hε, hR⟩

theorem exists_tubeSystem_of_mem_surgeryKernel {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v}
    [TopologicalSpace Y] [T2Space Y] [Small.{0} Y] {A : Set Y} {U : UniversalCover π Y}
    {ξ : ProjectionBundle Y} {k : ℕ} {z : Chains ℤ U.space (2 * k + 1)} {ι : Type*} [Finite ι]
    (hk : 2 ≤ k) (P : DegreeOneNormalMap.{u} w U A ξ k z) (hP : IsConnectedMap k P.map)
    (v : ι → Homology ℤ (Cover U P.map) k)
    (hv : ∀ i, (inducedMap ℤ (Cover.map U P.map)).homologyMap k (v i) = 0) :
    ∃ f : ι → FramedTube U P.map k, P.IsTubeSystem f ∧ coreClass f = v := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have : Small.{0} P.manifold := by
    rcases isEmpty_or_nonempty P.manifold with h | h
    · exact Countable.toSmall _
    · exact Novikov.HomotopySphere.EvenSurgery.small_of_secondCountable _
  choose α hα using fun i => exists_sphereDatum_of_homologyMap_eq_zero U P.map
    (by omega : 1 ≤ j) hP (v i) (hv i)
  have imm := fun i => exists_immersionClass P.toNormalMap (q := j + 1 + 1) (m := j + 1)
    (by omega) (by omega) (baseDatum (α i))
  choose g₀ hg₀ hiff using imm
  have disj : ∀ s : Finset ι, ∃ T : ι → HandleSphere (j + 1 + 1) ×
        EuclideanSpace ℝ (Fin (j + 1 + 1)) → P.manifold,
      (∀ i ∈ s, IsOpenEmbedding (T i) ∧
        InImmersionClass P.framing (baseDatum (α i)) (T i)) ∧
      ∀ i ∈ s, ∀ l ∈ s, i ≠ l → ∀ x y, T i (x, 0) ≠ T l (y, 0) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨g₀, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨T, hT, hd⟩ := ih
      have hloc (i : s) : IsLocalDiffeomorph (tubeModel (j + 1 + 1) (j + 1))
          (manifoldModel (2 * (j + 1) + 1)) ∞ (T i.1) := (hT i.1 i.2).2.1
      obtain ⟨S, hS, hoff⟩ := exists_surgeryTube_regularHomotopic_disjoint (g₀ a) (hg₀ a).1
        (ι := s) (fun i x => T i.1 (x, 0))
        (fun i => (hloc i).contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
        (fun i x => ((hloc i (x, 0)).isInteriorPoint_iff (by simp)).1
          BoundarylessManifold.isInteriorPoint)
      have hS' : InImmersionClass P.framing (baseDatum (α a)) S.toFun :=
        (hiff a S.toFun).2 ⟨S.isSmoothOpenEmbedding.isLocalDiffeomorph, Or.inl hS⟩
      refine ⟨Function.update T a S.toFun, fun i hi => ?_, fun i hi l hl hil x y => ?_⟩
      · by_cases h : i = a
        · subst h
          rw [Function.update_self]
          exact ⟨S.isSmoothOpenEmbedding.isOpenEmbedding, hS'⟩
        · rw [Function.update_of_ne h]
          exact hT i ((Finset.mem_insert.1 hi).resolve_left h)
      · by_cases h : i = a
        · have hl' : l ≠ a := fun e => hil (h.trans e.symm)
          rw [h, Function.update_self, Function.update_of_ne hl']
          exact hoff ⟨l, (Finset.mem_insert.1 hl).resolve_left hl'⟩ x y
        · have hi' := (Finset.mem_insert.1 hi).resolve_left h
          by_cases h' : l = a
          · rw [h', Function.update_self, Function.update_of_ne h]
            exact (hoff ⟨i, hi'⟩ y x).symm
          · rw [Function.update_of_ne h, Function.update_of_ne h']
            exact hd i hi' l ((Finset.mem_insert.1 hl).resolve_left h') hil x y
  have := Fintype.ofFinite ι
  obtain ⟨T, hT, hd⟩ := disj Finset.univ
  obtain ⟨f, hf, hc, -⟩ := exists_tubeSystem_of_immersed hk P α T
    (fun i => (hT i (Finset.mem_univ i)).1) (fun i => (hT i (Finset.mem_univ i)).2)
    fun i l hil x y => hd i (Finset.mem_univ i) l (Finset.mem_univ l) hil x y
  exact ⟨f, hf, funext fun i => (hc i).trans (hα i)⟩

end Novikov.WallSurgery.Odd
