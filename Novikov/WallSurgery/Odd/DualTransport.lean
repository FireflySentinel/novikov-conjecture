module

public import Novikov.WallSurgery.Odd.DualSign
public import Novikov.WallSurgery.Normal.Complete

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup
open Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover Orientation IsNormalFrame BundleOrientation
  framingAt IsFramingOrientation IsOrientationChain twistRelations IsPoincarePair)
open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  SurgeryTube Surgery HandleSphere)

universe u

section Normal

variable {n : ℕ} {M W : Type u} [TopologicalSpace M]
  [ChartedSpace (ManifoldHalfSpace (n + 1)) M]
  [TopologicalSpace W]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) W]
  [IsManifold (cobordismModel (n + 1)) ∞ W]

theorem exists_boundaryCovector (j : M → W)
    (hjs : ContMDiff (manifoldModel (n + 1)) (cobordismModel (n + 1)) ∞ j)
    (hj : ∀ x, j x ∈ (cobordismModel (n + 1)).boundary W) {m : M}
    (hm : (manifoldModel (n + 1)).IsInteriorPoint m)
    (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (hD : D = mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) j m)
    (hDi : Injective D) :
    ∃ lam : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ,
      (∀ x, lam (D x) = 0) ∧ lam ≠ 0 ∧ lam (extChartAt (cobordismModel (n + 1)) (j m) (j m)) = 0 ∧
        ∀ q ∈ (chartAt (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))
          (j m)).source, 0 ≤ lam (extChartAt (cobordismModel (n + 1)) (j m) q) := by
  let a : W := j m
  let ψ := chartAt (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) a
  let J := cobordismModel (n + 1)
  let χ := extChartAt J a
  let x₀ := extChartAt (manifoldModel (n + 1)) m m
  set wc := χ ∘ j ∘ (extChartAt (manifoldModel (n + 1)) m).symm with hwc
  have hxr : range (manifoldModel (n + 1)) ∈ 𝓝 x₀ := by
    have h := (manifoldModel (n + 1)).isInteriorPoint_iff.1 hm
    exact mem_of_superset (isOpen_interior.mem_nhds h) (interior_subset.trans
      (extChartAt_target_subset_range m))
  have hfd : HasFDerivAt wc D x₀ := by
    rw [hD]
    exact (((hjs m).mdifferentiableAt (by simp)).hasMFDerivAt.2).hasFDerivAt hxr
  have hx₀ : (extChartAt (manifoldModel (n + 1)) m).symm x₀ = m :=
    (extChartAt (manifoldModel (n + 1)) m).left_inv (mem_extChartAt_source m)
  have hwc0 : wc x₀ = χ a := by
    change χ (j ((extChartAt (manifoldModel (n + 1)) m).symm x₀)) = χ (j m)
    rw [hx₀]
  let lam₁ : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)))
  let lam₂ : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)))
  have hrange : ∀ v, v ∈ range J ↔ 0 ≤ lam₁ v ∧ 0 ≤ lam₂ v := by
    intro v
    change v ∈ range (cobordismModel (n + 1)) ↔ _
    rw [range_cobordismModel_eq]
    rfl
  have hbd : ∀ q ∈ ψ.source, (q ∈ J.boundary W ↔ min (lam₁ (χ q)) (lam₂ (χ q)) = 0) :=
    fun q hq => mem_boundary_iff_min_extChartAt hq
  have hmem : ∀ q ∈ ψ.source, χ q ∈ range J := fun q hq =>
    extChartAt_target_subset_range a (χ.map_source (by
      change q ∈ (extChartAt J a).source
      rwa [extChartAt_source]))
  have hac : a ∈ ψ.source := mem_chart_source _ a
  have hU : ∀ᶠ u in 𝓝 x₀, j ((extChartAt (manifoldModel (n + 1)) m).symm u) ∈ ψ.source := by
    have hc : ContinuousAt (fun u => j ((extChartAt (manifoldModel (n + 1)) m).symm u)) x₀ :=
      hjs.continuous.continuousAt.comp (continuousAt_extChartAt_symm m)
    refine hc.eventually_mem (ψ.open_source.mem_nhds ?_)
    rw [hx₀]
    exact hac
  have key : ∀ l : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ, l (χ a) = 0 →
      (∀ v ∈ range J, 0 ≤ l v) → ∀ x, l (D x) = 0 := by
    intro l hl hpos x
    have hmin : IsLocalMin (fun u => l (wc u)) x₀ := by
      filter_upwards [hU] with u hu
      change l (wc x₀) ≤ l (wc u)
      rw [hwc0, hl]
      exact hpos _ (hmem _ hu)
    exact DFunLike.congr_fun
      (hmin.hasFDerivAt_eq_zero (l.hasFDerivAt.comp x₀ hfd)) x
  have hmin : min (lam₁ (χ a)) (lam₂ (χ a)) = 0 := (hbd a hac).1 (hj m)
  have hnot : ¬(lam₁ (χ a) = 0 ∧ lam₂ (χ a) = 0) := by
    rintro ⟨h1, h2⟩
    have k1 := key lam₁ h1 fun v hv => ((hrange v).1 hv).1
    have k2 := key lam₂ h2 fun v hv => ((hrange v).1 hv).2
    let T : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin n → ℝ :=
      { toFun := fun x => Fin.tail (D x).1
        map_add' := fun x y => by
          rw [map_add]
          rfl
        map_smul' := fun r x => by
          rw [map_smul]
          rfl }
    have hT : Injective T := by
      intro x y h
      refine hDi (Prod.ext (funext fun i => ?_) (PiLp.ext fun i => ?_))
      · induction i using Fin.cases with
        | zero => exact (k1 x).trans (k1 y).symm
        | succ i => exact congrFun h i
      · rw [Subsingleton.elim i 0]
        exact (k2 x).trans (k2 y).symm
    have h := LinearMap.finrank_le_finrank_of_injective hT
    rw [finrank_fin_fun, finrank_fin_fun] at h
    omega
  have ne : ∀ l : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ,
      (∃ v, l v ≠ 0) → l ≠ 0 := by
    rintro l ⟨v, hv⟩ rfl
    exact hv rfl
  by_cases h1 : lam₁ (χ a) = 0
  · refine ⟨lam₁, key lam₁ h1 fun v hv => ((hrange v).1 hv).1,
      ne lam₁ ⟨(Pi.single 0 1, 0), ?_⟩, h1, fun q hq => ((hrange _).1 (hmem q hq)).1⟩
    change (Pi.single 0 1 : Fin (n + 1) → ℝ) 0 ≠ 0
    rw [Pi.single_eq_same]
    exact one_ne_zero
  · have h2 : lam₂ (χ a) = 0 := by
      rcases min_choice (lam₁ (χ a)) (lam₂ (χ a)) with h | h
      · exact absurd (h.symm.trans hmin) h1
      · exact h.symm.trans hmin
    refine ⟨lam₂, key lam₂ h2 fun v hv => ((hrange v).1 hv).2,
      ne lam₂ ⟨(0, EuclideanSpace.single 0 1), ?_⟩, h2, fun q hq => ((hrange _).1 (hmem q hq)).2⟩
    change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 ≠ 0
    rw [PiLp.single_apply, ite_eq_left rfl]
    exact one_ne_zero

theorem sign_det_boundaryFrame_eq
    (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (hDi : Injective D) (lam : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    (hD : ∀ x, lam (D x) = 0) (hlam : lam ≠ 0)
    (a b : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (ha : lam a ≠ 0)
    (hab : 0 < lam b / lam a) :
    SignType.sign (LinearMap.det (boundaryFrame D (-b))) =
      SignType.sign (LinearMap.det (boundaryFrame D (-a))) := by
  set μ := lam b / lam a with hμ
  have hker : LinearMap.range D.toLinearMap = LinearMap.ker lam.toLinearMap := by
    have hle : LinearMap.range D.toLinearMap ≤ LinearMap.ker lam.toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact hD x
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have hr : finrank ℝ (LinearMap.range D.toLinearMap) = n + 1 := by
      rw [LinearMap.finrank_range_of_inj hDi, finrank_fin_fun]
    have hk : finrank ℝ (LinearMap.ker lam.toLinearMap) < n + 2 := by
      have hne : LinearMap.ker lam.toLinearMap ≠ ⊤ := by
        intro h
        refine hlam (ContinuousLinearMap.ext fun v => ?_)
        exact LinearMap.congr_fun (LinearMap.ker_eq_top.1 h) v
      refine (Submodule.finrank_lt hne).trans_eq ?_
      rw [finrank_prod, finrank_fin_fun, finrank_euclideanSpace_fin]
    omega
  have hmem : b - μ • a ∈ LinearMap.ker lam.toLinearMap := by
    change lam (b - μ • a) = 0
    rw [map_sub, map_smul, smul_eq_mul, hμ, div_mul_cancel₀ _ ha, sub_self]
  rw [← hker] at hmem
  obtain ⟨u, hu⟩ := hmem
  set C : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] Fin (n + 1) → ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).toLinearMap.smulRight u with hC
  set T := LinearMap.prod
    ((1 : ℝ) • LinearMap.fst ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)) +
      C ∘ₗ LinearMap.snd ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1)))
    (μ • LinearMap.snd ℝ (Fin (n + 1) → ℝ) (EuclideanSpace ℝ (Fin 1))) with hT
  have e : boundaryFrame D (-b) = boundaryFrame D (-a) ∘ₗ T := by
    refine LinearMap.ext fun p => ?_
    obtain ⟨v, t⟩ := p
    have eT : T (v, t) = (v + t 0 • u, μ • t) := by
      refine Prod.ext ?_ rfl
      change (1 : ℝ) • v + t 0 • u = v + t 0 • u
      rw [one_smul]
    rw [LinearMap.comp_apply, eT, boundaryFrame_apply, boundaryFrame_apply, smul_neg, smul_neg,
      sub_neg_eq_add, sub_neg_eq_add, map_add, map_smul]
    change D v + t 0 • b = D v + t 0 • D u + (μ * t 0) • a
    have hu' : D u = b - μ • a := hu
    rw [hu', smul_sub, smul_smul, mul_comm μ]
    abel
  have dT : LinearMap.det T = μ := by
    rw [hT, det_triangular, one_pow, one_mul]
  rw [e, LinearMap.det_comp, dT, sign_mul, sign_pos hab, mul_one]

end Normal

section Transport

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem orientation_sign_surgery (hk : 1 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    {P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z}
    {T : SurgeryTube P.manifold (k + 1) k} {s : Surgery T Q.manifold}
    {B : CompactManifold.{u} (closedModel (2 * k))}
    {c : RelativeCobordism P.manifold Q.manifold B} (τ : SurgeryTrace T s c)
    (G : NormalBordism P.toNormalMap Q.toNormalMap c) (y : T.complement)
    (hy : (manifoldModel (2 * k + 1)).IsInteriorPoint y.1)
    (x : Cover U P.map) (hx : x.1.1 = y.1) (x' : Cover U Q.map) (hx' : x'.1.1 = s.old y) :
    (Q.degreeOne.orientation.sign x' : ℤ) *
      (SignType.sign (LinearMap.det (show (Fin (2 * k + 1) → ℝ) →L[ℝ] (Fin (2 * k + 1) → ℝ) from
        mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) s.old y).toLinearMap) : ℤ) =
      P.degreeOne.orientation.sign x := by
  set J := manifoldModel (2 * k + 1) with hJ
  set I₂ := cobordismModel (2 * k + 1) with hI
  obtain ⟨ε, hε⟩ := P.isFramingOrientation
  obtain ⟨εQ, hεQ⟩ := Q.isFramingOrientation
  obtain ⟨c', hc', hcb, hcp⟩ := exists_orientationChain_of_normalBordant P.toNormalMap Q.toNormalMap
    ⟨B, c, ⟨G⟩⟩ P.degreeOne ε hε
  have hbd' : boundary ℤ (2 * k) (push ℤ (Even.Cover.base U Q.map) (2 * k + 1) c') ∈
      supportedIn ℤ (J.boundary Q.manifold) (2 * k) := by
    rw [← push_boundary]
    obtain ⟨a₁, ha₁, b₁, hb₁, hab⟩ := Submodule.mem_sup.1 hcb
    have htw : push ℤ (Even.Cover.base U Q.map) (2 * k) b₁ = 0 := by
      refine Submodule.span_induction
        (p := fun r _ => push ℤ (Even.Cover.base U Q.map) (2 * k) r = 0) ?_ (map_zero _)
        (fun r r' _ _ h h' => by rw [map_add, h, h', add_zero])
        (fun a r _ h => by rw [map_smul, h, smul_zero]) hb₁
      rintro _ ⟨⟨g, c₀⟩, rfl⟩
      have e : (Even.Cover.base U Q.map).comp (translate (Multiplicative (Fin d → ℤ)) g) =
          Even.Cover.base U Q.map := rfl
      rw [map_sub, map_zsmul, push_comp, e, MonoidHom.one_apply, Units.val_one, one_smul, sub_self]
    rw [← hab, map_add, htw, add_zero]
    exact push_supportedIn ℤ _ (mapsTo_preimage _ _) _ ha₁
  obtain ⟨η, hη⟩ := exists_bundleOrientation_ratio ε εQ
  have hsign : ∀ p : Cover U Q.map, Q.degreeOne.orientation.sign p =
      η * (framingOrientation (J := J) Q.framing ε).sign p := by
    intro p
    have hβ := isNormalFrame_frameAt (ξ := ξ) (Q.map p.1.1)
    have hβ' : IsNormalFrame ξ (U.proj p.1.2) (frameAt (ξ := ξ) (Q.map p.1.1)) := p.2 ▸ hβ
    refine Units.ext ?_
    rw [hεQ p _ hβ, hη _ _ hβ', Units.val_mul, Units.val_mul, mul_assoc]
    exact congrArg _ (framingSign_eq (J := J) Q.framing ε p _ hβ).symm
  have hη1 : η = 1 := orientation_ratio_eq_one hk hX Q (framingOrientation (J := J) Q.framing ε)
    c' hc' hbd' hcp η hsign
  have tube : ∀ a ∈ T.complement, ∀ t : unitInterval,
      ((a, t) : P.manifold × unitInterval) ∈ τ.tube.complement := by
    intro a ha t ⟨b, hb⟩
    change τ.tube.toFun (b, SmoothCobordism.halfSpaceOrigin (k + 1 + 1)) = ((a, t) :
      P.manifold × unitInterval) at hb
    rw [τ.tube_apply] at hb
    refine ha ⟨b, ?_⟩
    have h := congrArg Prod.fst hb
    exact h
  classical
  let Hb : P.manifold × unitInterval → c.total := fun p =>
    if h : (p : (cylinder P.manifold).carrier) ∈ τ.tube.complement then τ.handle.old ⟨p, h⟩
    else c.lower p.1
  let O : Set (P.manifold × unitInterval) := {p | p.1 ∈ T.complement}
  have hO : IsOpen O := T.complement.2.preimage continuous_fst
  have Hbeq : ∀ a ∈ T.complement, ∀ t : unitInterval, ∀ h, Hb (a, t) = τ.handle.old ⟨(a, t), h⟩ :=
    fun a _ t h => dite_eq_left h
  have Hbsmooth : ∀ p ∈ O, ContMDiffAt I₂ I₂ ∞ Hb p ∧
      Injective (mfderiv I₂ I₂ Hb p) := by
    intro p hp
    have hmem : (p : (cylinder P.manifold).carrier) ∈ τ.tube.complement := tube p.1 hp p.2
    have hfun : (fun v : τ.tube.complement => Hb v.1) = τ.handle.old :=
      funext fun v => dite_eq_left v.2
    have hs : ContMDiffAt I₂ I₂ ∞ (fun v : τ.tube.complement => Hb v.1) ⟨p, hmem⟩ := by
      rw [hfun]
      exact τ.handle.old_isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff _
    have hsm : ContMDiffAt I₂ I₂ ∞ Hb p :=
      (contMDiffAt_subtype_iff (U := τ.tube.complement) (x := ⟨p, hmem⟩)).1 hs
    refine ⟨hsm, ?_⟩
    have h1 : mfderiv I₂ I₂ (fun v : τ.tube.complement => Hb v.1) ⟨p, hmem⟩ =
        (mfderiv I₂ I₂ Hb p).comp
          (mfderiv I₂ I₂ (Subtype.val : τ.tube.complement → (cylinder P.manifold).carrier)
            ⟨p, hmem⟩) :=
      mfderiv_comp (I' := I₂) (⟨p, hmem⟩ : τ.tube.complement) (hsm.mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    rw [mfderiv_opens_val] at h1
    have h2 : Injective (mfderiv I₂ I₂ τ.handle.old ⟨p, hmem⟩) := by
      rw [← τ.handle.old_isSmoothOpenEmbedding.isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe
        (by simp) ⟨p, hmem⟩]
      exact (τ.handle.old_isSmoothOpenEmbedding.isLocalDiffeomorph.mfderivToContinuousLinearEquiv
        (by simp) ⟨p, hmem⟩).injective
    rw [hfun] at h1
    intro v v' e
    refine h2 ?_
    exact (DFunLike.congr_fun h1 v).trans (e.trans (DFunLike.congr_fun h1 v').symm)
  have hyO : ∀ t : unitInterval, ((y.1, t) : P.manifold × unitInterval) ∈ O := fun _ => y.2
  let one : ∀ t : unitInterval, TangentSpace (𝓡∂ 1) t := fun t => 1
  let V : ∀ t : unitInterval, (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := fun t =>
    (ContinuousLinearMap.fst ℝ (Fin (2 * k + 1) → ℝ) (EuclideanSpace ℝ (Fin 1))).prod
      (((EuclideanSpace.proj (0 : Fin 1)).smulRight
        (show EuclideanSpace ℝ (Fin 1) from one t)).comp
          (ContinuousLinearMap.snd ℝ (Fin (2 * k + 1) → ℝ) (EuclideanSpace ℝ (Fin 1))))
  have one_val : ∀ t : unitInterval, (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ)
      (Subtype.val : unitInterval → ℝ) t (one t)) = 1 := fun t => mfderiv_subtypeVal_Icc_one t
  have one_ne : ∀ t : unitInterval, (show EuclideanSpace ℝ (Fin 1) from one t) ≠ 0 := by
    intro t h
    have e : one t = 0 := h
    have v := one_val t
    rw [e, map_zero] at v
    exact zero_ne_one (α := ℝ) v
  let DH : ∀ t : unitInterval, (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := fun t =>
    mfderiv I₂ I₂ Hb (y.1, t)
  let As : ∀ t : unitInterval, (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) := fun t => (DH t).comp (V t)
  have Asinj : ∀ t, Injective (As t) := by
    intro t v v' e
    have h : V t v = V t v' := (Hbsmooth _ (hyO t)).2 e
    have h1 := congrArg Prod.fst h
    have h2 : v.2 0 • (show EuclideanSpace ℝ (Fin 1) from one t) =
        v'.2 0 • (show EuclideanSpace ℝ (Fin 1) from one t) := congrArg Prod.snd h
    refine Prod.ext h1 (PiLp.ext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact smul_left_injective ℝ (one_ne t) h2
  have Asne : ∀ t, LinearMap.det (As t).toLinearMap ≠ 0 := fun t =>
    (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo _ (Asinj t))).ne_zero
  have onecont : Continuous fun t : unitInterval => (⟨t, one t⟩ : TangentBundle (𝓡∂ 1)
      unitInterval) := by
    have h := (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1)).continuousOn_tangentMapWithin
      le_rfl (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
    have c : Continuous fun t : unitInterval =>
        (⟨(t : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
        (continuous_subtype_val.prodMk continuous_const)
    have e : (fun t : unitInterval => (⟨t, one t⟩ : TangentBundle (𝓡∂ 1) unitInterval)) =
        fun t : unitInterval => tangentMapWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one)
          (Icc 0 1) ⟨(t : ℝ), (1 : ℝ)⟩ := by
      funext t
      have hp : projIcc (0 : ℝ) 1 zero_le_one (t : ℝ) = t := projIcc_val _ t
      have hd : mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (t : ℝ)
          (1 : ℝ) = one (projIcc (0 : ℝ) 1 zero_le_one (t : ℝ)) :=
        mfderivWithin_projIcc_one t.2
      refine Eq.symm (Eq.trans (b := (⟨projIcc (0 : ℝ) 1 zero_le_one (t : ℝ),
        one (projIcc (0 : ℝ) 1 zero_le_one (t : ℝ))⟩ : TangentBundle (𝓡∂ 1) unitInterval)) ?_ ?_)
      · exact congrArg (Bundle.TotalSpace.mk (projIcc (0 : ℝ) 1 zero_le_one (t : ℝ))) hd
      · exact congrArg (fun r : unitInterval => (⟨r, one r⟩ : TangentBundle (𝓡∂ 1) unitInterval)) hp
    rw [e]
    exact h.comp_continuous c fun t => t.2
  have tcont : ∀ v : ∀ t : unitInterval, TangentSpace I₂ ((y.1, t) : P.manifold × unitInterval),
      Continuous (fun t => (⟨(y.1, t), v t⟩ : TangentBundle I₂ (P.manifold × unitInterval))) →
      Continuous fun t => (⟨Hb (y.1, t), mfderiv I₂ I₂ Hb (y.1, t) (v t)⟩ :
        TangentBundle I₂ c.total) := by
    intro v hv
    have hon : ContMDiffOn I₂ I₂ ∞ Hb O := fun p hp => (Hbsmooth p hp).1.contMDiffWithinAt
    have h := hon.continuousOn_tangentMapWithin (by simp) hO.uniqueMDiffOn
    have e : (fun t => (⟨Hb (y.1, t), mfderiv I₂ I₂ Hb (y.1, t) (v t)⟩ :
        TangentBundle I₂ c.total)) =
        fun t => tangentMapWithin I₂ I₂ Hb O ⟨(y.1, t), v t⟩ := by
      funext t
      change _ = (⟨Hb (y.1, t), mfderivWithin I₂ I₂ Hb O (y.1, t) (v t)⟩ :
        TangentBundle I₂ c.total)
      rw [mfderivWithin_of_isOpen hO (hyO t)]
    rw [e]
    exact h.comp_continuous hv fun t => hyO t
  have pcont : ∀ (a : Fin (2 * k + 1) → ℝ) (b : ∀ t : unitInterval, TangentSpace (𝓡∂ 1) t),
      Continuous (fun t => (⟨t, b t⟩ : TangentBundle (𝓡∂ 1) unitInterval)) →
      Continuous fun t => (⟨(y.1, t), ((a, b t) : (Fin (2 * k + 1) → ℝ) ×
        EuclideanSpace ℝ (Fin 1))⟩ : TangentBundle I₂ (P.manifold × unitInterval)) := by
    intro a b hb
    have h : Continuous (equivTangentBundleProd J P.manifold (𝓡∂ 1) unitInterval).symm :=
      (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
    have c : Continuous fun t : unitInterval =>
        (((⟨y.1, a⟩ : TangentBundle J P.manifold), (⟨t, b t⟩ : TangentBundle (𝓡∂ 1)
          unitInterval))) := continuous_const.prodMk hb
    exact h.comp c
  have zcont : Continuous fun t : unitInterval =>
      (⟨t, (0 : EuclideanSpace ℝ (Fin 1))⟩ : TangentBundle (𝓡∂ 1) unitInterval) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 1) : unitInterval → Type _)
      (IB := 𝓡∂ 1) (n := 0)).continuous
  have path : Continuous fun t : unitInterval => G.map (Hb (y.1, t)) := by
    refine G.map.continuous.comp (continuous_iff_continuousAt.2 fun t => ?_)
    exact (Hbsmooth _ (hyO t)).1.continuousAt.comp (f := fun t : unitInterval => (y.1, t))
      (continuous_const.prodMk continuous_id).continuousAt
  have lower : ∀ a ∈ T.complement, Hb (a, 0) = c.lower a := by
    intro a ha
    rw [Hbeq a ha 0 (tube a ha 0)]
    exact (τ.lower_eq a (tube a ha 0)).symm
  have upper : ∀ a : T.complement, Hb (a.1, 1) = c.upper (s.old a) := by
    intro a
    rw [Hbeq a.1 a.2 1 (tube a.1 a.2 1)]
    exact (τ.upper_old a (tube a.1 a.2 1)).symm
  have hp : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  let γ : C(unitInterval, Y) := ⟨_, path⟩
  have hγ0 : γ 0 = U.proj x.1.2 := by
    change G.map (Hb (y.1, 0)) = _
    rw [lower y.1 y.2, G.map_lower, ← hx]
    exact x.2
  let lift := hp.liftPath γ x.1.2 hγ0
  have plift : ∀ t, U.proj (lift t) = G.map (Hb (y.1, t)) := fun t =>
    congrFun (hp.liftPath_lifts γ x.1.2 hγ0) t
  let pt : unitInterval → Cover U G.map := fun t => ⟨(Hb (y.1, t), lift t), (plift t).symm⟩
  let κ : unitInterval → ℤˣ := fun t =>
    framingSign (J := I₂) G.framing ε (pt t) * detSign (LinearMap.det (As t).toLinearMap)
  let L : ∀ t : unitInterval, ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) →
      (((Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) ×
          (Fin G.stab → ℝ)) →ₗ[ℝ]
        ((Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) ×
          (Fin G.stab → ℝ) := fun t β =>
    framingAt (J := I₂) G.framing (Hb (y.1, t)) β ∘ₗ
      LinearMap.prodMap (As t).toLinearMap LinearMap.id
  have detL : ∀ t β, LinearMap.det (L t β) =
      LinearMap.det (framingAt (J := I₂) G.framing (Hb (y.1, t)) β) *
        LinearMap.det (As t).toLinearMap := fun t β => by
    have e := LinearMap.det_comp (framingAt (J := I₂) G.framing (Hb (y.1, t)) β)
      (LinearMap.prodMap (As t).toLinearMap LinearMap.id)
    refine e.trans (congrArg _ ?_)
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  have κval : ∀ t β, IsNormalFrame ξ (G.map (Hb (y.1, t))) β →
      (κ t : ℤ) = ε.sign (lift t) β * (SignType.sign (LinearMap.det (L t β)) : ℤ) := by
    intro t β hβ
    change ((framingSign (J := I₂) G.framing ε (pt t) *
      detSign (LinearMap.det (As t).toLinearMap) : ℤˣ) : ℤ) = _
    rw [Units.val_mul, detSign_coe (Asne t), framingSign_eq (J := I₂) G.framing ε (pt t) β hβ,
      detL, signType_coe_mul, mul_assoc]
  have κloc : IsLocallyConstant κ := by
    refine (IsLocallyConstant.iff_eventually_eq κ).2 fun t₀ => ?_
    set β₀ := frameAt (ξ := ξ) (G.map (Hb (y.1, t₀))) with hβ₀
    have h₀ : IsNormalFrame ξ (G.map (Hb (y.1, t₀))) β₀ := isNormalFrame_frameAt _
    let β : unitInterval → (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ) :=
      fun t => (ξ.proj (G.map (Hb (y.1, t)))).comp β₀
    have hβc : Continuous β := (ξ.proj.continuous.comp path).clm_comp continuous_const
    have hβ₀' : β t₀ = β₀ := ContinuousLinearMap.ext fun v => h₀.2 v
    have hframe : ∀ᶠ t in 𝓝 t₀, IsNormalFrame ξ (G.map (Hb (y.1, t))) (β t) := by
      have h : {f : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ) | Injective f} ∈ 𝓝 (β t₀) := by
        rw [hβ₀']
        exact ContinuousLinearMap.isOpen_injective.mem_nhds h₀.1
      filter_upwards [hβc.continuousAt h] with t ht
      exact ⟨ht, fun v => DFunLike.congr_fun (ξ.idem _) (β₀ v)⟩
    have hsignε : ∀ᶠ t in 𝓝 t₀, ε.sign (lift t) (β t) = ε.sign (lift t₀) β₀ := by
      let S := {p : U.space × ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
        IsNormalFrame ξ (U.proj p.1) p.2}
      have h₀' : IsNormalFrame ξ (U.proj (lift t₀)) β₀ := by
        rw [plift]
        exact h₀
      have h := ε.isLocallyConstant.eventually_eq (⟨(lift t₀, β₀), h₀'⟩ : S)
      rw [nhds_subtype_eq_comap, eventually_comap] at h
      have ht : Tendsto (fun t => (lift t, β t)) (𝓝 t₀) (𝓝 (lift t₀, β₀)) := by
        have h₂ := (lift.continuous.prodMk hβc).continuousAt (x := t₀)
        rwa [ContinuousAt, hβ₀'] at h₂
      filter_upwards [ht.eventually h, hframe] with t h' hf
      have hf' : IsNormalFrame ξ (U.proj (lift t)) (β t) := by
        rw [plift]
        exact hf
      exact h' ⟨(lift t, β t), hf'⟩ rfl
    set f : unitInterval → ℝ := fun t => LinearMap.det (L t (β t)) with hf
    have fc : Continuous f := by
      have hc : Continuous fun t => (L t (β t)).toContinuousLinearMap := by
        refine continuous_clm_apply.2 fun p => ?_
        obtain ⟨⟨a, b⟩, o, m⟩ := p
        have c₁ := tcont (fun t => ((a, (0 : EuclideanSpace ℝ (Fin 1))) :
          (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))) (pcont a (fun _ => 0) zcont)
        have c₂ := tcont (fun t => (((0 : Fin (2 * k + 1) → ℝ),
          (show EuclideanSpace ℝ (Fin 1) from one t)) :
          (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))) (pcont 0 one onecont)
        have d₁ := G.framing.continuous.comp (c₁.prodMk
          (((hβc.clm_apply continuous_const) :
            Continuous fun t => β t o).prodMk (continuous_const (y := m))))
        have d₂ := G.framing.continuous.comp (c₂.prodMk
          ((continuous_const (y := (0 : Fin ξ.amb → ℝ))).prodMk
            (continuous_const (y := (0 : Fin G.stab → ℝ)))))
        refine (d₁.add (d₂.const_smul (b 0))).congr fun t => ?_
        have eV : As t (a, b) = DH t (a, (0 : EuclideanSpace ℝ (Fin 1))) +
            b 0 • DH t ((0 : Fin (2 * k + 1) → ℝ), (show EuclideanSpace ℝ (Fin 1) from one t)) := by
          change DH t (a, b 0 • (show EuclideanSpace ℝ (Fin 1) from one t)) = _
          rw [← map_smul, ← map_add]
          exact congrArg _ (Prod.ext (by simp) (by simp))
        let Φ : (((Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.amb → ℝ) ×
              (Fin G.stab → ℝ)) →L[ℝ]
            ((Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) ×
              (Fin G.stab → ℝ) := G.framing.toFun (Hb (y.1, t))
        change Φ (DH t (a, 0), β t o, m) + b 0 • Φ (DH t (0, one t), 0, 0) =
          Φ (As t (a, b), β t o, m)
        rw [eV, ← map_smul, ← map_add]
        refine congrArg Φ (Prod.ext rfl (Prod.ext ?_ ?_))
        · change β t o + b 0 • (0 : Fin ξ.amb → ℝ) = β t o
          rw [smul_zero, add_zero]
        · change m + b 0 • (0 : Fin G.stab → ℝ) = m
          rw [smul_zero, add_zero]
      exact ContinuousLinearMap.continuous_det.comp hc
    have fne : ∀ᶠ t in 𝓝 t₀, f t ≠ 0 := by
      filter_upwards [hframe] with t ht
      change LinearMap.det (L t (β t)) ≠ 0
      rw [detL]
      exact mul_ne_zero (det_framingAt_ne_zero (J := I₂) G.framing _ ht) (Asne t)
    have fsign : ∀ᶠ t in 𝓝 t₀, SignType.sign (f t) = SignType.sign (f t₀) := by
      have h0 : f t₀ ≠ 0 := fne.self_of_nhds
      rcases lt_or_gt_of_ne h0 with h | h
      · filter_upwards [fc.continuousAt.eventually_lt_const h] with t ht
        rw [sign_neg ht, sign_neg h]
      · filter_upwards [fc.continuousAt.eventually_const_lt h] with t ht
        rw [sign_pos ht, sign_pos h]
    filter_upwards [hframe, hsignε, fsign] with t ht he hs
    refine Units.ext ?_
    have h₀β : IsNormalFrame ξ (G.map (Hb (y.1, t₀))) (β t₀) := by
      rw [hβ₀']
      exact h₀
    rw [κval t (β t) ht, κval t₀ (β t₀) h₀β, he, hβ₀']
    have e₀ : LinearMap.det (L t₀ β₀) = f t₀ := by
      change _ = LinearMap.det (L t₀ (β t₀))
      rw [hβ₀']
    rw [e₀]
    exact congrArg (fun r : SignType => (ε.sign (lift t₀) β₀ : ℤ) * (r : ℤ)) hs
  have κ01 : κ 1 = κ 0 := κloc.apply_eq_of_preconnectedSpace 1 0
  have mind : ∀ (l : (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      (t : unitInterval) (dir : ℝ),
      (∀ᶠ r in 𝓝[Icc (0 : ℝ) 1] (t : ℝ), 0 ≤ l (extChartAt I₂ (Hb (y.1, t))
        (Hb (y.1, projIcc 0 1 zero_le_one r)))) →
      l (extChartAt I₂ (Hb (y.1, t)) (Hb (y.1, t))) = 0 →
      dir ∈ posTangentConeAt (Icc (0 : ℝ) 1) (t : ℝ) →
      0 ≤ dir * l (DH t (0, one t)) := by
    intro l t dir hpos h0 hdir
    set g : ℝ → c.total := fun r => Hb (y.1, projIcc 0 1 zero_le_one r) with hg
    have hpt : projIcc (0 : ℝ) 1 zero_le_one (t : ℝ) = t := projIcc_val _ t
    have gt : g t = Hb (y.1, t) := by
      change Hb (y.1, projIcc 0 1 zero_le_one (t : ℝ)) = _
      rw [hpt]
    have hproj : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (t : ℝ)
        (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (t : ℝ)) :=
      (((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1)) _ t.2).mdifferentiableWithinAt
        one_ne_zero).hasMFDerivWithinAt
    have hpair : HasMFDerivWithinAt 𝓘(ℝ) I₂ (fun r => ((y.1, projIcc (0 : ℝ) 1 zero_le_one r) :
        P.manifold × unitInterval)) (Icc 0 1) (t : ℝ)
        ((0 : ℝ →L[ℝ] (Fin (2 * k + 1) → ℝ)).prod
          (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (t : ℝ))) :=
      HasMFDerivWithinAt.prodMk (show HasMFDerivWithinAt 𝓘(ℝ) J (fun _ : ℝ => y.1) (Icc 0 1)
        (t : ℝ) 0 from (hasMFDerivAt_const y.1 (t : ℝ)).hasMFDerivWithinAt) hproj
    have hat : HasMFDerivAt I₂ I₂ Hb (y.1, projIcc (0 : ℝ) 1 zero_le_one (t : ℝ)) (DH t) := by
      rw [hpt]
      exact ((Hbsmooth _ (hyO t)).1.mdifferentiableAt (by simp)).hasMFDerivAt
    have hg' := HasMFDerivAt.comp_hasMFDerivWithinAt (t : ℝ) hat hpair
    have hd := hg'.2
    have hchart : HasFDerivWithinAt (fun r => extChartAt I₂ (g t) (g r))
        ((DH t).comp ((0 : ℝ →L[ℝ] (Fin (2 * k + 1) → ℝ)).prod
          (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (t : ℝ))))
        (Icc 0 1) (t : ℝ) := by
      refine hd.mono_of_mem_nhdsWithin ?_
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        preimage_id_eq, id_eq, modelWithCornersSelf_coe, range_id, inter_univ]
      exact self_mem_nhdsWithin
    have hlc := l.hasFDerivAt.comp_hasFDerivWithinAt (t : ℝ) hchart
    have hmin : IsLocalMinOn (fun r => l (extChartAt I₂ (g t) (g r))) (Icc 0 1) (t : ℝ) := by
      filter_upwards [hpos] with r hr
      change l (extChartAt I₂ (g t) (g t)) ≤ l (extChartAt I₂ (g t) (g r))
      rw [gt, h0]
      exact hr
    have h := hmin.hasFDerivWithinAt_nonneg hlc hdir
    have e : mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (t : ℝ)
        (1 : ℝ) = one t := by
      have h1 := mfderivWithin_projIcc_one (x := (0 : ℝ)) (y := 1) t.2
      have key : ∀ r : unitInterval, r = t →
          (show EuclideanSpace ℝ (Fin 1) from one r) = one t := fun r h => by
        subst h
        rfl
      exact h1.trans (key _ hpt)
    have edir : mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (t : ℝ)
        dir = dir • one t := by
      have h2 := ContinuousLinearMap.map_smul (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from
        mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (t : ℝ)) dir 1
      rw [smul_eq_mul, mul_one] at h2
      exact h2.trans (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => dir • v) e)
    have value : l (DH t (((0 : ℝ →L[ℝ] (Fin (2 * k + 1) → ℝ)).prod
        (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (t : ℝ))) dir)) =
        dir * l (DH t (0, one t)) := by
      have ev : ((0 : ℝ →L[ℝ] (Fin (2 * k + 1) → ℝ)).prod
          (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (t : ℝ))) dir =
          dir • (((0 : Fin (2 * k + 1) → ℝ), (show EuclideanSpace ℝ (Fin 1) from one t)) :
            (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) := by
        refine Prod.ext (smul_zero dir).symm ?_
        exact edir
      rw [ev, map_smul, map_smul, smul_eq_mul]
    exact h.trans_eq value
  have z0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  have z1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  have mf : ∀ (t : unitInterval) (f : P.manifold → c.total),
      (∀ a ∈ T.complement, Hb (a, t) = f a) → ∀ v : Fin (2 * k + 1) → ℝ,
      DH t (v, 0) = (show (Fin (2 * k + 1) → ℝ) →L[ℝ]
        (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from mfderiv J I₂ f y.1) v := by
    intro t f hf v
    have hev : f =ᶠ[𝓝 y.1] fun a => Hb (a, t) := by
      filter_upwards [T.complement.2.mem_nhds y.2] with a ha
      exact (hf a ha).symm
    have h : mfderiv J I₂ (fun a => Hb (a, t)) y.1 =
        (mfderiv I₂ I₂ Hb (y.1, t)).comp (mfderiv J I₂ (fun a : P.manifold => (a, t)) y.1) :=
      mfderiv_comp (I' := I₂) (f := fun a : P.manifold => (a, t)) y.1
        ((Hbsmooth _ (hyO t)).1.mdifferentiableAt (by simp))
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    rw [mfderiv_prod_left] at h
    rw [hev.mfderiv_eq]
    exact (DFunLike.congr_fun h v).symm
  obtain ⟨Fl, hFl, hFls⟩ := G.restrict_lower
  obtain ⟨Fu, hFu, hFus⟩ := G.restrict_upper
  have hrank : ∀ t : unitInterval, ∀ a, V t a = (a.1, a.2 0 • one t) := fun _ _ => rfl
  have κ0 : κ 0 = P.degreeOne.orientation.sign x := by
    set β := frameAt (ξ := ξ) (P.map y.1) with hβdef
    have hβ : IsNormalFrame ξ (P.map y.1) β := isNormalFrame_frameAt _
    have h0 : Hb (y.1, 0) = c.lower y.1 := lower y.1 y.2
    have hβG : IsNormalFrame ξ (G.map (Hb (y.1, 0))) β := by
      rw [h0, G.map_lower]
      exact hβ
    set Dl : (Fin (2 * k + 1) → ℝ) →L[ℝ] (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      mfderiv J I₂ c.lower y.1 with hDl
    have Dli : Injective Dl :=
      (c.lower_isSmoothEmbedding.isImmersion.isImmersionAt y.1).mfderiv_injective (by simp)
    obtain ⟨lam, lD, lne, lbase, lpos⟩ := exists_boundaryCovector c.lower
      c.lower_isSmoothEmbedding.contMDiff
      (fun a => by
        rw [c.boundary_total]
        exact Or.inl (Or.inl (mem_range_self a))) hy Dl hDl Dli
    set γ0 := DH 0 (0, one 0) with hγ0def
    have eA : (As 0).toLinearMap = boundaryFrame Dl (-γ0) := by
      refine LinearMap.ext fun p => ?_
      obtain ⟨v, t⟩ := p
      rw [boundaryFrame_apply, smul_neg, sub_neg_eq_add]
      change DH 0 (v, t 0 • one 0) = Dl v + t 0 • γ0
      have e : (((v, t 0 • (show EuclideanSpace ℝ (Fin 1) from one 0))) :
          (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) =
          (v, 0) + t 0 • ((0 : Fin (2 * k + 1) → ℝ),
            (show EuclideanSpace ℝ (Fin 1) from one 0)) :=
        Prod.ext (by simp) (by simp)
      refine (congrArg (DH 0) e).trans ?_
      rw [map_add, map_smul, mf 0 c.lower lower v]
    have hγnr : lam γ0 ≠ 0 := by
      intro h
      have hk' : LinearMap.det (boundaryFrame Dl (-γ0)) ≠ 0 := by
        rw [← eA]
        exact Asne 0
      have inj := (LinearEquiv.bijective (LinearMap.equivOfDetNeZero _ hk')).surjective
      obtain ⟨v, hv⟩ : ∃ v : (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1), lam v ≠ 0 := by
        by_contra hc
        push Not at hc
        exact lne (ContinuousLinearMap.ext hc)
      obtain ⟨⟨u, t⟩, hu⟩ := inj v
      change boundaryFrame Dl (-γ0) (u, t) = v at hu
      rw [← hu, boundaryFrame_apply, smul_neg, sub_neg_eq_add, map_add, map_smul, lD, h,
        smul_zero, add_zero] at hv
      exact hv rfl
    have hγpos : 0 ≤ lam γ0 := by
      have h := mind lam 0 1 (by
          have hc : Continuous fun r => Hb (y.1, projIcc 0 1 zero_le_one r) := by
            refine continuous_iff_continuousAt.2 fun r => ?_
            exact ((Hbsmooth _ (hyO _)).1.continuousAt.comp
              (f := fun r => ((y.1, projIcc (0 : ℝ) 1 zero_le_one r) : P.manifold × unitInterval))
              (continuous_const.prodMk continuous_projIcc).continuousAt)
          have h1 : Hb (y.1, projIcc 0 1 zero_le_one 0) = c.lower y.1 := by
            rw [projIcc_left]
            exact h0
          have h2 := hc.continuousAt.preimage_mem_nhds (x := (0 : ℝ))
            ((chartAt (ModelProd (ManifoldHalfSpace (2 * k + 1)) (EuclideanHalfSpace 1))
              (c.lower y.1)).open_source.mem_nhds (by
                rw [h1]
                exact mem_chart_source _ _))
          refine mem_nhdsWithin_of_mem_nhds ?_
          filter_upwards [h2] with r hr
          rw [h0]
          exact lpos _ hr) (by rw [h0]; exact lbase)
        (by
          rw [z0]
          exact mem_posTangentConeAt_of_segment_subset (by
            rw [zero_add, segment_eq_Icc zero_le_one]))
      rwa [one_mul] at h
    have hγ : 0 < lam γ0 := lt_of_le_of_ne hγpos (Ne.symm hγnr)
    have hν : 0 < lam (G.inward y.1) := by
      have hcone := G.isInwardNormal_inward.mem_cone y.1
      have h1 : 0 ≤ lam (G.inward y.1) := by
        have hmin : IsLocalMinOn lam (range I₂)
            (extChartAt I₂ (c.lower y.1) (c.lower y.1)) := by
          have hsrc := (chartAt (ModelProd (ManifoldHalfSpace (2 * k + 1)) (EuclideanHalfSpace 1))
            (c.lower y.1)).open_source.mem_nhds (mem_chart_source _ (c.lower y.1))
          have h3 : ∀ᶠ v in 𝓝[range I₂] (extChartAt I₂ (c.lower y.1) (c.lower y.1)),
              0 ≤ lam v := by
            have h4 : (extChartAt I₂ (c.lower y.1)).target ∈
                𝓝[range I₂] (extChartAt I₂ (c.lower y.1) (c.lower y.1)) :=
              extChartAt_target_mem_nhdsWithin (c.lower y.1)
            filter_upwards [h4] with v hv
            have h5 := (extChartAt I₂ (c.lower y.1)).map_target hv
            rw [extChartAt_source] at h5
            have h6 := lpos _ h5
            rwa [(extChartAt I₂ (c.lower y.1)).right_inv hv] at h6
          filter_upwards [h3] with v hv
          rw [lbase]
          exact hv
        exact hmin.hasFDerivWithinAt_nonneg lam.hasFDerivAt.hasFDerivWithinAt hcone
      refine lt_of_le_of_ne h1 fun h => G.isInwardNormal_inward.notMem_range y.1 ?_
      have hker : (show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from G.inward y.1) ∈
          LinearMap.range Dl.toLinearMap := by
        have hle : LinearMap.range Dl.toLinearMap ≤ LinearMap.ker lam.toLinearMap := by
          rintro _ ⟨v, rfl⟩
          exact lD v
        have hr : finrank ℝ (LinearMap.range Dl.toLinearMap) = 2 * k + 1 := by
          rw [LinearMap.finrank_range_of_inj Dli, finrank_fin_fun]
        have hkd : finrank ℝ (LinearMap.ker lam.toLinearMap) < 2 * k + 2 := by
          have hne : LinearMap.ker lam.toLinearMap ≠ ⊤ := by
            intro h
            refine lne (ContinuousLinearMap.ext fun v => ?_)
            exact LinearMap.congr_fun (LinearMap.ker_eq_top.1 h) v
          refine (Submodule.finrank_lt hne).trans_eq ?_
          rw [finrank_prod, finrank_fin_fun, finrank_euclideanSpace_fin]
        rw [Submodule.eq_of_le_of_finrank_le hle (by omega)]
        exact h.symm
      exact hker
    have hsg := sign_det_boundaryFrame_eq Dl Dli lam lD lne γ0 (G.inward y.1) hγ.ne'
      (div_pos hν hγ)
    have hres := det_framingAt_of_isBoundaryRestriction G.framing c.lower G.inward Fl hFl y.1 β
    have hP := sign_det_framingAt_of_stablyHomotopic (J := J) hFls y.1 β hβ
    have hεx := hε x β (by rw [hx]; exact hβ)
    refine Units.ext ?_
    rw [κval 0 β hβG, hεx, hx]
    have elift : lift 0 = x.1.2 := hp.liftPath_zero γ x.1.2 hγ0
    rw [elift]
    refine congrArg (fun r : ℤ => (ε.sign x.1.2 β : ℤ) * r) ?_
    rw [detL, hP, hres, eA, signType_coe_mul, signType_coe_mul, h0]
    exact congrArg (fun r : SignType => (SignType.sign (LinearMap.det
      (framingAt (J := I₂) G.framing (c.lower y.1) β)) : ℤ) * (r : ℤ)) hsg.symm
  set Ds : (Fin (2 * k + 1) → ℝ) →L[ℝ] (Fin (2 * k + 1) → ℝ) := mfderiv J J s.old y with hDs
  have κ1 : (κ 1 : ℤ) = (framingSign (J := J) Q.framing ε x' : ℤ) *
      (SignType.sign (LinearMap.det Ds.toLinearMap) : ℤ) := by
    set β := frameAt (ξ := ξ) (Q.map (s.old y)) with hβdef
    have hβ : IsNormalFrame ξ (Q.map (s.old y)) β := isNormalFrame_frameAt _
    have h1 : Hb (y.1, 1) = c.upper (s.old y) := upper y
    have hβG : IsNormalFrame ξ (G.map (Hb (y.1, 1))) β := by
      rw [h1, G.map_upper]
      exact hβ
    set Du : (Fin (2 * k + 1) → ℝ) →L[ℝ] (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      mfderiv J I₂ c.upper (s.old y) with hDu
    have Dui : Injective Du :=
      (c.upper_isSmoothEmbedding.isImmersion.isImmersionAt (s.old y)).mfderiv_injective (by simp)
    have hy' : J.IsInteriorPoint (s.old y) := by
      have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
      have hyc : J.IsInteriorPoint y :=
        J.isInteriorPoint_iff_isInteriorPoint_val.2 hy
      exact (s.old_isSmoothOpenEmbedding.isLocalDiffeomorph y).isInteriorPoint_iff hn |>.1 hyc
    obtain ⟨lam, lD, lne, lbase, lpos⟩ := exists_boundaryCovector c.upper
      c.upper_isSmoothEmbedding.contMDiff
      (fun a => by
        rw [c.boundary_total]
        exact Or.inr ⟨a, rfl⟩) hy' Du hDu Dui
    set γ1 := DH 1 (0, one 1) with hγ1def
    have mf1 : ∀ v, DH 1 (v, 0) = Du (Ds v) := by
      intro v
      let f : P.manifold → c.total := fun a =>
        if h : a ∈ T.complement then c.upper (s.old ⟨a, h⟩) else c.lower a
      have hf : ∀ a ∈ T.complement, Hb (a, 1) = f a := by
        intro a ha
        change _ = dite _ _ _
        rw [dite_eq_left ha]
        exact upper ⟨a, ha⟩
      have hsmold : ContMDiff J J ∞ s.old := s.old_isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
      have hfsub : (fun a : T.complement => f a.1) = c.upper ∘ s.old :=
        funext fun a => dite_eq_left a.2
      have hfs : ContMDiffAt J I₂ ∞ f y.1 := by
        refine (contMDiffAt_subtype_iff (U := T.complement) (x := y)).1 ?_
        rw [hfsub]
        exact (c.upper_isSmoothEmbedding.contMDiff.comp hsmold) y
      have e₁ : mfderiv J I₂ (fun a : T.complement => f a.1) y =
          (mfderiv J I₂ f y.1).comp (mfderiv J J (Subtype.val : T.complement → P.manifold) y) :=
        mfderiv_comp (I' := J) y (hfs.mdifferentiableAt (by simp))
          (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      rw [mfderiv_opens_val, hfsub] at e₁
      have e₂ : mfderiv J I₂ (c.upper ∘ s.old) y =
          (mfderiv J I₂ c.upper (s.old y)).comp (mfderiv J J s.old y) :=
        mfderiv_comp (I' := J) y
          (c.upper_isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
          (hsmold.mdifferentiableAt (by simp))
      rw [mf 1 f hf v]
      exact ((DFunLike.congr_fun e₁ v).symm.trans (DFunLike.congr_fun e₂ v))
    have eA : (As 1).toLinearMap = boundaryFrame Du (-γ1) ∘ₗ
        LinearMap.prodMap Ds.toLinearMap LinearMap.id := by
      refine LinearMap.ext fun p => ?_
      obtain ⟨v, t⟩ := p
      change DH 1 (v, t 0 • one 1) = boundaryFrame Du (-γ1) (Ds v, t)
      rw [boundaryFrame_apply, smul_neg, sub_neg_eq_add]
      have e : (((v, t 0 • (show EuclideanSpace ℝ (Fin 1) from one 1))) :
          (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) =
          (v, 0) + t 0 • ((0 : Fin (2 * k + 1) → ℝ),
            (show EuclideanSpace ℝ (Fin 1) from one 1)) :=
        Prod.ext (by simp) (by simp)
      refine (congrArg (DH 1) e).trans ?_
      rw [map_add, map_smul, mf1 v]
    have dA : LinearMap.det (As 1).toLinearMap =
        LinearMap.det (boundaryFrame Du (-γ1)) * LinearMap.det Ds.toLinearMap := by
      rw [eA]
      refine (LinearMap.det_comp _ _).trans (congrArg _ ?_)
      rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    have hk' : LinearMap.det (boundaryFrame Du (-γ1)) ≠ 0 :=
      left_ne_zero_of_mul (dA ▸ Asne 1)
    have hγnr : lam γ1 ≠ 0 := by
      intro h
      have surj := (LinearEquiv.bijective (LinearMap.equivOfDetNeZero _ hk')).surjective
      obtain ⟨v, hv⟩ : ∃ v : (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1), lam v ≠ 0 := by
        by_contra hc
        push Not at hc
        exact lne (ContinuousLinearMap.ext hc)
      obtain ⟨⟨u, t⟩, hu⟩ := surj v
      change boundaryFrame Du (-γ1) (u, t) = v at hu
      rw [← hu, boundaryFrame_apply, smul_neg, sub_neg_eq_add, map_add, map_smul, lD, h,
        smul_zero, add_zero] at hv
      exact hv rfl
    have hγneg : lam γ1 ≤ 0 := by
      have h := mind lam 1 (-1) (by
          have hc : Continuous fun r => Hb (y.1, projIcc 0 1 zero_le_one r) := by
            refine continuous_iff_continuousAt.2 fun r => ?_
            exact ((Hbsmooth _ (hyO _)).1.continuousAt.comp
              (f := fun r => ((y.1, projIcc (0 : ℝ) 1 zero_le_one r) : P.manifold × unitInterval))
              (continuous_const.prodMk continuous_projIcc).continuousAt)
          have h2' : Hb (y.1, projIcc 0 1 zero_le_one 1) = c.upper (s.old y) := by
            rw [projIcc_right]
            exact h1
          have h2 := hc.continuousAt.preimage_mem_nhds (x := (1 : ℝ))
            ((chartAt (ModelProd (ManifoldHalfSpace (2 * k + 1)) (EuclideanHalfSpace 1))
              (c.upper (s.old y))).open_source.mem_nhds (by
                rw [h2']
                exact mem_chart_source _ _))
          refine mem_nhdsWithin_of_mem_nhds ?_
          filter_upwards [h2] with r hr
          rw [h1]
          exact lpos _ hr) (by rw [h1]; exact lbase)
        (by
          rw [z1]
          exact mem_posTangentConeAt_of_segment_subset (by
            rw [show (1 : ℝ) + -1 = 0 by norm_num, segment_symm, segment_eq_Icc zero_le_one]))
      change 0 ≤ -1 * lam γ1 at h
      linarith
    have hγ : lam γ1 < 0 := lt_of_le_of_ne hγneg hγnr
    have hν : 0 < lam (G.inward' (s.old y)) := by
      have hcone := G.isInwardNormal_inward'.mem_cone (s.old y)
      have h1' : 0 ≤ lam (G.inward' (s.old y)) := by
        have hmin : IsLocalMinOn lam (range I₂)
            (extChartAt I₂ (c.upper (s.old y)) (c.upper (s.old y))) := by
          have h3 : ∀ᶠ v in 𝓝[range I₂] (extChartAt I₂ (c.upper (s.old y)) (c.upper (s.old y))),
              0 ≤ lam v := by
            have h4 : (extChartAt I₂ (c.upper (s.old y))).target ∈
                𝓝[range I₂] (extChartAt I₂ (c.upper (s.old y)) (c.upper (s.old y))) :=
              extChartAt_target_mem_nhdsWithin (c.upper (s.old y))
            filter_upwards [h4] with v hv
            have h5 := (extChartAt I₂ (c.upper (s.old y))).map_target hv
            rw [extChartAt_source] at h5
            have h6 := lpos _ h5
            rwa [(extChartAt I₂ (c.upper (s.old y))).right_inv hv] at h6
          filter_upwards [h3] with v hv
          rw [lbase]
          exact hv
        exact hmin.hasFDerivWithinAt_nonneg lam.hasFDerivAt.hasFDerivWithinAt hcone
      refine lt_of_le_of_ne h1' fun h => G.isInwardNormal_inward'.notMem_range (s.old y) ?_
      have hker : (show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          G.inward' (s.old y)) ∈ LinearMap.range Du.toLinearMap := by
        have hle : LinearMap.range Du.toLinearMap ≤ LinearMap.ker lam.toLinearMap := by
          rintro _ ⟨v, rfl⟩
          exact lD v
        have hr : finrank ℝ (LinearMap.range Du.toLinearMap) = 2 * k + 1 := by
          rw [LinearMap.finrank_range_of_inj Dui, finrank_fin_fun]
        have hkd : finrank ℝ (LinearMap.ker lam.toLinearMap) < 2 * k + 2 := by
          have hne : LinearMap.ker lam.toLinearMap ≠ ⊤ := by
            intro h
            refine lne (ContinuousLinearMap.ext fun v => ?_)
            exact LinearMap.congr_fun (LinearMap.ker_eq_top.1 h) v
          refine (Submodule.finrank_lt hne).trans_eq ?_
          rw [finrank_prod, finrank_fin_fun, finrank_euclideanSpace_fin]
        rw [Submodule.eq_of_le_of_finrank_le hle (by omega)]
        exact h.symm
      exact hker
    have hsg := sign_det_boundaryFrame_eq Du Dui lam lD lne γ1
      (-(show (Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from G.inward' (s.old y)))
      hγ.ne (by
        rw [map_neg]
        exact div_pos_of_neg_of_neg (neg_neg_of_pos hν) hγ)
    have hres := det_framingAt_of_isBoundaryRestriction G.framing c.upper (fun a => -G.inward' a)
      Fu hFu (s.old y) β
    have hQ := sign_det_framingAt_of_stablyHomotopic (J := J) hFus (s.old y) β hβ
    let x₁ : Cover U Q.map := ⟨(s.old y, lift 1), by
      have h := plift 1
      rw [h1, G.map_upper] at h
      exact h.symm⟩
    have hbase : framingSign (J := J) Q.framing ε x' = framingSign (J := J) Q.framing ε x₁ := by
      have e := framingSign_eq_baseSign (J := J) Q.framing ε
      rw [e x', e x₁, hx']
    have hx₁ : (framingSign (J := J) Q.framing ε x₁ : ℤ) = ε.sign (lift 1) β *
        (SignType.sign (LinearMap.det (framingAt (J := J) Q.framing (s.old y) β)) : ℤ) :=
      framingSign_eq (J := J) Q.framing ε x₁ β hβ
    rw [κval 1 β hβG, hbase, hx₁]
    change (ε.sign (lift 1) β : ℤ) * (SignType.sign (LinearMap.det (L 1 β)) : ℤ) =
      (ε.sign (lift 1) β : ℤ) *
        (SignType.sign (LinearMap.det (framingAt (J := J) Q.framing (s.old y) β)) : ℤ) *
        (SignType.sign (LinearMap.det Ds.toLinearMap) : ℤ)
    rw [mul_assoc]
    refine congrArg (fun r : ℤ => (ε.sign (lift 1) β : ℤ) * r) ?_
    rw [detL, hQ, hres, dA, signType_coe_mul, signType_coe_mul, signType_coe_mul, h1, mul_assoc]
    exact congrArg (fun r : SignType => (SignType.sign (LinearMap.det
      (framingAt (J := I₂) G.framing (c.upper (s.old y)) β)) : ℤ) *
        ((r : ℤ) * (SignType.sign (LinearMap.det Ds.toLinearMap) : ℤ))) hsg.symm
  have hQx : Q.degreeOne.orientation.sign x' = framingSign (J := J) Q.framing ε x' := by
    have h := hsign x'
    rw [hη1, one_mul] at h
    exact h
  change (Q.degreeOne.orientation.sign x' : ℤ) *
    (SignType.sign (LinearMap.det Ds.toLinearMap) : ℤ) = _
  rw [hQx, ← κ1, κ01, κ0]

end Transport

end Novikov.WallSurgery.Odd
