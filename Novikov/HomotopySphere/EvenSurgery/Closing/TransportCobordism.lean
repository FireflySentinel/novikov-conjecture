module

public import Novikov.HomotopySphere.EvenSurgery.Closing.CollarNormal
public import Novikov.HomotopySphere.EvenSurgery.Closing.TransportMatrix
public import Novikov.HomotopySphere.EvenSurgery.Closing.TransportSide

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module Bundle Filter
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel cobordismModel CompactManifold BoundaryParametrization
  HandleSphere RelativeCobordism)
open SmoothCobordism.MorseExistence
open WallSurgery.Normal (ProjectionBundle StableFraming appendStab continuous_smul_tangent
  continuous_add_tangent IsBoundaryRestriction IsInwardNormal)

local notation "EW " n:max => (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)

theorem mfderiv_ne_zero_of_transverse {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) M] {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) W]
    {g : W → ℝ} {j : M → W} {x : M} {a : ℝ}
    (hg : MDifferentiableAt (cobordismModel (n + 1)) 𝓘(ℝ) g (j x))
    (hj : MDifferentiableAt (manifoldModel (n + 1)) (cobordismModel (n + 1)) j x)
    (hinj : Injective (mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) j x))
    (hconst : ∀ y, g (j y) = a)
    (hcrit : mfderiv (cobordismModel (n + 1)) 𝓘(ℝ) g (j x) ≠ 0)
    {ν : TangentSpace (cobordismModel (n + 1)) (j x)}
    (hν : ν ∉ range (mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) j x)) :
    mfderiv (cobordismModel (n + 1)) 𝓘(ℝ) g (j x) ν ≠ 0 := by
  intro h0
  set D : (Fin (n + 1) → ℝ) →L[ℝ] EW n :=
    mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) j x with hD
  set l : EW n →L[ℝ] ℝ := mfderiv (cobordismModel (n + 1)) 𝓘(ℝ) g (j x) with hl
  have hcomp := mfderiv_comp (I' := cobordismModel (n + 1)) x hg hj
  have hc : (g ∘ j) = fun _ => a := funext hconst
  rw [hc, mfderiv_const] at hcomp
  have hle : LinearMap.range D.toLinearMap ≤ LinearMap.ker l.toLinearMap := by
    rintro _ ⟨u, rfl⟩
    exact (DFunLike.congr_fun hcomp u).symm
  have hdim : finrank ℝ (LinearMap.ker l.toLinearMap) ≤
      finrank ℝ (LinearMap.range D.toLinearMap) := by
    have hlt : LinearMap.ker l.toLinearMap < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => hcrit ?_
      change l = 0
      exact ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.1 h)
    have h₁ := Submodule.finrank_lt hlt.ne
    have h₂ := LinearMap.finrank_range_of_inj (f := D.toLinearMap) hinj
    rw [finrank_prod, finrank_fin_fun, finrank_euclideanSpace_fin] at h₁
    rw [finrank_fin_fun] at h₂
    omega
  have heq := Submodule.eq_of_le_of_finrank_le hle hdim
  have hmem : (show EW n from ν) ∈ LinearMap.ker l.toLinearMap := h0
  rw [← heq] at hmem
  exact hν hmem

theorem mfderiv_nonneg_of_cone {n : ℕ} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)) W]
    [IsManifold (cobordismModel (n + 1)) ∞ W] {g : W → ℝ} {p : W}
    (hg : MDifferentiableAt (cobordismModel (n + 1)) 𝓘(ℝ) g p) (hmin : ∀ x, g p ≤ g x)
    {v : TangentSpace (cobordismModel (n + 1)) p}
    (hv : (show EW n from v) ∈ posTangentConeAt (range (cobordismModel (n + 1)))
      (extChartAt (cobordismModel (n + 1)) p p)) :
    0 ≤ (show ℝ from mfderiv (cobordismModel (n + 1)) 𝓘(ℝ) g p v) := by
  have h : IsLocalMinOn (g ∘ (extChartAt (cobordismModel (n + 1)) p).symm)
      (range (cobordismModel (n + 1))) (extChartAt (cobordismModel (n + 1)) p p) := by
    refine Eventually.of_forall fun b => ?_
    change g ((extChartAt (cobordismModel (n + 1)) p).symm
      (extChartAt (cobordismModel (n + 1)) p p)) ≤ _
    rw [extChartAt_to_inv]
    exact hmin _
  exact h.hasFDerivWithinAt_nonneg hg.hasMFDerivAt.2 hv

variable {n t : ℕ} {S : OrientedHomotopySphere.{0} n}
  (e : S.space ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1))
  {V V' : CompactManifold.{0} (manifoldModel (n + 1))} {B : CompactManifold.{0} (closedModel n)}
  (c : RelativeCobordism V V' B)
  (β : BoundaryParametrization S.toCompactManifold V)
  (β' : BoundaryParametrization S.toCompactManifold V')
  (φ : S.toCompactManifold ≃ₘ⟮closedModel n, closedModel n⟯ B)

def sideSphere (u : HandleSphere (n + 1)) : B := φ (e.symm u)

theorem contMDiff_sideSphere :
    ContMDiff (𝓡 n) (closedModel n) ∞ (sideSphere e φ) :=
  φ.contMDiff.comp e.symm.contMDiff

def sideDirection (u : HandleSphere (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin n → ℝ) :=
  mfderiv (𝓡 (n + 1)) (closedModel n) (sideSphere e φ ∘ direction (n := n))
    (u : EuclideanSpace ℝ (Fin (n + 1)))

def sideDerivative (q : B × unitInterval) : ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] EW n :=
  mfderiv (sideModel n) (cobordismModel (n + 1)) c.side q

def sideTime (q : B × unitInterval) : EW n :=
  sideDerivative c q (show (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1) from unitField q)

def sideLinear (q : B × unitInterval) (u : HandleSphere (n + 1)) (Y : EW n) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EW n :=
  (sideDerivative c q).toLinearMap ∘ₗ
      (LinearMap.inl ℝ (Fin n → ℝ) (EuclideanSpace ℝ (Fin 1))) ∘ₗ
        (sideDirection e φ u).toLinearMap +
    (innerSL ℝ (u : EuclideanSpace ℝ (Fin (n + 1)))).toLinearMap.smulRight Y

theorem injective_sideDerivative (q : B × unitInterval) : Injective (sideDerivative c q) :=
  (c.side_isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) q :)

theorem mdifferentiableAt_side (q : B × unitInterval) :
    MDifferentiableAt (sideModel n) (cobordismModel (n + 1)) c.side q :=
  c.side_isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp)

theorem mfderiv_side_comp {g : c.total → ℝ}
    (hg : ContMDiff (cobordismModel (n + 1)) 𝓘(ℝ) ∞ g) (q : B × unitInterval)
    (v : (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) :
    (show ℝ from mfderiv (cobordismModel (n + 1)) 𝓘(ℝ) g (c.side q) (sideDerivative c q v)) =
      (show ℝ from mfderiv (sideModel n) 𝓘(ℝ) (g ∘ c.side) q v) := by
  have h := mfderiv_comp (I' := cobordismModel (n + 1)) q (g := g) (f := c.side)
    (hg.mdifferentiableAt (by simp)) (mdifferentiableAt_side c q)
  exact (DFunLike.congr_fun h v).symm

theorem mfderiv_val_unitField {n : ℕ} {B : CompactManifold.{0} (closedModel n)}
    (q : B × unitInterval) :
    (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) q.2
      (show EuclideanSpace ℝ (Fin 1) from (unitField q).2)) = 1 := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have val : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) q.2 :=
    (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiable h1 _
  have c2 := mfderiv_comp q (I' := 𝓡∂ 1) (g := (Subtype.val : unitInterval → ℝ))
    (f := Prod.snd) val (mdifferentiableAt_snd (I := closedModel n) (I' := 𝓡∂ 1))
  rw [mfderiv_snd] at c2
  have t1 := mfderiv_time_unitField (k := n) q
  rw [show (fun y : B × unitInterval => (y.2 : ℝ)) = Subtype.val ∘ Prod.snd from rfl] at t1
  exact (DFunLike.congr_fun c2 (unitField q)).symm.trans t1

theorem sideLinear_injective {h : c.total → ℝ}
    (hs : ContMDiff (cobordismModel (n + 1)) 𝓘(ℝ) ∞ h) (h0 : ∀ q, h (c.side q) = 0)
    (u : HandleSphere (n + 1)) (τ : unitInterval) (Y : EW n)
    (hY : 0 < (show ℝ from mfderiv (cobordismModel (n + 1)) 𝓘(ℝ) h
      (c.side (sideSphere e φ u, τ)) Y))
    (z : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ)
    (hz : sideLinear e c φ (sideSphere e φ u, τ) u Y z +
      a • sideTime c (sideSphere e φ u, τ) = 0) : z = 0 ∧ a = 0 := by
  set q : B × unitInterval := (sideSphere e φ u, τ) with hq
  set D : EW n →L[ℝ] ℝ := mfderiv (cobordismModel (n + 1)) 𝓘(ℝ) h (c.side q) with hD
  have vanish (v : (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) : D (sideDerivative c q v) = 0 := by
    have e1 : h ∘ c.side = fun _ => 0 := funext h0
    refine (mfderiv_side_comp c hs q v).trans ?_
    rw [e1, mfderiv_const]
    rfl
  set w : Fin n → ℝ := sideDirection e φ u z with hw
  set r : ℝ := Inner.inner ℝ (u : EuclideanSpace ℝ (Fin (n + 1))) z with hr
  change sideDerivative c q (w, 0) + r • Y +
    a • sideDerivative c q (show (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1) from unitField q) = 0 at hz
  have hr0 : r = 0 := by
    have := congrArg D hz
    rw [map_add, map_add, map_smul, map_smul, vanish, vanish, smul_zero, zero_add, add_zero,
      map_zero, smul_eq_mul, mul_eq_zero] at this
    exact this.resolve_right hY.ne'
  rw [hr0, zero_smul, add_zero, ← map_smul, ← map_add] at hz
  have hv := injective_sideDerivative c q (hz.trans (map_zero _).symm)
  have u2 : (show EuclideanSpace ℝ (Fin 1) from (unitField q).2) ≠ 0 := by
    intro hu
    have := mfderiv_val_unitField q
    set Dv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) q.2 with hDv
    change Dv (show EuclideanSpace ℝ (Fin 1) from (unitField q).2) = 1 at this
    rw [hu, map_zero] at this
    exact zero_ne_one this
  have a0 : a = 0 := by
    have := congrArg Prod.snd hv
    change (0 : EuclideanSpace ℝ (Fin 1)) + a • (show EuclideanSpace ℝ (Fin 1) from
      (unitField q).2) = 0 at this
    rw [zero_add, smul_eq_zero] at this
    exact this.resolve_right u2
  have w0 : w = 0 := by
    have := congrArg Prod.fst hv
    have e1 : (show (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1) from unitField q).1 = 0 := rfl
    change w + a • _ = 0 at this
    rwa [a0, zero_smul, add_zero] at this
  refine ⟨?_, a0⟩
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have d := (contMDiffAt_direction u).mdifferentiableAt h1
  have chain := mfderiv_comp_of_eq (I := 𝓡 (n + 1)) (I' := 𝓡 n) (I'' := closedModel n)
    (g := sideSphere e φ) (f := direction (n := n)) (x := (u : EuclideanSpace ℝ (Fin (n + 1))))
    ((contMDiff_sideSphere e φ).mdifferentiableAt (x := u) h1) d (direction_coe u)
  have move : ∀ y : HandleSphere (n + 1), y = u → ∀ b : EuclideanSpace ℝ (Fin n),
      (show Fin n → ℝ from mfderiv (𝓡 n) (closedModel n) (sideSphere e φ) y b) =
        (show Fin n → ℝ from mfderiv (𝓡 n) (closedModel n) (sideSphere e φ) u b) := by
    rintro y rfl b
    rfl
  set b : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 (n + 1)) (𝓡 n) (direction (n := n))
    (u : EuclideanSpace ℝ (Fin (n + 1))) z with hb
  have inj : Injective (mfderiv (𝓡 n) (closedModel n) (sideSphere e φ) u) := by
    have c1 := mfderiv_comp (I' := closedModel n) u (g := φ.symm) (f := sideSphere e φ)
      (φ.symm.contMDiff.mdifferentiableAt h1)
      ((contMDiff_sideSphere e φ).mdifferentiableAt h1)
    have e1 : φ.symm ∘ sideSphere e φ = e.symm := funext fun y => φ.symm_apply_apply _
    rw [e1] at c1
    have i1 := (e.symm.isLocalDiffeomorph u).mfderivToContinuousLinearEquiv h1 |>.injective
    intro x y hxy
    refine i1 ?_
    exact (DFunLike.congr_fun c1 x).trans ((congrArg
      (mfderiv (closedModel n) (closedModel n) φ.symm (sideSphere e φ u)) hxy).trans
        (DFunLike.congr_fun c1 y).symm)
  have b0 : b = 0 := by
    refine inj (Eq.trans ?_ (map_zero _).symm)
    exact ((DFunLike.congr_fun chain z).trans (move _ (direction_coe u) _)).symm.trans w0
  have o := injective_mfderiv_direction_orthogonal u z b0
  rwa [← hr, hr0, zero_smul] at o

theorem continuous_sideDirection (w : EuclideanSpace ℝ (Fin (n + 1))) :
    Continuous fun u : HandleSphere (n + 1) =>
      (⟨sideSphere e φ u, sideDirection e φ u w⟩ : TangentBundle (closedModel n) B) := by
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := {0}ᶜ
  have Uo : IsOpen U := isOpen_compl_singleton
  have smooth : ContMDiffOn (𝓡 (n + 1)) (closedModel n) ∞
      (sideSphere e φ ∘ direction (n := n)) U :=
    (contMDiff_sideSphere e φ).comp_contMDiffOn contMDiffOn_direction
  have tc := smooth.continuousOn_tangentMapWithin (mod_cast le_top) Uo.uniqueMDiffOn
  have lift : Continuous fun u : HandleSphere (n + 1) =>
      (tangentBundleModelSpaceHomeomorph (𝓡 (n + 1))).symm
        ((u : EuclideanSpace ℝ (Fin (n + 1))), w) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 (n + 1))).symm.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)
  have ne (u : HandleSphere (n + 1)) : (u : EuclideanSpace ℝ (Fin (n + 1))) ∈ U :=
    ne_zero_of_mem_unit_sphere u
  refine (tc.comp_continuous lift fun u => ne u).congr fun u => ?_
  have move : ∀ (x : EuclideanSpace ℝ (Fin (n + 1))), x = (u : EuclideanSpace ℝ (Fin (n + 1))) →
      (⟨(sideSphere e φ ∘ direction (n := n)) x,
        mfderiv (𝓡 (n + 1)) (closedModel n) (sideSphere e φ ∘ direction (n := n)) x w⟩ :
          TangentBundle (closedModel n) B) =
      ⟨sideSphere e φ u, sideDirection e φ u w⟩ := by
    rintro x rfl
    exact Bundle.TotalSpace.ext (congrArg (sideSphere e φ) (direction_coe u)) HEq.rfl
  refine Eq.trans ?_ (move _ rfl)
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderivWithin (𝓡 (n + 1)) (closedModel n) (sideSphere e φ ∘ direction (n := n)) U
    (u : EuclideanSpace ℝ (Fin (n + 1))) w = _
  rw [mfderivWithin_of_isOpen Uo (ne u)]

theorem continuous_sideDerivative {Z : Type*} [TopologicalSpace Z] (q : Z → B × unitInterval)
    (v : Z → (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
    (h : Continuous fun z => (⟨q z, v z⟩ : TangentBundle (sideModel n) (B × unitInterval))) :
    Continuous fun z => (⟨c.side (q z), sideDerivative c (q z) (v z)⟩ :
      TangentBundle (cobordismModel (n + 1)) c.total) :=
  (c.side_isSmoothEmbedding.contMDiff.continuous_tangentMap (mod_cast le_top)).comp h

theorem continuous_sideLinear {Z : Type*} [TopologicalSpace Z] (u : Z → HandleSphere (n + 1))
    (τ : Z → unitInterval) (hu : Continuous u) (hτ : Continuous τ) (Y : Z → EW n)
    (hY : Continuous fun z => (⟨c.side (sideSphere e φ (u z), τ z), Y z⟩ :
      TangentBundle (cobordismModel (n + 1)) c.total)) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    Continuous fun z => (⟨c.side (sideSphere e φ (u z), τ z),
      sideLinear e c φ (sideSphere e φ (u z), τ z) (u z) (Y z) w⟩ :
        TangentBundle (cobordismModel (n + 1)) c.total) := by
  have time : Continuous fun z =>
      (⟨τ z, 0⟩ : TangentBundle (𝓡∂ 1) unitInterval) :=
    (contMDiff_zeroSection (n := ∞) (IB := 𝓡∂ 1) ℝ
      (TangentSpace (𝓡∂ 1) : unitInterval → Type _)).continuous.comp
      hτ
  have pair : Continuous fun z => (⟨(sideSphere e φ (u z), τ z),
      (sideDirection e φ (u z) w, 0)⟩ :
        TangentBundle (sideModel n) (B × unitInterval)) :=
    (contMDiff_equivTangentBundleProd_symm (I := closedModel n) (I' := 𝓡∂ 1) (M := B)
      (M' := unitInterval) (n := ∞)).continuous.comp
        (((continuous_sideDirection e φ w).comp hu).prodMk time)
  have D := continuous_sideDerivative c _ _ pair
  have r : Continuous fun z => Inner.inner ℝ (u z : EuclideanSpace ℝ (Fin (n + 1))) w :=
    (continuous_subtype_val.comp hu).inner continuous_const
  exact continuous_add_tangent (J := cobordismModel (n + 1))
    (p := fun z => c.side (sideSphere e φ (u z), τ z)) D
    (continuous_smul_tangent (J := cobordismModel (n + 1))
      (p := fun z => c.side (sideSphere e φ (u z), τ z)) hY r)

theorem continuous_sideTime {Z : Type*} [TopologicalSpace Z] (q : Z → B × unitInterval)
    (hq : Continuous q) :
    Continuous fun z => (⟨c.side (q z), sideTime c (q z)⟩ :
      TangentBundle (cobordismModel (n + 1)) c.total) :=
  continuous_sideDerivative c q _
    ((contMDiff_unitField (k := n) (B := B)).continuous.comp hq)

theorem matrixHomotopic_of_cobordism {Y : Type*} [TopologicalSpace Y] {ξ : ProjectionBundle Y}
    {ψ : C(c.total, Y)} {φ₁ : C(V, Y)} {φ₂ : C(V', Y)}
    (G : StableFraming (cobordismModel (n + 1)) (ξ.pullback ψ) t) (ha : ξ.amb = 0)
    (hr : ξ.rank = 0)
    (hφ : ∀ x, c.boundary₀ (φ x) = β x) (hφ' : ∀ x, c.boundary₁ (φ x) = β' x)
    (κ : S.space × EuclideanHalfSpace 1 → V)
    (hκ : SmoothCobordism.IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1))
      (manifoldModel (n + 1)) κ)
    (hκ0 : ∀ x, κ (x, halfLine 0 le_rfl) = β.toFun x)
    (κ' : S.space × EuclideanHalfSpace 1 → V')
    (hκ' : SmoothCobordism.IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1))
      (manifoldModel (n + 1)) κ')
    (hκ0' : ∀ x, κ' (x, halfLine 0 le_rfl) = β'.toFun x)
    (ν : (x : V) → TangentSpace (cobordismModel (n + 1)) (c.lower x))
    (hν : IsInwardNormal (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.lower ν)
    (ν' : (x : V') → TangentSpace (cobordismModel (n + 1)) (c.upper x))
    (hν' : IsInwardNormal (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.upper ν')
    (F₁ : StableFraming (manifoldModel (n + 1)) (ξ.pullback φ₁) (t + 1))
    (hF₁ : IsBoundaryRestriction G c.lower ν F₁)
    (F₂ : StableFraming (manifoldModel (n + 1)) (ξ.pullback φ₂) (t + 1))
    (hF₂ : IsBoundaryRestriction G c.upper (fun x => -ν' x) F₂) :
    MatrixHomotopic (boundaryMatrix F₁ (fun u => β.toFun (e.symm u)) (collarNormal e β κ))
      (boundaryMatrix F₂ (fun u => β'.toFun (e.symm u)) (collarNormal e β' κ')) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨g, gs, gI, g0, g1, gside, gd⟩ := exists_collarFunction c
  obtain ⟨h, hs, hnn, hz_side, hd⟩ := exists_sideFunction c
  obtain ⟨W, Wc, Wpos⟩ := exists_sideField c h hs hd
  set i : HandleSphere (n + 1) → V := fun u => β.toFun (e.symm u) with hi
  set i' : HandleSphere (n + 1) → V' := fun u => β'.toFun (e.symm u) with hi'
  set N := collarNormal e β κ with hN
  set N' := collarNormal e β' κ' with hN'
  have tN := isTransverse_collarNormal e β κ hκ hκ0
  have tN' := isTransverse_collarNormal e β' κ' hκ' hκ0'
  have lowers : ContMDiff (manifoldModel (n + 1)) (cobordismModel (n + 1)) ∞ c.lower :=
    c.lower_isSmoothEmbedding.contMDiff
  have uppers : ContMDiff (manifoldModel (n + 1)) (cobordismModel (n + 1)) ∞ c.upper :=
    c.upper_isSmoothEmbedding.contMDiff
  have s0 (u : HandleSphere (n + 1)) : c.side (sideSphere e φ u, 0) = c.lower (i u) :=
    (c.side_zero _).trans (congrArg c.lower (hφ _))
  have s1 (u : HandleSphere (n + 1)) : c.side (sideSphere e φ u, 1) = c.upper (i' u) :=
    (c.side_one _).trans (congrArg c.upper (hφ' _))
  have gdiff (p : c.total) : MDifferentiableAt (cobordismModel (n + 1)) 𝓘(ℝ) g p :=
    gs.mdifferentiableAt h1
  set dg : (p : c.total) → EW n →L[ℝ] ℝ := fun p =>
    mfderiv (cobordismModel (n + 1)) 𝓘(ℝ) g p with hdg
  have glower (x : V) (v : Fin (n + 1) → ℝ) : dg (c.lower x)
      ((show (Fin (n + 1) → ℝ) →L[ℝ] EW n from
        mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.lower x) v) = 0 := by
    have c1 := mfderiv_comp (I' := cobordismModel (n + 1)) x (g := g) (f := c.lower) (gdiff _)
      (lowers.mdifferentiableAt h1)
    have e1 : g ∘ c.lower = fun _ => 0 := funext fun y => (g0 _).2 (mem_range_self y)
    rw [e1, mfderiv_const] at c1
    exact (DFunLike.congr_fun c1 v).symm
  have gupper (x : V') (v : Fin (n + 1) → ℝ) : dg (c.upper x)
      ((show (Fin (n + 1) → ℝ) →L[ℝ] EW n from
        mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.upper x) v) = 0 := by
    have c1 := mfderiv_comp (I' := cobordismModel (n + 1)) x (g := g) (f := c.upper) (gdiff _)
      (uppers.mdifferentiableAt h1)
    have e1 : g ∘ c.upper = fun _ => 1 := funext fun y => (g1 _).2 (mem_range_self y)
    rw [e1, mfderiv_const] at c1
    exact (DFunLike.congr_fun c1 v).symm
  have gtime (q : B × unitInterval) : dg (c.side q) (sideTime c q) = 1 := by
    refine (mfderiv_side_comp c gs q _).trans ?_
    have e1 : g ∘ c.side = fun y => (y.2 : ℝ) := funext fun y => gside y.1 y.2
    rw [e1]
    exact mfderiv_time_unitField q
  have gν (x : V) : 0 < dg (c.lower x) (ν x) := by
    have hb : c.lower x ∈ (cobordismModel (n + 1)).boundary c.total := by
      rw [c.boundary_total]
      exact Or.inl (Or.inl (mem_range_self x))
    have hne := mfderiv_ne_zero_of_transverse (a := 0) (gdiff _) (lowers.mdifferentiableAt h1)
      (c.lower_isSmoothEmbedding.isImmersion.mfderiv_injective h1 x)
      (fun y => (g0 _).2 (mem_range_self y)) (gd _ hb) (hν.notMem_range x)
    refine lt_of_le_of_ne (mfderiv_nonneg_of_cone (gdiff _) (fun y => ?_) (hν.mem_cone x))
      (Ne.symm hne)
    rw [(g0 _).2 (mem_range_self x)]
    exact (gI _).1
  have gν' (x : V') : dg (c.upper x) (ν' x) < 0 := by
    have hb : c.upper x ∈ (cobordismModel (n + 1)).boundary c.total := by
      rw [c.boundary_total]
      exact Or.inr (mem_range_self x)
    have hne := mfderiv_ne_zero_of_transverse (a := 1) (gdiff _) (uppers.mdifferentiableAt h1)
      (c.upper_isSmoothEmbedding.isImmersion.mfderiv_injective h1 x)
      (fun y => (g1 _).2 (mem_range_self y)) (gd _ hb) (hν'.notMem_range x)
    have hneg : MDifferentiableAt (cobordismModel (n + 1)) 𝓘(ℝ) (fun y => -g y) (c.upper x) :=
      (gdiff _).neg
    have h2 := mfderiv_nonneg_of_cone hneg (fun y => ?_) (hν'.mem_cone x)
    · have e2 : mfderiv (cobordismModel (n + 1)) 𝓘(ℝ) (fun y => -g y) (c.upper x) =
          -mfderiv (cobordismModel (n + 1)) 𝓘(ℝ) g (c.upper x) :=
        ((gdiff (c.upper x)).hasMFDerivAt.neg).mfderiv
      rw [e2] at h2
      change (0 : ℝ) ≤ -(dg (c.upper x) (ν' x)) at h2
      exact lt_of_le_of_ne (neg_nonneg.1 h2) hne
    · rw [(g1 _).2 (mem_range_self x)]
      exact neg_le_neg (gI _).2
  set dh : (p : c.total) → EW n →L[ℝ] ℝ := fun p =>
    mfderiv (cobordismModel (n + 1)) 𝓘(ℝ) h p with hdh
  have corner : ∀ (U : CompactManifold.{0} (manifoldModel (n + 1)))
      (γ : BoundaryParametrization S.toCompactManifold U)
      (μ : S.space × EuclideanHalfSpace 1 → U)
      (_ : SmoothCobordism.IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1))
        (manifoldModel (n + 1)) μ)
      (_ : ∀ x, μ (x, halfLine 0 le_rfl) = γ.toFun x)
      (j : U → c.total) (_ : ContMDiff (manifoldModel (n + 1)) (cobordismModel (n + 1)) ∞ j)
      (_ : ∀ x, Injective (mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) j x))
      (bd : B → U) (_ : ContMDiff (closedModel n) (manifoldModel (n + 1)) ∞ bd)
      (τ : unitInterval) (_ : ∀ b, c.side (b, τ) = j (bd b)) (_ : ∀ x, bd (φ x) = γ x)
      (_ : ∀ x v, dg (j x) ((show (Fin (n + 1) → ℝ) →L[ℝ] EW n from
        mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) j x) v) = 0)
      (u : HandleSphere (n + 1)),
      0 < dh (j (γ.toFun (e.symm u))) ((show (Fin (n + 1) → ℝ) →L[ℝ] EW n from
        mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) j (γ.toFun (e.symm u)))
          (collarNormal e γ μ u)) := by
    intro U γ μ hμ hμ0 j js ji bd bds τ hside hbd gj u
    have tr := isTransverse_collarNormal e γ μ hμ hμ0
    set x := γ.toFun (e.symm u) with hx
    have hsx : c.side (φ (e.symm u), τ) = j x :=
      (hside _).trans (congrArg j (hbd _))
    have nonneg := collar_height_derivative_nonneg e γ μ hμ hμ0 (h ∘ j) (hs.comp js)
      (fun y => hnn _) (fun y => by
        rw [Function.comp_apply, ← hbd, ← hside]
        exact hz_side _) u
    have chain := mfderiv_comp (I' := cobordismModel (n + 1)) x (g := h) (f := j)
      (hs.mdifferentiableAt h1) (js.mdifferentiableAt h1)
    set Nx : Fin (n + 1) → ℝ := collarNormal e γ μ u with hNx
    set Dj : (Fin (n + 1) → ℝ) →L[ℝ] EW n :=
      mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) j x with hDj
    have value : (show ℝ from mfderiv (manifoldModel (n + 1)) 𝓘(ℝ) (h ∘ j) x Nx) =
        dh (j x) (Dj Nx) := DFunLike.congr_fun chain Nx
    change 0 ≤ (show ℝ from mfderiv (manifoldModel (n + 1)) 𝓘(ℝ) (h ∘ j) x Nx) at nonneg
    rw [value] at nonneg
    refine lt_of_le_of_ne nonneg fun h0 => ?_
    set q : B × unitInterval := (φ (e.symm u), τ) with hq
    have range_eq : LinearMap.range (sideDerivative c q).toLinearMap =
        LinearMap.ker (dh (c.side q)).toLinearMap := by
      have le : LinearMap.range (sideDerivative c q).toLinearMap ≤
          LinearMap.ker (dh (c.side q)).toLinearMap := by
        rintro _ ⟨v, rfl⟩
        have e1 : h ∘ c.side = fun _ => 0 := funext hz_side
        refine (mfderiv_side_comp c hs q v).trans ?_
        rw [e1, mfderiv_const]
        rfl
      refine Submodule.eq_of_le_of_finrank_le le ?_
      have hlt : LinearMap.ker (dh (c.side q)).toLinearMap < ⊤ := by
        refine lt_top_iff_ne_top.2 fun htop => ?_
        have z : dh (c.side q) (show EW n from W (c.side q)) = 0 :=
          (show (show EW n from W (c.side q)) ∈ LinearMap.ker (dh (c.side q)).toLinearMap from
            htop ▸ Submodule.mem_top)
        exact (Wpos q).ne' z
      have h₁ := Submodule.finrank_lt hlt.ne
      have h₂ := LinearMap.finrank_range_of_inj (f := (sideDerivative c q).toLinearMap)
        (injective_sideDerivative c q)
      rw [finrank_prod, finrank_fin_fun, finrank_euclideanSpace_fin] at h₁ h₂
      omega
    have mem : Dj Nx ∈ LinearMap.range (sideDerivative c q).toLinearMap := by
      rw [range_eq]
      change dh (c.side q) (Dj Nx) = 0
      rw [hsx]
      exact h0.symm
    obtain ⟨v, hv⟩ := mem
    have vt : v.2 0 = 0 := by
      have z : dg (c.side q) (sideDerivative c q v) = 0 := by
        rw [show sideDerivative c q v = Dj Nx from hv, hsx]
        exact gj _ _
      have e1 : g ∘ c.side = fun y => (y.2 : ℝ) := funext fun y => gside y.1 y.2
      have z' := (mfderiv_side_comp c gs q v).symm.trans z
      rw [e1] at z'
      have val : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) q.2 :=
        (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiable h1 _
      have c2 := mfderiv_comp q (I' := 𝓡∂ 1) (g := (Subtype.val : unitInterval → ℝ))
        (f := Prod.snd) val (mdifferentiableAt_snd (I := closedModel n) (I' := 𝓡∂ 1))
      rw [mfderiv_snd] at c2
      have z'' : (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) q.2 v.2) =
          0 := (DFunLike.congr_fun c2 v).symm.trans z'
      have u1 := mfderiv_val_unitField q
      set Dv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
        mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) q.2 with hDv
      set w2 : EuclideanSpace ℝ (Fin 1) := (unitField q).2 with hw2
      change Dv v.2 = 0 at z''
      change Dv w2 = 1 at u1
      have u2 : w2 ≠ 0 := fun hu => by
        rw [hu, map_zero] at u1
        exact zero_ne_one u1
      obtain ⟨α, hα⟩ := (finrank_eq_one_iff_of_nonzero' w2 u2).1 finrank_euclideanSpace_fin v.2
      rw [← hα, map_smul, u1, smul_eq_mul, mul_one] at z''
      rw [← hα, z'', zero_smul]
      rfl
    have v2 : v = (v.1, 0) := by
      refine Prod.ext rfl (PiLp.ext fun m => ?_)
      rw [Subsingleton.elim m 0]
      exact vt
    have flat : (show (Fin n → ℝ) →L[ℝ] EW n from
        mfderiv (closedModel n) (cobordismModel (n + 1)) (fun b => c.side (b, τ)) q.1) v.1 =
        sideDerivative c q (v.1, 0) := by
      have c2 := mfderiv_comp q.1 (I' := sideModel n) (g := c.side)
        (f := fun b : B => (b, τ)) (mdifferentiableAt_side c (q.1, τ))
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
      change mfderiv (closedModel n) (cobordismModel (n + 1))
        (c.side ∘ fun b => (b, τ)) q.1 v.1 = _
      rw [c2, mfderiv_prod_left]
      rfl
    have factor := mfderiv_comp q.1 (I' := manifoldModel (n + 1)) (g := j) (f := bd)
      (js.mdifferentiableAt h1) (bds.mdifferentiableAt h1)
    have e1 : (fun b => c.side (b, τ)) = j ∘ bd := funext hside
    set Dbd : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
      mfderiv (closedModel n) (manifoldModel (n + 1)) bd q.1 with hDbd
    have bx : bd q.1 = x := hbd _
    have move : ∀ y : U, y = x → ∀ w : Fin (n + 1) → ℝ,
        (show (Fin (n + 1) → ℝ) →L[ℝ] EW n from
          mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) j y) w = Dj w := by
      rintro y rfl w
      rfl
    have eqn : Dj (Dbd v.1) = Dj Nx := by
      rw [← move _ bx, ← hv, v2]
      refine Eq.trans ?_ flat
      rw [e1]
      exact (DFunLike.congr_fun factor v.1).symm
    have NB : Dbd v.1 = Nx := ji x eqn
    have γfac : γ.toFun = bd ∘ φ := funext fun y => (hbd y).symm
    have ifac : (fun w => γ.toFun (e.symm w)) = bd ∘ sideSphere e φ :=
      funext fun w => (hbd _).symm
    refine tr.notMem u ?_
    have c3 := mfderiv_comp u (I' := closedModel n) (g := bd) (f := sideSphere e φ)
      (bds.mdifferentiableAt h1) ((contMDiff_sideSphere e φ).mdifferentiableAt h1)
    have surj : Surjective (mfderiv (𝓡 n) (closedModel n) (sideSphere e φ) u) := by
      have dif : IsLocalDiffeomorph (𝓡 n) (closedModel n) ∞ (sideSphere e φ) :=
        (e.symm.trans φ).isLocalDiffeomorph
      exact (dif u).mfderivToContinuousLinearEquiv h1 |>.surjective
    obtain ⟨b, hb⟩ := surj v.1
    refine ⟨b, ?_⟩
    rw [ifac]
    refine (DFunLike.congr_fun c3 b).trans ?_
    change mfderiv (closedModel n) (manifoldModel (n + 1)) bd (sideSphere e φ u)
      (mfderiv (𝓡 n) (closedModel n) (sideSphere e φ) u b) = _
    rw [hb]
    exact NB
  have bd0 : ContMDiff (closedModel n) (manifoldModel (n + 1)) ∞ c.boundary₀ :=
    c.boundary₀.isSmoothEmbedding.contMDiff
  have bd1 : ContMDiff (closedModel n) (manifoldModel (n + 1)) ∞ c.boundary₁ :=
    c.boundary₁.isSmoothEmbedding.contMDiff
  set Y₀ : HandleSphere (n + 1) → EW n := fun u =>
    (show (Fin (n + 1) → ℝ) →L[ℝ] EW n from
      mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.lower (i u)) (N u) with hY₀
  set Y₁ : HandleSphere (n + 1) → EW n := fun u =>
    (show (Fin (n + 1) → ℝ) →L[ℝ] EW n from
      mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.upper (i' u)) (N' u) with hY₁
  have hY0 (u) : 0 < dh (c.side (sideSphere e φ u, 0)) (Y₀ u) := by
    rw [s0]
    exact corner V β κ hκ hκ0 c.lower lowers
      (fun x => c.lower_isSmoothEmbedding.isImmersion.mfderiv_injective h1 x) c.boundary₀ bd0 0
      (fun b => c.side_zero b) hφ glower u
  have hY1 (u) : 0 < dh (c.side (sideSphere e φ u, 1)) (Y₁ u) := by
    rw [s1]
    exact corner V' β' κ' hκ' hκ0' c.upper uppers
      (fun x => c.upper_isSmoothEmbedding.isImmersion.mfderiv_injective h1 x) c.boundary₁ bd1 1
      (fun b => c.side_one b) hφ' gupper u
  have lowerForm (u : HandleSphere (n + 1)) (z : EuclideanSpace ℝ (Fin (n + 1))) :
      sideLinear e c φ (sideSphere e φ u, 0) u (Y₀ u) z =
        (show (Fin (n + 1) → ℝ) →L[ℝ] EW n from
          mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.lower (i u))
            (boundaryVector i N u z) := by
    have flat : (show (Fin n → ℝ) →L[ℝ] EW n from
        mfderiv (closedModel n) (cobordismModel (n + 1)) (fun b => c.side (b, 0))
          (sideSphere e φ u)) (sideDirection e φ u z) =
        sideDerivative c (sideSphere e φ u, 0) (sideDirection e φ u z, 0) := by
      have c2 := mfderiv_comp (sideSphere e φ u) (I' := sideModel n) (g := c.side)
        (f := fun b : B => (b, (0 : unitInterval))) (mdifferentiableAt_side c _)
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
      change mfderiv (closedModel n) (cobordismModel (n + 1))
        (c.side ∘ fun b => (b, 0)) (sideSphere e φ u) (sideDirection e φ u z) = _
      rw [c2, mfderiv_prod_left]
      rfl
    have e1 : (fun b => c.side (b, 0)) ∘ (sideSphere e φ ∘ direction (n := n)) =
        c.lower ∘ radialExtension i := funext fun y =>
      (c.side_zero _).trans (congrArg c.lower (hφ _))
    have rs : MDifferentiableAt (𝓡 (n + 1)) (manifoldModel (n + 1)) (radialExtension i)
        (u : EuclideanSpace ℝ (Fin (n + 1))) :=
      (tN.smooth.contMDiffAt.comp _ (contMDiffAt_direction u)).mdifferentiableAt h1
    have ps : MDifferentiableAt (𝓡 (n + 1)) (closedModel n) (sideSphere e φ ∘ direction (n := n))
        (u : EuclideanSpace ℝ (Fin (n + 1))) :=
      ((contMDiff_sideSphere e φ).contMDiffAt.comp _ (contMDiffAt_direction u)).mdifferentiableAt h1
    have fs : ContMDiff (closedModel n) (cobordismModel (n + 1)) ∞ fun b => c.side (b, 0) :=
      c.side_isSmoothEmbedding.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    have at_u : (sideSphere e φ ∘ direction (n := n)) (u : EuclideanSpace ℝ (Fin (n + 1))) =
        sideSphere e φ u := congrArg (sideSphere e φ) (direction_coe u)
    have c4 := mfderiv_comp_of_eq (I := 𝓡 (n + 1)) (I' := closedModel n)
      (I'' := cobordismModel (n + 1)) (g := fun b => c.side (b, 0))
      (f := sideSphere e φ ∘ direction (n := n)) (x := (u : EuclideanSpace ℝ (Fin (n + 1))))
      (fs.mdifferentiableAt (x := sideSphere e φ u) h1) ps at_u
    have c5 := mfderiv_comp_of_eq (I := 𝓡 (n + 1)) (I' := manifoldModel (n + 1))
      (I'' := cobordismModel (n + 1)) (g := c.lower) (f := radialExtension i)
      (x := (u : EuclideanSpace ℝ (Fin (n + 1))))
      (lowers.mdifferentiableAt (x := i u) h1) rs (radialExtension_coe i u)
    rw [e1] at c4
    have move : ∀ y : B, y = sideSphere e φ u → ∀ w : Fin n → ℝ,
        (show (Fin n → ℝ) →L[ℝ] EW n from
          mfderiv (closedModel n) (cobordismModel (n + 1)) (fun b => c.side (b, 0)) y) w =
        (show (Fin n → ℝ) →L[ℝ] EW n from
          mfderiv (closedModel n) (cobordismModel (n + 1)) (fun b => c.side (b, 0))
            (sideSphere e φ u)) w := by
      rintro y rfl w
      rfl
    have move' : ∀ y : V, y = i u → ∀ w : Fin (n + 1) → ℝ,
        (show (Fin (n + 1) → ℝ) →L[ℝ] EW n from
          mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.lower y) w =
        (show (Fin (n + 1) → ℝ) →L[ℝ] EW n from
          mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.lower (i u)) w := by
      rintro y rfl w
      rfl
    set DR : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ) :=
      mfderiv (𝓡 (n + 1)) (manifoldModel (n + 1)) (radialExtension i)
        (u : EuclideanSpace ℝ (Fin (n + 1))) with hDR
    set DL : (Fin (n + 1) → ℝ) →L[ℝ] EW n :=
      mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.lower (i u) with hDL
    have key : sideDerivative c (sideSphere e φ u, 0) (sideDirection e φ u z, 0) = DL (DR z) := by
      rw [← flat, ← move _ at_u, ← move' _ (radialExtension_coe i u)]
      exact (DFunLike.congr_fun c4 z).symm.trans (DFunLike.congr_fun c5 z)
    change sideDerivative c (sideSphere e φ u, 0) (sideDirection e φ u z, 0) +
      Inner.inner ℝ (u : EuclideanSpace ℝ (Fin (n + 1))) z • DL (N u) =
        DL (DR z + Inner.inner ℝ (u : EuclideanSpace ℝ (Fin (n + 1))) z •
          (show Fin (n + 1) → ℝ from N u))
    rw [key, map_add, map_smul]
  have upperForm (u : HandleSphere (n + 1)) (z : EuclideanSpace ℝ (Fin (n + 1))) :
      sideLinear e c φ (sideSphere e φ u, 1) u (Y₁ u) z =
        (show (Fin (n + 1) → ℝ) →L[ℝ] EW n from
          mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.upper (i' u))
            (boundaryVector i' N' u z) := by
    have flat : (show (Fin n → ℝ) →L[ℝ] EW n from
        mfderiv (closedModel n) (cobordismModel (n + 1)) (fun b => c.side (b, 1))
          (sideSphere e φ u)) (sideDirection e φ u z) =
        sideDerivative c (sideSphere e φ u, 1) (sideDirection e φ u z, 0) := by
      have c2 := mfderiv_comp (sideSphere e φ u) (I' := sideModel n) (g := c.side)
        (f := fun b : B => (b, (1 : unitInterval))) (mdifferentiableAt_side c _)
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
      change mfderiv (closedModel n) (cobordismModel (n + 1))
        (c.side ∘ fun b => (b, 1)) (sideSphere e φ u) (sideDirection e φ u z) = _
      rw [c2, mfderiv_prod_left]
      rfl
    have e1 : (fun b => c.side (b, 1)) ∘ (sideSphere e φ ∘ direction (n := n)) =
        c.upper ∘ radialExtension i' := funext fun y =>
      (c.side_one _).trans (congrArg c.upper (hφ' _))
    have rs : MDifferentiableAt (𝓡 (n + 1)) (manifoldModel (n + 1)) (radialExtension i')
        (u : EuclideanSpace ℝ (Fin (n + 1))) :=
      (tN'.smooth.contMDiffAt.comp _ (contMDiffAt_direction u)).mdifferentiableAt h1
    have ps : MDifferentiableAt (𝓡 (n + 1)) (closedModel n) (sideSphere e φ ∘ direction (n := n))
        (u : EuclideanSpace ℝ (Fin (n + 1))) :=
      ((contMDiff_sideSphere e φ).contMDiffAt.comp _ (contMDiffAt_direction u)).mdifferentiableAt h1
    have fs : ContMDiff (closedModel n) (cobordismModel (n + 1)) ∞ fun b => c.side (b, 1) :=
      c.side_isSmoothEmbedding.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    have at_u : (sideSphere e φ ∘ direction (n := n)) (u : EuclideanSpace ℝ (Fin (n + 1))) =
        sideSphere e φ u := congrArg (sideSphere e φ) (direction_coe u)
    have c4 := mfderiv_comp_of_eq (I := 𝓡 (n + 1)) (I' := closedModel n)
      (I'' := cobordismModel (n + 1)) (g := fun b => c.side (b, 1))
      (f := sideSphere e φ ∘ direction (n := n)) (x := (u : EuclideanSpace ℝ (Fin (n + 1))))
      (fs.mdifferentiableAt (x := sideSphere e φ u) h1) ps at_u
    have c5 := mfderiv_comp_of_eq (I := 𝓡 (n + 1)) (I' := manifoldModel (n + 1))
      (I'' := cobordismModel (n + 1)) (g := c.upper) (f := radialExtension i')
      (x := (u : EuclideanSpace ℝ (Fin (n + 1))))
      (uppers.mdifferentiableAt (x := i' u) h1) rs (radialExtension_coe i' u)
    rw [e1] at c4
    have move : ∀ y : B, y = sideSphere e φ u → ∀ w : Fin n → ℝ,
        (show (Fin n → ℝ) →L[ℝ] EW n from
          mfderiv (closedModel n) (cobordismModel (n + 1)) (fun b => c.side (b, 1)) y) w =
        (show (Fin n → ℝ) →L[ℝ] EW n from
          mfderiv (closedModel n) (cobordismModel (n + 1)) (fun b => c.side (b, 1))
            (sideSphere e φ u)) w := by
      rintro y rfl w
      rfl
    have move' : ∀ y : V', y = i' u → ∀ w : Fin (n + 1) → ℝ,
        (show (Fin (n + 1) → ℝ) →L[ℝ] EW n from
          mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.upper y) w =
        (show (Fin (n + 1) → ℝ) →L[ℝ] EW n from
          mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.upper (i' u)) w := by
      rintro y rfl w
      rfl
    set DR : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ) :=
      mfderiv (𝓡 (n + 1)) (manifoldModel (n + 1)) (radialExtension i')
        (u : EuclideanSpace ℝ (Fin (n + 1))) with hDR
    set DL : (Fin (n + 1) → ℝ) →L[ℝ] EW n :=
      mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.upper (i' u) with hDL
    have key : sideDerivative c (sideSphere e φ u, 1) (sideDirection e φ u z, 0) = DL (DR z) := by
      rw [← flat, ← move _ at_u, ← move' _ (radialExtension_coe i' u)]
      exact (DFunLike.congr_fun c4 z).symm.trans (DFunLike.congr_fun c5 z)
    change sideDerivative c (sideSphere e φ u, 1) (sideDirection e φ u z, 0) +
      Inner.inner ℝ (u : EuclideanSpace ℝ (Fin (n + 1))) z • DL (N' u) =
        DL (DR z + Inner.inner ℝ (u : EuclideanSpace ℝ (Fin (n + 1))) z •
          (show Fin (n + 1) → ℝ from N' u))
    rw [key, map_add, map_smul]
  have convex {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
      0 < (1 - r) * a + r * b := by
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]
      simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) ha.le) (mul_pos h hb)
  have amb : (ξ.pullback ψ).amb = 0 := ha
  have rank : (ξ.pullback ψ).rank = 0 := hr
  have pr : Continuous (fun z : unitInterval × HandleSphere (n + 1) => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have su : Continuous fun z : unitInterval × HandleSphere (n + 1) => sideSphere e φ z.2 :=
    (contMDiff_sideSphere e φ).continuous.comp continuous_snd
  have mixed (p : unitInterval × HandleSphere (n + 1) → c.total)
      (a b : unitInterval × HandleSphere (n + 1) → EW n)
      (hA : Continuous fun z => (⟨p z, a z⟩ : TangentBundle (cobordismModel (n + 1)) c.total))
      (hB : Continuous fun z => (⟨p z, b z⟩ : TangentBundle (cobordismModel (n + 1)) c.total)) :
      Continuous fun z => (⟨p z, (1 - (z.1 : ℝ)) • a z + (z.1 : ℝ) • b z⟩ :
        TangentBundle (cobordismModel (n + 1)) c.total) :=
    continuous_add_tangent (J := cobordismModel (n + 1)) (p := p)
      (continuous_smul_tangent (J := cobordismModel (n + 1)) (p := p) hA
        (continuous_const.sub pr))
      (continuous_smul_tangent (J := cobordismModel (n + 1)) (p := p) hB pr)
  have cY0 (τ : unitInterval × HandleSphere (n + 1) → unitInterval) (hτ : ∀ z, τ z = 0) :
      Continuous fun z => (⟨c.side (sideSphere e φ z.2, τ z), Y₀ z.2⟩ :
        TangentBundle (cobordismModel (n + 1)) c.total) := by
    have h2 := (lowers.continuous_tangentMap (mod_cast le_top)).comp
      (tN.continuous.comp (continuous_snd (X := unitInterval) (Y := HandleSphere (n + 1))))
    refine h2.congr fun z => ?_
    exact Bundle.TotalSpace.ext (by rw [hτ z]; exact (s0 z.2).symm) HEq.rfl
  have cY1 (τ : unitInterval × HandleSphere (n + 1) → unitInterval) (hτ : ∀ z, τ z = 1) :
      Continuous fun z => (⟨c.side (sideSphere e φ z.2, τ z), Y₁ z.2⟩ :
        TangentBundle (cobordismModel (n + 1)) c.total) := by
    have h2 := (uppers.continuous_tangentMap (mod_cast le_top)).comp
      (tN'.continuous.comp (continuous_snd (X := unitInterval) (Y := HandleSphere (n + 1))))
    refine h2.congr fun z => ?_
    exact Bundle.TotalSpace.ext (by rw [hτ z]; exact (s1 z.2).symm) HEq.rfl
  have cν (τ : unitInterval × HandleSphere (n + 1) → unitInterval) (hτ : ∀ z, τ z = 0) :
      Continuous fun z => (⟨c.side (sideSphere e φ z.2, τ z), ν (i z.2)⟩ :
        TangentBundle (cobordismModel (n + 1)) c.total) := by
    have h2 := hν.continuous.comp (tN.smooth.continuous.comp
      (continuous_snd (X := unitInterval) (Y := HandleSphere (n + 1))))
    refine h2.congr fun z => ?_
    exact Bundle.TotalSpace.ext (by rw [hτ z]; exact (s0 z.2).symm) HEq.rfl
  have cν' (τ : unitInterval × HandleSphere (n + 1) → unitInterval) (hτ : ∀ z, τ z = 1) :
      Continuous fun z => (⟨c.side (sideSphere e φ z.2, τ z), -ν' (i' z.2)⟩ :
        TangentBundle (cobordismModel (n + 1)) c.total) := by
    have h2 := continuous_smul_tangent (J := cobordismModel (n + 1))
      (p := fun z : unitInterval × HandleSphere (n + 1) => c.upper (i' z.2))
      (w := fun z => ν' (i' z.2))
      (hν'.continuous.comp (tN'.smooth.continuous.comp continuous_snd))
      (continuous_const (y := (-1 : ℝ)))
    refine h2.congr fun z => ?_
    exact Bundle.TotalSpace.ext (by rw [hτ z]; exact (s1 z.2).symm)
      (heq_of_eq (neg_one_smul ℝ (show EW n from ν' (i' z.2))))
  have cT (τ : unitInterval × HandleSphere (n + 1) → unitInterval) (hτ : Continuous τ) :
      Continuous fun z => (⟨c.side (sideSphere e φ z.2, τ z), sideTime c (sideSphere e φ z.2, τ z)⟩ :
        TangentBundle (cobordismModel (n + 1)) c.total) :=
    continuous_sideTime c _ (su.prodMk hτ)
  have cW (τ : unitInterval × HandleSphere (n + 1) → unitInterval) (hτ : Continuous τ) :
      Continuous fun z => (⟨c.side (sideSphere e φ z.2, τ z),
        W (c.side (sideSphere e φ z.2, τ z))⟩ : TangentBundle (cobordismModel (n + 1)) c.total) :=
    Wc.comp (c.side_isSmoothEmbedding.contMDiff.continuous.comp (su.prodMk hτ))
  set M₀ : HandleSphere (n + 1) → Matrix (Fin (n + 1 + (t + 1))) (Fin (n + 1 + (t + 1))) ℝ :=
    fun u => cobMatrix G (c.side (sideSphere e φ u, 0))
      (sideLinear e c φ (sideSphere e φ u, 0) u (Y₀ u)) (sideTime c (sideSphere e φ u, 0)) with hM₀
  set M₁ : HandleSphere (n + 1) → Matrix (Fin (n + 1 + (t + 1))) (Fin (n + 1 + (t + 1))) ℝ :=
    fun u => cobMatrix G (c.side (sideSphere e φ u, 0))
      (sideLinear e c φ (sideSphere e φ u, 0) u (W (c.side (sideSphere e φ u, 0))))
      (sideTime c (sideSphere e φ u, 0)) with hM₁
  set M₂ : HandleSphere (n + 1) → Matrix (Fin (n + 1 + (t + 1))) (Fin (n + 1 + (t + 1))) ℝ :=
    fun u => cobMatrix G (c.side (sideSphere e φ u, 1))
      (sideLinear e c φ (sideSphere e φ u, 1) u (W (c.side (sideSphere e φ u, 1))))
      (sideTime c (sideSphere e φ u, 1)) with hM₂
  set M₃ : HandleSphere (n + 1) → Matrix (Fin (n + 1 + (t + 1))) (Fin (n + 1 + (t + 1))) ℝ :=
    fun u => cobMatrix G (c.side (sideSphere e φ u, 1))
      (sideLinear e c φ (sideSphere e φ u, 1) u (Y₁ u)) (sideTime c (sideSphere e φ u, 1)) with hM₃
  have first : MatrixHomotopic
      (boundaryMatrix F₁ i N) M₀ := by
    refine matrixHomotopic_cobMatrix G amb rank
      (fun z => c.side (sideSphere e φ z.2, 0))
      (fun z => sideLinear e c φ (sideSphere e φ z.2, 0) z.2 (Y₀ z.2))
      (fun z => (1 - (z.1 : ℝ)) • (show EW n from ν (i z.2)) +
        (z.1 : ℝ) • sideTime c (sideSphere e φ z.2, 0))
      (fun w => continuous_sideLinear e c φ _ _ continuous_snd continuous_const _
        (cY0 _ fun _ => rfl) w)
      (mixed _ _ _ (cν _ fun _ => rfl) (cT _ continuous_const)) (fun z w a hz => ?_)
      (fun u => ?_) (fun u => ?_)
    · rw [lowerForm] at hz
      have pos : 0 < dg (c.lower (i z.2)) ((1 - (z.1 : ℝ)) • (show EW n from ν (i z.2)) +
          (z.1 : ℝ) • sideTime c (sideSphere e φ z.2, 0)) := by
        rw [map_add, map_smul, map_smul]
        refine convex (gν _) ?_ z.1.2.1 z.1.2.2
        rw [← s0, gtime]
        exact one_pos
      have := congrArg (dg (c.lower (i z.2))) hz
      rw [map_add, map_smul, glower, zero_add, map_zero, smul_eq_mul, mul_eq_zero] at this
      have a0 := this.resolve_right pos.ne'
      rw [a0, zero_smul, add_zero] at hz
      have d0 : boundaryVector i N z.2 w = 0 :=
        c.lower_isSmoothEmbedding.isImmersion.mfderiv_injective h1 (i z.2)
          (hz.trans (map_zero _).symm)
      exact ⟨injective_boundaryVector tN z.2 w d0, a0⟩
    · change cobMatrix G (c.side (sideSphere e φ u, 0))
        (sideLinear e c φ (sideSphere e φ u, 0) u (Y₀ u))
        ((1 - (0 : ℝ)) • (show EW n from ν (i u)) + (0 : ℝ) • sideTime c (sideSphere e φ u, 0)) = _
      rw [sub_zero, one_smul, zero_smul, add_zero, boundaryMatrix_eq_cobMatrix G c.lower ν F₁ hF₁,
        s0]
      exact congrArg (fun A => cobMatrix G (c.lower (i u)) A (ν (i u)))
        (LinearMap.ext fun z => lowerForm u z)
    · change cobMatrix G (c.side (sideSphere e φ u, 0))
        (sideLinear e c φ (sideSphere e φ u, 0) u (Y₀ u))
        ((1 - (1 : ℝ)) • (show EW n from ν (i u)) + (1 : ℝ) • sideTime c (sideSphere e φ u, 0)) = _
      rw [sub_self, zero_smul, zero_add, one_smul]
  have second : MatrixHomotopic M₀ M₁ := by
    refine matrixHomotopic_cobMatrix G amb rank
      (fun z => c.side (sideSphere e φ z.2, 0))
      (fun z => sideLinear e c φ (sideSphere e φ z.2, 0) z.2
        ((1 - (z.1 : ℝ)) • Y₀ z.2 + (z.1 : ℝ) • (show EW n from W (c.side (sideSphere e φ z.2, 0)))))
      (fun z => sideTime c (sideSphere e φ z.2, 0))
      (fun w => continuous_sideLinear e c φ _ _ continuous_snd continuous_const _
        (mixed _ _ _ (cY0 _ fun _ => rfl) (cW _ continuous_const)) w)
      (cT _ continuous_const) (fun z w a hz => ?_) (fun u => ?_) (fun u => ?_)
    · refine sideLinear_injective e c φ hs hz_side z.2 0 _ ?_ w a hz
      change 0 < dh _ _
      rw [map_add, map_smul, map_smul]
      exact convex (hY0 _) (Wpos _) z.1.2.1 z.1.2.2
    · change cobMatrix G (c.side (sideSphere e φ u, 0)) (sideLinear e c φ (sideSphere e φ u, 0) u
        ((1 - (0 : ℝ)) • Y₀ u + (0 : ℝ) • (show EW n from W (c.side (sideSphere e φ u, 0)))))
        (sideTime c (sideSphere e φ u, 0)) = _
      rw [sub_zero, one_smul, zero_smul, add_zero]
    · change cobMatrix G (c.side (sideSphere e φ u, 0)) (sideLinear e c φ (sideSphere e φ u, 0) u
        ((1 - (1 : ℝ)) • Y₀ u + (1 : ℝ) • (show EW n from W (c.side (sideSphere e φ u, 0)))))
        (sideTime c (sideSphere e φ u, 0)) = _
      rw [sub_self, zero_smul, zero_add, one_smul]
  have third : MatrixHomotopic M₁ M₂ := by
    refine matrixHomotopic_cobMatrix G amb rank
      (fun z => c.side (sideSphere e φ z.2, z.1))
      (fun z => sideLinear e c φ (sideSphere e φ z.2, z.1) z.2
        (W (c.side (sideSphere e φ z.2, z.1))))
      (fun z => sideTime c (sideSphere e φ z.2, z.1))
      (fun w => continuous_sideLinear e c φ _ _ continuous_snd continuous_fst _
        (cW _ continuous_fst) w)
      (cT _ continuous_fst) (fun z w a hz => ?_) (fun u => rfl) (fun u => rfl)
    exact sideLinear_injective e c φ hs hz_side z.2 z.1 _ (Wpos _) w a hz
  have fourth : MatrixHomotopic M₂ M₃ := by
    refine matrixHomotopic_cobMatrix G amb rank
      (fun z => c.side (sideSphere e φ z.2, 1))
      (fun z => sideLinear e c φ (sideSphere e φ z.2, 1) z.2
        ((1 - (z.1 : ℝ)) • (show EW n from W (c.side (sideSphere e φ z.2, 1))) +
          (z.1 : ℝ) • Y₁ z.2))
      (fun z => sideTime c (sideSphere e φ z.2, 1))
      (fun w => continuous_sideLinear e c φ _ _ continuous_snd continuous_const _
        (mixed _ _ _ (cW _ continuous_const) (cY1 _ fun _ => rfl)) w)
      (cT _ continuous_const) (fun z w a hz => ?_) (fun u => ?_) (fun u => ?_)
    · refine sideLinear_injective e c φ hs hz_side z.2 1 _ ?_ w a hz
      change 0 < dh _ _
      rw [map_add, map_smul, map_smul]
      exact convex (Wpos _) (hY1 _) z.1.2.1 z.1.2.2
    · change cobMatrix G (c.side (sideSphere e φ u, 1)) (sideLinear e c φ (sideSphere e φ u, 1) u
        ((1 - (0 : ℝ)) • (show EW n from W (c.side (sideSphere e φ u, 1))) + (0 : ℝ) • Y₁ u))
        (sideTime c (sideSphere e φ u, 1)) = _
      rw [sub_zero, one_smul, zero_smul, add_zero]
    · change cobMatrix G (c.side (sideSphere e φ u, 1)) (sideLinear e c φ (sideSphere e φ u, 1) u
        ((1 - (1 : ℝ)) • (show EW n from W (c.side (sideSphere e φ u, 1))) + (1 : ℝ) • Y₁ u))
        (sideTime c (sideSphere e φ u, 1)) = _
      rw [sub_self, zero_smul, zero_add, one_smul]
  have fifth : MatrixHomotopic M₃ (boundaryMatrix F₂ i' N') := by
    refine matrixHomotopic_cobMatrix G amb rank
      (fun z => c.side (sideSphere e φ z.2, 1))
      (fun z => sideLinear e c φ (sideSphere e φ z.2, 1) z.2 (Y₁ z.2))
      (fun z => (1 - (z.1 : ℝ)) • sideTime c (sideSphere e φ z.2, 1) +
        (z.1 : ℝ) • (show EW n from -ν' (i' z.2)))
      (fun w => continuous_sideLinear e c φ _ _ continuous_snd continuous_const _
        (cY1 _ fun _ => rfl) w)
      (mixed _ _ _ (cT _ continuous_const) (cν' _ fun _ => rfl)) (fun z w a hz => ?_)
      (fun u => ?_) (fun u => ?_)
    · rw [upperForm] at hz
      have pos : 0 < dg (c.upper (i' z.2)) ((1 - (z.1 : ℝ)) • sideTime c (sideSphere e φ z.2, 1) +
          (z.1 : ℝ) • (show EW n from -ν' (i' z.2))) := by
        rw [map_add, map_smul, map_smul]
        refine convex ?_ ?_ z.1.2.1 z.1.2.2
        · rw [← s1, gtime]
          exact one_pos
        · change 0 < dg (c.upper (i' z.2)) (-(show EW n from ν' (i' z.2)))
          rw [map_neg]
          exact neg_pos.2 (gν' _)
      have := congrArg (dg (c.upper (i' z.2))) hz
      rw [map_add, map_smul, gupper, zero_add, map_zero, smul_eq_mul, mul_eq_zero] at this
      have a0 := this.resolve_right pos.ne'
      rw [a0, zero_smul, add_zero] at hz
      have d0 : boundaryVector i' N' z.2 w = 0 :=
        c.upper_isSmoothEmbedding.isImmersion.mfderiv_injective h1 (i' z.2)
          (hz.trans (map_zero _).symm)
      exact ⟨injective_boundaryVector tN' z.2 w d0, a0⟩
    · change cobMatrix G (c.side (sideSphere e φ u, 1))
        (sideLinear e c φ (sideSphere e φ u, 1) u (Y₁ u))
        ((1 - (0 : ℝ)) • sideTime c (sideSphere e φ u, 1) +
          (0 : ℝ) • (show EW n from -ν' (i' u))) = _
      rw [sub_zero, one_smul, zero_smul, add_zero]
    · change cobMatrix G (c.side (sideSphere e φ u, 1))
        (sideLinear e c φ (sideSphere e φ u, 1) u (Y₁ u))
        ((1 - (1 : ℝ)) • sideTime c (sideSphere e φ u, 1) +
          (1 : ℝ) • (show EW n from -ν' (i' u))) = _
      rw [sub_self, zero_smul, zero_add, one_smul,
        boundaryMatrix_eq_cobMatrix G c.upper (fun x => -ν' x) F₂ hF₂, s1]
      exact congrArg (fun A => cobMatrix G (c.upper (i' u)) A (-ν' (i' u)))
        (LinearMap.ext fun z => upperForm u z)
  exact (((first.trans second).trans third).trans fourth).trans fifth

end Novikov.HomotopySphere.EvenSurgery.Closing
