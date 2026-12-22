module

public import Novikov.CollarSign
public import Novikov.OrientationSign
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

universe u v w

section Cube

variable {N : ℕ} {r : ℝ}

def cubeMap (N : ℕ) (r : ℝ) : C(Fin N → ℝ, Fin N → ℝ) :=
  ⟨fun w i => 2 * r / Real.pi * Real.arctan (w i),
    continuous_pi fun i => continuous_const.mul (Real.continuous_arctan.comp (continuous_apply i))⟩

def uncubeMap (N : ℕ) (r : ℝ) (v : Fin N → ℝ) : Fin N → ℝ :=
  fun i => Real.tan (v i / (2 * r / Real.pi))

theorem cubeScale_pos (hr : 0 < r) : 0 < 2 * r / Real.pi :=
  div_pos (mul_pos two_pos hr) Real.pi_pos

theorem cubeMap_zero : cubeMap N r 0 = 0 :=
  funext fun _ => by
    change 2 * r / Real.pi * Real.arctan 0 = 0
    rw [Real.arctan_zero, mul_zero]

theorem uncubeMap_zero : uncubeMap N r 0 = 0 :=
  funext fun _ => by
    change Real.tan (0 / (2 * r / Real.pi)) = 0
    rw [zero_div, Real.tan_zero]

theorem isOpenEmbedding_cubeMap (hr : 0 < r) : IsOpenEmbedding (cubeMap N r) := by
  have h : IsOpenEmbedding fun t : ℝ => 2 * r / Real.pi * Real.arctan t :=
    (Homeomorph.mulLeft₀ (2 * r / Real.pi) (cubeScale_pos hr).ne').isOpenEmbedding.comp
      (Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl)
  exact IsOpenEmbedding.piMap fun _ => h

theorem norm_cubeMap_lt (hr : 0 < r) (w : Fin N → ℝ) : ‖cubeMap N r w‖ < r := by
  refine (pi_norm_lt_iff hr).2 fun i => ?_
  have hc := cubeScale_pos hr
  have h : |Real.arctan (w i)| < Real.pi / 2 :=
    abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan (w i), Real.arctan_lt_pi_div_two (w i)⟩
  change ‖2 * r / Real.pi * Real.arctan (w i)‖ < r
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc]
  calc 2 * r / Real.pi * |Real.arctan (w i)| < 2 * r / Real.pi * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left h hc
    _ = r := by
      have := Real.pi_ne_zero
      field_simp

theorem cubeMap_uncubeMap (hr : 0 < r) {v : Fin N → ℝ} (hv : ‖v‖ < r) :
    cubeMap N r (uncubeMap N r v) = v := by
  funext i
  have hc := cubeScale_pos hr
  have hi : |v i| < r := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm v i).trans_lt hv
  have hb : |v i / (2 * r / Real.pi)| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc]
    calc |v i| < r := hi
      _ = Real.pi / 2 * (2 * r / Real.pi) := by
        have := Real.pi_ne_zero
        field_simp
  change 2 * r / Real.pi * Real.arctan (Real.tan (v i / (2 * r / Real.pi))) = v i
  rw [Real.arctan_tan (abs_lt.1 hb).1 (abs_lt.1 hb).2]
  exact mul_div_cancel₀ _ hc.ne'

def cubeDeriv (N : ℕ) (r : ℝ) (w : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (2 * r / Real.pi * (1 / (1 + w i ^ 2))) • ContinuousLinearMap.proj i

theorem hasFDerivAt_cubeMap (w : Fin N → ℝ) :
    HasFDerivAt (cubeMap N r) (cubeDeriv N r w) w := by
  refine hasFDerivAt_pi.2 fun i => ?_
  have h := HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ)
    (h₂ := fun t => 2 * r / Real.pi * Real.arctan t) w
    ((Real.hasDerivAt_arctan (w i)).const_mul (2 * r / Real.pi)) (hasFDerivAt_apply (𝕜 := ℝ) i w)
  exact h

theorem det_cubeDeriv_pos (hr : 0 < r) (w : Fin N → ℝ) : 0 < (cubeDeriv N r w).det := by
  have h : (cubeDeriv N r w).toLinearMap = LinearMap.pi fun i =>
      ((2 * r / Real.pi * (1 / (1 + w i ^ 2))) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).comp
        (LinearMap.proj i) := rfl
  change 0 < LinearMap.det (cubeDeriv N r w).toLinearMap
  rw [h, LinearMap.det_pi]
  refine Finset.prod_pos fun i _ => ?_
  rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
  exact mul_pos (cubeScale_pos hr) (one_div_pos.2 (by positivity))

theorem hasFDerivAt_uncubeMap_zero :
    HasFDerivAt (uncubeMap N r)
      ((2 * r / Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (Fin N → ℝ)) 0 := by
  refine hasFDerivAt_pi'.2 fun i => ?_
  have h₁ : HasDerivAt Real.tan 1 ((2 * r / Real.pi)⁻¹ * (0 : Fin N → ℝ) i) := by
    have h := Real.hasDerivAt_tan (x := 0) (by rw [Real.cos_zero]; exact one_ne_zero)
    rw [Real.cos_zero, one_pow, div_one] at h
    rwa [Pi.zero_apply, mul_zero]
  have h₀ : HasFDerivAt (fun v : Fin N → ℝ => v i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i) 0 :=
    hasFDerivAt_apply (𝕜 := ℝ) i (0 : Fin N → ℝ)
  have h₃ := h₀.const_mul (2 * r / Real.pi)⁻¹
  have h₂ := h₁.comp_hasFDerivAt (0 : Fin N → ℝ) h₃
  rw [one_smul] at h₂
  refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  change Real.tan (v i / (2 * r / Real.pi)) = Real.tan ((2 * r / Real.pi)⁻¹ * v i)
  rw [div_eq_inv_mul]

end Cube

section Relative

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

theorem mapsTo_compl_of_injective {α β : Type*} {f : α → β} (hf : Injective f) {x : α} {y : β}
    (h : f x = y) : MapsTo f ({x}ᶜ : Set α) ({y}ᶜ : Set β) :=
  fun _ hz e => hz (hf (e.trans h.symm))

def setClass (U : Set X) {n : ℕ} (z : Chains ℤ X (n + 1))
    (hz : boundary ℤ n z ∈ supportedIn ℤ U n) : Relative.Homology ℤ U (n + 1) :=
  (Relative.complex ℤ U).cycleClass ((supportedComplex ℤ U).projection.f (n + 1) z)
    ((supportedComplex ℤ U).projection_mem_cycles.2 hz)

theorem exists_setClass (U : Set X) {n : ℕ} (β : Relative.Homology ℤ U (n + 1)) :
    ∃ (z : Chains ℤ X (n + 1)) (hz : boundary ℤ n z ∈ supportedIn ℤ U n),
      setClass U z hz = β := by
  obtain ⟨q, hq, hqβ⟩ := (Relative.complex ℤ U).exists_representative (n + 1) β
  obtain ⟨z, rfl⟩ := (supportedComplex ℤ U).shortExact.surjective (n + 1) q
  exact ⟨z, (supportedComplex ℤ U).projection_mem_cycles.1 hq, hqβ⟩

theorem setClass_eq_zero_iff (U : Set X) {n : ℕ} (z : Chains ℤ X (n + 1))
    (hz : boundary ℤ n z ∈ supportedIn ℤ U n) :
    setClass U z hz = 0 ↔
      z ∈ LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ U (n + 1) := by
  unfold setClass
  rw [Complex.cycleClass_eq_zero_iff]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨a, rfl⟩ := (supportedComplex ℤ U).shortExact.surjective (n + 1 + 1) f
    have h : z - boundary ℤ (n + 1) a ∈ supportedIn ℤ U (n + 1) := by
      refine (Submodule.Quotient.mk_eq_zero _).1 ?_
      exact (map_sub ((supportedComplex ℤ U).projection.f (n + 1)) z _).trans (sub_eq_zero.2
        (hf.symm.trans ((supportedComplex ℤ U).projection.comm (n + 1) a).symm))
    exact Submodule.mem_sup.2 ⟨_, ⟨a, rfl⟩, _, h, add_sub_cancel _ _⟩
  · intro h
    obtain ⟨_, ⟨a, rfl⟩, s, hs, rfl⟩ := Submodule.mem_sup.1 h
    refine ⟨(supportedComplex ℤ U).projection.f (n + 1 + 1) a, ?_⟩
    refine ((supportedComplex ℤ U).projection.comm (n + 1) a).symm.trans ?_
    have h0 : (supportedComplex ℤ U).projection.f (n + 1) s = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hs
    exact ((map_add _ _ _).trans (by rw [h0, add_zero]; rfl)).symm

theorem setClass_eq_iff (U : Set X) {n : ℕ} (z z' : Chains ℤ X (n + 1))
    (hz : boundary ℤ n z ∈ supportedIn ℤ U n) (hz' : boundary ℤ n z' ∈ supportedIn ℤ U n) :
    setClass U z hz = setClass U z' hz' ↔
      z - z' ∈ LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ U (n + 1) := by
  have h : boundary ℤ n (z - z') ∈ supportedIn ℤ U n := by
    rw [map_sub]
    exact sub_mem hz hz'
  have e : setClass U (z - z') h = setClass U z hz - setClass U z' hz' := by
    unfold setClass
    exact (congrArg ((Relative.complex ℤ U).quotientMap (n + 1))
      (Subtype.ext (map_sub _ _ _))).trans (map_sub _ _ _)
  rw [← sub_eq_zero, ← e, setClass_eq_zero_iff]

theorem setClass_zsmul (U : Set X) {n : ℕ} (k : ℤ) (z : Chains ℤ X (n + 1))
    (hz : boundary ℤ n z ∈ supportedIn ℤ U n)
    (h : boundary ℤ n (k • z) ∈ supportedIn ℤ U n) :
    setClass U (k • z) h = k • setClass U z hz := by
  unfold setClass
  exact (congrArg ((Relative.complex ℤ U).quotientMap (n + 1))
    (Subtype.ext (map_zsmul _ _ _))).trans (map_zsmul _ _ _)

theorem relativeMap_setClass (U : Set X) (V : Set Y) (f : C(X, Y)) (h : MapsTo f U V) {n : ℕ}
    (z : Chains ℤ X (n + 1)) (hz : boundary ℤ n z ∈ supportedIn ℤ U n) :
    ∃ hz' : boundary ℤ n (push ℤ f (n + 1) z) ∈ supportedIn ℤ V n,
      (Relative.inducedMap ℤ U V f h).homologyMap (n + 1) (setClass U z hz) =
        setClass V (push ℤ f (n + 1) z) hz' := by
  refine ⟨?_, ?_⟩
  · rw [← push_boundary]
    exact push_supportedIn ℤ f h n hz
  · rfl

theorem relativeMap_comp (U : Set X) (V : Set Y) (T : Set Z) (f : C(X, Y)) (g : C(Y, Z))
    (hf : MapsTo f U V) (hg : MapsTo g V T) (n : ℕ) (a : Relative.Homology ℤ U n) :
    (Relative.inducedMap ℤ V T g hg).homologyMap n
        ((Relative.inducedMap ℤ U V f hf).homologyMap n a) =
      (Relative.inducedMap ℤ U T (g.comp f) (hg.comp hf)).homologyMap n a := by
  obtain ⟨y, hy, rfl⟩ := (Relative.complex ℤ U).exists_representative n a
  obtain ⟨z, rfl⟩ := (supportedComplex ℤ U).shortExact.surjective n y
  rw [ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass,
    ChainMap.homologyMap_cycleClass]
  refine congrArg ((Relative.complex ℤ T).quotientMap n) (Subtype.ext ?_)
  exact congrArg ((supportedComplex ℤ T).projection.f n)
    (OAI.Topology.SingularHomology.push_comp ℤ f g n z)

theorem relativeMap_congr (U : Set X) (V : Set Y) (f g : C(X, Y)) (e : f = g)
    (hf : MapsTo f U V) (hg : MapsTo g U V) (n : ℕ) (a : Relative.Homology ℤ U n) :
    (Relative.inducedMap ℤ U V f hf).homologyMap n a =
      (Relative.inducedMap ℤ U V g hg).homologyMap n a := by
  subst e
  rfl

theorem relativeMap_id (U : Set X) (h : MapsTo (ContinuousMap.id X) U U) (n : ℕ)
    (a : Relative.Homology ℤ U n) :
    (Relative.inducedMap ℤ U U (ContinuousMap.id X) h).homologyMap n a = a := by
  obtain ⟨y, hy, rfl⟩ := (Relative.complex ℤ U).exists_representative n a
  obtain ⟨z, rfl⟩ := (supportedComplex ℤ U).shortExact.surjective n y
  rw [ChainMap.homologyMap_cycleClass]
  refine congrArg ((Relative.complex ℤ U).quotientMap n) (Subtype.ext ?_)
  exact congrArg ((supportedComplex ℤ U).projection.f n) (push_id ℤ n z)

end Relative

section Model

variable {N : ℕ}

theorem map_localStandardClass (k : C(Fin N → ℝ, Fin N → ℝ)) (hk : IsOpenEmbedding k)
    (h0 : k 0 = 0) (h : MapsTo k ({0}ᶜ : Set (Fin N → ℝ)) ({0}ᶜ : Set (Fin N → ℝ)))
    (L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (hL : HasFDerivAt k L 0) (hd : L.det ≠ 0) :
    (Relative.inducedMap ℤ _ _ k h).homologyMap N (localStandardClass N) =
      (SignType.sign L.det : ℤ) • localStandardClass N := by
  have key : ∀ (g : C(Fin N → ℝ, Fin N → ℝ)) (hg : IsOpenEmbedding g) (x : Fin N → ℝ)
      (_ : g 0 = x) (hm : MapsTo g ({0}ᶜ : Set (Fin N → ℝ)) ({x}ᶜ : Set (Fin N → ℝ)))
      (hs : x ∈ (hg.toOpenPartialHomeomorph g).symm.source),
      relativeEquivChains (TopCat.of (Fin N → ℝ)) ({x}ᶜ : Set (Fin N → ℝ)) N
          (chartLocalClass N (hg.toOpenPartialHomeomorph g).symm x hs) =
        (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin N → ℝ)) ({x}ᶜ : Set (Fin N → ℝ)) g
          hm).homologyMap N (localStandardClass N) := by
    intro g hg x hx hm hs
    subst hx
    exact relativeEquivChains_chartLocalClass N g hg hm hs
  set e := (hk.toOpenPartialHomeomorph k).symm with he
  have hi : IsOpenEmbedding (ContinuousMap.id (Fin N → ℝ)) := IsOpenEmbedding.id
  set e' := (hi.toOpenPartialHomeomorph (ContinuousMap.id (Fin N → ℝ))).symm with he'
  have hs : (0 : Fin N → ℝ) ∈ e.source := by
    change (0 : Fin N → ℝ) ∈ (hk.toOpenPartialHomeomorph k).target
    rw [hk.toOpenPartialHomeomorph_target]
    exact ⟨0, h0⟩
  have hs' : (0 : Fin N → ℝ) ∈ e'.source := by
    change (0 : Fin N → ℝ) ∈ (hi.toOpenPartialHomeomorph (ContinuousMap.id _)).target
    rw [hi.toOpenPartialHomeomorph_target]
    exact ⟨0, rfl⟩
  have he0 : e 0 = 0 := by
    have h := hk.toOpenPartialHomeomorph_left_inv k (x := 0)
    rwa [h0] at h
  have hfun : (e.symm.trans e' : (Fin N → ℝ) → (Fin N → ℝ)) = k := by
    funext z
    change e' (k z) = k z
    exact hi.toOpenPartialHomeomorph_left_inv (ContinuousMap.id _) (x := k z)
  have hfd : fderiv ℝ (e.symm.trans e') (e 0) = L := by
    rw [hfun, he0]
    exact hL.fderiv
  have hdet : (fderiv ℝ (e.symm.trans e') (e 0)).det ≠ 0 := by rwa [hfd]
  have hA : chartLocalClass N e 0 hs =
      (SignType.sign L.det : ℤ) • chartLocalClass N e' 0 hs' := by
    apply (chartIso N e' 0 hs' N).toLinearEquiv.injective
    change (chartIso N e' 0 hs' N).hom (chartLocalClass N e 0 hs) =
      (chartIso N e' 0 hs' N).hom ((SignType.sign L.det : ℤ) • chartLocalClass N e' 0 hs')
    rw [chartIso_transition N e e' 0 hs hs' hdet, map_zsmul, hfd]
    refine congrArg _ ?_
    unfold chartLocalClass
    exact (ConcreteCategory.congr_hom (chartIso N e 0 hs N).inv_hom_id _).trans
      (ConcreteCategory.congr_hom (chartIso N e' 0 hs' N).inv_hom_id _).symm
  have hA' := congrArg (relativeEquivChains (TopCat.of (Fin N → ℝ))
    ({0}ᶜ : Set (Fin N → ℝ)) N) hA
  have hid : MapsTo (ContinuousMap.id (Fin N → ℝ)) ({0}ᶜ : Set (Fin N → ℝ))
    ({0}ᶜ : Set (Fin N → ℝ)) := fun _ hz => hz
  rw [map_zsmul] at hA'
  exact (key k hk 0 h0 h hs).symm.trans (hA'.trans (congrArg _
    ((key (ContinuousMap.id _) hi 0 rfl hid hs').trans (relativeMap_id _ hid N _))))

end Model

section Class

variable {M : Type u} [TopologicalSpace M] {N : ℕ}

def chartClass (g : C(Fin N → ℝ, M)) (x : M)
    (h : MapsTo g ({0}ᶜ : Set (Fin N → ℝ)) ({x}ᶜ : Set M)) :
    Relative.Homology ℤ ({x}ᶜ : Set M) N :=
  (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin N → ℝ)) ({x}ᶜ : Set M) g h).homologyMap N
    (localStandardClass N)

theorem bijective_relativeMap_embedding [T1Space M] (g : C(Fin N → ℝ, M))
    (hg : IsOpenEmbedding g) (x : M) (h0 : g 0 = x)
    (h : MapsTo g ({0}ᶜ : Set (Fin N → ℝ)) ({x}ᶜ : Set M)) :
    Bijective ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin N → ℝ)) ({x}ᶜ : Set M) g h).homologyMap
      N) := by
  have hpre : g ⁻¹' ({x}ᶜ : Set M) = ({0}ᶜ : Set (Fin N → ℝ)) := by
    ext z
    refine not_congr ⟨fun e => hg.injective (e.trans h0.symm), fun e => ?_⟩
    rw [mem_singleton_iff.1 e, h0]
    rfl
  have hq : ∀ T : Set (Fin N → ℝ), T = g ⁻¹' ({x}ᶜ : Set M) →
      ∀ hT : MapsTo g T ({x}ᶜ : Set M),
      (Relative.inducedMap ℤ T ({x}ᶜ : Set M) g hT).QuasiIso := by
    rintro T rfl hT
    refine Relative.excision ℤ g isOpen_compl_singleton hg (eq_univ_of_forall fun y => ?_)
    by_cases hy : y = x
    · exact Or.inl ⟨0, h0.trans hy.symm⟩
    · exact Or.inr hy
  exact hq _ hpre.symm h N

theorem exists_zsmul_chartClass [T1Space M] (g : C(Fin N → ℝ, M)) (hg : IsOpenEmbedding g)
    (x : M) (h0 : g 0 = x) (h : MapsTo g ({0}ᶜ : Set (Fin N → ℝ)) ({x}ᶜ : Set M))
    (a : Relative.Homology ℤ ({x}ᶜ : Set M) N) : ∃ k : ℤ, a = k • chartClass g x h := by
  obtain ⟨b, rfl⟩ := (bijective_relativeMap_embedding g hg x h0 h).2 a
  refine ⟨RealLocalHomology.Cycles.topEquiv N b, ?_⟩
  unfold chartClass
  rw [← map_zsmul]
  refine congrArg _ ((RealLocalHomology.Cycles.topEquiv N).injective ?_)
  rw [map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

theorem eq_zero_of_zsmul_chartClass [T1Space M] (g : C(Fin N → ℝ, M)) (hg : IsOpenEmbedding g)
    (x : M) (h0 : g 0 = x) (h : MapsTo g ({0}ᶜ : Set (Fin N → ℝ)) ({x}ᶜ : Set M)) {k : ℤ}
    (hk : k • chartClass g x h = 0) : k = 0 := by
  unfold chartClass at hk
  rw [← map_zsmul] at hk
  have h₁ := (bijective_relativeMap_embedding g hg x h0 h).1 (hk.trans (map_zero _).symm)
  have h₂ := congrArg (RealLocalHomology.Cycles.topEquiv N) h₁
  rwa [map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, map_zero, smul_eq_mul,
    mul_one] at h₂

theorem chartClass_comp_cubeMap (g : C(Fin N → ℝ, M)) (x : M)
    (h : MapsTo g ({0}ᶜ : Set (Fin N → ℝ)) ({x}ᶜ : Set M)) {r : ℝ} (hr : 0 < r)
    (h' : MapsTo (g.comp (cubeMap N r)) ({0}ᶜ : Set (Fin N → ℝ)) ({x}ᶜ : Set M)) :
    chartClass (g.comp (cubeMap N r)) x h' = chartClass g x h := by
  have hq : MapsTo (cubeMap N r) ({0}ᶜ : Set (Fin N → ℝ)) ({0}ᶜ : Set (Fin N → ℝ)) :=
    mapsTo_compl_of_injective (isOpenEmbedding_cubeMap hr).injective cubeMap_zero
  have hstd : (Relative.inducedMap ℤ _ _ (cubeMap N r) hq).homologyMap N (localStandardClass N) =
      localStandardClass N := by
    rw [map_localStandardClass (cubeMap N r) (isOpenEmbedding_cubeMap hr) cubeMap_zero hq _
      (hasFDerivAt_cubeMap 0) (det_cubeDeriv_pos hr 0).ne', sign_pos (det_cubeDeriv_pos hr 0),
      SignType.coe_one, one_zsmul]
  unfold chartClass
  conv_rhs => rw [← hstd]
  exact (relativeMap_comp _ _ _ (cubeMap N r) g hq h N _).symm

theorem chartClass_eq_sign_zsmul (g₁ g₂ : C(Fin N → ℝ, M)) (hg₁ : IsOpenEmbedding g₁)
    (hg₂ : IsOpenEmbedding g₂) (x : M)
    (m₁ : MapsTo g₁ ({0}ᶜ : Set (Fin N → ℝ)) ({x}ᶜ : Set M))
    (m₂ : MapsTo g₂ ({0}ᶜ : Set (Fin N → ℝ)) ({x}ᶜ : Set M))
    (h : (Fin N → ℝ) → (Fin N → ℝ)) (L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (h0 : h 0 = 0)
    (hL : HasFDerivAt h L 0) (hd : L.det ≠ 0) (heq : ∀ᶠ z in 𝓝 0, g₂ (h z) = g₁ z) :
    chartClass g₁ x m₁ = (SignType.sign L.det : ℤ) • chartClass g₂ x m₂ := by
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 heq
  have r0 : (0 : ℝ) < δ / 2 := half_pos hδ
  set q := cubeMap N (δ / 2) with hqdef
  have hq : IsOpenEmbedding q := isOpenEmbedding_cubeMap r0
  have hqmem : ∀ z, q z ∈ ball (0 : Fin N → ℝ) δ := fun z =>
    mem_ball_zero_iff.2 ((norm_cubeMap_lt r0 z).trans (half_lt_self hδ))
  have hqd : HasFDerivAt q (cubeDeriv N (δ / 2) 0) 0 := hasFDerivAt_cubeMap 0
  have hc : Continuous (h ∘ q) := by
    refine hg₂.isInducing.continuous_iff.2 ?_
    exact (g₁.continuous.comp q.continuous).congr fun z => (hb _ (hqmem z)).symm
  set k : C(Fin N → ℝ, Fin N → ℝ) := ⟨h ∘ q, hc⟩ with hkdef
  have hgk : g₂.comp k = g₁.comp q := ContinuousMap.ext fun z => hb _ (hqmem z)
  have hk : IsOpenEmbedding k := by
    refine (hg₂.of_comp_iff k).1 ?_
    have e : g₂ ∘ k = g₁ ∘ q := congrArg DFunLike.coe hgk
    rw [e]
    exact hg₁.comp hq
  have k0 : k 0 = 0 := by
    change h (cubeMap N (δ / 2) 0) = 0
    rw [cubeMap_zero, h0]
  have hkd : HasFDerivAt k (L.comp (cubeDeriv N (δ / 2) 0)) 0 := by
    have hL' : HasFDerivAt h L (q 0) := by rwa [hqdef, cubeMap_zero]
    exact hL'.comp 0 hqd
  have hkdet : (L.comp (cubeDeriv N (δ / 2) 0)).det = L.det * (cubeDeriv N (δ / 2) 0).det :=
    LinearMap.det_comp _ _
  have hkm : MapsTo k ({0}ᶜ : Set (Fin N → ℝ)) ({0}ᶜ : Set (Fin N → ℝ)) :=
    mapsTo_compl_of_injective hk.injective k0
  have hkstd := map_localStandardClass k hk k0 hkm _ hkd (by
    rw [hkdet]
    exact mul_ne_zero hd (det_cubeDeriv_pos r0 0).ne')
  have hsign : SignType.sign (L.comp (cubeDeriv N (δ / 2) 0)).det = SignType.sign L.det := by
    rw [hkdet, sign_mul, sign_pos (det_cubeDeriv_pos r0 0), mul_one]
  rw [hsign] at hkstd
  have hqm : MapsTo q ({0}ᶜ : Set (Fin N → ℝ)) ({0}ᶜ : Set (Fin N → ℝ)) :=
    mapsTo_compl_of_injective hq.injective cubeMap_zero
  have e₁ := chartClass_comp_cubeMap g₁ x m₁ r0 (m₁.comp hqm)
  have e₂ : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin N → ℝ)) ({x}ᶜ : Set M) (g₂.comp k)
      (m₂.comp hkm)).homologyMap N (localStandardClass N) =
        (SignType.sign L.det : ℤ) • chartClass g₂ x m₂ := by
    rw [← relativeMap_comp _ _ _ k g₂ hkm m₂ N, hkstd, map_zsmul]
    rfl
  rw [← e₁, ← e₂]
  exact relativeMap_congr _ _ _ _ hgk.symm _ _ N _

end Class

section Chart

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}
  (e : (Fin N → ℝ) ≃L[ℝ] E)

def IsChartRadius (x y : M) (r : ℝ) : Prop :=
  0 < r ∧ y ∈ (chartAt H x).source ∧
    ∀ v : Fin N → ℝ, ‖v‖ ≤ r → extChartAt J x y + e v ∈ interior (extChartAt J x).target

def chartPoint (x y : M) (r : ℝ) (z : Fin N → ℝ) : M :=
  (extChartAt J x).symm (extChartAt J x y + e (cubeMap N r z))

variable {J e} {x x' y : M} {r r' : ℝ}

theorem extChartAt_mem_interior_target [IsManifold J ∞ M] (hy : y ∈ (chartAt H x).source)
    (hi : J.IsInteriorPoint y) : extChartAt J x y ∈ interior (extChartAt J x).target :=
  (J.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hy).1 hi

theorem exists_isChartRadius [IsManifold J ∞ M] (hy : y ∈ (chartAt H x).source)
    (hi : J.IsInteriorPoint y) : ∃ r, IsChartRadius J e x y r := by
  have h := extChartAt_mem_interior_target (J := J) hy hi
  have hn : (fun v => extChartAt J x y + e v) ⁻¹' interior (extChartAt J x).target ∈
      𝓝 (0 : Fin N → ℝ) := by
    refine (isOpen_interior.preimage (continuous_const.add e.continuous)).mem_nhds ?_
    change extChartAt J x y + e 0 ∈ interior (extChartAt J x).target
    rwa [map_zero, add_zero]
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
  exact ⟨r, hr, hy, fun v hv => hb (mem_closedBall_zero_iff.2 hv)⟩

theorem IsChartRadius.mem_target (h : IsChartRadius J e x y r) (z : Fin N → ℝ) :
    extChartAt J x y + e (cubeMap N r z) ∈ interior (extChartAt J x).target :=
  h.2.2 _ (norm_cubeMap_lt h.1 z).le

theorem IsChartRadius.isOpenEmbedding (h : IsChartRadius J e x y r) :
    IsOpenEmbedding (chartPoint J e x y r) := by
  have hc : Continuous fun z => extChartAt J x y + e (cubeMap N r z) :=
    continuous_const.add (e.continuous.comp (cubeMap N r).continuous)
  have hm : ∀ z, extChartAt J x y + e (cubeMap N r z) ∈ (extChartAt J x).target := fun z =>
    interior_subset (h.mem_target z)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (continuousOn_extChartAt_symm x).comp_continuous hc hm
  · intro a b hab
    have h₁ := (extChartAt J x).symm.injOn (hm a) (hm b) hab
    exact (isOpenEmbedding_cubeMap h.1).injective (e.injective (add_left_cancel h₁))
  · intro S hS
    have hO : IsOpen ((fun z => extChartAt J x y + e (cubeMap N r z)) '' S) := by
      have h₁ : IsOpenMap fun z => extChartAt J x y + e (cubeMap N r z) :=
        (Homeomorph.addLeft (extChartAt J x y)).isOpenMap.comp
          (e.toHomeomorph.isOpenMap.comp (isOpenEmbedding_cubeMap h.1).isOpenMap)
      exact h₁ S hS
    have hsub : (fun z => extChartAt J x y + e (cubeMap N r z)) '' S ⊆ (extChartAt J x).target := by
      rintro _ ⟨z, -, rfl⟩
      exact hm z
    have himage : chartPoint J e x y r '' S = (extChartAt J x).source ∩ extChartAt J x ⁻¹'
        ((fun z => extChartAt J x y + e (cubeMap N r z)) '' S) := by
      rw [← (extChartAt J x).symm_image_eq_source_inter_preimage hsub, image_image]
      rfl
    rw [himage]
    exact isOpen_extChartAt_preimage' x hO

def IsChartRadius.map (h : IsChartRadius J e x y r) : C(Fin N → ℝ, M) :=
  ⟨chartPoint J e x y r, h.isOpenEmbedding.continuous⟩

theorem IsChartRadius.map_zero (h : IsChartRadius J e x y r) : h.map 0 = y := by
  change (extChartAt J x).symm (extChartAt J x y + e (cubeMap N r 0)) = y
  rw [cubeMap_zero, _root_.map_zero, add_zero]
  exact (extChartAt J x).left_inv (by rw [extChartAt_source]; exact h.2.1)

theorem IsChartRadius.mapsTo (h : IsChartRadius J e x y r) :
    MapsTo h.map ({0}ᶜ : Set (Fin N → ℝ)) ({y}ᶜ : Set M) :=
  mapsTo_compl_of_injective h.isOpenEmbedding.injective h.map_zero

def IsChartRadius.cls (h : IsChartRadius J e x y r) : Relative.Homology ℤ ({y}ᶜ : Set M) N :=
  chartClass h.map y h.mapsTo

theorem chartClass_eq_cls [T1Space M] (h : IsChartRadius J e x y r) (g : C(Fin N → ℝ, M))
    (hg : IsOpenEmbedding g) (h0 : g 0 = y) (m : MapsTo g ({0}ᶜ : Set (Fin N → ℝ)) ({y}ᶜ : Set M))
    (D : (Fin N → ℝ) →L[ℝ] E) (hD : HasFDerivAt (fun z => extChartAt J x (g z)) D 0)
    (hd : ((e.symm : E →L[ℝ] (Fin N → ℝ)).comp D).det ≠ 0) :
    chartClass g y m =
      (SignType.sign ((e.symm : E →L[ℝ] (Fin N → ℝ)).comp D).det : ℤ) • h.cls := by
  set a := extChartAt J x y with ha
  set k : (Fin N → ℝ) → (Fin N → ℝ) := fun z => uncubeMap N r (e.symm (extChartAt J x (g z) - a))
    with hk
  have hz : e.symm (extChartAt J x (g 0) - a) = 0 := by
    rw [h0, sub_self, _root_.map_zero]
  have k0 : k 0 = 0 := by
    change uncubeMap N r (e.symm (extChartAt J x (g 0) - a)) = 0
    rw [hz, uncubeMap_zero]
  have h₁ : HasFDerivAt (fun z => e.symm (extChartAt J x (g z) - a))
      ((e.symm : E →L[ℝ] (Fin N → ℝ)).comp D) 0 :=
    (e.symm : E →L[ℝ] (Fin N → ℝ)).hasFDerivAt.comp 0 (hD.sub_const a)
  have h₂ : HasFDerivAt k (((2 * r / Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (Fin N → ℝ)).comp
      ((e.symm : E →L[ℝ] (Fin N → ℝ)).comp D)) 0 := by
    have h₃ : HasFDerivAt (uncubeMap N r)
        ((2 * r / Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (Fin N → ℝ))
        (e.symm (extChartAt J x (g 0) - a)) := by
      rw [hz]
      exact hasFDerivAt_uncubeMap_zero
    exact h₃.comp (0 : Fin N → ℝ) h₁
  have hpos : (0 : ℝ) < ((2 * r / Real.pi)⁻¹) ^ N := pow_pos (inv_pos.2 (cubeScale_pos h.1)) _
  have hdet : (((2 * r / Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (Fin N → ℝ)).comp
      ((e.symm : E →L[ℝ] (Fin N → ℝ)).comp D)).det =
        ((2 * r / Real.pi)⁻¹) ^ N * ((e.symm : E →L[ℝ] (Fin N → ℝ)).comp D).det := by
    change LinearMap.det (((2 * r / Real.pi)⁻¹ • (LinearMap.id : (Fin N → ℝ) →ₗ[ℝ] _)).comp
      ((e.symm : E →L[ℝ] (Fin N → ℝ)).comp D).toLinearMap) = _
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
  have heq : ∀ᶠ z in 𝓝 0, h.map (k z) = g z := by
    have hs : ∀ᶠ z in 𝓝 0, g z ∈ (chartAt H x).source :=
      g.continuous.continuousAt.eventually_mem
        ((chartAt H x).open_source.mem_nhds (by rw [h0]; exact h.2.1))
    have hn : ∀ᶠ z in 𝓝 0, ‖e.symm (extChartAt J x (g z) - a)‖ < r :=
      h₁.continuousAt.norm.eventually_lt_const (by
        change ‖e.symm (extChartAt J x (g 0) - a)‖ < r
        rw [hz, norm_zero]
        exact h.1)
    filter_upwards [hs, hn] with z hz₁ hz₂
    change (extChartAt J x).symm (a + e (cubeMap N r (uncubeMap N r
      (e.symm (extChartAt J x (g z) - a))))) = g z
    rw [cubeMap_uncubeMap h.1 hz₂, e.apply_symm_apply, add_sub_cancel]
    exact (extChartAt J x).left_inv (by rwa [extChartAt_source])
  have key := chartClass_eq_sign_zsmul g h.map hg h.isOpenEmbedding y m h.mapsTo k _ k0 h₂
    (by rw [hdet]; exact mul_ne_zero hpos.ne' hd) heq
  rw [hdet, sign_mul, sign_pos hpos, one_mul] at key
  exact key

theorem tangentCoordChange_det_ne_zero [IsManifold J ∞ M] (hx : y ∈ (chartAt H x).source)
    (hx' : y ∈ (chartAt H x').source) : (tangentCoordChange J x' x y).det ≠ 0 := by
  have h₁ : y ∈ (extChartAt J x).source := by rwa [extChartAt_source]
  have h₂ : y ∈ (extChartAt J x').source := by rwa [extChartAt_source]
  have h : (tangentCoordChange J x x' y).comp (tangentCoordChange J x' x y) =
      ContinuousLinearMap.id ℝ E := by
    refine ContinuousLinearMap.ext fun v => ?_
    change tangentCoordChange J x x' y (tangentCoordChange J x' x y v) = v
    rw [tangentCoordChange_comp ⟨⟨h₂, h₁⟩, h₂⟩, tangentCoordChange_self h₂]
  intro h0
  have h' := congrArg (fun f : E →L[ℝ] E => LinearMap.det f.toLinearMap) h
  change LinearMap.det ((tangentCoordChange J x x' y).toLinearMap ∘ₗ
    (tangentCoordChange J x' x y).toLinearMap) = LinearMap.det LinearMap.id at h'
  have h0' : LinearMap.det (tangentCoordChange J x' x y).toLinearMap = 0 := h0
  rw [LinearMap.det_comp, h0', mul_zero, LinearMap.det_id] at h'
  exact zero_ne_one h'

theorem IsChartRadius.cls_change [T1Space M] [IsManifold J ∞ M] (h : IsChartRadius J e x y r)
    (h' : IsChartRadius J e x' y r') (hi : J.IsInteriorPoint y) :
    h'.cls = (SignType.sign (tangentCoordChange J x' x y).det : ℤ) • h.cls := by
  have h₁ : y ∈ (extChartAt J x).source := by rw [extChartAt_source]; exact h.2.1
  have h₂ : y ∈ (extChartAt J x').source := by rw [extChartAt_source]; exact h'.2.1
  have hint : range J ∈ 𝓝 (extChartAt J x' y) :=
    mem_of_superset (isOpen_interior.mem_nhds
      (extChartAt_mem_interior_target (J := J) h'.2.1 hi))
      (interior_subset.trans (extChartAt_target_subset_range x'))
  have hT : HasFDerivAt (extChartAt J x ∘ (extChartAt J x').symm) (tangentCoordChange J x' x y)
      (extChartAt J x' y) :=
    (hasFDerivWithinAt_tangentCoordChange ⟨h₂, h₁⟩).hasFDerivAt hint
  set D : (Fin N → ℝ) →L[ℝ] E := (tangentCoordChange J x' x y).comp
    ((e : (Fin N → ℝ) →L[ℝ] E).comp (cubeDeriv N r' 0)) with hD
  have hDd : HasFDerivAt (fun z => extChartAt J x (h'.map z)) D 0 := by
    have h₃ : HasFDerivAt (fun z => extChartAt J x' y + e (cubeMap N r' z))
        ((e : (Fin N → ℝ) →L[ℝ] E).comp (cubeDeriv N r' 0)) 0 :=
      ((e : (Fin N → ℝ) →L[ℝ] E).hasFDerivAt.comp 0 (hasFDerivAt_cubeMap 0)).const_add _
    have hT' : HasFDerivAt (extChartAt J x ∘ (extChartAt J x').symm) (tangentCoordChange J x' x y)
        (extChartAt J x' y + e (cubeMap N r' 0)) := by
      rwa [cubeMap_zero, _root_.map_zero, add_zero]
    exact hT'.comp (0 : Fin N → ℝ) h₃
  have hdet : ((e.symm : E →L[ℝ] (Fin N → ℝ)).comp D).det =
      (tangentCoordChange J x' x y).det * (cubeDeriv N r' 0).det := by
    change LinearMap.det ((e.symm.toLinearEquiv : E →ₗ[ℝ] (Fin N → ℝ)) ∘ₗ
      ((tangentCoordChange J x' x y).toLinearMap ∘ₗ
        ((e.toLinearEquiv : (Fin N → ℝ) →ₗ[ℝ] E) ∘ₗ (cubeDeriv N r' 0).toLinearMap))) = _
    have h₃ : (e.symm.toLinearEquiv : E →ₗ[ℝ] (Fin N → ℝ)) ∘ₗ
        ((tangentCoordChange J x' x y).toLinearMap ∘ₗ
          ((e.toLinearEquiv : (Fin N → ℝ) →ₗ[ℝ] E) ∘ₗ (cubeDeriv N r' 0).toLinearMap)) =
        ((e.symm.toLinearEquiv : E →ₗ[ℝ] (Fin N → ℝ)) ∘ₗ
          (tangentCoordChange J x' x y).toLinearMap ∘ₗ
            (e.toLinearEquiv : (Fin N → ℝ) →ₗ[ℝ] E)) ∘ₗ (cubeDeriv N r' 0).toLinearMap := rfl
    rw [h₃, LinearMap.det_comp]
    refine congrArg (· * LinearMap.det (cubeDeriv N r' 0).toLinearMap) ?_
    exact LinearMap.det_conj (tangentCoordChange J x' x y).toLinearMap e.symm.toLinearEquiv
  have hc := det_cubeDeriv_pos (N := N) h'.1 0
  have key := chartClass_eq_cls h h'.map h'.isOpenEmbedding h'.map_zero h'.mapsTo D hDd
    (by rw [hdet]; exact mul_ne_zero (tangentCoordChange_det_ne_zero h.2.1 h'.2.1) hc.ne')
  rw [hdet, sign_mul, sign_pos hc, mul_one] at key
  exact key

end Chart

end Novikov.WallSurgery.Odd
