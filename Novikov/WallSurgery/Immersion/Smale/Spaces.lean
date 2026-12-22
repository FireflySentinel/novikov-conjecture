module

public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Compact
public import Novikov.SerreClass.Fibration
public import Novikov.SerreClass.HomotopyMap

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

section Jets

variable {Z X W V : Type*} [TopologicalSpace Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem continuous_iteratedFDeriv_comp {G : Z → W → V} {f : Z → X → W} {x : Z → X}
    (hG : ∀ z, ContDiffAt ℝ ∞ (G z) (f z (x z))) (hf : ∀ z, ContDiffAt ℝ ∞ (f z) (x z))
    (cG : ∀ m, Continuous fun z => iteratedFDeriv ℝ m (G z) (f z (x z)))
    (cf : ∀ m, Continuous fun z => iteratedFDeriv ℝ m (f z) (x z)) (m : ℕ) :
    Continuous fun z => iteratedFDeriv ℝ m (G z ∘ f z) (x z) := by
  have h : (fun z => iteratedFDeriv ℝ m (G z ∘ f z) (x z)) = fun z =>
      ∑ c : OrderedFinpartition m, c.compAlongOrderedFinpartitionL ℝ X W V
        (iteratedFDeriv ℝ c.length (G z) (f z (x z)))
        (fun i => iteratedFDeriv ℝ (c.partSize i) (f z) (x z)) := by
    funext z
    rw [iteratedFDeriv_comp (hG z) (hf z) (mod_cast le_top)]
    rfl
  rw [h]
  refine continuous_finsetSum _ fun c _ => ?_
  exact (((c.compAlongOrderedFinpartitionL ℝ X W V).continuous.comp (cG _)).eval
    (continuous_pi fun i => cf _))

theorem continuous_iteratedFDeriv_fderiv {F : Z → X → V} {x : Z → X}
    (cF : ∀ m, Continuous fun z => iteratedFDeriv ℝ m (F z) (x z)) (m : ℕ) :
    Continuous fun z => iteratedFDeriv ℝ m (fderiv ℝ (F z)) (x z) := by
  have h : (fun z => iteratedFDeriv ℝ m (fderiv ℝ (F z)) (x z)) = fun z =>
      continuousMultilinearCurryRightEquiv' ℝ m X V (iteratedFDeriv ℝ (m + 1) (F z) (x z)) := by
    funext z
    rw [iteratedFDeriv_succ_eq_comp_right]
    exact (LinearIsometryEquiv.apply_symm_apply _ _).symm
  rw [h]
  exact (continuousMultilinearCurryRightEquiv' ℝ m X V).continuous.comp (cF (m + 1))

end Jets

abbrev 𝔼 (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Disk (k : ℕ) := closedBall (0 : 𝔼 k) 1

abbrev Sphere (k : ℕ) := sphere (0 : 𝔼 k) 1

variable {k n : ℕ}

structure DiskImm (k n : ℕ) where
  toFun : Disk k → 𝔼 n
  exists_extension : ∃ F : 𝔼 k → 𝔼 n, ContDiff ℝ ∞ F ∧ (∀ x : Disk k, F x = toFun x) ∧
    ∀ x ∈ closedBall (0 : 𝔼 k) 1, Injective (fderiv ℝ F x)

namespace DiskImm

instance : CoeFun (DiskImm k n) fun _ => Disk k → 𝔼 n := ⟨DiskImm.toFun⟩

def ext (h : DiskImm k n) : 𝔼 k → 𝔼 n := h.exists_extension.choose

theorem contDiff_ext (h : DiskImm k n) : ContDiff ℝ ∞ h.ext :=
  h.exists_extension.choose_spec.1

theorem ext_apply (h : DiskImm k n) (x : Disk k) : h.ext x = h x :=
  h.exists_extension.choose_spec.2.1 x

theorem injective_fderiv_ext (h : DiskImm k n) {x : 𝔼 k} (hx : x ∈ closedBall (0 : 𝔼 k) 1) :
    Injective (fderiv ℝ h.ext x) :=
  h.exists_extension.choose_spec.2.2 x hx

def jet (h : DiskImm k n) (m : ℕ) : C(Disk k, 𝔼 k [×m]→L[ℝ] 𝔼 n) :=
  ⟨fun x => iteratedFDeriv ℝ m h.ext x,
    (h.contDiff_ext.continuous_iteratedFDeriv (mod_cast le_top)).comp continuous_subtype_val⟩

instance : TopologicalSpace (DiskImm k n) :=
  TopologicalSpace.induced (fun h m => h.jet m) inferInstance

theorem continuous_jet (m : ℕ) : Continuous fun h : DiskImm k n => h.jet m :=
  (continuous_apply m).comp
    (continuous_induced_dom (f := fun (h : DiskImm k n) (m : ℕ) => h.jet m))

theorem continuous_jet_eval (m : ℕ) :
    Continuous fun q : DiskImm k n × Disk k => iteratedFDeriv ℝ m q.1.ext q.2 :=
  ((continuous_jet m).comp continuous_fst).eval continuous_snd

def deriv (h : DiskImm k n) (x : Disk k) : 𝔼 k →L[ℝ] 𝔼 n := fderiv ℝ h.ext x

theorem continuous_deriv : Continuous fun q : DiskImm k n × Disk k => q.1.deriv q.2 := by
  have h : (fun q : DiskImm k n × Disk k => q.1.deriv q.2) = fun q =>
      continuousMultilinearCurryFin1 ℝ (𝔼 k) (𝔼 n) (iteratedFDeriv ℝ 1 q.1.ext q.2) := by
    funext q
    ext1 v
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rfl
  rw [h]
  exact (continuousMultilinearCurryFin1 ℝ (𝔼 k) (𝔼 n)).continuous.comp (continuous_jet_eval 1)

theorem injective_deriv (h : DiskImm k n) (x : Disk k) : Injective (h.deriv x) :=
  h.injective_fderiv_ext x.2

end DiskImm

def radial (g : Sphere k → 𝔼 n) (x : 𝔼 k) : 𝔼 n := extend Subtype.val g 0 (‖x‖⁻¹ • x)

def retraction (x : 𝔼 k) : 𝔼 k := ‖x‖⁻¹ • x

theorem norm_retraction {x : 𝔼 k} (hx : x ≠ 0) : ‖retraction x‖ = 1 := by
  rw [retraction, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem retraction_of_mem {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1) : retraction x = x := by
  rw [retraction, mem_sphere_zero_iff_norm.1 hx, inv_one, one_smul]

theorem contDiffAt_retraction {x : 𝔼 k} (hx : x ≠ 0) : ContDiffAt ℝ ∞ retraction x :=
  ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id

theorem fderiv_retraction {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1) (v : 𝔼 k) :
    fderiv ℝ retraction x v = v - inner ℝ x v • x := by
  have h1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have h0 : x ≠ 0 := by
    rintro rfl
    simp at h1
  have hn : HasFDerivAt (fun y : 𝔼 k => ‖y‖) (innerSL ℝ x) x := by
    have hs := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))
    simp only [Real.sqrt_sq (norm_nonneg _)] at hs
    refine hs.congr_fderiv ?_
    ext w
    simp [h1]
  have hi : HasFDerivAt (fun y : 𝔼 k => ‖y‖⁻¹) (-innerSL ℝ x) x := by
    refine ((hasDerivAt_inv (norm_ne_zero_iff.2 h0)).comp_hasFDerivAt x hn).congr_fderiv ?_
    simp [h1]
  have hr : HasFDerivAt retraction
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ (𝔼 k) + (-innerSL ℝ x).smulRight x) x :=
    hi.smul (hasFDerivAt_id x)
  rw [hr.fderiv]
  simp [h1, sub_eq_add_neg]

theorem radial_eq_comp {g : Sphere k → 𝔼 n} {F : 𝔼 k → 𝔼 n} (he : ∀ x : Sphere k, F x = g x)
    {x : 𝔼 k} (hx : x ≠ 0) : radial g x = F (retraction x) := by
  have hm : retraction x ∈ sphere (0 : 𝔼 k) 1 := mem_sphere_zero_iff_norm.2 (norm_retraction hx)
  refine (Subtype.val_injective.extend_apply g 0 ⟨_, hm⟩).trans (he ⟨_, hm⟩).symm

theorem radial_eventuallyEq {g : Sphere k → 𝔼 n} {F : 𝔼 k → 𝔼 n}
    (he : ∀ x : Sphere k, F x = g x) {x : 𝔼 k} (hx : x ≠ 0) :
    radial g =ᶠ[𝓝 x] F ∘ retraction := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
  exact radial_eq_comp he hy

theorem Sphere.ne_zero (x : Sphere k) : (x : 𝔼 k) ≠ 0 := fun h => by
  have := mem_sphere_zero_iff_norm.1 x.2
  rw [h, norm_zero] at this
  exact zero_ne_one this

structure BoundaryData (k n : ℕ) where
  g : Sphere k → 𝔼 n
  g' : Sphere k → 𝔼 n
  contDiffOn_g : ContDiffOn ℝ ∞ (radial g) {0}ᶜ
  contDiffOn_g' : ContDiffOn ℝ ∞ (radial g') {0}ᶜ
  immersion : ∀ x : Sphere k, ∀ v : 𝔼 k, fderiv ℝ (radial g) x v = 0 → ∃ a : ℝ, v = a • (x : 𝔼 k)
  transversal : ∀ x : Sphere k, g' x ∉ range (fderiv ℝ (radial g) x)

namespace BoundaryData

def jetOf {g : Sphere k → 𝔼 n} (hg : ContDiffOn ℝ ∞ (radial g) {0}ᶜ) (m : ℕ) :
    C(Sphere k, 𝔼 k [×m]→L[ℝ] 𝔼 n) :=
  ⟨fun x => iteratedFDeriv ℝ m (radial g) x,
    continuous_iff_continuousAt.2 fun x =>
      ((hg.contDiffAt (isOpen_compl_singleton.mem_nhds (Sphere.ne_zero x))).iteratedFDeriv_right
        (m := 0) (i := m) (mod_cast le_top)).continuousAt.comp continuous_subtype_val.continuousAt⟩

instance : TopologicalSpace (BoundaryData k n) :=
  TopologicalSpace.induced (fun b => (fun m => jetOf b.contDiffOn_g m,
    fun m => jetOf b.contDiffOn_g' m)) inferInstance

theorem continuous_of_jets {Z : Type*} [TopologicalSpace Z] {b : Z → BoundaryData k n}
    (hg : ∀ m, Continuous fun q : Z × Sphere k => iteratedFDeriv ℝ m (radial (b q.1).g) q.2)
    (hg' : ∀ m, Continuous fun q : Z × Sphere k => iteratedFDeriv ℝ m (radial (b q.1).g') q.2) :
    Continuous b :=
  continuous_induced_rng.2 <|
    (continuous_pi fun m => ContinuousMap.continuous_of_continuous_uncurry
      (fun z => jetOf (b z).contDiffOn_g m) (hg m)).prodMk
    (continuous_pi fun m => ContinuousMap.continuous_of_continuous_uncurry
      (fun z => jetOf (b z).contDiffOn_g' m) (hg' m))

end BoundaryData

namespace DiskImm

variable (h : DiskImm k n)

def boundaryValue (x : Sphere k) : 𝔼 n := h ⟨x, sphere_subset_closedBall x.2⟩

def radialDerivative (x : Sphere k) : 𝔼 n := h.deriv ⟨x, sphere_subset_closedBall x.2⟩ x

theorem ext_eq_boundaryValue (x : Sphere k) : h.ext x = h.boundaryValue x :=
  h.ext_apply ⟨x, sphere_subset_closedBall x.2⟩

def normalField (x : 𝔼 k) : 𝔼 n := fderiv ℝ h.ext x x

theorem contDiff_normalField : ContDiff ℝ ∞ h.normalField :=
  (h.contDiff_ext.fderiv_right (m := ∞) (mod_cast le_rfl)).clm_apply contDiff_id

theorem normalField_eq (x : Sphere k) : h.normalField x = h.radialDerivative x := rfl

theorem contDiffOn_radial {g : Sphere k → 𝔼 n} {F : 𝔼 k → 𝔼 n} (hF : ContDiff ℝ ∞ F)
    (he : ∀ x : Sphere k, F x = g x) : ContDiffOn ℝ ∞ (radial g) {0}ᶜ := fun x hx =>
  ((hF.contDiffAt.comp x (contDiffAt_retraction hx)).congr_of_eventuallyEq
    (radial_eventuallyEq he hx)).contDiffWithinAt

theorem fderiv_radial_boundaryValue (x : Sphere k) (v : 𝔼 k) :
    fderiv ℝ (radial h.boundaryValue) x v =
      fderiv ℝ h.ext x (v - inner ℝ (x : 𝔼 k) v • (x : 𝔼 k)) := by
  have h0 := Sphere.ne_zero x
  rw [(radial_eventuallyEq h.ext_eq_boundaryValue h0).fderiv_eq,
    fderiv_comp _ (h.contDiff_ext.differentiable (by simp) _)
      ((contDiffAt_retraction h0).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, retraction_of_mem x.2, fderiv_retraction x.2]

def boundaryData : BoundaryData k n where
  g := h.boundaryValue
  g' := h.radialDerivative
  contDiffOn_g := contDiffOn_radial h.contDiff_ext h.ext_eq_boundaryValue
  contDiffOn_g' := contDiffOn_radial h.contDiff_normalField h.normalField_eq
  immersion x v hv := by
    refine ⟨inner ℝ (x : 𝔼 k) v, ?_⟩
    rw [fderiv_radial_boundaryValue] at hv
    exact sub_eq_zero.1 (h.injective_fderiv_ext (sphere_subset_closedBall x.2)
      (hv.trans (map_zero _).symm))
  transversal x := by
    rintro ⟨v, hv⟩
    rw [fderiv_radial_boundaryValue] at hv
    have he := h.injective_fderiv_ext (sphere_subset_closedBall x.2) hv
    have hi := congrArg (inner ℝ (x : 𝔼 k)) he
    have h1 : inner ℝ (x : 𝔼 k) x = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
    rw [inner_sub_right, inner_smul_right, h1, mul_one, sub_self] at hi
    exact zero_ne_one hi

theorem continuous_boundaryData : Continuous (boundaryData : DiskImm k n → BoundaryData k n) := by
  let p : DiskImm k n × Sphere k → Disk k := fun q => ⟨q.2, sphere_subset_closedBall q.2.2⟩
  have hp : Continuous p := (continuous_subtype_val.comp continuous_snd).subtype_mk _
  have hx : Continuous fun q : DiskImm k n × Sphere k => (q.2 : 𝔼 k) :=
    continuous_subtype_val.comp continuous_snd
  have hrq : ∀ q : DiskImm k n × Sphere k, retraction (q.2 : 𝔼 k) = q.2 := fun q =>
    retraction_of_mem q.2.2
  have hr : ∀ q : DiskImm k n × Sphere k, ContDiffAt ℝ ∞ retraction (q.2 : 𝔼 k) := fun q =>
    contDiffAt_retraction (Sphere.ne_zero q.2)
  have cr : ∀ m, Continuous fun q : DiskImm k n × Sphere k =>
      iteratedFDeriv ℝ m retraction (q.2 : 𝔼 k) := fun m =>
    continuous_iff_continuousAt.2 fun q =>
      (((hr q).iteratedFDeriv_right (m := 0) (i := m)
        (mod_cast le_top)).continuousAt).comp_of_eq hx.continuousAt rfl
  have cF : ∀ m, Continuous fun q : DiskImm k n × Sphere k =>
      iteratedFDeriv ℝ m q.1.ext (q.2 : 𝔼 k) := fun m =>
    (continuous_jet_eval m).comp (continuous_fst.prodMk hp)
  have cN : ∀ m, Continuous fun q : DiskImm k n × Sphere k =>
      iteratedFDeriv ℝ m q.1.normalField (q.2 : 𝔼 k) := by
    intro m
    let B : (𝔼 k →L[ℝ] 𝔼 n) × 𝔼 k → 𝔼 n := fun z => z.1 z.2
    have hB : ContDiff ℝ ∞ B := contDiff_fst.clm_apply contDiff_snd
    let P : DiskImm k n → 𝔼 k → (𝔼 k →L[ℝ] 𝔼 n) × 𝔼 k := fun h y => (fderiv ℝ h.ext y, y)
    have hD : ∀ h : DiskImm k n, ContDiff ℝ ∞ (fderiv ℝ h.ext) := fun h =>
      h.contDiff_ext.fderiv_right (mod_cast le_rfl)
    have hP : ∀ h : DiskImm k n, ContDiff ℝ ∞ (P h) := fun h => (hD h).prodMk contDiff_id
    have cid : ∀ j, Continuous fun q : DiskImm k n × Sphere k =>
        iteratedFDeriv ℝ j (id : 𝔼 k → 𝔼 k) (q.2 : 𝔼 k) := fun j =>
      (contDiff_id.continuous_iteratedFDeriv (n := ∞) (mod_cast le_top)).comp hx
    have cP : ∀ j, Continuous fun q : DiskImm k n × Sphere k =>
        iteratedFDeriv ℝ j (P q.1) (q.2 : 𝔼 k) := by
      intro j
      have he : (fun q : DiskImm k n × Sphere k => iteratedFDeriv ℝ j (P q.1) (q.2 : 𝔼 k)) =
          fun q => ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => 𝔼 k) (𝔼 k →L[ℝ] 𝔼 n) (𝔼 k)
            (iteratedFDeriv ℝ j (fderiv ℝ q.1.ext) q.2, iteratedFDeriv ℝ j id (q.2 : 𝔼 k)) := by
        funext q
        exact iteratedFDeriv_prodMk (hD q.1).contDiffAt contDiffAt_id (mod_cast le_top)
      rw [he]
      exact (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => 𝔼 k) (𝔼 k →L[ℝ] 𝔼 n)
        (𝔼 k)).continuous.comp
          ((continuous_iteratedFDeriv_fderiv (x := fun q => (q.2 : 𝔼 k))
            (F := fun q : DiskImm k n × Sphere k => q.1.ext) cF j).prodMk (cid j))
    have cPv : Continuous fun q : DiskImm k n × Sphere k => P q.1 q.2 := by
      have he : (fun q : DiskImm k n × Sphere k => P q.1 q.2) =
          fun q => (q.1.deriv (p q), (q.2 : 𝔼 k)) := rfl
      rw [he]
      exact (continuous_deriv.comp (continuous_fst.prodMk hp)).prodMk hx
    exact continuous_iteratedFDeriv_comp (G := fun _ => B) (f := fun q => P q.1)
      (x := fun q : DiskImm k n × Sphere k => (q.2 : 𝔼 k)) (fun _ => hB.contDiffAt)
      (fun q => (hP q.1).contDiffAt) (fun j => (hB.continuous_iteratedFDeriv (mod_cast le_top)).comp
        cPv) cP m
  have key : ∀ (F : DiskImm k n → 𝔼 k → 𝔼 n) (g : DiskImm k n → Sphere k → 𝔼 n),
      (∀ h, ContDiff ℝ ∞ (F h)) → (∀ h, ∀ x : Sphere k, F h x = g h x) →
      (∀ m, Continuous fun q : DiskImm k n × Sphere k => iteratedFDeriv ℝ m (F q.1) (q.2 : 𝔼 k)) →
      ∀ m, Continuous fun q : DiskImm k n × Sphere k =>
        iteratedFDeriv ℝ m (radial (g q.1)) (q.2 : 𝔼 k) := by
    intro F g hF he cF m
    have heq : (fun q : DiskImm k n × Sphere k => iteratedFDeriv ℝ m (radial (g q.1)) (q.2 : 𝔼 k)) =
        fun q => iteratedFDeriv ℝ m (F q.1 ∘ retraction) (q.2 : 𝔼 k) := by
      funext q
      exact ((radial_eventuallyEq (he q.1) (Sphere.ne_zero q.2)).iteratedFDeriv ℝ m).eq_of_nhds
    rw [heq]
    refine continuous_iteratedFDeriv_comp (G := fun q => F q.1) (f := fun _ => retraction)
      (x := fun q : DiskImm k n × Sphere k => (q.2 : 𝔼 k)) (fun q => (hF q.1).contDiffAt) hr
      (fun j => ?_) cr m
    exact (cF j).congr fun q => by rw [hrq q]
  exact BoundaryData.continuous_of_jets (b := boundaryData)
    (key ext boundaryValue contDiff_ext (fun h => h.ext_eq_boundaryValue) cF)
    (key normalField radialDerivative contDiff_normalField (fun h => h.normalField_eq) cN)

end DiskImm

def boundaryMap (k n : ℕ) : C(DiskImm k n, BoundaryData k n) :=
  ⟨DiskImm.boundaryData, DiskImm.continuous_boundaryData⟩

abbrev RelativeImm (f₀ : DiskImm k n) :=
  {h : DiskImm k n // ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
    h x = f₀ x ∧ h.deriv x = f₀.deriv x}

abbrev RelativeFrame (f₀ : DiskImm k n) :=
  {φ : C(Disk k, 𝔼 k →L[ℝ] 𝔼 n) // (∀ x, Injective (φ x)) ∧
    ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 → φ x = f₀.deriv x}

def derivativeMap (f₀ : DiskImm k n) : C(RelativeImm f₀, RelativeFrame f₀) where
  toFun h := ⟨⟨h.1.deriv, DiskImm.continuous_deriv.comp (Continuous.prodMk_right h.1)⟩,
    h.1.injective_deriv, fun x hx => (h.2 x hx).2⟩
  continuous_toFun :=
    (ContinuousMap.continuous_of_continuous_uncurry
      (fun h : RelativeImm f₀ => (⟨h.1.deriv,
        DiskImm.continuous_deriv.comp (Continuous.prodMk_right h.1)⟩ : C(Disk k, 𝔼 k →L[ℝ] 𝔼 n)))
      (DiskImm.continuous_deriv.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).subtype_mk _

def componentsMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.map f fun _ _ h => Joined.map h f.continuous

structure IsWeakHomotopyEquivalence {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop where
  bijective_components : Bijective (componentsMap f)
  bijective_homotopyGroup : ∀ (m : ℕ) (x : X), Bijective
    (Novikov.Serre.homotopyGroupMapFun f x : π_ (m + 1) X x → π_ (m + 1) Y (f x))

end Novikov.WallSurgery.Smale
