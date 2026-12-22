module

public import OAI.DifferentialTopology.MatchGerms
public import Novikov.SmoothCobordism.Whitney.DiskEmbedding
public import Novikov.SmoothCobordism.Whitney.AmbientIsotopy
public import Novikov.SmoothCobordism.Whitney.IsotopyOps
public import Novikov.SmoothCobordism.SphereSum.Model
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.SphereSum

open Whitney

theorem injective_mfderiv_of_eventually_leftInverse {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace Y] [ChartedSpace F Y] [TopologicalSpace Z] [ChartedSpace G Z] {j : X → Y}
    {l : Y → Z} {h : X → Z} {x : X} (hj : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) j x)
    (hl : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, G) l (j x)) (e : l ∘ j =ᶠ[𝓝 x] h)
    (hh : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) h x)) :
    Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) j x) := by
  have hm : (show E →L[ℝ] G from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) h x) =
      (show F →L[ℝ] G from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) l (j x)).comp
        (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) j x) :=
    e.mfderiv_eq.symm.trans (mfderiv_comp x hl hj)
  intro a b hab
  refine hh ?_
  change (show E →L[ℝ] G from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) h x) a =
    (show E →L[ℝ] G from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) h x) b
  rw [hm]
  exact congrArg (show F →L[ℝ] G from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) l (j x)) hab

variable {EM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace M]
  [ChartedSpace EM M]

def copyHomeomorph (A : Ambient EM M) : M ≃ₜ A.Copy where
  toFun := A.toCopy
  invFun := A.ofCopy
  left_inv := A.ofCopy_toCopy
  right_inv y := Subtype.ext (A.e_ofCopy y)
  continuous_toFun := A.continuous_toCopy
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have h : ContinuousAt A.retract y.1 := by
      obtain ⟨y, x, rfl⟩ := y
      exact ((A.contMDiffAt_retract x).self_of_nhds).continuousAt
    exact h.comp continuousAt_subtype_val

theorem smoothAt_toCopy_comp (A : Ambient EM M) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E → M} {x : E}
    (h : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EM) ∞ g z) :
    letI := A.copyRetract
    DifferentialTopology.SmoothAt (A.toCopy ∘ g) x := by
  let _ := A.copyRetract
  have e : ambientMap (A.toCopy ∘ g) = A.e ∘ g := by
    rw [ambientMap_eq_comp]
    rfl
  change SmoothNear (ambientMap (A.toCopy ∘ g)) x
  rw [e]
  exact h.mono fun z hz => (A.contMDiff.contMDiffAt.comp z hz).contDiffAt

theorem immersionAt_toCopy_comp (A : Ambient EM M) [IsManifold 𝓘(ℝ, EM) ∞ M] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E → M} {x : E}
    (h : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EM) ∞ g z)
    (hd : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EM) g x)) :
    letI := A.copyRetract
    ImmersionAt (A.toCopy ∘ g) x := by
  let _ := A.copyRetract
  refine ⟨smoothAt_toCopy_comp A h, ?_⟩
  rw [InjectiveDifferential.iff_injective_of_vectorSource]
  have e : ambientMap (A.toCopy ∘ g) = A.e ∘ g := by
    rw [ambientMap_eq_comp]
    rfl
  change Injective (fderiv ℝ (ambientMap (A.toCopy ∘ g)) x)
  rw [e]
  have hc := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, EM))
    (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) x (g := A.e) (f := g)
    (A.contMDiff.mdifferentiableAt (by simp)) (h.self_of_nhds.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hc
  intro a b hab
  refine hd (A.injective_mfderiv (g x) ?_)
  exact (DFunLike.congr_fun hc a).symm.trans (hab.trans (DFunLike.congr_fun hc b))

theorem localDiffeoAt_toCopy_comp (A : Ambient EM M) [FiniteDimensional ℝ EM]
    [IsManifold 𝓘(ℝ, EM) ∞ M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → M} {x : E}
    (h : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EM) ∞ g z)
    (hd : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EM) g x)) (hdim : finrank ℝ E = finrank ℝ EM) :
    letI := A.copyRetract
    LocalDiffeoAt (A.toCopy ∘ g) x := by
  let _ := A.copyRetract
  refine (immersionAt_toCopy_comp A h hd).localDiffeoAt_of_dim_eq ?_
  rw [localDim_eq_finrank, A.localDim_copy, hdim]

theorem exists_isotopy_of_isAmbientIsotopyEnd (A : Ambient EM M) [T2Space M]
    [IsManifold 𝓘(ℝ, EM) ∞ M] {U : Set M} :
    letI := A.copyRetract
    ∀ e : A.Copy ≃ₜ A.Copy, IsAmbientIsotopyEnd e (A.ofCopy ⁻¹' U) →
      ∃ F : Isotopy M M,
        F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M)
          (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M) ∧
        F.slice 0 = Homeomorph.refl M ∧ IsCompact F.support ∧ F.support ⊆ U ∧
        ∀ x, F.slice 1 x = A.ofCopy (e (A.toCopy x)) := by
  let _ := A.copyRetract
  rintro e ⟨p, h, h₀, h₁, K, hK, hKU, hfix⟩
  set q : ℝ × A.Copy → A.Copy := fun z => (h.toHomeomorph.symm z).2 with hq
  have hfst : ∀ z, (h.toHomeomorph.symm z).1 = z.1 := fun z => by
    have := congrArg Prod.fst (h.toHomeomorph.apply_symm_apply z)
    exact this
  have hl : ∀ t y, q (t, p (t, y)) = y := fun t y =>
    congrArg Prod.snd (h.toHomeomorph.symm_apply_apply (t, y))
  have hr : ∀ t y, p (t, q (t, y)) = y := fun t y => by
    have e : h.toHomeomorph.symm (t, y) = (t, q (t, y)) := Prod.ext (hfst (t, y)) rfl
    have := congrArg Prod.snd (h.toHomeomorph.apply_symm_apply (t, y))
    rwa [e] at this
  have smooth : ∀ π : ℝ × A.Copy → A.Copy, (∀ z, DifferentialTopology.SmoothAt π z) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM)) 𝓘(ℝ, EM) ∞
        (uncurry fun t x => A.ofCopy (π (t, A.toCopy x))) := by
    intro π hπ z
    have : Nonempty (ℝ × A.Copy) := ⟨(z.1, A.toCopy z.2)⟩
    have hamb : ∀ w : ℝ × M, ambientMap π (w.1, A.e w.2) = A.e (A.ofCopy (π (w.1, A.toCopy w.2))) :=
      fun w => (ambientMap_embed π (w.1, A.toCopy w.2)).trans (A.e_ofCopy _).symm
    have hc : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin A.N))
        𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (ambientMap π) (z.1, A.e z.2) :=
      (show ContDiffAt ℝ ∞ (ambientMap π) (z.1, A.e z.2) from
        (hπ (z.1, A.toCopy z.2)).self_of_nhds).contMDiffAt
    have hi : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EM)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin A.N)) ∞
        (fun w : ℝ × M => (w.1, A.e w.2)) z :=
      contMDiffAt_fst.prodMk_space (A.contMDiff.contMDiffAt.comp z contMDiffAt_snd)
    have hrt : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EM) ∞ A.retract
        (ambientMap π (z.1, A.e z.2)) := by
      rw [hamb]
      exact (A.contMDiffAt_retract _).self_of_nhds
    refine (hrt.comp z (hc.comp z hi)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    change A.ofCopy (π (w.1, A.toCopy w.2)) = A.retract (ambientMap π (w.1, A.e w.2))
    rw [hamb, A.retract_e]
  have hp : ∀ z, DifferentialTopology.SmoothAt p z := fun z =>
    (h.localDiffeoAt z).smoothAt.thenComp (DifferentialTopology.SmoothAt.snd _)
  have hq' : ∀ z, DifferentialTopology.SmoothAt q z := fun z =>
    ((IsDiffeomorphism.symm (g := h.toHomeomorph) h).localDiffeoAt z).smoothAt.thenComp
      (DifferentialTopology.SmoothAt.snd _)
  obtain ⟨F, hF, hF0, hFc, hFs, -, hF1⟩ := Novikov.Isotopy.exists_of_inverse
    (I := 𝓘(ℝ, EM)) (V := M) (smooth p hp) (smooth q hq')
    (fun t x => by
      rw [show A.toCopy (A.ofCopy (p (t, A.toCopy x))) = p (t, A.toCopy x) from
        (copyHomeomorph A).apply_symm_apply _, hl, A.ofCopy_toCopy])
    (fun t x => by
      rw [show A.toCopy (A.ofCopy (q (t, A.toCopy x))) = q (t, A.toCopy x) from
        (copyHomeomorph A).apply_symm_apply _, hr, A.ofCopy_toCopy])
    (fun x => by
      rw [h₀, A.ofCopy_toCopy])
    (hK.image (copyHomeomorph A).symm.continuous)
    (fun t x hx => by
      rw [hfix t _ fun hm => hx ⟨_, hm, A.ofCopy_toCopy x⟩, A.ofCopy_toCopy])
  refine ⟨F, hF, hF0, hFc, hFs.trans ?_, fun x => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hKU hy
  · rw [hF1]
    rw [h₁]

def reflectTime (p n : ℕ) : Model p n ≃L[ℝ] Model p n :=
  (ContinuousLinearEquiv.refl ℝ _).prodCongr
    ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ _))

theorem reflectTime_plane {p n : ℕ} (y : EuclideanSpace ℝ (Fin p)) :
    reflectTime p n (y, 0, 0) = (y, 0, 0) :=
  Prod.ext rfl (Prod.ext neg_zero rfl)

theorem det_reflectTime (p n : ℕ) :
    ((reflectTime p n : Model p n →L[ℝ] Model p n)).det = -1 := by
  have e : ((reflectTime p n : Model p n →L[ℝ] Model p n) : Model p n →ₗ[ℝ] Model p n) =
      LinearMap.prodMap LinearMap.id
        (LinearMap.prodMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) LinearMap.id) := rfl
  have h : LinearMap.det (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) = -1 := by
    rw [LinearMap.det_ring]
    rfl
  rw [ContinuousLinearMap.det, e, LinearMap.det_prodMap, LinearMap.det_prodMap,
    LinearMap.det_id, LinearMap.det_id, h]
  ring

theorem exists_move (A : Ambient EM M) [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M]
    {p n : ℕ} (hdim : finrank ℝ (Model p n) = finrank ℝ EM) {j g : Model p n → M}
    (hj : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, Model p n) 𝓘(ℝ, EM) ∞ j z)
    (hjd : Injective (mfderiv 𝓘(ℝ, Model p n) 𝓘(ℝ, EM) j 0))
    (hg : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, Model p n) 𝓘(ℝ, EM) ∞ g z)
    (hgd : Injective (mfderiv 𝓘(ℝ, Model p n) 𝓘(ℝ, EM) g 0)) {U : Set M} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hjU : j 0 ∈ U) (hgU : g 0 ∈ U) :
    letI := A.copyRetract
    ∃ e : A.Copy ≃ₜ A.Copy, IsAmbientIsotopyEnd e (A.ofCopy ⁻¹' U) ∧
      ∀ᶠ y : EuclideanSpace ℝ (Fin p) in 𝓝 0,
        e (A.toCopy (j (y, 0, 0))) = A.toCopy (g (y, 0, 0)) := by
  let _ := A.copyRetract
  have hV : IsOpen (A.ofCopy ⁻¹' U) := hU.preimage (copyHomeomorph A).symm.continuous
  have hVc : IsPreconnected (A.ofCopy ⁻¹' U) :=
    (copyHomeomorph A).symm.isPreconnected_preimage.mpr hUc
  have mem : ∀ x ∈ U, A.toCopy x ∈ A.ofCopy ⁻¹' U := fun x hx => by
    change A.ofCopy (A.toCopy x) ∈ U
    rwa [A.ofCopy_toCopy]
  obtain ⟨e₁, he₁, hp⟩ := isAmbientIsotopyEnd_point hVc (hV.mem_nhdsSet.mpr Subset.rfl)
    (mem _ hjU) (mem _ hgU)
  set f₀ : Model p n → A.Copy := e₁ ∘ A.toCopy ∘ j with hf₀
  set g₀ : Model p n → A.Copy := A.toCopy ∘ g with hg₀
  have a : LocalDiffeoAt f₀ 0 :=
    (localDiffeoAt_toCopy_comp A hj hjd hdim).join (he₁.diffeo.localDiffeoAt _)
  have b : LocalDiffeoAt g₀ 0 := localDiffeoAt_toCopy_comp A hg hgd hdim
  have e₀ : f₀ 0 = g₀ 0 := hp
  set B : Model p n →L[ℝ] Model p n := inverseDifferential f₀ 0 ∘L differential g₀ 0 with hB
  have hBinj : Injective B := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h₁ := congrArg (differential f₀ 0) hv
    rw [map_zero] at h₁
    change differential f₀ 0 (inverseDifferential f₀ 0 (differential g₀ 0 v)) = 0 at h₁
    rw [a.inv_right, e₀] at h₁
    have h₂ : tangentProjection (g₀ 0) (differential g₀ 0 v) = differential g₀ 0 v :=
      tangentSpace_eq.mp (b.smoothAt.differential_mem_tangentSpace v)
    rw [h₂] at h₁
    exact InjectiveDifferential.iff_injective_of_vectorSource.mp b.injectiveDifferential
      (h₁.trans (map_zero _).symm)
  have hBdet : B.det ≠ 0 := by
    have h := (LinearEquiv.ofInjectiveEndo (B : Model p n →ₗ[ℝ] Model p n) hBinj).isUnit_det'
    exact h.ne_zero
  obtain ⟨f₁, a₁, e₁', hplane, hsign⟩ : ∃ f₁ : Model p n → A.Copy, LocalDiffeoAt f₁ 0 ∧
      f₁ 0 = g₀ 0 ∧ (∀ y : EuclideanSpace ℝ (Fin p), f₁ (y, 0, 0) = f₀ (y, 0, 0)) ∧
      detSign (inverseDifferential f₁ 0 ∘L differential g₀ 0) = 1 := by
    rcases lt_or_gt_of_ne hBdet with hneg | hpos
    swap
    · exact ⟨f₀, a, e₀, fun _ => rfl, detSign_plus hpos⟩
    set R := reflectTime p n with hR
    have hR0 : R 0 = 0 := map_zero R
    have inv : InverseGerms (R : Model p n → Model p n) R.symm 0 := by
      refine ⟨⟨smoothAt_iff.2 (SmoothNear.of R.contDiff), smoothAt_iff.2
        (SmoothNear.of R.symm.contDiff), Eventually.of_forall R.symm_apply_apply⟩,
        Eventually.of_forall R.apply_symm_apply⟩
    have hRs : R.symm = R := by
      refine ContinuousLinearEquiv.ext (funext fun v => R.injective ?_)
      rw [R.apply_symm_apply]
      exact Prod.ext rfl (Prod.ext (neg_neg _).symm rfl)
    have aR : LocalDiffeoAt f₀ (R 0) := by rwa [hR0]
    refine ⟨f₀ ∘ R, inv.localDiffeoAt.join aR, (congrArg f₀ hR0).trans e₀,
      fun y => congrArg f₀ (reflectTime_plane y), ?_⟩
    have hi : inverseDifferential (f₀ ∘ R) 0 =
        (R : Model p n →L[ℝ] Model p n) ∘L inverseDifferential f₀ 0 := by
      rw [LocalDiffeoAt.inv_comp inv.localDiffeoAt aR, inv.inverseDifferential_eq, hRs, hR0]
      have h : differential (R : Model p n → Model p n) 0 = (R : Model p n →L[ℝ] Model p n) :=
        (differential_eq_fderiv ..).trans (R : Model p n →L[ℝ] Model p n).fderiv
      rw [h]
    rw [hi]
    refine detSign_plus ?_
    have h : (((R : Model p n →L[ℝ] Model p n) ∘L inverseDifferential f₀ 0) ∘L
        differential g₀ 0).det = (R : Model p n →L[ℝ] Model p n).det * B.det :=
      LinearMap.det_comp ((R : Model p n →L[ℝ] Model p n) : Model p n →ₗ[ℝ] Model p n)
        (B : Model p n →ₗ[ℝ] Model p n)
    rw [h, det_reflectTime]
    linarith
  have hnh : A.ofCopy ⁻¹' U ∈ 𝓝 (f₁ 0) := by
    rw [e₁']
    exact hV.mem_nhds (mem _ hgU)
  obtain ⟨e₂, he₂, -, h₂⟩ := pointed a₁ b e₁' hsign hnh
  refine ⟨e₁.trans e₂, he₁.trans he₂, ?_⟩
  rw [nhdsSet_singleton] at h₂
  have ht : Tendsto (fun y : EuclideanSpace ℝ (Fin p) => ((y, 0, 0) : Model p n)) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto _
  filter_upwards [ht.eventually h₂] with y hy
  change e₂ (f₀ (y, 0, 0)) = g₀ (y, 0, 0)
  rw [← hplane]
  exact hy

theorem exists_thickening [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M] {p n : ℕ}
    (hdim : finrank ℝ EM = p + 1 + n) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin p)) N] [IsManifold (𝓡 p) ∞ N] {S : N → M}
    (hS : Manifold.IsSmoothEmbedding (𝓡 p) 𝓘(ℝ, EM) ∞ S)
    (σ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) (𝓡 p) (EuclideanSpace ℝ (Fin p)) N ∞)
    (h0 : (0 : EuclideanSpace ℝ (Fin p)) ∈ σ.source) :
    ∃ j : Model p n → M, (∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, Model p n) 𝓘(ℝ, EM) ∞ j z) ∧
      Injective (mfderiv 𝓘(ℝ, Model p n) 𝓘(ℝ, EM) j 0) ∧
      ∀ᶠ y : EuclideanSpace ℝ (Fin p) in 𝓝 0, j (y, 0, 0) = S (σ y) := by
  have h := hS.isImmersion.isImmersionAt (σ 0)
  set φ := h.domChart with hφ
  set ψ := h.codChart with hψ
  set L := h.equiv with hL
  have : FiniteDimensional ℝ h.complement :=
    FiniteDimensional.of_injective (L.toLinearEquiv.toLinearMap.comp
      (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin p)) h.complement))
      (L.injective.comp LinearMap.inr_injective)
  have hc : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin n)) = finrank ℝ h.complement := by
    have h₁ := L.toLinearEquiv.finrank_eq
    rw [finrank_prod, finrank_euclideanSpace_fin, hdim] at h₁
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
    omega
  set κ : (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] h.complement := ContinuousLinearEquiv.ofFinrankEq hc
  set j : Model p n → M := fun z => ψ.symm (L (φ (σ z.1), κ z.2)) with hj
  set W : Set (Model p n) := {z | z.1 ∈ σ.source ∧ σ z.1 ∈ φ.source ∧ L (φ (σ z.1), κ z.2) ∈ ψ.target}
    with hW
  have hσc : ContinuousOn (fun z : Model p n => σ z.1) (Prod.fst ⁻¹' σ.source) :=
    σ.contMDiffOn_toFun.continuousOn.comp continuous_fst.continuousOn fun _ hz => hz
  have hW₁ : IsOpen (Prod.fst ⁻¹' σ.source ∩ (fun z : Model p n => σ z.1) ⁻¹' φ.source) :=
    hσc.isOpen_inter_preimage (σ.open_source.preimage continuous_fst) φ.open_source
  have hWo : IsOpen W := by
    have hc' : ContinuousOn (fun z : Model p n => L (φ (σ z.1), κ z.2))
        (Prod.fst ⁻¹' σ.source ∩ (fun z : Model p n => σ z.1) ⁻¹' φ.source) :=
      L.continuous.comp_continuousOn (((φ.continuousOn.comp (hσc.mono inter_subset_left)
        fun _ hz => hz.2)).prodMk (κ.continuous.comp continuous_snd).continuousOn)
    have := hc'.isOpen_inter_preimage hW₁ ψ.open_target
    convert this using 1
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩, fun hz => ⟨hz.1.1, hz.1.2, hz.2⟩⟩
  have hplane : ∀ y : EuclideanSpace ℝ (Fin p), y ∈ σ.source → σ y ∈ φ.source →
      L (φ (σ y), 0) = ψ (S (σ y)) ∧ S (σ y) ∈ ψ.source := by
    intro y _ hy
    have hm : φ (σ y) ∈ (φ.extend (𝓡 p)).target := by
      have := (φ.extend (𝓡 p)).map_source (show σ y ∈ (φ.extend (𝓡 p)).source by
        rwa [φ.extend_source])
      exact this
    have e := h.writtenInCharts hm
    have e' : (φ.extend (𝓡 p)).symm (φ (σ y)) = σ y :=
      (φ.extend (𝓡 p)).left_inv (by rwa [φ.extend_source])
    change ψ (S ((φ.extend (𝓡 p)).symm (φ (σ y)))) = L (φ (σ y), 0) at e
    rw [e'] at e
    exact ⟨e.symm, h.source_subset_preimage_source hy⟩
  have hφ0 : σ 0 ∈ φ.source := h.mem_domChart_source
  have h0W : (0 : Model p n) ∈ W := by
    refine ⟨h0, hφ0, ?_⟩
    change L (φ (σ 0), κ 0) ∈ ψ.target
    rw [map_zero, (hplane 0 h0 hφ0).1]
    exact ψ.map_source (hplane 0 h0 hφ0).2
  have hσs : ∀ z ∈ W, ContMDiffAt 𝓘(ℝ, Model p n) (𝓡 p) ∞ (fun z : Model p n => σ z.1) z := by
    intro z hz
    exact (σ.contMDiffOn_toFun.contMDiffAt (σ.open_source.mem_nhds hz.1)).comp z
      (contDiff_fst.contMDiff.contMDiffAt)
  have hjs : ∀ z ∈ W, ContMDiffAt 𝓘(ℝ, Model p n) 𝓘(ℝ, EM) ∞ j z := by
    intro z hz
    have h₁ : ContMDiffAt 𝓘(ℝ, Model p n) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞
        (fun z : Model p n => φ (σ z.1)) z :=
      ((contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).contMDiffAt
        (φ.open_source.mem_nhds hz.2.1)).comp z (hσs z hz)
    have h₂ : ContMDiffAt 𝓘(ℝ, Model p n) 𝓘(ℝ, h.complement) ∞ (fun z : Model p n => κ z.2) z :=
      (κ.contDiff.comp (contDiff_snd (𝕜 := ℝ) (n := ∞))).contMDiff.contMDiffAt
    have h₃ : ContMDiffAt 𝓘(ℝ, Model p n) 𝓘(ℝ, EM) ∞
        (fun z : Model p n => L (φ (σ z.1), κ z.2)) z :=
      L.contDiff.contMDiff.contMDiffAt.comp z (h₁.prodMk_space h₂)
    exact ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).contMDiffAt
      (ψ.open_target.mem_nhds hz.2.2)).comp z h₃
  refine ⟨j, Filter.mem_of_superset (hWo.mem_nhds h0W) hjs, ?_, ?_⟩
  swap
  · have ht : Tendsto (fun y : EuclideanSpace ℝ (Fin p) => ((y, 0, 0) : Model p n)) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [ht.eventually (hWo.mem_nhds h0W)] with y hy
    change ψ.symm (L (φ (σ y), κ 0)) = S (σ y)
    rw [map_zero, (hplane y hy.1 hy.2.1).1, ψ.left_inv (hplane y hy.1 hy.2.1).2]
  set l : M → Model p n := fun m =>
    (σ.invFun (φ.symm (L.symm (ψ m)).1), κ.symm (L.symm (ψ m)).2) with hl
  have hback : ∀ z ∈ W, ψ (j z) = L (φ (σ z.1), κ z.2) := fun z hz => ψ.right_inv hz.2.2
  have hlj : l ∘ j =ᶠ[𝓝 0] _root_.id := by
    filter_upwards [hWo.mem_nhds h0W] with z hz
    change (σ.invFun (φ.symm (L.symm (ψ (j z))).1), κ.symm (L.symm (ψ (j z))).2) = z
    rw [hback z hz, L.symm_apply_apply]
    refine Prod.ext ?_ (κ.symm_apply_apply _)
    change σ.invFun (φ.symm (φ (σ z.1))) = z.1
    rw [φ.left_inv hz.2.1]
    exact σ.left_inv' hz.1
  have hls : ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, Model p n) ∞ l (j 0) := by
    have hjψ : j 0 ∈ ψ.source := ψ.map_target h0W.2.2
    have h₁ : ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin p) × h.complement) ∞
        (fun m => L.symm (ψ m)) (j 0) :=
      L.symm.contDiff.contMDiff.contMDiffAt.comp (j 0)
        ((contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).contMDiffAt
          (ψ.open_source.mem_nhds hjψ))
    have hv : L.symm (ψ (j 0)) = (φ (σ 0), κ 0) := by
      rw [hback 0 h0W, L.symm_apply_apply]
      rfl
    have h₂ : ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞
        (fun m => (L.symm (ψ m)).1) (j 0) := contDiff_fst.contMDiff.contMDiffAt.comp (j 0) h₁
    have h₃ : ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, h.complement) ∞
        (fun m => (L.symm (ψ m)).2) (j 0) := contDiff_snd.contMDiff.contMDiffAt.comp (j 0) h₁
    have hφt : (L.symm (ψ (j 0))).1 ∈ φ.target := by
      rw [hv]
      exact φ.map_source hφ0
    have h₄ : ContMDiffAt 𝓘(ℝ, EM) (𝓡 p) ∞ (fun m => φ.symm (L.symm (ψ m)).1) (j 0) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).contMDiffAt
        (φ.open_target.mem_nhds hφt)).comp (j 0) h₂
    have hσt : φ.symm (L.symm (ψ (j 0))).1 ∈ σ.target := by
      rw [hv]
      change φ.symm (φ (σ 0)) ∈ σ.target
      rw [φ.left_inv hφ0]
      exact σ.map_source' h0
    have h₅ : ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞
        (fun m => σ.invFun (φ.symm (L.symm (ψ m)).1)) (j 0) :=
      (σ.contMDiffOn_invFun.contMDiffAt (σ.open_target.mem_nhds hσt)).comp (j 0) h₄
    exact h₅.prodMk_space (κ.symm.contDiff.contMDiff.contMDiffAt.comp (j 0) h₃)
  refine injective_mfderiv_of_eventually_leftInverse
    ((hjs 0 h0W).mdifferentiableAt (by simp)) (hls.mdifferentiableAt (by simp)) hlj ?_
  rw [mfderiv_id]
  exact fun _ _ hab => hab

end Novikov.SmoothCobordism.SphereSum
