module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Novikov.HomotopySphere.Framed.Cobordant.Orientation
public import Novikov.HomotopySphere.Framed.Cobordant.Embedding

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.Framed

open SmoothCobordism (closedModel IsSmoothOpenEmbedding)

variable {n k m : ℕ}

def splitDet (S : ((Fin n → ℝ) × (Fin k → ℝ)) ≃L[ℝ] (Fin m → ℝ))
    (D : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) (b : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) : ℝ :=
  LinearMap.det
    ((S.symm : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp (D.coprod b)).toLinearMap

variable {S : ((Fin n → ℝ) × (Fin k → ℝ)) ≃L[ℝ] (Fin m → ℝ)}
  {D : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)} {b : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)}

theorem splitDet_comp_left (T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    splitDet S (D.comp T) b = splitDet S D b * T.det := by
  have h : ((S.symm : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp
      ((D.comp T).coprod b)).toLinearMap =
      ((S.symm : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp (D.coprod b)).toLinearMap ∘ₗ
        T.toLinearMap.prodMap LinearMap.id := by
    refine LinearMap.ext fun p => ?_
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
      LinearMap.id_coe, id_eq]
  unfold splitDet
  rw [h, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

theorem splitDet_comp_right (B : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) :
    splitDet S D (b.comp B) = splitDet S D b * B.det := by
  have h : ((S.symm : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp
      (D.coprod (b.comp B))).toLinearMap =
      ((S.symm : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp (D.coprod b)).toLinearMap ∘ₗ
        LinearMap.id.prodMap B.toLinearMap := by
    refine LinearMap.ext fun p => ?_
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
      LinearMap.id_coe, id_eq]
  unfold splitDet
  rw [h, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

theorem splitDet_shear (A : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ)) :
    splitDet S D (b + D.comp A) = splitDet S D b := by
  set e : ((Fin n → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin k → ℝ)) :=
    (LinearMap.id.coprod A.toLinearMap).prod (LinearMap.snd ℝ (Fin n → ℝ) (Fin k → ℝ)) with he
  have h : ((S.symm : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp
      (D.coprod (b + D.comp A))).toLinearMap =
      ((S.symm : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp (D.coprod b)).toLinearMap ∘ₗ
        e := by
    refine LinearMap.ext fun p => ?_
    change S.symm (D p.1 + (b p.2 + D (A p.2))) = S.symm (D (p.1 + A p.2) + b p.2)
    rw [map_add D]
    congr 1
    abel
  have hdet : LinearMap.det e = 1 := by
    set c := (Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin k)) with hc
    have hm : LinearMap.toMatrix c c e =
        Matrix.fromBlocks 1 (LinearMap.toMatrix' A.toLinearMap) 0 1 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [hc, he, LinearMap.toMatrix_apply, Matrix.one_apply, Pi.single_apply]
    rw [← LinearMap.det_toMatrix c, hm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      Matrix.det_one, one_mul]
  unfold splitDet
  rw [h, LinearMap.det_comp, hdet, mul_one]

theorem splitDet_ne_zero_iff :
    splitDet S D b ≠ 0 ↔ ∀ v a, D v + b a = 0 → v = 0 ∧ a = 0 := by
  set f := ((S.symm : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp
    (D.coprod b)).toLinearMap with hf
  have hker : splitDet S D b ≠ 0 ↔ Injective f := by
    constructor
    · intro h
      exact ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
        (isUnit_iff_ne_zero.2 h))).1
    · intro h
      exact (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2
        ⟨h, LinearMap.injective_iff_surjective.1 h⟩)).ne_zero
  rw [hker]
  constructor
  · intro h v a hva
    have h0 : f (v, a) = f 0 := by
      rw [map_zero]
      change S.symm (D v + b a) = 0
      rw [hva, map_zero]
    exact Prod.mk.inj (h h0)
  · intro h
    refine (injective_iff_map_eq_zero f).2 fun p hp => ?_
    have h0 : D p.1 + b p.2 = 0 := S.symm.injective (hp.trans (map_zero S.symm).symm)
    obtain ⟨h1, h2⟩ := h p.1 p.2 h0
    exact Prod.ext h1 h2

theorem continuousOn_splitDet {X : Type*} [TopologicalSpace X]
    {D : X → (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)} {b : X → (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)} {s : Set X}
    (hD : ContinuousOn D s) (hb : ContinuousOn b s) :
    ContinuousOn (fun x => splitDet S (D x) (b x)) s := by
  have e : ∀ x, (D x).coprod (b x) =
      (D x).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin k → ℝ)) +
        (b x).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin k → ℝ)) := fun x => by
    refine ContinuousLinearMap.ext fun p => ?_
    simp only [ContinuousLinearMap.coprod_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have h1 : ContinuousOn (fun x => (D x).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin k → ℝ))) s := hD.clm_comp continuousOn_const
  have h2 : ContinuousOn (fun x => (b x).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin k → ℝ))) s := hb.clm_comp continuousOn_const
  have h : ContinuousOn (fun x => (S.symm : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp
      ((D x).coprod (b x))) s := by
    simp only [e]
    exact continuousOn_const.clm_comp (h1.add h2)
  exact (ContinuousLinearMap.continuous_det (𝕜 := ℝ)
    (E := (Fin n → ℝ) × (Fin k → ℝ))).comp_continuousOn h

section Charts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold (closedModel n) ∞ M]

def chartDeriv (j : M → Fin m → ℝ) (φ : OpenPartialHomeomorph M (Fin n → ℝ)) (x : M) :
    (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  fderiv ℝ (j ∘ φ.symm) (φ x)

variable {j : M → Fin m → ℝ} {φ ψ : OpenPartialHomeomorph M (Fin n → ℝ)}

omit [IsManifold (closedModel n) ∞ M] in
theorem contDiffOn_comp_chart_symm (hj : ContMDiff (closedModel n) 𝓘(ℝ, Fin m → ℝ) ∞ j)
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M) :
    ContDiffOn ℝ ∞ (j ∘ φ.symm) φ.target :=
  contMDiffOn_iff_contDiffOn.1 (hj.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ))

omit [IsManifold (closedModel n) ∞ M] in
theorem continuousOn_chartDeriv (hj : ContMDiff (closedModel n) 𝓘(ℝ, Fin m → ℝ) ∞ j)
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M) :
    ContinuousOn (chartDeriv j φ) φ.source :=
  ((contDiffOn_comp_chart_symm hj hφ).continuousOn_fderiv_of_isOpen φ.open_target
    (by simp)).comp φ.continuousOn fun _ hx => φ.map_source hx

omit [IsManifold (closedModel n) ∞ M] in
theorem contMDiffAt_chart_of_mem (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M) {x : M}
    (hx : x ∈ φ.source) : ContMDiffAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ φ x :=
  (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hx)

omit [IsManifold (closedModel n) ∞ M] in
theorem chartDeriv_comp_mfderiv (hj : ContMDiff (closedModel n) 𝓘(ℝ, Fin m → ℝ) ∞ j)
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M) {x : M} (hx : x ∈ φ.source)
    (v : TangentSpace (closedModel n) x) :
    chartDeriv j φ x (mfderiv (closedModel n) 𝓘(ℝ, Fin n → ℝ) φ x v) =
      mfderiv (closedModel n) 𝓘(ℝ, Fin m → ℝ) j x v := by
  have h1inf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : DifferentiableAt ℝ (j ∘ φ.symm) (φ x) :=
    ((contDiffOn_comp_chart_symm hj hφ).contDiffAt
      (φ.open_target.mem_nhds (φ.map_source hx))).differentiableAt h1inf
  have heq : j =ᶠ[𝓝 x] (j ∘ φ.symm) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    rw [comp_apply, comp_apply, φ.left_inv hy]
  have h := mfderiv_comp (I' := 𝓘(ℝ, Fin n → ℝ)) x hd.mdifferentiableAt
    ((contMDiffAt_chart_of_mem hφ hx).mdifferentiableAt h1inf)
  rw [heq.mfderiv_eq, h, mfderiv_eq_fderiv]
  rfl

omit [IsManifold (closedModel n) ∞ M] in
theorem surjective_mfderiv_chart (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M) {x : M}
    (hx : x ∈ φ.source) :
    Surjective (mfderiv (closedModel n) 𝓘(ℝ, Fin n → ℝ) φ x) := by
  have h1inf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ φ.symm (φ x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hx))
  have h : φ ∘ φ.symm =ᶠ[𝓝 (φ x)] id := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with y hy
    exact φ.right_inv hy
  have hg : MDifferentiableAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) φ (φ.symm (φ x)) := by
    rw [φ.left_inv hx]
    exact (contMDiffAt_chart_of_mem hφ hx).mdifferentiableAt h1inf
  have hc := mfderiv_comp (I' := closedModel n) (I'' := 𝓘(ℝ, Fin n → ℝ))
    (g := φ) (f := φ.symm) (φ x) hg (hs.mdifferentiableAt h1inf)
  rw [h.mfderiv_eq, mfderiv_id] at hc
  have key : Surjective (mfderiv (closedModel n) 𝓘(ℝ, Fin n → ℝ) φ (φ.symm (φ x))) := fun a =>
    ⟨mfderiv 𝓘(ℝ, Fin n → ℝ) (closedModel n) φ.symm (φ x) a, by
      have h2 := (DFunLike.congr_fun hc a).symm
      exact h2⟩
  rwa [φ.left_inv hx] at key

omit [IsManifold (closedModel n) ∞ M] in
theorem range_chartDeriv (hj : ContMDiff (closedModel n) 𝓘(ℝ, Fin m → ℝ) ∞ j)
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M) {x : M} (hx : x ∈ φ.source) :
    range (chartDeriv j φ x) = range (mfderiv (closedModel n) 𝓘(ℝ, Fin m → ℝ) j x) := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨v, rfl⟩ := surjective_mfderiv_chart hφ hx a
    exact ⟨v, (chartDeriv_comp_mfderiv hj hφ hx v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, chartDeriv_comp_mfderiv hj hφ hx v⟩

omit [IsManifold (closedModel n) ∞ M] in
theorem injective_chartDeriv (hj : ContMDiff (closedModel n) 𝓘(ℝ, Fin m → ℝ) ∞ j)
    (hji : ∀ x (v : TangentSpace (closedModel n) x),
      mfderiv (closedModel n) 𝓘(ℝ, Fin m → ℝ) j x v = 0 → v = 0)
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M) {x : M} (hx : x ∈ φ.source) :
    Injective (chartDeriv j φ x) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨v, rfl⟩ := surjective_mfderiv_chart hφ hx a
  rw [chartDeriv_comp_mfderiv hj hφ hx] at ha
  rw [hji x v ha, map_zero]
  rfl

omit [IsManifold (closedModel n) ∞ M] in
theorem chartDeriv_transition (hj : ContMDiff (closedModel n) 𝓘(ℝ, Fin m → ℝ) ∞ j)
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M) {x : M} (hx : x ∈ φ.source)
    (hx' : x ∈ ψ.source) :
    chartDeriv j φ x = (chartDeriv j ψ x).comp (fderiv ℝ (φ.symm.trans ψ) (φ x)) := by
  set τ := φ.symm.trans ψ with hτ
  have h1inf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hp : φ x ∈ τ.source := ⟨φ.map_source hx, by
    change φ.symm (φ x) ∈ ψ.source
    rwa [φ.left_inv hx]⟩
  have hτp : τ (φ x) = ψ x := congrArg ψ (φ.left_inv hx)
  have hτd : DifferentiableAt ℝ τ (φ x) := by
    have h : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ τ τ.source :=
      (contMDiffOn_of_mem_maximalAtlas hψ).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun u hu => hu.1) fun u hu => hu.2
    exact ((contMDiffOn_iff_contDiffOn.1 h).contDiffAt
      (τ.open_source.mem_nhds hp)).differentiableAt h1inf
  have heq : j ∘ φ.symm =ᶠ[𝓝 (φ x)] (j ∘ ψ.symm) ∘ τ := by
    filter_upwards [τ.open_source.mem_nhds hp] with u hu
    exact (congrArg j (ψ.left_inv (show φ.symm u ∈ ψ.source from hu.2))).symm
  have hf : DifferentiableAt ℝ (j ∘ ψ.symm) (τ (φ x)) := by
    rw [hτp]
    exact ((contDiffOn_comp_chart_symm hj hψ).contDiffAt
      (ψ.open_target.mem_nhds (ψ.map_source hx'))).differentiableAt h1inf
  unfold chartDeriv
  rw [heq.fderiv_eq, fderiv_comp (φ x) hf hτd, hτp]

end Charts

theorem isLocalDiffeomorph_of_isOpenEmbedding {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] [IsManifold (closedModel n) ∞ X] (hm : n + k = m)
    {f : X × (Fin k → ℝ) → Fin m → ℝ} (he : IsOpenEmbedding f)
    (hf : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin m → ℝ) ∞ f)
    (hd : ∀ (x : X) (v : Fin k → ℝ), ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ X,
      x ∈ φ.source ∧ Injective (fderiv ℝ
        (fun q : (Fin n → ℝ) × (Fin k → ℝ) => f (φ.symm q.1, q.2)) (φ x, v)))
    [Nonempty X] :
    IsLocalDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin m → ℝ) ∞ f := by
  set e := he.toOpenPartialHomeomorph f with hedef
  have hesource : e.source = univ := IsOpenEmbedding.toOpenPartialHomeomorph_source f he
  have hetarget : e.target = range f := IsOpenEmbedding.toOpenPartialHomeomorph_target f he
  have hleft : ∀ p, e.symm (f p) = p := fun p => he.toOpenPartialHomeomorph_left_inv f
  have hinv : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) ∞ e.symm
      (range f) := by
    rintro _ ⟨⟨x, v⟩, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    obtain ⟨φ, hφ, hx, hinj⟩ := hd x v
    set g : (Fin n → ℝ) × (Fin k → ℝ) → Fin m → ℝ := fun q => f (φ.symm q.1, q.2) with hg
    set q₀ := (φ x, v) with hq₀
    have hq₀t : q₀ ∈ φ.target ×ˢ (univ : Set (Fin k → ℝ)) := ⟨φ.map_source hx, mem_univ _⟩
    have hgc : ContDiffOn ℝ ∞ g (φ.target ×ˢ univ) := by
      have h1 : ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × (Fin k → ℝ))
          ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) ∞
          (fun q : (Fin n → ℝ) × (Fin k → ℝ) => (φ.symm q.1, q.2)) (φ.target ×ˢ univ) := by
        refine ContMDiffOn.prodMk ?_ contDiff_snd.contMDiff.contMDiffOn
        exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
          contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1
      exact contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn h1)
    have hgat : ContDiffAt ℝ ∞ g q₀ :=
      hgc.contDiffAt ((φ.open_target.prod isOpen_univ).mem_nhds hq₀t)
    have hfin : finrank ℝ ((Fin n → ℝ) × (Fin k → ℝ)) = finrank ℝ (Fin m → ℝ) := by
      rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun, hm]
    set D := fderiv ℝ g q₀ with hD
    let l := LinearEquiv.ofBijective D.toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩
    set L := l.toContinuousLinearEquiv with hL
    have h1inf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hgd : HasFDerivAt g (L : (Fin n → ℝ) × (Fin k → ℝ) →L[ℝ] Fin m → ℝ) q₀ :=
      (hgat.differentiableAt h1inf).hasFDerivAt
    set h := hgat.localInverse hgd h1inf with hh
    have hhc : ContDiffAt ℝ ∞ h (g q₀) := hgat.to_localInverse hgd h1inf
    have hstrict := hgat.hasStrictFDerivAt' hgd h1inf
    have hright : ∀ᶠ y in 𝓝 (g q₀), g (h y) = y := hstrict.eventually_right_inverse
    have hhq : h (g q₀) = q₀ := hstrict.localInverse_apply_image
    have hgq : g q₀ = f (x, v) := by
      change f (φ.symm (φ x), v) = f (x, v)
      rw [φ.left_inv hx]
    have heq : e.symm =ᶠ[𝓝 (g q₀)] fun y => (φ.symm (h y).1, (h y).2) := by
      filter_upwards [hright] with y hy
      conv_lhs => rw [← hy]
      exact hleft _
    rw [← hgq]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
    have h2 : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (fun y => (h y).1) (g q₀) :=
      (contDiffAt_fst.comp (g q₀) hhc).contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞ (fun y => (h y).2) (g q₀) :=
      (contDiffAt_snd.comp (g q₀) hhc).contMDiffAt
    refine ContMDiffAt.prodMk ?_ h3
    have h4 : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ φ.symm ((h (g q₀)).1) := by
      rw [hhq]
      exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hx))
    exact h4.comp (g q₀) h2
  intro p
  refine PartialDiffeomorph.isLocalDiffeomorphAt
    (I := (closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) (J := 𝓘(ℝ, Fin m → ℝ)) (M := X × (Fin k → ℝ))
    (N := Fin m → ℝ) (n := ∞)
    (φ := { toPartialEquiv := e.toPartialEquiv
            open_source := e.open_source
            open_target := e.open_target
            contMDiffOn_toFun := hf.contMDiffOn
            contMDiffOn_invFun := by
              change ContMDiffOn _ _ _ e.symm e.target
              rw [hetarget]
              exact hinv })
    (x := p) (by
      change p ∈ e.source
      rw [hesource]
      exact mem_univ _)

theorem exists_radius_of_nhds {M E : Type*} [TopologicalSpace M] [CompactSpace M]
    [PseudoMetricSpace E] {U : Set (M × E)} {c : E} (hU : IsOpen U) (h : ∀ x, (x, c) ∈ U) :
    ∃ r > (0 : ℝ), ∀ x, ∀ v ∈ ball c r, (x, v) ∈ U := by
  have h1 : (univ : Set M) ×ˢ ({c} : Set E) ⊆ U := by
    rintro ⟨x, v⟩ ⟨-, rfl⟩
    exact h x
  obtain ⟨u, v, -, hv, hu, hcv, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU h1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hv c (hcv rfl)
  exact ⟨r, hr, fun x w hw => huv ⟨hu (mem_univ x), hball hw⟩⟩

theorem exists_smooth_tube {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M]
    (S : ((Fin n → ℝ) × (Fin k → ℝ)) ≃L[ℝ] (Fin m → ℝ)) {j : M → Fin m → ℝ}
    (hj : ContMDiff (closedModel n) 𝓘(ℝ, Fin m → ℝ) ∞ j) (hji : Injective j)
    (hjd : ∀ x (v : TangentSpace (closedModel n) x),
      mfderiv (closedModel n) 𝓘(ℝ, Fin m → ℝ) j x v = 0 → v = 0)
    (hjc : ∀ x, j x ∈ cubeInterior m) {b : M → (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)} (hb : Continuous b)
    (hbn : ∀ x (v : TangentSpace (closedModel n) x) a,
      (show Fin m → ℝ from mfderiv (closedModel n) 𝓘(ℝ, Fin m → ℝ) j x v) + b x a = 0 →
        a = 0) :
    ∃ (b' : M → (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) (ρ : ℝ),
      ContMDiff (closedModel n) 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) ∞ b' ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ x, ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M, x ∈ φ.source → ∀ t ∈ Icc (0 : ℝ) 1,
        splitDet S (chartDeriv j φ x) (b x + t • (b' x - b x)) ≠ 0) ∧
      IsOpenEmbedding (fun p : M × (Fin k → ℝ) => j p.1 + b' p.1 (cubeBox k 0 ρ p.2)) ∧
      (∀ p : M × (Fin k → ℝ), j p.1 + b' p.1 (cubeBox k 0 ρ p.2) ∈ cubeInterior m) ∧
      ∀ (x : M) (v : Fin k → ℝ), ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M,
        x ∈ φ.source →
          (∀ᶠ y in 𝓝 x, y ∈ φ.source) →
          Injective (fderiv ℝ (fun q : (Fin n → ℝ) × (Fin k → ℝ) =>
            j (φ.symm q.1) + b' (φ.symm q.1) (cubeBox k 0 ρ q.2)) (φ x, v)) := by
  have h1inf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hmax : ∀ x : M, chartAt (Fin n → ℝ) x ∈ IsManifold.maximalAtlas (closedModel n) ∞ M :=
    fun x => IsManifold.chart_mem_maximalAtlas x
  have hinjD : ∀ x, ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M, x ∈ φ.source →
      splitDet S (chartDeriv j φ x) (b x) ≠ 0 := by
    intro x φ hφ hx
    refine splitDet_ne_zero_iff.2 fun v a hva => ?_
    obtain ⟨w, rfl⟩ := surjective_mfderiv_chart hφ hx v
    rw [chartDeriv_comp_mfderiv hj hφ hx] at hva
    have ha := hbn x w a hva
    refine ⟨?_, ha⟩
    rw [ha, map_zero] at hva
    have h0 : mfderiv (closedModel n) 𝓘(ℝ, Fin m → ℝ) j x w = 0 :=
      (add_zero (M := Fin m → ℝ) _).symm.trans hva
    rw [hjd x w h0, map_zero]
    rfl
  set U : Set (M × ((Fin k → ℝ) →L[ℝ] (Fin m → ℝ))) :=
    {p | splitDet S (chartDeriv j (chartAt (Fin n → ℝ) p.1) p.1) (b p.1 + p.2) ≠ 0} with hU
  have hiff : ∀ x, ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M, x ∈ φ.source →
      ∀ c : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ), splitDet S (chartDeriv j φ x) c ≠ 0 ↔
        splitDet S (chartDeriv j (chartAt (Fin n → ℝ) x) x) c ≠ 0 := by
    intro x φ hφ hx c
    have hx₀ := mem_chart_source (Fin n → ℝ) x
    rw [chartDeriv_transition hj hφ (hmax x) hx hx₀, splitDet_comp_left]
    have hne : (fderiv ℝ (φ.symm.trans (chartAt (Fin n → ℝ) x)) (φ x)).det ≠ 0 := by
      intro h0
      have h1 : Injective (chartDeriv j φ x) := injective_chartDeriv hj hjd hφ hx
      rw [chartDeriv_transition hj hφ (hmax x) hx hx₀] at h1
      have h2 : Injective (fderiv ℝ (φ.symm.trans (chartAt (Fin n → ℝ) x)) (φ x)) :=
        Injective.of_comp (f := chartDeriv j (chartAt (Fin n → ℝ) x) x) h1
      have h3 := (LinearMap.isUnit_iff_isUnit_det _).1 ((Module.End.isUnit_iff
        (fderiv ℝ (φ.symm.trans (chartAt (Fin n → ℝ) x)) (φ x)).toLinearMap).2
          ⟨h2, LinearMap.injective_iff_surjective.1
            (show Injective (fderiv ℝ (φ.symm.trans (chartAt (Fin n → ℝ) x)) (φ x)).toLinearMap
              from h2)⟩)
      exact h3.ne_zero h0
    exact ⟨fun h => left_ne_zero_of_mul h, fun h => mul_ne_zero h hne⟩
  have hUo : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    set φ := chartAt (Fin n → ℝ) p.1 with hφ
    have hx : p.1 ∈ φ.source := mem_chart_source _ p.1
    have hc : ContinuousOn (fun q : M × ((Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) =>
        splitDet S (chartDeriv j φ q.1) (b q.1 + q.2)) (φ.source ×ˢ univ) := by
      refine continuousOn_splitDet ((continuousOn_chartDeriv hj (hmax p.1)).comp
        continuousOn_fst fun q hq => hq.1) ?_
      exact ((hb.comp continuous_fst).add continuous_snd).continuousOn
    have hn : φ.source ×ˢ univ ∈ 𝓝 p :=
      (φ.open_source.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩
    filter_upwards [hn, (hc.continuousAt hn).eventually_ne hp] with q hq hne
    exact (hiff q.1 φ (hmax p.1) hq.1 _).1 hne
  obtain ⟨ε, hε, hεU⟩ := exists_radius_of_nhds (c := (0 : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ))) hUo
    fun x => by
      change splitDet S _ (b x + 0) ≠ 0
      rw [add_zero]
      exact hinjD x _ (hmax x) (mem_chart_source _ x)
  obtain ⟨b', hb', -⟩ := hb.exists_contMDiff_approx (closedModel n) (⊤ : ℕ∞)
    (ε := fun _ => ε) continuous_const fun _ => hε
  have hb's : ContMDiff (closedModel n) 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) ∞ b' := b'.contMDiff
  have hline : ∀ x, ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M, x ∈ φ.source →
      ∀ t ∈ Icc (0 : ℝ) 1, splitDet S (chartDeriv j φ x) (b x + t • (b' x - b x)) ≠ 0 := by
    intro x φ hφ hx t ht
    refine (hiff x φ hφ hx _).2 (hεU x (t • (b' x - b x)) ?_)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
    exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg ht.2) (hb' x)
  have hb'n : ∀ x, ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M, x ∈ φ.source →
      splitDet S (chartDeriv j φ x) (b' x) ≠ 0 := by
    intro x φ hφ hx
    have h := hline x φ hφ hx 1 (right_mem_Icc.2 zero_le_one)
    rwa [one_smul, add_sub_cancel] at h
  set Φ : M × (Fin k → ℝ) → Fin m → ℝ := fun p => j p.1 + b' p.1 p.2 with hΦ
  have hΦs : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin m → ℝ) ∞ Φ := by
    have h1 : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin m → ℝ) ∞
        fun p : M × (Fin k → ℝ) => j p.1 := hj.comp contMDiff_fst
    have h2 : ContMDiff ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin m → ℝ) ∞
        fun p : M × (Fin k → ℝ) => b' p.1 p.2 :=
      (hb's.comp contMDiff_fst).clm_apply contMDiff_snd
    exact fun p => (h1 p).add (h2 p)
  have hfin : finrank ℝ ((Fin n → ℝ) × (Fin k → ℝ)) = finrank ℝ (Fin m → ℝ) := by
    rw [← S.toLinearEquiv.finrank_eq]
  have hchart : ∀ x₀ : M, ∃ N ∈ 𝓝 ((x₀, 0) : M × (Fin k → ℝ)), N.InjOn Φ := by
    intro x₀
    set φ := chartAt (Fin n → ℝ) x₀ with hφ
    have hx : x₀ ∈ φ.source := mem_chart_source _ x₀
    set g : (Fin n → ℝ) × (Fin k → ℝ) → Fin m → ℝ := fun q => Φ (φ.symm q.1, q.2) with hg
    have hgc : ContDiffOn ℝ ∞ g (φ.target ×ˢ univ) := by
      have h1 : ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × (Fin k → ℝ))
          ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) ∞
          (fun q : (Fin n → ℝ) × (Fin k → ℝ) => (φ.symm q.1, q.2)) (φ.target ×ˢ univ) := by
        refine ContMDiffOn.prodMk ?_ contDiff_snd.contMDiff.contMDiffOn
        exact (contMDiffOn_symm_of_mem_maximalAtlas (hmax x₀)).comp
          contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1
      exact contMDiffOn_iff_contDiffOn.1 (hΦs.comp_contMDiffOn h1)
    have hgat : ContDiffAt ℝ ∞ g (φ x₀, 0) :=
      hgc.contDiffAt ((φ.open_target.prod isOpen_univ).mem_nhds ⟨φ.map_source hx, mem_univ _⟩)
    have hderiv : fderiv ℝ g (φ x₀, 0) = (chartDeriv j φ x₀).coprod (b' x₀) := by
      have h1 : HasFDerivAt (fun q : (Fin n → ℝ) × (Fin k → ℝ) => j (φ.symm q.1))
          ((chartDeriv j φ x₀).comp (ContinuousLinearMap.fst ℝ _ _)) (φ x₀, 0) := by
        have h := (((contDiffOn_comp_chart_symm hj (hmax x₀)).contDiffAt
          (φ.open_target.mem_nhds (φ.map_source hx))).differentiableAt h1inf).hasFDerivAt
        exact h.comp (f := Prod.fst) (φ x₀, (0 : Fin k → ℝ)) hasFDerivAt_fst
      have h2 : DifferentiableAt ℝ (b' ∘ φ.symm) (φ x₀) := by
        have h : ContDiffOn ℝ ∞ (b' ∘ φ.symm) φ.target := contMDiffOn_iff_contDiffOn.1
          (hb's.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (hmax x₀)))
        exact (h.contDiffAt (φ.open_target.mem_nhds (φ.map_source hx))).differentiableAt h1inf
      have h3 := (h2.hasFDerivAt.comp (f := Prod.fst) (φ x₀, (0 : Fin k → ℝ)) hasFDerivAt_fst).clm_apply
        (hasFDerivAt_snd (p := (φ x₀, (0 : Fin k → ℝ))) (𝕜 := ℝ))
      refine (h1.add h3).fderiv.trans (ContinuousLinearMap.ext fun q => ?_)
      change chartDeriv j φ x₀ q.1 + (b' (φ.symm (φ x₀)) q.2 + _) =
        chartDeriv j φ x₀ q.1 + b' x₀ q.2
      rw [φ.left_inv hx]
      change chartDeriv j φ x₀ q.1 + (b' x₀ q.2 +
        (fderiv ℝ (b' ∘ φ.symm) (φ x₀) q.1) 0) = _
      rw [map_zero, add_zero]
    have hinj : Injective (fderiv ℝ g (φ x₀, 0)) := by
      rw [hderiv]
      refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
      obtain ⟨h1, h2⟩ := splitDet_ne_zero_iff.1 (hb'n x₀ φ (hmax x₀) hx) q.1 q.2 hq
      exact Prod.ext h1 h2
    let l := LinearEquiv.ofBijective (fderiv ℝ g (φ x₀, 0)).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩
    have hgd : HasStrictFDerivAt g
        (l.toContinuousLinearEquiv : (Fin n → ℝ) × (Fin k → ℝ) →L[ℝ] Fin m → ℝ) (φ x₀, 0) :=
      hgat.hasStrictFDerivAt' (hgat.differentiableAt h1inf).hasFDerivAt h1inf
    have hleft : ∀ᶠ q in 𝓝 ((φ x₀, 0) : (Fin n → ℝ) × (Fin k → ℝ)),
        hgd.localInverse g l.toContinuousLinearEquiv _ (g q) = q := hgd.eventually_left_inverse
    have hmap : ContinuousAt (fun p : M × (Fin k → ℝ) => (φ p.1, p.2)) (x₀, 0) :=
      ((φ.continuousAt hx).comp continuousAt_fst).prodMk continuousAt_snd
    refine ⟨{p | p.1 ∈ φ.source ∧
      hgd.localInverse g l.toContinuousLinearEquiv _ (g (φ p.1, p.2)) = (φ p.1, p.2)},
      ?_, fun p hp q hq hpq => ?_⟩
    · exact inter_mem (continuousAt_fst.preimage_mem_nhds (φ.open_source.mem_nhds hx))
        (hmap.eventually hleft)
    · have h1 : g (φ p.1, p.2) = g (φ q.1, q.2) := by
        change Φ (φ.symm (φ p.1), p.2) = Φ (φ.symm (φ q.1), q.2)
        rw [φ.left_inv hp.1, φ.left_inv hq.1]
        exact hpq
      have h2 := hp.2
      rw [h1, hq.2] at h2
      obtain ⟨h3, h4⟩ := Prod.mk.inj h2
      exact Prod.ext (φ.injOn hp.1 hq.1 h3.symm) h4.symm
  have hΦc : Continuous Φ := hΦs.continuous
  have hinj0 : InjOn Φ (range fun x : M => (x, (0 : Fin k → ℝ))) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    have h' : j x + b' x 0 = j y + b' y 0 := h
    rw [map_zero, map_zero, add_zero, add_zero] at h'
    rw [hji h']
  obtain ⟨t, ht, hinjt⟩ := hinj0.exists_mem_nhdsSet
    (isCompact_range (continuous_id.prodMk continuous_const))
    (fun _ _ => hΦc.continuousAt) (by
      rintro _ ⟨x, rfl⟩
      exact hchart x)
  obtain ⟨r₁, hr₁, h₁⟩ := exists_radius_of_nhds (c := (0 : Fin k → ℝ)) isOpen_interior
    fun x => subset_interior_iff_mem_nhdsSet.2 ht (mem_range_self x)
  obtain ⟨r₂, hr₂, h₂⟩ := exists_radius_of_nhds (c := (0 : Fin k → ℝ))
    (U := Φ ⁻¹' cubeInterior m) (isOpen_cubeInterior.preimage hΦc) fun x => by
      change j x + b' x 0 ∈ cubeInterior m
      rw [map_zero, add_zero]
      exact hjc x
  set Wset : Set (M × (Fin k → ℝ)) := {p | splitDet S
    (chartDeriv j (chartAt (Fin n → ℝ) p.1) p.1) (b' p.1) ≠ 0} with hW
  set R : Set (M × (Fin k → ℝ)) := {p | ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M,
    p.1 ∈ φ.source → Injective (fderiv ℝ (fun q : (Fin n → ℝ) × (Fin k → ℝ) =>
      Φ (φ.symm q.1, q.2)) (φ p.1, p.2))} with hR
  have hRn : ∀ x₀ : M, R ∈ 𝓝 ((x₀, 0) : M × (Fin k → ℝ)) := by
    intro x₀
    set ψ := chartAt (Fin n → ℝ) x₀ with hψ
    have hx : x₀ ∈ ψ.source := mem_chart_source _ x₀
    set g : (Fin n → ℝ) × (Fin k → ℝ) → Fin m → ℝ := fun q => Φ (ψ.symm q.1, q.2) with hg
    have hgc : ContDiffOn ℝ ∞ g (ψ.target ×ˢ univ) := by
      have h1 : ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × (Fin k → ℝ))
          ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) ∞
          (fun q : (Fin n → ℝ) × (Fin k → ℝ) => (ψ.symm q.1, q.2)) (ψ.target ×ˢ univ) := by
        refine ContMDiffOn.prodMk ?_ contDiff_snd.contMDiff.contMDiffOn
        exact (contMDiffOn_symm_of_mem_maximalAtlas (hmax x₀)).comp
          contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1
      exact contMDiffOn_iff_contDiffOn.1 (hΦs.comp_contMDiffOn h1)
    have hdc : ContinuousOn (fderiv ℝ g) (ψ.target ×ˢ univ) :=
      hgc.continuousOn_fderiv_of_isOpen (ψ.open_target.prod isOpen_univ) (by simp)
    have hat : (ψ x₀, (0 : Fin k → ℝ)) ∈ ψ.target ×ˢ (univ : Set (Fin k → ℝ)) :=
      ⟨ψ.map_source hx, mem_univ _⟩
    have hinj : Injective (fderiv ℝ g (ψ x₀, 0)) := by
      have h1 : HasFDerivAt (fun q : (Fin n → ℝ) × (Fin k → ℝ) => j (ψ.symm q.1))
          ((chartDeriv j ψ x₀).comp (ContinuousLinearMap.fst ℝ _ _)) (ψ x₀, 0) := by
        have h := (((contDiffOn_comp_chart_symm hj (hmax x₀)).contDiffAt
          (ψ.open_target.mem_nhds (ψ.map_source hx))).differentiableAt h1inf).hasFDerivAt
        exact h.comp (f := Prod.fst) (ψ x₀, (0 : Fin k → ℝ)) hasFDerivAt_fst
      have h2 : DifferentiableAt ℝ (b' ∘ ψ.symm) (ψ x₀) := by
        have h : ContDiffOn ℝ ∞ (b' ∘ ψ.symm) ψ.target := contMDiffOn_iff_contDiffOn.1
          (hb's.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (hmax x₀)))
        exact (h.contDiffAt (ψ.open_target.mem_nhds (ψ.map_source hx))).differentiableAt h1inf
      have h3 := (h2.hasFDerivAt.comp (f := Prod.fst) (ψ x₀, (0 : Fin k → ℝ)) hasFDerivAt_fst).clm_apply
        (hasFDerivAt_snd (p := (ψ x₀, (0 : Fin k → ℝ))) (𝕜 := ℝ))
      have hderiv : fderiv ℝ g (ψ x₀, 0) = (chartDeriv j ψ x₀).coprod (b' x₀) := by
        refine (h1.add h3).fderiv.trans (ContinuousLinearMap.ext fun q => ?_)
        change chartDeriv j ψ x₀ q.1 + (b' (ψ.symm (ψ x₀)) q.2 +
          (fderiv ℝ (b' ∘ ψ.symm) (ψ x₀) q.1) 0) = chartDeriv j ψ x₀ q.1 + b' x₀ q.2
        rw [ψ.left_inv hx, map_zero, add_zero]
      rw [hderiv]
      refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
      obtain ⟨e1, e2⟩ := splitDet_ne_zero_iff.1 (hb'n x₀ ψ (hmax x₀) hx) q.1 q.2 hq
      exact Prod.ext e1 e2
    have hev : ∀ᶠ q in 𝓝 ((ψ x₀, 0) : (Fin n → ℝ) × (Fin k → ℝ)),
        Injective (fderiv ℝ g q) := by
      have hc : ContinuousAt (fderiv ℝ g) (ψ x₀, 0) :=
        hdc.continuousAt ((ψ.open_target.prod isOpen_univ).mem_nhds hat)
      have ho : IsOpen {T : (Fin n → ℝ) × (Fin k → ℝ) →L[ℝ] Fin m → ℝ | Injective T} :=
        ContinuousLinearMap.isOpen_injective
      exact hc.preimage_mem_nhds (ho.mem_nhds hinj)
    have hmap : ContinuousAt (fun p : M × (Fin k → ℝ) => (ψ p.1, p.2)) (x₀, 0) :=
      ((ψ.continuousAt hx).comp continuousAt_fst).prodMk continuousAt_snd
    filter_upwards [hmap.eventually hev,
      continuousAt_fst.preimage_mem_nhds (ψ.open_source.mem_nhds hx)] with p hp hps
    intro φ hφ hpφ
    set τ := φ.symm.trans ψ with hτ
    have hz : φ p.1 ∈ τ.source := ⟨φ.map_source hpφ, by
      change φ.symm (φ p.1) ∈ ψ.source
      rw [φ.left_inv hpφ]
      exact hps⟩
    have hτp : τ (φ p.1) = ψ p.1 := congrArg ψ (φ.left_inv hpφ)
    have hτs : ContDiffOn ℝ ∞ τ τ.source := by
      refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas (hmax x₀)).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun u hu => hu.1) fun u hu => hu.2)
    have hτs' : ContDiffOn ℝ ∞ τ.symm τ.target := by
      refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hφ).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (hmax x₀)).mono fun u hu => hu.1) fun u hu => hu.2)
    have hτd : DifferentiableAt ℝ τ (φ p.1) :=
      (hτs.contDiffAt (τ.open_source.mem_nhds hz)).differentiableAt h1inf
    have hτd' : DifferentiableAt ℝ τ.symm (τ (φ p.1)) :=
      (hτs'.contDiffAt (τ.open_target.mem_nhds (τ.map_source hz))).differentiableAt h1inf
    have hinvτ : Injective (fderiv ℝ τ (φ p.1)) := by
      have h1 : τ.symm ∘ τ =ᶠ[𝓝 (φ p.1)] id := by
        filter_upwards [τ.open_source.mem_nhds hz] with u hu
        exact τ.left_inv hu
      have h2 := fderiv_comp (φ p.1) hτd' hτd
      rw [h1.fderiv_eq, fderiv_id] at h2
      intro a c hac
      have h3 := DFunLike.congr_fun h2 a
      have h4 := DFunLike.congr_fun h2 c
      change a = fderiv ℝ τ.symm (τ (φ p.1)) (fderiv ℝ τ (φ p.1) a) at h3
      change c = fderiv ℝ τ.symm (τ (φ p.1)) (fderiv ℝ τ (φ p.1) c) at h4
      rw [h3, h4, hac]
    have heq : (fun q : (Fin n → ℝ) × (Fin k → ℝ) => Φ (φ.symm q.1, q.2))
        =ᶠ[𝓝 (φ p.1, p.2)] g ∘ Prod.map τ id := by
      filter_upwards [continuousAt_fst.preimage_mem_nhds (τ.open_source.mem_nhds hz)] with q hq
      exact (congrArg (fun w => Φ (w, q.2)) (ψ.left_inv (show φ.symm q.1 ∈ ψ.source from
        hq.2))).symm
    have hgd : DifferentiableAt ℝ g (Prod.map τ id (φ p.1, p.2)) := by
      change DifferentiableAt ℝ g (τ (φ p.1), p.2)
      rw [hτp]
      exact (hgc.contDiffAt ((ψ.open_target.prod isOpen_univ).mem_nhds
        ⟨ψ.map_source hps, mem_univ _⟩)).differentiableAt h1inf
    have hpm : HasFDerivAt (Prod.map τ (id : (Fin k → ℝ) → (Fin k → ℝ)))
        ((fderiv ℝ τ (φ p.1)).prodMap (ContinuousLinearMap.id ℝ (Fin k → ℝ))) (φ p.1, p.2) :=
      HasFDerivAt.prodMap (φ p.1, p.2) hτd.hasFDerivAt (hasFDerivAt_id p.2)
    have h5 := (hgd.hasFDerivAt.comp (φ p.1, p.2) hpm).congr_of_eventuallyEq heq
    rw [h5.fderiv]
    have h6 : Injective (fderiv ℝ g (Prod.map τ id (φ p.1, p.2))) := by
      change Injective (fderiv ℝ g (τ (φ p.1), p.2))
      rw [hτp]
      exact hp
    exact h6.comp (hinvτ.prodMap injective_id)
  obtain ⟨r₃, hr₃, h₃⟩ := exists_radius_of_nhds (c := (0 : Fin k → ℝ)) isOpen_interior
    fun x => mem_interior_iff_mem_nhds.2 (hRn x)
  set ρ : ℝ := min (min r₁ r₂) (min r₃ (1 / 2)) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ (by norm_num))
  have hρ1 : ρ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ r₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hρh : ρ < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hbox : ∀ v : Fin k → ℝ, cubeBox k 0 ρ v ∈ ball (0 : Fin k → ℝ) ρ := fun v =>
    cubeBox_mem_ball _ hρ v
  have hmemt : ∀ (p : M × (Fin k → ℝ)), (p.1, cubeBox k 0 ρ p.2) ∈ interior t := fun p =>
    h₁ p.1 _ (ball_subset_ball hρ1 (hbox _))
  have hmemR : ∀ (p : M × (Fin k → ℝ)), (p.1, cubeBox k 0 ρ p.2) ∈ R := fun p =>
    interior_subset (h₃ p.1 _ (ball_subset_ball hρ3 (hbox _)))
  have hboxc : Continuous (cubeBox k 0 ρ) := (contDiff_cubeBox _ _).continuous
  set Ψ : M × (Fin k → ℝ) → Fin m → ℝ := fun p => Φ (p.1, cubeBox k 0 ρ p.2) with hΨ
  have hΨc : Continuous Ψ := hΦc.comp (continuous_fst.prodMk (hboxc.comp continuous_snd))
  have hΨinj : Injective Ψ := by
    intro p q h
    have h' := hinjt (interior_subset (hmemt p)) (interior_subset (hmemt q)) h
    obtain ⟨e1, e2⟩ := Prod.mk.inj h'
    exact Prod.ext e1 ((isOpenEmbedding_cubeBox (0 : Fin k → ℝ) hρ).injective e2)
  have hderivΨ : ∀ (x : M) (v : Fin k → ℝ), ∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M,
      x ∈ φ.source → Injective (fderiv ℝ (fun q : (Fin n → ℝ) × (Fin k → ℝ) =>
        Ψ (φ.symm q.1, q.2)) (φ x, v)) ∧
      ContDiffAt ℝ ∞ (fun q : (Fin n → ℝ) × (Fin k → ℝ) => Ψ (φ.symm q.1, q.2)) (φ x, v) := by
    intro x v φ hφ hx
    set g : (Fin n → ℝ) × (Fin k → ℝ) → Fin m → ℝ := fun q => Φ (φ.symm q.1, q.2) with hg
    have hgc : ContDiffOn ℝ ∞ g (φ.target ×ˢ univ) := by
      have h1 : ContMDiffOn 𝓘(ℝ, (Fin n → ℝ) × (Fin k → ℝ))
          ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) ∞
          (fun q : (Fin n → ℝ) × (Fin k → ℝ) => (φ.symm q.1, q.2)) (φ.target ×ˢ univ) := by
        refine ContMDiffOn.prodMk ?_ contDiff_snd.contMDiff.contMDiffOn
        exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
          contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1
      exact contMDiffOn_iff_contDiffOn.1 (hΦs.comp_contMDiffOn h1)
    have hat : ContDiffAt ℝ ∞ g (φ x, cubeBox k 0 ρ v) :=
      hgc.contDiffAt ((φ.open_target.prod isOpen_univ).mem_nhds ⟨φ.map_source hx, mem_univ _⟩)
    have hpm : HasFDerivAt (Prod.map (id : (Fin n → ℝ) → (Fin n → ℝ)) (cubeBox k 0 ρ))
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prodMap (cubeBoxDeriv ρ v)) (φ x, v) :=
      HasFDerivAt.prodMap (φ x, v) (hasFDerivAt_id (φ x)) (hasFDerivAt_cubeBox _ _ _)
    have h5 := (hat.differentiableAt h1inf).hasFDerivAt.comp
      (f := Prod.map (id : (Fin n → ℝ) → (Fin n → ℝ)) (cubeBox k 0 ρ)) (φ x, v) hpm
    have hbinj : Injective (cubeBoxDeriv ρ v) := by
      have h := (det_cubeBoxDeriv_pos hρ v).ne'
      exact ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
        (isUnit_iff_ne_zero.2 h))).1
    refine ⟨?_, ContDiffAt.comp (g := g) (f := fun q : (Fin n → ℝ) × (Fin k → ℝ) =>
      (q.1, cubeBox k 0 ρ q.2)) (φ x, v) hat (contDiffAt_fst.prodMk
      (ContDiffAt.comp (f := Prod.snd) (g := cubeBox k 0 ρ) (φ x, v)
        (contDiff_cubeBox _ _).contDiffAt contDiffAt_snd))⟩
    change Injective (fderiv ℝ (g ∘ Prod.map id (cubeBox k 0 ρ)) (φ x, v))
    rw [h5.fderiv]
    have h6 := hmemR (x, v) φ hφ hx
    exact h6.comp (injective_id.prodMap hbinj)
  have hΨo : IsOpenMap Ψ := by
    refine isOpenMap_iff_nhds_le.2 fun p => ?_
    obtain ⟨x, v⟩ := p
    set φ := chartAt (Fin n → ℝ) x with hφ
    have hx : x ∈ φ.source := mem_chart_source _ x
    set g : (Fin n → ℝ) × (Fin k → ℝ) → Fin m → ℝ := fun q => Ψ (φ.symm q.1, q.2) with hg
    obtain ⟨hinj, hcd⟩ := hderivΨ x v φ (hmax x) hx
    let l := LinearEquiv.ofBijective (fderiv ℝ g (φ x, v)).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩
    have hgd : HasStrictFDerivAt g
        (l.toContinuousLinearEquiv : (Fin n → ℝ) × (Fin k → ℝ) →L[ℝ] Fin m → ℝ) (φ x, v) :=
      hcd.hasStrictFDerivAt' (hcd.differentiableAt h1inf).hasFDerivAt h1inf
    have h1 := hgd.map_nhds_eq_of_equiv
    have h2 : g (φ x, v) = Ψ (x, v) := by
      change Ψ (φ.symm (φ x), v) = Ψ (x, v)
      rw [φ.left_inv hx]
    rw [h2] at h1
    rw [← h1]
    have h3 : Tendsto (fun q : (Fin n → ℝ) × (Fin k → ℝ) => (φ.symm q.1, q.2)) (𝓝 (φ x, v))
        (𝓝 (x, v)) := by
      have h4 : ContinuousAt (fun q : (Fin n → ℝ) × (Fin k → ℝ) => (φ.symm q.1, q.2))
          (φ x, v) :=
        (ContinuousAt.comp (f := Prod.fst) (g := φ.symm) (x := (φ x, v))
          (φ.continuousAt_symm (φ.map_source hx)) continuousAt_fst).prodMk continuousAt_snd
      have h5 := h4.tendsto
      rwa [φ.left_inv hx] at h5
    change map (Ψ ∘ fun q : (Fin n → ℝ) × (Fin k → ℝ) => (φ.symm q.1, q.2)) (𝓝 (φ x, v)) ≤ _
    rw [← map_map]
    exact map_mono h3
  refine ⟨b', ρ, hb's, hρ, hρh, hline,
    IsOpenEmbedding.of_continuous_injective_isOpenMap hΨc hΨinj hΨo, fun p => ?_,
    fun x v φ hφ hx _ => (hderivΨ x v φ hφ hx).1⟩
  exact h₂ p.1 _ (ball_subset_ball hρ2 (hbox _))

end Novikov.HomotopySphere.Framed
