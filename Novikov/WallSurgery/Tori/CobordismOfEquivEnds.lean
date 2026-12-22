module

public import Novikov.WallSurgery.Tori.CobordismOfEquivSmooth
public import Novikov.WallSurgery.Tori.CornerIntroduction

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold closedModel)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal
  (ProjectionBundle StableFraming appendStab liftTo contMDiffAt_liftTo ModelEmbedding Recharted
    toRecharted ofRecharted injective_mfderiv_of_eventually contMDiffAt_interval
    isLocalDiffeomorphAt_prodMap)

variable {k n : ℕ} (y : StructureRep k n)

def faceIncl (ε : ℝ) (hε : ε ^ 2 = 1) (x : y.manifold) : FaceProduct y :=
  ⟨(faceShift y x, ε * faceRootFn y x), by
    change (ε * faceRootFn y x) ^ 2 ≤ faceHeight y (faceShift y x)
    rw [mul_pow, hε, one_mul, faceRootFn_sq]⟩

def modelDiffeomorph {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} (φ : DiffStructure.ModelEquiv I J) :
    Diffeomorph I J H H' ∞ where
  toEquiv := φ.base.toEquiv
  contMDiff_toFun := (Novikov.WallSurgery.Realization.modelEmbeddingOfEquiv φ).smooth
  contMDiff_invFun := contMDiffOn_univ.1
    (Novikov.WallSurgery.Realization.modelEmbeddingOfEquiv φ).smooth_symm

theorem isImmersionAt_of_modelParametrization {E₀ H₀ E H E₁ H₁ E' H' F M N : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {I : ModelWithCorners ℝ E H} {J₀ : ModelWithCorners ℝ E₁ H₁} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] (κ : DiffStructure.ModelEquiv I₀ I)
    (lam : DiffStructure.ModelEquiv J₀ J) (e : (E₀ × F) ≃L[ℝ] E₁) {f : M → N} {μ : H₀ → M}
    {h₀ : H₀} {Λ : H₁ → N} {g : H₀ → H₁} (hf : ContinuousAt f (μ h₀))
    (hμ : IsLocalDiffeomorphAt I₀ I ∞ μ h₀) (hΛ : IsLocalDiffeomorphAt J₀ J ∞ Λ (g h₀))
    (hg : Continuous g)
    (hr : ∀ᶠ h in 𝓝 h₀, J₀ (g h) = e (I₀ h, 0) ∧ f (μ h) = Λ (g h)) :
    Manifold.IsImmersionAtOfComplement F I J ∞ f (μ h₀) := by
  have hb : κ.base.symm (κ.base h₀) = h₀ := κ.base.symm_apply_apply h₀
  have hμ' : IsLocalDiffeomorphAt I I ∞ (μ ∘ κ.base.symm) (κ.base h₀) :=
    IsLocalDiffeomorphAt.comp (K := I) (P := M)
      ((modelDiffeomorph κ).symm.isLocalDiffeomorph (κ.base h₀)) (hb.symm ▸ hμ :)
  have hg' : (lam.base ∘ g ∘ κ.base.symm) (κ.base h₀) = lam.base (g h₀) :=
    congrArg (fun z => lam.base (g z)) hb
  have hb' : lam.base.symm (lam.base (g h₀)) = g h₀ := lam.base.symm_apply_apply _
  have hΛ' : IsLocalDiffeomorphAt J J ∞ (Λ ∘ lam.base.symm)
      ((lam.base ∘ g ∘ κ.base.symm) (κ.base h₀)) := by
    rw [hg']
    exact IsLocalDiffeomorphAt.comp (K := J) (P := N)
      ((modelDiffeomorph lam).symm.isLocalDiffeomorph (lam.base (g h₀))) (hb'.symm ▸ hΛ :)
  have hx : μ h₀ = (μ ∘ κ.base.symm) (κ.base h₀) := (congrArg μ hb).symm
  rw [hx]
  refine isImmersionAt_of_parametrization
    (((κ.linear.symm.prodCongr (ContinuousLinearEquiv.refl ℝ F)).trans e).trans lam.linear)
    (hx ▸ hf) hμ' hΛ' (lam.base.continuous.comp (hg.comp κ.base.symm.continuous)) ?_
  have ht : Tendsto κ.base.symm (𝓝 (κ.base h₀)) (𝓝 h₀) := by
    have h := κ.base.symm.continuous.tendsto (κ.base h₀)
    rwa [hb] at h
  filter_upwards [ht.eventually hr] with h hh
  have hI : κ.linear.symm (I h) = I₀ (κ.base.symm h) := by
    have hc := κ.comm (κ.base.symm h)
    rw [κ.base.apply_symm_apply] at hc
    rw [hc, κ.linear.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · change J (lam.base (g (κ.base.symm h))) = lam.linear (e (κ.linear.symm (I h), 0))
    rw [lam.comm, hh.1, hI]
  · change f (μ (κ.base.symm h)) = Λ (lam.base.symm (lam.base (g (κ.base.symm h))))
    rw [lam.base.symm_apply_apply]
    exact hh.2

theorem exists_bandParam {j n : ℕ} (v₀ : HandleSphere (j + 1))
    (e : (EuclideanSpace ℝ (Fin j) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (j + 1 + 1 - 1))) :
    ∃ Λ : ModelProd (EuclideanSpace ℝ (Fin (j + 1 + 1 - 1))) (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1))
        → BandDomain (j + 1) n,
      (∀ (b : EuclideanSpace ℝ (Fin j)) (t : Fin n → ℝ) (σ : ℝ) (hσ : |σ| < 1 / 2),
        Λ (e (b, σ), t, ⟨0, le_rfl⟩) =
          bandPoint ((chartAt (EuclideanSpace ℝ (Fin j)) v₀).symm b) t σ 0 hσ le_rfl one_pos) ∧
      ∀ z, |(e.symm z.1).2| < 1 / 2 → z.2.2.1 0 < 1 →
        IsLocalDiffeomorphAt (collarModel (j + 1 + 1) n) (collarModel (j + 1 + 1) n) ∞ Λ z := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (j + 1))) = j + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set χ : OpenPartialHomeomorph (HandleSphere (j + 1)) (EuclideanSpace ℝ (Fin j)) :=
    chartAt (EuclideanSpace ℝ (Fin j)) v₀ with hχ
  have hχt : χ.target = univ := stereographic'_target (n := j) (-v₀)
  have hχs : ContMDiff (𝓡 j) (𝓡 j) ∞ χ.symm := by
    have h : ContMDiffOn (𝓡 j) (𝓡 j) ∞ χ.symm χ.target := contMDiffOn_chart_symm
    rwa [hχt, contMDiffOn_univ] at h
  set ι : OpenPartialHomeomorph unitInterval (EuclideanHalfSpace 1) :=
    chartAt (EuclideanHalfSpace 1) (0 : unitInterval) with hι
  have hι0 : ι = IccLeftChart (0 : ℝ) 1 :=
    ite_eq_left (show ((0 : unitInterval) : ℝ) < 1 from one_pos)
  set Λ : ModelProd (EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)))
      (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) → BandDomain (j + 1) n := fun z =>
    if h : |(e.symm z.1).2| < 1 / 2 ∧ z.2.2.1 0 < 1 then
      bandPoint (χ.symm (e.symm z.1).1) z.2.1 (e.symm z.1).2 (z.2.2.1 0) h.1 z.2.2.2 h.2
    else bandPoint v₀ 0 0 0 (by norm_num) le_rfl one_pos with hΛ
  set Ψ : BandDomain (j + 1) n → ModelProd (EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)))
      (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) := fun a =>
    (e (χ (dirn a), sig a), a.1.2.1, ι a.1.2.2) with hΨ
  have hΛv : ∀ z (h₁ : |(e.symm z.1).2| < 1 / 2) (h₂ : z.2.2.1 0 < 1),
      Λ z = bandPoint (χ.symm (e.symm z.1).1) z.2.1 (e.symm z.1).2 (z.2.2.1 0) h₁ z.2.2.2 h₂ :=
    fun z h₁ h₂ => dite_eq_left (show _ ∧ _ from ⟨h₁, h₂⟩)
  refine ⟨Λ, fun b t σ hσ => ?_, fun z h₁ h₂ => ?_⟩
  · have h : e.symm (e (b, σ)) = (b, σ) := e.symm_apply_apply _
    rw [hΛv (e (b, σ), t, ⟨0, le_rfl⟩) (by
      change |(e.symm (e (b, σ))).2| < 1 / 2
      rwa [h]) one_pos]
    refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl rfl))
    change faceSphere (χ.symm (e.symm (e (b, σ))).1) (e.symm (e (b, σ))).2 =
      faceSphere (χ.symm b) σ
    rw [h]
  have hc1 : Continuous fun w : ModelProd (EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)))
      (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) => (e.symm w.1).2 :=
    continuous_snd.comp (e.symm.continuous.comp continuous_fst)
  have hc2 : Continuous fun w : ModelProd (EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)))
      (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) => w.2.2.1 0 :=
    (PiLp.continuous_apply 2 _ (0 : Fin 1)).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  set U : Set (ModelProd (EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)))
      (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1))) :=
    {w | |(e.symm w.1).2| < 1 / 2} ∩ {w | w.2.2.1 0 < 1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt hc1.abs continuous_const).inter (isOpen_lt hc2 continuous_const)
  have hzU : z ∈ U := ⟨h₁, h₂⟩
  have hΛs : ∀ w ∈ U, ContMDiffAt (collarModel (j + 1 + 1) n) (collarModel (j + 1 + 1) n) ∞ Λ w := by
    intro w hw
    have hz1 : ContMDiff (collarModel (j + 1 + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + 1 + 1 - 1))) ∞
        (fun w : ModelProd (EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)))
          (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) => w.1) := by
      have h := contMDiff_fst (I := 𝓡 (j + 1 + 1 - 1)) (J := (𝓘(ℝ, Fin n → ℝ)).prod (𝓡∂ 1))
        (M := EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)))
        (N := ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) (n := ∞)
      rw [chartedSpaceSelf_prod] at h
      exact h
    have hz2 : ContMDiff (collarModel (j + 1 + 1) n) ((𝓘(ℝ, Fin n → ℝ)).prod (𝓡∂ 1)) ∞
        (fun w : ModelProd (EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)))
          (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) => w.2) := by
      have h := contMDiff_snd (I := 𝓡 (j + 1 + 1 - 1)) (J := (𝓘(ℝ, Fin n → ℝ)).prod (𝓡∂ 1))
        (M := EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)))
        (N := ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) (n := ∞)
      rw [chartedSpaceSelf_prod] at h
      exact h
    have hes : ContMDiff (collarModel (j + 1 + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin j) × ℝ) ∞
        (fun w : ModelProd (EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)))
          (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) => e.symm w.1) :=
      e.symm.toContinuousLinearMap.contMDiff.comp hz1
    have hes1 := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin j)) ℝ).contMDiff.comp hes
    have hes2 := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin j)) ℝ).contMDiff.comp hes
    have hsph : ContMDiff (𝓡 j) 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + 1))) ∞
        (fun u : HandleSphere (j + 1) => (u : EuclideanSpace ℝ (Fin (j + 1)))) := contMDiff_coe_sphere
    have hv := hsph.comp (hχs.comp hes1)
    have ht : ContMDiff (collarModel (j + 1 + 1) n) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun w : ModelProd (EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)))
          (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) => w.2.1) :=
      contMDiff_fst.comp (by
        rw [chartedSpaceSelf_prod]
        exact hz2)
    have hs : ContMDiff (collarModel (j + 1 + 1) n) 𝓘(ℝ) ∞
        (fun w : ModelProd (EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)))
          (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) => w.2.2.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contMDiff.comp
        ((𝓡∂ 1).contMDiff.comp (contMDiff_snd.comp (by
          rw [chartedSpaceSelf_prod]
          exact hz2)))
    refine contMDiffAt_bandCoord hv.contMDiffAt ht.contMDiffAt hes2.contMDiffAt
      hs.contMDiffAt ?_
    filter_upwards [hUo.mem_nhds hw] with u hu
    rw [hΛv u hu.1 hu.2, collarPoint_fst, dirn_bandPoint, sig_bandPoint]
    exact ⟨rfl, rfl⟩
  have hιd : ∀ d : unitInterval, (d : ℝ) < 1 → (ι d).1 0 = (d : ℝ) := by
    intro d _
    rw [hι0]
    exact sub_zero _
  have hΨΛ : ∀ w ∈ U, Ψ (Λ w) = w := by
    intro w hw
    rw [hΛv w hw.1 hw.2]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · change e (χ (dirn (bandPoint _ _ _ _ _ _ _)), sig (bandPoint _ _ _ _ _ _ _)) = w.1
      rw [dirn_bandPoint, sig_bandPoint, χ.right_inv (hχt ▸ mem_univ _)]
      exact e.apply_symm_apply _
    · refine Subtype.ext ?_
      ext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hιd ⟨w.2.2.1 0, w.2.2.2, hw.2.le⟩ hw.2
  have hΛΨ : ∀ a : BandDomain (j + 1) n, dirn a ∈ χ.source → Λ (Ψ a) = a := by
    intro a ha
    have h : e.symm (Ψ a).1 = (χ (dirn a), sig a) := e.symm_apply_apply _
    have hd : (Ψ a).2.2.1 0 = dep a := hιd a.1.2.2 (dep_lt a)
    rw [hΛv (Ψ a) (by rw [h]; exact abs_sig a) (hd ▸ dep_lt a)]
    refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl (Subtype.ext hd)))
    change faceSphere (χ.symm (e.symm (Ψ a).1).1) (e.symm (Ψ a).1).2 = a.1.1
    rw [h, χ.left_inv ha]
    exact congrArg (fun b : BandDomain (j + 1) n => b.1.1) (bandPoint_eta a)
  have hdc : Continuous (dirn (k := j + 1) (n := n)) :=
    continuous_iff_continuousAt.2 fun a => (contMDiffAt_dirnSphere a).continuousAt
  have hVo : IsOpen (dirn (k := j + 1) (n := n) ⁻¹' χ.source) := χ.open_source.preimage hdc
  have hΨs : ∀ a ∈ dirn (k := j + 1) (n := n) ⁻¹' χ.source,
      ContMDiffAt (collarModel (j + 1 + 1) n) (collarModel (j + 1 + 1) n) ∞ Ψ a := by
    intro a ha
    have hχa : ContMDiffAt (𝓡 j) (𝓡 j) ∞ χ (dirn a) :=
      contMDiffOn_chart.contMDiffAt (χ.open_source.mem_nhds ha)
    have h1 : ContMDiffAt (collarModel (j + 1 + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) ∞
        (fun a : BandDomain (j + 1) n => χ (dirn a)) a :=
      hχa.comp a (contMDiffAt_dirnSphere a)
    have h2 : ContMDiffAt (collarModel (j + 1 + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + 1 + 1 - 1))) ∞
        (fun a : BandDomain (j + 1) n => e (χ (dirn a), sig a)) a :=
      e.toContinuousLinearMap.contMDiff.contMDiffAt.comp a
        (h1.prodMk_space (contMDiffAt_sig a))
    have h3 : ContMDiffAt (collarModel (j + 1 + 1) n) (𝓡∂ 1) ∞
        (fun a : BandDomain (j + 1) n => ι a.1.2.2) a := by
      have hιs : ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ ι a.1.2.2 := by
        refine contMDiffOn_chart.contMDiffAt (ι.open_source.mem_nhds ?_)
        rw [hι0]
        exact dep_lt a
      exact hιs.comp a ((contMDiff_snd.comp (contMDiff_snd.comp contMDiff_subtype_val)).contMDiffAt)
    have h := h2.prodMk (contMDiff_bandT.contMDiffAt.prodMk h3)
    rw [chartedSpaceSelf_prod] at h
    erw [chartedSpaceSelf_prod] at h
    exact h
  have hΛz : Λ z ∈ dirn (k := j + 1) (n := n) ⁻¹' χ.source := by
    rw [mem_preimage, hΛv z h₁ h₂, dirn_bandPoint]
    exact χ.map_target (hχt ▸ mem_univ _)
  refine isLocalDiffeomorphAt_of_germ (g := Ψ)
    (Filter.mem_of_superset (hUo.mem_nhds hzU) hΛs)
    (Filter.mem_of_superset (hVo.mem_nhds hΛz) hΨs)
    (Filter.mem_of_superset (hUo.mem_nhds hzU) hΨΛ)
    (Filter.mem_of_superset (hVo.mem_nhds hΛz) hΛΨ)

theorem faceIncl_collar (ε : ℝ) (hε : ε ^ 2 = 1) (b : collarDomain k n ⊤)
    (hd : (b.1.2.2 : ℝ) ≤ 1 / 2) (hσ : |ε * b.1.2.2| < 1 / 2) :
    faceIncl y ε hε (y.collar.toFun b) =
      faceEmbed y (bandPoint b.1.1 b.1.2.1 (ε * b.1.2.2) 0 hσ le_rfl one_pos) := by
  refine FaceProduct.injective_val y (Prod.ext ?_ ?_)
  · change faceShift y (y.collar.toFun b) = y.collar.toFun (faceArg _)
    rw [faceShift_collar]
    refine congrArg y.collar.toFun
      (faceArg_bandPoint _ _ _ _ _ _ _ (faceReparam b) rfl rfl ?_).symm
    change faceStretch b.1.2.2 = (ε * b.1.2.2) ^ 2 + 0 / 16
    rw [faceStretch_of_le hd, mul_pow, hε, one_mul, zero_div, add_zero]
  · change ε * faceRootFn y (y.collar.toFun b) = sig (bandPoint _ _ _ _ _ _ _)
    rw [sig_bandPoint, faceRootFn, faceDepth_collar, faceRoot_of_le b.1.2.2.2.1 hd]

theorem isImmersionAt_faceIncl_edge {j : ℕ} (y : StructureRep (j + 1) n) (ε : ℝ) (hε : ε ^ 2 = 1)
    (a₀ : collarDomain (j + 1) n ⊤) (hd₀ : (a₀.1.2.2 : ℝ) < 1 / 2) :
    Manifold.IsImmersionAtOfComplement (EuclideanSpace ℝ (Fin 1)) (manifoldModel (j + 1 + n))
      (manifoldModel (j + 1 + 1 + n)) ∞ (faceIncl y ε hε) (y.collar.toFun a₀) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (j + 1))) = j + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have habs : |ε| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg ε) two_ne_zero).1 (by rwa [sq_abs])
  let e₁ : (EuclideanSpace ℝ (Fin j) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      change _ = Module.finrank ℝ (EuclideanSpace ℝ (Fin (j + 1)))
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        Module.finrank_self])
  have hεε : ∀ r : ℝ, ε * (ε * r) = r := fun r => by
    rw [← mul_assoc, ← sq, hε, one_mul]
  let e₀ : ((EuclideanSpace ℝ (Fin j) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun p => (e₁ (p.1.1, ε * p.1.2.2 0), p.1.2.1, p.2)
      invFun := fun q =>
        (((e₁.symm q.1).1, q.2.1, EuclideanSpace.single 0 (ε * (e₁.symm q.1).2)), q.2.2)
      map_add' := fun p q => by
        refine Prod.ext ?_ rfl
        change e₁ (p.1.1 + q.1.1, ε * (p.1.2.2 0 + q.1.2.2 0)) = _
        rw [mul_add]
        exact e₁.map_add (p.1.1, ε * p.1.2.2 0) (q.1.1, ε * q.1.2.2 0)
      map_smul' := fun r p => by
        refine Prod.ext ?_ rfl
        change e₁ (r • p.1.1, ε * (r * p.1.2.2 0)) = _
        rw [mul_left_comm]
        exact e₁.map_smul r (p.1.1, ε * p.1.2.2 0)
      left_inv := fun p => by
        have h : e₁.symm (e₁ (p.1.1, ε * p.1.2.2 0)) = (p.1.1, ε * p.1.2.2 0) :=
          e₁.symm_apply_apply _
        refine Prod.ext (Prod.ext ?_ (Prod.ext rfl ?_)) rfl
        · change (e₁.symm (e₁ (p.1.1, ε * p.1.2.2 0))).1 = p.1.1
          rw [h]
        · change EuclideanSpace.single 0 (ε * (e₁.symm (e₁ (p.1.1, ε * p.1.2.2 0))).2) = p.1.2.2
          rw [h]
          change EuclideanSpace.single 0 (ε * (ε * p.1.2.2 0)) = p.1.2.2
          rw [hεε]
          ext i
          obtain rfl : i = 0 := Subsingleton.elim _ _
          exact PiLp.single_eq_same _ _ _
      right_inv := fun q => by
        refine Prod.ext ?_ rfl
        change e₁ ((e₁.symm q.1).1, ε * (EuclideanSpace.single (0 : Fin 1)
          (ε * (e₁.symm q.1).2)) 0) = q.1
        rw [PiLp.single_eq_same, hεε]
        exact e₁.apply_symm_apply _ }
  obtain ⟨Λ, hΛv, hΛd⟩ := exists_bandParam (n := n) a₀.1.1 e₁
  set χc := chartAt (ModelProd (EuclideanSpace ℝ (Fin (j + 1 - 1)))
    (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1))) a₀ with hχc
  set h₀ := χc a₀ with hh₀
  have ha₀ : a₀ ∈ χc.source := mem_chart_source _ a₀
  have hht : h₀ ∈ χc.target := χc.map_source ha₀
  have hinv : χc.symm h₀ = a₀ := χc.left_inv ha₀
  have hcs : ContMDiffOn (collarModel (j + 1) n) (collarModel (j + 1) n) ∞ χc.symm χc.target :=
    contMDiffOn_chart_symm
  have hcf : ContMDiffOn (collarModel (j + 1) n) (collarModel (j + 1) n) ∞ χc χc.source :=
    contMDiffOn_chart
  have hμ₁ : IsLocalDiffeomorphAt (collarModel (j + 1) n) (collarModel (j + 1) n) ∞ χc.symm h₀ := by
    refine isLocalDiffeomorphAt_of_germ (g := χc) ?_ ?_ ?_ ?_
    · filter_upwards [χc.open_target.mem_nhds hht] with z hz
      exact hcs.contMDiffAt (χc.open_target.mem_nhds hz)
    · rw [hinv]
      filter_upwards [χc.open_source.mem_nhds ha₀] with z hz
      exact hcf.contMDiffAt (χc.open_source.mem_nhds hz)
    · filter_upwards [χc.open_target.mem_nhds hht] with z hz
      exact χc.right_inv hz
    · rw [hinv]
      filter_upwards [χc.open_source.mem_nhds ha₀] with z hz
      exact χc.left_inv hz
  have hμ : IsLocalDiffeomorphAt (collarModel (j + 1) n) (manifoldModel (j + 1 + n)) ∞
      (y.collar.toFun ∘ χc.symm) h₀ :=
    IsLocalDiffeomorphAt.comp (K := manifoldModel (j + 1 + n)) (P := y.manifold) hμ₁
      (y.collar.isLocalDiffeomorph (χc.symm h₀))
  set ι := chartAt (EuclideanHalfSpace 1) a₀.1.2.2 with hι
  have hι0 : ι = IccLeftChart (0 : ℝ) 1 :=
    ite_eq_left (show (a₀.1.2.2 : ℝ) < 1 from hd₀.trans (by norm_num))
  have hh₀d : h₀.2.2.1 0 = (a₀.1.2.2 : ℝ) := by
    change (ι a₀.1.2.2).1 0 = _
    rw [hι0]
    exact sub_zero _
  set g : ModelProd (EuclideanSpace ℝ (Fin (j + 1 - 1))) (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) →
      ModelProd (EuclideanSpace ℝ (Fin (j + 1 + 1 - 1)))
        (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) :=
    fun h => (e₁ (h.1, ε * h.2.2.1 0), h.2.1, ⟨0, le_rfl⟩) with hg
  have hcd : Continuous fun h : ModelProd (EuclideanSpace ℝ (Fin (j + 1 - 1)))
      (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) => h.2.2.1 0 :=
    (PiLp.continuous_apply 2 _ (0 : Fin 1)).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hgc : Continuous g :=
    (e₁.continuous.comp (continuous_fst.prodMk (continuous_const.mul hcd))).prodMk
      ((continuous_fst.comp continuous_snd).prodMk continuous_const)
  have hgσ : ∀ h, (e₁.symm (g h).1).2 = ε * h.2.2.1 0 := fun h =>
    congrArg Prod.snd (e₁.symm_apply_apply (h.1, ε * h.2.2.1 0))
  have habsσ : ∀ h : ModelProd (EuclideanSpace ℝ (Fin (j + 1 - 1)))
      (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)), |ε * h.2.2.1 0| = h.2.2.1 0 := fun h => by
    rw [abs_mul, habs, one_mul, abs_of_nonneg h.2.2.2]
  have hΛ : IsLocalDiffeomorphAt (collarModel (j + 1 + 1) n) (manifoldModel (j + 1 + 1 + n)) ∞
      (faceEmbed y ∘ Λ) (g h₀) :=
    IsLocalDiffeomorphAt.comp (K := manifoldModel (j + 1 + 1 + n)) (P := FaceProduct y)
      (hΛd (g h₀) (by rw [hgσ, habsσ, hh₀d]; exact hd₀) one_pos)
      (isLocalDiffeomorph_faceEmbed y _)
  have hμh : (y.collar.toFun ∘ χc.symm) h₀ = y.collar.toFun a₀ := congrArg y.collar.toFun hinv
  have hc : Continuous (faceIncl y ε hε) :=
    Continuous.subtype_mk ((contMDiff_faceShift y).continuous.prodMk
      (continuous_const.mul (contMDiff_faceRootFn y).continuous)) _
  rw [← hμh]
  refine isImmersionAt_of_modelParametrization (collarEquiv (Nat.succ_pos j) n)
    (collarEquiv (Nat.succ_pos (j + 1)) n) e₀.toContinuousLinearEquiv hc.continuousAt hμ hΛ hgc ?_
  have hval : ∀ᶠ h in 𝓝 h₀, (χc.symm h).1 = (chartAt (ModelProd (EuclideanSpace ℝ (Fin (j + 1 - 1)))
      (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1))) a₀.1).symm h :=
    ((collarDomain (j + 1) n ⊤).chartAt_subtype_val_symm_eventuallyEq
      (H := ModelProd (EuclideanSpace ℝ (Fin (j + 1 - 1)))
        (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1))) (x := a₀)).symm
  have hlt : ∀ᶠ h in 𝓝 h₀, h.2.2.1 0 < 1 / 2 :=
    hcd.continuousAt.eventually (gt_mem_nhds (by
      change h₀.2.2.1 0 < 1 / 2
      rw [hh₀d]
      exact hd₀))
  filter_upwards [hval, hlt] with h h1 h2
  refine ⟨rfl, ?_⟩
  set b := χc.symm h with hb
  have hbd : (b.1.2.2 : ℝ) = h.2.2.1 0 := by
    have e : b.1.2.2 = ι.symm h.2.2 := congrArg (fun z => z.2.2) h1
    rw [e, hι0, IccLeftChart_symm_apply_of_le (x := (0 : ℝ)) (y := 1)
      (show h.2.2.1 0 ≤ 1 - 0 by linarith)]
    exact add_zero _
  have hbv : b.1.1 = (chartAt (EuclideanSpace ℝ (Fin j)) a₀.1.1).symm h.1 :=
    congrArg Prod.fst h1
  have hbt : b.1.2.1 = h.2.1 := congrArg (fun z => z.2.1) h1
  have hσ : |ε * h.2.2.1 0| < 1 / 2 := by rwa [habsσ]
  change faceIncl y ε hε (y.collar.toFun b) = faceEmbed y (Λ (g h))
  rw [faceIncl_collar y ε hε b (hbd ▸ h2.le) (by rwa [hbd])]
  refine congrArg (faceEmbed y) ((?_ : _ = bandPoint _ h.2.1 (ε * h.2.2.1 0) 0 hσ le_rfl
    one_pos).trans (hΛv h.1 h.2.1 (ε * h.2.2.1 0) hσ).symm)
  refine Subtype.ext (Prod.ext ?_ (Prod.ext hbt rfl))
  exact congrArg₂ faceSphere hbv (congrArg (ε * ·) hbd)

theorem hasDerivAt_faceStretch_pos {d : ℝ} (h0 : 0 < d) (h1 : d < 1) :
    ∃ D : ℝ, 0 < D ∧ HasDerivAt faceStretch D d := by
  set u : ℝ := (8 * d - 4) / 3 with hu
  have hS : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition u) u :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero u).hasDerivAt
  have hin : HasDerivAt (fun d : ℝ => (8 * d - 4) / 3) (8 * 1 / 3) d :=
    (((hasDerivAt_id d).const_mul 8).sub_const 4).div_const 3
  have h := (hasDerivAt_pow 2 d).add ((hS.comp d hin).mul
    ((hasDerivAt_id d).sub (hasDerivAt_pow 2 d)))
  refine ⟨_, ?_, h⟩
  have hS' : 0 ≤ deriv Real.smoothTransition u := Real.smoothTransition.monotone.deriv_nonneg
  have hp := Real.smoothTransition.nonneg u
  have hq := Real.smoothTransition.le_one u
  have hdd : 0 ≤ d - d ^ 2 := by nlinarith
  have h3 := mul_nonneg (mul_nonneg hS' (show (0 : ℝ) ≤ 8 * 1 / 3 by norm_num)) hdd
  change 0 < ((2 : ℕ) : ℝ) * d ^ (2 - 1) +
    (deriv Real.smoothTransition u * (8 * 1 / 3) * (d - d ^ 2) +
      Real.smoothTransition u * (1 - ((2 : ℕ) : ℝ) * d ^ (2 - 1)))
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]
  rcases hq.lt_or_eq with h4 | h4
  · nlinarith [mul_pos h0 (sub_pos.2 h4)]
  · rw [h4]
    linarith

theorem contMDiffAt_faceShiftHomeo_symm {x : y.manifold} (hx : 0 < faceDepth y x) :
    ContMDiffAt (manifoldModel (k + n)) (manifoldModel (k + n)) ∞ (faceShiftHomeo y).symm
      (faceShift y x) := by
  have hs : ∀ z, faceShift y ((faceShiftHomeo y).symm z) = z :=
    (faceShiftHomeo y).apply_symm_apply
  have hs' : ∀ z, (faceShiftHomeo y).symm (faceShift y z) = z :=
    (faceShiftHomeo y).symm_apply_apply
  by_cases h : 7 / 8 < faceDepth y x
  · rw [faceShift_of_faceDepth y h.le]
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_faceDepth y).continuousAt.eventually (lt_mem_nhds h)] with z hz
    have e := hs' z
    rwa [faceShift_of_faceDepth y hz.le] at e
  have h1 : faceDepth y x < 1 := (not_lt.1 h).trans_lt (by norm_num)
  obtain ⟨a, rfl, had⟩ := exists_collar_of_faceDepth_lt y h1
  set d : ℝ := (a.1.2.2 : ℝ) with hd
  have hd0 : 0 < d := had ▸ hx
  have hd1 : d < 1 := had ▸ h1
  obtain ⟨D, hD, hder⟩ := hasDerivAt_faceStretch_pos hd0 hd1
  have hcd : ContDiffAt ℝ ∞ faceStretch d := contDiff_faceStretch.contDiffAt
  have hfd := hder.hasFDerivAt_equiv hD.ne'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set r : ℝ → ℝ := hcd.localInverse hfd hn with hr
  have hr0 : r (faceStretch d) = d := hcd.localInverse_apply_image hfd hn
  have hrs : ContDiffAt ℝ ∞ r (faceStretch d) := hcd.to_localInverse hfd hn
  have hrr : ∀ᶠ s in 𝓝 (faceStretch d), faceStretch (r s) = s :=
    (hcd.hasStrictFDerivAt' hfd hn).eventually_right_inverse
  have hrI : ∀ᶠ s in 𝓝 (faceStretch d), r s ∈ Ioo (0 : ℝ) 1 := by
    refine hrs.continuousAt.eventually (Ioo_mem_nhds ?_ ?_)
    · rwa [hr0]
    · rwa [hr0]
  classical
  set R : collarDomain k n ⊤ → collarDomain k n ⊤ := fun b =>
    if h : r b.1.2.2 ∈ Ioo (0 : ℝ) 1 then
      ⟨(b.1.1, b.1.2.1, ⟨r b.1.2.2, h.1.le, h.2.le⟩), trivial, h.2⟩ else b with hR
  have hRv : ∀ b (h : r b.1.2.2 ∈ Ioo (0 : ℝ) 1),
      R b = ⟨(b.1.1, b.1.2.1, ⟨r b.1.2.2, h.1.le, h.2.le⟩), trivial, h.2⟩ :=
    fun b h => dite_eq_left h
  set b₁ := faceReparam a with hb₁
  have hb₁d : (b₁.1.2.2 : ℝ) = faceStretch d := rfl
  have hdc : Continuous fun b : collarDomain k n ⊤ => (b.1.2.2 : ℝ) :=
    continuous_subtype_val.comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hRI : ∀ᶠ b in 𝓝 b₁, r b.1.2.2 ∈ Ioo (0 : ℝ) 1 ∧ faceStretch (r b.1.2.2) = b.1.2.2 :=
    (hdc.continuousAt (x := b₁)).eventually (hrI.and hrr)
  have hRs : ContMDiffAt (collarModel k n) (collarModel k n) ∞ R b₁ := by
    refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
    have h0 : ContMDiff (collarModel k n) (collarModel k n) ∞
        (Subtype.val : collarDomain k n ⊤ → _) := contMDiff_subtype_val
    have hdm : ContMDiff (collarModel k n) 𝓘(ℝ) ∞
        (fun b : collarDomain k n ⊤ => (b.1.2.2 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp (contMDiff_snd.comp h0))
    have h2 : ContMDiffAt (collarModel k n) 𝓘(ℝ) ∞ (fun b => ((R b).1.2.2 : ℝ)) b₁ := by
      refine (ContMDiffAt.comp (g := r) b₁ hrs.contMDiffAt hdm.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hRI] with b hb
      rw [hRv b hb.1]
      rfl
    have e : (Subtype.val ∘ R) =ᶠ[𝓝 b₁] fun b => (b.1.1, b.1.2.1, (R b).1.2.2) := by
      filter_upwards [hRI] with b hb
      change (R b).1 = _
      rw [hRv b hb.1]
    exact ((contMDiff_fst.comp h0).contMDiffAt.prodMk
      ((contMDiff_fst.comp (contMDiff_snd.comp h0)).contMDiffAt.prodMk
        (contMDiffAt_interval h2))).congr_of_eventuallyEq e
  have ha := y.collar.isLocalDiffeomorph b₁
  set L := ha.localInverse with hL
  have hL1 : L (y.collar.toFun b₁) = b₁ := ha.localInverse_left_inv ha.localInverse_mem_target
  have hΨ : ContMDiffAt (manifoldModel (k + n)) (manifoldModel (k + n)) ∞
      (fun z => y.collar.toFun (R (L z))) (y.collar.toFun b₁) :=
    (y.collar.isLocalDiffeomorph.contMDiff.contMDiffAt).comp _
      (ContMDiffAt.comp (g := R) _ (hL1.symm ▸ hRs) ha.contMDiffAt_localInverse)
  rw [faceShift_collar]
  refine hΨ.congr_of_eventuallyEq ?_
  have hLt : Tendsto L (𝓝 (y.collar.toFun b₁)) (𝓝 b₁) := by
    have h := ha.contMDiffAt_localInverse.continuousAt
    change Tendsto L (𝓝 (y.collar.toFun b₁)) (𝓝 (L (y.collar.toFun b₁))) at h
    rwa [hL1] at h
  filter_upwards [ha.localInverse_eventuallyEq_right, hLt.eventually hRI] with z hz hb
  change y.collar.toFun (L z) = z at hz
  refine (faceShiftHomeo y).symm_apply_eq.2 ?_
  change z = faceShift y (y.collar.toFun (R (L z)))
  rw [faceShift_collar]
  refine hz.symm.trans (congrArg y.collar.toFun ?_)
  rw [hRv _ hb.1]
  exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext hb.2.symm)))

theorem mem_interior_of_faceDepth_pos {x : y.manifold} (h : 0 < faceDepth y x) :
    x ∈ (manifoldModel (k + n)).interior y.manifold :=
  mem_interior_of_faceHeight_pos y (h.trans_le (le_faceWeight (faceDepth_le_one y x)))

theorem faceDepth_pos_of_interior (x : ManifoldInterior (manifoldModel (k + n)) y.manifold) :
    0 < faceDepth y x.val := by
  refine lt_of_le_of_ne (faceDepth_nonneg y _) fun h => ?_
  have h1 : (manifoldModel (k + n)).IsBoundaryPoint x.val :=
    (faceDepth_eq_zero_iff y x.val).1 h.symm
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 h1 x.val_mem

theorem isImmersionAt_faceIncl_inner (ε : ℝ) (hε : ε ^ 2 = 1) (x : y.manifold)
    (hx : 0 < faceDepth y x) :
    Manifold.IsImmersionAtOfComplement (EuclideanSpace ℝ (Fin 1)) (manifoldModel (k + n))
      (manifoldModel (k + 1 + n)) ∞ (faceIncl y ε hε) x := by
  set xi : ManifoldInterior (manifoldModel (k + n)) y.manifold :=
    ManifoldInterior.mk x (mem_interior_of_faceDepth_pos y hx) with hxi
  have hS0 : ∀ w : ManifoldInterior (manifoldModel (k + n)) y.manifold,
      faceShift y w.val ∈ (manifoldModel (k + n)).interior y.manifold := fun w => by
    refine mem_interior_of_faceDepth_pos y ?_
    rw [faceDepth_faceShift]
    have h := faceDepth_pos_of_interior y w
    have h' := strictMonoOn_faceStretch (left_mem_Icc.2 zero_le_one)
      ⟨faceDepth_nonneg y w.val, faceDepth_le_one y w.val⟩ h
    rwa [faceStretch_zero] at h'
  have hT0 : ∀ w : ManifoldInterior (manifoldModel (k + n)) y.manifold,
      (faceShiftHomeo y).symm w.val ∈ (manifoldModel (k + n)).interior y.manifold := fun w => by
    refine mem_interior_of_faceDepth_pos y (lt_of_le_of_ne (faceDepth_nonneg y _) fun h => ?_)
    have e : faceShift y ((faceShiftHomeo y).symm w.val) = w.val :=
      (faceShiftHomeo y).apply_symm_apply _
    have h2 := faceDepth_faceShift y ((faceShiftHomeo y).symm w.val)
    rw [e, ← h, faceStretch_zero] at h2
    exact (faceDepth_pos_of_interior y w).ne' h2
  set S : ManifoldInterior (manifoldModel (k + n)) y.manifold →
      ManifoldInterior (manifoldModel (k + n)) y.manifold :=
    fun w => ManifoldInterior.mk (faceShift y w.val) (hS0 w) with hS
  set T : ManifoldInterior (manifoldModel (k + n)) y.manifold →
      ManifoldInterior (manifoldModel (k + n)) y.manifold :=
    fun w => ManifoldInterior.mk ((faceShiftHomeo y).symm w.val) (hT0 w) with hT
  have hSs : ContMDiff (closedModel (k + n)) (closedModel (k + n)) ∞ S := fun w =>
    (ManifoldInterior.contMDiffAt_iff_val (I := manifoldModel (k + n)) (F := S)).2
      (((contMDiff_faceShift y).comp ManifoldInterior.contMDiff_val) w)
  have hTs : ContMDiff (closedModel (k + n)) (closedModel (k + n)) ∞ T := by
    intro w
    refine (ManifoldInterior.contMDiffAt_iff_val (I := manifoldModel (k + n)) (F := T)).2 ?_
    have e : faceShift y ((faceShiftHomeo y).symm w.val) = w.val :=
      (faceShiftHomeo y).apply_symm_apply _
    have h := contMDiffAt_faceShiftHomeo_symm y
      (faceDepth_pos_of_interior y (T w))
    change ContMDiffAt _ _ _ _ (faceShift y ((faceShiftHomeo y).symm w.val)) at h
    rw [e] at h
    exact ContMDiffAt.comp (g := (faceShiftHomeo y).symm) w h
      ManifoldInterior.contMDiff_val.contMDiffAt
  have hSd : ∀ w, IsLocalDiffeomorphAt (closedModel (k + n)) (closedModel (k + n)) ∞ S w := by
    intro w
    refine isLocalDiffeomorphAt_of_germ (g := T) (Eventually.of_forall fun z => hSs z)
      (Eventually.of_forall fun z => hTs z) (Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => ?_)
    · exact ManifoldInterior.val_injective ((faceShiftHomeo y).symm_apply_apply z.val)
    · exact ManifoldInterior.val_injective ((faceShiftHomeo y).apply_symm_apply z.val)
  set χ := chartAt (ManifoldHalfSpace (k + n)) x with hχ
  set h₀ := χ x with hh₀
  have hxs : x ∈ χ.source := mem_chart_source _ x
  have hht : h₀ ∈ χ.target := χ.map_source hxs
  have hinv : χ.symm h₀ = x := χ.left_inv hxs
  have hcs : ContMDiffOn (manifoldModel (k + n)) (manifoldModel (k + n)) ∞ χ.symm χ.target :=
    contMDiffOn_chart_symm
  have hcf : ContMDiffOn (manifoldModel (k + n)) (manifoldModel (k + n)) ∞ χ χ.source :=
    contMDiffOn_chart
  have hμ : IsLocalDiffeomorphAt (manifoldModel (k + n)) (manifoldModel (k + n)) ∞ χ.symm h₀ := by
    refine isLocalDiffeomorphAt_of_germ (g := χ) ?_ ?_ ?_ ?_
    · filter_upwards [χ.open_target.mem_nhds hht] with z hz
      exact hcs.contMDiffAt (χ.open_target.mem_nhds hz)
    · rw [hinv]
      filter_upwards [χ.open_source.mem_nhds hxs] with z hz
      exact hcf.contMDiffAt (χ.open_source.mem_nhds hz)
    · filter_upwards [χ.open_target.mem_nhds hht] with z hz
      exact χ.right_inv hz
    · rw [hinv]
      filter_upwards [χ.open_source.mem_nhds hxs] with z hz
      exact χ.left_inv hz
  set ξ := chartAt (Fin (k + n) → ℝ) xi with hξ
  have hxis : xi ∈ ξ.source := mem_chart_source _ xi
  set z₀ := ξ xi with hz₀
  have hzt : z₀ ∈ ξ.target := ξ.map_source hxis
  have hzinv : ξ.symm z₀ = xi := ξ.left_inv hxis
  have hξs : ContMDiffOn (closedModel (k + n)) (closedModel (k + n)) ∞ ξ.symm ξ.target :=
    contMDiffOn_chart_symm
  have hξf : ContMDiffOn (closedModel (k + n)) (closedModel (k + n)) ∞ ξ ξ.source :=
    contMDiffOn_chart
  have hξd : IsLocalDiffeomorphAt (closedModel (k + n)) (closedModel (k + n)) ∞ ξ.symm z₀ := by
    refine isLocalDiffeomorphAt_of_germ (g := ξ) ?_ ?_ ?_ ?_
    · filter_upwards [ξ.open_target.mem_nhds hzt] with z hz
      exact hξs.contMDiffAt (ξ.open_target.mem_nhds hz)
    · rw [hzinv]
      filter_upwards [ξ.open_source.mem_nhds hxis] with z hz
      exact hξf.contMDiffAt (ξ.open_source.mem_nhds hz)
    · filter_upwards [ξ.open_target.mem_nhds hzt] with z hz
      exact ξ.right_inv hz
    · rw [hzinv]
      filter_upwards [ξ.open_source.mem_nhds hxis] with z hz
      exact ξ.left_inv hz
  have hφ : IsLocalDiffeomorphAt (closedModel (k + n)) (closedModel (k + n)) ∞ (S ∘ ξ.symm) z₀ :=
    IsLocalDiffeomorphAt.comp (K := closedModel (k + n))
      (P := ManifoldInterior (manifoldModel (k + n)) y.manifold) hξd (hSd _)
  have hε1 : ε = 1 ∨ ε = -1 := sq_eq_one_iff.1 hε
  set τ : unitInterval := ⟨(1 + ε) / 2, by
    rcases hε1 with h | h <;> rw [h] <;> norm_num⟩ with hτ
  set ι := chartAt (EuclideanHalfSpace 1) τ with hι
  have hτs : τ ∈ ι.source := mem_chart_source _ τ
  have hι0 : ι τ = ⟨0, le_rfl⟩ := by
    refine Subtype.ext ?_
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change (ι τ).1 0 = 0
    rcases hε1 with h | h
    · have hτ1 : (τ : ℝ) = 1 := by
        change (1 + ε) / 2 = 1
        rw [h]
        norm_num
      have e : ι = IccRightChart (0 : ℝ) 1 := ite_eq_right (by rw [hτ1]; exact lt_irrefl 1)
      rw [e]
      change 1 - (τ : ℝ) = 0
      rw [hτ1, sub_self]
    · have hτ1 : (τ : ℝ) = 0 := by
        change (1 + ε) / 2 = 0
        rw [h]
        norm_num
      have e : ι = IccLeftChart (0 : ℝ) 1 := ite_eq_left (by rw [hτ1]; exact one_pos)
      rw [e]
      change (τ : ℝ) - 0 = 0
      rw [hτ1, sub_self]
  have hρ0 : ι.symm ⟨0, le_rfl⟩ = τ := hι0 ▸ ι.left_inv hτs
  have h0t : (⟨0, le_rfl⟩ : EuclideanHalfSpace 1) ∈ ι.target := hι0 ▸ ι.map_source hτs
  have hρs : ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞ ι.symm ι.target := contMDiffOn_chart_symm
  have hρf : ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞ ι ι.source := contMDiffOn_chart
  have hρ : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ ι.symm ⟨0, le_rfl⟩ := by
    refine isLocalDiffeomorphAt_of_germ (g := ι) ?_ ?_ ?_ ?_
    · filter_upwards [ι.open_target.mem_nhds h0t] with z hz
      exact hρs.contMDiffAt (ι.open_target.mem_nhds hz)
    · rw [hρ0]
      filter_upwards [ι.open_source.mem_nhds hτs] with z hz
      exact hρf.contMDiffAt (ι.open_source.mem_nhds hz)
    · filter_upwards [ι.open_target.mem_nhds h0t] with z hz
      exact ι.right_inv hz
    · rw [hρ0]
      filter_upwards [ι.open_source.mem_nhds hτs] with z hz
      exact ι.left_inv hz
  have hIh : (manifoldModel (k + n)) h₀ = z₀ := rfl
  have hΛ : IsLocalDiffeomorphAt ((closedModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) ∞
      (interiorEmbed y ∘ Prod.map (S ∘ ξ.symm) ι.symm)
      ((manifoldModel (k + n)) h₀, ⟨0, le_rfl⟩) :=
    IsLocalDiffeomorphAt.comp (K := manifoldModel (k + 1 + n)) (P := FaceProduct y)
      (isLocalDiffeomorphAt_prodMap hφ hρ) (isLocalDiffeomorph_interiorEmbed y _)
  have hc : Continuous (faceIncl y ε hε) :=
    Continuous.subtype_mk ((contMDiff_faceShift y).continuous.prodMk
      (continuous_const.mul (contMDiff_faceRootFn y).continuous)) _
  rw [chartedSpaceSelf_prod] at hΛ
  have key : ∀ (lam : DiffStructure.ModelEquiv ((closedModel (k + n)).prod (𝓡∂ 1))
      (manifoldModel (k + 1 + n))),
      Manifold.IsImmersionAtOfComplement (EuclideanSpace ℝ (Fin 1)) (manifoldModel (k + n))
        (manifoldModel (k + 1 + n)) ∞ (faceIncl y ε hε) (χ.symm h₀) := by
    intro lam
    refine isImmersionAt_of_modelParametrization
      (I₀ := manifoldModel (k + n)) ⟨Homeomorph.refl _, ContinuousLinearEquiv.refl ℝ _,
        fun _ => rfl⟩ lam (ContinuousLinearEquiv.refl ℝ _) hc.continuousAt hμ
      (g := fun h => ((manifoldModel (k + n)) h, ⟨0, le_rfl⟩)) hΛ
      ((manifoldModel (k + n)).continuous.prodMk continuous_const) ?_
    have h1 : ∀ᶠ h in 𝓝 h₀, (manifoldModel (k + n)) h ∈ ξ.target :=
      (manifoldModel (k + n)).continuous.continuousAt.eventually
        (ξ.open_target.mem_nhds (hIh.symm ▸ hzt))
    filter_upwards [h1, χ.open_target.mem_nhds hht] with h hh _
    refine ⟨rfl, ?_⟩
    have hv : (ξ.symm ((manifoldModel (k + n)) h)).val = χ.symm h := by
      refine (ManifoldInterior.val_chart_symm (I := manifoldModel (k + n)) xi hh).trans ?_
      change χ.symm ((manifoldModel (k + n)).symm ((manifoldModel (k + n)) h)) = χ.symm h
      rw [ModelWithCorners.left_inv]
    change faceIncl y ε hε (χ.symm h) =
      interiorEmbed y (S (ξ.symm ((manifoldModel (k + n)) h)), ι.symm ⟨0, le_rfl⟩)
    rw [hρ0]
    refine FaceProduct.injective_val y (Prod.ext (congrArg (faceShift y) hv.symm) ?_)
    change ε * faceRootFn y (χ.symm h) = (2 * ((1 + ε) / 2) - 1) *
      Real.sqrt (faceHeight y (faceShift y (ξ.symm ((manifoldModel (k + n)) h)).val))
    rw [hv, ← faceRootFn_sq, Real.sqrt_sq (faceRootFn_nonneg y _)]
    ring
  rw [hinv] at key
  exact key ((Nat.add_right_comm k n 1) ▸ Novikov.Concordance.collarEquiv (k + n))

theorem isSmoothEmbedding_faceIncl (ε : ℝ) (hε : ε ^ 2 = 1) :
    Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞
      (faceIncl y ε hε) := by
  have hc : Continuous (faceIncl y ε hε) :=
    Continuous.subtype_mk ((contMDiff_faceShift y).continuous.prodMk
      (continuous_const.mul (contMDiff_faceRootFn y).continuous)) _
  have hi : Injective (faceIncl y ε hε) := fun a b h =>
    injective_faceShift y (congrArg (fun z => (z.val y).1) h)
  refine ⟨(show Manifold.IsImmersionOfComplement (EuclideanSpace ℝ (Fin 1))
    (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞ (faceIncl y ε hε) from
      fun x => ?_).isImmersion, (hc.isClosedEmbedding hi).isEmbedding⟩
  by_cases h : faceDepth y x < 1 / 2
  · obtain ⟨a, rfl, ha⟩ := exists_collar_of_faceDepth_lt y (h.trans (by norm_num))
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 :=
      ⟨k - 1, by have := pos_of_handleSphere a.1.1; omega⟩
    exact isImmersionAt_faceIncl_edge y ε hε a (ha ▸ h)
  · exact isImmersionAt_faceIncl_inner y ε hε x (lt_of_lt_of_le (by norm_num) (not_lt.1 h))

end Novikov.WallSurgery.Tori
