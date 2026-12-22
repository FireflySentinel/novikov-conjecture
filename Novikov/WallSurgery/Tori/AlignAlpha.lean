module

public import Novikov.WallSurgery.Tori.AlignAlgebra
public import Novikov.WallSurgery.Tori.AlignLinear

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped unitInterval

namespace Novikov.WallSurgery.Tori

variable {E U' V' U V CA CB Xt S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U'] [NormedSpace ℝ U']
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup CA] [NormedSpace ℝ CA]
  [NormedAddCommGroup CB] [NormedSpace ℝ CB] [NormedAddCommGroup Xt] [NormedSpace ℝ Xt]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem Frame.exists_det_pos [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ S] (A : Frame E V' U' CA) (B : Frame E V U CB) (θ : S ≃L[ℝ] CA × U)
    (ι : Xt ≃L[ℝ] CB)
    (hB : B.proj = ContinuousLinearMap.id ℝ V) (K : (E × V × S) ≃L[ℝ] CA × Xt)
    (R : S ≃L[ℝ] S) (hR : LinearMap.det (R.toLinearEquiv : S →ₗ[ℝ] S) = -1) :
    ∃ θ₂ : S ≃L[ℝ] CA × U, (θ₂ = θ ∨ θ₂ = R.trans θ) ∧ 0 < LinearMap.det
      (((A.rotInv B θ₂ ι 0).comp K.toContinuousLinearMap : (E × V × S) →L[ℝ] E × V × S) :
        (E × V × S) →ₗ[ℝ] E × V × S) := by
  have hrot : ∀ (θ' : S ≃L[ℝ] CA × U) c, A.rot B θ' ι 0 (A.rotInv B θ' ι 0 c) = c :=
    fun θ' c => Frame.rot_rotInv _ _ _ _ _ _
  have hinv : ∀ (θ' : S ≃L[ℝ] CA × U) z, A.rotInv B θ' ι 0 (A.rot B θ' ι 0 z) = z := by
    rintro θ' ⟨t, w, e⟩
    rw [Frame.rotInv_rot, hB]
    rfl
  set N : (S ≃L[ℝ] CA × U) → ((E × V × S) →L[ℝ] E × V × S) := fun θ' =>
    (A.rotInv B θ' ι 0).comp K.toContinuousLinearMap with hN
  have hNb : ∀ θ', Bijective (N θ') := fun θ' =>
    (bijective_iff_has_inverse.2 ⟨A.rot B θ' ι 0, hrot θ', hinv θ'⟩).comp K.bijective
  have hne : LinearMap.det (N θ : (E × V × S) →ₗ[ℝ] E × V × S) ≠ 0 :=
    (LinearEquiv.ofBijective _ (hNb θ)).isUnit_det'.ne_zero
  set θ₁ : S ≃L[ℝ] CA × U := R.trans θ with hθ₁
  set Rm : (E × V × S) →L[ℝ] E × V × S := (ContinuousLinearMap.id ℝ E).prodMap
    ((ContinuousLinearMap.id ℝ V).prodMap (R : S →L[ℝ] S)) with hRm
  have hcomm : ∀ z, A.rot B θ₁ ι 0 z = A.rot B θ ι 0 (Rm z) := by
    rintro ⟨t, w, e⟩
    change A.rot B θ₁ ι 0 (t, w, e) = A.rot B θ ι 0 (t, w, R e)
    rw [Frame.rot_apply, Frame.rot_apply]
    rfl
  have hRN : N θ = Rm.comp (N θ₁) := by
    refine ContinuousLinearMap.ext fun z => ?_
    have h₁ : A.rot B θ₁ ι 0 (N θ₁ z) = K z := hrot θ₁ _
    rw [hcomm] at h₁
    have h₂ := congrArg (A.rotInv B θ ι 0) h₁
    rw [hinv] at h₂
    exact h₂.symm
  have hRd : LinearMap.det (Rm : (E × V × S) →ₗ[ℝ] E × V × S) = -1 := by
    have e : (Rm : (E × V × S) →ₗ[ℝ] E × V × S) = LinearMap.prodMap LinearMap.id
        (LinearMap.prodMap LinearMap.id (R.toLinearEquiv : S →ₗ[ℝ] S)) := rfl
    rw [e, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_id,
      one_mul, one_mul, hR]
  rcases lt_or_gt_of_ne hne with h₀ | h₀
  · refine ⟨θ₁, Or.inr rfl, ?_⟩
    rw [hRN, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hRd] at h₀
    change 0 < LinearMap.det (N θ₁ : (E × V × S) →ₗ[ℝ] E × V × S)
    linarith
  · exact ⟨θ, Or.inl rfl, h₀⟩

theorem exists_reflect_det (m : ℕ) (hm : 0 < m) : ∃ R : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ),
    LinearMap.det (R.toLinearEquiv : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = -1 := by
  set i₀ : Fin m := ⟨0, hm⟩ with hi₀
  set d : Fin m → ℝ := fun i => if i = i₀ then -1 else 1 with hd
  set L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.toLin' (Matrix.diagonal d) with hL
  have hLv : ∀ v i, L v i = d i * v i := fun v i => by
    rw [hL, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have h2 : ∀ v, L (L v) = v := fun v => funext fun i => by
    rw [hLv, hLv, hd]
    dsimp only
    split_ifs <;> ring
  refine ⟨(LinearEquiv.ofLinearMap L L (LinearMap.ext h2) (LinearMap.ext h2)).toContinuousLinearEquiv,
    ?_⟩
  change LinearMap.det L = -1
  rw [hL, LinearMap.det_toLin', Matrix.det_diagonal, hd]
  rw [Finset.prod_ite_eq' Finset.univ i₀ (fun _ => (-1 : ℝ)), ite_eq_left (Finset.mem_univ _)]

section Alpha

variable {Y C₀ V'₀ V₀ : Type*} [TopologicalSpace Y] [NormedAddCommGroup C₀] [NormedSpace ℝ C₀]
  [NormedAddCommGroup V'₀] [NormedSpace ℝ V'₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [FiniteDimensional ℝ V₀]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ U'] [FiniteDimensional ℝ V']
  [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ CA]
  [FiniteDimensional ℝ Xt] [FiniteDimensional ℝ S] [FiniteDimensional ℝ C₀]
  (Af : Y → Frame E V' U' CA) (Bf : Y → Frame E V U CB)
  (A₀ : Frame C₀ V'₀ U' CA) (B₀ : Frame C₀ V₀ U CB) (θ : S ≃L[ℝ] CA × U) (ι : Xt ≃L[ℝ] CB)

omit [FiniteDimensional ℝ U'] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ U] in
theorem exists_alpha (hB₀ : B₀.proj = ContinuousLinearMap.id ℝ V₀)
    (P₁ : C(Y, (V' × U' × Xt) →L[ℝ] V' × U' × Xt)) (P₂ : C(Y, (V × S) →L[ℝ] V × S))
    (hP₁ : ∀ q z, P₁ q z = ((Af q).proj z.1, z.2))
    (h : PIso (P₁.comp (ContinuousMap.snd : C(unitInterval × Y, Y)))
      (P₂.comp ContinuousMap.snd))
    (h1i : ∀ q, h.inv (1, q) = (Af q).swInv (Bf q) θ ι)
    (Y₁ : Set Y) (hY : ∀ s, ∀ q ∈ Y₁, h.hom (s, q) = h.hom (0, q))
    (hstd : ∀ q ∈ Y₁, ∀ (s : ℝ) c,
      (Af q).rot (Bf q) θ ι s ((Af q).rotInv (Bf q) θ ι 0 c) =
        A₀.rot B₀ θ ι s (A₀.rotInv B₀ θ ι 0 c))
    (hchart : ∀ q₀, ∃ L : Y → (E ≃L[ℝ] E),
      ContinuousAt (fun q => ((Af q).precomp (L q)).toFun) q₀ ∧
      ContinuousAt (fun q => ((Af q).precomp (L q)).inv) q₀ ∧
      ContinuousAt (fun q => ((Bf q).precomp (L q)).toFun) q₀ ∧
      ContinuousAt (fun q => ((Bf q).precomp (L q)).inv) q₀) :
    ∃ α αi : C(unitInterval × Y, (C₀ × V₀ × S) →L[ℝ] C₀ × V₀ × S),
      (∀ q c, α (0, q) c = c) ∧ (∀ p c, α p (αi p c) = c) ∧ (∀ p c, αi p (α p c) = c) ∧
      (∀ q ∈ Y₁, ∀ t c, α (t, q) c = c) ∧
      ∀ q t w e, α (1, q) (A₀.rotInv B₀ θ ι 0 ((Af q).ast (t, h.inv (0, q) (w, e)))) =
        A₀.rotInv B₀ θ ι (Real.pi / 2) ((Af q).rot (Bf q) θ ι (Real.pi / 2) (t, w, e)) := by
  have hrot : ∀ (t : ℝ) c, A₀.rot B₀ θ ι t (A₀.rotInv B₀ θ ι t c) = c :=
    fun t c => Frame.rot_rotInv _ _ _ _ _ _
  have hinvrot : ∀ (t : ℝ) c, A₀.rotInv B₀ θ ι t (A₀.rot B₀ θ ι t c) = c := by
    rintro t ⟨a, b, e⟩
    rw [Frame.rotInv_rot, hB₀]
    rfl
  obtain ⟨θs, hθs⟩ : ∃ θs : unitInterval → ℝ, ∀ t, θs t = (t : ℝ) * (Real.pi / 2) :=
    ⟨_, fun _ => rfl⟩
  have hθc : Continuous θs := by
    rw [show θs = fun t : unitInterval => (t : ℝ) * (Real.pi / 2) from funext hθs]
    exact continuous_subtype_val.mul continuous_const
  obtain ⟨Mf, hMf⟩ : ∃ Mf : C(unitInterval × Y, (V' × U' × Xt) →L[ℝ] V' × U' × Xt),
      ∀ p z, Mf p z = h.inv p (h.hom (0, p.2) z) :=
    ⟨⟨fun p => (h.inv p).comp (h.hom (0, p.2)), h.inv.continuous.clm_comp
      (h.hom.continuous.comp (continuous_const.prodMk continuous_snd))⟩, fun _ _ => rfl⟩
  obtain ⟨Mi, hMi⟩ : ∃ Mi : C(unitInterval × Y, (V' × U' × Xt) →L[ℝ] V' × U' × Xt),
      ∀ p z, Mi p z = h.inv (0, p.2) (h.hom p z) :=
    ⟨⟨fun p => (h.inv (0, p.2)).comp (h.hom p), (h.inv.continuous.comp
      (continuous_const.prodMk continuous_snd)).clm_comp h.hom.continuous⟩, fun _ _ => rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : unitInterval × Y → (C₀ × V₀ × S) →L[ℝ] C₀ × V₀ × S,
      ∀ p c, α p c = A₀.rotInv B₀ θ ι (θs p.1) ((Af p.2).rot (Bf p.2) θ ι (θs p.1)
        ((Af p.2).rotInv (Bf p.2) θ ι 0 ((Af p.2).conj (Mf p) (A₀.rot B₀ θ ι 0 c)))) :=
    ⟨fun p => (A₀.rotInv B₀ θ ι (θs p.1)).comp (((Af p.2).rot (Bf p.2) θ ι (θs p.1)).comp
      (((Af p.2).rotInv (Bf p.2) θ ι 0).comp (((Af p.2).conj (Mf p)).comp (A₀.rot B₀ θ ι 0)))),
      fun _ _ => rfl⟩
  obtain ⟨αi, hαi⟩ : ∃ αi : unitInterval × Y → (C₀ × V₀ × S) →L[ℝ] C₀ × V₀ × S,
      ∀ p c, αi p c = A₀.rotInv B₀ θ ι 0 ((Af p.2).conj (Mi p) ((Af p.2).rot (Bf p.2) θ ι 0
        ((Af p.2).rotInv (Bf p.2) θ ι (θs p.1) (A₀.rot B₀ θ ι (θs p.1) c)))) :=
    ⟨fun p => (A₀.rotInv B₀ θ ι 0).comp (((Af p.2).conj (Mi p)).comp
      (((Af p.2).rot (Bf p.2) θ ι 0).comp (((Af p.2).rotInv (Bf p.2) θ ι (θs p.1)).comp
        (A₀.rot B₀ θ ι (θs p.1))))), fun _ _ => rfl⟩
  have hhinv : ∀ (s t : unitInterval) q v, h.inv (s, q) (h.hom (t, q) (h.inv (t, q)
      (h.hom (s, q) v))) = P₁ q v := by
    intro s t q v
    have h₁ : h.hom (t, q) (h.inv (t, q) (h.hom (s, q) v)) = P₂ q (h.hom (s, q) v) :=
      h.hom_inv (t, q) _
    have h₂ : P₂ q (h.hom (s, q) v) = h.hom (s, q) v := h.proj_hom (s, q) v
    rw [h₁, h₂]
    exact h.inv_hom (s, q) v
  have hconj : ∀ (s t : unitInterval) q (M N : (V' × U' × Xt) →L[ℝ] V' × U' × Xt),
      (∀ z, M z = h.inv (s, q) (h.hom (t, q) z)) → (∀ z, N z = h.inv (t, q) (h.hom (s, q) z)) →
      ∀ c, (Af q).conj M ((Af q).conj N c) = c := by
    intro s t q M N hM hN c
    rw [Frame.conj_conj _ _ _ ((Af q).proj.prodMap (ContinuousLinearMap.id ℝ _)) _ c]
    · exact Frame.conj_eq_self _ _ (fun v u e => Prod.ext (Frame.proj_proj _ v) rfl) c
    · intro v u e
      change M ((Af q).proj (N (v, u, e)).1, (N (v, u, e)).2) = ((Af q).proj v, u, e)
      rw [← hP₁ q (N (v, u, e)), ← hP₁ q (v, u, e), hM, hN]
      have h₂ : P₁ q (h.inv (t, q) (h.hom (s, q) (v, u, e))) =
          h.inv (t, q) (h.hom (s, q) (v, u, e)) := h.proj_inv (t, q) _
      rw [h₂, hhinv]
  have hrp : ∀ q (t : ℝ) (c : E × V × S), (Af q).rot (Bf q) θ ι t (c.1, (Bf q).proj c.2.1, c.2.2) =
      (Af q).rot (Bf q) θ ι t c := fun q t c => Frame.rot_proj _ _ _ _ _ _ _ _
  have hri : ∀ q (t : ℝ) (c : E × V × S), (Af q).rotInv (Bf q) θ ι t
      ((Af q).rot (Bf q) θ ι t c) = (c.1, (Bf q).proj c.2.1, c.2.2) :=
    fun q t c => Frame.rotInv_rot _ _ _ _ _ _ _ _
  have hrr : ∀ q (t : ℝ) c, (Af q).rot (Bf q) θ ι t ((Af q).rotInv (Bf q) θ ι t c) = c :=
    fun q t c => Frame.rot_rotInv _ _ _ _ _ _
  have hαα : ∀ p c, α p (αi p c) = c := by
    rintro ⟨t, q⟩ c
    rw [hα, hαi, hrot]
    dsimp only
    rw [hconj t 0 q (Mf (t, q)) (Mi (t, q)) (hMf _) (hMi _), hri, hrp, hrr, hinvrot]
  have hiα : ∀ p c, αi p (α p c) = c := by
    rintro ⟨t, q⟩ c
    rw [hαi, hα, hrot]
    dsimp only
    rw [hri, hrp, hrr, hconj 0 t q (Mi (t, q)) (Mf (t, q)) (hMi _) (hMf _), hinvrot]
  have hMone : ∀ (t : unitInterval) q, h.inv (t, q) = h.inv (0, q) → ∀ c,
      (Af q).conj (Mf (t, q)) c = c := by
    intro t q e c
    refine Frame.conj_eq_self _ _ (fun v u z => ?_) c
    rw [hMf, e]
    dsimp only
    have h₁ : h.inv (0, q) (h.hom (0, q) ((Af q).proj v, u, z)) = P₁ q ((Af q).proj v, u, z) :=
      h.inv_hom (0, q) _
    rw [h₁, hP₁]
    exact Prod.ext (Frame.proj_proj _ v) rfl
  have hα0 : ∀ q c, α (0, q) c = c := by
    intro q c
    have h0 : θs 0 = 0 := by
      rw [hθs]
      exact zero_mul _
    rw [hα]
    dsimp only
    rw [h0, hMone 0 q rfl, hrr, hinvrot]
  have hα1 : ∀ q ∈ Y₁, ∀ t c, α (t, q) c = c := by
    intro q hq t c
    have hinv : h.inv (t, q) = h.inv (0, q) := h.inv_unique h rfl rfl (hY t q hq)
    rw [hα]
    dsimp only
    rw [hMone t q hinv, hstd q hq, hinvrot, hinvrot]
  have hαc : Continuous α ∧ Continuous αi := by
    have key : ∀ p₀ : unitInterval × Y, ContinuousAt α p₀ ∧ ContinuousAt αi p₀ := by
      intro p₀
      obtain ⟨L, h1t, h1i', h2t, h2i⟩ := hchart p₀.2
      set A₂ : unitInterval × Y → Frame E V' U' CA := fun p => (Af p.2).precomp (L p.2) with hA₂
      set B₂ : unitInterval × Y → Frame E V U CB := fun p => (Bf p.2).precomp (L p.2) with hB₂
      have hAt : ContinuousAt (fun p => (A₂ p).toFun) p₀ :=
        ContinuousAt.comp (g := fun q => ((Af q).precomp (L q)).toFun) h1t continuousAt_snd
      have hAi : ContinuousAt (fun p => (A₂ p).inv) p₀ :=
        ContinuousAt.comp (g := fun q => ((Af q).precomp (L q)).inv) h1i' continuousAt_snd
      have hBt : ContinuousAt (fun p => (B₂ p).toFun) p₀ :=
        ContinuousAt.comp (g := fun q => ((Bf q).precomp (L q)).toFun) h2t continuousAt_snd
      have hBi : ContinuousAt (fun p => (B₂ p).inv) p₀ :=
        ContinuousAt.comp (g := fun q => ((Bf q).precomp (L q)).inv) h2i continuousAt_snd
      have hτ : ContinuousAt (fun p : unitInterval × Y => θs p.1) p₀ :=
        (hθc.comp continuous_fst).continuousAt
      have h0 : ContinuousAt (fun _ : unitInterval × Y => (0 : ℝ)) p₀ := continuousAt_const
      have hpair : ∀ (p : unitInterval × Y) (s₁ s₂ : ℝ),
          ((Af p.2).rot (Bf p.2) θ ι s₁).comp ((Af p.2).rotInv (Bf p.2) θ ι s₂) =
            ((A₂ p).rot (B₂ p) θ ι s₁).comp ((A₂ p).rotInv (B₂ p) θ ι s₂) := by
        intro p s₁ s₂
        refine ContinuousLinearMap.ext fun c => ?_
        change _ = (A₂ p).rot (B₂ p) θ ι s₁ ((A₂ p).rotInv (B₂ p) θ ι s₂ c)
        rw [hA₂, hB₂, Frame.rotInv_precomp, Frame.rot_precomp, (L p.2).apply_symm_apply]
        rfl
      have hcj : ∀ (p : unitInterval × Y) (M : (V' × U' × Xt) →L[ℝ] V' × U' × Xt),
          (Af p.2).conj M = (A₂ p).conj M := fun p M =>
        (Frame.conj_precomp (Af p.2) (L p.2) M).symm
      have c₀ : ∀ τ₀ : unitInterval × Y → ℝ, ContinuousAt τ₀ p₀ →
          ContinuousAt (fun p => A₀.rot B₀ θ ι (τ₀ p)) p₀ ∧
            ContinuousAt (fun p => A₀.rotInv B₀ θ ι (τ₀ p)) p₀ := fun τ₀ hτ₀ =>
        ⟨Frame.continuousAt_rot θ ι hτ₀ continuousAt_const continuousAt_const continuousAt_const,
          Frame.continuousAt_rotInv θ ι hτ₀ continuousAt_const continuousAt_const
            continuousAt_const⟩
      have e₁ : α = fun p => (A₀.rotInv B₀ θ ι (θs p.1)).comp
          ((((A₂ p).rot (B₂ p) θ ι (θs p.1)).comp ((A₂ p).rotInv (B₂ p) θ ι 0)).comp
            (((A₂ p).conj (Mf p)).comp (A₀.rot B₀ θ ι 0))) := by
        funext p
        rw [← hpair, ← hcj]
        exact ContinuousLinearMap.ext fun c => hα p c
      have e₂ : αi = fun p => (A₀.rotInv B₀ θ ι 0).comp (((A₂ p).conj (Mi p)).comp
          ((((A₂ p).rot (B₂ p) θ ι 0).comp ((A₂ p).rotInv (B₂ p) θ ι (θs p.1))).comp
            (A₀.rot B₀ θ ι (θs p.1)))) := by
        funext p
        rw [← hpair, ← hcj]
        exact ContinuousLinearMap.ext fun c => hαi p c
      refine ⟨?_, ?_⟩
      · rw [e₁]
        exact (c₀ _ hτ).2.clm_comp (((Frame.continuousAt_rot θ ι hτ hAt hAi hBt).clm_comp
          (Frame.continuousAt_rotInv θ ι h0 hAt hAi hBi)).clm_comp
            ((Frame.continuousAt_conj hAt hAi Mf.continuous.continuousAt).clm_comp (c₀ _ h0).1))
      · rw [e₂]
        exact (c₀ _ h0).2.clm_comp ((Frame.continuousAt_conj hAt hAi
          Mi.continuous.continuousAt).clm_comp (((Frame.continuousAt_rot θ ι h0 hAt hAi
            hBt).clm_comp (Frame.continuousAt_rotInv θ ι hτ hAt hAi hBi)).clm_comp (c₀ _ hτ).1))
    exact ⟨continuous_iff_continuousAt.2 fun p => (key p).1,
      continuous_iff_continuousAt.2 fun p => (key p).2⟩
  refine ⟨⟨α, hαc.1⟩, ⟨αi, hαc.2⟩, hα0, hαα, hiα, hα1, fun q t w e => ?_⟩
  change α (1, q) _ = _
  have h1' : θs 1 = Real.pi / 2 := by
    rw [hθs]
    exact one_mul _
  obtain ⟨p, hp⟩ : ∃ p, p = h.inv (0, q) (w, e) := ⟨_, rfl⟩
  have hc : (Af q).conj (Mf (1, q)) ((Af q).ast (t, p)) =
      (Af q).rot (Bf q) θ ι 0 (t, w, e) := by
    have h₄ : (Af q).astInv ((Af q).ast (t, p)) = (t, (Af q).proj p.1, p.2.1, p.2.2) :=
      (Af q).astInv_ast t p.1 p.2.1 p.2.2
    rw [Frame.conj_apply, h₄, Frame.rot_zero]
    refine congrArg (fun z => (Af q).ast (t, z)) ?_
    change Mf (1, q) ((Af q).proj p.1, p.2) = (Af q).swInv (Bf q) θ ι (w, e)
    have h₆ : h.hom (0, q) (P₁ q p) = h.hom (0, q) p := h.hom_proj (0, q) p
    have h₇ : h.hom (0, q) p = P₂ q (w, e) := by
      rw [hp]
      exact h.hom_inv (0, q) _
    have h₈ : h.inv (1, q) (P₂ q (w, e)) = h.inv (1, q) (w, e) := h.inv_proj (1, q) _
    rw [hMf, ← hP₁ q p]
    dsimp only
    rw [h₆, h₇, h₈, h1i]
  rw [hα]
  dsimp only
  rw [← hp, hrot, hc, hri, hrp, h1']

end Alpha

section Extend

variable {Y M C : Type*} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

theorem exists_collar_extension (i : C(Y, M)) (hi : Injective i) (Col : Set M) (hCol : IsClosed Col)
    (Y₁ : Set Y) (hover : ∀ q, i q ∈ Col → q ∈ Y₁) (α αi : C(unitInterval × Y, C →L[ℝ] C))
    (h0 : ∀ q c, α (0, q) c = c) (h₁ : ∀ p c, α p (αi p c) = c) (h₂ : ∀ p c, αi p (α p c) = c)
    (h1 : ∀ q ∈ Y₁, ∀ t c, α (t, q) c = c) :
    ∃ u w : C(unitInterval × M, C →L[ℝ] C), (∀ p c, u p (w p c) = c) ∧
      (∀ p c, w p (u p c) = c) ∧ (∀ x c, u (0, x) c = c) ∧ (∀ q c, u (1, i q) c = α (1, q) c) ∧
      ∀ x ∈ Col, ∀ c, u (1, x) c = c := by
  have hie : IsClosedEmbedding i := i.continuous.isClosedEmbedding hi
  obtain ⟨A, hA⟩ : ∃ A : Set M, A = range i ∪ Col := ⟨_, rfl⟩
  have hAc : IsClosed A := by
    rw [hA]
    exact hie.isClosed_range.union hCol
  have hext : ∀ β : C(unitInterval × Y, C →L[ℝ] C), (∀ q ∈ Y₁, ∀ t c, β (t, q) c = c) →
      ∃ b : C(unitInterval × A, C →L[ℝ] C),
        (∀ t q (hq : i q ∈ A), b (t, ⟨i q, hq⟩) = β (t, q)) ∧
          ∀ t (p : A), (p : M) ∈ Col → ∀ c, b (t, p) c = c := by
    intro β hβ
    classical
    set G : unitInterval × M → C →L[ℝ] C := fun p =>
      if hp : p.2 ∈ range i then β (p.1, hp.choose) else ContinuousLinearMap.id ℝ C with hG
    have hGi : ∀ t q, G (t, i q) = β (t, q) := by
      intro t q
      have hp : i q ∈ range i := mem_range_self q
      change (if hp : i q ∈ range i then β (t, hp.choose) else ContinuousLinearMap.id ℝ C) = _
      rw [dite_eq_left hp, hi hp.choose_spec]
    have hGc : ∀ t p, p ∈ Col → G (t, p) = ContinuousLinearMap.id ℝ C := by
      intro t p hp
      by_cases hr : p ∈ range i
      · obtain ⟨q, rfl⟩ := hr
        rw [hGi]
        exact ContinuousLinearMap.ext fun c => hβ q (hover q hp) t c
      · change (if hp : p ∈ range i then β (t, hp.choose) else ContinuousLinearMap.id ℝ C) = _
        rw [dite_eq_right hr]
    have k₁ : ContinuousOn G (univ ×ˢ range i) := by
      have he : IsEmbedding (Prod.map (id : unitInterval → unitInterval) i) :=
        IsEmbedding.id.prodMap hie.isEmbedding
      have e : (univ : Set unitInterval) ×ˢ range i = Prod.map id i '' univ := by
        rw [image_univ, range_prodMap, range_id]
      rw [e, he.isInducing.continuousOn_image_iff, continuousOn_univ]
      exact β.continuous.congr fun p => (hGi p.1 p.2).symm
    have k₂ : ContinuousOn G (univ ×ˢ Col) :=
      continuousOn_const.congr fun p hp => hGc p.1 p.2 hp.2
    have k₃ : ContinuousOn G (univ ×ˢ A) := by
      rw [hA, prod_union]
      exact k₁.union_of_isClosed k₂ (isClosed_univ.prod hie.isClosed_range)
        (isClosed_univ.prod hCol)
    refine ⟨⟨fun p => G (p.1, p.2), k₃.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun p => ⟨mem_univ _, p.2.2⟩⟩, fun t q _ => hGi t q, fun t p hp c => ?_⟩
    change G (t, (p : M)) c = c
    rw [hGc t p hp]
    rfl
  have hi1 : ∀ q ∈ Y₁, ∀ t c, αi (t, q) c = c := by
    intro q hq t c
    have h := h₂ (t, q) c
    rw [h1 q hq t] at h
    exact h
  obtain ⟨a, ha, haC⟩ := hext α h1
  obtain ⟨b, hb, hbC⟩ := hext αi hi1
  have hmem : ∀ p : A, (∃ q, ∃ hq : i q ∈ A, p = ⟨i q, hq⟩) ∨ (p : M) ∈ Col := by
    rintro ⟨p, hp⟩
    have hp' := hp
    rw [hA] at hp'
    rcases hp' with ⟨q, rfl⟩ | hp'
    · exact Or.inl ⟨q, hp, rfl⟩
    · exact Or.inr hp'
  have hab : ∀ p c, a p (b p c) = c := by
    rintro ⟨t, p⟩ c
    rcases hmem p with ⟨q, hq, rfl⟩ | hp
    · rw [ha, hb, h₁]
    · rw [haC t p hp, hbC t p hp]
  have hba : ∀ p c, b p (a p c) = c := by
    rintro ⟨t, p⟩ c
    rcases hmem p with ⟨q, hq, rfl⟩ | hp
    · rw [ha, hb, h₂]
    · rw [hbC t p hp, haC t p hp]
  have ha0 : ∀ (p : A) c, a (0, p) c = c := by
    intro p c
    rcases hmem p with ⟨q, hq, rfl⟩ | hp
    · rw [ha, h0]
    · rw [haC 0 p hp]
  obtain ⟨u, w, huw, hwu, hu0, -, hu1⟩ := exists_unit_extension A hAc
    (ContinuousMap.const _ (ContinuousLinearMap.id ℝ C)) (fun _ _ => rfl) a b hab hba ha0
    (fun _ _ => rfl)
  refine ⟨u, w, huw, hwu, hu0, fun q c => ?_, fun x hx c => ?_⟩
  · have hq : i q ∈ A := by
      rw [hA]
      exact Or.inl (mem_range_self q)
    rw [hu1 ⟨i q, hq⟩ c, ha]
  · have hxA : x ∈ A := by
      rw [hA]
      exact Or.inr hx
    rw [hu1 ⟨x, hxA⟩ c, haC 1 ⟨x, hxA⟩ hx]

end Extend

section Combined

variable {Y M C₀ V'₀ V₀ : Type*} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [NormedAddCommGroup C₀] [NormedSpace ℝ C₀]
  [NormedAddCommGroup V'₀] [NormedSpace ℝ V'₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [FiniteDimensional ℝ V₀]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ U'] [FiniteDimensional ℝ V']
  [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ CA]
  [FiniteDimensional ℝ Xt] [FiniteDimensional ℝ S] [FiniteDimensional ℝ C₀]
  (Af : Y → Frame E V' U' CA) (Bf : Y → Frame E V U CB)
  (A₀ : Frame C₀ V'₀ U' CA) (B₀ : Frame C₀ V₀ U CB) (θ : S ≃L[ℝ] CA × U) (ι : Xt ≃L[ℝ] CB)

omit [FiniteDimensional ℝ U'] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ U] in
theorem exists_extended_alpha (hB₀ : B₀.proj = ContinuousLinearMap.id ℝ V₀)
    (P₁ : C(Y, (V' × U' × Xt) →L[ℝ] V' × U' × Xt)) (P₂ : C(Y, (V × S) →L[ℝ] V × S))
    (hP₁ : ∀ q z, P₁ q z = ((Af q).proj z.1, z.2))
    (h : PIso (P₁.comp (ContinuousMap.snd : C(unitInterval × Y, Y)))
      (P₂.comp ContinuousMap.snd))
    (h1i : ∀ q, h.inv (1, q) = (Af q).swInv (Bf q) θ ι)
    (Y₁ : Set Y) (hY : ∀ s, ∀ q ∈ Y₁, h.hom (s, q) = h.hom (0, q))
    (hstd : ∀ q ∈ Y₁, ∀ (s : ℝ) c,
      (Af q).rot (Bf q) θ ι s ((Af q).rotInv (Bf q) θ ι 0 c) =
        A₀.rot B₀ θ ι s (A₀.rotInv B₀ θ ι 0 c))
    (hchart : ∀ q₀, ∃ L : Y → (E ≃L[ℝ] E),
      ContinuousAt (fun q => ((Af q).precomp (L q)).toFun) q₀ ∧
      ContinuousAt (fun q => ((Af q).precomp (L q)).inv) q₀ ∧
      ContinuousAt (fun q => ((Bf q).precomp (L q)).toFun) q₀ ∧
      ContinuousAt (fun q => ((Bf q).precomp (L q)).inv) q₀)
    (i : C(Y, M)) (hi : Injective i) (Col : Set M) (hCol : IsClosed Col)
    (hover : ∀ q, i q ∈ Col → q ∈ Y₁) :
    ∃ u w : C(unitInterval × M, (C₀ × V₀ × S) →L[ℝ] C₀ × V₀ × S),
      (∀ p c, u p (w p c) = c) ∧ (∀ p c, w p (u p c) = c) ∧ (∀ x c, u (0, x) c = c) ∧
      (∀ q t w' e, u (1, i q) (A₀.rotInv B₀ θ ι 0 ((Af q).ast (t, h.inv (0, q) (w', e)))) =
        A₀.rotInv B₀ θ ι (Real.pi / 2) ((Af q).rot (Bf q) θ ι (Real.pi / 2) (t, w', e))) ∧
      ∀ x ∈ Col, ∀ c, u (1, x) c = c := by
  obtain ⟨α, αi, hα0, hαα, hiα, hα1, hαf⟩ := exists_alpha Af Bf A₀ B₀ θ ι hB₀ P₁ P₂ hP₁ h h1i
    Y₁ hY hstd hchart
  obtain ⟨u, w, huw, hwu, hu0, hui, huC⟩ := exists_collar_extension i hi Col hCol Y₁ hover α αi
    hα0 hαα hiα hα1
  exact ⟨u, w, huw, hwu, hu0, fun q t w' e => (hui q _).trans (hαf q t w' e), huC⟩

end Combined

end Novikov.WallSurgery.Tori
