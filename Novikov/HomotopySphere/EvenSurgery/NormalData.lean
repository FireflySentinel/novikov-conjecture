module

public import Novikov.HomotopySphere.EvenSurgery.Spheres
public import Novikov.HomotopySphere.Framed.Parallelizable.TubeEmbedding

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney (Ambient)
open Framed (HasFrame IsFrameOf normalProjection tangentPart leftInverseMap)

universe u

structure NormalData (n j : ℕ) (V : Type u) [TopologicalSpace V] [T2Space V]
    [SecondCountableTopology V] [ChartedSpace (Fin (n + 1) → ℝ) V]
    [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V] where
  ambient : Ambient (Fin (n + 1) → ℝ) V
  lift : C(HandleSphere (j + 2), V)
  smooth_lift : ContMDiff (𝓡 (j + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ lift
  injective_lift : Injective lift
  injective_mfderiv_lift : ∀ s, Injective (mfderiv (𝓡 (j + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) lift s)

namespace NormalData

variable {n j : ℕ} {V : Type u} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
  [ChartedSpace (Fin (n + 1) → ℝ) V] [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V]
  (D : NormalData n j V)

def immersion (s : HandleSphere (j + 2)) : EuclideanSpace ℝ (Fin D.ambient.N) :=
  D.ambient.e (D.lift s)

theorem contMDiff_immersion :
    ContMDiff (𝓡 (j + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) ∞ D.immersion :=
  D.ambient.contMDiff.comp D.smooth_lift

theorem mfderiv_immersion (s : HandleSphere (j + 2)) (v : EuclideanSpace ℝ (Fin (j + 1))) :
    (show EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N) from
      mfderiv (𝓡 (j + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) D.immersion s) v =
    (show (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N) from
      mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) D.ambient.e
        (D.lift s))
      ((show EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] (Fin (n + 1) → ℝ) from
        mfderiv (𝓡 (j + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) D.lift s) v) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  exact DFunLike.congr_fun (mfderiv_comp s (D.ambient.contMDiff.mdifferentiableAt hne)
    ((D.smooth_lift s).mdifferentiableAt hne)) v

theorem injective_immersion (s : HandleSphere (j + 2))
    (v : EuclideanSpace ℝ (Fin (j + 1)))
    (hv : mfderiv (𝓡 (j + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) D.immersion s v = 0) :
    v = 0 := by
  refine D.injective_mfderiv_lift s (Eq.trans ?_ (map_zero _).symm)
  refine D.ambient.injective_mfderiv (D.lift s) (Eq.trans ?_ (map_zero _).symm)
  exact (D.mfderiv_immersion s v).symm.trans hv

def normal (s : HandleSphere (j + 2)) :
    EuclideanSpace ℝ (Fin D.ambient.N) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N) :=
  D.ambient.proj (D.lift s) - (ContinuousLinearMap.id ℝ _ -
    normalProjection (𝓡 (j + 1)) D.immersion s)

theorem continuous_normal : Continuous D.normal := by
  have h₁ : Continuous fun s => D.ambient.proj (D.lift s) :=
    D.ambient.contMDiff_proj.continuous.comp D.lift.continuous
  exact h₁.sub (continuous_const.sub (Framed.continuous_normalProjection (𝓡 (j + 1))
    D.contMDiff_immersion D.injective_immersion))

theorem mfderiv_mem_tangent (s : HandleSphere (j + 2)) (v : EuclideanSpace ℝ (Fin (j + 1))) :
    (show EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N) from
      mfderiv (𝓡 (j + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) D.immersion s) v ∈
      D.ambient.tangent (D.lift s) := by
  rw [D.mfderiv_immersion]
  exact ⟨_, rfl⟩

theorem proj_apply_of_mem (s : HandleSphere (j + 2)) {w : EuclideanSpace ℝ (Fin D.ambient.N)}
    (hw : w ∈ D.ambient.tangent (D.lift s)) : D.ambient.proj (D.lift s) w = w :=
  Submodule.starProjection_eq_self_iff.2 hw

theorem tangential_mem (s : HandleSphere (j + 2)) (w : EuclideanSpace ℝ (Fin D.ambient.N)) :
    w - normalProjection (𝓡 (j + 1)) D.immersion s w ∈ D.ambient.tangent (D.lift s) := by
  rw [← Framed.mfderiv_tangentPart]
  exact D.mfderiv_mem_tangent s _

theorem normalProjection_mem (s : HandleSphere (j + 2))
    {w : EuclideanSpace ℝ (Fin D.ambient.N)} (hw : w ∈ D.ambient.tangent (D.lift s)) :
    normalProjection (𝓡 (j + 1)) D.immersion s w ∈ D.ambient.tangent (D.lift s) := by
  have h := sub_mem hw (D.tangential_mem s w)
  rwa [sub_sub_cancel] at h

theorem normal_apply_of_mem (s : HandleSphere (j + 2)) {w : EuclideanSpace ℝ (Fin D.ambient.N)}
    (hw : w ∈ D.ambient.tangent (D.lift s)) :
    D.normal s w = normalProjection (𝓡 (j + 1)) D.immersion s w := by
  change D.ambient.proj (D.lift s) w -
    (w - normalProjection (𝓡 (j + 1)) D.immersion s w) = _
  rw [D.proj_apply_of_mem s hw, sub_sub_cancel]

theorem normal_apply (s : HandleSphere (j + 2)) (w : EuclideanSpace ℝ (Fin D.ambient.N)) :
    D.normal s w = normalProjection (𝓡 (j + 1)) D.immersion s (D.ambient.proj (D.lift s) w) := by
  have hmem : D.ambient.proj (D.lift s) w ∈ D.ambient.tangent (D.lift s) :=
    Submodule.starProjection_apply_mem _ w
  rw [← D.normal_apply_of_mem s hmem]
  have hQ : ∀ z, z - normalProjection (𝓡 (j + 1)) D.immersion s z =
      (LinearMap.range (Framed.derivativeMap (𝓡 (j + 1)) D.immersion s).toLinearMap).starProjection
        z := fun z => by
    rw [Framed.starProjection_range_eq
      (Framed.injective_derivativeMap (𝓡 (j + 1)) D.injective_immersion s)]
    exact sub_sub_cancel z _
  have hle : LinearMap.range (Framed.derivativeMap (𝓡 (j + 1)) D.immersion s).toLinearMap ≤
      D.ambient.tangent (D.lift s) := by
    rintro _ ⟨a, rfl⟩
    exact D.mfderiv_mem_tangent s _
  have key : (LinearMap.range
      (Framed.derivativeMap (𝓡 (j + 1)) D.immersion s).toLinearMap).starProjection
        (D.ambient.proj (D.lift s) w) =
      (LinearMap.range
        (Framed.derivativeMap (𝓡 (j + 1)) D.immersion s).toLinearMap).starProjection w :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hle) w
  have hPP : D.ambient.proj (D.lift s) (D.ambient.proj (D.lift s) w) =
      D.ambient.proj (D.lift s) w := D.proj_apply_of_mem s hmem
  change D.ambient.proj (D.lift s) w - (w - normalProjection (𝓡 (j + 1)) D.immersion s w) =
    D.ambient.proj (D.lift s) (D.ambient.proj (D.lift s) w) -
      (D.ambient.proj (D.lift s) w - normalProjection (𝓡 (j + 1)) D.immersion s
        (D.ambient.proj (D.lift s) w))
  rw [hPP, hQ, hQ, key]

theorem normal_mem (s : HandleSphere (j + 2)) (w : EuclideanSpace ℝ (Fin D.ambient.N)) :
    D.normal s w ∈ D.ambient.tangent (D.lift s) := by
  rw [D.normal_apply]
  exact D.normalProjection_mem s (Submodule.starProjection_apply_mem _ w)

theorem normalProjection_normal (s : HandleSphere (j + 2))
    (w : EuclideanSpace ℝ (Fin D.ambient.N)) :
    normalProjection (𝓡 (j + 1)) D.immersion s (D.normal s w) = D.normal s w := by
  rw [D.normal_apply]
  exact DFunLike.congr_fun (Framed.normalProjection_idem (𝓡 (j + 1)) D.injective_immersion s) _

theorem normal_idem (s : HandleSphere (j + 2)) : D.normal s * D.normal s = D.normal s := by
  refine ContinuousLinearMap.ext fun w => ?_
  change D.normal s (D.normal s w) = D.normal s w
  rw [D.normal_apply_of_mem s (D.normal_mem s w), D.normalProjection_normal]

theorem hasFrame_normal_prod {r : ℕ} (hn : j + 1 + (j + 1) = n + 1)
    (hT : HasFrame (EuclideanSpace ℝ (Fin (n + 1 + r)))
      fun s => (D.ambient.proj (D.lift s)).prodMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r)))) :
    HasFrame (EuclideanSpace ℝ (Fin (j + 2)))
      fun s => (D.normal s).prodMap (ContinuousLinearMap.id ℝ ℝ) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have : Nonempty (HandleSphere (j + 2)) :=
    ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (j + 2))) = j + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨T', hT⟩ := hT
  set T : HandleSphere (j + 2) → EuclideanSpace ℝ (Fin (n + 1 + r)) →L[ℝ]
      EuclideanSpace ℝ (Fin D.ambient.N) := fun s =>
    (ContinuousLinearMap.fst ℝ _ (EuclideanSpace ℝ (Fin r))).comp (T' s) with hTdef
  set R : HandleSphere (j + 2) → EuclideanSpace ℝ (Fin (n + 1 + r)) →L[ℝ]
      EuclideanSpace ℝ (Fin r) := fun s =>
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin D.ambient.N)) _).comp (T' s) with hRdef
  have hTc : Continuous T := continuous_const.clm_comp hT.continuous
  have hRc : Continuous R := continuous_const.clm_comp hT.continuous
  have hTmem (s) (y : EuclideanSpace ℝ (Fin (n + 1 + r))) :
      T s y ∈ D.ambient.tangent (D.lift s) := by
    have h : T' s y ∈ range ((D.ambient.proj (D.lift s)).prodMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r)))) := hT.range_eq s ▸ mem_range_self y
    obtain ⟨z, hz⟩ := h
    change (T' s y).1 ∈ _
    rw [← hz]
    exact Submodule.starProjection_apply_mem _ z.1
  have hTsurj (s) (w) (hw : w ∈ D.ambient.tangent (D.lift s)) (b : EuclideanSpace ℝ (Fin r)) :
      ∃ y, T s y = w ∧ R s y = b := by
    have h : (w, b) ∈ range (T' s) := (hT.range_eq s).symm ▸
      ⟨(w, b), Prod.ext (D.proj_apply_of_mem s hw) rfl⟩
    obtain ⟨y, hy⟩ := h
    exact ⟨y, congrArg Prod.fst hy, congrArg Prod.snd hy⟩
  set τ : HandleSphere (j + 2) → EuclideanSpace ℝ (Fin D.ambient.N) →
      EuclideanSpace ℝ (Fin (j + 1)) := fun s w => tangentPart (𝓡 (j + 1)) D.immersion s w with hτ
  set d : HandleSphere (j + 2) →
      EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (j + 2)) := fun s =>
    mvfderiv (𝓡 (j + 1)) ((↑) : HandleSphere (j + 2) → EuclideanSpace ℝ (Fin (j + 2))) s with hd
  have hdinj (s) : Injective (d s) := injective_mvfderiv_subtypeVal_sphere (n := j + 1) s
  have hdrange (s : HandleSphere (j + 2)) : (LinearMap.range (d s).toLinearMap) =
      (ℝ ∙ (s : EuclideanSpace ℝ (Fin (j + 2))))ᗮ := range_mvfderiv_subtypeVal (n := j + 1) s
  have hdperp (s : HandleSphere (j + 2)) (v) :
      ⟪(s : EuclideanSpace ℝ (Fin (j + 2))), d s v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hdrange s ▸ LinearMap.mem_range_self _ v)
  have hs1 (s : HandleSphere (j + 2)) :
      ⟪(s : EuclideanSpace ℝ (Fin (j + 2))), (s : EuclideanSpace ℝ (Fin (j + 2)))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 s.2, one_pow]
  have hτc (y : EuclideanSpace ℝ (Fin (n + 1 + r))) : Continuous fun s => d s (τ s (T s y)) := by
    have h₁ : Continuous fun s => (⟨s, τ s (T s y)⟩ : TangentBundle (𝓡 (j + 1))
        (HandleSphere (j + 2))) :=
      (Framed.continuous_tangentPart (𝓡 (j + 1)) D.contMDiff_immersion
        D.injective_immersion).comp
        (continuous_id.prodMk (hTc.clm_apply continuous_const))
    have h₂ := (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (j + 2))) (n := j + 1)
      (m := ∞)).continuous_tangentMap (mod_cast le_top)
    exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin (j + 2)))).continuous.comp (h₂.comp h₁))
  have hτlin (s) : ∃ L : EuclideanSpace ℝ (Fin D.ambient.N) →L[ℝ] EuclideanSpace ℝ (Fin (j + 1)),
      ∀ w, L w = τ s w :=
    ⟨(Framed.coordinates (EuclideanSpace ℝ (Fin (j + 1)))).toContinuousLinearMap.comp
        (leftInverseMap (Framed.derivativeMap (𝓡 (j + 1)) D.immersion s)), fun _ => rfl⟩
  choose L hL using hτlin
  set B : HandleSphere (j + 2) → (EuclideanSpace ℝ (Fin (n + 1 + r)) × ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin D.ambient.N) × EuclideanSpace ℝ (Fin r)) ×
        EuclideanSpace ℝ (Fin (j + 2)) := fun s =>
    (((D.normal s).comp ((T s).comp (ContinuousLinearMap.fst ℝ _ ℝ))).prod
      ((R s).comp (ContinuousLinearMap.fst ℝ _ ℝ))).prod
      (((d s).comp ((L s).comp ((T s).comp (ContinuousLinearMap.fst ℝ _ ℝ)))) +
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1 + r))) ℝ).smulRight
          (s : EuclideanSpace ℝ (Fin (j + 2)))) with hB
  have hBapp (s) (p : EuclideanSpace ℝ (Fin (n + 1 + r)) × ℝ) : B s p =
      ((D.normal s (T s p.1), R s p.1),
        d s (τ s (T s p.1)) + p.2 • (s : EuclideanSpace ℝ (Fin (j + 2)))) := by
    rw [← hL]
    rfl
  have hBc : Continuous B := by
    refine continuous_clm_apply.2 fun p => ?_
    simp only [hBapp]
    exact ((D.continuous_normal.clm_apply (hTc.clm_apply continuous_const)).prodMk
      (hRc.clm_apply continuous_const)).prodMk
      ((hτc p.1).add (continuous_subtype_val.const_smul p.2))
  have hfr : HasFrame (EuclideanSpace ℝ (Fin (n + 1 + r)) × ℝ) fun s =>
      ((D.normal s).prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r)))).prodMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (j + 2)))) := by
    refine ⟨B, hBc, fun s => ?_, fun s => ?_⟩
    · refine (injective_iff_map_eq_zero (B s)).2 fun p hp => ?_
      rw [hBapp, Prod.mk_eq_zero, Prod.mk_eq_zero] at hp
      obtain ⟨⟨h1, h0⟩, h2⟩ := hp
      have h3 : p.2 = 0 := by
        have := congrArg (fun z => ⟪(s : EuclideanSpace ℝ (Fin (j + 2))), z⟫) h2
        simpa only [inner_add_right, hdperp, zero_add, real_inner_smul_right, hs1, mul_one,
          inner_zero_right] using this
      rw [h3, zero_smul, add_zero] at h2
      have h4 : τ s (T s p.1) = 0 := hdinj s (h2.trans (map_zero _).symm)
      have h5 : normalProjection (𝓡 (j + 1)) D.immersion s (T s p.1) = T s p.1 := by
        have h := Framed.mfderiv_tangentPart (𝓡 (j + 1)) (j := D.immersion) s (T s p.1)
        change tangentPart (𝓡 (j + 1)) D.immersion s (T s p.1) = 0 at h4
        rw [h4, map_zero] at h
        exact (sub_eq_zero.1 h.symm).symm
      rw [D.normal_apply_of_mem s (hTmem s p.1), h5] at h1
      have h6 : T' s p.1 = 0 := Prod.ext h1 h0
      exact Prod.ext (hT.injective s (h6.trans (map_zero _).symm)) h3
    · apply Subset.antisymm
      · rintro _ ⟨p, rfl⟩
        rw [hBapp]
        refine ⟨((D.normal s (T s p.1), R s p.1),
          d s (τ s (T s p.1)) + p.2 • (s : EuclideanSpace ℝ (Fin (j + 2)))),
            Prod.ext (Prod.ext ?_ rfl) rfl⟩
        exact DFunLike.congr_fun (D.normal_idem s) (T s p.1)
      · rintro _ ⟨⟨⟨a, b⟩, z⟩, rfl⟩
        set t : ℝ := ⟪(s : EuclideanSpace ℝ (Fin (j + 2))), z⟫ with ht
        have hz : z - t • (s : EuclideanSpace ℝ (Fin (j + 2))) ∈
            LinearMap.range (d s).toLinearMap := by
          rw [hdrange, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
            real_inner_smul_right, hs1, mul_one, ← ht, sub_self]
        obtain ⟨v, hv⟩ := hz
        set q : EuclideanSpace ℝ (Fin D.ambient.N) :=
          (show EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N) from
            mfderiv (𝓡 (j + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) D.immersion s) v with hq
        have hqm : q ∈ D.ambient.tangent (D.lift s) := D.mfderiv_mem_tangent s v
        have haN : D.normal s (D.normal s a) = D.normal s a :=
          DFunLike.congr_fun (D.normal_idem s) a
        obtain ⟨y, hy, hyb⟩ := hTsurj s (D.normal s a + q) (add_mem (D.normal_mem s a) hqm) b
        have hNq : D.normal s q = 0 := by
          rw [D.normal_apply_of_mem s hqm]
          exact Framed.normalProjection_mfderiv (𝓡 (j + 1)) D.injective_immersion s v
        have hτq : τ s (D.normal s a + q) = v := by
          have h₁ : τ s (D.normal s a) = 0 := by
            have h := Framed.mfderiv_tangentPart (𝓡 (j + 1)) (j := D.immersion) s (D.normal s a)
            rw [D.normalProjection_normal, sub_self] at h
            exact D.injective_immersion s _ h
          have h₂ : τ s q = v :=
            Framed.tangentPart_mfderiv (𝓡 (j + 1)) D.injective_immersion s v
          rw [← hL, map_add, hL, hL, h₁, h₂, zero_add]
        refine ⟨(y, t), ?_⟩
        rw [hBapp]
        refine Prod.ext (Prod.ext ?_ hyb) ?_
        · change D.normal s (T s y) = D.normal s a
          rw [hy, map_add, haN, hNq, add_zero]
        · change d s (τ s (T s y)) + t • (s : EuclideanSpace ℝ (Fin (j + 2))) = z
          have hv' : d s v = z - t • (s : EuclideanSpace ℝ (Fin (j + 2))) := hv
          rw [hy, hτq, hv', sub_add_cancel]
  let e₁ : EuclideanSpace ℝ (Fin (j + 2)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin (j + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, finrank_prod, finrank_self, finrank_euclideanSpace_fin]
      omega)
  let e₂ : (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin (j + 1))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (j + 1 + r)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, finrank_prod, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, add_comm])
  let g : ((EuclideanSpace ℝ (Fin D.ambient.N) × EuclideanSpace ℝ (Fin r)) ×
        EuclideanSpace ℝ (Fin (j + 2))) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin D.ambient.N) × ℝ) × EuclideanSpace ℝ (Fin (j + 1 + r)) :=
    (((ContinuousLinearEquiv.refl ℝ _).prodCongr e₁).trans
      (ContinuousLinearEquiv.prodProdProdComm ℝ _ _ _ _)).trans
        ((ContinuousLinearEquiv.refl ℝ _).prodCongr e₂)
  let h : EuclideanSpace ℝ (Fin (j + 2 + (j + 1 + r))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1 + r)) × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, finrank_prod, finrank_euclideanSpace_fin, finrank_self]
      omega)
  refine Framed.hasFrame_of_hasFrame_prod_euclidean (X := HandleSphere (j + 2)) (𝓡 (j + 1))
    (k := j + 2) (by rw [finrank_euclideanSpace_fin]; omega) (j + 1 + r)
    (fun s => (D.normal s).prodMap (ContinuousLinearMap.id ℝ ℝ)) (fun s => ?_) ?_
  · exact ContinuousLinearMap.ext fun p => Prod.ext (DFunLike.congr_fun (D.normal_idem s) p.1) rfl
  · exact Framed.HasFrame.conj g h (fun _ _ => rfl) hfr

end NormalData

end Novikov.HomotopySphere.EvenSurgery
