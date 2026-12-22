module

public import Novikov.HomotopySphere.EvenSurgery.Closing.LevelAlgebra
public import Novikov.HomotopySphere.EvenSurgery.Plumbing.Bounding

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere)
open WallSurgery.Normal (ProjectionBundle StableFraming)

theorem exists_framed_level (s k : ℕ) (hs : 0 < s) (hk : s < k)
    (M : OrientedHomotopySphere.{0} s)
    (e : M.space ≃ₘ⟮closedModel s, 𝓡 s⟯ HandleSphere (s + 1))
    (b : C(HandleSphere (s + 1), Rotations (k + 1))) (hb : IsSmoothRotationMap b)
    (null : (collapseMap b).HomotopicRel (ContinuousMap.const _ OnePoint.infty)
      {(OnePoint.infty : Ambient s k)}) :
    ∃ (V : CompactManifold.{0} (manifoldModel (s + 1)))
      (β : BoundaryParametrization M.toCompactManifold V), IsParallelizable V ∧
      ConnectedSpace V ∧ ∃ (F : StableFraming (manifoldModel (s + 1)) (nullBundle V) (k + 1))
        (ν : (u : HandleSphere (s + 1)) → TangentSpace (manifoldModel (s + 1)) (β (e.symm u)))
        (φ : V → ℝ),
        IsTransverse (fun u => β (e.symm u)) ν ∧
        MatrixEquivalent (boundaryMatrix F (fun u => β (e.symm u)) ν)
          (fun u => blockDiag (s + 1) (k + 1) (b u : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) ∧
        ContMDiff (manifoldModel (s + 1)) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ y, 0 ≤ φ y) ∧
        (∀ u, φ (β (e.symm u)) = 0) ∧
        ∀ u, (show ℝ from mfderiv (manifoldModel (s + 1)) 𝓘(ℝ, ℝ) φ (β (e.symm u)) (ν u)) = 1 := by
  obtain ⟨S, r, hS, cls⟩ := exists_twisted_framedEmbedding hs hk M e b hb null
  have : NeZero s := ⟨hs.ne'⟩
  obtain ⟨R, V, β, h, hV, hβ, height, ε, ε0, collar, connected, hj, hji⟩ :=
    exists_boundingLevel (show 1 ≤ s from hs) (show s < k + 1 by omega) M S cls
  refine ⟨V, β, hV, h.symm.surjective.connectedSpace h.symm.continuous, ?_⟩
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let j : V → (Fin (s + (k + 1) + 1) → ℝ) := fun y => (h y).1
  let A : V → (Fin (s + (k + 1) + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) := fun y => fderiv ℝ R.map (j y)
  have carrier (y : V) : j y ∈ R.dom ∧ R.map (j y) = 0 ∧ 0 ≤ R.height (j y) := (h y).2
  let dj : V → (Fin (s + 1) → ℝ) →L[ℝ] (Fin (s + (k + 1) + 1) → ℝ) := fun y =>
    mfderiv (manifoldModel (s + 1)) 𝓘(ℝ, Fin (s + (k + 1) + 1) → ℝ) j y
  have hj' : ContMDiff (manifoldModel (s + 1)) 𝓘(ℝ, Fin (s + (k + 1) + 1) → ℝ) ∞ j := hj
  have djInj (y : V) : Injective (dj y) := hji y
  have zero (y : V) (v : Fin (s + 1) → ℝ) : A y (dj y v) = 0 := by
    have hd : MDifferentiableAt 𝓘(ℝ, Fin (s + (k + 1) + 1) → ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) R.map
        (j y) :=
      ((R.contDiffAt_map (carrier y).1).differentiableAt h1).mdifferentiableAt
    have c := mfderiv_comp y hd (hj'.mdifferentiableAt h1)
    have const : R.map ∘ j = fun _ => 0 := funext fun z => (carrier z).2.1
    rw [const, mfderiv_const, mfderiv_eq_fderiv] at c
    exact (DFunLike.congr_fun c v).symm
  have Asurj (y : V) : Surjective (A y) :=
    R.surjective_fderiv _ (carrier y).1 (carrier y).2.1 (carrier y).2.2
  let Am (y : V) : Matrix (Fin (k + 1)) (Fin (s + (k + 1) + 1)) ℝ :=
    LinearMap.toMatrix' (A y).toLinearMap
  have AmVec (y : V) (z : Fin (s + (k + 1) + 1) → ℝ) : Am y *ᵥ z = A y z :=
    LinearMap.toMatrix'_mulVec _ _
  have gram (y : V) : (Am y * (Am y)ᵀ).det ≠ 0 := by
    intro hd
    obtain ⟨w, w0, hw⟩ := exists_mulVec_eq_zero_iff.mpr hd
    have zt : (Am y)ᵀ *ᵥ w = 0 := by
      have q : ((Am y)ᵀ *ᵥ w) ⬝ᵥ ((Am y)ᵀ *ᵥ w) = 0 := by
        rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hw, zero_dotProduct]
      exact dotProduct_self_eq_zero.mp q
    refine w0 (dotProduct_self_eq_zero.mp ?_)
    obtain ⟨z, hz⟩ := Asurj y w
    have e : w = Am y *ᵥ z := (AmVec y z ▸ hz).symm
    conv_lhs => arg 2; rw [e]
    rw [dotProduct_mulVec, ← mulVec_transpose, zt, zero_dotProduct]
  let Nm (y : V) : Matrix (Fin (s + (k + 1) + 1)) (Fin (k + 1)) ℝ :=
    (Am y)ᵀ * (Am y * (Am y)ᵀ)⁻¹
  have Nright (y : V) (w : Fin (k + 1) → ℝ) : A y (Nm y *ᵥ w) = w := by
    rw [← AmVec, mulVec_mulVec]
    change (Am y * ((Am y)ᵀ * (Am y * (Am y)ᵀ)⁻¹)) *ᵥ w = w
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ (Ne.isUnit (gram y)), one_mulVec]
  have Acont : Continuous Am := by
    have a : Continuous A := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      have c : ContinuousAt (fderiv ℝ R.map) (j y) :=
        ((R.contDiffAt_map (carrier y).1).fderiv_right (m := ∞) (by simp)).continuousAt
      exact c.comp hj'.continuous.continuousAt
    refine continuous_matrix fun a' i => ?_
    exact (continuous_apply a').comp (a.clm_apply continuous_const)
  have Ncont : Continuous Nm := by
    have G : Continuous fun y => Am y * (Am y)ᵀ := Acont.matrix_mul Acont.matrix_transpose
    have inv : Continuous fun y => (Am y * (Am y)ᵀ)⁻¹ := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (G.matrix_det.inv₀ gram).smul G.matrix_adjugate
    exact Acont.matrix_transpose.matrix_mul inv
  have dimk : (s + 1) + (k + 1) = s + (k + 1) + 1 := by omega
  let J : (Fin (s + (k + 1) + 1) → ℝ) ≃ₗ[ℝ] (Fin (s + 1) → ℝ) × (Fin (k + 1) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr dimk)).trans
      (WallSurgery.Normal.appendStab (s + 1) (k + 1)).symm.toLinearEquiv
  have ap (a : Fin (s + 1) → ℝ) (b' : Fin (k + 1) → ℝ) :
      WallSurgery.Normal.appendStab (s + 1) (k + 1) (a, b') = Fin.append a b' := by
    funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [Fin.append_left]
      change Sum.elim a b' (finSumFinEquiv.symm (Fin.castAdd (k + 1) l)) = a l
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
    · rw [Fin.append_right]
      change Sum.elim a b' (finSumFinEquiv.symm (Fin.natAdd (s + 1) l)) = b' l
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
  have Japp (x : Fin (s + (k + 1) + 1) → ℝ) :
      Fin.append (J x).1 (J x).2 = x ∘ Fin.cast dimk :=
    (ap _ _).symm.trans ((WallSurgery.Normal.appendStab (s + 1) (k + 1)).apply_symm_apply
      (x ∘ Fin.cast dimk))
  have solve (y : V) (N : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (s + (k + 1) + 1) → ℝ))
      (hN : ∀ w, A y (N w) = w) (v : Fin (s + 1) → ℝ) (w : Fin (k + 1) → ℝ)
      (q : dj y v + N w = 0) : v = 0 ∧ w = 0 := by
    have w0 : w = 0 := by
      have := congrArg (A y) q
      rwa [map_add, zero, zero_add, hN, map_zero] at this
    subst w0
    rw [map_zero, add_zero] at q
    exact ⟨djInj y (q.trans (map_zero (dj y)).symm), rfl⟩
  have onto (y : V) (x : Fin (s + (k + 1) + 1) → ℝ) :
      ∃ (v : Fin (s + 1) → ℝ) (w : Fin (k + 1) → ℝ), dj y v + Nm y *ᵥ w = x := by
    let T : ((Fin (s + 1) → ℝ) × (Fin (k + 1) → ℝ)) →ₗ[ℝ] (Fin (s + (k + 1) + 1) → ℝ) :=
      (dj y).toLinearMap ∘ₗ LinearMap.fst ℝ _ _ + (Nm y).mulVecLin ∘ₗ LinearMap.snd ℝ _ _
    have Ti : Injective T := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro p hp
      obtain ⟨a, b'⟩ := solve y (Nm y).mulVecLin (Nright y) p.1 p.2 hp
      exact Prod.ext a b'
    have dims : finrank ℝ ((Fin (s + 1) → ℝ) × (Fin (k + 1) → ℝ)) =
        finrank ℝ (Fin (s + (k + 1) + 1) → ℝ) := by
      rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun, dimk]
    obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp Ti x
    exact ⟨p.1, p.2, hp⟩
  have djc : Continuous fun p : TangentBundle (manifoldModel (s + 1)) V =>
      (show Fin (s + (k + 1) + 1) → ℝ from dj p.proj p.2) := by
    have t := hj'.continuous_tangentMap (by simp)
    exact (continuous_snd.comp ((tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, Fin (s + (k + 1) + 1) → ℝ)).continuous.comp t))
  let frame (y : V) : ((Fin (s + 1) → ℝ) × (Fin 0 → ℝ) × (Fin (k + 1) → ℝ)) →L[ℝ]
      (Fin (s + 1) → ℝ) × (Fin 0 → ℝ) × (Fin (k + 1) → ℝ) :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.prod (LinearMap.fst ℝ _ _ ∘ₗ J.toLinearMap)
        (LinearMap.prod 0 (LinearMap.snd ℝ _ _ ∘ₗ J.toLinearMap))) ∘ₗ
        ((dj y).toLinearMap ∘ₗ LinearMap.fst ℝ _ _ +
          (Nm y).mulVecLin ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _))
  have frameEq (y : V) (p : (Fin (s + 1) → ℝ) × (Fin 0 → ℝ) × (Fin (k + 1) → ℝ)) :
      frame y p = ((J (dj y p.1 + Nm y *ᵥ p.2.2)).1, 0, (J (dj y p.1 + Nm y *ᵥ p.2.2)).2) := rfl
  let F : StableFraming (manifoldModel (s + 1)) (nullBundle V) (k + 1) :=
    { toFun := frame
      continuous := by
        have inner : Continuous fun p : TangentBundle (manifoldModel (s + 1)) V ×
            (Fin 0 → ℝ) × (Fin (k + 1) → ℝ) =>
            J ((show Fin (s + (k + 1) + 1) → ℝ from dj p.1.proj p.1.2) + Nm p.1.proj *ᵥ p.2.2) := by
          refine (LinearMap.continuous_of_finiteDimensional J.toLinearMap).comp
            ((djc.comp continuous_fst).add ?_)
          exact (Ncont.comp ((FiberBundle.continuous_proj (Fin (s + 1) → ℝ)
            (TangentSpace (manifoldModel (s + 1)) : V → Type _)).comp
              continuous_fst)).matrix_mulVec (continuous_snd.comp continuous_snd)
        exact (continuous_fst.comp inner).prodMk
          (continuous_const.prodMk (continuous_snd.comp inner))
      apply_proj := fun y v w u => by
        have e : (nullBundle V).proj y w = w := funext fun i => i.elim0
        rw [e]
      bijOn := fun y => by
        have fixed (p : (Fin (s + 1) → ℝ) × (Fin 0 → ℝ) × (Fin (k + 1) → ℝ)) :
            (nullBundle V).proj y p.2.1 = p.2.1 := funext fun i => i.elim0
        refine ⟨fun _ _ => mem_univ _, fun p _ q _ e => ?_, fun z _ => ?_⟩
        · obtain ⟨e1, e2⟩ := Prod.ext_iff.mp
            ((frameEq y p).symm.trans (e.trans (frameEq y q)))
          have eq : dj y p.1 + Nm y *ᵥ p.2.2 = dj y q.1 + Nm y *ᵥ q.2.2 :=
            J.injective (Prod.ext e1 (Prod.ext_iff.mp e2).2)
          let a1 : Fin (s + 1) → ℝ := p.1
          let a2 : Fin (s + 1) → ℝ := q.1
          have d : dj y (a1 - a2) + (Nm y).mulVecLin (p.2.2 - q.2.2) = 0 := by
            refine (congrArg₂ (· + ·) (map_sub (dj y) a1 a2)
              (map_sub (Nm y).mulVecLin p.2.2 q.2.2)).trans ?_
            change dj y a1 - dj y a2 + (Nm y *ᵥ p.2.2 - Nm y *ᵥ q.2.2) = 0
            rw [sub_add_sub_comm, show dj y a1 + Nm y *ᵥ p.2.2 = dj y a2 + Nm y *ᵥ q.2.2 from eq,
              sub_self]
          obtain ⟨a, b'⟩ := solve y (Nm y).mulVecLin (Nright y) _ _ d
          exact Prod.ext (sub_eq_zero.mp a)
            (Prod.ext (funext fun i => i.elim0) (sub_eq_zero.mp b'))
        · obtain ⟨v, w, e⟩ := onto y (J.symm (z.1, z.2.2))
          refine ⟨(v, 0, w), fixed _, ?_⟩
          change frame y (v, 0, w) = z
          rw [frameEq, e, J.apply_symm_apply]
          exact Prod.ext rfl (Prod.ext (funext fun i => i.elim0) rfl) }
  set i : HandleSphere (s + 1) → V := fun u => β (e.symm u) with hi
  have βs : ContMDiff (closedModel s) (manifoldModel (s + 1)) ∞ β.toFun :=
    β.isSmoothEmbedding.contMDiff
  have ismooth : ContMDiff (𝓡 s) (manifoldModel (s + 1)) ∞ i := βs.comp e.symm.contMDiff
  set C : (Fin (s + (k + 1)) → ℝ) → (Fin (s + (k + 1)) → ℝ) :=
    cubeCoords (s + (k + 1)) with hC
  let σ : EuclideanSpace ℝ (Fin (s + 1)) →L[ℝ] (Fin (s + (k + 1)) → ℝ) :=
    joinL s k ∘L ContinuousLinearMap.inl ℝ _ _
  let consL : (Fin (s + (k + 1)) → ℝ) →L[ℝ] (Fin (s + (k + 1) + 1) → ℝ) :=
    consZeroL (s + (k + 1))
  have cube0 (x : M.space) : S.cubeTube (x, 0) =
      C (σ (e x : EuclideanSpace ℝ (Fin (s + 1)))) := by
    change C (S.tube (x, 0)) = _
    rw [hS (x, 0)]
    refine congrArg C ?_
    change sphereJoin s k (Real.exp (((b (e x) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ
      r 0) 0) • (e x : EuclideanSpace ℝ (Fin (s + 1))))
        (Fin.tail ((b (e x) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ r 0)) = _
    rw [map_zero, mulVec_zero, Pi.zero_apply, Real.exp_zero, one_smul]
    rfl
  have ji (u : HandleSphere (s + 1)) :
      j (i u) = consL (C (σ (u : EuclideanSpace ℝ (Fin (s + 1))))) := by
    refine (hβ (e.symm u)).trans ?_
    rw [cube0, e.apply_symm_apply]
    rfl
  let normal : HandleSphere (s + 1) → EuclideanSpace ℝ (Fin (s + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (s + 1)) := fun u => normalPart u
  let DC (y : Fin (s + (k + 1)) → ℝ) := cubeCoordsDeriv (s + (k + 1)) y
  have DCinj (y : Fin (s + (k + 1)) → ℝ) : Injective (DC y) :=
    ((DC y).toContinuousLinearEquivOfDetNeZero (det_cubeCoordsDeriv_pos _ _).ne').injective
  have jid (u : HandleSphere (s + 1)) : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (s + 1)) => j (i (direction y)))
      (consL ∘L DC (σ (u : EuclideanSpace ℝ (Fin (s + 1)))) ∘L σ ∘L normal u)
      (u : EuclideanSpace ℝ (Fin (s + 1))) := by
    have eq : (fun y : EuclideanSpace ℝ (Fin (s + 1)) => j (i (direction y))) =
        fun y => consL (C (σ (direction (n := s) y : EuclideanSpace ℝ (Fin (s + 1))))) :=
      funext fun y => ji _
    rw [eq]
    have inner := σ.hasFDerivAt.comp (u : EuclideanSpace ℝ (Fin (s + 1)))
      (hasFDerivAt_direction u)
    have value : σ (direction (n := s) (u : EuclideanSpace ℝ (Fin (s + 1))) :
        EuclideanSpace ℝ (Fin (s + 1))) = σ (u : EuclideanSpace ℝ (Fin (s + 1))) := by
      rw [direction_coe]
    have mid : HasFDerivAt (cubeCoords (s + (k + 1)))
        (DC (σ (u : EuclideanSpace ℝ (Fin (s + 1)))))
        (σ (direction (n := s) (u : EuclideanSpace ℝ (Fin (s + 1))) :
          EuclideanSpace ℝ (Fin (s + 1)))) := by
      rw [value]
      exact hasFDerivAt_cubeCoords _ _
    exact consL.hasFDerivAt.comp _ (HasFDerivAt.comp (g := C)
      (u : EuclideanSpace ℝ (Fin (s + 1))) mid inner)
  have djd (u : HandleSphere (s + 1)) (z : EuclideanSpace ℝ (Fin (s + 1))) :
      dj (i u) (mfderiv (𝓡 (s + 1)) (manifoldModel (s + 1)) (radialExtension i)
        (u : EuclideanSpace ℝ (Fin (s + 1))) z) =
        consL (DC (σ (u : EuclideanSpace ℝ (Fin (s + 1)))) (σ (normal u z))) := by
    have rs : MDifferentiableAt (𝓡 (s + 1)) (manifoldModel (s + 1)) (radialExtension i)
        (u : EuclideanSpace ℝ (Fin (s + 1))) :=
      (ismooth.mdifferentiableAt h1).comp _ ((contMDiffAt_direction u).mdifferentiableAt h1)
    have c := mfderiv_comp_of_eq (I := 𝓡 (s + 1)) (I' := manifoldModel (s + 1))
      (I'' := 𝓘(ℝ, Fin (s + (k + 1) + 1) → ℝ)) (g := j) (f := radialExtension i)
      (x := (u : EuclideanSpace ℝ (Fin (s + 1)))) (y := i u) (hj'.mdifferentiableAt h1) rs
      (radialExtension_coe i u)
    have d : mfderiv (𝓡 (s + 1)) 𝓘(ℝ, Fin (s + (k + 1) + 1) → ℝ) (j ∘ radialExtension i)
        (u : EuclideanSpace ℝ (Fin (s + 1))) =
        consL ∘L DC (σ (u : EuclideanSpace ℝ (Fin (s + 1)))) ∘L σ ∘L normal u := by
      rw [mfderiv_eq_fderiv]
      exact (jid u).fderiv
    rw [d] at c
    have mv : ∀ y : V, y = i u → ∀ w : Fin (s + 1) → ℝ,
        (show Fin (s + (k + 1) + 1) → ℝ from
          mfderiv (manifoldModel (s + 1)) 𝓘(ℝ, Fin (s + (k + 1) + 1) → ℝ) j y w) =
          dj (i u) w := by
      rintro y rfl w
      rfl
    exact (mv _ (radialExtension_coe i u) _).symm.trans (DFunLike.congr_fun c z).symm
  have collarZero (u : HandleSphere (s + 1)) :
      A (i u) (Pi.single 0 1) = 0 := by
    have q0 : j (i u) 0 = 0 := by
      rw [ji]
      rfl
    have dom := (carrier (i u)).1
    have line : ∀ᶠ t in 𝓝 (0 : ℝ), R.map (j (i u) + t • Pi.single 0 1) = R.map (j (i u)) := by
      have c : Continuous fun t : ℝ => j (i u) + t • (Pi.single 0 1 :
          Fin (s + (k + 1) + 1) → ℝ) := by fun_prop
      have near : ∀ᶠ t in 𝓝 (0 : ℝ), j (i u) + t • Pi.single 0 1 ∈ R.dom := by
        refine c.continuousAt.preimage_mem_nhds (R.isOpen_dom.mem_nhds ?_)
        rwa [zero_smul, add_zero]
      filter_upwards [near, gt_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num)] with t ht small
      have first : (j (i u) + t • (Pi.single 0 1 : Fin (s + (k + 1) + 1) → ℝ)) 0 = t := by
        rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, q0, zero_add, smul_eq_mul, mul_one]
      have tails : Fin.tail (j (i u) + t • (Pi.single 0 1 : Fin (s + (k + 1) + 1) → ℝ)) =
          Fin.tail (j (i u)) := funext fun l => by
        change j (i u) l.succ + t * (Pi.single 0 1 : Fin (s + (k + 1) + 1) → ℝ) l.succ = _
        rw [Pi.single_eq_of_ne (Fin.succ_ne_zero l), mul_zero, add_zero]
        rfl
      rw [collar _ ht (first.le.trans small.le),
        collar _ dom (q0.le.trans (by norm_num)), tails]
    have d : HasDerivAt (fun t : ℝ => R.map (j (i u) + t • Pi.single 0 1))
        (A (i u) (Pi.single 0 1)) 0 := by
      have ray : HasDerivAt (fun t : ℝ => j (i u) + t • (Pi.single 0 1 :
          Fin (s + (k + 1) + 1) → ℝ)) (Pi.single 0 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 :
          Fin (s + (k + 1) + 1) → ℝ)).const_add (j (i u))
      have f : HasFDerivAt R.map (A (i u)) (j (i u) + (0 : ℝ) • Pi.single 0 1) := by
        rw [zero_smul, add_zero]
        exact ((R.contDiffAt_map dom).differentiableAt h1).hasFDerivAt
      exact f.comp_hasDerivAt 0 ray
    have z : HasDerivAt (fun t : ℝ => R.map (j (i u) + t • Pi.single 0 1)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (R.map (j (i u)))).congr_of_eventuallyEq line
    exact d.unique z
  have exν (u : HandleSphere (s + 1)) : ∃ v : Fin (s + 1) → ℝ,
      dj (i u) v = Pi.single 0 1 := by
    obtain ⟨v, w, q⟩ := onto (i u) (Pi.single 0 1)
    have w0 : w = 0 := by
      have := congrArg (A (i u)) q
      rwa [map_add, zero, zero_add, Nright, collarZero] at this
    rw [w0, mulVec_zero, add_zero] at q
    exact ⟨v, q⟩
  choose ν hν using exν
  have νc : Continuous fun u => (⟨i u, ν u⟩ : TangentBundle (manifoldModel (s + 1)) V) := by
    refine continuous_iff_continuousAt.mpr fun u₀ => ?_
    set y₀ := i u₀ with hy0
    refine (FiberBundle.continuousAt_totalSpace (Fin (s + 1) → ℝ) _).mpr
      ⟨ismooth.continuous.continuousAt, ?_⟩
    set T := trivializationAt (Fin (s + 1) → ℝ)
      (TangentSpace (manifoldModel (s + 1)) : V → Type _) y₀ with hT
    let B (y : V) : (Fin (s + 1) → ℝ) →L[ℝ] (Fin (s + (k + 1) + 1) → ℝ) :=
      dj y ∘L T.symmL ℝ y
    have Bc : ContinuousAt B y₀ := by
      have q := ContMDiffAt.mfderiv_const (x₀ := y₀) (m := 0) (hj' y₀) (by simp)
      refine q.continuousAt.congr ?_
      filter_upwards [(chartAt (ManifoldHalfSpace (s + 1)) y₀).open_source.mem_nhds
        (mem_chart_source _ y₀)] with y hy
      rw [inTangentCoordinates_eq id j (mfderiv (manifoldModel (s + 1))
        𝓘(ℝ, Fin (s + (k + 1) + 1) → ℝ) j) hy (by simp)]
      refine ContinuousLinearMap.ext fun v => ?_
      change (tangentBundleCore 𝓘(ℝ, Fin (s + (k + 1) + 1) → ℝ)
        (Fin (s + (k + 1) + 1) → ℝ)).coordChange _ _ _ (dj y _) = dj y (T.symmL ℝ y v)
      rw [tangentBundleCore_coordChange_model_space]
      refine congrArg (dj y) ?_
      exact (DFunLike.congr_fun (TangentBundle.symmL_trivializationAt_eq_core hy) v).symm
    let Bm (u : HandleSphere (s + 1)) : Matrix (Fin (s + (k + 1) + 1)) (Fin (s + 1)) ℝ :=
      LinearMap.toMatrix' (B (i u)).toLinearMap
    let w (u : HandleSphere (s + 1)) : Fin (s + 1) → ℝ := (T ⟨i u, ν u⟩).2
    have near : ∀ᶠ u in 𝓝 u₀, i u ∈ T.baseSet :=
      ismooth.continuous.continuousAt.preimage_mem_nhds
        (T.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' y₀))
    have eqn (u : HandleSphere (s + 1)) (hu : i u ∈ T.baseSet) :
        Bm u *ᵥ w u = Pi.single 0 1 := by
      have back : T.symmL ℝ (i u) (w u) = ν u := by
        rw [Trivialization.symmL_apply]
        exacts [T.symm_apply_apply_mk hu (ν u), hu]
      rw [LinearMap.toMatrix'_mulVec]
      change dj (i u) (T.symmL ℝ (i u) (w u)) = _
      rw [back]
      exact hν u
    have Binj (u : HandleSphere (s + 1)) (hu : i u ∈ T.baseSet) : Injective (Bm u).mulVec := by
      intro a b' q
      rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at q
      have q' := djInj (i u) q
      have q'' := congrArg (T.continuousLinearMapAt ℝ (i u)) q'
      exact (T.continuousLinearMapAt_symmL hu a).symm.trans
        (q''.trans (T.continuousLinearMapAt_symmL hu b'))
    have gram' (u : HandleSphere (s + 1)) (hu : i u ∈ T.baseSet) :
        ((Bm u)ᵀ * Bm u).det ≠ 0 := by
      intro hd
      obtain ⟨a, a0, ha⟩ := exists_mulVec_eq_zero_iff.mpr hd
      have q : (Bm u *ᵥ a) ⬝ᵥ (Bm u *ᵥ a) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ha, zero_dotProduct]
      exact a0 (Binj u hu ((dotProduct_self_eq_zero.mp q).trans (mulVec_zero _).symm))
    have formula : w =ᶠ[𝓝 u₀] fun u => ((Bm u)ᵀ * Bm u)⁻¹ *ᵥ ((Bm u)ᵀ *ᵥ Pi.single 0 1) := by
      filter_upwards [near] with u hu
      rw [← eqn u hu, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
        nonsing_inv_mul _ (Ne.isUnit (gram' u hu)), one_mulVec]
    have Bmc : ContinuousAt Bm u₀ := by
      have c : ContinuousAt (fun u => B (i u)) u₀ :=
        ContinuousAt.comp (g := B) (f := i) Bc ismooth.continuous.continuousAt
      refine continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun l => ?_
      exact (continuous_apply a).continuousAt.comp (c.clm_apply continuousAt_const)
    have u0 : i u₀ ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
    refine ContinuousAt.congr ?_ formula.symm
    have tr : Continuous fun N : Matrix (Fin (s + (k + 1) + 1)) (Fin (s + 1)) ℝ => Nᵀ :=
      continuous_id.matrix_transpose
    have gc : ContinuousAt (fun u => (Bm u)ᵀ * Bm u) u₀ := by
      have m : Continuous fun N : Matrix (Fin (s + (k + 1) + 1)) (Fin (s + 1)) ℝ => Nᵀ * N :=
        tr.matrix_mul continuous_id
      exact m.continuousAt.comp Bmc
    have ic : ContinuousAt (fun u => ((Bm u)ᵀ * Bm u)⁻¹) u₀ := by
      refine (continuousAt_matrix_inv _ ?_).comp gc
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (gram' u₀ u0)
    have vc : ContinuousAt (fun u => (Bm u)ᵀ *ᵥ (Pi.single 0 1 :
        Fin (s + (k + 1) + 1) → ℝ)) u₀ := by
      have m : Continuous fun N : Matrix (Fin (s + (k + 1) + 1)) (Fin (s + 1)) ℝ =>
          Nᵀ *ᵥ (Pi.single 0 1 : Fin (s + (k + 1) + 1) → ℝ) :=
        tr.matrix_mulVec continuous_const
      exact m.continuousAt.comp Bmc
    have mv : Continuous fun p : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ × (Fin (s + 1) → ℝ) =>
        p.1 *ᵥ p.2 := continuous_fst.matrix_mulVec continuous_snd
    exact mv.continuousAt.comp (ic.prodMk vc)
  have σinj : Injective σ := by
    intro a b' q
    have := congrArg (fun y => (sphereSplit s k y).1) q
    change (sphereSplit s k (sphereJoin s k a 0)).1 = (sphereSplit s k (sphereJoin s k b' 0)).1
      at this
    rwa [sphereSplit_sphereJoin, sphereSplit_sphereJoin] at this
  have iinj (u : HandleSphere (s + 1)) :
      Injective (mfderiv (𝓡 s) (manifoldModel (s + 1)) i u) := by
    have h1' : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have c := mfderiv_comp (I' := manifoldModel (s + 1)) u (g := j) (f := i)
      (hj'.mdifferentiableAt h1') (ismooth.mdifferentiableAt h1')
    have eq : j ∘ i = (fun y => consL (C (σ y))) ∘
        ((↑) : HandleSphere (s + 1) → EuclideanSpace ℝ (Fin (s + 1))) := funext ji
    have outer : HasFDerivAt (fun y => consL (C (σ y)))
        (consL ∘L DC (σ (u : EuclideanSpace ℝ (Fin (s + 1)))) ∘L σ)
        (u : EuclideanSpace ℝ (Fin (s + 1))) :=
      consL.hasFDerivAt.comp _
        ((hasFDerivAt_cubeCoords (s + (k + 1))
          (σ (u : EuclideanSpace ℝ (Fin (s + 1))))).comp (u : EuclideanSpace ℝ (Fin (s + 1)))
            σ.hasFDerivAt)
    have c' := mfderiv_comp (I' := 𝓡 (s + 1)) u outer.hasMFDerivAt.mdifferentiableAt
      ((contMDiff_coe_sphere (m := ∞) (n := s)).mdifferentiableAt h1')
    rw [← eq, outer.hasMFDerivAt.mfderiv] at c'
    intro a b' q
    refine injective_mvfderiv_subtypeVal_sphere (n := s)
      (E := EuclideanSpace ℝ (Fin (s + 1))) u ?_
    have qa := DFunLike.congr_fun c' a
    have qb := DFunLike.congr_fun c' b'
    have ca := DFunLike.congr_fun c a
    have cb := DFunLike.congr_fun c b'
    have same := ca.trans ((congrArg (dj (i u)) q).trans cb.symm)
    have r' := qa.symm.trans (same.trans qb)
    have inj : Injective (consL ∘L DC (σ (u : EuclideanSpace ℝ (Fin (s + 1)))) ∘L σ) := by
      intro x y q0
      have c0 : Injective consL := fun x y q1 => by
        have := congrArg Fin.tail q1
        change Fin.tail (Fin.cons 0 x : Fin (s + (k + 1) + 1) → ℝ) =
          Fin.tail (Fin.cons 0 y : Fin (s + (k + 1) + 1) → ℝ) at this
        rwa [Fin.tail_cons, Fin.tail_cons] at this
      exact σinj (DCinj _ (c0 q0))
    exact inj r'
  have transverse : IsTransverse (J := manifoldModel (s + 1)) i ν := by
    refine ⟨ismooth, iinj, νc, fun u ⟨a, ha⟩ => ?_⟩
    have c := mfderiv_comp (I' := manifoldModel (s + 1)) u (g := j) (f := i)
      (hj'.mdifferentiableAt h1) (ismooth.mdifferentiableAt h1)
    have q := DFunLike.congr_fun c a
    have v : dj (i u) (mfderiv (𝓡 s) (manifoldModel (s + 1)) i u a) = Pi.single 0 1 :=
      (congrArg (dj (i u)) ha).trans (hν u)
    have zero0 : (mfderiv (𝓡 s) 𝓘(ℝ, Fin (s + (k + 1) + 1) → ℝ) (j ∘ i) u a :
        Fin (s + (k + 1) + 1) → ℝ) 0 = 0 := by
      let p : (Fin (s + (k + 1) + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      have c0 := mfderiv_comp (I' := 𝓘(ℝ, Fin (s + (k + 1) + 1) → ℝ)) u (g := p) (f := j ∘ i)
        p.differentiableAt.mdifferentiableAt
        ((hj'.comp ismooth).mdifferentiableAt h1)
      have const : p ∘ (j ∘ i) = fun _ => 0 := funext fun x => by
        change j (i x) 0 = 0
        rw [ji]
        rfl
      rw [const, mfderiv_const, mfderiv_eq_fderiv, p.fderiv] at c0
      exact (DFunLike.congr_fun c0 a).symm
    have one : (mfderiv (𝓡 s) 𝓘(ℝ, Fin (s + (k + 1) + 1) → ℝ) (j ∘ i) u a :
        Fin (s + (k + 1) + 1) → ℝ) = Pi.single 0 1 := q.trans v
    rw [one, Pi.single_eq_same] at zero0
    exact one_ne_zero zero0
  let p0j : (Fin (s + (k + 1) + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let φ : V → ℝ := p0j ∘ j
  have φs : ContMDiff (manifoldModel (s + 1)) 𝓘(ℝ, ℝ) ∞ φ := p0j.contMDiff.comp hj'
  have φ0 : ∀ y, 0 ≤ φ y := fun y => by
    have q := (carrier y).2.2
    rwa [height] at q
  have φi : ∀ u, φ (i u) = 0 := fun u => by
    change j (i u) 0 = 0
    rw [ji]
    rfl
  have φν : ∀ u, (show ℝ from mfderiv (manifoldModel (s + 1)) 𝓘(ℝ, ℝ) φ (i u) (ν u)) = 1 := by
    intro u
    have c := mfderiv_comp (I' := 𝓘(ℝ, Fin (s + (k + 1) + 1) → ℝ)) (i u) (g := p0j) (f := j)
      p0j.differentiableAt.mdifferentiableAt (hj'.mdifferentiableAt h1)
    rw [mfderiv_eq_fderiv, p0j.fderiv] at c
    refine (DFunLike.congr_fun c (ν u)).trans ?_
    change (dj (i u) (ν u)) 0 = 1
    rw [hν, Pi.single_eq_same]
  refine ⟨F, ν, φ, transverse, ?_, φs, φ0, φi, φν⟩
  have normApply (u : HandleSphere (s + 1)) (x : Fin (s + 1 + (k + 1)) → ℝ) :
      boundaryMatrix F i ν u *ᵥ x =
        (dj (i u) (boundaryVector (J := manifoldModel (s + 1)) i ν u (sphereDirections x)) +
          Nm (i u) *ᵥ stableDirections x) ∘ Fin.cast dimk := by
    exact (boundaryMatrix_mulVec (J := manifoldModel (s + 1)) F i ν u x).trans
      ((ap _ _).trans ((congrArg (fun p => Fin.append p.1 p.2.2) (frameEq (i u)
        ((boundaryVector (J := manifoldModel (s + 1)) i ν u (sphereDirections x) :
          Fin (s + 1) → ℝ), 0, stableDirections x))).trans (Japp _)))
  have djb (u : HandleSphere (s + 1)) (z : EuclideanSpace ℝ (Fin (s + 1))) :
      dj (i u) (boundaryVector (J := manifoldModel (s + 1)) i ν u z) =
        consL (DC (σ (u : EuclideanSpace ℝ (Fin (s + 1)))) (σ (normal u z))) +
          ⟪(u : EuclideanSpace ℝ (Fin (s + 1))), z⟫ • Pi.single 0 1 := by
    change dj (i u) ((show Fin (s + 1) → ℝ from mfderiv (𝓡 (s + 1)) (manifoldModel (s + 1))
        (radialExtension i) (u : EuclideanSpace ℝ (Fin (s + 1))) z) +
      ⟪(u : EuclideanSpace ℝ (Fin (s + 1))), z⟫ • ν u) = _
    refine (map_add (dj (i u)) _ _).trans (congrArg₂ (· + ·) (djd u z) ?_)
    exact (map_smul (dj (i u)) _ _).trans (congrArg _ (hν u))
  let p0 : (Fin (k + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let ρ (u : HandleSphere (s + 1)) : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (s + (k + 1)) → ℝ) :=
    radialL s k u
  let Bm (u : HandleSphere (s + 1)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := b u
  let rε : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
    r.toLinearEquiv.toLinearMap ∘ₗ (ε • LinearMap.id)
  let N' (u : HandleSphere (s + 1)) : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (s + (k + 1) + 1) → ℝ) :=
    consL.toLinearMap ∘ₗ (DC (σ (u : EuclideanSpace ℝ (Fin (s + 1))))).toLinearMap ∘ₗ
      (ρ u).toLinearMap ∘ₗ (Bm u).mulVecLin ∘ₗ rε
  have tubeD (u : HandleSphere (s + 1)) : HasFDerivAt
      (fun v : Fin (k + 1) → ℝ => S.cubeTube (e.symm u, v))
      (DC (σ (u : EuclideanSpace ℝ (Fin (s + 1)))) ∘L ρ u ∘L
        LinearMap.toContinuousLinearMap (Bm u).mulVecLin ∘L
          (r : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ))) 0 := by
    have radial : HasFDerivAt (fun z : Fin (k + 1) → ℝ =>
        sphereJoin s k (Real.exp (z 0) • (u : EuclideanSpace ℝ (Fin (s + 1)))) (Fin.tail z))
        (ρ u) 0 := by
      have ex : HasFDerivAt (fun z : Fin (k + 1) → ℝ => Real.exp (z 0)) p0 0 := by
        have := (Real.hasDerivAt_exp (p0 0)).comp_hasFDerivAt (0 : Fin (k + 1) → ℝ)
          p0.hasFDerivAt
        refine this.congr_fderiv ?_
        rw [map_zero, Real.exp_zero, one_smul]
      exact (joinL s k).hasFDerivAt.comp (0 : Fin (k + 1) → ℝ)
        ((ex.smul_const (u : EuclideanSpace ℝ (Fin (s + 1)))).prodMk (tailL k).hasFDerivAt)
    let lin : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
      LinearMap.toContinuousLinearMap (Bm u).mulVecLin ∘L
        (r : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ))
    have l0 : lin 0 = 0 := map_zero lin
    have inner := (show HasFDerivAt (fun z : Fin (k + 1) → ℝ =>
        sphereJoin s k (Real.exp (z 0) • (u : EuclideanSpace ℝ (Fin (s + 1)))) (Fin.tail z))
        (ρ u) (lin 0) by rwa [l0]).comp (0 : Fin (k + 1) → ℝ) lin.hasFDerivAt
    have val : sphereJoin s k (Real.exp ((lin 0) 0) • (u : EuclideanSpace ℝ (Fin (s + 1))))
        (Fin.tail (lin 0)) = σ (u : EuclideanSpace ℝ (Fin (s + 1))) := by
      rw [l0, Pi.zero_apply, Real.exp_zero, one_smul]
      rfl
    have cd : HasFDerivAt C (DC (σ (u : EuclideanSpace ℝ (Fin (s + 1)))))
        (sphereJoin s k (Real.exp ((lin 0) 0) • (u : EuclideanSpace ℝ (Fin (s + 1))))
          (Fin.tail (lin 0))) := by
      rw [val]
      exact hasFDerivAt_cubeCoords _ _
    have full := HasFDerivAt.comp (g := C) (0 : Fin (k + 1) → ℝ) cd inner
    have eq : (fun v : Fin (k + 1) → ℝ => S.cubeTube (e.symm u, v)) =
        C ∘ fun v => sphereJoin s k (Real.exp ((lin v) 0) •
          (u : EuclideanSpace ℝ (Fin (s + 1)))) (Fin.tail (lin v)) := by
      funext v
      change C (S.tube (e.symm u, v)) = _
      rw [hS (e.symm u, v)]
      refine congrArg C ?_
      change radialTube (e (e.symm u), (b (e (e.symm u)) :
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) *ᵥ r v) = _
      rw [e.apply_symm_apply]
      rfl
    rw [eq]
    exact full
  have rightInv (u : HandleSphere (s + 1)) (w : Fin (k + 1) → ℝ) : A (i u) (N' u w) = w := by
    set y := C (σ (u : EuclideanSpace ℝ (Fin (s + 1)))) with hy
    set ξ := DC (σ (u : EuclideanSpace ℝ (Fin (s + 1))))
      (ρ u (Bm u *ᵥ r (ε • w))) with hξ
    have cube0' : S.cubeTube (e.symm u, 0) = y := by
      rw [cube0, e.apply_symm_apply]
    have ydom : y ∈ S.datum.dom := ⟨(e.symm u, 0), cube0'⟩
    have dd : DifferentiableAt ℝ S.datum.map y :=
      (S.contDiffOn_datum_map.contDiffAt (S.datum.isOpen_dom.mem_nhds ydom)).differentiableAt h1
    have y0 : S.datum.map y = 0 := by
      rw [← cube0']
      exact S.datum_map_cubeTube (e.symm u, 0)
    have inverse : fderiv ℝ S.datum.map y ξ = ε • w := by
      have at0 : HasFDerivAt S.datum.map (fderiv ℝ S.datum.map y)
          (S.cubeTube (e.symm u, 0)) := by
        rw [cube0']
        exact dd.hasFDerivAt
      have c := at0.comp (0 : Fin (k + 1) → ℝ) (tubeD u)
      have id' : S.datum.map ∘ (fun v : Fin (k + 1) → ℝ => S.cubeTube (e.symm u, v)) = id :=
        funext fun v => S.datum_map_cubeTube (e.symm u, v)
      rw [id'] at c
      exact (DFunLike.congr_fun (c.unique (hasFDerivAt_id _)) (ε • w))
    have q0 : j (i u) 0 = 0 := by
      rw [ji]
      rfl
    have dom := (carrier (i u)).1
    have tq : Fin.tail (j (i u)) = y := by
      rw [ji]
      exact Fin.tail_cons _ _
    have line : (fun t : ℝ => R.map (j (i u) + t • consL ξ)) =ᶠ[𝓝 0]
        fun t => Framed.ballChart (ε⁻¹ • S.datum.map (y + t • ξ)) := by
      have c : Continuous fun t : ℝ => j (i u) + t • consL ξ := by fun_prop
      have near : ∀ᶠ t in 𝓝 (0 : ℝ), j (i u) + t • consL ξ ∈ R.dom := by
        refine c.continuousAt.preimage_mem_nhds (R.isOpen_dom.mem_nhds ?_)
        rwa [zero_smul, add_zero]
      filter_upwards [near] with t ht
      have first : (j (i u) + t • consL ξ) 0 = 0 := by
        change j (i u) 0 + t * 0 = 0
        rw [mul_zero, add_zero, q0]
      have tails : Fin.tail (j (i u) + t • consL ξ) = y + t • ξ := by
        rw [← tq]
        rfl
      rw [collar _ ht (first.le.trans (by norm_num)), tails]
    have d : HasDerivAt (fun t : ℝ => R.map (j (i u) + t • consL ξ))
        (A (i u) (consL ξ)) 0 := by
      have ray : HasDerivAt (fun t : ℝ => j (i u) + t • consL ξ) (consL ξ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (consL ξ)).const_add (j (i u))
      have f : HasFDerivAt R.map (A (i u)) (j (i u) + (0 : ℝ) • consL ξ) := by
        rw [zero_smul, add_zero]
        exact ((R.contDiffAt_map dom).differentiableAt h1).hasFDerivAt
      exact f.comp_hasDerivAt 0 ray
    have ball : HasFDerivAt (Framed.ballChart (k := k + 1))
        (ContinuousLinearMap.id ℝ (Fin (k + 1) → ℝ)) 0 := by
      have weight : HasFDerivAt (Framed.radialWeight (k := k + 1)) (0 : _ →L[ℝ] ℝ) 0 := by
        have e' : Framed.radialWeight (k := k + 1) =
            fun v : Fin (k + 1) → ℝ => ∑ l, v l ^ 2 := rfl
        rw [e']
        have each (l : Fin (k + 1)) :
            HasFDerivAt (fun v : Fin (k + 1) → ℝ => v l ^ 2) (0 : _ →L[ℝ] ℝ) 0 := by
          have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ)
            l).hasFDerivAt (x := 0) |>.pow 2
          simpa using this
        simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => each l
      have w0 : Framed.radialWeight (0 : Fin (k + 1) → ℝ) = 0 := by
        change ∑ _ : Fin (k + 1), (0 : ℝ) ^ 2 = 0
        simp
      have inv := (hasDerivAt_inv (show (1 : ℝ) - Framed.radialWeight (0 : Fin (k + 1) → ℝ) ≠ 0 by
        rw [w0, sub_zero]; exact one_ne_zero)).comp_hasFDerivAt (0 : Fin (k + 1) → ℝ)
        (weight.const_sub 1)
      have both := inv.smul (hasFDerivAt_id (0 : Fin (k + 1) → ℝ))
      refine both.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [w0]
    have d' : HasDerivAt (fun t : ℝ => Framed.ballChart (ε⁻¹ • S.datum.map (y + t • ξ)))
        (ε⁻¹ • fderiv ℝ S.datum.map y ξ) 0 := by
      have ray : HasDerivAt (fun t : ℝ => y + t • ξ) ξ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add y
      have f : HasFDerivAt S.datum.map (fderiv ℝ S.datum.map y) (y + (0 : ℝ) • ξ) := by
        rw [zero_smul, add_zero]
        exact dd.hasFDerivAt
      have inner := (f.comp_hasDerivAt 0 ray).const_smul ε⁻¹
      have at0 : ε⁻¹ • S.datum.map (y + (0 : ℝ) • ξ) = 0 := by
        rw [zero_smul, add_zero, y0, smul_zero]
      have b0 : HasFDerivAt (Framed.ballChart (k := k + 1))
          (ContinuousLinearMap.id ℝ (Fin (k + 1) → ℝ))
          (ε⁻¹ • S.datum.map (y + (0 : ℝ) • ξ)) := by rwa [at0]
      exact b0.comp_hasDerivAt 0 inner
    have result := d.unique (d'.congr_of_eventuallyEq line)
    change A (i u) (consL ξ) = w
    rw [result, inverse, inv_smul_smul₀ ε0.ne']
  let Rm : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := LinearMap.toMatrix' rε
  have Rmv (w : Fin (k + 1) → ℝ) : Rm *ᵥ w = rε w := LinearMap.toMatrix'_mulVec _ _
  have Rmdet : Rm.det ≠ 0 := by
    intro hd
    obtain ⟨w, w0, hw⟩ := exists_mulVec_eq_zero_iff.mpr hd
    rw [Rmv] at hw
    have q := r.injective ((show r (ε • w) = 0 from hw).trans (map_zero r).symm)
    exact w0 ((smul_eq_zero.mp q).resolve_left ε0.ne')
  refine matrixEquivalent_of_frames s k b _
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr dimk)) (fun u => (A (i u)).toLinearMap)
    (fun u => Nm (i u)) (Ncont.comp ismooth.continuous) (fun u w => Nright (i u) w) Rm Rmdet
    (fun u w => ?_) (fun u z => ?_) fun u x => ?_
  · rw [Rmv]
    exact rightInv u w
  · exact (congrArg (A (i u)) (djb u z).symm).trans (zero (i u) _)
  · refine (normApply u x).trans ?_
    change _ = (tangentFrame s k u (sphereDirections x) + Nm (i u) *ᵥ stableDirections x) ∘
      Fin.cast dimk
    refine congrArg (· ∘ Fin.cast dimk) ?_
    exact congrArg (· + Nm (i u) *ᵥ stableDirections x) (djb u (sphereDirections x))

end Novikov.HomotopySphere.EvenSurgery.Closing
