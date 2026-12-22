module

public import Novikov.WallSurgery.Odd.HandleSqueezeTools
public import Novikov.WallSurgery.Odd.HandleFraming
public import Novikov.WallSurgery.Odd.FingerStraight

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology MulOpposite
open Novikov.SmoothCobordism (HandleSphere CompactManifold)
open Novikov.SmoothCobordism.Slide
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover Orientation sphereSign)
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall

universe u v

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

section Sign

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y]
  {U : UniversalCover π Y} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M] [IsManifold (manifoldModel (2 * k + 1)) ∞ M]
  {φ : C(M, Y)}

local notation "V" => Fin (2 * k + 1) → ℝ

def liftDeriv (lam : F₁ × F₂ → Cover U φ) (p : F₁ × F₂) : F₁ × F₂ →L[ℝ] V :=
  mfderiv 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1)) (fun q => (lam q).1.1) p

def liftSign (o : Orientation (manifoldModel (2 * k + 1)) w U φ) (lam : F₁ × F₂ → Cover U φ)
    (p : F₁ × F₂) : ℤ :=
  o.sign (lam p) * (SignType.sign (LinearMap.det
    ((liftDeriv lam p).toLinearMap ∘ₗ (modelSplit k).symm.toLinearEquiv.toLinearMap)) : ℤ)

theorem isLocallyConstant_liftSign (o : Orientation (manifoldModel (2 * k + 1)) w U φ)
    {lam : F₁ × F₂ → Cover U φ} {Ω : Set (F₁ × F₂)} (hΩ : IsOpen Ω) (hc : ContinuousOn lam Ω)
    (hl : ∀ p ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1)) ∞
      (fun q => (lam q).1.1) p) :
    IsLocallyConstant fun p : Ω => liftSign o lam p.1 := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun p₀ => ?_
  set L := modelSplit k with hL
  have ho : IsOpen ((fun v : V => p₀.1 + L.symm v) ⁻¹' Ω) :=
    hΩ.preimage (continuous_const.add L.symm.continuous)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho 0 (by
    change p₀.1 + L.symm 0 ∈ Ω
    rw [map_zero, add_zero]
    exact p₀.2)
  set θ : V → F₁ × F₂ := fun v => p₀.1 + L.symm (cubeMap (2 * k + 1) r v) with hθ
  have hmem : ∀ v, θ v ∈ Ω := fun v => hball (mem_ball_zero_iff.2 (norm_cubeMap_lt hr v))
  have hθd : ∀ v, HasFDerivAt θ
      ((L.symm : V →L[ℝ] F₁ × F₂).comp (cubeDeriv (2 * k + 1) r v)) v := fun v =>
    ((L.symm : V →L[ℝ] F₁ × F₂).hasFDerivAt.comp v (hasFDerivAt_cubeMap v)).const_add p₀.1
  have hθs : ContDiff ℝ ∞ θ := by
    have h : ContDiff ℝ ∞ (cubeMap (2 * k + 1) r) := by
      refine contDiff_pi.2 fun l => ?_
      exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_pi.1 contDiff_id l))
    exact contDiff_const.add (L.symm.contDiff.comp h)
  have hθl : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, F₁ × F₂) ∞ θ := by
    intro v
    refine Novikov.EndCollar.isLocalDiffeomorphAt_of_injective_fderiv ?_ isOpen_univ
      hθs.contDiffOn (mem_univ v) ?_
    · rw [Module.finrank_fin_fun, Module.finrank_prod, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin]
      omega
    · rw [(hθd v).fderiv]
      have h : Injective (cubeDeriv (2 * k + 1) r v) :=
        (LinearEquiv.ofIsUnitDet (M := V) (M' := V)
          (f := (cubeDeriv (2 * k + 1) r v).toLinearMap)
          (v := Pi.basisFun ℝ _) (v' := Pi.basisFun ℝ _) (by
            rw [LinearMap.det_toMatrix]
            exact isUnit_iff_ne_zero.2 (det_cubeDeriv_pos hr v).ne')).injective
      exact L.symm.injective.comp h
  let la : C(V, Cover U φ) := ⟨fun v => lam (θ v), hc.comp_continuous hθs.continuous hmem⟩
  let G : C(V, M) := ⟨fun v => (la v).1.1,
    continuous_fst.comp (continuous_subtype_val.comp la.continuous)⟩
  have hGl : IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ G := fun v =>
    IsLocalDiffeomorphAt.comp (hf := hθl v) (hg := hl _ (hmem v))
  have key : ∀ v, (o.sign (la v) : ℤ) *
      (SignType.sign (LinearMap.det (chartDeriv G v).toLinearMap) : ℤ) = liftSign o lam (θ v) := by
    intro v
    have hd : chartDeriv G v = (liftDeriv lam (θ v)).comp
        ((L.symm : V →L[ℝ] F₁ × F₂).comp (cubeDeriv (2 * k + 1) r v)) := by
      have h₁ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, F₁ × F₂) θ v :=
        (hθd v).differentiableAt.mdifferentiableAt
      have h₂ := (hl _ (hmem v)).mdifferentiableAt (by simp)
      change mfderiv 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ((fun q => (lam q).1.1) ∘ θ) v = _
      rw [mfderiv_comp v h₂ h₁, mfderiv_eq_fderiv, (hθd v).fderiv]
      rfl
    have hdet : LinearMap.det (chartDeriv G v).toLinearMap =
        LinearMap.det ((liftDeriv lam (θ v)).toLinearMap ∘ₗ L.symm.toLinearEquiv.toLinearMap) *
          (cubeDeriv (2 * k + 1) r v).det := by
      rw [hd]
      exact LinearMap.det_comp ((liftDeriv lam (θ v)).toLinearMap ∘ₗ
        L.symm.toLinearEquiv.toLinearMap) (cubeDeriv (2 * k + 1) r v).toLinearMap
    rw [liftSign, hdet, sign_mul, sign_pos (det_cubeDeriv_pos hr v), mul_one]
    rfl
  have h0 : θ 0 = p₀.1 := by
    change p₀.1 + L.symm (cubeMap (2 * k + 1) r 0) = p₀.1
    rw [cubeMap_zero, map_zero, add_zero]
  have hnear : ∀ᶠ p : Ω in 𝓝 p₀, ‖L (p.1 - p₀.1)‖ < r := by
    have h : Continuous fun p : Ω => ‖L (p.1 - p₀.1)‖ :=
      (L.continuous.comp (continuous_subtype_val.sub continuous_const)).norm
    refine h.continuousAt.eventually_lt_const ?_
    change ‖L (p₀.1 - p₀.1)‖ < r
    rw [sub_self, map_zero, norm_zero]
    exact hr
  filter_upwards [hnear] with p hp
  have hθp : θ (uncubeMap (2 * k + 1) r (L (p.1 - p₀.1))) = p.1 := by
    change p₀.1 + L.symm (cubeMap (2 * k + 1) r (uncubeMap _ r _)) = p.1
    rw [cubeMap_uncubeMap hr hp, L.symm_apply_apply, add_sub_cancel]
  change liftSign o lam p.1 = liftSign o lam p₀.1
  rw [← hθp, ← h0, ← key, ← key]
  exact chartSign_eq hGl la (fun _ => rfl) o _ _

theorem polarMap_handleTube (a : S) (v : F₁) :
    polarMap k (handleTube k (handleCenter k) 1 (a, v)) = (a, handleFibre k v) := by
  have h := abs_lt.1 (abs_handleHeight_lt k v)
  set x := fibreHalf k (swapHead k v) with hx
  have hr : (0 : ℝ) < 1 + x 0 := by linarith [h.1]
  have d : (handleTube k (handleCenter k) 1 (a, v)).1 - handleCenter k = (1 + x 0) • (a : F₁) :=
    add_sub_cancel_left _ _
  have n : ‖(1 + x 0) • (a : F₁)‖ = 1 + x 0 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 a.2, mul_one, Real.norm_of_nonneg hr.le]
  refine Prod.ext ?_ ?_
  · change unitPoint k ((handleTube k (handleCenter k) 1 (a, v)).1 - handleCenter k) = a
    rw [d, unitPoint_smul k hr]
  · change (splitHead k).symm (‖(handleTube k (handleCenter k) 1 (a, v)).1 - handleCenter k‖ - 1,
      (splitHead k x).2) = x
    rw [d, n, add_sub_cancel_left]
    exact (splitHead k).symm_apply_apply x

def twistLift (s : FramedTube U φ k) (p : F₁ × F₂) : Cover U φ := s (fibreTwist k (polarMap k p))

omit [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
  [IsManifold (manifoldModel (2 * k + 1)) ∞ M] in
theorem continuousOn_twistLift (s : FramedTube U φ k) :
    ContinuousOn (twistLift s) {p | p.1 ≠ handleCenter k} := fun _ hp =>
  ((s.continuous.comp (isLocalDiffeomorph_fibreTwist k).contMDiff.continuous).continuousAt.comp
    (contMDiffAt_polarMap k hp).continuousAt).continuousWithinAt

omit [IsManifold (manifoldModel (2 * k + 1)) ∞ M] in
theorem isLocalDiffeomorphAt_twistLift {s : FramedTube U φ k}
    (hs : IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (s p).1.1) {p : F₁ × F₂} (hp : p.1 ≠ handleCenter k) :
    IsLocalDiffeomorphAt 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1)) ∞
      (fun q => (twistLift s q).1.1) p :=
  IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorphAt_polarMap k hp)
    (hg := IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_fibreTwist k (polarMap k p))
      (hg := hs (fibreTwist k (polarMap k p))))

omit [IsManifold (manifoldModel (2 * k + 1)) ∞ M] in
theorem tubeSign_eq_liftSign (o : Orientation (manifoldModel (2 * k + 1)) w U φ)
    {s : FramedTube U φ k}
    (hs : IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (s p).1.1) (a : S) :
    tubeSign o (oddCoordinates k) s a =
      liftSign o (twistLift s) (handleTube k (handleCenter k) 1 (a, 0)) *
        (sphereSign k a * handleModelSign k 1 a) := by
  set p : F₁ × F₂ := handleTube k (handleCenter k) 1 (a, 0) with hp
  have pne : p.1 ≠ handleCenter k := by
    intro c
    have d := norm_handleTube_sub k (handleCenter k) le_rfl (a, (0 : F₁))
    rw [← hp, c, sub_self, norm_zero] at d
    have h := abs_lt.1 (abs_handleHeight_lt k (0 : F₁))
    linarith [h.1]
  have id4 : ∀ (b : S) (v : F₁), ‖v‖ ≤ 1 / 4 →
      fibreTwist k (polarMap k (handleTube k (handleCenter k) 1 (b, v))) = (b, v) := by
    intro b v hv
    rw [polarMap_handleTube, fibreTwist_handleFibre k b hv]
  have hfun : (fun q => (s q).1.1) =ᶠ[𝓝 (a, (0 : F₁))]
      (fun q => (twistLift s q).1.1) ∘ handleTube k (handleCenter k) 1 := by
    have o1 : IsOpen {q : S × F₁ | ‖q.2‖ < 1 / 4} :=
      isOpen_lt continuous_snd.norm continuous_const
    filter_upwards [o1.mem_nhds (show ‖(0 : F₁)‖ < 1 / 4 by rw [norm_zero]; norm_num)] with q hq
    change (s q).1.1 = (s (fibreTwist k (polarMap k (handleTube k (handleCenter k) 1 q)))).1.1
    rw [id4 q.1 q.2 (le_of_lt hq)]
  set D : (F₁ × F₂) →L[ℝ] (Fin (2 * k + 1) → ℝ) := liftDeriv (twistLift s) p with hD
  have hder : HasMFDerivAt (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
      (fun q => (s q).1.1) (a, 0) (D.comp (handleDeriv k 1 a 0)) := by
    have h := ((isLocalDiffeomorphAt_twistLift hs pne).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (h.comp (a, 0) (hasMFDerivAt_handleTube k (handleCenter k) 1 a 0)).congr_of_eventuallyEq
      hfun
  set B : (Fin (2 * k + 1) → ℝ) →ₗ[ℝ] (Fin (2 * k + 1) → ℝ) :=
    D.toLinearMap ∘ₗ (modelSplit k).symm.toLinearEquiv.toLinearMap with hB
  set Q := splitTube k with hQ
  have hsplit : tubeSplit k ∘ₗ (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ
      (D.comp (handleDeriv k 1 a 0)).toLinearMap =
        (Q.toLinearMap ∘ₗ B ∘ₗ Q.symm.toLinearMap) ∘ₗ
          ((handleFrame k).toLinearMap ∘ₗ (handleDeriv k 1 a 0).toLinearMap) := by
    refine LinearMap.ext fun q => ?_
    change Q (D (handleDeriv k 1 a 0 q)) =
      Q (D ((modelSplit k).symm (Q.symm (Q (modelSplit k (handleDeriv k 1 a 0 q))))))
    rw [Q.symm_apply_apply, (modelSplit k).symm_apply_apply]
  have hdet : LinearMap.det (tubeSplit k ∘ₗ
      (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ
        (D.comp (handleDeriv k 1 a 0)).toLinearMap) =
      LinearMap.det B * LinearMap.det ((handleFrame k).toLinearMap ∘ₗ
        (handleDeriv k 1 a 0).toLinearMap) := by
    rw [hsplit, LinearMap.det_comp, LinearMap.det_conj]
  have val : twistLift s p = s (a, 0) := by
    change s (fibreTwist k (polarMap k p)) = s (a, 0)
    rw [hp, id4 a 0 (by rw [norm_zero]; norm_num)]
  unfold tubeSign
  rw [hder.mfderiv]
  change (o.sign (s (a, 0)) : ℤ) * sphereSign k a *
    (SignType.sign (LinearMap.det (tubeSplit k ∘ₗ
      (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap ∘ₗ
        (D.comp (handleDeriv k 1 a 0)).toLinearMap)) : ℤ) = _
  rw [hdet, sign_mul, SignType.coe_mul, ← val, liftSign, handleModelSign]
  ring

end Sign

section Drag

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type} [Fintype ι]

theorem liftSign_twistLift_eq (hk : 1 ≤ k) (P : DegreeOneNormalMap.{u} w U A ξ k z)
    (s s' : FramedTube U P.map k)
    (hs : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) s)
    (hs' : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) s')
    {p q : F₁ × F₂} (hp : p.1 ≠ handleCenter k) (hq : q.1 ≠ handleCenter k) :
    liftSign P.degreeOne.orientation (twistLift s) p =
      liftSign P.degreeOne.orientation (twistLift s') q := by
  set Ω : Set (F₁ × F₂) := {p | p.1 ≠ handleCenter k} with hΩ
  have Ωo : IsOpen Ω := isOpen_ne_fun continuous_fst continuous_const
  have Ωc : IsPreconnected Ω := by
    have c : IsConnected ({handleCenter k}ᶜ : Set F₁) := by
      refine isConnected_compl_singleton_of_one_lt_rank ?_ _
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.succ_lt_succ hk
    have e : Ω = ({handleCenter k}ᶜ : Set F₁) ×ˢ (univ : Set F₂) := by
      ext x
      simp [hΩ]
    rw [e]
    exact c.isPreconnected.prod isPreconnected_univ
  have : PreconnectedSpace Ω := Subtype.preconnectedSpace Ωc
  set a := basePoint k
  set o := handleTube k (handleCenter k) 1 (a, 0) with ho
  have om : o ∈ Ω := by
    intro c
    have d := norm_handleTube_sub k (handleCenter k) le_rfl (a, (0 : F₁))
    rw [← ho, c, sub_self, norm_zero] at d
    have h := abs_lt.1 (abs_handleHeight_lt k (0 : F₁))
    linarith [h.1]
  have const : ∀ (t : FramedTube U P.map k),
      IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) t →
      ∀ r ∈ Ω, liftSign P.degreeOne.orientation (twistLift t) r *
        (sphereSign k a * handleModelSign k 1 a) = 1 := by
    intro t ht r hr
    have l := isLocallyConstant_liftSign P.degreeOne.orientation Ωo (continuousOn_twistLift t)
      fun x hx => isLocalDiffeomorphAt_twistLift ht.isSmoothOpenEmbedding.isLocalDiffeomorph hx
    have e := l.apply_eq_of_preconnectedSpace ⟨r, hr⟩ ⟨o, om⟩
    change liftSign _ (twistLift t) r = liftSign _ (twistLift t) o at e
    rw [e, ho, ← tubeSign_eq_liftSign _ ht.isSmoothOpenEmbedding.isLocalDiffeomorph]
    exact ht.tubeSign_eq a
  have h1 := const s hs p hp
  have h2 := const s' hs' q hq
  refine mul_right_cancel₀ (b := sphereSign k a * handleModelSign k 1 a) (fun c => ?_)
    (h1.trans h2.symm)
  rw [c, mul_zero] at h1
  exact zero_ne_one h1

theorem exists_handleDrag (hk : 2 ≤ k) (P : DegreeOneNormalMap.{u} w U A ξ k z)
    (hP : IsConnectedMap k P.map) (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f)
    (i j : ι) :
    ∃ (H : P.manifold → P.manifold) (Γ : C(Cover U P.map, Cover U P.map)) (r δ : ℝ),
      ContMDiff (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) ∞ H ∧
      (∀ x, Bijective (mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) H x)) ∧
      Injective H ∧
      (∀ x, (manifoldModel (2 * k + 1)).IsInteriorPoint x →
        (manifoldModel (2 * k + 1)).IsInteriorPoint (H x)) ∧
      (∀ y, (Γ y).1.1 = H y.1.1) ∧ 0 < r ∧ 0 < δ ∧
      (∀ l a (v : F₁), ‖v‖ ≤ r → Γ (f l (a, v)) = f l (a, v)) ∧
      (∀ u : F₁ × F₂, ‖u‖ < δ →
        Γ (f j (fibreTwist k (polarMap k (u + handleShift k)))) =
          f i (fibreTwist k (polarMap k u))) := by
  have hk0 : 0 < k := lt_of_lt_of_le two_pos hk
  have := pathConnectedSpace_cover_of_isConnectedMap U P.map
    (fun n hn => hP n (hn.trans (le_trans one_le_two hk)))
  have cov : IsCoveringMap (Cover.base U P.map) :=
    (Even.Cover.isQuotientCoveringMap_base U P.map).isCoveringMap
  have hsm (l : ι) : ContMDiff (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (f l p).1.1 := (hf.framed l).isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
  have hint (l : ι) (p) : (f l p).1.1 ∈ (manifoldModel (2 * k + 1)).interior P.manifold :=
    (hf.framed l).isInteriorPoint p
  have hinj (l : ι) : Injective fun p => (f l p).1.1 :=
    (hf.framed l).isSmoothOpenEmbedding.isOpenEmbedding.injective
  have hdisj {l l' : ι} (h : l ≠ l') (p q) : (f l p).1.1 ≠ (f l' q).1.1 := fun e =>
    Set.disjoint_left.1 (hf.disjoint h) (mem_range_self p) ⟨q, e.symm⟩
  have off (m : ι) (q : S × F₁) (hq : q.2 ≠ 0) (l : ι) (c : S) :
      (f l (c, 0)).1.1 ≠ (f m q).1.1 := by
    intro h
    by_cases e : l = m
    · subst e
      exact hq (congrArg Prod.snd (hinj l h)).symm
    · exact hdisj e _ _ h
  set sh := handleShift k with hsh
  have sh1 : sh.1 = handleCenter k + handleCenter k := rfl
  have c3 := norm_handleCenter k
  have tw (u : F₁ × F₂) (hu : ‖u.1 - handleCenter k‖ = 3) :
      (fibreTwist k (polarMap k u)).2 ≠ 0 := by
    intro h
    have h1 : fibreUnhalf k (polarMap k u).2 = 0 := by
      refine (swapHead k).injective ?_
      rw [map_zero]
      exact h
    have h2 : (polarMap k u).2 = 0 :=
      injective_fibreUnhalf k (h1.trans (fibreUnhalf_zero k).symm)
    have h3 := polarMap_snd_zero k u
    rw [h2, hu, PiLp.zero_apply] at h3
    norm_num at h3
  set q₀ := fibreTwist k (polarMap k sh) with hq₀
  set q₁ := fibreTwist k (polarMap k (0 : F₁ × F₂)) with hq₁
  have hq₀2 : q₀.2 ≠ 0 := tw sh (by rw [sh1, add_sub_cancel_left, c3])
  have hq₁2 : q₁.2 ≠ 0 := tw 0 (by rw [Prod.fst_zero, zero_sub, norm_neg, c3])
  set y₀ : Cover U P.map := f j q₀ with hy₀
  set y₁ : Cover U P.map := f i q₁ with hy₁
  set K : Set P.manifold := ⋃ l, range fun c : S => (f l (c, 0)).1.1 with hK
  have Kc : IsCompact K := isCompact_iUnion fun l =>
    isCompact_range ((hsm l).continuous.comp (continuous_id.prodMk continuous_const))
  let g (x : ι × Bool) (z : F₂) : ManifoldInterior (manifoldModel (2 * k + 1)) P.manifold :=
    ManifoldInterior.mk (f x.1 (capSphere' x.2 z, 0)).1.1 (hint _ _)
  have hg (x) : ContMDiff 𝓘(ℝ, F₂) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (g x) := fun z => by
    refine ManifoldInterior.contMDiffAt_iff_val.mpr ?_
    exact ((hsm x.1).comp ((contMDiff_capSphere' (d := k) x.2).prodMk
      (contMDiff_const (c := (0 : F₁))))).contMDiffAt
  obtain ⟨γ, hγ, hγl⟩ := exists_avoiding_path hk0 P.manifold P.map y₀ y₁
    (hint j q₀) (hint i q₁) g hg
    (fun x z h => off j q₀ hq₀2 x.1 _ (congrArg ManifoldInterior.val h))
    (fun x z h => off i q₁ hq₁2 x.1 _ (congrArg ManifoldInterior.val h))
  let W : Set (ManifoldInterior (manifoldModel (2 * k + 1)) P.manifold) :=
    ManifoldInterior.val ⁻¹' Kᶜ
  have hW : IsOpen W := Kc.isClosed.isOpen_compl.preimage ManifoldInterior.continuous_val
  have hγW : range γ ⊆ W := by
    rintro _ ⟨s, rfl⟩ h
    obtain ⟨l, c, hc⟩ := mem_iUnion.1 h
    obtain ⟨b, z, hz⟩ := exists_capSphere_eq c
    refine hγ s (l, b) z (ManifoldInterior.val_injective ?_)
    change (γ s).val = (f l (capSphere' b z, 0)).1.1
    rw [hz]
    exact hc.symm
  obtain ⟨F, hFs, hF0, hFc, hFW, τ, hτ, hτγ⟩ :=
    exists_isotopy_drag (EN := Fin (2 * k + 1) → ℝ) hW γ hγW
  obtain ⟨H₁, Γ₁, hH₁s, hJ₁, hH₁0, hHv, hfix, hH₁i, hΓ₁b, hΓ₁0, _⟩ :=
    exists_coverIsotopy (U := U) (m := 2 * k) P.map F hFs hF0 hFc
  set O₁ : Set P.manifold := (ManifoldInterior.val '' F.support)ᶜ with hO₁
  have O₁o : IsOpen O₁ := (hFc.image ManifoldInterior.continuous_val).isClosed.isOpen_compl
  have K₁ : K ⊆ O₁ := by
    rintro x hx ⟨y, hy, rfl⟩
    exact hFW hy hx
  have hΓ₁y : Γ₁ (1, y₀) = y₁ := by
    let cγ : C(I, P.manifold) := ⟨fun s => (γ s).val,
      ManifoldInterior.continuous_val.comp γ.continuous⟩
    let cτ : C(I, P.manifold) := ⟨fun s => (τ s).val,
      ManifoldInterior.continuous_val.comp τ.continuous⟩
    have h0 : cγ 0 = Cover.base U P.map y₀ := congrArg ManifoldInterior.val γ.source
    let β' : C(I, Cover U P.map) := cov.liftPath cγ y₀ h0
    have hβ' (s : I) : Cover.base U P.map (β' s) = cγ s :=
      congrFun (cov.liftPath_lifts cγ y₀ h0) s
    have h1 : β' 1 = y₁ := hγl β' (cov.liftPath_zero cγ y₀ h0) hβ'
    let β : C(I, Cover U P.map) := ⟨fun s => Γ₁ (s, y₀),
      Γ₁.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hhom : cτ.HomotopicRel cγ {0, 1} :=
      Path.Homotopic.map hτγ ⟨ManifoldInterior.val, ManifoldInterior.continuous_val⟩
    have h := lift_apply_one_eq cov β β' (by
      change Γ₁ (0, y₀) = β' 0
      rw [hΓ₁0]
      exact (cov.liftPath_zero cγ y₀ h0).symm) cτ cγ (fun s => by
        change (Γ₁ (s, y₀)).1.1 = (τ s).val
        rw [hΓ₁b, hτ]
        exact hHv s (ManifoldInterior.mk y₀.1.1 (hint _ _))) hβ' hhom
    exact h.trans h1
  let t' : FramedTube U P.map k := ⟨fun p => Γ₁ (1, f j p),
    Γ₁.continuous.comp (continuous_const.prodMk (f j).continuous)⟩
  have ht' : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) t' :=
    isFramedTube_lift_isotopy P (f j) (hf.framed j) H₁ Γ₁ hH₁s hJ₁ hH₁i hΓ₁b hΓ₁0 t'
      fun _ => rfl
  have lt' := ht'.isSmoothOpenEmbedding.isLocalDiffeomorph
  have lf := (hf.framed i).isSmoothOpenEmbedding.isLocalDiffeomorph
  have far (x : F₁) (hx : ‖x‖ < 1) : x + (handleCenter k + handleCenter k) ≠ handleCenter k := by
    intro h
    have e : x = -handleCenter k := by
      rw [eq_neg_iff_add_eq_zero]
      refine add_right_cancel (b := handleCenter k) ?_
      rw [zero_add, add_assoc]
      exact h
    rw [e, norm_neg, c3] at hx
    norm_num at hx
  have near (x : F₁) (hx : ‖x‖ < 1) : x ≠ handleCenter k := by
    intro h
    rw [h, c3] at hx
    norm_num at hx
  have sh0 : sh.1 ≠ handleCenter k := by
    have a := far 0 (by rw [norm_zero]; exact one_pos)
    rwa [zero_add] at a
  have z0 : (0 : F₁ × F₂).1 ≠ handleCenter k := near 0 (by rw [norm_zero]; exact one_pos)
  have val : twistLift t' sh = y₁ := hΓ₁y
  set κ : F₂ × F₁ → F₁ × F₂ := fun v => (ballSquash v.2, ballSquash v.1) with hκ
  set ν : F₁ × F₂ → F₂ × F₁ := fun u => (ballStretch u.2, ballStretch u.1) with hν
  have κs : ContDiff ℝ ∞ κ :=
    (contDiff_ballSquash.comp contDiff_snd).prodMk (contDiff_ballSquash.comp contDiff_fst)
  have κ0 : κ 0 = 0 := Prod.ext ballSquash_zero ballSquash_zero
  have νκ : ∀ v, ν (κ v) = v := fun v =>
    Prod.ext (ballStretch_ballSquash v.1) (ballStretch_ballSquash v.2)
  have ν0 : ν 0 = 0 := by
    conv_lhs => rw [← κ0]
    exact νκ 0
  have νd : ContDiffAt ℝ ∞ ν 0 := by
    have a : ContDiffAt ℝ ∞ (ballStretch : F₁ → F₁) (0 : F₁ × F₂).1 :=
      contDiffAt_ballStretch (by rw [Prod.fst_zero, norm_zero]; exact one_pos)
    have b : ContDiffAt ℝ ∞ (ballStretch : F₂ → F₂) (0 : F₁ × F₂).2 :=
      contDiffAt_ballStretch (by rw [Prod.snd_zero, norm_zero]; exact one_pos)
    exact (b.comp (0 : F₁ × F₂) contDiffAt_snd).prodMk (a.comp (0 : F₁ × F₂) contDiffAt_fst)
  set j₂ : F₂ × F₁ → P.manifold := fun v => (twistLift t' (κ v + sh)).1.1 with hj₂
  set g₂ : F₂ × F₁ → P.manifold := fun v => (twistLift (f i) (κ v)).1.1 with hg₂
  have mj (v : F₂ × F₁) : (κ v + sh).1 ≠ handleCenter k := far _ (norm_ballSquash_lt_one v.2)
  have mg (v : F₂ × F₁) : (κ v).1 ≠ handleCenter k := near _ (norm_ballSquash_lt_one v.2)
  have κm : ContMDiff 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, F₁ × F₂) ∞ κ := κs.contMDiff
  have κsh : ContMDiff 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, F₁ × F₂) ∞ fun v => κ v + sh :=
    (κs.add contDiff_const).contMDiff
  have hj₂s : ContMDiff 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1)) ∞ j₂ := fun v => by
    have a := (isLocalDiffeomorphAt_twistLift lt' (mj v)).contMDiffAt
    exact ContMDiffAt.comp (g := fun q => (twistLift t' q).1.1) (f := fun v => κ v + sh) v a
      κsh.contMDiffAt
  have hg₂s : ContMDiff 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1)) ∞ g₂ := fun v => by
    have a := (isLocalDiffeomorphAt_twistLift lf (mg v)).contMDiffAt
    exact ContMDiffAt.comp (g := fun q => (twistLift (f i) q).1.1) (f := κ) v a κm.contMDiffAt
  have j0 : j₂ 0 = y₁.1.1 := by
    change (twistLift t' (κ 0 + sh)).1.1 = y₁.1.1
    rw [κ0, zero_add, val]
  have g0 : g₂ 0 = y₁.1.1 := by
    change (twistLift (f i) (κ 0)).1.1 = y₁.1.1
    rw [κ0]
    rfl
  set E : (F₂ × F₁) →L[ℝ] F₁ × F₂ := fderiv ℝ κ 0 with hE
  have κd : HasFDerivAt κ E 0 := (κs.differentiable (by simp) 0).hasFDerivAt
  have Ei : Injective E := by
    have a : HasFDerivAt ν (fderiv ℝ ν 0) (κ 0) := by
      rw [κ0]
      exact (νd.differentiableAt (by simp)).hasFDerivAt
    have b := a.comp 0 κd
    have e : ν ∘ κ = id := funext νκ
    rw [e] at b
    have c := b.unique (hasFDerivAt_id (0 : F₂ × F₁))
    intro x y h
    have d := DFunLike.congr_fun c x
    have d' := DFunLike.congr_fun c y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at d d'
    rw [← d, ← d', h]
  have dim : Module.finrank ℝ (F₂ × F₁) = Module.finrank ℝ (F₁ × F₂) := by
    rw [Module.finrank_prod, Module.finrank_prod, add_comm]
  let Ee : (F₂ × F₁) ≃ₗ[ℝ] F₁ × F₂ := LinearEquiv.ofInjectiveOfFinrankEq E.toLinearMap Ei dim
  set Pd : (F₁ × F₂) →L[ℝ] (Fin (2 * k + 1) → ℝ) := liftDeriv (twistLift t') sh with hPd
  set Qd : (F₁ × F₂) →L[ℝ] (Fin (2 * k + 1) → ℝ) := liftDeriv (twistLift (f i)) 0 with hQd
  set L := modelSplit k with hL
  have Pb : Bijective Pd :=
    ((isLocalDiffeomorphAt_twistLift lt' sh0).mfderivToContinuousLinearEquiv (by simp)).bijective
  have Qb : Bijective Qd :=
    ((isLocalDiffeomorphAt_twistLift lf z0).mfderivToContinuousLinearEquiv (by simp)).bijective
  let Pe : (F₁ × F₂) ≃ₗ[ℝ] (Fin (2 * k + 1) → ℝ) := LinearEquiv.ofBijective Pd.toLinearMap Pb
  let Qe : (F₁ × F₂) ≃ₗ[ℝ] (Fin (2 * k + 1) → ℝ) := LinearEquiv.ofBijective Qd.toLinearMap Qb
  let Cl : (F₂ × F₁) →ₗ[ℝ] F₂ × F₁ :=
    Ee.symm.toLinearMap ∘ₗ (Pe.symm.toLinearMap ∘ₗ Qd.toLinearMap) ∘ₗ Ee.toLinearMap
  have djv (v : F₂ × F₁) : (show (F₂ × F₁) →L[ℝ] (Fin (2 * k + 1) → ℝ) from
      mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1)) j₂ 0) v = Pd (E v) := by
    have a : HasMFDerivAt 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, F₁ × F₂) (fun v => κ v + sh) 0 E :=
      (κd.add_const sh).hasMFDerivAt
    have b : HasMFDerivAt 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1))
        (fun q => (twistLift t' q).1.1) (κ 0 + sh) Pd := by
      rw [κ0, zero_add]
      exact ((isLocalDiffeomorphAt_twistLift lt' sh0).mdifferentiableAt (by simp)).hasMFDerivAt
    exact DFunLike.congr_fun (b.comp (0 : F₂ × F₁) a).mfderiv v
  have dgv (v : F₂ × F₁) : (show (F₂ × F₁) →L[ℝ] (Fin (2 * k + 1) → ℝ) from
      mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1)) g₂ 0) v = Qd (E v) := by
    have a : HasMFDerivAt 𝓘(ℝ, F₂ × F₁) 𝓘(ℝ, F₁ × F₂) κ 0 E := κd.hasMFDerivAt
    have b : HasMFDerivAt 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1))
        (fun q => (twistLift (f i) q).1.1) (κ 0) Qd := by
      rw [κ0]
      exact ((isLocalDiffeomorphAt_twistLift lf z0).mdifferentiableAt (by simp)).hasMFDerivAt
    exact DFunLike.congr_fun (b.comp (0 : F₂ × F₁) a).mfderiv v
  have hCd : 0 < LinearMap.det Cl := by
    have e1 : LinearMap.det Cl = LinearMap.det (Pe.symm.toLinearMap ∘ₗ Qd.toLinearMap) := by
      have a := LinearMap.det_conj (Pe.symm.toLinearMap ∘ₗ Qd.toLinearMap) Ee.symm
      rwa [LinearEquiv.symm_symm] at a
    set Am : (Fin (2 * k + 1) → ℝ) →ₗ[ℝ] (Fin (2 * k + 1) → ℝ) :=
      Pd.toLinearMap ∘ₗ L.symm.toLinearEquiv.toLinearMap with hAm
    set Bm : (Fin (2 * k + 1) → ℝ) →ₗ[ℝ] (Fin (2 * k + 1) → ℝ) :=
      Qd.toLinearMap ∘ₗ L.symm.toLinearEquiv.toLinearMap with hBm
    set Cm : (Fin (2 * k + 1) → ℝ) →ₗ[ℝ] (Fin (2 * k + 1) → ℝ) :=
      L.toLinearEquiv.toLinearMap ∘ₗ (Pe.symm.toLinearMap ∘ₗ Qd.toLinearMap) ∘ₗ
        L.symm.toLinearEquiv.toLinearMap with hCm
    have e2 : LinearMap.det Cm = LinearMap.det (Pe.symm.toLinearMap ∘ₗ Qd.toLinearMap) :=
      LinearMap.det_conj (Pe.symm.toLinearMap ∘ₗ Qd.toLinearMap) L.toLinearEquiv
    have e3 : Am ∘ₗ Cm = Bm := by
      refine LinearMap.ext fun x => ?_
      change Pd (L.symm (L (Pe.symm (Qd (L.symm x))))) = Qd (L.symm x)
      rw [L.symm_apply_apply]
      exact Pe.apply_symm_apply _
    have e4 : LinearMap.det Am * LinearMap.det Cm = LinearMap.det Bm := by
      rw [← LinearMap.det_comp, e3]
    have key := liftSign_twistLift_eq (le_trans one_le_two hk) P t' (f i) ht' (hf.framed i)
      sh0 z0
    have same : twistLift t' sh = twistLift (f i) 0 := val
    unfold liftSign at key
    rw [same] at key
    have key' := mul_left_cancel₀
      (show ((P.degreeOne.orientation.sign (twistLift (f i) 0) : ℤˣ) : ℤ) ≠ 0 from
        Units.ne_zero _) key
    change (SignType.sign (LinearMap.det Am) : ℤ) = (SignType.sign (LinearMap.det Bm) : ℤ)
      at key'
    have key'' : SignType.sign (LinearMap.det Am) = SignType.sign (LinearMap.det Bm) := by
      have h3 : Injective fun s : SignType => (s : ℤ) := by
        intro a b h
        cases a <;> cases b <;> first | rfl | (simp at h)
      exact h3 key'
    have Ane : LinearMap.det Am ≠ 0 :=
      (LinearEquiv.isUnit_det' (L.symm.toLinearEquiv.trans Pe)).ne_zero
    rw [e1, ← e2]
    rcases lt_or_gt_of_ne Ane with hn | hp
    · rw [sign_neg hn, eq_comm, sign_eq_neg_one_iff, ← e4] at key''
      exact pos_of_mul_neg_right key'' hn.le
    · rw [sign_pos hp, eq_comm, sign_eq_one_iff, ← e4] at key''
      exact pos_of_mul_pos_right key'' hp.le
  have hD (v : F₂ × F₁) : (show (F₂ × F₁) →L[ℝ] (Fin (2 * k + 1) → ℝ) from
      mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1)) g₂ 0) v =
      (show (F₂ × F₁) →L[ℝ] (Fin (2 * k + 1) → ℝ) from
        mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1)) j₂ 0)
          (Cl.toContinuousLinearMap v) := by
    rw [dgv, djv]
    have a : E (Cl.toContinuousLinearMap v) = Pe.symm (Qd (E v)) :=
      Ee.apply_symm_apply (Pe.symm (Qd (Ee v)))
    rw [a]
    exact (Pe.apply_symm_apply (Qd (E v))).symm
  have hjinj : Injective (mfderiv 𝓘(ℝ, F₂ × F₁) (manifoldModel (2 * k + 1)) j₂ 0) := by
    intro x y h
    have a : Pd (E x) = Pd (E y) := (djv x).symm.trans (h.trans (djv y))
    exact Ei (Pb.injective a)
  have hyK : y₁.1.1 ∉ K := fun h => by
    obtain ⟨l, c, hc⟩ := mem_iUnion.1 h
    exact off i q₁ hq₁2 l c hc
  obtain ⟨H₂, Γ₂, hH₂s, _, _, ⟨O₂, O₂o, K₂, hfix₂⟩, hH₂i, hΓ₂b, hΓ₂0, _, hev, hΓ₂y⟩ :=
    exists_finger_move P y₁ j₂ g₂ hj₂s hg₂s (fun _ => ht'.isInteriorPoint _)
      (fun _ => (hf.framed i).isInteriorPoint _) j0 g0 Cl.toContinuousLinearMap hCd hD hjinj K
      Kc.isClosed hyK
  set Γ : C(Cover U P.map, Cover U P.map) := ⟨fun y => Γ₂ (1, Γ₁ (1, y)),
    Γ₂.continuous.comp (continuous_const.prodMk
      (Γ₁.continuous.comp (continuous_const.prodMk continuous_id)))⟩ with hΓ
  have Γv (y) : Γ y = Γ₂ (1, Γ₁ (1, y)) := rfl
  have germ : ∀ᶠ u in 𝓝 (0 : F₁ × F₂), Γ₂ (1, twistLift t' (u + sh)) = twistLift (f i) u := by
    have νc : Tendsto ν (𝓝 0) (𝓝 0) := by
      have a : ContinuousAt ν 0 := νd.continuousAt
      unfold ContinuousAt at a
      rwa [ν0] at a
    have small : ∀ᶠ u in 𝓝 (0 : F₁ × F₂), ‖u‖ < 1 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const
        (by rw [norm_zero]; exact one_pos)
    have eq : ∀ᶠ u in 𝓝 (0 : F₁ × F₂),
        H₂.slice 1 (twistLift t' (u + sh)).1.1 = (twistLift (f i) u).1.1 := by
      filter_upwards [νc.eventually hev, small] with u hu hs
      have a : κ (ν u) = u :=
        Prod.ext (ballSquash_ballStretch ((norm_fst_le u).trans_lt hs))
          (ballSquash_ballStretch ((norm_snd_le u).trans_lt hs))
      change H₂.slice 1 (twistLift t' (κ (ν u) + sh)).1.1 = (twistLift (f i) (κ (ν u))).1.1 at hu
      rwa [a] at hu
    set Φ : F₁ × F₂ → Cover U P.map := fun u => Γ₂ (1, twistLift t' (u + sh)) with hΦ
    have Φc : ContinuousAt Φ 0 := by
      have a : ContinuousAt (twistLift t') (0 + sh) := by
        rw [zero_add]
        exact (continuousOn_twistLift t').continuousAt
          ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds sh0)
      exact (Γ₂.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.comp
        (a.comp (f := fun u : F₁ × F₂ => u + sh)
          (continuous_id.add continuous_const).continuousAt)
    have Ψc : ContinuousAt (twistLift (f i)) 0 :=
      (continuousOn_twistLift (f i)).continuousAt
        ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds z0)
    have Φ0 : Φ 0 = y₁ := by
      change Γ₂ (1, twistLift t' (0 + sh)) = y₁
      rw [zero_add, val, hΓ₂y]
    have Ψ0 : twistLift (f i) 0 = y₁ := rfl
    obtain ⟨e, he, hee⟩ := cov.isLocalHomeomorph y₁
    have h1 : ∀ᶠ u in 𝓝 (0 : F₁ × F₂), Φ u ∈ e.source :=
      Φc.preimage_mem_nhds (e.open_source.mem_nhds (by rw [Φ0]; exact he))
    have h2 : ∀ᶠ u in 𝓝 (0 : F₁ × F₂), twistLift (f i) u ∈ e.source :=
      Ψc.preimage_mem_nhds (e.open_source.mem_nhds (by rw [Ψ0]; exact he))
    filter_upwards [h1, h2, eq] with u a b c
    refine e.injOn a b ?_
    rw [← hee]
    change (Γ₂ (1, twistLift t' (u + sh))).1.1 = (twistLift (f i) u).1.1
    rw [hΓ₂b]
    exact c
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 germ
  set O : Set (S × F₁) := ⋂ l, (fun p => (f l p).1.1) ⁻¹' (O₁ ∩ O₂) with hO
  have Oo : IsOpen O := isOpen_iInter_of_finite fun l => (O₁o.inter O₂o).preimage (hsm l).continuous
  have core : (univ : Set S) ×ˢ ({0} : Set F₁) ⊆ O := by
    rintro ⟨c, v⟩ ⟨-, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    refine mem_iInter.2 fun l => ?_
    have a : (f l (c, 0)).1.1 ∈ K := mem_iUnion.2 ⟨l, c, rfl⟩
    exact ⟨K₁ a, K₂ a⟩
  obtain ⟨ρ₀, ρ₀0, th⟩ := (isCompact_univ.prod isCompact_singleton).exists_thickening_subset_open
    Oo core
  refine ⟨fun x => H₂.slice 1 (H₁.slice 1 x), Γ, ρ₀ / 2, δ,
    (hH₂s 1).1.comp (hH₁s 1).1, fun x => ?_, (H₂.slice 1).injective.comp (H₁.slice 1).injective,
    fun x h => hH₂i 1 _ (hH₁i 1 x h), fun y => ?_, half_pos ρ₀0, δ0, fun l a v hv => ?_,
    fun u hu => ?_⟩
  · exact bijective_mfderiv_of_inverse ((hH₂s 1).1.comp (hH₁s 1).1)
      ((hH₁s 1).2.comp (hH₂s 1).2)
      (fun x => by
        change (H₁.slice 1).symm ((H₂.slice 1).symm (H₂.slice 1 (H₁.slice 1 x))) = x
        rw [(H₂.slice 1).symm_apply_apply, (H₁.slice 1).symm_apply_apply])
      (fun x => by
        change H₂.slice 1 (H₁.slice 1 ((H₁.slice 1).symm ((H₂.slice 1).symm x))) = x
        rw [(H₁.slice 1).apply_symm_apply, (H₂.slice 1).apply_symm_apply]) x
  · rw [Γv, hΓ₂b, hΓ₁b]
  · have m : (a, v) ∈ O := by
      refine th (mem_thickening_iff.2 ⟨(a, 0), ⟨mem_univ _, rfl⟩, ?_⟩)
      rw [Prod.dist_eq, dist_self, dist_zero_right]
      exact max_lt ρ₀0 (lt_of_le_of_lt hv (half_lt_self ρ₀0))
    have m' := mem_iInter.1 m l
    set y := f l (a, v) with hy
    have s1 : Γ₁ (1, y) = y := by
      have e := cov.eq_of_comp_eq (g₁ := fun t : I => Γ₁ (t, y)) (g₂ := fun _ => y)
        (Γ₁.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
        (funext fun t => by
          change (Γ₁ (t, y)).1.1 = y.1.1
          rw [hΓ₁b]
          exact hfix t _ m'.1) 0 (hΓ₁0 y)
      exact congrFun e 1
    have s2 : Γ₂ (1, y) = y := by
      have e := cov.eq_of_comp_eq (g₁ := fun t : I => Γ₂ (t, y)) (g₂ := fun _ => y)
        (Γ₂.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
        (funext fun t => by
          change (Γ₂ (t, y)).1.1 = y.1.1
          rw [hΓ₂b]
          exact hfix₂ t _ m'.2) 0 (hΓ₂0 y)
      exact congrFun e 1
    rw [Γv, s1, s2]
  · have a := hδ (y := u) (by rwa [dist_zero_right])
    exact (Γv _).trans a

end Drag

end Novikov.WallSurgery.Odd
