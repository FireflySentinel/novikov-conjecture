module

public import Novikov.WallSurgery.Tori.Cobordism
public import Novikov.WallSurgery.Tori.Cover
public import Novikov.WallSurgery.Odd.Reversal

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab)
open _root_.Novikov (reflectionEquiv)
open _root_.Novikov.WallSurgery.Odd (lastReflection sphereReflection lastReflection_apply
  lastReflection_lastReflection ofLp_lastReflection coe_sphereReflection)
variable {k n : ℕ} {y y' : StructureRep k n}

def discReflection (k : ℕ) : Disc (k + 1) ≃ₜ Disc (k + 1) :=
  (lastReflection k).toHomeomorph.subtype fun x => by
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, LinearIsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.norm_map]

def targetReflection (k n : ℕ) : C(Target (k + 1) n, Target (k + 1) n) :=
  ⟨fun z => (discReflection k z.1, z.2),
    ((discReflection k).continuous.comp continuous_fst).prodMk continuous_snd⟩

theorem targetReflection_fst (z : Target (k + 1) n) :
    ((targetReflection k n z).1 : EuclideanSpace ℝ (Fin (k + 1))) = lastReflection k z.1 := rfl

theorem targetReflection_snd (z : Target (k + 1) n) : (targetReflection k n z).2 = z.2 := rfl

theorem targetReflection_targetReflection (z : Target (k + 1) n) :
    targetReflection k n (targetReflection k n z) = z :=
  Prod.ext (Subtype.ext (lastReflection_lastReflection k _)) rfl

theorem abs_lastReflection_last (x : EuclideanSpace ℝ (Fin (k + 1))) :
    |lastReflection k x (Fin.last k)| = |x (Fin.last k)| := by
  rw [lastReflection_apply, ite_eq_left rfl, abs_neg]

theorem sphereReflection_mem_equatorBand {u : HandleSphere (k + 1)} (hu : u ∈ equatorBand k) :
    sphereReflection k u ∈ equatorBand k := by
  change |lastReflection k u.1 (Fin.last k)| < Real.sin (Real.pi / 8)
  rw [abs_lastReflection_last]
  exact hu

theorem sphereReflection_sphereReflection (u : HandleSphere (k + 1)) :
    sphereReflection k (sphereReflection k u) = u :=
  Subtype.ext (lastReflection_lastReflection k _)

theorem targetReflection_mem_radial {I : Set ℝ} {z : Target (k + 1) n}
    (hz : ∃ u ∈ equatorBand k, ∃ r ∈ I,
      (z.1 : EuclideanSpace ℝ (Fin (k + 1))) = r • (u : EuclideanSpace ℝ (Fin (k + 1)))) :
    ∃ u ∈ equatorBand k, ∃ r ∈ I,
      ((targetReflection k n z).1 : EuclideanSpace ℝ (Fin (k + 1))) =
        r • (u : EuclideanSpace ℝ (Fin (k + 1))) := by
  obtain ⟨u, hu, r, hr, h⟩ := hz
  refine ⟨sphereReflection k u, sphereReflection_mem_equatorBand hu, r, hr, ?_⟩
  rw [targetReflection_fst, h, map_smul, coe_sphereReflection]

theorem targetReflection_mem_collarImage_iff (z : Target (k + 1) n) :
    targetReflection k n z ∈ collarImage (k + 1) n (equatorBand k) ↔
      z ∈ collarImage (k + 1) n (equatorBand k) :=
  ⟨fun h => targetReflection_targetReflection z ▸ targetReflection_mem_radial h,
    targetReflection_mem_radial⟩

def collarFlip (a : collarDomain (k + 1) n (equatorBand k)) :
    collarDomain (k + 1) n (equatorBand k) :=
  ⟨(sphereReflection k a.1.1, a.1.2.1, a.1.2.2),
    ⟨sphereReflection_mem_equatorBand a.2.1, a.2.2⟩⟩

theorem collarFlip_collarFlip (a : collarDomain (k + 1) n (equatorBand k)) :
    collarFlip (collarFlip a) = a :=
  Subtype.ext (Prod.ext (sphereReflection_sphereReflection _) rfl)

theorem continuous_collarFlip : Continuous (collarFlip (k := k) (n := n)) :=
  Continuous.subtype_mk (((sphereReflection k).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _

theorem isLocalDiffeomorph_collarFlip :
    IsLocalDiffeomorph (collarModel (k + 1) n) (collarModel (k + 1) n) ∞
      (collarFlip (k := k) (n := n)) := fun a => by
  set F : (HandleSphere (k + 1) × (Fin n → ℝ) × unitInterval)
      ≃ₘ⟮collarModel (k + 1) n, collarModel (k + 1) n⟯
      (HandleSphere (k + 1) × (Fin n → ℝ) × unitInterval) :=
    (sphereReflection k).prodCongr (Diffeomorph.refl _ ((Fin n → ℝ) × unitInterval) ∞)
  have v₁ := isLocalDiffeomorphAt_opensVal (I := collarModel (k + 1) n)
    (collarDomain (k + 1) n (equatorBand k)) a
  have v₂ := isLocalDiffeomorphAt_opensVal (I := collarModel (k + 1) n)
    (collarDomain (k + 1) n (equatorBand k)) (collarFlip a)
  have hinv := v₂.localInverse_isLocalDiffeomorphAt
  have hF' := F.isLocalDiffeomorph a.1
  have hev : ∀ᶠ b in 𝓝 a, v₂.localInverse (collarFlip b).1 = collarFlip b :=
    continuous_collarFlip.continuousAt.eventually v₂.localInverse_eventuallyEq_left
  refine isLocalDiffeomorphAt_chain (I₂ := collarModel (k + 1) n) (I₃ := collarModel (k + 1) n)
    inferInstance inferInstance inferInstance inferInstance Subtype.val F v₂.localInverse
    v₁ hF' hinv ?_
  filter_upwards [hev] with b hb
  exact hb.symm

theorem collarPoint_collarFlip (a : collarDomain (k + 1) n (equatorBand k)) :
    collarPoint (collarFlip a).1 = targetReflection k n (collarPoint a.1) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [targetReflection_fst]
  exact (map_smul (lastReflection k) _ _).symm

def flipCoord (k n : ℕ) :
    ((Fin (k + 1) → ℝ) × (Fin n → ℝ)) ≃L[ℝ] ((Fin (k + 1) → ℝ) × (Fin n → ℝ)) :=
  (reflectionEquiv k).prodCongr (ContinuousLinearEquiv.refl ℝ _)

def flipAmbient (k n : ℕ) : (Fin (k + 1 + n) → ℝ) ≃L[ℝ] (Fin (k + 1 + n) → ℝ) :=
  (appendStab (k + 1) n).symm.trans ((flipCoord k n).trans (appendStab (k + 1) n))

theorem flipCoord_flipCoord (q : (Fin (k + 1) → ℝ) × (Fin n → ℝ)) :
    flipCoord k n (flipCoord k n q) = q := by
  have h : ∀ x : Fin (k + 1) → ℝ, reflectionEquiv k (reflectionEquiv k x) = x := fun x => by
    have e := congrArg WithLp.ofLp (lastReflection_lastReflection k (WithLp.toLp 2 x))
    rwa [ofLp_lastReflection, ofLp_lastReflection] at e
  exact Prod.ext (h q.1) rfl

theorem flipAmbient_flipAmbient_appendStab (q : (Fin (k + 1) → ℝ) × (Fin n → ℝ)) :
    flipAmbient k n (appendStab (k + 1) n (flipCoord k n q)) = appendStab (k + 1) n q := by
  change appendStab (k + 1) n (flipCoord k n ((appendStab (k + 1) n).symm
    (appendStab (k + 1) n (flipCoord k n q)))) = _
  rw [(appendStab (k + 1) n).symm_apply_apply, flipCoord_flipCoord]

theorem collarCoord_collarFlip (a : collarDomain (k + 1) n (equatorBand k)) :
    collarCoord (collarFlip a) = flipCoord k n (collarCoord a) := by
  refine Prod.ext ?_ rfl
  change WithLp.ofLp ((collarPoint (collarFlip a).1 : Target (k + 1) n).1 :
    EuclideanSpace ℝ (Fin (k + 1))) = _
  rw [collarPoint_collarFlip, targetReflection_fst, ofLp_lastReflection]
  rfl

theorem mfderiv_collarCoord_collarFlip (a : collarDomain (k + 1) n (equatorBand k))
    (v : TangentSpace (collarModel (k + 1) n) a) :
    mfderiv (collarModel (k + 1) n) 𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord
        (collarFlip a)
        (mfderiv (collarModel (k + 1) n) (collarModel (k + 1) n) collarFlip a v) =
      flipCoord k n (mfderiv (collarModel (k + 1) n) 𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ))
        collarCoord a v) := by
  have hc : ∀ b : collarDomain (k + 1) n (equatorBand k),
      MDifferentiableAt (collarModel (k + 1) n) 𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ))
        collarCoord b := fun b => (mdifferentiable_collarCoord b).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (collarModel (k + 1) n) (collarModel (k + 1) n)
      (collarFlip (k := k) (n := n)) a :=
    (isLocalDiffeomorph_collarFlip a).contMDiffAt.mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp a (hc (collarFlip a)) hf
  have h₂ := mfderiv_comp a (I'' := 𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)))
    (flipCoord k n).differentiableAt.mdifferentiableAt (hc a)
  have e : collarCoord ∘ collarFlip (k := k) (n := n) = flipCoord k n ∘ collarCoord :=
    funext collarCoord_collarFlip
  rw [e, h₂, mfderiv_eq_fderiv, (flipCoord k n).fderiv] at h₁
  exact (DFunLike.congr_fun h₁ v).symm

def Coefficient.reflect (ξ : Coefficient (k + 1) n (equatorBand k)) :
    Coefficient (k + 1) n (equatorBand k) where
  bundle := ξ.bundle.pullback (targetReflection k n)
  triv := ξ.triv.comp (targetReflection k n)
  triv_proj z w := ξ.triv_proj (targetReflection k n z) w
  bijOn_triv z hz := ξ.bijOn_triv (targetReflection k n z) (targetReflection_mem_radial hz)

variable {ξ : Coefficient (k + 1) n (equatorBand k)}

theorem NormalRep.proj_reflect (x : NormalRep ξ) (p : x.manifold) :
    (ξ.reflect.bundle.pullback ((targetReflection k n).comp x.map)).proj p =
      (ξ.bundle.pullback x.map).proj p :=
  congrArg ξ.bundle.proj (targetReflection_targetReflection (x.map p))

def NormalRep.reflectFraming (x : NormalRep ξ) :
    StableFraming (manifoldModel (k + 1 + n))
      (ξ.reflect.bundle.pullback ((targetReflection k n).comp x.map)) x.stab where
  toFun p := ((flipAmbient k n).prodCongr (ContinuousLinearEquiv.refl ℝ _)
    ).toContinuousLinearMap.comp (x.framing.toFun p)
  continuous := ((flipAmbient k n).prodCongr (ContinuousLinearEquiv.refl ℝ _)
    ).continuous.comp x.framing.continuous
  apply_proj p v w u := by
    refine congrArg ((flipAmbient k n).prodCongr (ContinuousLinearEquiv.refl ℝ _)) ?_
    rw [x.proj_reflect]
    exact x.framing.apply_proj p v w u
  bijOn p := by
    rw [x.proj_reflect]
    exact (Bijective.bijOn_univ ((flipAmbient k n).prodCongr
      (ContinuousLinearEquiv.refl ℝ _)).bijective).comp (x.framing.bijOn p)

def NormalRep.reflect (x : NormalRep ξ) : NormalRep ξ.reflect where
  manifold := x.manifold
  map := (targetReflection k n).comp x.map
  norm_map p hp := by
    rw [ContinuousMap.comp_apply, targetReflection_fst, LinearIsometryEquiv.norm_map]
    exact x.norm_map p hp
  collar :=
    { toFun := x.collar.toFun ∘ collarFlip
      isLocalDiffeomorph := fun a => by
        have h₁ := isLocalDiffeomorph_collarFlip (k := k) (n := n) a
        have h₂ := x.collar.isLocalDiffeomorph (collarFlip a)
        exact isLocalDiffeomorphAt_chain (I₂ := collarModel (k + 1) n)
          (I₃ := manifoldModel (k + 1 + n)) inferInstance inferInstance inferInstance inferInstance
          collarFlip x.collar.toFun id h₁ h₂
          ((Diffeomorph.refl (manifoldModel (k + 1 + n)) x.manifold ∞).isLocalDiffeomorph _)
          EventuallyEq.rfl
      eq_iff := fun a b => by
        refine (x.collar.eq_iff _ _).trans ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨?_, h₂, h₃⟩,
          fun ⟨h₁, h₂, h₃⟩ => ⟨congrArg (sphereReflection k) h₁, h₂, h₃⟩⟩
        have h := congrArg (sphereReflection k) h₁
        change sphereReflection k (sphereReflection k a.1.1) =
          sphereReflection k (sphereReflection k b.1.1) at h
        rwa [sphereReflection_sphereReflection, sphereReflection_sphereReflection] at h
      map_toFun := fun a => by
        change targetReflection k n (x.map (x.collar.toFun (collarFlip a))) = _
        rw [x.collar.map_toFun, collarPoint_collarFlip, targetReflection_targetReflection]
      range_toFun := by
        have hs : Surjective (collarFlip (k := k) (n := n)) := fun a =>
          ⟨collarFlip a, collarFlip_collarFlip a⟩
        rw [hs.range_comp, x.collar.range_toFun]
        ext p
        exact (targetReflection_mem_collarImage_iff (x.map p)).symm }
  stab := x.stab
  framing := x.reflectFraming
  framing_collar a ha v w u := by
    have hc : MDifferentiableAt (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
        x.collar.toFun (collarFlip a) :=
      (x.collar.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt (by simp)
    have hf : MDifferentiableAt (collarModel (k + 1) n) (collarModel (k + 1) n)
        (collarFlip (k := k) (n := n)) a :=
      (isLocalDiffeomorph_collarFlip a).contMDiffAt.mdifferentiableAt (by simp)
    have hd : mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
        (x.collar.toFun ∘ collarFlip) a v =
        mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) x.collar.toFun (collarFlip a)
          (mfderiv (collarModel (k + 1) n) (collarModel (k + 1) n) collarFlip a v) :=
      mfderiv_comp_apply a hc hf v
    have h := x.framing_collar (collarFlip a) ha
      (mfderiv (collarModel (k + 1) n) (collarModel (k + 1) n) collarFlip a v) w u
    rw [mfderiv_collarCoord_collarFlip] at h
    change ((flipAmbient k n).prodCongr (ContinuousLinearEquiv.refl ℝ _))
      (x.framing.toFun (x.collar.toFun (collarFlip a))
        (mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
          (x.collar.toFun ∘ collarFlip) a v, w, u)) = _
    rw [hd]
    refine (congrArg _ h).trans (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact flipAmbient_flipAmbient_appendStab _
    · change ξ.triv (x.map (x.collar.toFun (collarFlip a))) w =
        ξ.triv (targetReflection k n (targetReflection k n
          (x.map (x.collar.toFun (collarFlip a))))) w
      rw [targetReflection_targetReflection]

theorem lastReflection_hemisphere (v : EuclideanSpace ℝ (Fin k)) :
    lastReflection k (hemisphere v) = reflectedHemisphere v := by
  ext i
  rw [lastReflection_apply]
  induction i using Fin.lastCases with
  | last => simp [hemisphere, reflectedHemisphere]
  | cast i => simp [hemisphere, reflectedHemisphere, Fin.castSucc_ne_last]

theorem lastReflection_reflectedHemisphere (v : EuclideanSpace ℝ (Fin k)) :
    lastReflection k (reflectedHemisphere v) = hemisphere v := by
  rw [← lastReflection_hemisphere, lastReflection_lastReflection]

theorem targetReflection_mem_lowerTarget_iff (z : Target (k + 1) n) :
    targetReflection k n z ∈ lowerTarget k n ↔ z ∈ upperTarget k n := by
  change ‖((targetReflection k n z).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 ∧
      ((targetReflection k n z).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ≤ 0 ↔
    ‖(z.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 ∧
      0 ≤ (z.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)
  rw [targetReflection_fst, LinearIsometryEquiv.norm_map, lastReflection_apply, ite_eq_left rfl,
    neg_nonpos]

theorem targetReflection_mem_upperTarget_iff (z : Target (k + 1) n) :
    targetReflection k n z ∈ upperTarget k n ↔ z ∈ lowerTarget k n := by
  rw [← targetReflection_mem_lowerTarget_iff, targetReflection_targetReflection]

theorem NormalRep.lowerFace_reflect (x : NormalRep ξ) : lowerFace x.reflect = upperFace x := by
  ext p
  exact and_congr Iff.rfl (targetReflection_mem_lowerTarget_iff (x.map p))

theorem NormalRep.upperFace_reflect (x : NormalRep ξ) : upperFace x.reflect = lowerFace x := by
  ext p
  exact and_congr Iff.rfl (targetReflection_mem_upperTarget_iff (x.map p))

theorem NormalRep.isLowerBoundary_reflect (x : NormalRep ξ)
    (h : IsUpperBoundary ⟨ξ, x⟩ y') : IsLowerBoundary ⟨ξ.reflect, x.reflect⟩ y' := by
  obtain ⟨i, hi, hr, hm⟩ := h
  refine ⟨i, hi, hr.trans x.lowerFace_reflect.symm, fun q => ⟨?_, (hm q).2⟩⟩
  exact (congrArg (lastReflection k) (hm q).1).trans (lastReflection_hemisphere _)

theorem NormalRep.isUpperBoundary_reflect (x : NormalRep ξ)
    (h : IsLowerBoundary ⟨ξ, x⟩ y) : IsUpperBoundary ⟨ξ.reflect, x.reflect⟩ y := by
  obtain ⟨i, hi, hr, hm⟩ := h
  refine ⟨i, hi, hr.trans x.upperFace_reflect.symm, fun q => ⟨?_, (hm q).2⟩⟩
  exact (congrArg (lastReflection k) (hm q).1).trans (lastReflection_reflectedHemisphere _)

def Cobordism.reverse (c : Cobordism y y') : Cobordism y' y where
  data := ⟨c.data.1.reflect, c.data.2.reflect⟩
  lower := c.data.2.isLowerBoundary_reflect c.upper
  upper := c.data.2.isUpperBoundary_reflect c.lower

end Novikov.WallSurgery.Tori
