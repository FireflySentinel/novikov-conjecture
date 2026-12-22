module

public import Novikov.WallSurgery.Tori.AlignCollar

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (appendStab StableFraming)

variable {k n : ℕ} {y y' : StructureRep k n}

abbrev FaceModel (k n : ℕ) := (Fin (k + n) → ℝ) × ℝ

def faceSum (k : ℕ) (v : EuclideanSpace ℝ (Fin k)) :
    (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
  ContinuousLinearMap.id ℝ _ - (2 : ℝ) • (∑ i, (WithLp.ofLp (hemisphere v)) i •
    ContinuousLinearMap.proj (R := ℝ) i).smulRight (WithLp.ofLp (hemisphere v))

theorem faceSum_apply (v : EuclideanSpace ℝ (Fin k)) (a : Fin (k + 1) → ℝ) :
    faceSum k v a = a - (2 * ∑ i, hemisphere v i * a i) • WithLp.ofLp (hemisphere v) := by
  change a - (2 : ℝ) • ((∑ i, (WithLp.ofLp (hemisphere v)) i •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) i) a) •
      WithLp.ofLp (hemisphere v) = _
  rw [sum_apply, smul_smul]
  rfl

theorem faceReflection_appendStab (v : EuclideanSpace ℝ (Fin k)) (a : Fin (k + 1) → ℝ)
    (b : Fin n → ℝ) : faceReflection n v (appendStab (k + 1) n (a, b)) =
      flipAmbient k n (appendStab (k + 1) n (faceSum k v a, b)) := by
  change flipAmbient k n (appendStab (k + 1) n
    (faceSum k v ((appendStab (k + 1) n).symm (appendStab (k + 1) n (a, b))).1,
      ((appendStab (k + 1) n).symm (appendStab (k + 1) n (a, b))).2)) = _
  rw [(appendStab (k + 1) n).symm_apply_apply]

theorem sum_sq_hemisphere (v : EuclideanSpace ℝ (Fin k)) :
    ∑ i, hemisphere v i * hemisphere v i = 1 := by
  have h : ‖hemisphere v‖ = 1 := by
    rw [hemisphere_eq_hemiBall]
    exact norm_hemiBall (one_pow 2) v
  have e := EuclideanSpace.norm_sq_eq (hemisphere v)
  rw [h, one_pow] at e
  rw [e]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]

theorem faceSum_faceSum (v : EuclideanSpace ℝ (Fin k)) (a : Fin (k + 1) → ℝ) :
    faceSum k v (faceSum k v a) = a := by
  have h : ∑ i, hemisphere v i * faceSum k v a i = -∑ i, hemisphere v i * a i := by
    have e : ∀ i, hemisphere v i * faceSum k v a i = hemisphere v i * a i -
        (2 * ∑ j, hemisphere v j * a j) * (hemisphere v i * hemisphere v i) := fun i => by
      rw [faceSum_apply]
      change hemisphere v i * (a i - (2 * ∑ j, hemisphere v j * a j) * hemisphere v i) = _
      ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sq_hemisphere]
    ring
  rw [faceSum_apply v (faceSum k v a), h, faceSum_apply]
  module

theorem faceReflection_bijective (v : EuclideanSpace ℝ (Fin k)) :
    Bijective (faceReflection n v) := by
  have h : Injective (faceReflection n v) := by
    intro x z hxz
    obtain ⟨⟨a, b⟩, rfl⟩ := (appendStab (k + 1) n).surjective x
    obtain ⟨⟨c, d⟩, rfl⟩ := (appendStab (k + 1) n).surjective z
    rw [faceReflection_appendStab, faceReflection_appendStab] at hxz
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((appendStab (k + 1) n).injective
      ((flipAmbient k n).injective hxz))
    have h₃ := congrArg (faceSum k v) h₁
    rw [faceSum_faceSum, faceSum_faceSum] at h₃
    exact congrArg _ (Prod.ext h₃ h₂)
  exact ⟨h, (LinearMap.injective_iff_surjective (f := (faceReflection n v).toLinearMap)).1 h⟩

theorem continuous_faceReflection {X : Type*} [TopologicalSpace X]
    {v : X → EuclideanSpace ℝ (Fin k)} (hv : Continuous v) :
    Continuous fun x => faceReflection n (v x) := by
  have hp : Continuous fun x => WithLp.ofLp (hemisphere (v x)) := by
    have h : Continuous fun x => hemisphere (v x) :=
      ((contDiff_hemiBall (k := k) 1).continuous.comp hv).congr fun x =>
        (hemisphere_eq_hemiBall _).symm
    exact (PiLp.continuous_ofLp 2 _).comp h
  refine continuous_clm_apply.2 fun z => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := (appendStab (k + 1) n).surjective z
  simp only [faceReflection_appendStab, faceSum_apply]
  refine (flipAmbient k n).continuous.comp ((appendStab (k + 1) n).continuous.comp
    ((continuous_const.sub ?_).prodMk continuous_const))
  exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hp).mul continuous_const)).smul hp

def faceDeriv {c : Cobordism y y'} (κ : y'.manifold × unitInterval → c.data.2.manifold)
    (q : y'.manifold) : FaceModel k n →L[ℝ] (Fin (k + 1 + n) → ℝ) :=
  (show ((Fin (k + n) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
    mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) κ (q, 0)).comp
    ((ContinuousLinearMap.id ℝ (Fin (k + n) → ℝ)).prodMap
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))

variable {c : Cobordism y y'} {m : c.Marking} {κ : y'.manifold × unitInterval → c.data.2.manifold}

theorem Cobordism.Marking.IsFaceCollar.bijective_faceDeriv (hκ : m.IsFaceCollar κ)
    (q : y'.manifold) : Bijective (faceDeriv κ q) := by
  have h₁ : Injective (faceDeriv κ q) := by
    intro x z hxz
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((hκ.exists_smooth q).2 hxz)
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) h₂
    change x.2 * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 =
      z.2 * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 at h
    exact Prod.ext h₁ (by simpa using h)
  refine ⟨h₁, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (faceDeriv κ q).toLinearMap) ?_).1 h₁⟩
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_self]
  omega

theorem Cobordism.Marking.IsFaceCollar.faceDeriv_eq (hκ : m.IsFaceCollar κ) (q : y'.manifold)
    (a : TangentSpace (manifoldModel (k + n)) q) (r : ℝ) :
    faceDeriv κ q (a, r) =
      (show Fin (k + 1 + n) → ℝ from
        mfderiv (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) (fun p => κ (p, 0)) q a) +
      r • (show Fin (k + 1 + n) → ℝ from m.faceNormal κ q) := by
  obtain ⟨⟨U, hU, hqU, hs⟩, -⟩ := hκ.exists_smooth q
  have hd : MDifferentiableAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) κ
      (q, 0) := (hs.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
  have h := mfderiv_prod_eq_add_apply (I := manifoldModel (k + n)) (I' := 𝓡∂ 1)
    (I'' := manifoldModel (k + 1 + n)) (p := (q, (0 : unitInterval)))
    (v := (a, r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) hd
  refine h.trans (congrArg₂ (· + ·) rfl ?_)
  exact map_smul (mfderiv (𝓡∂ 1) (manifoldModel (k + 1 + n)) (fun τ => κ (q, τ)) 0) r
    (show TangentSpace (𝓡∂ 1) (0 : unitInterval) from EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

def faceChart (y : StructureRep k n) (q₀ q : y.manifold) : FaceModel k n ≃L[ℝ] FaceModel k n := by
  classical
  exact if h : q ∈ (trivializationAt (Fin (k + n) → ℝ)
      (TangentSpace (manifoldModel (k + n))) q₀).baseSet then
    (show (Fin (k + n) → ℝ) ≃L[ℝ] (Fin (k + n) → ℝ) from
      ((trivializationAt (Fin (k + n) → ℝ) (TangentSpace (manifoldModel (k + n)))
        q₀).continuousLinearEquivAt ℝ q h).symm).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  else ContinuousLinearEquiv.refl ℝ _

theorem continuousAt_framing_faceDeriv (hκ : m.IsFaceCollar κ) {η} {s : ℕ}
    (F : StableFraming (manifoldModel (k + 1 + n)) η s) (q₀ : y'.manifold) (t : FaceModel k n)
    (w : Fin η.amb → ℝ) (u : Fin s → ℝ) :
    ContinuousAt (fun q => F.toFun (κ (q, 0)) (faceDeriv κ q (faceChart y' q₀ q t), w, u)) q₀ := by
  set e := trivializationAt (Fin (k + n) → ℝ) (TangentSpace (manifoldModel (k + n))) q₀ with he
  have hq₀ : q₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q₀
  obtain ⟨⟨U, hU, hqU, hs⟩, -⟩ := hκ.exists_smooth q₀
  set v₁ : TangentBundle (𝓡∂ 1) unitInterval :=
    ⟨0, t.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟩ with hv₁
  set P : y'.manifold → TangentBundle ((manifoldModel (k + n)).prod (𝓡∂ 1))
      (y'.manifold × unitInterval) := fun q =>
    (equivTangentBundleProd (manifoldModel (k + n)) y'.manifold (𝓡∂ 1) unitInterval).symm
      (e.toOpenPartialHomeomorph.symm (q, t.1), v₁) with hP
  have hPc : ContinuousAt P q₀ := by
    have h₁ : ContinuousAt (fun q => e.toOpenPartialHomeomorph.symm (q, t.1)) q₀ := by
      have h₂ : (q₀, t.1) ∈ e.target := e.mem_target.2 hq₀
      exact ContinuousAt.comp (g := e.toOpenPartialHomeomorph.symm)
        (e.toOpenPartialHomeomorph.continuousAt_symm h₂) (Continuous.prodMk_left t.1).continuousAt
    exact ((contMDiff_equivTangentBundleProd_symm (I := manifoldModel (k + n))
      (M := y'.manifold) (I' := 𝓡∂ 1) (M' := unitInterval) (n := ∞)).continuous.continuousAt).comp
        (h₁.prodMk continuousAt_const)
  have hbase : ∀ᶠ q in 𝓝 q₀, q ∈ e.baseSet := e.open_baseSet.mem_nhds hq₀
  have hPv : ∀ q ∈ e.baseSet, P q =
      ⟨(q, 0), ((faceChart y' q₀ q t).1, t.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))⟩ := by
    intro q hq
    have h₁ : e.toOpenPartialHomeomorph.symm (q, t.1) = ⟨q, e.symm q t.1⟩ := (e.mk_symm hq t.1).symm
    have h₂ : (faceChart y' q₀ q t).1 = e.symm q t.1 := by
      rw [faceChart, dite_eq_left hq]
      rfl
    rw [hP]
    dsimp only
    rw [h₁, h₂]
    rfl
  set π₀ := TotalSpace.proj (F := (Fin (k + n) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (E := TangentSpace ((manifoldModel (k + n)).prod (𝓡∂ 1))
      (M := y'.manifold × unitInterval)) with hπ₀
  have htm : ContinuousOn (tangentMapWithin ((manifoldModel (k + n)).prod (𝓡∂ 1))
      (manifoldModel (k + 1 + n)) κ U) (π₀ ⁻¹' U) :=
    hs.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn
  have hproj : Continuous π₀ := FiberBundle.continuous_proj _ _
  have hP0 : P q₀ ∈ π₀ ⁻¹' U := by
    change (P q₀).proj ∈ U
    rw [hPv q₀ hq₀]
    exact hqU
  have hcomp : ContinuousAt (fun q => tangentMapWithin ((manifoldModel (k + n)).prod (𝓡∂ 1))
      (manifoldModel (k + 1 + n)) κ U (P q)) q₀ :=
    ContinuousAt.comp (g := tangentMapWithin ((manifoldModel (k + n)).prod (𝓡∂ 1))
      (manifoldModel (k + 1 + n)) κ U)
      (htm.continuousAt ((hU.preimage hproj).mem_nhds hP0)) hPc
  have hF : Continuous fun z : TangentBundle (manifoldModel (k + 1 + n)) c.data.2.manifold =>
      F.toFun z.proj (z.2, w, u) :=
    F.continuous.comp (continuous_id.prodMk continuous_const)
  refine (hF.continuousAt.comp hcomp).congr ?_
  have hmem : ∀ᶠ q in 𝓝 q₀, (q, (0 : unitInterval)) ∈ U :=
    (hU.preimage (Continuous.prodMk_left (0 : unitInterval))).mem_nhds hqU
  filter_upwards [hbase, hmem] with q hq hqm
  change F.toFun _ ((tangentMapWithin ((manifoldModel (k + n)).prod (𝓡∂ 1))
    (manifoldModel (k + 1 + n)) κ U (P q)).2, w, u) = _
  rw [hPv q hq]
  change F.toFun (κ (q, 0)) (mfderivWithin ((manifoldModel (k + n)).prod (𝓡∂ 1))
    (manifoldModel (k + 1 + n)) κ U (q, 0)
      ((faceChart y' q₀ q t).1, t.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), w, u) = _
  rw [mfderivWithin_of_isOpen hU hqm]
  have h₃ : (faceChart y' q₀ q t).2 = t.2 := by
    rw [faceChart, dite_eq_left hq]
    rfl
  change _ = F.toFun (κ (q, 0)) (mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1))
    (manifoldModel (k + 1 + n)) κ (q, 0)
      ((faceChart y' q₀ q t).1, (faceChart y' q₀ q t).2 •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), w, u)
  rw [h₃]

theorem hemisphere_collarPoint {a : collarDomain k n ⊤} :
    hemisphere ((collarPoint a.1 : Target k n).1 : EuclideanSpace ℝ (Fin k)) =
      (faceSphere a.1.1 (a.1.2.2 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) := by
  have hσ1 : (a.1.2.2 : ℝ) < 1 := a.2.2
  have hn : ‖((collarPoint a.1 : Target k n).1 : EuclideanSpace ℝ (Fin k))‖ =
      1 - (a.1.2.2 : ℝ) / 2 := norm_collarPoint a.1
  have hR : (1 - (a.1.2.2 : ℝ) / 2) ≠ 0 := by linarith
  have h₁ : Real.pi / 2 * (1 - (a.1.2.2 : ℝ) / 2) =
      Real.pi / 2 - Real.pi * (a.1.2.2 : ℝ) / 4 := by ring
  refine PiLp.ext fun i => ?_
  change Fin.snoc (α := fun _ => ℝ) (fun i => Real.sin (Real.pi / 2 *
      ‖((collarPoint a.1 : Target k n).1 : EuclideanSpace ℝ (Fin k))‖) /
      ‖((collarPoint a.1 : Target k n).1 : EuclideanSpace ℝ (Fin k))‖ *
      ((collarPoint a.1 : Target k n).1 : EuclideanSpace ℝ (Fin k)) i)
    (Real.cos (Real.pi / 2 * ‖((collarPoint a.1 : Target k n).1 : EuclideanSpace ℝ (Fin k))‖)) i =
    Fin.snoc (α := fun _ => ℝ)
      (fun i => Real.cos (Real.pi * (a.1.2.2 : ℝ) / 4) * (a.1.1 : EuclideanSpace ℝ (Fin k)) i)
      (Real.sin (Real.pi * (a.1.2.2 : ℝ) / 4)) i
  rw [hn, h₁, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  refine congrFun (congrArg₂ (Fin.snoc (α := fun _ => ℝ)) (funext fun j => ?_) rfl) i
  change Real.cos (Real.pi * (a.1.2.2 : ℝ) / 4) / (1 - (a.1.2.2 : ℝ) / 2) *
    ((1 - (a.1.2.2 : ℝ) / 2) * (a.1.1 : EuclideanSpace ℝ (Fin k)) j) = _
  rw [div_mul_eq_mul_div, div_eq_iff hR]
  ring

end Novikov.WallSurgery.Tori
