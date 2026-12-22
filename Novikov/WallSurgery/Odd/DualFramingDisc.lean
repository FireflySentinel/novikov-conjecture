module

public import Novikov.WallSurgery.Normal.LiftGerm
public import Novikov.WallSurgery.Tori.FramingTransfer

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open _root_.Novikov.SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism
  SurgeryTube Surgery HandleSphere contMDiffAt_of_comp_isLocalDiffeomorphAt)
open _root_.Novikov.WallSurgery.Normal
open _root_.Novikov.WallSurgery.Even (FramingExtendsIn)

universe u v

def sphereDeriv {k : ℕ} (z : HandleSphere (k + 1)) :
    EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) :=
  mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1)) (sphereRetract k) z.1

def sphereIncl {k : ℕ} (z : HandleSphere (k + 1)) :
    EuclideanSpace ℝ (Fin (k + 1 - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
    ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z

theorem sphereIncl_sphereDeriv {k : ℕ} (z : HandleSphere (k + 1))
    (a : EuclideanSpace ℝ (Fin (k + 1))) :
    sphereIncl z (sphereDeriv z a) + ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a⟫ • z.1 = a :=
  mfderiv_val_sphereRetract_add z a

theorem sphereDeriv_sphereIncl {k : ℕ} (z : HandleSphere (k + 1))
    (v : EuclideanSpace ℝ (Fin (k + 1 - 1))) (r : ℝ) :
    sphereDeriv z (sphereIncl z v + r • z.1) = v :=
  mfderiv_sphereRetract_coe z v r

theorem inner_sphereIncl {k : ℕ} (z : HandleSphere (k + 1))
    (v : EuclideanSpace ℝ (Fin (k + 1 - 1))) (r : ℝ) :
    ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), sphereIncl z v + r • z.1⟫ = r := by
  rw [inner_add_right, show ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), sphereIncl z v⟫ = 0 from
    inner_mfderiv_coe_sphere z v, real_inner_smul_right, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.1 z.2, one_pow, mul_one, zero_add]

section Polar

variable {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold J ∞ M] {ξ : ProjectionBundle Y} {k s : ℕ} {φ : C(M, Y)}

variable (J) in
def polarDeriv (f : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → M)
    (z : HandleSphere (k + 1)) :
    (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E :=
  mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) J
    (f ∘ polarTube k) (z.1, 0)

theorem polarTube_coe (z : HandleSphere (k + 1)) : polarTube k (z.1, 0) = (z, 0) :=
  Prod.ext (sphereRetract_coe z) rfl

theorem coe_handleSphere_ne_zero (z : HandleSphere (k + 1)) :
    (z : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 z.2]; exact one_ne_zero)

omit [IsManifold J ∞ M] in
theorem polarDeriv_apply {f : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → M}
    (hf : ContMDiff (tubeModel (k + 1) k) J ∞ f) (z : HandleSphere (k + 1))
    (a e : EuclideanSpace ℝ (Fin (k + 1))) :
    polarDeriv J f z (a, e) = (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) ×
        EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E from mfderiv (tubeModel (k + 1) k) J f (z, 0))
      (sphereDeriv z a, e) := by
  have h := mfderiv_comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) ×
      EuclideanSpace ℝ (Fin (k + 1)))) (I' := tubeModel (k + 1) k) (I'' := J) (z.1, 0)
    (g := f) (f := polarTube k) (hf.mdifferentiableAt (by simp))
    ((contMDiffAt_polarTube (coe_handleSphere_ne_zero z)).mdifferentiableAt (by simp))
  refine (DFunLike.congr_fun h (a, e)).trans ?_
  refine (congrArg (mfderiv (tubeModel (k + 1) k) J f (polarTube k (z.1, 0)))
    (mfderiv_polarTube z (a, e))).trans ?_
  exact congrArg (fun x => (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) ×
    EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E from mfderiv (tubeModel (k + 1) k) J f x)
      (sphereDeriv z a, e)) (polarTube_coe z)

theorem continuous_polarDeriv {f : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → M}
    (hf : ContMDiff (tubeModel (k + 1) k) J ∞ f)
    (q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) :
    Continuous fun z => (⟨f (z, 0), polarDeriv J f z q⟩ : TangentBundle J M) := by
  set O : Set (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) :=
    {p | p.1 ≠ 0} with hO
  have hOo : IsOpen O := isOpen_ne.preimage continuous_fst
  have hg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
      J ∞ (f ∘ polarTube k) O := fun p hp =>
    (hf.contMDiffAt.comp p (contMDiffAt_polarTube hp)).contMDiffWithinAt
  have hpt : Continuous fun z : HandleSphere (k + 1) =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) ×
        EuclideanSpace ℝ (Fin (k + 1)))).symm ((z.1, 0), q) :=
    (tangentBundleModelSpaceHomeomorph _).symm.continuous.comp
      ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
  have h := (hg.continuousOn_tangentMapWithin (by simp) hOo.uniqueMDiffOn).comp_continuous
    hpt fun z => coe_handleSphere_ne_zero z
  refine h.congr fun z => ?_
  have h2 := tangentMapWithin_eq_tangentMap (I' := J) (f := f ∘ polarTube k) (s := O)
    (p := (⟨(z.1, 0), q⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) ×
      EuclideanSpace ℝ (Fin (k + 1))) (EuclideanSpace ℝ (Fin (k + 1)) ×
        EuclideanSpace ℝ (Fin (k + 1)))))
    (hOo.uniqueMDiffWithinAt (coe_handleSphere_ne_zero z))
    ((hf.contMDiffAt.comp _ (contMDiffAt_polarTube
      (coe_handleSphere_ne_zero z))).mdifferentiableAt (by simp))
  refine h2.trans ?_
  have e : ∀ (a b : M), a = b → ∀ v : E,
      (⟨a, v⟩ : TangentBundle J M) = ⟨b, v⟩ := fun a b h v => by rw [h]
  exact e _ _ (congrArg f (polarTube_coe z)) _

variable [FiniteDimensional ℝ E]

def PolarExtends (ξ : ProjectionBundle Y)
    (P : HandleSphere (k + 1) →
      (((EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) × (Fin ξ.amb → ℝ) ×
        (Fin s → ℝ)) →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin s → ℝ)))
    (β : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y)) : Prop :=
  ∃ (j : ℕ) (Φ : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 →
      (((EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) × (Fin ξ.amb → ℝ) ×
        (Fin (s + j) → ℝ)) →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ))),
    Continuous Φ ∧ (∀ x h w c, Φ x (h, ξ.proj (β x) w, c) = Φ x (h, w, c)) ∧
      (∀ x, BijOn (Φ x) {p | ξ.proj (β x) p.2.1 = p.2.1} univ) ∧
      ∀ (z : HandleSphere (k + 1)) (a e : EuclideanSpace ℝ (Fin (k + 1))) (w : Fin ξ.amb → ℝ)
        (c : Fin (s + j) → ℝ), Φ (sphereToBall z) ((a, e), w, c) =
          collarOutput E ξ.rank s j (P z ((a, e), w, fun i => c (Fin.castAdd j i)),
            ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a⟫, fun i => c (Fin.natAdd s i))

def polarData (F : StableFraming J (ξ.pullback φ) s)
    (f : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → M) (z : HandleSphere (k + 1)) :
    ((EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) × (Fin ξ.amb → ℝ) ×
      (Fin s → ℝ)) →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) :=
  (show (E × (Fin ξ.amb → ℝ) × (Fin s → ℝ)) →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from
    F.toFun (f (z, 0))).comp ((polarDeriv J f z).prodMap (ContinuousLinearMap.id ℝ _))

theorem framingExtendsIn_iff_polarExtends {F : StableFraming J (ξ.pullback φ) s}
    {f : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → M}
    (hf : ContMDiff (tubeModel (k + 1) k) J ∞ f)
    {β : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y)} :
    FramingExtendsIn F f β ↔ PolarExtends ξ (polarData F f) β := by
  have key : ∀ (z : HandleSphere (k + 1)) (a e : EuclideanSpace ℝ (Fin (k + 1)))
      (w : Fin ξ.amb → ℝ) (c : Fin s → ℝ), polarData F f z ((a, e), w, c) =
        F.toFun (f (z, 0)) (mfderiv (tubeModel (k + 1) k) J f (z, 0) (sphereDeriv z a, e), w, c) :=
    fun z a e w c => by
      change F.toFun (f (z, 0)) (polarDeriv J f z (a, e), w, c) = _
      rw [polarDeriv_apply hf]
      rfl
  constructor
  · rintro ⟨j, Φ, hΦc, hΦp, hΦb, hΦ⟩
    refine ⟨j, Φ, hΦc, hΦp, hΦb, fun z a e w c => ?_⟩
    have h := hΦ z (sphereDeriv z a) ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a⟫ e w c
    rw [key]
    exact (congrArg (fun b => Φ (sphereToBall z) ((b, e), w, c))
      (sphereIncl_sphereDeriv z a).symm).trans h
  · rintro ⟨j, Φ, hΦc, hΦp, hΦb, hΦ⟩
    refine ⟨j, Φ, hΦc, hΦp, hΦb, fun z v r e w c => ?_⟩
    have h := hΦ z (sphereIncl z v + r • z.1) e w c
    rw [key, sphereDeriv_sphereIncl, inner_sphereIncl] at h
    exact h

theorem PolarExtends.of_homotopy
    {P : unitInterval × HandleSphere (k + 1) →
      (((EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) × (Fin ξ.amb → ℝ) ×
        (Fin s → ℝ)) →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin s → ℝ))}
    {d : unitInterval × HandleSphere (k + 1) → Y} (hPc : Continuous P) (hdc : Continuous d)
    {β : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y)}
    (hd : ∀ z, β (sphereToBall z) = d (0, z))
    (hPp : ∀ p h w c, P p (h, ξ.proj (d p) w, c) = P p (h, w, c))
    (hPb : ∀ p, BijOn (fun q => (P p q, ⟪(p.2 : EuclideanSpace ℝ (Fin (k + 1))), q.1.1⟫))
      {q | ξ.proj (d p) q.2.1 = q.2.1} univ)
    (h : PolarExtends ξ (fun z => P (0, z)) β) :
    ∃ γ : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y),
      (∀ z, γ (sphereToBall z) = d (1, z)) ∧ PolarExtends ξ (fun z => P (1, z)) γ := by
  obtain ⟨j, Φ, hΦc, hΦp, hΦb, hΦ⟩ := h
  set castC : (Fin (s + j) → ℝ) →L[ℝ] (Fin s → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd j i) with hcastC
  set lastC : (Fin (s + j) → ℝ) →L[ℝ] (Fin j → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd s i) with hlastC
  set D := (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) ×
    (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ) with hD
  set inner' : D →L[ℝ] (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) ×
      (Fin ξ.amb → ℝ) × (Fin s → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        (castC.comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
    with hinner
  set side : unitInterval × HandleSphere (k + 1) → D →L[ℝ] ℝ × (Fin j → ℝ) := fun p =>
    ((innerSL ℝ (p.2 : EuclideanSpace ℝ (Fin (k + 1)))).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))).prod
      (lastC.comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    with hside
  set Ψ : unitInterval × HandleSphere (k + 1) → D →L[ℝ] E × (Fin ξ.rank → ℝ) ×
      (Fin (s + 1 + j) → ℝ) :=
    fun p => (collarOutput E ξ.rank s j).comp (((P p).comp inner').prod (side p)) with hΨ
  have hΨa : ∀ p (q : D), Ψ p q = collarOutput E ξ.rank s j (P p (inner' q), side p q) :=
    fun p q => rfl
  have h0 : ∀ z, Φ (sphereToBall z) = Ψ (0, z) := fun z => by
    refine ContinuousLinearMap.ext fun q => ?_
    obtain ⟨⟨a, e⟩, w, c⟩ := q
    exact hΦ z a e w c
  have hΨc : Continuous Ψ := by
    refine continuous_clm_apply.2 fun q => ?_
    have hsd : Continuous fun p => side p q :=
      ((continuous_subtype_val.comp continuous_snd).inner (𝕜 := ℝ) continuous_const).prodMk
        continuous_const
    exact (collarOutput E ξ.rank s j).continuous.comp
      ((hPc.clm_apply continuous_const).prodMk hsd)
  refine ⟨⟨collarGlue β d, continuous_collarGlue β.continuous hdc hd⟩,
    fun z => collarGlue_sphereToBall _ _ z, j, collarGlue Φ Ψ,
    continuous_collarGlue hΦc hΨc h0, ?_, ?_, ?_⟩
  · exact collarGlue_rel (fun y (L : D →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ)) =>
        ∀ (h' : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
          (w : Fin ξ.amb → ℝ) (c : Fin (s + j) → ℝ), L (h', ξ.proj y w, c) = L (h', w, c))
      hΦp (fun p h' w c => by
        rw [hΨa, hΨa]
        exact congrArg (fun y => collarOutput E ξ.rank s j (y, side p (h', w, c)))
          (hPp p h' w (castC c)))
  · refine collarGlue_rel (fun y (L : D →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ)) =>
        BijOn L {q | ξ.proj y q.2.1 = q.2.1} univ) hΦb (fun p => ?_)
    refine ⟨fun _ _ => mem_univ _, fun a ha b hb hab => ?_, fun t _ => ?_⟩
    · rw [hΨa, hΨa] at hab
      obtain ⟨hy, hsd⟩ := Prod.ext_iff.1 (collarOutput_injective E ξ.rank s j hab)
      obtain ⟨hr, hc₂⟩ := Prod.ext_iff.1 hsd
      have h₁ := (hPb p).injOn (show inner' a ∈ _ from ha) (show inner' b ∈ _ from hb)
        (Prod.ext hy hr)
      obtain ⟨hu, h₂⟩ := Prod.ext_iff.1 h₁
      obtain ⟨hw, hc₁⟩ := Prod.ext_iff.1 h₂
      refine Prod.ext hu (Prod.ext hw (funext fun i => ?_))
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact congrFun hc₁ i
      · exact congrFun hc₂ i
    · obtain ⟨⟨y, r, tail⟩, ht⟩ := collarOutput_surjective E ξ.rank s j t
      obtain ⟨⟨u, w, c₀⟩, hm, hPm⟩ := (hPb p).surjOn (mem_univ (y, r))
      obtain ⟨hy, hr⟩ := Prod.ext_iff.1 hPm
      have hcast : castC (Fin.append c₀ tail) = c₀ := funext fun i => Fin.append_left c₀ tail i
      have hlast : lastC (Fin.append c₀ tail) = tail := funext fun i => Fin.append_right c₀ tail i
      have hin : inner' (u, w, Fin.append c₀ tail) = (u, w, c₀) :=
        Prod.ext rfl (Prod.ext rfl hcast)
      refine ⟨(u, w, Fin.append c₀ tail), hm, ?_⟩
      rw [hΨa, hin, ← ht]
      exact congrArg _ (Prod.ext hy (Prod.ext hr hlast))
  · intro z a e w c
    rw [collarGlue_sphereToBall]
    rfl

end Polar

section Stabilize

variable {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold J ∞ M] {ξ : ProjectionBundle Y} {q m s : ℕ} {φ : C(M, Y)}

def snocLinear (s : ℕ) : ((Fin s → ℝ) × ℝ) ≃L[ℝ] (Fin (s + 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.snoc (α := fun _ => ℝ) p.1 p.2
      invFun := fun f => (fun i => f i.castSucc, f (Fin.last s))
      left_inv := fun p => Prod.ext (funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i)
        (Fin.snoc_last (α := fun _ => ℝ) _ _)
      right_inv := fun f => Fin.snoc_init_self f
      map_add' := fun p q => funext fun i => by
        induction i using Fin.lastCases <;> simp
      map_smul' := fun c p => funext fun i => by
        induction i using Fin.lastCases <;> simp }

theorem framingExtendsIn_of_stabilize {F : StableFraming J (ξ.pullback φ) s} {n : ℕ}
    {f : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → M}
    {β : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Y)}
    (h : FramingExtendsIn (F.stabilize n) f β) : FramingExtendsIn F f β := by
  obtain ⟨j, Φ, hΦc, hΦp, hΦb, hΦ⟩ := h
  set A : (Fin (s + (n + j)) → ℝ) ≃L[ℝ] (Fin (s + n + j) → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Nat.add_assoc s n j))).toContinuousLinearEquiv
    with hA
  set B : (Fin (s + n + 1 + j) → ℝ) ≃L[ℝ] (Fin (s + 1 + (n + j)) → ℝ) :=
    (appendStab (s + n + 1) j).symm.trans
      ((((snocLinear (s + n)).symm.trans ((appendStab s n).symm.prodCongr
          (ContinuousLinearEquiv.refl ℝ ℝ))).prodCongr (ContinuousLinearEquiv.refl ℝ _)).trans
        ((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).trans
          ((LinearEquiv.prodProdProdComm ℝ (Fin s → ℝ) (Fin n → ℝ) ℝ
              (Fin j → ℝ)).toContinuousLinearEquiv.trans
            (((snocLinear s).prodCongr (appendStab n j)).trans (appendStab (s + 1) (n + j))))))
    with hB
  have hBa : ∀ (a : Fin s → ℝ) (b : Fin n → ℝ) (r : ℝ) (d : Fin j → ℝ),
      B (appendStab (s + n + 1) j (Fin.snoc (α := fun _ => ℝ) (appendStab s n (a, b)) r, d)) =
        appendStab (s + 1) (n + j) (Fin.snoc (α := fun _ => ℝ) a r, appendStab n j (b, d)) := by
    intro a b r d
    have h₁ : (snocLinear (s + n)).symm
        (Fin.snoc (α := fun _ => ℝ) (appendStab s n (a, b)) r) = (appendStab s n (a, b), r) :=
      (snocLinear (s + n)).symm_apply_eq.2 rfl
    rw [hB]
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.prodCongr_apply, h₁]
    rfl
  set In : ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) ×
      (Fin (s + (n + j)) → ℝ)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) ×
        (Fin (s + n + j) → ℝ) :=
    (ContinuousLinearEquiv.refl ℝ _).prodCongr ((ContinuousLinearEquiv.refl ℝ _).prodCongr A)
    with hIn
  set Out : (E × (Fin ξ.rank → ℝ) × (Fin (s + n + 1 + j) → ℝ)) ≃L[ℝ]
      E × (Fin ξ.rank → ℝ) × (Fin (s + 1 + (n + j)) → ℝ) :=
    (ContinuousLinearEquiv.refl ℝ _).prodCongr ((ContinuousLinearEquiv.refl ℝ _).prodCongr B)
    with hOut
  refine ⟨n + j, fun x => Out.toContinuousLinearMap.comp
    ((Φ x).comp In.toContinuousLinearMap), ?_, ?_, ?_, ?_⟩
  · exact continuous_const.clm_comp (hΦc.clm_comp continuous_const)
  · intro x a w c
    exact congrArg Out (hΦp x a w (A c))
  · intro x
    have h₁ : BijOn In {p | ξ.proj (β x) p.2.1 = p.2.1} {p | ξ.proj (β x) p.2.1 = p.2.1} :=
      ⟨fun p hp => hp, In.injective.injOn, fun p hp => ⟨In.symm p, hp, In.apply_symm_apply p⟩⟩
    exact Out.bijective.bijOn_univ.comp ((hΦb x).comp h₁)
  · intro z v r e w c
    set c₁ : Fin s → ℝ := fun i => c (Fin.castAdd (n + j) i) with hc₁
    set c₂ : Fin n → ℝ := fun i => c (Fin.natAdd s (Fin.castAdd j i)) with hc₂
    set c₃ : Fin j → ℝ := fun i => c (Fin.natAdd s (Fin.natAdd n i)) with hc₃
    have e₁ : (fun i => A c (Fin.castAdd j i)) = appendStab s n (c₁, c₂) := by
      funext i
      rw [appendStab_apply]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        rfl
      · rw [Fin.append_right]
        rfl
    have e₂ : (fun i => A c (Fin.natAdd (s + n) i)) = c₃ := funext fun i =>
      congrArg c (Fin.ext (Nat.add_assoc s n i))
    have e₃ : (fun i => c (Fin.natAdd s i)) = appendStab n j (c₂, c₃) := by
      funext i
      rw [appendStab_apply]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
      · rw [Fin.append_right]
    have key := hΦ z v r e w (A c)
    dsimp only at key ⊢
    rw [e₁, e₂] at key
    have e₄ : appendStab s n (c₁, c₂) ∘ Fin.castAdd n = c₁ := funext fun i => by
      rw [Function.comp_apply, appendStab_apply, Fin.append_left]
    have e₅ : appendStab s n (c₁, c₂) ∘ Fin.natAdd s = c₂ := funext fun i => by
      rw [Function.comp_apply, appendStab_apply, Fin.append_right]
    have key' := key.trans (congrArg (fun y => (y.1, y.2.1, appendStab (s + n + 1) j
      (Fin.snoc (α := fun _ => ℝ) y.2.2 r, c₃)))
      (stabilize_apply F n (f (z, 0)) _ w (appendStab s n (c₁, c₂))))
    rw [e₄, e₅] at key'
    refine (congrArg Out key').trans ?_
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change B (appendStab (s + n + 1) j (Fin.snoc (α := fun _ => ℝ) (Fin.append _ c₂) r, c₃)) = _
    rw [e₃, show ∀ y : Fin s → ℝ, Fin.append y c₂ = appendStab s n (y, c₂) from fun y =>
      (appendStab_apply s n y c₂).symm, hBa]

end Stabilize

section Transfer

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {n k s t : ℕ}
  {V : CompactManifold.{u} (manifoldModel n)} {φ : C(V, X)}

theorem framingExtendsIn_of_stablyHomotopic
    {F : StableFraming (manifoldModel n) (ξ.pullback φ) s}
    {F' : StableFraming (manifoldModel n) (ξ.pullback φ) t} (h : F.StablyHomotopic F')
    (f : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → V)
    (hf : ContMDiff (tubeModel (k + 1) k) (manifoldModel n) ∞ f)
    (hbf : ∀ p, Bijective (mfderiv (tubeModel (k + 1) k) (manifoldModel n) f p))
    (β : SphereDatum φ (k + 1)) (hβ : ∀ z, β.sphere z = f (z, 0))
    (hF : FramingExtendsIn F f β.disc) :
    ∃ γ : SphereDatum φ (k + 1), (∀ z, γ.sphere z = f (z, 0)) ∧ FramingExtendsIn F' f γ.disc := by
  obtain ⟨j, l, e, hh⟩ := h
  have h₁ : FramingExtendsIn (F.stabilize j) f β.disc := by
    refine FramingExtends.transfer (F := F) (F' := F.stabilize j) (f := f) (f' := f)
      (ContinuousLinearEquiv.refl ℝ _) (fun z u w c₁ c₂ => ?_) hF
    have e₁ : appendStab s j (c₁, c₂) ∘ Fin.castAdd j = c₁ := funext fun i => by
      rw [Function.comp_apply, appendStab_apply, Fin.append_left]
    have e₂ : appendStab s j (c₁, c₂) ∘ Fin.natAdd s = c₂ := funext fun i => by
      rw [Function.comp_apply, appendStab_apply, Fin.append_right]
    refine (stabilize_apply F j (f (z, 0)) _ w _).trans ?_
    rw [e₁, e₂]
    exact Prod.ext rfl (Prod.ext rfl ((appendStab_apply s j _ c₂).symm))
  have h₂ : ∀ (m : ℕ) (e : s + j = m)
      (G : StableFraming (manifoldModel n) (ξ.pullback φ) (s + j)),
      FramingExtendsIn G f β.disc → FramingExtendsIn (e ▸ G) f β.disc := by
    rintro m rfl G hG
    exact hG
  obtain ⟨γ, hγ, hF'⟩ := Tori.framingExtendsIn_of_homotopic hh f hf hbf β.disc
    (fun z => (β.disc_sphere z).trans (congrArg φ (hβ z))) (h₂ _ e _ h₁)
  exact ⟨γ, hγ, framingExtendsIn_of_stabilize hF'⟩

end Transfer

section Boundary

def boundarySplit (n r t : ℕ) :
    (((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin r → ℝ) × (Fin t → ℝ)) ≃L[ℝ]
      (Fin n → ℝ) × (Fin r → ℝ) × (Fin (t + 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (y.1.1, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 (y.1.2 0))
      invFun := fun p => ((p.1, WithLp.toLp 2 fun _ => p.2.2 (Fin.last t)), p.2.1,
        fun i => p.2.2 i.castSucc)
      left_inv := fun y => by
        refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl (funext fun i => ?_))
        · ext i
          rw [Subsingleton.elim i 0]
          exact Fin.snoc_last (α := fun _ => ℝ) _ _
        · exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
      right_inv := fun p => Prod.ext rfl (Prod.ext rfl (Fin.snoc_init_self p.2.2))
      map_add' := fun p q => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        induction i using Fin.lastCases <;> simp
      map_smul' := fun c p => by
        refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
        induction i using Fin.lastCases <;> simp }

end Boundary

section Trace

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {n k : ℕ}
  {V V' : CompactManifold.{u} (manifoldModel (n + 1))}
  {B : CompactManifold.{u} (closedModel n)} {T : SurgeryTube V (k + 1) k} {S : Surgery T V'}
  {c : RelativeCobordism V V' B}

theorem mem_tube_complement (τ : SurgeryTrace T S c) {x : V} (hx : x ∈ T.complement)
    (t : unitInterval) : (show (cylinder V).carrier from (x, t)) ∈ τ.tube.complement := by
  rintro ⟨a, ha⟩
  change τ.tube.toFun (a, _root_.Novikov.SmoothCobordism.halfSpaceOrigin (k + 1 + 1)) =
    ((x, t) : V × unitInterval) at ha
  rw [τ.tube_apply] at ha
  exact hx ⟨a, congrArg Prod.fst ha⟩

theorem neg_time_of_inward_top (τ : SurgeryTrace T S c) {e0 : V × unitInterval → c.total}
    (he0 : ∀ a : τ.tube.complement, e0 a.1 = τ.handle.old a)
    (he0s : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      ContMDiffAt (cobordismModel (n + 1)) (cobordismModel (n + 1)) ∞ e0 a)
    (x : V) (hx : (show (cylinder V).carrier from (x, (1 : unitInterval))) ∈ τ.tube.complement)
    (ν : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (hcone : ν ∈ posTangentConeAt (range (cobordismModel (n + 1)))
      (extChartAt (cobordismModel (n + 1)) (e0 (x, 1)) (e0 (x, 1))))
    (hrange : ∀ v, collarD e0 x 1 (v, 0) ≠ ν) (u : Fin (n + 1) → ℝ) (σ : ℝ)
    (h : collarD e0 x 1 (u, σ) = ν) : σ < 0 := by
  set I1 := cobordismModel (n + 1) with hI1
  set O : Set (V × unitInterval) :=
    {a | (show (cylinder V).carrier from a) ∈ τ.tube.complement} with hO
  have hOo : IsOpen O := τ.tube.complement.isOpen
  have hold := τ.handle.old_isSmoothOpenEmbedding
  classical
  set f : c.total → ℝ := fun y =>
    if h : y ∈ range τ.handle.old then ((h.choose.1 : V × unitInterval).2 : ℝ) else 1 with hf
  have hfold : ∀ a : τ.tube.complement,
      f (τ.handle.old a) = ((a.1 : V × unitInterval).2 : ℝ) := fun a => by
    have hm : τ.handle.old a ∈ range τ.handle.old := mem_range_self a
    change dite _ _ _ = _
    rw [dite_eq_left hm, hold.isOpenEmbedding.injective hm.choose_spec]
  have hfe : ∀ a ∈ O, f (e0 a) = ((a : V × unitInterval).2 : ℝ) := fun a ha => by
    rw [he0 ⟨a, ha⟩]
    exact hfold ⟨a, ha⟩
  have hf1 : ∀ y, f y ≤ 1 := fun y => by
    rw [hf]
    dsimp only
    split_ifs
    · exact unitInterval.le_one _
    · exact le_rfl
  have hfx : f (e0 (x, 1)) = 1 := by
    rw [hfe _ hx]
    rfl
  have hfs : ContMDiffAt I1 𝓘(ℝ) ∞ f (e0 (x, 1)) := by
    rw [he0 ⟨(x, 1), hx⟩]
    refine contMDiffAt_of_comp_isLocalDiffeomorphAt (hold.isLocalDiffeomorph ⟨(x, 1), hx⟩) ?_
    rw [show f ∘ τ.handle.old = fun a : τ.tube.complement => ((a.1 : V × unitInterval).2 : ℝ)
      from funext hfold]
    exact ((contMDiff_subtypeVal_Icc (n := ∞)).comp (contMDiff_snd.comp
      (contMDiff_subtype_val (n := ∞) (M := (cylinder V).carrier)
        (U := τ.tube.complement)))).contMDiffAt
  have hfd := (hfs.mdifferentiableAt (by simp)).hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    CompTriple.comp_eq] at hfd
  have hmax : IsLocalMaxOn (f ∘ (extChartAt I1 (e0 (x, 1))).symm) (range I1)
      (extChartAt I1 (e0 (x, 1)) (e0 (x, 1))) := by
    refine Eventually.of_forall fun z => ?_
    change f ((extChartAt I1 (e0 (x, 1))).symm z) ≤ f ((extChartAt I1 (e0 (x, 1))).symm
      (extChartAt I1 (e0 (x, 1)) (e0 (x, 1))))
    rw [extChartAt_to_inv, hfx]
    exact hf1 _
  have hnp := hmax.hasFDerivWithinAt_nonpos hfd hcone
  have hcomp : (show ℝ from mfderiv I1 𝓘(ℝ) f (e0 (x, 1)) ν) = σ := by
    have h₁ := mfderiv_comp (I := I1) (I' := I1) (I'' := 𝓘(ℝ)) ((x, 1) : V × unitInterval)
      (g := f) (f := e0)
      (hfs.mdifferentiableAt (by simp)) ((he0s _ hx).mdifferentiableAt (by simp))
    have h₂ : f ∘ e0 =ᶠ[𝓝 ((x, 1) : V × unitInterval)]
        (Subtype.val : unitInterval → ℝ) ∘ (Prod.snd : V × unitInterval → unitInterval) := by
      filter_upwards [hOo.mem_nhds hx] with a ha
      exact hfe a ha
    have h₃ := mfderiv_comp (I := I1) (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ)) ((x, 1) : V × unitInterval)
      (g := (Subtype.val : unitInterval → ℝ)) (f := (Prod.snd : V × unitInterval → unitInterval))
      ((contMDiff_subtypeVal_Icc (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
      mdifferentiableAt_snd
    have h₄ := DFunLike.congr_fun (h₁.symm.trans (h₂.mfderiv_eq.trans h₃))
      (show (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (u, σ • unitTau 1))
    rw [← h, collarD_apply]
    refine h₄.trans ?_
    change dtau 1 (show EuclideanSpace ℝ (Fin 1) from
      mfderiv I1 (𝓡∂ 1) Prod.snd ((x, 1) : V × unitInterval)
        (show (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from (u, σ • unitTau 1))) = σ
    rw [mfderiv_snd]
    change dtau 1 (σ • unitTau 1) = σ
    rw [map_smul, dtau_unitTau, smul_eq_mul, mul_one]
  refine lt_of_le_of_ne (hcomp.symm.trans_le hnp) fun h0 => hrange u ?_
  rw [← h0, h]

theorem mfderiv_slice {e0 : V × unitInterval → c.total} {t : unitInterval} {x : V}
    (he : ContMDiffAt (cobordismModel (n + 1)) (cobordismModel (n + 1)) ∞ e0 (x, t))
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {g : N → V} {p : N} (hg : MDifferentiableAt J (manifoldModel (n + 1)) g p) (hp : g p = x)
    (v : E') :
    (show (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv J (cobordismModel (n + 1)) (fun q => e0 (g q, t)) p v) =
      collarD e0 x t ((show E' →L[ℝ] (Fin (n + 1) → ℝ) from
        mfderiv J (manifoldModel (n + 1)) g p) v, 0) := by
  subst hp
  have h₁ : HasMFDerivAt J (cobordismModel (n + 1)) (fun q => (g q, t)) p
      ((mfderiv J (manifoldModel (n + 1)) g p).prod
        (0 : TangentSpace J p →L[ℝ] TangentSpace (𝓡∂ 1) t)) :=
    hg.hasMFDerivAt.prodMk (hasMFDerivAt_const t p)
  have h₂ := (he.mdifferentiableAt (by simp)).hasMFDerivAt.comp p h₁
  refine (DFunLike.congr_fun h₂.mfderiv v).trans ?_
  rw [collarD_apply, zero_smul]
  rfl

def sliceData {η : ProjectionBundle c.total} {t : ℕ}
    (H : StableFraming (cobordismModel (n + 1)) η t) (e0 : V × unitInterval → c.total)
    (s : unitInterval) (x : V)
    (dx : (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ]
      (Fin (n + 1) → ℝ))
    (ν : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :
    ((EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) × (Fin η.amb → ℝ) ×
      (Fin (t + 1) → ℝ)) →L[ℝ] (Fin (n + 1) → ℝ) × (Fin η.rank → ℝ) × (Fin (t + 1) → ℝ) :=
  let D := (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) ×
    (Fin η.amb → ℝ) × (Fin (t + 1) → ℝ)
  let Dm : D →L[ℝ] (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    (collarD e0 x s).comp ((dx.comp (ContinuousLinearMap.fst ℝ _ _)).prod 0) +
      (((ContinuousLinearMap.proj (Fin.last t)).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) :
          D →L[ℝ] ℝ).smulRight ν
  let init : (Fin (t + 1) → ℝ) →L[ℝ] (Fin t → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc
  (boundarySplit (n + 1) η.rank t).toContinuousLinearMap.comp
    ((show (((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
        ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) × (Fin t → ℝ) from
          H.toFun (e0 (x, s))).comp
      (Dm.prod (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        (init.comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))))

theorem sliceData_apply {η : ProjectionBundle c.total} {t : ℕ}
    (H : StableFraming (cobordismModel (n + 1)) η t) (e0 : V × unitInterval → c.total)
    (s : unitInterval) (x : V)
    (dx : (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ]
      (Fin (n + 1) → ℝ))
    (ν : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (h : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
    (w : Fin η.amb → ℝ) (d : Fin (t + 1) → ℝ) :
    sliceData H e0 s x dx ν (h, w, d) = boundarySplit (n + 1) η.rank t
      (H.toFun (e0 (x, s)) (collarD e0 x s (dx h, 0) + d (Fin.last t) • ν, w,
        fun i => d i.castSucc)) := rfl

theorem bijOn_sliceData {η : ProjectionBundle c.total} {t : ℕ}
    (H : StableFraming (cobordismModel (n + 1)) η t) {e0 : V × unitInterval → c.total}
    {s : unitInterval} {x : V}
    (hD : Bijective (collarD e0 x s))
    {dx : (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ]
      (Fin (n + 1) → ℝ)}
    (L : (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ]
      (Fin (n + 1) → ℝ)) (hL : Bijective L) (z : HandleSphere (k + 1))
    (hdx : ∀ a e, dx (a, e) = L (sphereDeriv z a, e))
    {α : Fin (n + 1) → ℝ} {σ : ℝ} (hσ : σ ≠ 0) :
    BijOn (fun q => (sliceData H e0 s x dx (collarD e0 x s (α, σ)) q,
        ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), q.1.1⟫))
      {q | η.proj (e0 (x, s)) q.2.1 = q.2.1} univ := by
  have key : ∀ (a e : EuclideanSpace ℝ (Fin (k + 1))) (d : ℝ),
      collarD e0 x s (dx (a, e), 0) + d • collarD e0 x s (α, σ) =
        collarD e0 x s (dx (a, e) + d • α, d * σ) := fun a e d => by
    rw [← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk, zero_add, smul_eq_mul]
  have hFb := H.bijOn (e0 (x, s))
  refine ⟨fun _ _ => mem_univ _, fun q hq q' hq' hqq => ?_, fun y _ => ?_⟩
  · obtain ⟨⟨a, e⟩, w, d⟩ := q
    obtain ⟨⟨a', e'⟩, w', d'⟩ := q'
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hqq
    change ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a⟫ = ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a'⟫
      at h₂
    dsimp only at h₁
    rw [sliceData_apply, sliceData_apply] at h₁
    have h₃ := hFb.injOn (show (_, w, fun i => d i.castSucc) ∈ _ from hq)
      (show (_, w', fun i => d' i.castSucc) ∈ _ from hq')
      ((boundarySplit (n + 1) η.rank t).injective h₁)
    obtain ⟨h₄, h₅⟩ := Prod.ext_iff.1 h₃
    obtain ⟨hw, hd⟩ := Prod.ext_iff.1 h₅
    dsimp only at h₄ hw hd
    rw [key, key] at h₄
    obtain ⟨h₆, h₇⟩ := Prod.ext_iff.1 (hD.injective h₄)
    dsimp only at h₆ h₇
    have hlast : d (Fin.last t) = d' (Fin.last t) := mul_right_cancel₀ hσ h₇
    rw [hlast, add_left_inj, hdx, hdx] at h₆
    obtain ⟨h₈, h₉⟩ := Prod.ext_iff.1 (hL.injective h₆)
    have ha : a = a' := by
      rw [← sphereIncl_sphereDeriv z a, ← sphereIncl_sphereDeriv z a', show sphereDeriv z a =
        sphereDeriv z a' from h₈, h₂]
    have hd' : d = d' := funext fun i => by
      induction i using Fin.lastCases with
      | last => exact hlast
      | cast i => exact congrFun hd i
    rw [ha, show e = e' from h₉, show w = w' from hw, hd']
  · obtain ⟨y, r⟩ := y
    obtain ⟨⟨u, w, d₀⟩, hm, hFm⟩ := hFb.surjOn (mem_univ
      ((boundarySplit (n + 1) η.rank t).symm y))
    obtain ⟨⟨u₁, s₁⟩, hu⟩ := hD.surjective u
    set d₁ := s₁ / σ with hd₁
    obtain ⟨⟨v, e⟩, hve⟩ := hL.surjective (u₁ - d₁ • α)
    set a := sphereIncl z v + r • z.1 with ha
    refine ⟨((a, e), w, Fin.snoc (α := fun _ => ℝ) d₀ d₁), hm, Prod.ext ?_ (inner_sphereIncl z v r)⟩
    change sliceData H e0 s x dx _ ((a, e), w, Fin.snoc (α := fun _ => ℝ) d₀ d₁) = y
    have h₁ : (fun i : Fin t => Fin.snoc (α := fun _ => ℝ) d₀ d₁ i.castSucc) = d₀ :=
      funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
    have h₂ : dx (a, e) + d₁ • α = u₁ := by
      rw [hdx, ha, sphereDeriv_sphereIncl, hve, sub_add_cancel]
    have h₃ : d₁ * σ = s₁ := div_mul_cancel₀ s₁ hσ
    rw [sliceData_apply, Fin.snoc_last, key, h₁, h₂, h₃, hu]
    exact (congrArg (boundarySplit (n + 1) η.rank t) hFm).trans
      ((boundarySplit (n + 1) η.rank t).apply_symm_apply y)

theorem PolarExtends.slice (τ : SurgeryTrace T S c) {η : ProjectionBundle X} (φ : C(c.total, X))
    {t : ℕ} (H : StableFraming (cobordismModel (n + 1)) (η.pullback φ) t)
    {e0 : V × unitInterval → c.total}
    (he0s : ∀ a : V × unitInterval, (show (cylinder V).carrier from a) ∈ τ.tube.complement →
      ContMDiffAt (cobordismModel (n + 1)) (cobordismModel (n + 1)) ∞ e0 a)
    (hD : ∀ (x : V) (s : unitInterval),
      (show (cylinder V).carrier from (x, s)) ∈ τ.tube.complement → Bijective (collarD e0 x s))
    {f : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → V}
    (hf : ContMDiff (tubeModel (k + 1) k) (manifoldModel (n + 1)) ∞ f)
    (hbf : ∀ p, Bijective (mfderiv (tubeModel (k + 1) k) (manifoldModel (n + 1)) f p))
    (hm : ∀ z, f (z, 0) ∈ T.complement)
    {time : unitInterval → unitInterval} (htime : Continuous time)
    (ν : unitInterval → HandleSphere (k + 1) → (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
    (hνc : Continuous fun p : unitInterval × HandleSphere (k + 1) =>
      (⟨e0 (f (p.2, 0), time p.1), ν p.1 p.2⟩ :
        TangentBundle (cobordismModel (n + 1)) c.total))
    (hν : ∀ s z, ∃ (α : Fin (n + 1) → ℝ) (σ : ℝ), σ ≠ 0 ∧
      collarD e0 (f (z, 0)) (time s) (α, σ) = ν s z)
    {β : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X)}
    (hβ : ∀ z, β (sphereToBall z) = φ (e0 (f (z, 0), time 0)))
    (h : PolarExtends η (fun z => sliceData H e0 (time 0) (f (z, 0))
      (polarDeriv (manifoldModel (n + 1)) f z) (ν 0 z)) β) :
    ∃ γ : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X),
      (∀ z, γ (sphereToBall z) = φ (e0 (f (z, 0), time 1))) ∧
        PolarExtends η (fun z => sliceData H e0 (time 1) (f (z, 0))
          (polarDeriv (manifoldModel (n + 1)) f z) (ν 1 z)) γ := by
  have hm' : ∀ (z : HandleSphere (k + 1)) (s : unitInterval),
      (show (cylinder V).carrier from (f (z, 0), s)) ∈ τ.tube.complement := fun z s =>
    mem_tube_complement τ (hm z) s
  have hx : Continuous fun p : unitInterval × HandleSphere (k + 1) => f (p.2, 0) :=
    hf.continuous.comp (continuous_snd.prodMk continuous_const)
  have ht : Continuous fun p : unitInterval × HandleSphere (k + 1) => time p.1 :=
    htime.comp continuous_fst
  have hbase : Continuous fun p : unitInterval × HandleSphere (k + 1) =>
      e0 (f (p.2, 0), time p.1) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    exact ContinuousAt.comp (g := e0) (f := fun p : unitInterval × HandleSphere (k + 1) =>
      (f (p.2, 0), time p.1)) (he0s _ (hm' p.2 (time p.1))).continuousAt
      (hx.prodMk ht).continuousAt
  have htan : ∀ q, Continuous fun p : unitInterval × HandleSphere (k + 1) =>
      (⟨e0 (f (p.2, 0), time p.1), collarD e0 (f (p.2, 0)) (time p.1)
        (polarDeriv (manifoldModel (n + 1)) f p.2 q, 0)⟩ :
          TangentBundle (cobordismModel (n + 1)) c.total) := fun q =>
    continuous_collarD τ he0s (x := fun p : unitInterval × HandleSphere (k + 1) => f (p.2, 0))
      (t := fun p => time p.1)
      (fun p => hm' p.2 (time p.1)) (u := fun p => polarDeriv (manifoldModel (n + 1)) f p.2 q)
      ((continuous_polarDeriv hf q).comp continuous_snd) ht continuous_const
  refine PolarExtends.of_homotopy (ξ := η)
    (P := fun p => sliceData H e0 (time p.1) (f (p.2, 0))
      (polarDeriv (manifoldModel (n + 1)) f p.2) (ν p.1 p.2))
    (d := fun p => φ (e0 (f (p.2, 0), time p.1))) ?_ (φ.continuous.comp hbase) hβ ?_ ?_ h
  · refine continuous_clm_apply.2 fun q => ?_
    obtain ⟨a, w, d⟩ := q
    have hlast := continuous_smul_tangent (J := cobordismModel (n + 1)) hνc
      (continuous_const (y := d (Fin.last t)))
    have hsum := continuous_add_tangent (J := cobordismModel (n + 1)) (htan a) hlast
    refine Continuous.congr ?_ fun p => (sliceData_apply H e0 (time p.1) (f (p.2, 0))
      (polarDeriv (manifoldModel (n + 1)) f p.2) (ν p.1 p.2) a w d).symm
    exact (boundarySplit (n + 1) η.rank t).continuous.comp
      (H.continuous.comp (hsum.prodMk
        (continuous_const (y := (w, fun i : Fin t => d i.castSucc)))))
  · intro p a w d
    refine (sliceData_apply H e0 (time p.1) (f (p.2, 0))
      (polarDeriv (manifoldModel (n + 1)) f p.2) (ν p.1 p.2) a _ d).trans
      (Eq.trans ?_ (sliceData_apply H e0 (time p.1) (f (p.2, 0))
        (polarDeriv (manifoldModel (n + 1)) f p.2) (ν p.1 p.2) a w d).symm)
    exact congrArg (boundarySplit (n + 1) η.rank t) (H.apply_proj _ _ w _)
  · intro p
    obtain ⟨α, σ, hσ, hν'⟩ := hν p.1 p.2
    rw [← hν']
    exact bijOn_sliceData H (hD _ _ (hm' p.2 (time p.1)))
      (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ]
        (Fin (n + 1) → ℝ) from mfderiv (tubeModel (k + 1) k) (manifoldModel (n + 1)) f (p.2, 0))
      (hbf (p.2, 0)) p.2 (fun a e => polarDeriv_apply hf p.2 a e) hσ

end Trace

section Bordism

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {n k : ℕ}
  {P Q : NormalMap.{u} ξ (n + 1)} {B : CompactManifold.{u} (closedModel n)}
  {c : RelativeCobordism P.manifold Q.manifold B}
  {T : SurgeryTube P.manifold (k + 1) k} {S : Surgery T Q.manifold}

theorem exists_framingExtends_trace (G : NormalBordism P Q c) (τ : SurgeryTrace T S c)
    (f : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → P.manifold)
    (hf : ContMDiff (tubeModel (k + 1) k) (manifoldModel (n + 1)) ∞ f)
    (hbf : ∀ p, Bijective (mfderiv (tubeModel (k + 1) k) (manifoldModel (n + 1)) f p))
    (hmem : ∀ p, f p ∈ T.complement)
    (β : SphereDatum P.map (k + 1)) (hβ : ∀ z, β.sphere z = f (z, 0))
    (hF : FramingExtendsIn P.framing f β.disc) :
    ∃ γ : SphereDatum Q.map (k + 1), (∀ z, γ.sphere z = S.old ⟨f (z, 0), hmem (z, 0)⟩) ∧
      FramingExtendsIn Q.framing (fun p => S.old ⟨f p, hmem p⟩) γ.disc := by
  obtain ⟨e0, he0, he0s, de0i, -⟩ := exists_traceCollar τ
  have hD : ∀ (x : P.manifold) (s : unitInterval),
      (show (cylinder P.manifold).carrier from (x, s)) ∈ τ.tube.complement →
        Bijective (collarD e0 x s) := fun x s h => bijective_collarD (de0i _ h)
  have hlower : ∀ x ∈ T.complement, c.lower x = e0 (x, 0) := fun x hx =>
    (τ.lower_eq x (mem_tube_complement τ hx 0)).trans
      (he0 ⟨(x, 0), mem_tube_complement τ hx 0⟩).symm
  have hupper : ∀ a : T.complement, c.upper (S.old a) = e0 (a.1, 1) := fun a =>
    (τ.upper_old a (mem_tube_complement τ a.2 1)).trans
      (he0 ⟨(a.1, 1), mem_tube_complement τ a.2 1⟩).symm
  set fu : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → Q.manifold :=
    fun p => S.old ⟨f p, hmem p⟩ with hfu
  have hlift : ContMDiff (tubeModel (k + 1) k) (manifoldModel (n + 1)) ∞
      (fun p => (⟨f p, hmem p⟩ : T.complement)) := fun p =>
    (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 (hf p)
  have hold := S.old_isSmoothOpenEmbedding.isLocalDiffeomorph
  have hfus : ContMDiff (tubeModel (k + 1) k) (manifoldModel (n + 1)) ∞ fu :=
    hold.contMDiff.comp hlift
  have hfub : ∀ p, Bijective (mfderiv (tubeModel (k + 1) k) (manifoldModel (n + 1)) fu p) := by
    intro p
    have h₁ := mfderiv_comp (I := tubeModel (k + 1) k) (I' := manifoldModel (n + 1))
      (I'' := manifoldModel (n + 1)) p (g := S.old) (f := fun p => (⟨f p, hmem p⟩ : T.complement))
      (hold.contMDiff.mdifferentiableAt (by simp)) (hlift.mdifferentiableAt (by simp))
    have h₂ := mfderiv_comp (I := tubeModel (k + 1) k) (I' := manifoldModel (n + 1))
      (I'' := manifoldModel (n + 1)) p (g := (Subtype.val : T.complement → P.manifold))
      (f := fun p => (⟨f p, hmem p⟩ : T.complement))
      (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      (hlift.mdifferentiableAt (by simp))
    have h₃ : Bijective (mfderiv (tubeModel (k + 1) k) (manifoldModel (n + 1))
        (fun p => (⟨f p, hmem p⟩ : T.complement)) p) := by
      rw [mfderiv_opens_val] at h₂
      have h₄ := hbf p
      rw [show f = (Subtype.val : T.complement → P.manifold) ∘
        fun p => (⟨f p, hmem p⟩ : T.complement) from rfl, h₂] at h₄
      exact h₄
    rw [hfu, show (fun p => S.old ⟨f p, hmem p⟩) =
      S.old ∘ fun p => (⟨f p, hmem p⟩ : T.complement) from rfl, h₁]
    exact ((hold _).mfderivToContinuousLinearEquiv
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).bijective.comp h₃
  obtain ⟨Fl, hFl, hPF⟩ := G.restrict_lower
  obtain ⟨β₁, hβ₁, h₁⟩ := framingExtendsIn_of_stablyHomotopic hPF f hf hbf β hβ hF
  obtain ⟨Fu, hFu, hQF⟩ := G.restrict_upper
  have hm : ∀ z : HandleSphere (k + 1), f (z, 0) ∈ T.complement := fun z => hmem (z, 0)
  set x : HandleSphere (k + 1) → P.manifold := fun z => f (z, 0) with hx
  have hxc : Continuous x := hf.continuous.comp (continuous_id.prodMk continuous_const)
  have hzero : ∀ (s : unitInterval), Continuous fun z : HandleSphere (k + 1) =>
      (⟨e0 (x z, s), collarD e0 (x z) s (0, 1)⟩ :
        TangentBundle (cobordismModel (n + 1)) c.total) := fun s => by
    refine continuous_collarD τ he0s (x := x) (t := fun _ => s)
      (fun z => mem_tube_complement τ (hm z) s) (u := fun _ => 0) ?_ continuous_const
      (σ := fun _ => 1) continuous_const
    refine (continuous_polarDeriv hf 0).congr fun z => ?_
    exact congrArg (Bundle.TotalSpace.mk (x z)) (map_zero _)
  set inw : HandleSphere (k + 1) → (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    fun z => G.inward (x z) with hinw
  set out : HandleSphere (k + 1) → (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
    fun z => G.inward' (fu (z, 0)) with hout'
  have hin : Continuous fun z : HandleSphere (k + 1) =>
      (⟨e0 (x z, 0), inw z⟩ : TangentBundle (cobordismModel (n + 1)) c.total) := by
    refine (G.isInwardNormal_inward.continuous.comp hxc).congr fun z => ?_
    have e : ∀ (a b : c.total), a = b → ∀ v : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
        (⟨a, v⟩ : TangentBundle (cobordismModel (n + 1)) c.total) = ⟨b, v⟩ :=
      fun a b h v => by rw [h]
    exact e _ _ (hlower _ (hm z)) _
  have hout : Continuous fun z : HandleSphere (k + 1) =>
      (⟨e0 (x z, 1), -out z⟩ :
        TangentBundle (cobordismModel (n + 1)) c.total) := by
    have h := continuous_smul_tangent (J := cobordismModel (n + 1))
      (G.isInwardNormal_inward'.continuous.comp
        (hfus.continuous.comp (continuous_id.prodMk (continuous_const (y := 0)))))
      (continuous_const (y := (-1 : ℝ)))
    refine h.congr fun z => ?_
    have e : ∀ (a b : c.total), a = b → ∀ v : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
        (⟨a, (-1 : ℝ) • v⟩ : TangentBundle (cobordismModel (n + 1)) c.total) = ⟨b, -v⟩ :=
      fun a b h v => by rw [h, neg_one_smul]
    exact e _ _ (hupper ⟨x z, hm z⟩) _
  have dlower : ∀ (y : P.manifold), y ∈ T.complement → ∀ u : Fin (n + 1) → ℝ,
      (show (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.lower y u) =
        collarD e0 y 0 (u, 0) := by
    intro y hy u
    have h : c.lower =ᶠ[𝓝 y] fun q => e0 (id q, 0) := by
      filter_upwards [T.complement.isOpen.mem_nhds hy] with q hq
      exact hlower q hq
    refine (DFunLike.congr_fun h.mfderiv_eq u).trans ?_
    refine (mfderiv_slice (he0s _ (mem_tube_complement τ hy 0)) mdifferentiableAt_id rfl u).trans ?_
    rw [mfderiv_id]
    rfl
  have hα : ∀ z, ∃ (α : Fin (n + 1) → ℝ) (σ : ℝ), 0 < σ ∧
      collarD e0 (x z) 0 (α, σ) = inw z := by
    intro z
    obtain ⟨⟨α, σ⟩, h⟩ := (hD _ _ (mem_tube_complement τ (hm z) 0)).surjective
      (show (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from inw z)
    have e : ∀ (a b : c.total), a = b → ∀ v : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
        v ∈ posTangentConeAt (range (cobordismModel (n + 1)))
          (extChartAt (cobordismModel (n + 1)) a a) →
        v ∈ posTangentConeAt (range (cobordismModel (n + 1)))
          (extChartAt (cobordismModel (n + 1)) b b) := fun a b h v hv => h ▸ hv
    refine ⟨α, σ, pos_time_of_inward τ he0 he0s _ (mem_tube_complement τ (hm z) 0) _
      (e _ _ (hlower _ (hm z)) _ (G.isInwardNormal_inward.mem_cone (x z)))
      (fun v hv => ?_) α σ h, h⟩
    exact G.isInwardNormal_inward.notMem_range (x z) ⟨v, (dlower _ (hm z) v).trans hv⟩
  have hα' : ∀ z, ∃ (α : Fin (n + 1) → ℝ) (σ : ℝ), 0 < σ ∧
      collarD e0 (x z) 1 (α, σ) = -out z := by
    intro z
    obtain ⟨⟨α, σ⟩, h⟩ := (hD _ _ (mem_tube_complement τ (hm z) 1)).surjective
      (show (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from out z)
    have e : ∀ (a b : c.total), a = b → ∀ v : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
        v ∈ posTangentConeAt (range (cobordismModel (n + 1)))
          (extChartAt (cobordismModel (n + 1)) a a) →
        v ∈ posTangentConeAt (range (cobordismModel (n + 1)))
          (extChartAt (cobordismModel (n + 1)) b b) := fun a b h v hv => h ▸ hv
    have hneg := neg_time_of_inward_top τ he0 he0s _ (mem_tube_complement τ (hm z) 1) _
      (e _ _ (hupper ⟨x z, hm z⟩) _ (G.isInwardNormal_inward'.mem_cone (fu (z, 0))))
      (fun v hv => ?_) α σ h
    · refine ⟨-α, -σ, neg_pos.2 hneg, ?_⟩
      exact (map_neg (collarD e0 (x z) 1) (α, σ)).trans (congrArg Neg.neg h)
    · refine G.isInwardNormal_inward'.notMem_range (fu (z, 0))
        ⟨mfderiv (manifoldModel (n + 1)) (manifoldModel (n + 1)) S.old ⟨x z, hm z⟩ v, ?_⟩
      have h₂ := mfderiv_comp (I := manifoldModel (n + 1)) (I' := manifoldModel (n + 1))
        (I'' := cobordismModel (n + 1)) (⟨x z, hm z⟩ : T.complement) (g := c.upper) (f := S.old)
        (c.upper_isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
        (hold.contMDiff.mdifferentiableAt (by simp))
      have h₃ : c.upper ∘ S.old = fun a : T.complement => e0 (Subtype.val a, 1) := funext hupper
      rw [h₃] at h₂
      refine (DFunLike.congr_fun h₂ v).symm.trans ?_
      refine (mfderiv_slice (he0s _ (mem_tube_complement τ (hm z) 1))
        (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
        rfl v).trans ?_
      rw [mfderiv_opens_val]
      exact hv
  have hstart : PolarExtends ξ (fun z => sliceData G.framing e0 0 (x z)
      (polarDeriv (manifoldModel (n + 1)) f z) (inw z)) β₁.disc := by
    have h := (framingExtendsIn_iff_polarExtends hf).1 h₁
    have e : polarData Fl f = fun z => sliceData G.framing e0 0 (x z)
        (polarDeriv (manifoldModel (n + 1)) f z) (inw z) := by
      funext z
      refine ContinuousLinearMap.ext fun q => ?_
      obtain ⟨a, w, d⟩ := q
      refine (hFl (x z) (polarDeriv (manifoldModel (n + 1)) f z a) w d).trans ?_
      have hbase : ∀ (p q : c.total), p = q → ∀ (v : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
          (w : Fin ξ.amb → ℝ) (d : Fin G.stab → ℝ),
          (show ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) ×
              (Fin G.stab → ℝ) from G.framing.toFun p (v, w, d)) = G.framing.toFun q (v, w, d) :=
        fun p q h v w d => by subst h; rfl
      refine congrArg (boundarySplit (n + 1) ξ.rank G.stab) ?_
      refine (hbase _ _ (hlower _ (hm z)) _ _ _).trans ?_
      exact congrArg (fun v : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) =>
        G.framing.toFun (e0 (x z, 0)) (v + d (Fin.last G.stab) •
          (show (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from inw z), w,
          fun i => d i.castSucc)) (dlower _ (hm z) _)
    rwa [e] at h
  obtain ⟨γ₁, hγ₁, h₂⟩ := PolarExtends.slice τ G.map G.framing he0s hD hf hbf hm
    (time := fun _ => 0) continuous_const
    (fun s z => (1 - (s : ℝ)) • inw z + (s : ℝ) • collarD e0 (x z) 0 (0, 1))
    (continuous_add_tangent (J := cobordismModel (n + 1))
      (continuous_smul_tangent (J := cobordismModel (n + 1)) (hin.comp continuous_snd)
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))
      (continuous_smul_tangent (J := cobordismModel (n + 1)) ((hzero 0).comp continuous_snd)
        (continuous_subtype_val.comp continuous_fst)))
    (fun s z => by
      obtain ⟨α, σ, hσ, h⟩ := hα z
      refine ⟨(1 - (s : ℝ)) • α, (1 - (s : ℝ)) * σ + s, ?_, ?_⟩
      · rcases s.2.2.lt_or_eq with hs | hs
        · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hs) hσ) s.2.1).ne'
        · rw [hs]
          norm_num
      · rw [← h, ← map_smul, ← map_smul, ← map_add]
        refine congrArg _ (Prod.ext ?_ ?_)
        · change _ = (1 - (s : ℝ)) • α + (s : ℝ) • (0 : Fin (n + 1) → ℝ)
          rw [smul_zero, add_zero]
        · change _ = (1 - (s : ℝ)) * σ + (s : ℝ) * 1
          rw [mul_one])
    (β := β₁.disc)
    (fun z => by
      refine (β₁.disc_sphere z).trans ?_
      rw [hβ₁]
      exact (G.map_lower _).symm.trans (congrArg G.map (hlower _ (hm z))))
    (by
      refine Eq.mp ?_ hstart
      refine congrArg (fun p => PolarExtends ξ p β₁.disc) (funext fun z => ?_)
      refine congrArg (sliceData G.framing e0 0 (x z)
        (polarDeriv (manifoldModel (n + 1)) f z)) ?_
      change inw z = (1 - (0 : ℝ)) • inw z + (0 : ℝ) • _
      rw [sub_zero, one_smul, zero_smul, add_zero])
  obtain ⟨γ₂, hγ₂, h₃⟩ := PolarExtends.slice τ G.map G.framing he0s hD hf hbf hm
    (time := id) continuous_id (fun s z => collarD e0 (x z) s (0, 1))
    (by
      refine continuous_collarD τ he0s (x := fun p : unitInterval × HandleSphere (k + 1) => x p.2)
        (t := fun p => p.1) (fun p => mem_tube_complement τ (hm p.2) p.1) (u := fun _ => 0) ?_
        continuous_fst (σ := fun _ => 1) continuous_const
      refine ((continuous_polarDeriv hf 0).comp continuous_snd).congr fun p => ?_
      exact congrArg (Bundle.TotalSpace.mk (x p.2)) (map_zero _))
    (fun s z => ⟨0, 1, one_ne_zero, rfl⟩) (β := γ₁) hγ₁
    (by
      refine Eq.mp ?_ h₂
      refine congrArg (fun p => PolarExtends ξ p γ₁) (funext fun z => ?_)
      refine congrArg (sliceData G.framing e0 0 (x z)
        (polarDeriv (manifoldModel (n + 1)) f z)) ?_
      change (1 - (1 : ℝ)) • inw z + (1 : ℝ) • collarD e0 (x z) 0 (0, 1) = _
      rw [sub_self, zero_smul, one_smul, zero_add])
  obtain ⟨γ₃, hγ₃, h₄⟩ := PolarExtends.slice τ G.map G.framing he0s hD hf hbf hm
    (time := fun _ => 1) continuous_const
    (fun s z => (1 - (s : ℝ)) • collarD e0 (x z) 1 (0, 1) + (s : ℝ) • -out z)
    (continuous_add_tangent (J := cobordismModel (n + 1))
      (continuous_smul_tangent (J := cobordismModel (n + 1)) ((hzero 1).comp continuous_snd)
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))
      (continuous_smul_tangent (J := cobordismModel (n + 1)) (hout.comp continuous_snd)
        (continuous_subtype_val.comp continuous_fst)))
    (fun s z => by
      obtain ⟨α, σ, hσ, h⟩ := hα' z
      refine ⟨(s : ℝ) • α, (1 - (s : ℝ)) + s * σ, ?_, ?_⟩
      · rcases s.2.2.lt_or_eq with hs | hs
        · exact (add_pos_of_pos_of_nonneg (sub_pos.2 hs) (mul_nonneg s.2.1 hσ.le)).ne'
        · rw [hs, sub_self, zero_add, one_mul]
          exact hσ.ne'
      · rw [← h, ← map_smul, ← map_smul, ← map_add]
        refine congrArg _ (Prod.ext ?_ ?_)
        · change _ = (1 - (s : ℝ)) • (0 : Fin (n + 1) → ℝ) + (s : ℝ) • α
          rw [smul_zero, zero_add]
        · change _ = (1 - (s : ℝ)) * 1 + (s : ℝ) * σ
          rw [mul_one])
    (β := γ₂) hγ₂
    (by
      refine Eq.mp ?_ h₃
      refine congrArg (fun p => PolarExtends ξ p γ₂) (funext fun z => ?_)
      refine congrArg (sliceData G.framing e0 1 (x z)
        (polarDeriv (manifoldModel (n + 1)) f z)) ?_
      change _ = (1 - (0 : ℝ)) • collarD e0 (x z) 1 (0, 1) + (0 : ℝ) • -out z
      rw [sub_zero, one_smul, zero_smul, add_zero])
  have hdu : ∀ (z : HandleSphere (k + 1))
      (a : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))),
      (show (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (manifoldModel (n + 1)) (cobordismModel (n + 1)) c.upper (fu (z, 0))
          (polarDeriv (manifoldModel (n + 1)) fu z a)) =
        collarD e0 (x z) 1 (polarDeriv (manifoldModel (n + 1)) f z a, 0) := by
    intro z a
    obtain ⟨a, e⟩ := a
    rw [polarDeriv_apply hfus, polarDeriv_apply hf]
    have h₅ := mfderiv_comp (I := tubeModel (k + 1) k) (I' := manifoldModel (n + 1))
      (I'' := cobordismModel (n + 1)) (z, (0 : EuclideanSpace ℝ (Fin (k + 1)))) (g := c.upper)
      (f := fu) (c.upper_isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp))
      (hfus.mdifferentiableAt (by simp))
    have h₆ : c.upper ∘ fu = fun p => e0 (f p, 1) := funext fun p => hupper ⟨f p, hmem p⟩
    rw [h₆] at h₅
    refine (DFunLike.congr_fun h₅ _).symm.trans ?_
    exact mfderiv_slice (he0s _ (mem_tube_complement τ (hm z) 1))
      (hf.mdifferentiableAt (by simp)) rfl _
  have hend : PolarExtends ξ (polarData Fu fu) γ₃ := by
    refine Eq.mp ?_ h₄
    refine congrArg (fun p => PolarExtends ξ p γ₃) (funext fun z => ?_)
    refine ContinuousLinearMap.ext fun q => ?_
    obtain ⟨a, w, d⟩ := q
    refine Eq.symm ((hFu (fu (z, 0)) (polarDeriv (manifoldModel (n + 1)) fu z a) w d).trans ?_)
    have hbase : ∀ (p q : c.total), p = q → ∀ (v : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1))
        (w : Fin ξ.amb → ℝ) (d : Fin G.stab → ℝ),
        (show ((Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin ξ.rank → ℝ) ×
            (Fin G.stab → ℝ) from G.framing.toFun p (v, w, d)) = G.framing.toFun q (v, w, d) :=
      fun p q h v w d => by subst h; rfl
    refine congrArg (boundarySplit (n + 1) ξ.rank G.stab) ?_
    refine (hbase _ _ (hupper ⟨x z, hm z⟩) _ _ _).trans ?_
    refine congrArg (fun v => G.framing.toFun (e0 (x z, 1)) (v, w, fun i => d i.castSucc)) ?_
    change _ = collarD e0 (x z) 1 (polarDeriv (manifoldModel (n + 1)) f z a, 0) +
      d (Fin.last G.stab) • ((1 - (1 : ℝ)) • collarD e0 (x z) 1 (0, 1) +
        (1 : ℝ) • -out z)
    rw [sub_self, zero_smul, one_smul, zero_add]
    exact congrArg (· + d (Fin.last G.stab) • -out z) (hdu z a)
  set γ₄ : SphereDatum Q.map (k + 1) :=
    ⟨⟨fun z => fu (z, 0), hfus.continuous.comp (continuous_id.prodMk continuous_const)⟩, γ₃,
      fun z => (hγ₃ z).trans ((congrArg G.map (hupper ⟨x z, hm z⟩)).symm.trans (G.map_upper _))⟩
    with hγ₄
  exact framingExtendsIn_of_stablyHomotopic hQF.symm fu hfus hfub γ₄ (fun _ => rfl)
    ((framingExtendsIn_iff_polarExtends hfus).2 hend)

end Bordism

end Novikov.WallSurgery.Odd
