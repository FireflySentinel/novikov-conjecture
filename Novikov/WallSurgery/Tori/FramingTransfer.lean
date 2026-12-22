module

public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.WallSurgery.Odd.MultiSurgery

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff RealInnerProductSpace unitInterval

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal
open _root_.Novikov.WallSurgery.Even (UniversalCover FramingExtendsIn)
open _root_.Novikov.WallSurgery.Odd

universe u v

section Homotopy

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u}
  [TopologicalSpace M] {φ : C(M, Y)} {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold J ∞ M] {k s : ℕ} {ξ : ProjectionBundle Y}

theorem framingExtendsIn_of_homotopic [FiniteDimensional ℝ E]
    {F G : StableFraming J (ξ.pullback φ) s} (hFG : F.Homotopic G)
    (f : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → M)
    (hf : ContMDiff (tubeModel (k + 1) k) J ∞ f)
    (hbf : ∀ p, Bijective (mfderiv (tubeModel (k + 1) k) J f p))
    (β : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y))
    (hβ : ∀ z, β (sphereToBall z) = φ (f (z, 0)))
    (hF : Even.FramingExtendsIn F f β) :
    ∃ γ : SphereDatum φ (k + 1), (∀ z, γ.sphere z = f (z, 0)) ∧
      Even.FramingExtendsIn G f γ.disc := by
  obtain ⟨Φt, Φ0, Φ1, hΦt⟩ := hFG
  let h : I → HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → M := fun _ => f
  have hhc : Continuous fun q : I × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
      h q.1 q.2 := hf.continuous.comp continuous_snd
  have hb : ∀ t p, Bijective (mfderiv (tubeModel (k + 1) k) J (h t) p) := fun _ p => hbf p
  have hc : Continuous fun q : I × TangentBundle (tubeModel (k + 1) k)
      (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
        tangentMap (tubeModel (k + 1) k) J (h q.1) q.2 :=
    (hf.continuous_tangentMap (by simp)).comp continuous_snd
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨j, Φ, hΦc, hΦp, hΦb, hΦ⟩ := hF
  have hne : ∀ z : HandleSphere (k + 1), (z : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 := fun z =>
    norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 z.2]; exact one_ne_zero)
  have hQ : ∀ z : HandleSphere (k + 1), polarTube k (z.1, 0) = (z, 0) := fun z =>
    Prod.ext (sphereRetract_coe z) rfl
  set Q := polarTube k with hQdef
  set castC : (Fin (s + j) → ℝ) →L[ℝ] (Fin s → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd j i) with hcastC
  set lastC : (Fin (s + j) → ℝ) →L[ℝ] (Fin j → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd s i) with hlastC
  set D := (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) ×
    (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ) with hD
  set base : I × HandleSphere (k + 1) → M := fun p => h p.1 (Q (p.2.1, 0)) with hbase
  set A : (p : I × HandleSphere (k + 1)) →
      (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E := fun p =>
    (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E from
      mfderiv (tubeModel (k + 1) k) J (h p.1) (Q (p.2.1, 0))).comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
        (tubeModel (k + 1) k) Q (p.2.1, 0)) with hA
  set inner' : I × HandleSphere (k + 1) → D →L[ℝ] E × (Fin ξ.amb → ℝ) × (Fin s → ℝ) := fun p =>
    ((A p).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        (castC.comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
    with hinner
  set side : I × HandleSphere (k + 1) → D →L[ℝ] ℝ × (Fin j → ℝ) := fun p =>
    ((innerSL ℝ (p.2 : EuclideanSpace ℝ (Fin (k + 1)))).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))).prod
      (lastC.comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    with hside
  set Ψ : I × HandleSphere (k + 1) → D →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ) :=
    fun p => (collarOutput E ξ.rank s j).comp
      (((show (E × (Fin ξ.amb → ℝ) × (Fin s → ℝ)) →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from
        (Φt p.1).toFun (base p)).comp (inner' p)).prod (side p)) with hΨ
  have hΨa : ∀ p (q : D), Ψ p q = collarOutput E ξ.rank s j
      ((Φt p.1).toFun (base p) (inner' p q), side p q) := fun p q => rfl
  have h0 : ∀ z, Φ (sphereToBall z) = Ψ (0, z) := by
    intro z
    refine ContinuousLinearMap.ext fun q => ?_
    obtain ⟨⟨a, e⟩, w, c⟩ := q
    set r : ℝ := ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a⟫
    set v' : EuclideanSpace ℝ (Fin (k + 1 - 1)) :=
      (show EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1)) (sphereRetract k) z.1) a
      with hv'
    have key := hΦ z v' r e w c
    rw [mfderiv_val_sphereRetract_add z a] at key
    have hAv : A (0, z) (a, e) = (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) ×
        EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E from
          mfderiv (tubeModel (k + 1) k) J (h 0) (Q (z.1, 0))) (v', e) := by
      exact congrArg _ (mfderiv_polarTube z (a, e))
    have hy : F.toFun (base (0, z)) (inner' (0, z) ((a, e), w, c)) =
        F.toFun (h 0 (z, 0)) (mfderiv (tubeModel (k + 1) k) J (h 0) (z, 0) (v', e), w,
          fun i => c (Fin.castAdd j i)) := by
      change F.toFun (h 0 (Q (z.1, 0))) (A (0, z) (a, e), w, fun i => c (Fin.castAdd j i)) = _
      rw [hAv]
      exact congrArg (fun x => (show E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from
        F.toFun (h 0 x) (mfderiv (tubeModel (k + 1) k) J (h 0) x (v', e), w,
          fun i => c (Fin.castAdd j i)))) (hQ z)
    rw [key, hΨa, show Φt (0, z).1 = F from Φ0, hy]
    rfl
  have hbase' : Continuous fun p : I × HandleSphere (k + 1) => base p := by
    have e : base = fun p => h p.1 (p.2, 0) := funext fun p => congrArg (h p.1) (hQ p.2)
    rw [e]
    exact hhc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hΨc : Continuous Ψ := by
    refine continuous_clm_apply.2 fun q => ?_
    set O : Set (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) :=
      {p | p.1 ≠ 0} with hO
    have hOo : IsOpen O := isOpen_ne.preimage continuous_fst
    have hQon : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
        (tubeModel (k + 1) k) ∞ Q O := fun p hp => (contMDiffAt_polarTube hp).contMDiffWithinAt
    have hpt : Continuous fun z : HandleSphere (k + 1) =>
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) ×
          EuclideanSpace ℝ (Fin (k + 1)))).symm ((z.1, 0), q.1) :=
      (tangentBundleModelSpaceHomeomorph _).symm.continuous.comp
        ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
    have htQ : Continuous fun z : HandleSphere (k + 1) =>
        tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
          (tubeModel (k + 1) k) Q ⟨(z.1, 0), q.1⟩ := by
      have h₁ := (hQon.continuousOn_tangentMapWithin (by simp) hOo.uniqueMDiffOn).comp_continuous
        hpt fun z => hne z
      refine h₁.congr fun z => ?_
      exact tangentMapWithin_eq_tangentMap (hOo.uniqueMDiffWithinAt (hne z))
        ((contMDiffAt_polarTube (hne z)).mdifferentiableAt (by simp))
    have hT : Continuous fun p : I × HandleSphere (k + 1) =>
        tangentMap (tubeModel (k + 1) k) J (h p.1)
          (tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
            (tubeModel (k + 1) k) Q ⟨(p.2.1, 0), q.1⟩) :=
      hc.comp (continuous_fst.prodMk (htQ.comp continuous_snd))
    have hy : Continuous fun p => (show E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from
        (Φt p.1).toFun (base p) (inner' p q)) :=
      hΦt.comp (continuous_fst.prodMk
        (hT.prodMk (continuous_const (y := (q.2.1, castC q.2.2)))))
    have hsd : Continuous fun p => side p q := by
      refine Continuous.prodMk ?_ continuous_const
      exact (continuous_subtype_val.comp continuous_snd).inner (𝕜 := ℝ) continuous_const
    exact (collarOutput E ξ.rank s j).continuous.comp (hy.prodMk hsd)
  set d : I × HandleSphere (k + 1) → Y := fun p => φ (base p) with hd
  have hdc : Continuous d := φ.continuous.comp hbase'
  have hd0 : ∀ z, β (sphereToBall z) = d (0, z) := fun z =>
    (hβ z).trans (congrArg (fun x => φ (h 0 x)) (hQ z).symm)
  set γd : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y) :=
    ⟨collarGlue β d, continuous_collarGlue β.continuous hdc hd0⟩ with hγd
  have hsph : Continuous fun z : HandleSphere (k + 1) => h 1 (z, 0) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨⟨⟨fun z => h 1 (z, 0), hsph⟩, γd, fun z => ?_⟩, fun z => rfl,
    j, collarGlue Φ Ψ, continuous_collarGlue hΦc hΨc h0, ?_, ?_, ?_⟩
  · change collarGlue β d (sphereToBall z) = φ (h 1 (z, 0))
    rw [collarGlue_sphereToBall]
    exact congrArg (fun x => φ (h 1 x)) (hQ z)
  · exact collarGlue_rel (fun y (L : D →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ)) =>
        ∀ (h' : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
          (w : Fin ξ.amb → ℝ) (c : Fin (s + j) → ℝ), L (h', ξ.proj y w, c) = L (h', w, c))
      hΦp (fun p h' w c => by
        rw [hΨa, hΨa]
        exact congrArg (fun y => collarOutput E ξ.rank s j (y, side p (h', w, c)))
          ((Φt p.1).apply_proj (base p) (A p h') w (castC c)))
  · refine collarGlue_rel (fun y (L : D →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ)) =>
        BijOn L {q | ξ.proj y q.2.1 = q.2.1} univ) hΦb (fun p => ?_)
    set z : HandleSphere (k + 1) := p.2 with hz
    set DN : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1)) (sphereRetract k) z.1 with hDN
    set dh : (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E :=
      mfderiv (tubeModel (k + 1) k) J (h p.1) (Q (z.1, 0)) with hdh
    have hdhb : Bijective dh := hb p.1 (Q (z.1, 0))
    have hAa : ∀ a e, A p (a, e) = dh (DN a, e) := fun a e =>
      congrArg dh (mfderiv_polarTube z (a, e))
    have hFb := (Φt p.1).bijOn (base p)
    refine ⟨fun _ _ => mem_univ _, fun a ha b hb' hab => ?_, fun t _ => ?_⟩
    · rw [hΨa, hΨa] at hab
      obtain ⟨hy, hsd⟩ := Prod.ext_iff.1 (collarOutput_injective E ξ.rank s j hab)
      have h₁ := hFb.injOn (show inner' p a ∈ _ from ha) (show inner' p b ∈ _ from hb') hy
      obtain ⟨⟨a₁, e₁⟩, w₁, c₁⟩ := a
      obtain ⟨⟨a₂, e₂⟩, w₂, c₂⟩ := b
      obtain ⟨hu, h₂⟩ := Prod.ext_iff.1 h₁
      obtain ⟨hw, hc₁⟩ := Prod.ext_iff.1 h₂
      obtain ⟨hr, hc₂⟩ := Prod.ext_iff.1 hsd
      change A p (a₁, e₁) = A p (a₂, e₂) at hu
      rw [hAa, hAa] at hu
      obtain ⟨hv, he⟩ := Prod.ext_iff.1 (hdhb.injective hu)
      change DN a₁ = DN a₂ at hv
      change ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a₁⟫ =
        ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a₂⟫ at hr
      have haa : a₁ = a₂ := by
        rw [← mfderiv_val_sphereRetract_add z a₁, ← mfderiv_val_sphereRetract_add z a₂, ← hDN, hv, hr]
      have hcc : c₁ = c₂ := by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · exact congrFun hc₁ i
        · exact congrFun hc₂ i
      exact Prod.ext (Prod.ext haa he) (Prod.ext hw hcc)
    · obtain ⟨⟨y, r, tail⟩, ht⟩ := collarOutput_surjective E ξ.rank s j t
      obtain ⟨⟨u, w, c₀⟩, hm, hFm⟩ := hFb.surjOn (mem_univ
        (show E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from y))
      obtain ⟨⟨v, e⟩, hve⟩ := hdhb.surjective u
      set a : EuclideanSpace ℝ (Fin (k + 1)) := (show EuclideanSpace ℝ (Fin (k + 1)) from
        mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
          ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v) + r • z.1 with ha
      have hDa : DN a = v := mfderiv_sphereRetract_coe z v r
      have hra : ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a⟫ = r := by
        rw [ha, inner_add_right, inner_mfderiv_coe_sphere, real_inner_smul_right,
          real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 z.2, one_pow, mul_one, zero_add]
      have hcast : castC (Fin.append c₀ tail) = c₀ := funext fun i => Fin.append_left c₀ tail i
      have hlast : lastC (Fin.append c₀ tail) = tail := funext fun i => Fin.append_right c₀ tail i
      have hin : inner' p ((a, e), w, Fin.append c₀ tail) = (u, w, c₀) := by
        refine Prod.ext ?_ (Prod.ext rfl hcast)
        change A p (a, e) = u
        rw [hAa, hDa]
        exact hve
      refine ⟨((a, e), w, Fin.append c₀ tail), hm, ?_⟩
      rw [hΨa, hin, ← ht]
      exact congrArg _ (Prod.ext hFm (Prod.ext hra hlast))
  · intro z v r e w c
    have key : A (1, z) ((show EuclideanSpace ℝ (Fin (k + 1)) from
        mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
          ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v) + r • z.1, e) =
        (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E from
          mfderiv (tubeModel (k + 1) k) J (h 1) (Q (z.1, 0))) (v, e) := by
      change (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) ×
            EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E from
          mfderiv (tubeModel (k + 1) k) J (h 1) (Q (z.1, 0)))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
            (tubeModel (k + 1) k) Q (z.1, 0) _) = _
      exact congrArg _ ((mfderiv_polarTube z _).trans
        (Prod.ext (mfderiv_sphereRetract_coe z v r) rfl))
    have hr : ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), (show EuclideanSpace ℝ (Fin (k + 1)) from
        mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
          ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v) + r • z.1⟫ = r := by
      rw [inner_add_right, inner_mfderiv_coe_sphere, real_inner_smul_right,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 z.2, one_pow, mul_one, zero_add]
    have hy : G.toFun (base (1, z)) (inner' (1, z) (((show EuclideanSpace ℝ (Fin (k + 1)) from
          mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
            ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v) + r • z.1, e),
          w, c)) =
        G.toFun (h 1 (z, 0)) (mfderiv (tubeModel (k + 1) k) J (h 1) (z, 0) (v, e), w,
          fun i => c (Fin.castAdd j i)) := by
      change G.toFun (h 1 (Q (z.1, 0))) (A (1, z) (_, e), w, fun i => c (Fin.castAdd j i)) = _
      rw [key]
      exact congrArg (fun x => (show E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from
        G.toFun (h 1 x) (mfderiv (tubeModel (k + 1) k) J (h 1) x (v, e), w,
          fun i => c (Fin.castAdd j i)))) (hQ z)
    intro y
    rw [collarGlue_sphereToBall, hΨa, show Φt (1, z).1 = G from Φ1, hy]
    change _ = collarOutput E ξ.rank s j (y, (r, fun i => c (Fin.natAdd s i)))
    exact congrArg (fun q => collarOutput E ξ.rank s j (y, q)) (Prod.ext hr rfl)

end Homotopy

section Change

variable {Y : Type v} [TopologicalSpace Y] {Y' : Type v} [TopologicalSpace Y'] {M : Type u}
  [TopologicalSpace M] {M' : Type u} [TopologicalSpace M'] {φ : C(M, Y)} {φ' : C(M', Y')}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  [ChartedSpace H M'] [IsManifold J ∞ M'] {q m s s' : ℕ} {ξ : ProjectionBundle Y}
  {ξ' : ProjectionBundle Y'}

theorem framingExtendsIn_change {F : StableFraming J (ξ.pullback φ) s}
    {F' : StableFraming J (ξ'.pullback φ') s'}
    {f : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → M}
    {f' : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → M'}
    {β : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Y)}
    {β' : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Y')}
    (A : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 →
      ((Fin ξ'.amb → ℝ) × (Fin s' → ℝ)) →L[ℝ] (Fin ξ.amb → ℝ) × (Fin s → ℝ))
    (hA : Continuous A)
    (hAp : ∀ x w c, A x (ξ'.proj (β' x) w, c) = A x (w, c))
    (hAb : ∀ x, BijOn (A x) {p | ξ'.proj (β' x) p.1 = p.1} {p | ξ.proj (β x) p.1 = p.1})
    (B : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 →
      (E × (Fin ξ.rank → ℝ) × (Fin s → ℝ)) →L[ℝ] E × (Fin ξ'.rank → ℝ) × (Fin s' → ℝ))
    (hB : Continuous B) (hBb : ∀ x, Bijective (B x))
    (rel : ∀ (z : HandleSphere q) (u : EuclideanSpace ℝ (Fin (q - 1)) ×
        EuclideanSpace ℝ (Fin (m + 1))) (w : Fin ξ'.amb → ℝ) (c : Fin s' → ℝ),
      F'.toFun (f' (z, 0)) (mfderiv (tubeModel q m) J f' (z, 0) u, w, c) =
        B (sphereToBall z) (F.toFun (f (z, 0)) (mfderiv (tubeModel q m) J f (z, 0) u,
          (A (sphereToBall z) (w, c)).1, (A (sphereToBall z) (w, c)).2)))
    (h : FramingExtendsIn F f β) : FramingExtendsIn F' f' β' := by
  obtain ⟨j, Φ, hΦc, hΦp, hΦb, hΦ⟩ := h
  set D := EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1)) with hD
  let CO : ∀ (r t : ℕ), ((E × (Fin r → ℝ) × (Fin t → ℝ)) × ℝ × (Fin j → ℝ)) ≃L[ℝ]
      E × (Fin r → ℝ) × (Fin (t + 1 + j) → ℝ) := fun r t =>
    (LinearEquiv.ofBijective (collarOutput E r t j).toLinearMap
      ⟨collarOutput_injective E r t j, collarOutput_surjective E r t j⟩).toContinuousLinearEquiv
  let cast₁ : (Fin (s' + j) → ℝ) →L[ℝ] (Fin s' → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd j i)
  let cast₂ : (Fin (s' + j) → ℝ) →L[ℝ] (Fin j → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd s' i)
  let pre : (D × (Fin ξ'.amb → ℝ) × (Fin (s' + j) → ℝ)) →L[ℝ]
      (Fin ξ'.amb → ℝ) × (Fin s' → ℝ) :=
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      (cast₁.comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let app : ((Fin s → ℝ) × (Fin j → ℝ)) →L[ℝ] (Fin (s + j) → ℝ) :=
    (appendStab s j).toContinuousLinearMap
  let At : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 →
      (D × (Fin ξ'.amb → ℝ) × (Fin (s' + j) → ℝ)) →L[ℝ]
        D × (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ) := fun x =>
    (ContinuousLinearMap.fst ℝ _ _).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp ((A x).comp pre)).prod
        (app.comp (((ContinuousLinearMap.snd ℝ _ _).comp ((A x).comp pre)).prod
          (cast₂.comp ((ContinuousLinearMap.snd ℝ _ _).comp
            (ContinuousLinearMap.snd ℝ _ _))))))
  have hAt : ∀ x p, At x p = (p.1, (A x (p.2.1, cast₁ p.2.2)).1,
      appendStab s j ((A x (p.2.1, cast₁ p.2.2)).2, cast₂ p.2.2)) := fun _ _ => rfl
  have split : ∀ c : Fin (s' + j) → ℝ, appendStab s' j (cast₁ c, cast₂ c) = c := fun c => by
    funext i
    rw [appendStab_apply]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right]
      rfl
  have c1 : ∀ (a : Fin s → ℝ) (b : Fin j → ℝ),
      (fun i => appendStab s j (a, b) (Fin.castAdd j i)) = a := fun a b => funext fun i => by
    rw [appendStab_apply, Fin.append_left]
  have c2 : ∀ (a : Fin s → ℝ) (b : Fin j → ℝ),
      (fun i => appendStab s j (a, b) (Fin.natAdd s i)) = b := fun a b => funext fun i => by
    rw [appendStab_apply, Fin.append_right]
  refine ⟨j, fun x => (CO ξ'.rank s').toContinuousLinearMap.comp
    (((B x).prodMap (ContinuousLinearMap.id ℝ (ℝ × (Fin j → ℝ)))).comp
      (((CO ξ.rank s).symm.toContinuousLinearMap.comp (Φ x)).comp (At x))), ?_, ?_, ?_, ?_⟩
  · refine continuous_const.clm_comp (Continuous.clm_comp ?_ ?_)
    · exact (ContinuousLinearMap.prodMapL ℝ (E × (Fin ξ.rank → ℝ) × (Fin s → ℝ))
        (E × (Fin ξ'.rank → ℝ) × (Fin s' → ℝ)) (ℝ × (Fin j → ℝ))
        (ℝ × (Fin j → ℝ))).continuous.comp (hB.prodMk continuous_const)
    · refine (continuous_const.clm_comp hΦc).clm_comp ?_
      refine continuous_clm_apply.2 fun p => ?_
      have h1 : Continuous fun x => A x (p.2.1, cast₁ p.2.2) := hA.clm_apply continuous_const
      exact continuous_const.prodMk (h1.fst.prodMk
        (app.continuous.comp (h1.snd.prodMk continuous_const)))
  · intro x a w c
    have e : At x (a, ξ'.proj (β' x) w, c) = At x (a, w, c) := by
      rw [hAt, hAt]
      dsimp only
      rw [hAp]
    change (CO ξ'.rank s') ((B x).prodMap (ContinuousLinearMap.id ℝ _)
      ((CO ξ.rank s).symm (Φ x (At x (a, ξ'.proj (β' x) w, c))))) = _
    rw [e]
    rfl
  · intro x
    have hbij : BijOn (At x) {p | ξ'.proj (β' x) p.2.1 = p.2.1}
        {p | ξ.proj (β x) p.2.1 = p.2.1} := by
      refine ⟨fun p hp => ?_, fun p hp p' hp' e => ?_, fun p hp => ?_⟩
      · exact (hAb x).mapsTo (show (p.2.1, cast₁ p.2.2) ∈ {r : (Fin ξ'.amb → ℝ) × (Fin s' → ℝ) |
          ξ'.proj (β' x) r.1 = r.1} from hp)
      · rw [hAt, hAt] at e
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
        obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e2
        obtain ⟨e3, e4⟩ := Prod.ext_iff.1 ((appendStab s j).injective e3)
        have e5 := (hAb x).injOn
          (show (p.2.1, cast₁ p.2.2) ∈ {r : (Fin ξ'.amb → ℝ) × (Fin s' → ℝ) |
            ξ'.proj (β' x) r.1 = r.1} from hp)
          (show (p'.2.1, cast₁ p'.2.2) ∈ {r : (Fin ξ'.amb → ℝ) × (Fin s' → ℝ) |
            ξ'.proj (β' x) r.1 = r.1} from hp')
          (Prod.ext e2 e3)
        obtain ⟨e6, e7⟩ := Prod.ext_iff.1 e5
        refine Prod.ext e1 (Prod.ext e6 ?_)
        rw [← split p.2.2, ← split p'.2.2, show cast₁ p.2.2 = cast₁ p'.2.2 from e7,
          show cast₂ p.2.2 = cast₂ p'.2.2 from e4]
      · set t := (appendStab s j).symm p.2.2 with ht
        obtain ⟨r, hr, er⟩ := (hAb x).surjOn
          (show (p.2.1, t.1) ∈ {r : (Fin ξ.amb → ℝ) × (Fin s → ℝ) |
            ξ.proj (β x) r.1 = r.1} from hp)
        have k1 : cast₁ (appendStab s' j (r.2, t.2)) = r.2 := funext fun i => by
          change appendStab s' j (r.2, t.2) (Fin.castAdd j i) = _
          rw [appendStab_apply, Fin.append_left]
        have k2 : cast₂ (appendStab s' j (r.2, t.2)) = t.2 := funext fun i => by
          change appendStab s' j (r.2, t.2) (Fin.natAdd s' i) = _
          rw [appendStab_apply, Fin.append_right]
        refine ⟨(p.1, r.1, appendStab s' j (r.2, t.2)), hr, ?_⟩
        rw [hAt]
        dsimp only
        rw [k1, k2, Prod.mk.eta, er]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        rw [Prod.mk.eta, ht, ContinuousLinearEquiv.apply_symm_apply]
    have hid : Bijective ((B x).prodMap (ContinuousLinearMap.id ℝ (ℝ × (Fin j → ℝ)))) :=
      (hBb x).prodMap bijective_id
    have outer : BijOn (fun a => (CO ξ'.rank s') ((B x).prodMap
        (ContinuousLinearMap.id ℝ (ℝ × (Fin j → ℝ))) ((CO ξ.rank s).symm a))) univ univ :=
      (((CO ξ'.rank s').bijective.comp (hid.comp (CO ξ.rank s).symm.bijective))).bijOn_univ
    exact outer.comp ((hΦb x).comp hbij)
  · intro z v r e w c
    dsimp only
    set x := sphereToBall z with hx
    set a := A x (w, cast₁ c) with ha
    set y := F.toFun (f (z, 0)) (mfderiv (tubeModel q m) J f (z, 0) (v, e), a.1, a.2) with hy
    have h₀ := hΦ z v r e a.1 (appendStab s j (a.2, cast₂ c))
    dsimp only at h₀
    rw [c1, c2, ← hy] at h₀
    have h₁ : F'.toFun (f' (z, 0)) (mfderiv (tubeModel q m) J f' (z, 0) (v, e), w,
        fun i => c (Fin.castAdd j i)) = B x y := rel z (v, e) w (cast₁ c)
    rw [h₁]
    change (CO ξ'.rank s') ((B x).prodMap (ContinuousLinearMap.id ℝ _)
      ((CO ξ.rank s).symm (Φ x (_, a.1, appendStab s j (a.2, cast₂ c))))) =
        (CO ξ'.rank s') (B x y, r, fun i => c (Fin.natAdd s' i))
    refine congrArg (CO ξ'.rank s') ?_
    have h₂ : (CO ξ.rank s).symm (y.1, y.2.1,
        appendStab (s + 1) j (Fin.snoc (α := fun _ => ℝ) y.2.2 r, cast₂ c)) =
          (y, r, cast₂ c) := (CO ξ.rank s).symm_apply_eq.2 rfl
    refine (congrArg (fun t => (B x).prodMap (ContinuousLinearMap.id ℝ _)
      ((CO ξ.rank s).symm t)) h₀).trans ?_
    exact (congrArg (fun t => (B x).prodMap (ContinuousLinearMap.id ℝ (ℝ × (Fin j → ℝ))) t)
      h₂).trans rfl

end Change

end Novikov.WallSurgery.Tori
