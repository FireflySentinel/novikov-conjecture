module

public import Novikov.WallSurgery.Tori.CobordismGlueStableFraming

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab)
open _root_.Novikov.WallSurgery.Odd (lastReflection)

variable {k n s : ℕ}

namespace GlueData

variable {y y' y'' : StructureRep k n} {c : Cobordism y y'} {c' : Cobordism y' y''}
  (D : GlueData c c') (η : Coefficient (k + 1) n (equatorBand k))
  (F : StableFraming (manifoldModel (k + 1 + n)) (η.bundle.pullback c.data.2.map) s)
  (F' : StableFraming (manifoldModel (k + 1 + n)) (η.reflect.bundle.pullback c'.data.2.map) s)

def glueProj (x : D.Space) : (Fin η.bundle.amb → ℝ) →L[ℝ] (Fin η.bundle.amb → ℝ) :=
  η.bundle.proj (uMap k n (D.fV x))

theorem uMap_fV_γ_corner {a : BandDomain k n} (hs : sig a = 0) (hd : dep a = 0) :
    uMap k n (D.fV (D.γ a)) = c.data.2.map (D.C a) := by
  rw [D.fV_γ, uMap_collarPoint, phiBand_of_dep_eq_zero hd hs.le, D.map_C]

theorem glueMap_structure (x : D.Space) :
    (∃ a, sig a = 0 ∧ dep a = 0 ∧ D.γ a = x) ∨
      (∃ (w : c.data.2.manifold) (T : (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ)),
        D.inl w = x ∧ ¬IsDiscCorner (discPart (c.data.2.map w)) ∧ Bijective T ∧
          D.glueMap η F F' x = D.glueLeft η F w T) ∨
      ∃ (w : c'.data.2.manifold) (T : (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ)),
        D.inr w = x ∧ ¬IsDiscCorner (discPart (targetReflection k n (c'.data.2.map w))) ∧
          Bijective T ∧ D.glueMap η F F' x = D.glueRight η F' w T := by
  by_cases hx : x ∈ D.corners
  · obtain ⟨a, ⟨hs, hd⟩, e⟩ := hx
    exact Or.inl ⟨a, hs, hd, e⟩
  refine Or.inr ?_
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  rcases D.notMem_corners_cases hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨q, hq, rfl⟩
  · refine Or.inl ⟨w, _, rfl, D.noncorner_left hw, ?_, D.glueMap_inl η F F' hw⟩
    set d := (D.isLocalDiffeomorphAt_inl hw).mfderivToContinuousLinearEquiv hn with hd
    have h : (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inl w).inverse =
        d.symm := ContinuousLinearMap.inverse_equiv d
    rw [h]
    exact d.symm.bijective
  · refine Or.inr ⟨w, _, rfl, D.noncorner_right hw, ?_, D.glueMap_inr η F F' hw⟩
    set d := (D.isLocalDiffeomorphAt_inr hw).mfderivToContinuousLinearEquiv hn with hd
    have h : (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inr w).inverse =
        d.symm := ContinuousLinearMap.inverse_equiv d
    rw [h]
    exact d.symm.bijective
  · exact Or.inl ⟨D.u q, _, rfl, D.noncorner_u hq,
      D.bijective_seamT_mid D.isLocalDiffeomorphAt_κ hq (by norm_num) (D.sweep_left_mid q),
      D.glueMap_seam η F F' hq⟩

theorem glueProj_inl (w : c.data.2.manifold) :
    D.glueProj η (D.inl w) = η.bundle.proj (uMap k n (D.foldT (c.data.2.map w))) := rfl

theorem glueProj_inr (w : c'.data.2.manifold) :
    D.glueProj η (D.inr w) = η.bundle.proj
      (uMap k n (D.foldT (targetReflection k n (c'.data.2.map w)))) := by
  change η.bundle.proj (uMap k n (targetReflection k n
    (D.foldT (targetReflection k n (c'.data.2.map w))))) = _
  rw [uMap_targetReflection]

theorem conjFraming_congr {m a r : ℕ} {C T : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    {B : (Fin a → ℝ) →L[ℝ] (Fin a → ℝ)}
    {G : ((Fin m → ℝ) × (Fin a → ℝ) × (Fin s → ℝ)) →L[ℝ]
      (Fin m → ℝ) × (Fin r → ℝ) × (Fin s → ℝ)}
    {v : Fin m → ℝ} {b b' : Fin a → ℝ} {u : Fin s → ℝ}
    (h : G (T v, B b', u) = G (T v, B b, u)) :
    conjFraming C T B G (v, b', u) = conjFraming C T B G (v, b, u) := by
  rw [conjFraming_apply, conjFraming_apply, h]

theorem glueMap_proj (x : D.Space) (v : Fin (k + 1 + n) → ℝ) (b : Fin η.bundle.amb → ℝ)
    (u : Fin s → ℝ) :
    D.glueMap η F F' x (v, D.glueProj η x b, u) = D.glueMap η F F' x (v, b, u) := by
  rcases D.glueMap_structure η F F' x with ⟨a, hs, hd, rfl⟩ | ⟨w, T, rfl, -, -, e⟩ |
    ⟨w, T, rfl, -, -, e⟩
  · rw [D.glueMap_corner η F F' hs hd, glueProj, D.uMap_fV_γ_corner hs hd]
    exact congrArg (fun z : (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) =>
      (z.1, z.2)) (F.apply_proj (D.C a) ((show (Fin (k + 1 + n) → ℝ) →L[ℝ]
        (Fin (k + 1 + n) → ℝ) from (mfderiv (manifoldModel (k + 1 + n))
          (manifoldModel (k + 1 + n)) D.e2 (D.C a)).inverse) v) b u)
  · rw [e, glueProj_inl]
    refine conjFraming_congr ?_
    have h : D.shift η (c.data.2.map w)
        (η.bundle.proj (uMap k n (D.foldT (c.data.2.map w))) b) =
        η.bundle.proj (c.data.2.map w) (D.shift η (c.data.2.map w) b) :=
      (D.proj_shift η _ b).symm
    rw [h]
    exact F.apply_proj w (T v) (D.shift η (c.data.2.map w) b) u
  · rw [e, glueProj_inr]
    refine conjFraming_congr ?_
    set z := targetReflection k n (c'.data.2.map w) with hz
    have h : D.shift η z (η.bundle.proj (uMap k n (D.foldT z)) b) =
        η.bundle.proj z (D.shift η z b) := (D.proj_shift η _ b).symm
    rw [h]
    exact F'.apply_proj w (T v) (D.shift η z b) u

theorem bijOn_glueMap (x : D.Space) :
    BijOn (D.glueMap η F F' x) {p | D.glueProj η x p.2.1 = p.2.1} univ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  rcases D.glueMap_structure η F F' x with ⟨a, hs, hd, rfl⟩ | ⟨w, T, rfl, hc, hT, e⟩ |
    ⟨w, T, rfl, hc, hT, e⟩
  · rw [D.glueMap_corner η F F' hs hd, glueProj, D.uMap_fV_γ_corner hs hd]
    have h := D.isLocalDiffeomorphAt_e2 (w := D.C a) (mem_range_self _)
    set d := h.mfderivToContinuousLinearEquiv hn with hd'
    have h' : (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.e2
        (D.C a)).inverse = d.symm := ContinuousLinearMap.inverse_equiv d
    refine bijOn_conjFraming bijective_id ?_ ⟨fun _ h => h, injOn_id _, fun b hb => ⟨b, hb, rfl⟩⟩
      (F.bijOn (D.C a))
    rw [h']
    exact d.symm.bijective
  · rw [e, glueProj_inl]
    exact bijOn_conjFraming (bijective_frameA hc) hT (D.bijOn_shift η _) (F.bijOn w)
  · rw [e, glueProj_inr]
    exact bijOn_conjFraming (bijective_frameB hc) hT (D.bijOn_shift η _) (F'.bijOn w)

def glueEval (p : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
    (Fin η.bundle.amb → ℝ) × (Fin s → ℝ)) :
    (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) :=
  D.glueMap η F F' p.1.proj (p.1.2, p.2)

theorem continuousOn_glueEval_left {O : Set D.Space} (hO : IsOpen O)
    {Ψ : D.Space → c.data.2.manifold}
    (hΨ : ContMDiffOn (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ Ψ O)
    {S : Set (TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ))}
    (hS : ∀ p ∈ S, p.1.proj ∈ O)
    (hc : ∀ x ∈ O, ¬IsDiscCorner (discPart (c.data.2.map (Ψ x))))
    (heq : ∀ p ∈ S, D.glueMap η F F' p.1.proj = D.glueLeft η F (Ψ p.1.proj)
      (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) Ψ p.1.proj)) :
    ContinuousOn (D.glueEval η F F') S := by
  have hπ : Continuous fun p : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) => p.1.proj :=
    (FiberBundle.continuous_proj _ _).comp continuous_fst
  have hW : ContinuousOn (fun p : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) => tangentMap (manifoldModel (k + 1 + n))
        (manifoldModel (k + 1 + n)) Ψ p.1) S := by
    have h := (hΨ.continuousOn_tangentMapWithin (by simp) hO.uniqueMDiffOn).congr
      fun z hz => (show tangentMap (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) Ψ z =
        tangentMapWithin (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) Ψ O z by
          rw [tangentMapWithin, mfderivWithin_of_isOpen hO hz]
          rfl)
    exact h.comp continuous_fst.continuousOn fun p hp => hS p hp
  have hw : ContinuousOn (fun p : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) => c.data.2.map (Ψ p.1.proj)) S :=
    c.data.2.map.continuous.comp_continuousOn (hΨ.continuousOn.comp hπ.continuousOn hS)
  refine (continuousOn_conjFraming F hW (C := fun p => frameA (c.data.2.map (Ψ p.1.proj)))
    (B := fun p => D.shift η (c.data.2.map (Ψ p.1.proj))) (b := fun p => p.2.1)
    (u := fun p => p.2.2) (continuousOn_frameA hw fun p hp => hc _ (hS p hp))
    ((D.shift η).continuous.comp_continuousOn hw) (by fun_prop) (by fun_prop)).congr
      fun p hp => ?_
  rw [glueEval, heq p hp]
  rfl

theorem continuousOn_glueEval_right {O : Set D.Space} (hO : IsOpen O)
    {Ψ : D.Space → c'.data.2.manifold}
    (hΨ : ContMDiffOn (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ Ψ O)
    {S : Set (TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ))}
    (hS : ∀ p ∈ S, p.1.proj ∈ O)
    (hc : ∀ x ∈ O, ¬IsDiscCorner (discPart (targetReflection k n (c'.data.2.map (Ψ x)))))
    (heq : ∀ p ∈ S, D.glueMap η F F' p.1.proj = D.glueRight η F' (Ψ p.1.proj)
      (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) Ψ p.1.proj)) :
    ContinuousOn (D.glueEval η F F') S := by
  have hπ : Continuous fun p : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) => p.1.proj :=
    (FiberBundle.continuous_proj _ _).comp continuous_fst
  have hW : ContinuousOn (fun p : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) => tangentMap (manifoldModel (k + 1 + n))
        (manifoldModel (k + 1 + n)) Ψ p.1) S := by
    have h := (hΨ.continuousOn_tangentMapWithin (by simp) hO.uniqueMDiffOn).congr
      fun z hz => (show tangentMap (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) Ψ z =
        tangentMapWithin (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) Ψ O z by
          rw [tangentMapWithin, mfderivWithin_of_isOpen hO hz]
          rfl)
    exact h.comp continuous_fst.continuousOn fun p hp => hS p hp
  have hw : ContinuousOn (fun p : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) =>
        targetReflection k n (c'.data.2.map (Ψ p.1.proj))) S :=
    ((targetReflection k n).continuous.comp c'.data.2.map.continuous).comp_continuousOn
      (hΨ.continuousOn.comp hπ.continuousOn hS)
  refine (continuousOn_conjFraming F' hW
    (C := fun p => frameB (targetReflection k n (c'.data.2.map (Ψ p.1.proj))))
    (B := fun p => D.shift η (targetReflection k n (c'.data.2.map (Ψ p.1.proj))))
    (b := fun p => p.2.1) (u := fun p => p.2.2)
    (continuousOn_frameB hw fun p hp => hc _ (hS p hp))
    ((D.shift η).continuous.comp_continuousOn hw) (by fun_prop) (by fun_prop)).congr
      fun p hp => ?_
  rw [glueEval, heq p hp]
  rfl

theorem continuousAt_glueEval_seam (h : D.Aligned η F F') {q : y'.manifold} (hq : q ∈ D.inner)
    (p₀ : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ)) (hp₀ : p₀.1.proj = D.inl (D.u q)) :
    ContinuousAt (D.glueEval η F F') p₀ := by
  obtain ⟨Θ, U, hU, hm, hΘ, hch⟩ := D.exists_seamChart hq
  have hπ : Continuous fun p : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) => p.1.proj :=
    (FiberBundle.continuous_proj _ _).comp continuous_fst
  set S : Set (TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
    (Fin η.bundle.amb → ℝ) × (Fin s → ℝ)) := (fun p => p.1.proj) ⁻¹' U with hSdef
  have hS : IsOpen S := hU.preimage hπ
  refine ContinuousOn.continuousAt ?_ (hS.mem_nhds (show p₀.1.proj ∈ U from hp₀ ▸ hm))
  set τ : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
    (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) → ℝ := fun p => ((Θ p.1.proj).2 : ℝ) with hτ
  have hτc : ContinuousOn τ S := continuous_subtype_val.comp_continuousOn
    (continuous_snd.comp_continuousOn (hΘ.continuousOn.comp hπ.continuousOn fun _ h => h))
  have hT : ContinuousOn (fun p : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) => tangentMap (manifoldModel (k + 1 + n))
        ((manifoldModel (k + n)).prod (𝓡∂ 1)) Θ p.1) S := by
    have h := (hΘ.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).congr
      fun z hz => (show tangentMap (manifoldModel (k + 1 + n))
          ((manifoldModel (k + n)).prod (𝓡∂ 1)) Θ z =
        tangentMapWithin (manifoldModel (k + 1 + n)) ((manifoldModel (k + n)).prod (𝓡∂ 1))
          Θ U z by
          rw [tangentMapWithin, mfderivWithin_of_isOpen hU hz]
          rfl)
    exact h.comp continuous_fst.continuousOn fun p hp => hp
  have side : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) N]
      [IsManifold (manifoldModel (k + 1 + n)) ∞ N] (κ₀ : y'.manifold × unitInterval → N)
      (_ : ∀ q ∈ D.inner, ∀ t : unitInterval, (t : ℝ) < 1 →
        IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
          (manifoldModel (k + 1 + n)) ∞ κ₀ (q, t)) (e c₀ : ℝ)
      (V : Set (TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
        (Fin η.bundle.amb → ℝ) × (Fin s → ℝ))) (_ : V ⊆ S)
      (_ : ∀ p ∈ V, (sweep e c₀ (Θ p.1.proj)).2 ∈ Ico (0 : ℝ) 1),
      ∃ W : _ → TangentBundle (manifoldModel (k + 1 + n)) N, ContinuousOn W V ∧
        ∀ p ∈ V, W p = ⟨stripMap κ₀ (sweep e c₀ (Θ p.1.proj)),
          D.seamT κ₀ e c₀ (Θ p.1.proj) p.1.2⟩ := by
    intro N _ _ _ κ₀ hκ₀ e c₀ V hV hI
    set W₂ := fun p : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
        (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) => tangentMap
          ((manifoldModel (k + n)).prod (𝓡∂ 1)) ((manifoldModel (k + n)).prod 𝓘(ℝ))
          (sweep e c₀) (tangentMap (manifoldModel (k + 1 + n))
            ((manifoldModel (k + n)).prod (𝓡∂ 1)) Θ p.1) with hW₂
    have h₂ : ContinuousOn W₂ V :=
      ((contMDiff_sweep e c₀).continuous_tangentMap (by simp)).comp_continuousOn (hT.mono hV)
    have h₃ := (contMDiffOn_stripMap κ₀ hκ₀).continuousOn_tangentMapWithin (by simp)
      (uniqueMDiffOn_strip D.isOpen_inner)
    refine ⟨fun p => tangentMapWithin ((manifoldModel (k + n)).prod 𝓘(ℝ))
      (manifoldModel (k + 1 + n)) (stripMap κ₀) (D.inner ×ˢ Ico (0 : ℝ) 1) (W₂ p),
      h₃.comp h₂ fun p hp => ⟨(hch _ (hV hp)).1.1, hI p hp⟩, fun p hp => ?_⟩
    have hv := (hch _ (hV hp)).2.2 p.1.2
    refine congrArg (TotalSpace.mk (stripMap κ₀ (sweep e c₀ (Θ p.1.proj)))) ?_
    change _ = mfderivWithin ((manifoldModel (k + n)).prod 𝓘(ℝ)) (manifoldModel (k + 1 + n))
      (stripMap κ₀) (D.inner ×ˢ Ico (0 : ℝ) 1) (sweep e c₀ (Θ p.1.proj))
        (mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) ((manifoldModel (k + n)).prod 𝓘(ℝ))
          (sweep e c₀) (Θ p.1.proj) (D.chartDeriv (Θ p.1.proj) p.1.2))
    exact congrArg (fun z => mfderivWithin ((manifoldModel (k + n)).prod 𝓘(ℝ))
      (manifoldModel (k + 1 + n)) (stripMap κ₀) (D.inner ×ˢ Ico (0 : ℝ) 1)
        (sweep e c₀ (Θ p.1.proj)) (mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1))
          ((manifoldModel (k + n)).prod 𝓘(ℝ)) (sweep e c₀) (Θ p.1.proj) z)) hv
  set VL : Set (TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
    (Fin η.bundle.amb → ℝ) × (Fin s → ℝ)) := S ∩ {p | τ p ≤ 1 / 4} with hVL
  set VR : Set (TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
    (Fin η.bundle.amb → ℝ) × (Fin s → ℝ)) := S ∩ {p | 1 / 4 ≤ τ p} with hVR
  have hIL : ∀ p ∈ VL, (sweep (-2) (1 / 2) (Θ p.1.proj)).2 ∈ Ico (0 : ℝ) 1 := fun p hp => by
    have h₁ : τ p ≤ 1 / 4 := hp.2
    have h₂ := (hch _ hp.1).1.2.1
    change 1 / 2 + -2 * τ p ∈ Ico (0 : ℝ) 1
    change (0 : ℝ) < τ p at h₂
    exact ⟨by linarith, by linarith⟩
  have hIR : ∀ p ∈ VR, (sweep 2 (-(1 / 2)) (Θ p.1.proj)).2 ∈ Ico (0 : ℝ) 1 := fun p hp => by
    have h₁ : 1 / 4 ≤ τ p := hp.2
    have h₂ := (hch _ hp.1).1.2.2
    change -(1 / 2) + 2 * τ p ∈ Ico (0 : ℝ) 1
    change τ p < 1 / 2 at h₂
    exact ⟨by linarith, by linarith⟩
  have heq : ∀ p ∈ S, D.glueEval η F F' p =
      if τ p ≤ 1 / 4 then
        D.glueLeft η F (stripMap D.κ (sweep (-2) (1 / 2) (Θ p.1.proj)))
          (D.seamT D.κ (-2) (1 / 2) (Θ p.1.proj)) (p.1.2, p.2)
      else D.glueRight η F' (stripMap D.κ' (sweep 2 (-(1 / 2)) (Θ p.1.proj)))
          (D.seamT D.κ' 2 (-(1 / 2)) (Θ p.1.proj)) (p.1.2, p.2) := by
    intro p hp
    obtain ⟨h₁, h₂, -⟩ := hch _ hp
    have e : D.glueMap η F F' p.1.proj = D.glueMap η F F' (D.chartMap (Θ p.1.proj)) := by
      rw [h₂]
    rw [glueEval, e, D.glueMap_chartMap η F F' h₁]
    by_cases hc : τ p ≤ 1 / 4
    · rw [ite_eq_left hc, ite_eq_left (show ((Θ p.1.proj).2 : ℝ) ≤ 1 / 4 from hc)]
    · rw [ite_eq_right hc, ite_eq_right (show ¬((Θ p.1.proj).2 : ℝ) ≤ 1 / 4 from hc)]
  have noncornerL : ∀ p ∈ VL, ¬IsDiscCorner (discPart
      (c.data.2.map (stripMap D.κ (sweep (-2) (1 / 2) (Θ p.1.proj))))) := fun p hp => by
    have h₁ := (hch _ hp.1).1
    have h₂ := hIL p hp
    set t := sweep (-2) (1 / 2) (Θ p.1.proj) with ht
    have h₃ : t.1 ∈ D.inner := h₁.1
    by_cases hw : stripMap D.κ t ∈ D.U0
    · exact D.noncorner_left hw
    obtain ⟨q', hq'⟩ := D.exists_of_notMem_U0 hw
    have h₄ : (t.1, projIcc (0 : ℝ) 1 zero_le_one t.2) = (q', 0) := by
      refine D.hκ.injOn ?_ (show ((0 : unitInterval) : ℝ) < 1 from one_pos)
        (hq'.trans (D.hκ.zero q').symm)
      change ((projIcc (0 : ℝ) 1 zero_le_one t.2 : unitInterval) : ℝ) < 1
      rw [projIcc_of_mem _ (Ico_subset_Icc_self h₂)]
      exact h₂.2
    rw [hq']
    have h₅ : t.1 = q' := congrArg Prod.fst h₄
    exact D.noncorner_u (h₅ ▸ h₃)
  have noncornerR : ∀ p ∈ VR, ¬IsDiscCorner (discPart (targetReflection k n
      (c'.data.2.map (stripMap D.κ' (sweep 2 (-(1 / 2)) (Θ p.1.proj)))))) := fun p hp => by
    have h₁ := (hch _ hp.1).1
    have h₂ := hIR p hp
    set t := sweep 2 (-(1 / 2)) (Θ p.1.proj) with ht
    have h₃ : t.1 ∈ D.inner := h₁.1
    by_cases hw : stripMap D.κ' t ∈ D.U1
    · exact D.noncorner_right hw
    obtain ⟨q', hq'⟩ := not_not.1 hw
    have h₄ : (t.1, projIcc (0 : ℝ) 1 zero_le_one t.2) = (q', 0) := by
      refine D.hκ'.injOn ?_ (show ((0 : unitInterval) : ℝ) < 1 from one_pos)
        (hq'.symm.trans (D.hκ'.zero q').symm)
      change ((projIcc (0 : ℝ) 1 zero_le_one t.2 : unitInterval) : ℝ) < 1
      rw [projIcc_of_mem _ (Ico_subset_Icc_self h₂)]
      exact h₂.2
    have e : targetReflection k n (c'.data.2.map (stripMap D.κ' t)) =
        c.data.2.map (D.u q') := by
      rw [← hq']
      exact D.reflect_map_l q'
    rw [e]
    have h₅ : t.1 = q' := congrArg Prod.fst h₄
    exact D.noncorner_u (h₅ ▸ h₃)
  have contL : ContinuousOn (fun p => D.glueLeft η F
      (stripMap D.κ (sweep (-2) (1 / 2) (Θ p.1.proj)))
      (D.seamT D.κ (-2) (1 / 2) (Θ p.1.proj)) (p.1.2, p.2)) VL := by
    obtain ⟨W, hW, hWe⟩ := side D.κ D.isLocalDiffeomorphAt_κ (-2) (1 / 2) VL
      inter_subset_left hIL
    have hw : ContinuousOn (fun p => c.data.2.map (W p).proj) VL :=
      c.data.2.map.continuous.comp_continuousOn
        ((FiberBundle.continuous_proj _ _).comp_continuousOn hW)
    refine (continuousOn_conjFraming F hW (C := fun p => frameA (c.data.2.map (W p).proj))
      (B := fun p => D.shift η (c.data.2.map (W p).proj)) (b := fun p => p.2.1)
      (u := fun p => p.2.2) (continuousOn_frameA hw fun p hp => ?_)
      ((D.shift η).continuous.comp_continuousOn hw) (by fun_prop) (by fun_prop)).congr
        fun p hp => ?_
    · rw [hWe p hp]
      exact noncornerL p hp
    · have key := hWe p hp
      dsimp only
      generalize W p = z at key ⊢
      subst key
      rfl
  have contR : ContinuousOn (fun p => D.glueRight η F'
      (stripMap D.κ' (sweep 2 (-(1 / 2)) (Θ p.1.proj)))
      (D.seamT D.κ' 2 (-(1 / 2)) (Θ p.1.proj)) (p.1.2, p.2)) VR := by
    obtain ⟨W, hW, hWe⟩ := side D.κ' D.isLocalDiffeomorphAt_κ' 2 (-(1 / 2)) VR
      inter_subset_left hIR
    have hw : ContinuousOn (fun p => targetReflection k n (c'.data.2.map (W p).proj)) VR :=
      ((targetReflection k n).continuous.comp c'.data.2.map.continuous).comp_continuousOn
        ((FiberBundle.continuous_proj _ _).comp_continuousOn hW)
    refine (continuousOn_conjFraming F' hW
      (C := fun p => frameB (targetReflection k n (c'.data.2.map (W p).proj)))
      (B := fun p => D.shift η (targetReflection k n (c'.data.2.map (W p).proj)))
      (b := fun p => p.2.1) (u := fun p => p.2.2) (continuousOn_frameB hw fun p hp => ?_)
      ((D.shift η).continuous.comp_continuousOn hw) (by fun_prop) (by fun_prop)).congr
        fun p hp => ?_
    · rw [hWe p hp]
      exact noncornerR p hp
    · have key := hWe p hp
      dsimp only
      generalize W p = z at key ⊢
      subst key
      rfl
  have hr : ContinuousOn (fun p => if τ p ≤ 1 / 4 then
        D.glueLeft η F (stripMap D.κ (sweep (-2) (1 / 2) (Θ p.1.proj)))
          (D.seamT D.κ (-2) (1 / 2) (Θ p.1.proj)) (p.1.2, p.2)
      else D.glueRight η F' (stripMap D.κ' (sweep 2 (-(1 / 2)) (Θ p.1.proj)))
          (D.seamT D.κ' 2 (-(1 / 2)) (Θ p.1.proj)) (p.1.2, p.2)) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hτS : Continuous (S.domRestrict τ) := continuousOn_iff_continuous_domRestrict.1 hτc
    refine continuous_if_le hτS continuous_const
      (f' := fun p : S => D.glueLeft η F (stripMap D.κ (sweep (-2) (1 / 2) (Θ p.1.1.proj)))
        (D.seamT D.κ (-2) (1 / 2) (Θ p.1.1.proj)) (p.1.1.2, p.1.2))
      (g' := fun p : S => D.glueRight η F'
        (stripMap D.κ' (sweep 2 (-(1 / 2)) (Θ p.1.1.proj)))
        (D.seamT D.κ' 2 (-(1 / 2)) (Θ p.1.1.proj)) (p.1.1.2, p.1.2))
      (contL.comp continuous_subtype_val.continuousOn fun p hp => ⟨p.2, hp⟩)
      (contR.comp continuous_subtype_val.continuousOn fun p hp => ⟨p.2, hp⟩) fun p hp => ?_
    obtain ⟨h₁, -, -⟩ := hch _ p.2
    have e : Θ p.1.1.proj = D.chartMid (Θ p.1.1.proj).1 := Prod.ext rfl (Subtype.ext hp)
    have h₂ : (Θ p.1.1.proj).1 ∈ D.inner := h₁.1
    rw [e, sweep_left_mid, sweep_right_mid, stripMap_left_zero, stripMap_right_zero]
    exact DFunLike.congr_fun (D.glue_mid η F F' h h₂) _
  exact hr.congr heq

theorem continuousAt_glueEval (h : D.Aligned η F F')
    (p₀ : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ)) (hp₀ : p₀.1.proj ∉ D.corners) :
    ContinuousAt (D.glueEval η F F') p₀ := by
  have hπ : Continuous fun p : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) => p.1.proj :=
    (FiberBundle.continuous_proj _ _).comp continuous_fst
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  rcases D.notMem_corners_cases hp₀ with ⟨w, hw, e⟩ | ⟨w, hw, e⟩ | ⟨q, hq, e⟩
  · obtain ⟨Ψ, U, hU, hm, hΨw, hΨ, hch⟩ :=
      exists_localInverse_mfderiv (D.isLocalDiffeomorphAt_inl hw)
    set O := U ∩ Ψ ⁻¹' D.U0 with hOdef
    have hO : IsOpen O := hΨ.continuousOn.isOpen_inter_preimage hU D.isOpen_U0
    have hmem : p₀.1.proj ∈ O := e ▸ ⟨hm, by rw [mem_preimage, hΨw]; exact hw⟩
    have key : ∀ x ∈ O, D.glueMap η F F' x = D.glueLeft η F (Ψ x)
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) Ψ x) := by
      intro x hx
      obtain ⟨h₁, h₂, h₃⟩ := hch x hx.1
      have h₄ := D.glueMap_inl η F F' (show Ψ x ∈ D.U0 from hx.2)
      rw [h₁] at h₄
      have h₅ : (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inl
            (Ψ x)).inverse) =
          (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
            mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) Ψ x) :=
        inverse_eq_of_apply (E := Fin (k + 1 + n) → ℝ) (F := Fin (k + 1 + n) → ℝ) h₂ h₃
      rw [h₄]
      exact congrArg (D.glueLeft η F (Ψ x)) h₅
    have hc := D.continuousOn_glueEval_left η F F' hO (hΨ.mono inter_subset_left)
      (S := (fun p => p.1.proj) ⁻¹' O) (fun p hp => hp) (fun x hx => D.noncorner_left hx.2)
      fun p hp => key _ hp
    exact hc.continuousAt ((hO.preimage hπ).mem_nhds hmem)
  · obtain ⟨Ψ, U, hU, hm, hΨw, hΨ, hch⟩ :=
      exists_localInverse_mfderiv (D.isLocalDiffeomorphAt_inr hw)
    set O := U ∩ Ψ ⁻¹' D.U1 with hOdef
    have hO : IsOpen O := hΨ.continuousOn.isOpen_inter_preimage hU D.isOpen_U1
    have hmem : p₀.1.proj ∈ O := e ▸ ⟨hm, by rw [mem_preimage, hΨw]; exact hw⟩
    have key : ∀ x ∈ O, D.glueMap η F F' x = D.glueRight η F' (Ψ x)
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) Ψ x) := by
      intro x hx
      obtain ⟨h₁, h₂, h₃⟩ := hch x hx.1
      have h₄ := D.glueMap_inr η F F' (show Ψ x ∈ D.U1 from hx.2)
      rw [h₁] at h₄
      have h₅ : (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inr
            (Ψ x)).inverse) =
          (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
            mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) Ψ x) :=
        inverse_eq_of_apply (E := Fin (k + 1 + n) → ℝ) (F := Fin (k + 1 + n) → ℝ) h₂ h₃
      rw [h₄]
      exact congrArg (D.glueRight η F' (Ψ x)) h₅
    have hc := D.continuousOn_glueEval_right η F F' hO (hΨ.mono inter_subset_left)
      (S := (fun p => p.1.proj) ⁻¹' O) (fun p hp => hp) (fun x hx => D.noncorner_right hx.2)
      fun p hp => key _ hp
    exact hc.continuousAt ((hO.preimage hπ).mem_nhds hmem)
  · exact D.continuousAt_glueEval_seam η F F' h hq p₀ e.symm

end GlueData

end Novikov.WallSurgery.Tori
