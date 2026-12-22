module

public import Novikov.WallSurgery.Tori.AlignSwap

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab)

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem exists_alignIso {c : Cobordism y y'} {c' : Cobordism y' y''}
    {m : c.Marking} {m' : c'.Marking}
    {κ : y'.manifold × unitInterval → c.data.2.manifold} (hκ : m.IsFaceCollar κ)
    {κ' : y'.manifold × unitInterval → c'.data.2.manifold} (hκ' : m'.reverse.IsFaceCollar κ')
    (hfaces : ∀ q : y'.manifold, 7 / 8 ≤ ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ →
      ∀ (t : FaceModel k n) (v : Fin c'.data.1.bundle.amb → ℝ) (w : Fin c.data.1.bundle.amb → ℝ)
        (u' : Fin c'.data.2.stab → ℝ) (u : Fin c.data.2.stab → ℝ),
      c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, v, u') =
        ((c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, 0, 0)).1,
          c'.data.1.triv (c'.data.2.map (κ' (q, 0))) v, u') ∧
      (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k))
          (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w, u)).1,
        (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w, u)).2) =
        ((c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, 0, 0)).1,
          c.data.1.triv (c.data.2.map (κ (q, 0))) w, u))
    {σ extra : ℕ}
    (θ : (Fin σ → ℝ) ≃L[ℝ] ((Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.rank → ℝ) ×
      (Fin c'.data.2.stab → ℝ)) × (Fin c.data.2.stab → ℝ))
    (ι : (Fin extra → ℝ) ≃L[ℝ] (Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) ×
      (Fin c.data.2.stab → ℝ)) :
    ∃ (f : C(y'.manifold, Target (k + 1) n))
      (Af : y'.manifold → Frame (FaceModel k n) (Fin c'.data.1.bundle.amb → ℝ)
          (Fin c'.data.2.stab → ℝ) ((Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.rank → ℝ) ×
            (Fin c'.data.2.stab → ℝ)))
      (Bf : y'.manifold → Frame (FaceModel k n) (Fin c.data.1.bundle.amb → ℝ)
          (Fin c.data.2.stab → ℝ) ((Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) ×
            (Fin c.data.2.stab → ℝ)))
      (As : alignRegion k n → Frame (Fin (k + 1 + n) → ℝ) (Fin c'.data.1.bundle.amb → ℝ)
          (Fin c'.data.2.stab → ℝ) ((Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.rank → ℝ) ×
            (Fin c'.data.2.stab → ℝ)))
      (Bs : alignRegion k n → Frame (Fin (k + 1 + n) → ℝ) (Fin c.data.1.bundle.amb → ℝ)
          (Fin c.data.2.stab → ℝ) ((Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) ×
            (Fin c.data.2.stab → ℝ)))
      (Ψ : PIso (stabProj c'.data.1.bundle.proj ((Fin c'.data.2.stab → ℝ) × (Fin extra → ℝ)))
          (stabProj c.data.1.reflect.bundle.proj (Fin σ → ℝ)))
      (hh : PIso
        (((stabProj c'.data.1.bundle.proj ((Fin c'.data.2.stab → ℝ) × (Fin extra → ℝ))).comp
          f).comp (ContinuousMap.snd : C(unitInterval × y'.manifold, y'.manifold)))
        (((stabProj c.data.1.reflect.bundle.proj (Fin σ → ℝ)).comp f).comp ContinuousMap.snd)),
      (∀ q, f q = c'.data.2.map (κ' (q, 0))) ∧
      (∀ q t v u, (Af q).toFun (t, v, u) =
        c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, v, u)) ∧
      (∀ q z, stabProj c'.data.1.bundle.proj ((Fin c'.data.2.stab → ℝ) × (Fin extra → ℝ)) (f q) z =
        ((Af q).proj z.1, z.2)) ∧
      (∀ q t w u, (Bf q).toFun (t, w, u) =
        (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k))
            (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w, u)).1,
          (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w, u)).2)) ∧
      (∀ q₀, ∃ L : y'.manifold → (FaceModel k n ≃L[ℝ] FaceModel k n),
        ContinuousAt (fun q => ((Af q).precomp (L q)).toFun) q₀ ∧
        ContinuousAt (fun q => ((Af q).precomp (L q)).inv) q₀ ∧
        ContinuousAt (fun q => ((Bf q).precomp (L q)).toFun) q₀ ∧
        ContinuousAt (fun q => ((Bf q).precomp (L q)).inv) q₀) ∧
      (∀ z t v u, (As z).toFun (t, v, u) = (t, c'.data.1.triv z v, u)) ∧
      (∀ z t w u, (Bs z).toFun (t, w, u) = (t, c.data.1.triv (targetReflection k n z) w, u)) ∧
      (∀ z : alignRegion k n, Ψ.inv z = (As z).swInv (Bs z) θ ι) ∧
      (∀ q, hh.hom (0, q) = Ψ.hom (f q)) ∧
      (∀ q, hh.inv (1, q) = (Af q).swInv (Bf q) θ ι) ∧
      (∀ q, 7 / 8 ≤ ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ →
        ∀ s, hh.hom (s, q) = hh.hom (0, q)) ∧
      ∀ q, 7 / 8 ≤ ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ →
        ∃ δ : FaceModel k n →L[ℝ] (Fin (k + 1 + n) → ℝ),
          (∀ t v u, (Af q).toFun (t, v, u) = (δ t, c'.data.1.triv (f q) v, u)) ∧
            ∀ t w u, (Bf q).toFun (t, w, u) =
              (δ t, c.data.1.triv (targetReflection k n (f q)) w, u) := by
  have hiκ : ∀ q, κ' (q, 0) = m'.lower q := fun q => hκ'.zero q
  have hjκ : ∀ q, κ (q, 0) = m.upper q := fun q => hκ.zero q
  have hic : Continuous fun q => κ' (q, 0) := hκ'.continuous.comp (Continuous.prodMk_left 0)
  obtain ⟨f, hf⟩ : ∃ f : C(y'.manifold, Target (k + 1) n), ∀ q, f q = c'.data.2.map (κ' (q, 0)) :=
    ⟨⟨fun q => c'.data.2.map (κ' (q, 0)), c'.data.2.map.continuous.comp hic⟩, fun _ => rfl⟩
  have hfm : ∀ q, ((f q).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      reflectedHemisphere ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) ∧
        (f q).2 = (y'.map q).2 := fun q => by
    rw [hf, hiκ]
    exact m'.map_lower q
  have hjm : ∀ q, targetReflection k n (c'.data.2.map (κ' (q, 0))) = c.data.2.map (κ (q, 0)) := by
    intro q
    have h₁ := m.map_upper q
    change ((c.data.2.map (m.upper q)).1 : EuclideanSpace ℝ (Fin (k + 1))) = _ ∧
      (c.data.2.map (m.upper q)).2 = _ at h₁
    rw [← hf, hjκ]
    refine Prod.ext (Subtype.ext ?_) ((hfm q).2.trans h₁.2.symm)
    rw [targetReflection_fst, (hfm q).1, lastReflection_reflectedHemisphere]
    exact h₁.1.symm
  obtain ⟨g, H, K, mW, ρW, hρ0, hρ1, hmY, hfW, hgW, hKY⟩ := exists_alignData y' f hfm
  obtain ⟨Af, Bf, hAf, hAfP, hBf, hBfP, hchart⟩ := exists_faceFrames hκ hκ' hjm
  have hP₁f : ∀ q z, stabProj c'.data.1.bundle.proj
      ((Fin c'.data.2.stab → ℝ) × (Fin extra → ℝ)) (f q) z = ((Af q).proj z.1, z.2) :=
    fun q z => by
      rw [stabProj_apply, hAfP, hf]
  have hP₂f : ∀ q z, stabProj c.data.1.reflect.bundle.proj (Fin σ → ℝ) (f q) z =
      ((Bf q).proj z.1, z.2) := fun q z => by
    rw [stabProj_apply, hBfP, hf]
    rfl
  have hW : ∀ z ∈ alignRegion k n,
      BijOn (c'.data.1.triv z) {w | c'.data.1.bundle.proj z w = w} univ ∧
        BijOn (c.data.1.triv (targetReflection k n z))
          {w | c.data.1.bundle.proj (targetReflection k n z) w = w} univ := by
    intro z hz
    have h₁ := abs_last_le_of_mem_alignRegion hz
    refine ⟨c'.data.2.bijOn_triv_of_closure (mem_closure_coreImage_equator hz.1 h₁),
      c.data.2.bijOn_triv_of_closure (mem_closure_coreImage_equator ?_ ?_)⟩
    · rw [targetReflection_fst, LinearIsometryEquiv.norm_map]
      exact hz.1
    · rw [targetReflection_fst, LinearIsometryEquiv.norm_map,
        _root_.Novikov.WallSurgery.Odd.lastReflection_apply, ite_eq_left rfl, abs_neg]
      exact h₁
  obtain ⟨As, hAs, hAsP, hAsT, hAsI⟩ := exists_stdFrames (X := alignRegion k n) (N := k + 1 + n)
    (r := c'.data.1.bundle.rank) (s := c'.data.2.stab)
    (c'.data.1.triv.comp ⟨Subtype.val, continuous_subtype_val⟩)
    (c'.data.1.bundle.proj.comp ⟨Subtype.val, continuous_subtype_val⟩)
    (fun z v => DFunLike.congr_fun (c'.data.1.bundle.idem _) v)
    (fun z v => c'.data.1.triv_proj _ v) (fun z => (hW z z.2).1)
  obtain ⟨Bs, hBs, hBsP, hBsT, hBsI⟩ := exists_stdFrames (X := alignRegion k n) (N := k + 1 + n)
    (r := c.data.1.bundle.rank) (s := c.data.2.stab)
    (c.data.1.triv.comp ((targetReflection k n).comp ⟨Subtype.val, continuous_subtype_val⟩))
    (c.data.1.bundle.proj.comp ((targetReflection k n).comp
      ⟨Subtype.val, continuous_subtype_val⟩))
    (fun z v => DFunLike.congr_fun (c.data.1.bundle.idem _) v)
    (fun z v => c.data.1.triv_proj _ v) (fun z => (hW z z.2).2)
  obtain ⟨τ, hτ, hτi⟩ := exists_swapIso As Bs θ ι
    ((stabProj c'.data.1.bundle.proj
      ((Fin c'.data.2.stab → ℝ) × (Fin extra → ℝ))).restrict (alignRegion k n))
    ((stabProj c.data.1.reflect.bundle.proj (Fin σ → ℝ)).restrict (alignRegion k n))
    (fun z p => (stabProj_apply _ _ _ _).trans (by rw [hAsP]; rfl))
    (fun z p => (stabProj_apply _ _ _ _).trans (by rw [hBsP]; rfl))
    (fun z => ⟨Frame.continuousAt_swHom θ ι hAsT.continuousAt hBsI.continuousAt,
      Frame.continuousAt_swInv θ ι hAsI.continuousAt hBsT.continuousAt⟩)
  obtain ⟨ψ, hψ, hψi⟩ := exists_swapIso Af Bf θ ι
    ((stabProj c'.data.1.bundle.proj ((Fin c'.data.2.stab → ℝ) × (Fin extra → ℝ))).comp f)
    ((stabProj c.data.1.reflect.bundle.proj (Fin σ → ℝ)).comp f) hP₁f hP₂f
    (fun q₀ => by
      obtain ⟨L, h₁, h₂, h₃, h₄⟩ := hchart q₀
      exact continuousAt_swap_of_chart Af Bf θ ι q₀ L h₁ h₂ h₃ h₄)
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁ : Set y'.manifold,
      Y₁ = {q | 7 / 8 ≤ ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖} := ⟨_, rfl⟩
  have hstd : ∀ q ∈ Y₁, ∃ δ : FaceModel k n →L[ℝ] (Fin (k + 1 + n) → ℝ),
      (∀ t v u, (Af q).toFun (t, v, u) = (δ t, c'.data.1.triv (f q) v, u)) ∧
        ∀ t w u, (Bf q).toFun (t, w, u) =
          (δ t, c.data.1.triv (targetReflection k n (f q)) w, u) := by
    intro q hq
    rw [hY₁] at hq
    obtain ⟨δ, hδ⟩ : ∃ δ : FaceModel k n →L[ℝ] (Fin (k + 1 + n) → ℝ),
        ∀ t, δ t = (c'.data.2.framing.toFun (κ' (q, 0))
          (faceDeriv (c := c'.reverse) κ' q t, 0, 0)).1 :=
      ⟨(ContinuousLinearMap.fst ℝ _ _).comp ((Af q).toFun.comp (ContinuousLinearMap.inl ℝ
        (FaceModel k n) ((Fin c'.data.1.bundle.amb → ℝ) × (Fin c'.data.2.stab → ℝ)))),
        fun t => congrArg Prod.fst (hAf q t 0 0)⟩
    refine ⟨δ, fun t v u => ?_, fun t w u => ?_⟩
    · rw [hAf, hδ, hf]
      exact (hfaces q hq t v 0 u 0).1
    · rw [hBf, hδ, hf, hjm]
      exact (hfaces q hq t 0 w 0 u).2
  have hYm : ∀ q ∈ Y₁, 7 / 8 ≤ ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ := fun q hq => by
    rw [hY₁] at hq
    exact hq
  have hψτ : ∀ q (hq : q ∈ Y₁), ψ.hom q = τ.hom ⟨f q, hfW q (hYm q hq)⟩ := by
    intro q hq
    obtain ⟨δ, hA, hB⟩ := hstd q hq
    rw [hψ, hτ]
    refine Frame.swHom_congr _ _ _ _ _ _ δ ?_ (fun t v u => ?_) fun t w u => ?_
    · rw [hBfP, hBsP, ← hf]
      rfl
    · rw [hA, hAs]
      rfl
    · rw [hB, hBs]
      rfl
  obtain ⟨Ψ, hh, hΨτ, hh0, hh1, hhY⟩ := exists_relative_lift f g H K
    (stabProj c'.data.1.bundle.proj ((Fin c'.data.2.stab → ℝ) × (Fin extra → ℝ)))
    (stabProj c.data.1.reflect.bundle.proj (Fin σ → ℝ))
    (fun z v => Prod.ext (DFunLike.congr_fun (c'.data.1.bundle.idem z) _) rfl)
    (fun z v => Prod.ext (DFunLike.congr_fun (c.data.1.reflect.bundle.idem z) _) rfl)
    (alignRegion k n) isClosed_alignRegion Y₁ mW ρW hρ0 hρ1 (fun z => hY₁ ▸ hmY z)
    (fun q hq => hfW q (hYm q hq)) (fun z hz => hY₁ ▸ hgW z hz)
    (fun s q hq => by
      rw [hY₁] at hq ⊢
      exact hKY s q hq) τ ψ hψτ
  refine ⟨f, Af, Bf, As, Bs, Ψ, hh, hf, hAf, hP₁f, hBf, hchart, hAs, hBs,
    fun z => (Ψ.inv_unique τ (x := (z : Target (k + 1) n)) (y := z) rfl rfl (hΨτ z)).trans (hτi z),
    hh0, fun q => (hh.inv_unique ψ rfl rfl (hh1 q)).trans (hψi q), fun q hq s => ?_,
    fun q hq => hstd q (hY₁ ▸ hq)⟩
  exact (hhY s q (hY₁ ▸ hq)).trans (hhY 0 q (hY₁ ▸ hq)).symm

end Novikov.WallSurgery.Tori
