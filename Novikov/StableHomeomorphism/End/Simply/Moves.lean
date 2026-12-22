module

public import Novikov.StableHomeomorphism.End.Cut.Disc
public import Novikov.StableHomeomorphism.End.Region
public import Novikov.StableHomeomorphism.End.Simply.Defining
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Function Topology Filter Metric
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.EndCollar

universe u

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

def lineShift (ε : ℝ) : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toEquiv := Equiv.addRight ε
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

def lineNeg : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toEquiv := Equiv.neg ℝ
  contMDiff_toFun := contDiff_neg.contMDiff
  contMDiff_invFun := contDiff_neg.contMDiff

namespace Cut

variable (c : Cut m W)

theorem smooth_comp_line (e : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) :
    IsSmoothOpenEmbedding ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2))
      (fun p : c.S × ℝ => c.map (p.1, e p.2)) := by
  set P := (Diffeomorph.refl (closedModel (m + 1)) c.S ∞).prodCongr e with hP
  exact ⟨c.smooth.isOpenEmbedding.comp P.toHomeomorph.isOpenEmbedding,
    fun p => IsLocalDiffeomorphAt.comp (hf := P.isLocalDiffeomorph p)
      (hg := c.smooth.isLocalDiffeomorph _)⟩

theorem level_eq_frontier : c.level = frontier c.side := c.frontier_side.symm

def levelSetHomeomorph : c.S ≃ₜ c.level :=
  (c.smooth.isOpenEmbedding.isEmbedding.comp
    (isEmbedding_prodMkLeft (0 : ℝ) : IsEmbedding fun s : c.S => (s, (0 : ℝ)))).toHomeomorph

theorem levelSetHomeomorph_apply (s : c.S) : (c.levelSetHomeomorph s).1 = c.map (s, 0) := rfl

def flip : Cut m W where
  S := c.S
  map p := c.map (p.1, lineNeg p.2)
  smooth := c.smooth_comp_line lineNeg
  side := c.coside
  isClosed := c.isClosed_coside
  preimage_side := by
    ext ⟨s, t⟩
    refine (c.mem_coside s (-t)).trans ?_
    exact neg_nonpos.trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  frontier_side := by
    have h : frontier c.coside = c.level := by
      rw [c.isClosed_coside.frontier_eq, c.interior_coside, level_eq_frontier,
        c.isClosed.frontier_eq]
      ext x
      simp only [Set.mem_sdiff, mem_compl_iff, not_not, coside]
      exact and_comm
    rw [h]
    exact congrArg range
      (funext fun _ => congrArg c.map (Prod.ext rfl (show (0 : ℝ) = lineNeg 0 from neg_zero.symm)))

theorem flip_side : c.flip.side = c.coside := rfl

theorem flip_coside : c.flip.coside = c.side := by
  change (interior c.coside)ᶜ = c.side
  rw [c.interior_coside, compl_compl]

theorem flip_level : c.flip.level = c.level :=
  congrArg range
    (funext fun _ => congrArg c.map (Prod.ext rfl (show lineNeg 0 = (0 : ℝ) from neg_zero)))

variable [T2Space W]

theorem continuous_defining : Continuous c.defining := c.contMDiff_defining.continuous

omit [T2Space W] in
theorem defining_eq_zero_iff {x : W} : c.defining x = 0 ↔ x ∈ c.level := by
  constructor
  · intro h
    have hr : x ∈ range c.map := by
      by_contra hn
      have h3 : 0 < collarProfile 3 := one_pos.trans_le (one_le_collarProfile (by norm_num))
      classical
      rw [defining, dite_eq_right hn] at h
      split_ifs at h <;> linarith
    obtain ⟨⟨s, t⟩, rfl⟩ := hr
    rw [defining_map, collarProfile_eq_iff (by simp)] at h
    obtain rfl : t = 0 := h
    exact mem_range_self s
  · rintro ⟨s, rfl⟩
    rw [defining_map]
    exact collarProfile_of_abs_le (by simp)

def shift (ε : ℝ) (hε : |ε| < 1) : Cut m W where
  S := c.S
  map p := c.map (p.1, lineShift ε p.2)
  smooth := c.smooth_comp_line (lineShift ε)
  side := {x | ε ≤ c.defining x}
  isClosed := isClosed_le continuous_const c.continuous_defining
  preimage_side := by
    ext ⟨s, t⟩
    change ε ≤ c.defining (c.map (s, t + ε)) ↔ (s, t) ∈ univ ×ˢ Ici (0 : ℝ)
    rw [defining_map, le_collarProfile_iff hε]
    exact le_add_iff_nonneg_left ε |>.trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  frontier_side := by
    have hmap (s : c.S) : c.defining (c.map (s, ε)) = ε := by
      rw [defining_map]
      exact collarProfile_of_abs_le hε.le
    refine Subset.antisymm (fun x hx => ?_) ?_
    · have h : c.defining x = ε :=
        (frontier_le_subset_eq continuous_const c.continuous_defining hx).symm
      have hr : x ∈ range c.map := by
        by_contra hn
        have h3 : 1 ≤ collarProfile 3 := one_le_collarProfile (by norm_num)
        have h4 := (abs_lt.1 hε)
        classical
        rw [defining, dite_eq_right hn] at h
        split_ifs at h <;> linarith
      obtain ⟨⟨s, t⟩, rfl⟩ := hr
      rw [defining_map, collarProfile_eq_iff hε] at h
      refine ⟨s, ?_⟩
      change c.map (s, 0 + ε) = c.map (s, t)
      rw [zero_add]
      exact congrArg (fun t => c.map (s, t)) h.symm
    · rintro _ ⟨s, rfl⟩
      change c.map (s, 0 + ε) ∈ frontier {x | ε ≤ c.defining x}
      rw [zero_add, (isClosed_le continuous_const c.continuous_defining).frontier_eq]
      refine ⟨(hmap s).ge, fun hi => ?_⟩
      have h : (fun t => c.map (s, t)) ⁻¹' interior {x | ε ≤ c.defining x} ∈ 𝓝 ε :=
        (c.smooth.isOpenEmbedding.continuous.comp
          (Continuous.prodMk_right s)).continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds hi)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h
      have ht : ε - δ / 2 ∈ ball ε δ := by
        rw [mem_ball, Real.dist_eq, show ε - δ / 2 - ε = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      have h2 := interior_subset (hball ht)
      change ε ≤ c.defining (c.map (s, ε - δ / 2)) at h2
      rw [defining_map, le_collarProfile_iff hε] at h2
      linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_ne_zero_of_vanish {F : W → ℝ} {d : E → W} {x : E}
    (hF : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ F) (hd : ContMDiff 𝓘(ℝ, E) (closedModel (m + 2)) ∞ d)
    {s₀ : c.S} (hx : d x = c.map (s₀, 0)) (hvan : ∀ᶠ s in 𝓝 s₀, F (c.map (s, 0)) = 0)
    (hreg : mfderiv (closedModel (m + 2)) 𝓘(ℝ) F (d x) ≠ 0)
    (h : fderiv ℝ (c.defining ∘ d) x ≠ 0) : fderiv ℝ (F ∘ d) x ≠ 0 := by
  have hl := c.smooth.isLocalDiffeomorph (s₀, 0)
  set g := hl.localInverse with hg
  have hgx : g (d x) = (s₀, 0) := by
    rw [hx]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hgs : ContMDiffAt (closedModel (m + 2)) ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) ∞ g (d x) := by
    rw [hx]
    exact hl.contMDiffAt_localInverse
  have hright : ∀ᶠ y in 𝓝 (d x), c.map (g y) = y := by
    rw [hx]
    exact hl.localInverse_eventuallyEq_right
  set q : E → c.S × ℝ := g ∘ d with hq
  have hqs : MDifferentiableAt 𝓘(ℝ, E) ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) q x :=
    (hgs.comp x hd.contMDiffAt).mdifferentiableAt (by simp)
  have hqx : q x = (s₀, 0) := hgx
  have hev : ∀ᶠ y in 𝓝 x, c.map (q y) = d y :=
    hd.continuous.continuousAt.eventually hright
  set h₀ : c.S × ℝ → ℝ := F ∘ c.map with hh₀
  have hh : MDifferentiableAt ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) h₀ (s₀, 0) :=
    (hF.comp c.smooth.isLocalDiffeomorph.contMDiff).mdifferentiable (by simp) _
  obtain ⟨D, hD⟩ : ∃ D : E →L[ℝ] (Fin (m + 1) → ℝ) × ℝ,
      D = mfderiv 𝓘(ℝ, E) ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) q x := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : (Fin (m + 1) → ℝ) × ℝ →L[ℝ] ℝ,
      L = mfderiv ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) h₀ (s₀, 0) := ⟨_, rfl⟩
  set κ : ℝ := deriv (fun t => h₀ (s₀, t)) 0 with hκ
  have hκL (v : Fin (m + 1) → ℝ) (t : ℝ) : L (v, t) = t * κ := by
    obtain ⟨A, hA⟩ : ∃ A : (Fin (m + 1) → ℝ) →L[ℝ] ℝ,
        A = mfderiv (closedModel (m + 1)) 𝓘(ℝ) (fun z => h₀ (z, (0 : ℝ))) s₀ := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ →L[ℝ] ℝ, B = fderiv ℝ (fun t => h₀ (s₀, t)) 0 := ⟨_, rfl⟩
    have h1 : L (v, t) = A v + B t := by
      rw [hL, hA, hB]
      refine (mfderiv_prod_eq_add_apply (v := (v, t)) hh).trans (congrArg₂ (· + ·) rfl ?_)
      exact DFunLike.congr_fun (mfderiv_eq_fderiv (f := fun t => h₀ (s₀, t)) (x := (0 : ℝ))) t
    have h2 : A = 0 := by
      have e : (fun z => h₀ (z, (0 : ℝ))) =ᶠ[𝓝 s₀] fun _ => (0 : ℝ) := hvan
      rw [hA, e.mfderiv_eq]
      exact mfderiv_const (I := closedModel (m + 1)) (I' := 𝓘(ℝ)) (c := (0 : ℝ)) (x := s₀)
    rw [h1, h2, hB]
    change (0 : ℝ) + fderiv ℝ (fun t => h₀ (s₀, t)) 0 t = t * κ
    rw [zero_add, hκ]
    exact fderiv_eq_deriv_mul.trans (mul_comm _ _)
  have hchain (G : W → ℝ) (hG : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ G)
      (M : (Fin (m + 1) → ℝ) × ℝ →L[ℝ] ℝ)
      (hM : M = mfderiv ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (G ∘ c.map) (s₀, 0)) (v : E) :
      fderiv ℝ (G ∘ d) x v = M (D v) := by
    have e : (G ∘ d) =ᶠ[𝓝 x] (G ∘ c.map) ∘ q := hev.mono fun y hy => (congrArg G hy).symm
    have hGm : MDifferentiableAt ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (G ∘ c.map) (q x) :=
      (hG.comp c.smooth.isLocalDiffeomorph.contMDiff).mdifferentiable (by simp) _
    have h1 := mfderiv_comp x hGm hqs
    rw [mfderiv_eq_fderiv, hqx] at h1
    rw [e.fderiv_eq, hM, hD]
    exact DFunLike.congr_fun h1 v
  have hdef (v : E) : fderiv ℝ (c.defining ∘ d) x v = (D v).2 := by
    obtain ⟨M, hM⟩ : ∃ M : (Fin (m + 1) → ℝ) × ℝ →L[ℝ] ℝ, M =
        mfderiv ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (c.defining ∘ c.map) (s₀, 0) :=
      ⟨_, rfl⟩
    rw [hchain _ c.contMDiff_defining M hM v]
    have e : c.defining ∘ c.map = collarProfile ∘ Prod.snd :=
      funext fun p => c.defining_map p
    have h1 := hasDerivAt_collarProfile 0
    rw [collarWeight_of_abs_le (by simp)] at h1
    have h2 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) collarProfile
        (Prod.snd (α := c.S) (β := ℝ) (s₀, 0)) := h1.differentiableAt.mdifferentiableAt
    have h3 := mfderiv_comp (s₀, (0 : ℝ)) h2
      (mdifferentiableAt_snd (I := closedModel (m + 1)) (I' := 𝓘(ℝ)) (M := c.S) (M' := ℝ))
    rw [mfderiv_snd, mfderiv_eq_fderiv] at h3
    have h4 : M = (fderiv ℝ collarProfile 0).comp
        (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ) := by
      rw [hM, e]
      exact h3
    rw [h4]
    change fderiv ℝ collarProfile 0 (D v).2 = (D v).2
    rw [fderiv_eq_deriv_mul, h1.deriv, one_mul]
  have hFd (v : E) : fderiv ℝ (F ∘ d) x v = (D v).2 * κ := by
    rw [hchain _ hF L hL v]
    exact hκL (D v).1 (D v).2
  have hκ0 : κ ≠ 0 := by
    intro h0
    refine hreg ?_
    have hL0 : L = 0 := by
      refine ContinuousLinearMap.ext fun w => ?_
      exact (hκL w.1 w.2).trans (by rw [h0, mul_zero]; rfl)
    have hFm : MDifferentiableAt (closedModel (m + 2)) 𝓘(ℝ) F (c.map (s₀, 0)) :=
      hF.mdifferentiable (by simp) _
    have h1 := mfderiv_comp (s₀, (0 : ℝ)) hFm (hl.mdifferentiableAt (by simp))
    have h2 := hl.isInvertible_mfderiv (by simp)
    rw [hx]
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, hv⟩ := h2.bijective.surjective w
    have h3 := DFunLike.congr_fun (h1.symm.trans (hL.symm.trans hL0)) v
    rw [ContinuousLinearMap.comp_apply] at h3
    rw [← hv]
    exact h3
  intro h0
  refine h (ContinuousLinearMap.ext fun v => ?_)
  have h1 := DFunLike.congr_fun h0 v
  rw [hFd] at h1
  rw [hdef]
  exact (mul_eq_zero.1 h1).resolve_right hκ0

omit [T2Space W] in
theorem exchange_of_removeHandle {k l : ℕ} [IsManifold (closedModel (m + 2)) ∞ W] [T2Space W]
    (hk : 0 < k) {φ : HandleSpace k l → W}
    (hφ : IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ)
    (hside : φ ⁻¹' c.side = closedBall 0 1 ×ˢ univ) (c' : Cut m W)
    (h : c'.side = c.side \ handleRemoved φ) : Exchange φ c.level c'.level := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hold : φ ⁻¹' c.level = oldSheet k l := by
    rw [level_eq_frontier, hφ.isOpenEmbedding.isOpenMap.preimage_frontier_eq_frontier_preimage
      hφ.isOpenEmbedding.continuous, hside, frontier_prod_univ_eq,
      frontier_closedBall _ one_ne_zero]
    rfl
  have hnew : c'.level = c.level \ φ '' (sphere 0 1 ×ˢ ball 0 1) ∪
      φ '' newSheet k l := by
    rw [level_eq_frontier, level_eq_frontier, h, frontier_removeHandle hφ hside]
    rfl
  refine ⟨hφ.isOpenEmbedding, hold, ?_, fun x hx => ?_⟩
  · rw [hnew, preimage_union, preimage_sdiff, hold,
      preimage_image_eq _ hφ.isOpenEmbedding.injective,
      preimage_image_eq _ hφ.isOpenEmbedding.injective]
  · rw [hnew]
    have h1 (S : Set (HandleSpace k l)) : x ∉ φ '' S := fun h => hx (image_subset_range _ _ h)
    exact ⟨fun h => h.elim And.left fun h => (h1 _ h).elim, fun h => Or.inl ⟨h, h1 _⟩⟩

end Cut

theorem isSmoothOpenEmbedding_prodMap_univBall (k l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) 𝓘(ℝ, HandleSpace k l)
      (Prod.map (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
        (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin l)) ε)) := by
  set e := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin l)) ε with he
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : e.target = ball 0 ε := OpenPartialHomeomorph.univBall_target _ hε
  refine ⟨IsOpenEmbedding.id.prodMap (e.isOpenEmbedding hs), fun p => ?_⟩
  let Φ : PartialDiffeomorph 𝓘(ℝ, HandleSpace k l) 𝓘(ℝ, HandleSpace k l) (HandleSpace k l)
      (HandleSpace k l) ∞ :=
    { toFun := Prod.map id e
      invFun := Prod.map id e.symm
      source := univ
      target := univ ×ˢ ball 0 ε
      map_source' := fun z _ => ⟨trivial, ht ▸ e.map_source (hs ▸ mem_univ z.2)⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => Prod.ext rfl (e.left_inv (hs ▸ mem_univ z.2))
      right_inv' := fun w hw => Prod.ext rfl (e.right_inv (ht.symm ▸ hw.2))
      open_source := isOpen_univ
      open_target := isOpen_univ.prod isOpen_ball
      contMDiffOn_toFun := (contDiff_fst.prodMk
        (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)).contMDiff.contMDiffOn
      contMDiffOn_invFun := (contDiff_fst.contDiffOn.prodMk
        (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiff_snd.contDiffOn
          fun w hw => hw.2)).contMDiffOn }
  exact Φ.isLocalDiffeomorphAt _ _ _ (mem_univ p)

theorem Cut.exists_exchange [IsManifold (closedModel (m + 2)) ∞ W] [T2Space W]
    [SecondCountableTopology W] (c : Cut m W) {k l : ℕ} (hk : 0 < k) (hkl : k + l = m + 2)
    (j : EuclideanSpace ℝ (Fin k) → W)
    (hj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (closedModel (m + 2)) ∞ j) (hinj : Injective j)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (closedModel (m + 2)) j x))
    (hside : j ⁻¹' c.side = closedBall 0 1) (hint : ∀ x, ‖x‖ < 1 → j x ∉ c.level)
    (htrans : ∀ x, ‖x‖ = 1 → fderiv ℝ (c.defining ∘ j) x ≠ 0) {O : Set W} (hO : IsOpen O)
    (hjO : ∀ x, ‖x‖ ≤ 1 → j x ∈ O) :
    ∃ (φ : HandleSpace k l → W) (c' : Cut m W),
      IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ ∧
        Exchange φ c.level c'.level ∧ (∀ x, ‖x‖ ≤ 1 → φ (x, 0) = j x) ∧
        φ '' (closedBall 0 1 ×ˢ univ) ⊆ O ∧ φ ⁻¹' c.side = closedBall 0 1 ×ˢ univ ∧
        c'.side = c.side \ handleRemoved φ := by
  obtain ⟨ψ, hψ, hψs, hψj⟩ := exists_handle_of_disc (k := k) (l := l) c hkl
    c.contMDiff_defining c.side_eq_defining (fun x => c.mfderiv_defining_ne_zero) j hj hinj himm
    hside hint fun x hx => by
      rw [mfderiv_eq_fderiv]
      exact htrans x hx
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ {(0 : EuclideanSpace ℝ (Fin l))} ⊆
      ψ ⁻¹' O := by
    rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
    change ψ (x, 0) ∈ O
    rw [hψj x hx]
    exact hjO x (mem_closedBall_zero_iff.1 hx)
  obtain ⟨U, V, -, hV, hU, h0, hUV⟩ := generalized_tube_lemma (isCompact_closedBall _ _)
    isCompact_singleton (hO.preimage hψ.isOpenEmbedding.continuous) hsub
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 (h0 rfl)
  have hA := isSmoothOpenEmbedding_prodMap_univBall k l hε
  set A := Prod.map (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin l)) ε) with hAd
  set φ : HandleSpace k l → W := ψ ∘ A with hφd
  have hφ : IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ :=
    ⟨hψ.isOpenEmbedding.comp hA.isOpenEmbedding,
      fun p => IsLocalDiffeomorphAt.comp (hf := hA.isLocalDiffeomorph p)
        (hg := hψ.isLocalDiffeomorph _)⟩
  have hφs : φ ⁻¹' c.side = closedBall 0 1 ×ˢ univ := by
    rw [hφd, preimage_comp, hψs]
    ext p
    exact and_congr_right fun _ => Iff.rfl
  obtain ⟨c', hc'⟩ := c.exists_removeHandle hφ hφs
  refine ⟨φ, c', hφ, c.exchange_of_removeHandle hk hφ hφs c' hc', fun x hx => ?_, ?_, hφs, hc'⟩
  · change ψ (x, OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin l)) ε 0) = j x
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact hψj x (mem_closedBall_zero_iff.2 hx)
  · rintro _ ⟨⟨x, y⟩, ⟨hx, -⟩, rfl⟩
    refine hUV (show (x, OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin l)) ε y) ∈
      U ×ˢ V from ⟨hU hx, hεV ?_⟩)
    rw [← OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin l)) hε]
    exact (OpenPartialHomeomorph.univBall 0 ε).map_source
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)

end Novikov.EndCollar
