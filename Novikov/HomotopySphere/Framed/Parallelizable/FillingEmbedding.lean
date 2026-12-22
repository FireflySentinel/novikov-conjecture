module

public import Novikov.HomotopySphere.Framed.Parallelizable.TubeEmbedding
public import Novikov.HomotopySphere.Framed.Parallelizable.NullHomotopic
public import Novikov.HomotopySphere.Framed.Parallelizable.Orient
public import Novikov.HomotopySphere.Framed.Cobordant.Embedding
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff unitInterval Topology.Homotopy RealInnerProductSpace

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization IsSmoothOpenEmbedding)

namespace Framed

theorem exists_embeddedFilling {n N : ℕ} (hn : 1 ≤ n) (hN : N = 2 * n + 2)
    (M : OrientedHomotopySphere.{u} n) (V : CompactManifold.{u} (manifoldModel (n + 1)))
    (β : BoundaryParametrization M.toCompactManifold V) {j₀ : M.space → Fin N → ℝ}
    (hj : ContMDiff (closedModel n) 𝓘(ℝ, Fin N → ℝ) ∞ j₀) (hjinj : Injective j₀)
    (hjd : ∀ x (v : TangentSpace (closedModel n) x),
      mfderiv (closedModel n) 𝓘(ℝ, Fin N → ℝ) j₀ x v = 0 → v = 0)
    (hjc : ∀ x, j₀ x ∈ cubeInterior N) :
    ∃ (c : M.space × EuclideanHalfSpace 1 → V) (f : V → (Fin N → ℝ) × ℝ) (δ : ℝ),
      IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) c ∧
        (∀ x, c (x, halfLine 0 le_rfl) = β x) ∧
        ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ f ∧ Injective f ∧
        (∀ w (v : TangentSpace (manifoldModel (n + 1)) w),
          mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) f w v = 0 → v = 0) ∧
        0 < δ ∧ (∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ δ → f (c (x, s)) = (j₀ x, s.1 0)) ∧
        (∀ w, (f w).1 ∈ cubeInterior N) ∧ (∀ w, (f w).2 ∈ Icc (0 : ℝ) 1) ∧
        (∀ w, (f w).2 = 0 → w ∈ range β) ∧ ∀ w, (f w).2 ≠ 1 := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have := M.pathConnectedSpace hn
  have : Nonempty M.space := PathConnectedSpace.nonempty
  have : Nonempty (ManifoldHalfSpace (n + 1)) := ⟨⟨0, fun _ _ => le_rfl⟩⟩
  obtain ⟨x₀⟩ : Nonempty M.space := PathConnectedSpace.nonempty
  have : Nonempty V := ⟨β x₀⟩
  set R := HCobordism.refl M with hR
  have : Nonempty R.total := ⟨R.inr x₀⟩
  set X := V ⊕ R.total with hX
  set i₀ : M.space → X := Sum.inl ∘ β with hi₀
  set i₁ : M.space → X := Sum.inr ∘ R.inr with hi₁
  have hinl : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
      (Sum.inl : V → X) := ContMDiff.inl
  have hinr : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
      (Sum.inr : R.total → X) := ContMDiff.inr
  obtain ⟨v₀⟩ : Nonempty V := inferInstance
  obtain ⟨r₀⟩ : Nonempty R.total := inferInstance
  set πl : X → V := Sum.elim id fun _ => v₀ with hπl
  set πr : X → R.total := Sum.elim (fun _ => r₀) id with hπr
  have hπls : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ πl :=
    ContMDiff.sumElim contMDiff_id contMDiff_const
  have hπrs : ContMDiff (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ πr :=
    ContMDiff.sumElim contMDiff_const contMDiff_id
  set Fl : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1)) V X ∞ :=
    { toFun := Sum.inl
      invFun := πl
      source := univ
      target := range Sum.inl
      map_source' := fun a _ => mem_range_self a
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun _ _ => rfl
      right_inv' := fun _ ⟨_, ha⟩ => ha ▸ rfl
      open_source := isOpen_univ
      open_target := isOpen_range_inl
      contMDiffOn_toFun := hinl.contMDiffOn
      contMDiffOn_invFun := hπls.contMDiffOn } with hFl
  set Fr : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1)) R.total X ∞ :=
    { toFun := Sum.inr
      invFun := πr
      source := univ
      target := range Sum.inr
      map_source' := fun a _ => mem_range_self a
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun _ _ => rfl
      right_inv' := fun _ ⟨_, ha⟩ => ha ▸ rfl
      open_source := isOpen_univ
      open_target := isOpen_range_inr
      contMDiffOn_toFun := hinr.contMDiffOn
      contMDiffOn_invFun := hπrs.contMDiffOn } with hFr
  have hs₀ : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ i₀ :=
    isSmoothEmbedding_comp_of_eqOn (n := n) (M := M.toCompactManifold) β.isSmoothEmbedding continuous_inl
      Sum.inl_injective Fl (fun _ => mem_univ _) fun _ _ => rfl
  have hs₁ : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ i₁ :=
    isSmoothEmbedding_comp_of_eqOn (n := n) (M := M.space) R.inr_isSmoothEmbedding continuous_inr
      Sum.inr_injective Fr (fun _ => mem_univ _) fun _ _ => rfl
  have hb₀ : range i₀ ⊆ (manifoldModel (n + 1)).boundary X := by
    rintro _ ⟨x, rfl⟩
    refine ModelWithCorners.boundaryPoint_inl _ ?_
    have h : β x ∈ (manifoldModel (n + 1)).boundary V := by
      rw [← β.range_eq]
      exact mem_range_self x
    exact h
  have hb₁ : range i₁ ⊆ (manifoldModel (n + 1)).boundary X := by
    rintro _ ⟨x, rfl⟩
    refine ModelWithCorners.boundaryPoint_inr _ ?_
    have h : R.inr x ∈ (manifoldModel (n + 1)).boundary R.total := by
      rw [R.boundary_total]
      exact Or.inr (mem_range_self x)
    exact h
  have hd : Disjoint (range i₀) (range i₁) := by
    refine disjoint_range_iff.2 fun x y h => ?_
    exact Sum.inl_ne_inr h
  obtain ⟨E⟩ := exists_collaredEmbedding (n := n) (N := N) hN (M₀ := M.space) (M₁ := M.space)
    (W := X) (i₀ := i₀) (i₁ := i₁) hs₀ hs₁ hb₀ hb₁ hd hj hjinj hjd hjc
  have : PreconnectedSpace (EuclideanHalfSpace 1) := by
    have hc : Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} := fun a ha b hb s t hs ht _ =>
      add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
    exact Subtype.preconnectedSpace hc.isPreconnected
  have hcl : ∀ p, E.collar₀ p ∈ range (Sum.inl : V → X) := by
    intro p
    have h := (isPreconnected_range E.isSmooth₀.isOpenEmbedding.continuous).subset_left_of_subset_union
      (isOpen_range_inl (Y := R.total)) (isOpen_range_inr (X := V)) isCompl_range_inl_range_inr.disjoint
      (by rw [range_inl_union_range_inr]; exact subset_univ _)
      ⟨E.collar₀ (x₀, halfLine 0 le_rfl), mem_range_self _, β x₀, (E.collar₀_zero x₀).symm⟩
    exact h (mem_range_self p)
  set c : M.space × EuclideanHalfSpace 1 → V := πl ∘ E.collar₀ with hc
  have hcc : ∀ p, Sum.inl (c p) = E.collar₀ p := by
    intro p
    obtain ⟨a, ha⟩ := hcl p
    change Sum.inl (πl (E.collar₀ p)) = _
    rw [← ha]
    rfl
  have hcs : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) c := by
    refine ⟨?_, fun p => ?_⟩
    · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (hπls.continuous.comp E.isSmooth₀.isOpenEmbedding.continuous)
        (fun a b h => E.isSmooth₀.isOpenEmbedding.injective ?_) fun U hU => ?_
      · rw [← hcc, ← hcc, h]
      · have e : c '' U = Sum.inl ⁻¹' (E.collar₀ '' U) := by
          ext w
          constructor
          · rintro ⟨p, hp, rfl⟩
            exact ⟨p, hp, (hcc p).symm⟩
          · rintro ⟨p, hp, h⟩
            exact ⟨p, hp, Sum.inl_injective ((hcc p).trans h)⟩
        rw [e]
        exact (E.isSmooth₀.isOpenEmbedding.isOpenMap _ hU).preimage continuous_inl
    · have hinv : IsLocalDiffeomorphAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ πl
          (E.collar₀ p) := by
        refine Framed.isLocalDiffeomorphAt_of_eqOn Fl.symm ?_ ?_
        · exact hcl p
        · rintro _ ⟨a, rfl⟩
          rfl
      exact IsLocalDiffeomorphAt.comp (hf := E.isSmooth₀.isLocalDiffeomorph p) (hg := hinv)
  set f : V → (Fin N → ℝ) × ℝ := E.embed ∘ Sum.inl with hf
  have hfs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ f :=
    E.contMDiff_embed.comp hinl
  have hfd : ∀ w (v : TangentSpace (manifoldModel (n + 1)) w),
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) f w v = 0 → v = 0 := by
    intro w v hv
    have h2 := mfderiv_comp (I' := manifoldModel (n + 1)) w
      ((E.contMDiff_embed (Sum.inl w)).mdifferentiableAt h1) ((hinl w).mdifferentiableAt h1)
    have h3 := E.immersion (Sum.inl w)
      (mfderiv (manifoldModel (n + 1)) (manifoldModel (n + 1)) (Sum.inl : V → X) w v)
      ((DFunLike.congr_fun h2 v).symm.trans hv)
    have hl : IsLocalDiffeomorphAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
        (Sum.inl : V → X) w :=
      Framed.isLocalDiffeomorphAt_of_eqOn Fl (mem_univ w) fun _ _ => rfl
    exact (hl.mfderivToContinuousLinearEquiv h1).injective (h3.trans (map_zero _).symm)
  refine ⟨c, f, E.δ, hcs, fun x => ?_, hfs, ?_, hfd, E.δ_pos, fun x s hs => ?_,
    fun w => E.mem_cube _, fun w => E.snd_mem _, fun w hw => ?_, fun w hw => ?_⟩
  · refine Sum.inl_injective (β := R.total) ?_
    rw [hcc]
    exact E.collar₀_zero x
  · exact E.injective_embed.comp Sum.inl_injective
  · change E.embed (Sum.inl (c (x, s))) = _
    rw [hcc]
    exact E.embed_collar₀ x s hs
  · obtain ⟨x, hx⟩ := E.mem_range_of_snd_eq_zero _ hw
    exact ⟨x, Sum.inl_injective hx⟩
  · obtain ⟨x, hx⟩ := E.mem_range_of_snd_eq_one _ hw
    exact Sum.inr_ne_inl hx

end Framed

end Novikov.HomotopySphere
