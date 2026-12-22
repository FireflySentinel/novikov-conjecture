module

public import Novikov.HomotopySphere.Framed.Additive.SumManifold
public import Novikov.HomotopySphere.DiscTheorem
public import Novikov.HomotopySphere.Rotation

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall
  BoundaryParametrization HandleSphere)

variable {n : ℕ}

theorem isImmersionAt_of_conjugation {M M' : Type u} {V W : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [TopologicalSpace M'] [ChartedSpace (Fin n → ℝ) M']
    [TopologicalSpace V] [ChartedSpace (ManifoldHalfSpace (n + 1)) V]
    [TopologicalSpace W] [ChartedSpace (ManifoldHalfSpace (n + 1)) W]
    [IsManifold (closedModel n) ∞ M'] [IsManifold (manifoldModel (n + 1)) ∞ W]
    {f : M → V} {g : M' → W}
    (hf : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ f)
    (G : PartialDiffeomorph (closedModel n) (closedModel n) M M' ∞)
    (F : PartialDiffeomorph (manifoldModel (n + 1)) (manifoldModel (n + 1)) V W ∞)
    {a : M} (haG : a ∈ G.source) (haF : f a ∈ F.source)
    (he : ∀ᶠ x in 𝓝 a, g (G x) = F (f x)) (hg : ContinuousAt g (G a))
    (h : Manifold.IsImmersion (closedModel n) (manifoldModel (n + 1)) ∞ f) :
    Manifold.IsImmersionAtOfComplement ℝ (closedModel n) (manifoldModel (n + 1)) ∞ g (G a) := by
  have hx := h.isImmersionOfComplement_complement a
  obtain ⟨O, hOsub, hOo, haO⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem he
    (Filter.inter_mem (G.open_source.mem_nhds haG)
      (hf.isEmbedding.continuous.continuousAt.preimage_mem_nhds (F.open_source.mem_nhds haF))))
  have hfd : FiniteDimensional ℝ h.complement := by
    refine FiniteDimensional.of_injective
      (hx.equiv.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ (Fin n → ℝ) h.complement))
      (hx.equiv.injective.comp LinearMap.inr_injective)
  have hrank : Module.finrank ℝ h.complement = Module.finrank ℝ ℝ := by
    have h₁ := hx.equiv.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at h₁
    rw [Module.finrank_self]
    omega
  set φ : h.complement ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq hrank with hφ
  set eqv : ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).prodCongr φ.symm).trans hx.equiv with heqv
  set e : OpenPartialHomeomorph V W := F.toOpenPartialHomeomorph with hedef
  set d : OpenPartialHomeomorph M M' := G.toOpenPartialHomeomorph with hddef
  set dom := (d.symm.trans hx.domChart).restrOpen (d '' (d.source ∩ O))
    (d.isOpen_image_source_inter hOo) with hdom
  set cod := e.symm.trans hx.codChart with hcod
  have hGa : d a ∈ d '' (d.source ∩ O) := mem_image_of_mem _ ⟨haG, haO⟩
  have hda : d.symm (G a) = a := d.left_inv haG
  have hdommem : dom ∈ IsManifold.maximalAtlas (closedModel n) ∞ M' := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas hx.domChart_mem_maximalAtlas).comp
        (G.contMDiffOn_invFun.mono fun y hy => hy.1.1) fun y hy => hy.1.2
    · exact G.contMDiffOn_toFun.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hx.domChart_mem_maximalAtlas).mono
          fun y hy => hy.1.1) fun y hy => hy.1.2
  have hcodmem : cod ∈ IsManifold.maximalAtlas (manifoldModel (n + 1)) ∞ W := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas).comp
        (F.contMDiffOn_invFun.mono fun y hy => hy.1) fun y hy => hy.2
    · exact F.contMDiffOn_toFun.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas).mono
          fun y hy => hy.1) fun y hy => hy.2
  have hga : g (G a) = e (f a) := (he.self_of_nhds : g (G a) = F (f a))
  have hsymm : e.symm (g (G a)) = f a := by
    rw [hga]
    exact e.left_inv haF
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hg eqv dom cod ?_ ?_
    hdommem hcodmem ?_
  · refine ⟨⟨G.toPartialEquiv.map_source haG, ?_⟩, hGa⟩
    change d.symm (G a) ∈ hx.domChart.source
    rw [hda]
    exact hx.mem_domChart_source
  · refine ⟨?_, ?_⟩
    · change g (G a) ∈ e.target
      rw [hga]
      exact e.map_source haF
    · change e.symm (g (G a)) ∈ hx.codChart.source
      rw [hsymm]
      exact hx.mem_codChart_source
  · intro w hw
    have hwd : w ∈ dom.target := by simpa using hw
    obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hwd
    have hwt : w ∈ (hx.domChart.extend (closedModel n)).target := by simpa using hw1
    obtain ⟨y, ⟨hys, hyO⟩, hy⟩ := (hw3 : d (hx.domChart.symm w) ∈ d '' (d.source ∩ O))
    set x := hx.domChart.symm w with hxdef
    have hxs : x ∈ d.source := hw2
    have hxO : x ∈ O := d.injOn hys hxs hy ▸ hyO
    have h₁ := hx.writtenInCharts hwt
    have h₂ : g (G x) = e (f x) := (hOsub hxO).1
    have hxF : f x ∈ e.source := (hOsub hxO).2.2
    change manifoldModel (n + 1) (hx.codChart (e.symm (g (d x)))) = eqv (w, 0)
    have h₃ : e.symm (g (d x)) = f x := by
      change e.symm (g (G x)) = f x
      rw [h₂]
      exact e.left_inv hxF
    rw [h₃]
    have h₄ : eqv (w, 0) = hx.equiv (w, 0) := by
      change hx.equiv (w, φ.symm 0) = hx.equiv (w, 0)
      rw [map_zero]
    rw [h₄]
    exact h₁

def boundaryDisc {M V : Type u} [TopologicalSpace M] [TopologicalSpace V]
    (c : M × EuclideanHalfSpace 1 → V) (d : openUnitBall n → M) (z : halfBall n) : V :=
  c (d (halfTail z), halfLine (z.1.1 0) (z.1.2 0 rfl))

theorem isSmoothOpenEmbedding_boundaryDisc {M V : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M] [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) V]
    [IsManifold (manifoldModel (n + 1)) ∞ V]
    (c : M × EuclideanHalfSpace 1 → V)
    (hc : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) c)
    (d : openUnitBall n → M) (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d) :
    IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1))
      (boundaryDisc c d) := by
  have : Nonempty (openUnitBall n) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  have : Nonempty (halfBall n) := ⟨halfCenter n⟩
  have : Nonempty (M × EuclideanHalfSpace 1) := ⟨(d ⟨0, mem_ball_self one_pos⟩, halfLine 0 le_rfl)⟩
  obtain ⟨gd, hgd, hgds⟩ := exists_smooth_inverse hd
  obtain ⟨gc, hgc, hgcs⟩ := exists_smooth_inverse hc
  set T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)) with hT
  set k : halfBall n → M × EuclideanHalfSpace 1 := fun z =>
    (d (halfTail z), halfLine (z.1.1 0) (z.1.2 0 rfl)) with hk
  have htail : ContMDiff (manifoldModel (n + 1)) (𝓡 n) ∞ (halfTail (n := n)) := fun z => by
    refine contMDiffAt_opens ?_
    have hL : ContDiff ℝ ∞ fun v : Fin (n + 1) → ℝ => T.symm (Fin.tail v) :=
      (T.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).contDiff.comp (contDiff_pi.2 fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i.succ).contDiff)
    exact hL.contMDiff.contMDiffAt.comp z contMDiff_halfCoordinates.contMDiffAt
  have hhead : ContMDiff (manifoldModel (n + 1)) (𝓡∂ 1) ∞
      fun z : halfBall n => halfLine (z.1.1 0) (z.1.2 0 rfl) := by
    rw [← contMDiffOn_univ]
    refine contMDiff_halfLine (ContMDiff.contMDiffOn ?_)
    have hL : ContDiff ℝ ∞ fun v : Fin (n + 1) → ℝ =>
        (WithLp.toLp 2 (fun _ : Fin 1 => v 0) : EuclideanSpace ℝ (Fin 1)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm.contDiff.comp
        (contDiff_pi.2 fun _ =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).contDiff)
    exact hL.contMDiff.comp contMDiff_halfCoordinates
  have hks : ContMDiff (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ k :=
    (hd.isLocalDiffeomorph.contMDiff.comp htail).prodMk hhead
  set back : M × EuclideanHalfSpace 1 → Fin (n + 1) → ℝ := fun p =>
    Fin.cons (p.2.1 0) (T (gd p.1).1) with hback
  have hbk : ∀ z : halfBall n, back (k z) = z.1.1 := fun z => by
    change Fin.cons (z.1.1 0) (T (gd (d (halfTail z))).1) = z.1.1
    rw [hgd]
    exact Fin.cons_self_tail z.1.1
  have hkinj : Injective k := fun a b h => by
    refine Subtype.ext (Subtype.ext ?_)
    rw [← hbk a, ← hbk b, h]
  have hbc : ∀ p : M × EuclideanHalfSpace 1, p.1 ∈ range d → ContinuousAt back p := fun p hp => by
    obtain ⟨w, hw⟩ := hp
    have h₁ : ContinuousAt gd p.1 := hw ▸ (hgds w).continuousAt
    have h₂ : ContinuousAt (fun q : M × EuclideanHalfSpace 1 => T (gd q.1).1) p :=
      T.continuous.continuousAt.comp (continuous_subtype_val.continuousAt.comp
        (h₁.comp continuousAt_fst))
    have h₃ : Continuous fun q : M × EuclideanHalfSpace 1 => q.2.1 0 :=
      (contMDiff_halfLineCoordinate).continuous.comp continuous_snd
    refine continuousAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hback, Fin.cons_zero]
      exact h₃.continuousAt
    · simp only [hback, Fin.cons_succ]
      exact (continuous_apply j).continuousAt.comp h₂
  have hbmem : ∀ p : M × EuclideanHalfSpace 1, ∀ i : Fin (n + 1), i.val = 0 → 0 ≤ back p i := by
    intro p i hi
    obtain rfl : i = 0 := Fin.ext hi
    exact p.2.2
  set O : Set (M × EuclideanHalfSpace 1) :=
    {p | p.1 ∈ range d ∧ euclideanNorm (back p) < 1} with hO
  have hOo : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    have h₁ : ∀ᶠ q in 𝓝 p, q.1 ∈ range d :=
      continuousAt_fst.preimage_mem_nhds (hd.isOpenEmbedding.isOpen_range.mem_nhds hp.1)
    have h₂ : ∀ᶠ q in 𝓝 p, euclideanNorm (back q) < 1 := by
      have hc₂ : ContinuousAt (fun q => euclideanNorm (back q)) p :=
        ((PiLp.continuous_toLp 2 _).norm.continuousAt).comp (hbc p hp.1)
      exact hc₂.eventually_lt continuousAt_const hp.2
    exact Filter.inter_mem h₁ h₂
  have hkO : ∀ z, k z ∈ O := fun z => by
    refine ⟨mem_range_self _, ?_⟩
    rw [hbk]
    exact z.2
  have hinv : ∀ p (hp : p ∈ O), k ⟨⟨back p, hbmem p⟩, hp.2⟩ = p := by
    rintro ⟨x, s⟩ hp
    obtain ⟨w, hw⟩ := hp.1
    change d w = x at hw
    have hgx : gd x = w := hw ▸ hgd w
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change d (halfTail ⟨⟨back (x, s), hbmem (x, s)⟩, hp.2⟩) = x
      have e : halfTail ⟨⟨back (x, s), hbmem (x, s)⟩, hp.2⟩ = w := by
        refine Subtype.ext ?_
        change WithLp.toLp 2 (Fin.tail (back (x, s))) = w.1
        simp only [hback, Fin.tail_cons, hgx]
        rfl
      rw [e]
      exact hw
    · change (halfLine (back (x, s) 0) (hbmem (x, s) 0 rfl)).1 = s.1
      ext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
  have hkopen : IsOpenMap k := by
    intro S hS
    obtain ⟨S', hS', e⟩ : ∃ S' : Set (Fin (n + 1) → ℝ), IsOpen S' ∧
        (fun z : halfBall n => z.1.1) ⁻¹' S' = S := by
      have hind : IsInducing fun z : halfBall n => z.1.1 :=
        IsInducing.subtypeVal.comp IsInducing.subtypeVal
      exact (hind.isOpen_iff).1 hS
    have e₁ : k '' S = O ∩ back ⁻¹' S' := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨hkO z, ?_⟩
        change back (k z) ∈ S'
        rw [hbk]
        rw [← e] at hz
        exact hz
      · rintro ⟨hp, hpS⟩
        refine ⟨⟨⟨back p, hbmem p⟩, hp.2⟩, ?_, hinv p hp⟩
        rw [← e]
        exact hpS
    rw [e₁]
    refine ContinuousOn.isOpen_inter_preimage (fun p hp => ?_) hOo hS'
    exact (hbc p hp.1).continuousWithinAt
  have hkc : Continuous k := hks.continuous
  have hke : IsOpenEmbedding k := IsOpenEmbedding.of_continuous_injective_isOpenMap hkc hkinj hkopen
  classical
  set g : V → halfBall n := fun v =>
    if h : gc v ∈ O then ⟨⟨back (gc v), hbmem (gc v)⟩, h.2⟩ else halfCenter n with hg
  have hcomp : boundaryDisc c d = c ∘ k := rfl
  rw [hcomp]
  refine isSmoothOpenEmbedding_of_inverse (hc.isOpenEmbedding.comp hke)
    (hc.isLocalDiffeomorph.contMDiff.comp hks) g (fun z => ?_) fun z => ?_
  · change g (c (k z)) = z
    have h₁ : gc (c (k z)) ∈ O := Eq.mpr (congrArg (· ∈ O) (hgc (k z))) (hkO z)
    refine (dite_eq_left h₁).trans (Subtype.ext (Subtype.ext ?_))
    change back (gc (c (k z))) = z.1.1
    rw [hgc, hbk]
  · change ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ g (c (k z))
    refine contMDiffAt_opens ?_
    refine (contMDiffAt_halfSpace_iff _ _).2 ?_
    have h₁ : ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ gc (c (k z)) :=
      hgcs (k z)
    have h₂ : gc (c (k z)) = k z := hgc _
    have h₃ : ∀ᶠ v in 𝓝 (c (k z)), gc v ∈ O :=
      h₁.continuousAt.preimage_mem_nhds (hOo.mem_nhds (Eq.mpr (congrArg (· ∈ O) h₂) (hkO z)))
    have h₄ : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ back (k z) := by
      have h₅ : ContMDiffAt (closedModel n) (𝓡 n) ∞ gd (d (halfTail z)) := hgds _
      have h₆ : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, Fin n → ℝ) ∞
          (fun q : M × EuclideanHalfSpace 1 => T (gd q.1).1) (k z) := by
        have h₇ : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) (𝓡 n) ∞
            (fun q : M × EuclideanHalfSpace 1 => gd q.1) (k z) :=
          ContMDiffAt.comp (g := gd) (f := Prod.fst) (k z) h₅ contMDiffAt_fst
        have h₈ : ContMDiff (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ fun w : openUnitBall n => T w.1 :=
          (T : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ)).contDiff.contMDiff.comp
            contMDiff_subtype_val
        exact h₈.contMDiffAt.comp (k z) h₇
      have h₉ : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
          (fun q : M × EuclideanHalfSpace 1 => q.2.1 0) (k z) :=
        contMDiff_halfLineCoordinate.contMDiffAt.comp (k z) contMDiffAt_snd
      refine contMDiffAt_pi_module_iff.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [hback, Fin.cons_zero]
        exact h₉
      · simp only [hback, Fin.cons_succ]
        exact (contMDiffAt_pi_module_iff.1 h₆) j
    rw [← h₂] at h₄
    refine (h₄.comp (c (k z)) h₁).congr_of_eventuallyEq ?_
    filter_upwards [h₃] with v hv
    exact congrArg (fun w : halfBall n => w.1.1) (dite_eq_left hv)

structure BoundaryGluing (M₁ M₂ : OrientedHomotopySphere.{u} n)
    (V₁ V₂ : CompactManifold.{u} (manifoldModel (n + 1)))
    (β₁ : BoundaryParametrization M₁.toCompactManifold V₁)
    (β₂ : BoundaryParametrization M₂.toCompactManifold V₂) where
  sphere : OrientedHomotopySphere.{u} n
  sum : ConnectedSum M₁ M₂ sphere
  collar₁ : M₁.space × EuclideanHalfSpace 1 → V₁
  collar₂ : M₂.space × EuclideanHalfSpace 1 → V₂
  collar₁_isSmoothOpenEmbedding :
    IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) collar₁
  collar₂_isSmoothOpenEmbedding :
    IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) collar₂
  collar₁_zero : ∀ x, collar₁ (x, halfLine 0 le_rfl) = β₁.toFun x
  collar₂_zero : ∀ x, collar₂ (x, halfLine 0 le_rfl) = β₂.toFun x
  total : CompactManifold.{u} (manifoldModel (n + 1))
  side₁ : CompactManifold.puncture V₁ (boundaryDisc collar₁ sum.disc₁ (halfCenter n)) → total
  side₂ : CompactManifold.puncture V₂ (boundaryDisc collar₂ sum.disc₂ (halfCenter n)) → total
  side₁_isSmoothOpenEmbedding :
    IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) side₁
  side₂_isSmoothOpenEmbedding :
    IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) side₂
  covers : range side₁ ∪ range side₂ = univ
  side_eq_side : ∀ a b, side₁ a = side₂ b ↔ ∃ z : halfBall n, z ≠ halfCenter n ∧
    boundaryDisc collar₁ sum.disc₁ z = a.1 ∧ boundaryDisc collar₂ sum.disc₂ (halfFlip z) = b.1
  boundary : BoundaryParametrization sphere.toCompactManifold total
  end₁ : puncture M₁ (sum.disc₁ (ballCenter n)) →
    CompactManifold.puncture V₁ (boundaryDisc collar₁ sum.disc₁ (halfCenter n))
  end₂ : puncture M₂ (sum.disc₂ (ballCenter n)) →
    CompactManifold.puncture V₂ (boundaryDisc collar₂ sum.disc₂ (halfCenter n))
  end₁_val : ∀ a, (end₁ a).1 = β₁.toFun a.1
  end₂_val : ∀ a, (end₂ a).1 = β₂.toFun a.1
  boundary_old₁ : ∀ a, boundary.toFun (sum.old₁ a) = side₁ (end₁ a)
  boundary_old₂ : ∀ b, boundary.toFun (sum.old₂ b) = side₂ (end₂ b)

theorem boundaryDisc_center {M V : Type u} [TopologicalSpace M] [TopologicalSpace V]
    (c : M × EuclideanHalfSpace 1 → V) (d : openUnitBall n → M) :
    boundaryDisc c d (halfCenter n) = c (d (ballCenter n), halfLine 0 le_rfl) := by
  have e : halfTail (halfCenter n) = ballCenter n := halfTail_center
  unfold boundaryDisc
  rw [e]
  rfl

theorem nonempty_boundaryGluing (hn : 5 ≤ n) (M₁ M₂ : OrientedHomotopySphere.{u} n)
    (V₁ V₂ : CompactManifold.{u} (manifoldModel (n + 1)))
    (β₁ : BoundaryParametrization M₁.toCompactManifold V₁)
    (β₂ : BoundaryParametrization M₂.toCompactManifold V₂) :
    Nonempty (BoundaryGluing M₁ M₂ V₁ V₂ β₁ β₂) := by
  have : NeZero n := ⟨by omega⟩
  have : PathConnectedSpace M₁.space := M₁.pathConnectedSpace (by omega)
  have : PathConnectedSpace M₂.space := M₂.pathConnectedSpace (by omega)
  obtain ⟨x₁⟩ : Nonempty M₁.space := inferInstance
  obtain ⟨x₂⟩ : Nonempty M₂.space := inferInstance
  have : Nonempty M₁.toCompactManifold := ⟨x₁⟩
  have : Nonempty M₂.toCompactManifold := ⟨x₂⟩
  obtain ⟨d₁, h₁, -, -, q₁⟩ := exists_positiveDisc M₁ x₁ isOpen_univ (mem_univ _)
  obtain ⟨d₀, h₀, -, -, q₀⟩ := exists_positiveDisc M₂ x₂ isOpen_univ (mem_univ _)
  set d₂ : openUnitBall n → M₂.space := d₀ ∘ ballReflect with hd₂
  have h₂ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₂ :=
    isSmoothOpenEmbedding_comp_ballReflect h₀
  have q₂ : IsPositiveDisc (isSmoothOpenEmbedding_comp_ballReflect h₂) := by
    have e : d₂ ∘ ballReflect = d₀ := by
      funext z
      change d₀ (ballReflect (ballReflect z)) = d₀ z
      rw [ballReflect_ballReflect]
    have key : ∀ (d : openUnitBall n → M₂.space)
        (h : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d), d = d₀ → IsPositiveDisc h := by
      rintro d h rfl
      exact q₀
    exact key _ _ e
  obtain ⟨P, s, hs₁, hs₂⟩ := exists_connectedSum_of_discs hn M₁ M₂ d₁ d₂ h₁ h₂ q₁ q₂
  have hr₁ : range β₁.toFun ⊆ (manifoldModel (n + 1)).boundary V₁ := β₁.range_eq.le
  have hr₂ : range β₂.toFun ⊆ (manifoldModel (n + 1)).boundary V₂ := β₂.range_eq.le
  obtain ⟨c₁, hc₁, hc₁0⟩ := exists_collar β₁.isSmoothEmbedding hr₁
  obtain ⟨c₂, hc₂, hc₂0⟩ := exists_collar β₂.isSmoothEmbedding hr₂
  have : LocallyCompactSpace (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).locallyCompactSpace
  have : SecondCountableTopology (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).secondCountableTopology
  have hz : ∃ z : halfBall n, z ≠ halfCenter n := by
    have h : euclideanNorm (Pi.single 0 (1 / 2) : Fin (n + 1) → ℝ) = 1 / 2 := by
      rw [euclideanNorm, PiLp.toLp_single, PiLp.norm_single]
      norm_num
    refine ⟨⟨⟨Pi.single 0 (1 / 2), fun i hi => ?_⟩,
      show euclideanNorm (Pi.single 0 (1 / 2) : Fin (n + 1) → ℝ) < 1 by rw [h]; norm_num⟩,
      fun e => ?_⟩
    · obtain rfl : i = 0 := Fin.ext hi
      rw [Pi.single_eq_same]
      norm_num
    · have h' := halfRadius_eq_zero.2 e
      change euclideanNorm (Pi.single 0 (1 / 2) : Fin (n + 1) → ℝ) = 0 at h'
      rw [h] at h'
      norm_num at h'
  have k₁ := isSmoothOpenEmbedding_boundaryDisc c₁ hc₁ s.disc₁ s.disc₁_isSmoothOpenEmbedding
  have k₂ := isSmoothOpenEmbedding_boundaryDisc c₂ hc₂ s.disc₂ s.disc₂_isSmoothOpenEmbedding
  obtain ⟨W, o₁, o₂, ho₁, ho₂, hcov, hoo⟩ := exists_puncturedGluing V₁ V₂
    (boundaryDisc c₁ s.disc₁) (boundaryDisc c₂ s.disc₂) k₁ k₂ (halfCenter n) halfFlip halfRadius
    continuous_halfRadius (fun _ => euclideanNorm_nonneg _) (fun _ => halfRadius_eq_zero)
    (fun _ hb => isCompact_halfRadius_le hb) (fun h => halfFlip_ne_center h)
    (fun h => halfFlip_halfFlip h) (fun _ h => halfRadius_halfFlip h)
    (fun _ h => contMDiffAt_halfFlip h) hz
  have hp₁ : boundaryDisc c₁ s.disc₁ (halfCenter n) = β₁.toFun (s.disc₁ (ballCenter n)) := by
    exact (boundaryDisc_center c₁ s.disc₁).trans (hc₁0 _)
  have hp₂ : boundaryDisc c₂ s.disc₂ (halfCenter n) = β₂.toFun (s.disc₂ (ballCenter n)) := by
    exact (boundaryDisc_center c₂ s.disc₂).trans (hc₂0 _)
  have hβ₁i : Injective β₁.toFun := β₁.isSmoothEmbedding.isEmbedding.injective
  have hβ₂i : Injective β₂.toFun := β₂.isSmoothEmbedding.isEmbedding.injective
  set e₁ : puncture M₁ (s.disc₁ (ballCenter n)) →
      CompactManifold.puncture V₁ (boundaryDisc c₁ s.disc₁ (halfCenter n)) := fun a =>
    ⟨β₁.toFun a.1, fun h => a.2 (hβ₁i (h.trans hp₁))⟩ with he₁
  set e₂ : puncture M₂ (s.disc₂ (ballCenter n)) →
      CompactManifold.puncture V₂ (boundaryDisc c₂ s.disc₂ (halfCenter n)) := fun a =>
    ⟨β₂.toFun a.1, fun h => a.2 (hβ₂i (h.trans hp₂))⟩ with he₂
  have hcol : ∀ {M V : Type u} [TopologicalSpace M] [TopologicalSpace V]
      (c : M × EuclideanHalfSpace 1 → V), Injective c → ∀ (β : M → V),
      (∀ x, c (x, halfLine 0 le_rfl) = β x) → ∀ (d : openUnitBall n → M) (z : halfBall n)
      (y : M), boundaryDisc c d z = β y ↔ z.1.1 0 = 0 ∧ d (halfTail z) = y := by
    intro M V _ _ c hc β hc0 d z y
    constructor
    · intro h
      rw [← hc0] at h
      have h' := hc h
      refine ⟨?_, congrArg Prod.fst h'⟩
      have h₂ := congrArg (fun p : M × EuclideanHalfSpace 1 => p.2.1 0) h'
      exact h₂
    · rintro ⟨h0, hd⟩
      rw [← hc0, boundaryDisc, hd]
      have e : halfLine (z.1.1 0) (z.1.2 0 rfl) = halfLine 0 le_rfl := by
        refine Subtype.ext ?_
        ext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact h0
      rw [e]
  have hflip : ∀ z : halfBall n, z ≠ halfCenter n → z.1.1 0 = 0 →
      (halfFlip z).1.1 0 = 0 ∧ (halfTail (halfFlip z)).1 =
        ((1 - halfRadius z) / halfRadius z) • (halfTail z).1 := fun z hz h0 => by
    have hco := coe_halfFlip hz
    refine ⟨?_, ?_⟩
    · rw [hco]
      change _ * z.1.1 0 = 0
      rw [h0, mul_zero]
    · change WithLp.toLp 2 (Fin.tail (halfFlip z).1.1) = _
      rw [hco]
      rfl
  have hnorm : ∀ z : halfBall n, z.1.1 0 = 0 → ‖(halfTail z).1‖ = halfRadius z := fun z h0 => by
    have h := euclideanNorm_sq_eq z.1.1
    rw [h0] at h
    have h' : ‖(halfTail z).1‖ ^ 2 = halfRadius z ^ 2 := by
      change euclideanNorm (Fin.tail z.1.1) ^ 2 = euclideanNorm z.1.1 ^ 2
      rw [h]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (euclideanNorm_nonneg _)).1 h'
  have hiff : ∀ a b, s.old₁ a = s.old₂ b ↔ o₁ (e₁ a) = o₂ (e₂ b) := fun a b => by
    rw [s.old_eq_old, hoo]
    constructor
    · rintro ⟨w, t, z, z', ht, hz, hz', hza, hzb⟩
      have hw1 : ‖(w : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
      have hzn : ‖z.1‖ = t := by
        rw [hz, norm_smul, Real.norm_of_nonneg ht.1.le, hw1, mul_one]
      set v : Fin (n + 1) → ℝ := Fin.cons 0 (fun i => z.1 i) with hv
      have hv0 : v 0 = 0 := rfl
      have hvn : euclideanNorm v = t := by
        have h := euclideanNorm_sq_eq v
        have e : Fin.tail v = fun i => z.1 i := Fin.tail_cons _ _
        rw [hv0, e] at h
        have h' : euclideanNorm v ^ 2 = t ^ 2 := by
          rw [h, ← hzn]
          change (0 : ℝ) ^ 2 + ‖z.1‖ ^ 2 = ‖z.1‖ ^ 2
          ring
        exact (sq_eq_sq₀ (euclideanNorm_nonneg _) ht.1.le).1 h'
      set y : halfBall n := ⟨⟨v, fun i hi => by
        obtain rfl : i = 0 := Fin.ext hi
        exact le_of_eq hv0.symm⟩, show euclideanNorm v < 1 by rw [hvn]; exact ht.2⟩ with hy
      have hyr : halfRadius y = t := hvn
      have hyne : y ≠ halfCenter n := fun h => by
        have := halfRadius_eq_zero.2 h
        rw [hyr] at this
        exact ht.1.ne' this
      have hyt : halfTail y = z := Subtype.ext rfl
      refine ⟨y, hyne, ?_, ?_⟩
      · exact (hcol c₁ hc₁.isOpenEmbedding.injective β₁.toFun hc₁0 s.disc₁ y a.1).2
          ⟨hv0, hyt ▸ hza⟩
      · obtain ⟨f0, ft⟩ := hflip y hyne hv0
        refine (hcol c₂ hc₂.isOpenEmbedding.injective β₂.toFun hc₂0 s.disc₂ (halfFlip y) b.1).2
          ⟨f0, ?_⟩
        have e : halfTail (halfFlip y) = z' := by
          refine Subtype.ext ?_
          rw [ft, hyr, hyt, hz, hz', smul_smul, div_mul_cancel₀ _ ht.1.ne']
        exact e ▸ hzb
    · rintro ⟨y, hyne, hya, hyb⟩
      obtain ⟨h0, hya'⟩ :=
        (hcol c₁ hc₁.isOpenEmbedding.injective β₁.toFun hc₁0 s.disc₁ y a.1).1 hya
      obtain ⟨f0, ft⟩ := hflip y hyne h0
      obtain ⟨-, hyb'⟩ :=
        (hcol c₂ hc₂.isOpenEmbedding.injective β₂.toFun hc₂0 s.disc₂ (halfFlip y) b.1).1 hyb
      have ht0 : 0 < halfRadius y := halfRadius_pos hyne
      have ht1 : halfRadius y < 1 := halfRadius_lt_one y
      set w : HandleSphere n := ⟨(halfRadius y)⁻¹ • (halfTail y).1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, hnorm y h0,
          Real.norm_of_nonneg (inv_nonneg.2 ht0.le), inv_mul_cancel₀ ht0.ne']⟩ with hw
      refine ⟨w, halfRadius y, halfTail y, halfTail (halfFlip y), ⟨ht0, ht1⟩, ?_, ?_, ?_, ?_⟩
      · change _ = halfRadius y • ((halfRadius y)⁻¹ • (halfTail y).1)
        rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      · rw [ft]
        change _ = (1 - halfRadius y) • ((halfRadius y)⁻¹ • (halfTail y).1)
        rw [smul_smul, div_eq_mul_inv]
      · exact hya'
      · exact hyb'
  have hb : ∀ x : P.space, ∃ w : W, (∀ a, s.old₁ a = x → w = o₁ (e₁ a)) ∧
      ∀ b, s.old₂ b = x → w = o₂ (e₂ b) := by
    intro x
    have hcx : x ∈ range s.old₁ ∪ range s.old₂ := by
      rw [s.covers]
      exact mem_univ x
    rcases hcx with ⟨a, ha⟩ | ⟨b, hb⟩
    · refine ⟨o₁ (e₁ a), fun a' ha' => ?_, fun b hb => ?_⟩
      · rw [s.old₁_isSmoothOpenEmbedding.isOpenEmbedding.injective (ha'.trans ha.symm)]
      · exact (hiff a b).1 (ha.trans hb.symm)
    · refine ⟨o₂ (e₂ b), fun a ha => ?_, fun b' hb' => ?_⟩
      · exact ((hiff a b).1 (ha.trans hb.symm)).symm
      · rw [s.old₂_isSmoothOpenEmbedding.isOpenEmbedding.injective (hb'.trans hb.symm)]
  choose β hβ₁ hβ₂ using hb
  have hβa : ∀ a, β (s.old₁ a) = o₁ (e₁ a) := fun a => hβ₁ _ a rfl
  have hβb : ∀ b, β (s.old₂ b) = o₂ (e₂ b) := fun b => hβ₂ _ b rfl
  have hPcov : ∀ x : P.space, x ∈ range s.old₁ ∨ x ∈ range s.old₂ := fun x => by
    have : x ∈ range s.old₁ ∪ range s.old₂ := by rw [s.covers]; exact mem_univ x
    exact this
  have hβinj : Injective β := by
    intro x y hxy
    rcases hPcov x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hPcov y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [hβa, hβa] at hxy
      have h := congrArg Subtype.val (ho₁.isOpenEmbedding.injective hxy)
      exact congrArg s.old₁ (Subtype.ext (hβ₁i h))
    · rw [hβa, hβb] at hxy
      exact (hiff a b).2 hxy
    · rw [hβb, hβa] at hxy
      exact ((hiff b a).2 hxy.symm).symm
    · rw [hβb, hβb] at hxy
      have h := congrArg Subtype.val (ho₂.isOpenEmbedding.injective hxy)
      exact congrArg s.old₂ (Subtype.ext (hβ₂i h))
  have he₁c : Continuous e₁ :=
    (β₁.isSmoothEmbedding.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _
  have he₂c : Continuous e₂ :=
    (β₂.isSmoothEmbedding.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _
  have hβcont : ∀ x, ContinuousAt β x := fun x => by
    rcases hPcov x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine (s.old₁_isSmoothOpenEmbedding.isOpenEmbedding.continuousAt_iff).1 ?_
      have e : β ∘ s.old₁ = o₁ ∘ e₁ := funext hβa
      rw [e]
      exact (ho₁.isOpenEmbedding.continuous.comp he₁c).continuousAt
    · refine (s.old₂_isSmoothOpenEmbedding.isOpenEmbedding.continuousAt_iff).1 ?_
      have e : β ∘ s.old₂ = o₂ ∘ e₂ := funext hβb
      rw [e]
      exact (ho₂.isOpenEmbedding.continuous.comp he₂c).continuousAt
  have hβc : Continuous β := continuous_iff_continuousAt.2 hβcont
  have himm : Manifold.IsImmersion (closedModel n) (manifoldModel (n + 1)) ∞ β := by
    have key : ∀ (N : OrientedHomotopySphere.{u} n)
        (V : CompactManifold.{u} (manifoldModel (n + 1)))
        (γ : BoundaryParametrization N.toCompactManifold V) (q : N.space) (p : V)
        (o : CompactManifold.puncture V p → W)
        (ho : IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) o)
        (old : puncture N q → P.space)
        (hold : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old)
        (hq : ∀ x, x ≠ q → γ.toFun x ≠ p)
        (hβo : ∀ a : puncture N q, β (old a) = o ⟨γ.toFun a.1, hq _ a.2⟩) (a : puncture N q),
        Manifold.IsImmersionAtOfComplement ℝ (closedModel n) (manifoldModel (n + 1)) ∞ β
          (old a) := by
      intro N V γ q p o ho old hold hq hβo a
      have : Nonempty (puncture N q) := ⟨a⟩
      have : Nonempty N.space := ⟨a.1⟩
      have : Nonempty V := ⟨γ.toFun a.1⟩
      have : Nonempty (CompactManifold.puncture V p) := ⟨⟨γ.toFun a.1, hq _ a.2⟩⟩
      obtain ⟨oi, hoi, hois⟩ := exists_smooth_inverse hold
      obtain ⟨op, hop, hops⟩ := exists_smooth_inverse ho
      classical
      set go : N.space → P.space := fun x => if h : x ∈ puncture N q then old ⟨x, h⟩ else old a
        with hgo
      set fo : V → W := fun v => if h : v ∈ CompactManifold.puncture V p then o ⟨v, h⟩
        else o ⟨γ.toFun a.1, hq _ a.2⟩ with hfo
      have hgov : ∀ x (h : x ∈ puncture N q), go x = old ⟨x, h⟩ := fun x h => dite_eq_left h
      have hfov : ∀ v (h : v ∈ CompactManifold.puncture V p), fo v = o ⟨v, h⟩ :=
        fun v h => dite_eq_left h
      have hgoimg : go '' (puncture N q : Set N.space) = range old := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, (hgov x hx).symm⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x.1, x.2, hgov x.1 x.2⟩
      have hfoimg : fo '' (CompactManifold.puncture V p : Set V) = range o := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, (hfov x hx).symm⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x.1, x.2, hfov x.1 x.2⟩
      obtain ⟨G, hGs, hGe⟩ := exists_partialDiffeomorph_of_inverse (I := closedModel n)
        (f := go) (S := (puncture N q : Set N.space)) (puncture N q).isOpen
        (fun x hx y hy h => by
          rw [hgov x hx, hgov y hy] at h
          exact congrArg Subtype.val (hold.isOpenEmbedding.injective h))
        (hgoimg ▸ hold.isOpenEmbedding.isOpen_range)
        (fun x hx => by
          refine ContMDiffAt.contMDiffWithinAt ?_
          refine (contMDiffAt_subtype_iff (U := puncture N q) (x := ⟨x, hx⟩)).1 ?_
          exact (hold.isLocalDiffeomorph.contMDiff _).congr_of_eventuallyEq
            (Eventually.of_forall fun y => hgov y.1 y.2))
        fun x hx => by
          refine ⟨fun y => (oi y).1, ?_, ?_⟩
          · rw [hgov x hx]
            exact contMDiff_subtype_val.contMDiffAt.comp _ (hois ⟨x, hx⟩)
          · rw [hgov x hx]
            filter_upwards [hold.isOpenEmbedding.isOpen_range.mem_nhds
              (mem_range_self (f := old) ⟨x, hx⟩)] with y hy
            obtain ⟨b, rfl⟩ := hy
            rw [hoi]
            exact ⟨b.2, hgov _ _⟩
      obtain ⟨F, hFs, hFe⟩ := exists_partialDiffeomorph_of_inverse (I := manifoldModel (n + 1))
        (f := fo) (S := (CompactManifold.puncture V p : Set V))
        (CompactManifold.puncture V p).isOpen
        (fun x hx y hy h => by
          rw [hfov x hx, hfov y hy] at h
          exact congrArg Subtype.val (ho.isOpenEmbedding.injective h))
        (hfoimg ▸ ho.isOpenEmbedding.isOpen_range)
        (fun x hx => by
          refine ContMDiffAt.contMDiffWithinAt ?_
          refine (contMDiffAt_subtype_iff (U := CompactManifold.puncture V p)
            (x := ⟨x, hx⟩)).1 ?_
          exact (ho.isLocalDiffeomorph.contMDiff _).congr_of_eventuallyEq
            (Eventually.of_forall fun y => hfov y.1 y.2))
        fun x hx => by
          refine ⟨fun y => (op y).1, ?_, ?_⟩
          · rw [hfov x hx]
            exact contMDiff_subtype_val.contMDiffAt.comp _ (hops ⟨x, hx⟩)
          · rw [hfov x hx]
            filter_upwards [ho.isOpenEmbedding.isOpen_range.mem_nhds
              (mem_range_self (f := o) ⟨x, hx⟩)] with y hy
            obtain ⟨b, rfl⟩ := hy
            rw [hop]
            exact ⟨b.2, hfov _ _⟩
      have hGv : ∀ x (h : x ∈ puncture N q), G x = old ⟨x, h⟩ := fun x h =>
        (hGe h).symm.trans (hgov x h)
      have hFv : ∀ v (h : v ∈ CompactManifold.puncture V p), F v = o ⟨v, h⟩ := fun v h =>
        (hFe h).symm.trans (hfov v h)
      have hGa : G a.1 = old a := hGv a.1 a.2
      have h₁ : a.1 ∈ G.source := by rw [hGs]; exact a.2
      have h₂ : γ.toFun a.1 ∈ F.source := by rw [hFs]; exact hq _ a.2
      have h₃ : ∀ᶠ x in 𝓝 a.1, β (G x) = F (γ.toFun x) := by
        filter_upwards [(puncture N q).isOpen.mem_nhds a.2] with x hx
        rw [hGv x hx, hFv _ (hq x hx)]
        exact hβo ⟨x, hx⟩
      have h₄ := isImmersionAt_of_conjugation γ.isSmoothEmbedding G F h₁ h₂ h₃
        (hGa ▸ hβcont (old a)) γ.isSmoothEmbedding.isImmersion
      exact hGa ▸ h₄
    refine Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_
    rcases hPcov x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact key M₁ V₁ β₁ _ _ o₁ ho₁ s.old₁ s.old₁_isSmoothOpenEmbedding
        (fun x hx h => hx (hβ₁i (h.trans hp₁))) hβa a
    · exact key M₂ V₂ β₂ _ _ o₂ ho₂ s.old₂ s.old₂_isSmoothOpenEmbedding
        (fun x hx h => hx (hβ₂i (h.trans hp₂))) hβb a
  have hemb : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞
      (β : P.space → W) :=
    ⟨himm, (hβc.isClosedEmbedding hβinj).isEmbedding⟩
  have hbdry : ∀ (V : CompactManifold.{u} (manifoldModel (n + 1))) (p : V)
      (o : CompactManifold.puncture V p → W)
      (ho : IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1)) o)
      (x : CompactManifold.puncture V p),
      o x ∈ (manifoldModel (n + 1)).boundary W ↔ x.1 ∈ (manifoldModel (n + 1)).boundary V := by
    intro V p o ho x
    have h := (ho.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp : (∞ : ℕ∞ω) ≠ 0)
    exact h.symm
  have hrange : range β = (manifoldModel (n + 1)).boundary W := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨x, rfl⟩
      rcases hPcov x with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rw [hβa, hbdry V₁ _ o₁ ho₁]
        change β₁.toFun a.1 ∈ _
        rw [← β₁.range_eq]
        exact mem_range_self _
      · rw [hβb, hbdry V₂ _ o₂ ho₂]
        change β₂.toFun a.1 ∈ _
        rw [← β₂.range_eq]
        exact mem_range_self _
    have hwc : w ∈ range o₁ ∪ range o₂ := by rw [hcov]; exact mem_univ w
    rcases hwc with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hbdry V₁ _ o₁ ho₁, ← β₁.range_eq] at hw
      obtain ⟨y, hy⟩ := hw
      have hy' : y ∈ puncture M₁ (s.disc₁ (ballCenter n)) := fun h =>
        x.2 (hy.symm.trans ((congrArg β₁.toFun h).trans hp₁.symm))
      refine ⟨s.old₁ ⟨y, hy'⟩, (hβa _).trans (congrArg o₁ (Subtype.ext hy))⟩
    · rw [hbdry V₂ _ o₂ ho₂, ← β₂.range_eq] at hw
      obtain ⟨y, hy⟩ := hw
      have hy' : y ∈ puncture M₂ (s.disc₂ (ballCenter n)) := fun h =>
        x.2 (hy.symm.trans ((congrArg β₂.toFun h).trans hp₂.symm))
      refine ⟨s.old₂ ⟨y, hy'⟩, (hβb _).trans (congrArg o₂ (Subtype.ext hy))⟩
  exact ⟨{
    sphere := P
    sum := s
    collar₁ := c₁
    collar₂ := c₂
    collar₁_isSmoothOpenEmbedding := hc₁
    collar₂_isSmoothOpenEmbedding := hc₂
    collar₁_zero := hc₁0
    collar₂_zero := hc₂0
    total := W
    side₁ := o₁
    side₂ := o₂
    side₁_isSmoothOpenEmbedding := ho₁
    side₂_isSmoothOpenEmbedding := ho₂
    covers := hcov
    side_eq_side := hoo
    boundary := ⟨β, hemb, hrange⟩
    end₁ := e₁
    end₂ := e₂
    end₁_val := fun _ => rfl
    end₂_val := fun _ => rfl
    boundary_old₁ := hβa
    boundary_old₂ := hβb }⟩

end Novikov.HomotopySphere
