module

public import Novikov.SmoothCobordism.HandleSlide.Hands
public import Novikov.SmoothCobordism.Slide.NormalOrientation
public import Novikov.SmoothCobordism.Level.Sphere
public import Novikov.SmoothCobordism.Flow
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Slide Whitney Level

universe u

theorem continuousSMul_model (a b : ℕ) : ContinuousSMul ℝ (Model a b) :=
  have : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :=
    Prod.continuousSMul
  Prod.continuousSMul

attribute [local instance] continuousSMul_model

theorem contMDiff_codRestrict_sphere_of_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {d e : ℕ} {T : Set M}
    (hT : IsOpen T)
    (g : M → HandleSphere (d + 1) × EuclideanSpace ℝ (Fin e))
    (h₁ : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞
      (fun y => ((g y).1 : EuclideanSpace ℝ (Fin (d + 1)))) T)
    (h₂ : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin e)) ∞ (fun y => (g y).2) T) :
    ContMDiffOn I ((𝓡 d).prod (𝓡 e)) ∞ g T := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  set U : Opens M := ⟨T, hT⟩ with hU
  have h₃ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞
      (fun z : U => ((g z.1).1 : EuclideanSpace ℝ (Fin (d + 1)))) := fun z =>
    (contMDiffAt_subtype_iff (U := U)).2 (h₁.contMDiffAt (hT.mem_nhds z.2))
  have h₄ : ContMDiff I (𝓡 d) ∞ (fun z : U => (g z.1).1) :=
    h₃.codRestrict_sphere (n := d) fun z => (g z.1).1.2
  have h₅ : ContMDiffAt I (𝓡 d) ∞ (fun z => (g z).1) y :=
    (contMDiffAt_subtype_iff (U := U) (x := ⟨y, hy⟩)).1 (h₄ ⟨y, hy⟩)
  exact h₅.prodMk (h₂.contMDiffAt (hT.mem_nhds hy))

theorem exists_levelDiffeomorph {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}
    {f g : c.MorseFunction} {C : Set c.total} (hC : IsClosed C) (heq : EqOn g f Cᶜ) {a : ℝ}
    (L : f.Level a) (L' : g.Level a) [Nonempty L.manifold] [Nonempty L'.manifold] :
    ∃ τ : PartialDiffeomorph (manifoldModel (k + 1)) (manifoldModel (k + 1)) L.manifold
        L'.manifold ∞,
      τ.source = {y | L.incl y ∉ C} ∧ ∀ y ∈ τ.source, L'.incl (τ y) = L.incl y := by
  set J := manifoldModel (k + 1) with hJ
  have hic : Continuous L.incl := L.isSmoothEmbedding.isEmbedding.continuous
  have hic' : Continuous L'.incl := L'.isSmoothEmbedding.isEmbedding.continuous
  have hinj : Injective L.incl := L.isSmoothEmbedding.isEmbedding.injective
  have hinj' : Injective L'.incl := L'.isSmoothEmbedding.isEmbedding.injective
  have hLv : ∀ y, f (L.incl y) = a := fun y => by
    have h : L.incl y ∈ range L.incl := mem_range_self y
    rwa [L.range_eq] at h
  have hLv' : ∀ y, g (L'.incl y) = a := fun y => by
    have h : L'.incl y ∈ range L'.incl := mem_range_self y
    rwa [L'.range_eq] at h
  have hup : ∀ y, L.incl y ∉ C → L'.incl (invFun L'.incl (L.incl y)) = L.incl y := by
    intro y hy
    refine invFun_eq (f := L'.incl) (b := L.incl y) ?_
    change L.incl y ∈ range L'.incl
    rw [L'.range_eq]
    exact (heq hy).trans (hLv y)
  have hdown : ∀ y, L'.incl y ∉ C → L.incl (invFun L.incl (L'.incl y)) = L'.incl y := by
    intro y hy
    refine invFun_eq (f := L.incl) (b := L'.incl y) ?_
    change L'.incl y ∈ range L.incl
    rw [L.range_eq]
    exact (heq hy).symm.trans (hLv' y)
  refine ⟨{ toFun := fun y => invFun L'.incl (L.incl y)
            invFun := fun y => invFun L.incl (L'.incl y)
            source := {y | L.incl y ∉ C}
            target := {y | L'.incl y ∉ C}
            map_source' := fun y hy => by
              change L'.incl (invFun L'.incl (L.incl y)) ∉ C
              rwa [hup y hy]
            map_target' := fun y hy => by
              change L.incl (invFun L.incl (L'.incl y)) ∉ C
              rwa [hdown y hy]
            left_inv' := fun y hy => hinj (by
              have h := hup y hy
              have h' := hdown (invFun L'.incl (L.incl y)) (by rwa [h])
              rw [h', h])
            right_inv' := fun y hy => hinj' (by
              have h := hdown y hy
              have h' := hup (invFun L.incl (L'.incl y)) (by rwa [h])
              rw [h', h])
            open_source := hC.isOpen_compl.preimage hic
            open_target := hC.isOpen_compl.preimage hic'
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, rfl, fun y hy => hup y hy⟩
  · intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    set U : Opens L.manifold := ⟨{y | L.incl y ∉ C}, hC.isOpen_compl.preimage hic⟩ with hU
    have h₁ : ContMDiff J J ∞ (fun z : U => invFun L'.incl (L.incl z.1)) := by
      refine UnitField.contMDiff_of_comp_isSmoothEmbedding L'.isSmoothEmbedding ?_
      rw [show (L'.incl ∘ fun z : U => invFun L'.incl (L.incl z.1)) =
          fun z : U => L.incl z.1 from funext fun z => hup z.1 z.2]
      exact L.isSmoothEmbedding.isImmersion.contMDiff.comp contMDiff_subtype_val
    exact (contMDiffAt_subtype_iff (U := U) (x := ⟨y, hy⟩)).1 (h₁ ⟨y, hy⟩)
  · intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    set U : Opens L'.manifold := ⟨{y | L'.incl y ∉ C}, hC.isOpen_compl.preimage hic'⟩ with hU
    have h₁ : ContMDiff J J ∞ (fun z : U => invFun L.incl (L'.incl z.1)) := by
      refine UnitField.contMDiff_of_comp_isSmoothEmbedding L.isSmoothEmbedding ?_
      rw [show (L.incl ∘ fun z : U => invFun L.incl (L'.incl z.1)) =
          fun z : U => L'.incl z.1 from funext fun z => hdown z.1 z.2]
      exact L'.isSmoothEmbedding.isImmersion.contMDiff.comp contMDiff_subtype_val
    exact (contMDiffAt_subtype_iff (U := U) (x := ⟨y, hy⟩)).1 (h₁ ⟨y, hy⟩)

variable {n : ℕ} {V V' : CompactManifold.{u} (manifoldModel (n + 1 + 1))}
  {B : CompactManifold.{u} (closedModel (n + 1))} {c : RelativeCobordism V V' B}
  {f : c.MorseFunction} {ξ : f.GradientLikeField} {a : ℝ} {p m : ℕ} (S : Setup ξ a p m)

theorem Setup.exists_tube (L : S.morse.Level a) [Nonempty L.manifold] {d e : ℕ}
    (T : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin e) → Model p m)
    (Ti : Model p m → EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin e))
    (R : Set (Model p m)) (hR : IsOpen R)
    (hT : ∀ q : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin e), ‖q.1‖ = 1 →
      ContDiffAt ℝ ∞ T q)
    (hTi : ∀ u ∈ R, ContDiffAt ℝ ∞ Ti u)
    (hspec : ∀ (w : EuclideanSpace ℝ (Fin (d + 1))), ‖w‖ = 1 → ∀ z,
      T (w, z) ∈ R ∧ value (T (w, z)) = 0 ∧ Ti (T (w, z)) = (w, z))
    (hinv : ∀ u ∈ R, value u = 0 → ‖(Ti u).1‖ = 1 ∧ T (Ti u) = u)
    (hsrc : ∀ u ∈ R, u ∈ S.box.chart.source) (w₀ : HandleSphere (d + 1)) :
    ∃ H : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin e) → L.manifold,
      IsSmoothOpenEmbedding ((𝓡 d).prod (𝓡 e)) (manifoldModel (n + 1 + 1)) H ∧
      ∀ w, L.incl (H w) = S.box.chart (T ((w.1 : EuclideanSpace ℝ (Fin (d + 1))), w.2)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set I := cobordismModel (n + 1 + 1) with hI
  have hnorm : ∀ w : HandleSphere (d + 1), ‖(w : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
    fun w => mem_sphere_zero_iff_norm.1 w.2
  have hlevel : ∀ y, S.morse y = a → L.incl (invFun L.incl y) = y := by
    intro y hy
    refine invFun_eq ?_
    change y ∈ range L.incl
    rw [L.range_eq]
    exact hy
  have hinj : Injective L.incl := L.isSmoothEmbedding.isEmbedding.injective
  set G : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin e) → c.total :=
    fun w => S.box.chart (T ((w.1 : EuclideanSpace ℝ (Fin (d + 1))), w.2)) with hG
  have hmem : ∀ w : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin e),
      T ((w.1 : EuclideanSpace ℝ (Fin (d + 1))), w.2) ∈ S.box.chart.source := fun w =>
    hsrc _ (hspec _ (hnorm w.1) _).1
  have hGa : ∀ w, S.morse (G w) = a := by
    intro w
    change S.newValue (S.box.chart _) = a
    rw [S.newValue_apply (hmem w), (hspec _ (hnorm w.1) _).2.1, mul_zero, add_zero]
  set H : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin e) → L.manifold :=
    fun w => invFun L.incl (G w) with hH
  have hHi : ∀ w, L.incl (H w) = G w := fun w => hlevel _ (hGa w)
  have hGs : ContMDiff ((𝓡 d).prod (𝓡 e)) I ∞ G := by
    intro w
    have h₁ : ContMDiff ((𝓡 d).prod (𝓡 e))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin e)) ∞
        fun q : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin e) =>
          ((q.1 : EuclideanSpace ℝ (Fin (d + 1))), q.2) :=
      (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd
    have h₃ := ContDiffAt.comp_contMDiffAt (g := T)
      (f := fun q : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin e) =>
        ((q.1 : EuclideanSpace ℝ (Fin (d + 1))), q.2)) (x := w)
      (hT ((w.1 : EuclideanSpace ℝ (Fin (d + 1))), w.2) (hnorm w.1)) (h₁ w)
    exact ((S.isLocalDiffeomorphAt (hmem w)).contMDiffAt).comp w h₃
  have hHs : ContMDiff ((𝓡 d).prod (𝓡 e)) (manifoldModel (n + 1 + 1)) ∞ H := by
    refine UnitField.contMDiff_of_comp_isSmoothEmbedding L.isSmoothEmbedding ?_
    rw [show L.incl ∘ H = G from funext hHi]
    exact hGs
  set Ω : Set L.manifold := {y | L.incl y ∈ S.box.chart.target ∧
    S.box.chart.symm (L.incl y) ∈ R} with hΩ
  have hic : ContMDiff (manifoldModel (n + 1 + 1)) I ∞ L.incl :=
    L.isSmoothEmbedding.isImmersion.contMDiff
  have hΩo : IsOpen Ω :=
    (S.box.chart.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
      S.box.chart.open_target hR).preimage hic.continuous
  set q : L.manifold → EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin e) :=
    fun y => Ti (S.box.chart.symm (L.incl y)) with hq
  have hqs : ContMDiffOn (manifoldModel (n + 1 + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin e)) ∞ q Ω := by
    intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h₁ : ContMDiffAt I 𝓘(ℝ, Model p m) ∞ S.box.chart.symm (L.incl y) :=
      S.box.chart.contMDiffOn_invFun.contMDiffAt (S.box.chart.open_target.mem_nhds hy.1)
    exact ContDiffAt.comp_contMDiffAt (g := Ti)
      (f := fun z => S.box.chart.symm (L.incl z)) (x := y) (hTi _ hy.2)
      (h₁.comp y hic.contMDiffAt)
  have hΩv : ∀ y ∈ Ω, value (S.box.chart.symm (L.incl y)) = 0 := by
    intro y hy
    have hya : S.morse (L.incl y) = a := by
      have h : L.incl y ∈ range L.incl := mem_range_self y
      rwa [L.range_eq] at h
    change S.newValue (L.incl y) = a at hya
    rw [S.newValue_of_mem hy.1] at hya
    have h : S.box.scale * value (S.box.chart.symm (L.incl y)) = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_left S.box.scale_pos.ne'
  classical
  set sph : EuclideanSpace ℝ (Fin (d + 1)) → HandleSphere (d + 1) :=
    fun v => if h : v ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 then ⟨v, h⟩ else w₀
    with hsph
  have hsphv : ∀ v, ‖v‖ = 1 → ((sph v : HandleSphere (d + 1)) :
      EuclideanSpace ℝ (Fin (d + 1))) = v := by
    intro v hv
    simp only [hsph, dite_eq_left (mem_sphere_zero_iff_norm.2 hv)]
  set Hi : L.manifold → HandleSphere (d + 1) × EuclideanSpace ℝ (Fin e) :=
    fun y => (sph (q y).1, (q y).2) with hHid
  have hHis : ContMDiffOn (manifoldModel (n + 1 + 1)) ((𝓡 d).prod (𝓡 e)) ∞ Hi Ω := by
    refine contMDiff_codRestrict_sphere_of_open hΩo Hi ?_ ?_
    · have h₁ : ContMDiffOn (manifoldModel (n + 1 + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ (fun y => (q y).1) Ω :=
        contDiff_fst.contMDiff.comp_contMDiffOn hqs
      refine h₁.congr fun y hy => ?_
      exact hsphv _ (hinv _ hy.2 (hΩv y hy)).1
    · have h₂ : ContMDiffOn (manifoldModel (n + 1 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin e)) ∞
          (fun y => (q y).2) Ω := contDiff_snd.contMDiff.comp_contMDiffOn hqs
      exact h₂
  have hleft : ∀ w, Hi (H w) = w := by
    intro w
    have h₁ : q (H w) = ((w.1 : EuclideanSpace ℝ (Fin (d + 1))), w.2) := by
      change Ti (S.box.chart.symm (L.incl (H w))) = _
      rw [hHi, hG, S.symm_apply (hmem w)]
      exact (hspec _ (hnorm w.1) _).2.2
    change (sph (q (H w)).1, (q (H w)).2) = w
    rw [h₁]
    refine Prod.ext (Subtype.ext ?_) rfl
    exact hsphv _ (hnorm w.1)
  have hmaps : ∀ w, H w ∈ Ω := by
    intro w
    refine ⟨by rw [hHi]; exact S.map_mem (hmem w), ?_⟩
    rw [hHi, hG, S.symm_apply (hmem w)]
    exact (hspec _ (hnorm w.1) _).1
  have hright : ∀ y ∈ Ω, H (Hi y) = y := by
    intro y hy
    obtain ⟨h₁, h₂⟩ := hinv _ hy.2 (hΩv y hy)
    apply hinj
    rw [hHi]
    change S.box.chart (T ((sph (q y).1 : EuclideanSpace ℝ (Fin (d + 1))), (q y).2)) = L.incl y
    rw [hsphv _ h₁]
    change S.box.chart (T (Ti (S.box.chart.symm (L.incl y)))) = L.incl y
    rw [h₂, S.apply_symm hy.1]
  set P : PartialDiffeomorph ((𝓡 d).prod (𝓡 e)) (manifoldModel (n + 1 + 1))
      (HandleSphere (d + 1) × EuclideanSpace ℝ (Fin e)) L.manifold ∞ :=
    { toFun := H
      invFun := Hi
      source := univ
      target := Ω
      map_source' := fun w _ => hmaps w
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun w _ => hleft w
      right_inv' := hright
      open_source := isOpen_univ
      open_target := hΩo
      contMDiffOn_toFun := hHs.contMDiffOn
      contMDiffOn_invFun := hHis } with hP
  refine ⟨H, ⟨?_, fun w => P.isLocalDiffeomorphAt _ _ _ (mem_univ w)⟩, hHi⟩
  exact (openPartialHomeomorph P).isOpenEmbedding rfl

theorem intersectionSign_eq_one_or {d p m : ℕ} {M₁ M₂ N : Type*} [TopologicalSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin p)) M₁] [IsManifold (𝓡 p) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M₂] [IsManifold (𝓡 m) ∞ M₂]
    [TopologicalSpace N] [ChartedSpace (ManifoldHalfSpace d) N]
    [IsManifold (manifoldModel d) ∞ N] {i : M₁ → N} {j : M₂ → N}
    (e : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (Fin d → ℝ))
    (o : ManifoldOrientation (EuclideanSpace ℝ (Fin p)) M₁)
    (ν : NormalOrientation (EuclideanSpace ℝ (Fin m)) (manifoldModel d) j) {x : M₁} {y : M₂}
    (h : Surjective (crossingDerivative (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin m))
      (manifoldModel d) i j x y)) :
    intersectionSign e o ν i x y = 1 ∨ intersectionSign e o ν i x y = -1 := by
  set D : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin d → ℝ) :=
    (crossingDerivative (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin m))
      (manifoldModel d) i j x y :
      EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin d → ℝ)) with hD
  set T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    D ∘ₗ (e.symm : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) with hT
  have hsurj : Surjective T := by
    have h' : Surjective D := h
    exact h'.comp e.symm.surjective
  have hdet : LinearMap.det T ≠ 0 :=
    (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective T
      ⟨(LinearMap.injective_iff_surjective).2 hsurj, hsurj⟩)).ne_zero
  have hsg : (SignType.sign (LinearMap.det T) : ℤ) = 1 ∨
      (SignType.sign (LinearMap.det T) : ℤ) = -1 := by
    rcases lt_or_gt_of_ne hdet with h | h
    · exact Or.inr (by rw [sign_neg h]; rfl)
    · exact Or.inl (by rw [sign_pos h]; rfl)
  have key : ∀ (a b : ℤˣ) (t : ℤ), t = 1 ∨ t = -1 →
      (a : ℤ) * (b : ℤ) * t = 1 ∨ (a : ℤ) * (b : ℤ) * t = -1 := by
    intro a b t ht
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;>
      rcases ht with rfl | rfl <;> decide
  exact key (o.sign x) (ν.sign y) _ hsg

theorem Setup.mfderiv_incl_sphere (L : S.morse.Level a) {j : ℕ}
    {sph : HandleSphere (j + 1) → L.manifold}
    {e : EuclideanSpace ℝ (Fin (j + 1)) → Model p m}
    (hsph : ∀ w : HandleSphere (j + 1), L.incl (sph w) = S.box.chart (e w))
    (w : HandleSphere (j + 1)) (hm : e w ∈ S.box.chart.source)
    (he : DifferentiableAt ℝ e (w : EuclideanSpace ℝ (Fin (j + 1))))
    (hs : MDifferentiableAt (𝓡 j) (manifoldModel (n + 1 + 1)) sph w)
    (v : EuclideanSpace ℝ (Fin j)) :
    (show cobordismSpace (n + 1 + 1) from
      mfderiv (manifoldModel (n + 1 + 1)) (cobordismModel (n + 1 + 1)) L.incl (sph w)
        (mfderiv (𝓡 j) (manifoldModel (n + 1 + 1)) sph w v)) =
      S.derivative (e w) (fderiv ℝ e (w : EuclideanSpace ℝ (Fin (j + 1)))
        (show EuclideanSpace ℝ (Fin (j + 1)) from
          mfderiv (𝓡 j) 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + 1)))
            (Subtype.val : HandleSphere (j + 1) → EuclideanSpace ℝ (Fin (j + 1))) w v)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (j + 1))) = j + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set c₀ : HandleSphere (j + 1) → EuclideanSpace ℝ (Fin (j + 1)) := Subtype.val with hc₀
  have hc : MDifferentiableAt (𝓡 j) 𝓘(ℝ, EuclideanSpace ℝ (Fin (j + 1))) c₀ w :=
    (contMDiff_coe_sphere (m := ∞) (n := j)).mdifferentiableAt (by simp)
  have hincl : MDifferentiableAt (manifoldModel (n + 1 + 1)) (cobordismModel (n + 1 + 1)) L.incl
      (sph w) := (L.isSmoothEmbedding.isImmersion.contMDiff (sph w)).mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp w hincl hs
  have h₂ : L.incl ∘ sph = S.box.chart ∘ (e ∘ c₀) := funext hsph
  have h₃ : MDifferentiableAt (𝓡 j) 𝓘(ℝ, Model p m) (e ∘ c₀) w :=
    he.mdifferentiableAt.comp w hc
  have h₄ := mfderiv_comp w (g := S.box.chart) (f := e ∘ c₀) (I' := 𝓘(ℝ, Model p m))
    (S.mdifferentiableAt_chart hm) h₃
  have h₅ := mfderiv_comp w (g := e) (f := c₀) he.mdifferentiableAt hc
  rw [h₂] at h₁
  have h₆ := DFunLike.congr_fun (h₁.symm.trans h₄) v
  refine h₆.trans ?_
  change S.derivative (e w) (mfderiv (𝓡 j) 𝓘(ℝ, Model p m) (e ∘ c₀) w v) = _
  rw [h₅, mfderiv_eq_fderiv]
  rfl

theorem Setup.isTransverse_spheres (L : S.morse.Level a)
    (S₁ : HandleSphere (p + 1) → L.manifold) (S₂ : HandleSphere (m + 1) → L.manifold)
    (hS₁i : ∀ w : HandleSphere (p + 1),
      L.incl (S₁ w) = S.box.chart (leftMap ((w : EuclideanSpace ℝ (Fin (p + 1))), 0)))
    (hS₂i : ∀ w : HandleSphere (m + 1),
      L.incl (S₂ w) = S.box.chart (rightMap (0, (w : EuclideanSpace ℝ (Fin (m + 1))))))
    (hS₁s : ContMDiff (𝓡 p) (manifoldModel (n + 1 + 1)) ∞ S₁)
    (hS₂s : ContMDiff (𝓡 m) (manifoldModel (n + 1 + 1)) ∞ S₂) :
    IsTransverse (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin m))
      (manifoldModel (n + 1 + 1)) S₁ S₂ := by
  intro w z hwz
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hu : ‖(w : EuclideanSpace ℝ (Fin (p + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  have hv : ‖(z : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
  have hbe : leftMap ((w : EuclideanSpace ℝ (Fin (p + 1))), (0 : EuclideanSpace ℝ (Fin m))) =
      rightMap ((0 : EuclideanSpace ℝ (Fin p)), (z : EuclideanSpace ℝ (Fin (m + 1)))) := by
    refine (openPartialHomeomorph S.box.chart).injOn
      (S.value_leftSphere hu).2.1 (S.value_rightSphere hv).2.1 ?_
    change S.box.chart _ = S.box.chart _
    rw [← hS₁i, ← hS₂i, hwz]
  obtain ⟨hw1, hz1⟩ := (leftTube_eq_rightTube_iff hu hv).1 hbe
  set u₀ : EuclideanSpace ℝ (Fin (p + 1)) := (w : EuclideanSpace ℝ (Fin (p + 1))) with hu₀
  set v₀ : EuclideanSpace ℝ (Fin (m + 1)) := (z : EuclideanSpace ℝ (Fin (m + 1))) with hv₀
  set e₁ : EuclideanSpace ℝ (Fin (p + 1)) → Model p m := fun v => leftMap (v, 0) with he₁
  set e₂ : EuclideanSpace ℝ (Fin (m + 1)) → Model p m := fun v => rightMap (0, v) with he₂
  have h75 : |u₀ 0| < 7 / 5 := by
    rw [hw1, cons_zero]
    norm_num
  have h75' : |v₀ 0| < 7 / 5 := by
    rw [hz1, cons_zero]
    norm_num
  have hpair₁ : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (p + 1)) =>
      (v, (0 : EuclideanSpace ℝ (Fin m)))) (ContinuousLinearMap.inl ℝ _ _) u₀ :=
    (hasFDerivAt_id u₀).prodMk (hasFDerivAt_const _ _)
  have hpair₂ : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (m + 1)) =>
      ((0 : EuclideanSpace ℝ (Fin p)), v)) (ContinuousLinearMap.inr ℝ _ _) v₀ :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id v₀)
  have h₁d : HasFDerivAt e₁ ((fderiv ℝ leftMap (u₀, (0 : EuclideanSpace ℝ (Fin m)))).comp
      (ContinuousLinearMap.inl ℝ _ _)) u₀ := by
    have hg : HasFDerivAt (leftMap (a := p) (b := m))
        (fderiv ℝ leftMap (u₀, (0 : EuclideanSpace ℝ (Fin m)))) (u₀, 0) :=
      ((contDiffAt_leftMap (p := (u₀, 0)) h75).differentiableAt (by simp)).hasFDerivAt
    exact HasFDerivAt.comp u₀ (g := leftMap) (f := fun v => (v, (0 : EuclideanSpace ℝ (Fin m))))
      hg hpair₁
  have h₂d : HasFDerivAt e₂ ((fderiv ℝ rightMap ((0 : EuclideanSpace ℝ (Fin p)), v₀)).comp
      (ContinuousLinearMap.inr ℝ _ _)) v₀ := by
    have hg : HasFDerivAt (rightMap (a := p) (b := m))
        (fderiv ℝ rightMap ((0 : EuclideanSpace ℝ (Fin p)), v₀)) (0, v₀) :=
      ((contDiffAt_rightMap (p := (0, v₀)) h75').differentiableAt (by simp)).hasFDerivAt
    exact HasFDerivAt.comp v₀ (g := rightMap) (f := fun v => ((0 : EuclideanSpace ℝ (Fin p)), v))
      hg hpair₂
  have he₁v : ∀ v, (fderiv ℝ e₁ u₀ v).2 = (tail v, 0) := by
    intro v
    rw [h₁d.fderiv]
    change (fderiv ℝ leftMap (u₀, 0) (v, 0)).2 = _
    rw [fderiv_leftMap_apply h75]
  have he₂v : ∀ v, (fderiv ℝ e₂ v₀ v).2 = (0, tail v) := by
    intro v
    rw [h₂d.fderiv]
    change (fderiv ℝ rightMap (0, v₀) (0, v)).2 = _
    rw [fderiv_rightMap_apply h75']
  have hm₀ : e₁ u₀ ∈ S.box.chart.source := (S.value_leftSphere hu).2.1
  have hm₁ : e₂ v₀ ∈ S.box.chart.source := (S.value_rightSphere hv).2.1
  have hS₁d : MDifferentiableAt (𝓡 p) (manifoldModel (n + 1 + 1)) S₁ w :=
    (hS₁s w).mdifferentiableAt (by simp)
  have hS₂d : MDifferentiableAt (𝓡 m) (manifoldModel (n + 1 + 1)) S₂ z :=
    (hS₂s z).mdifferentiableAt (by simp)
  have hchain₁ := fun v => S.mfderiv_incl_sphere L (e := e₁) hS₁i w hm₀ h₁d.differentiableAt
    hS₁d v
  have hchain₂ := fun v => S.mfderiv_incl_sphere L (e := e₂) hS₂i z hm₁ h₂d.differentiableAt
    hS₂d v
  set D := crossingDerivative (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin m))
    (manifoldModel (n + 1 + 1)) S₁ S₂ w z with hD
  have hDi : Injective D := by
    refine (injective_iff_map_eq_zero _).2 fun vw h0 => ?_
    obtain ⟨v, v'⟩ := vw
    set X : Fin (n + 1 + 1) → ℝ := mfderiv (𝓡 p) (manifoldModel (n + 1 + 1)) S₁ w v with hX
    set Y : Fin (n + 1 + 1) → ℝ := mfderiv (𝓡 m) (manifoldModel (n + 1 + 1)) S₂ z v' with hY
    have hsum : X + Y = 0 := h0
    set A : (Fin (n + 1 + 1) → ℝ) →L[ℝ] cobordismSpace (n + 1 + 1) :=
      mfderiv (manifoldModel (n + 1 + 1)) (cobordismModel (n + 1 + 1)) L.incl (S₁ w) with hA
    have c₁ : A X = S.derivative (e₁ u₀) (fderiv ℝ e₁ u₀ (show EuclideanSpace ℝ (Fin (p + 1))
        from mfderiv (𝓡 p) 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)))
          (Subtype.val : HandleSphere (p + 1) → EuclideanSpace ℝ (Fin (p + 1))) w v)) :=
      hchain₁ v
    have hA₂ : (show (Fin (n + 1 + 1) → ℝ) →L[ℝ] cobordismSpace (n + 1 + 1) from
        mfderiv (manifoldModel (n + 1 + 1)) (cobordismModel (n + 1 + 1)) L.incl (S₂ z)) = A := by
      rw [hA, hwz]
    have c₂ : A Y = S.derivative (e₂ v₀) (fderiv ℝ e₂ v₀ (show EuclideanSpace ℝ (Fin (m + 1))
        from mfderiv (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
          (Subtype.val : HandleSphere (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) z v')) := by
      rw [← hA₂]
      exact hchain₂ v'
    set α : EuclideanSpace ℝ (Fin (p + 1)) := mfderiv (𝓡 p)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)))
      (Subtype.val : HandleSphere (p + 1) → EuclideanSpace ℝ (Fin (p + 1))) w v with hα
    set β : EuclideanSpace ℝ (Fin (m + 1)) := mfderiv (𝓡 m)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
      (Subtype.val : HandleSphere (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) z v' with hβ
    have h₂ : S.derivative (e₁ u₀) (fderiv ℝ e₁ u₀ α + fderiv ℝ e₂ v₀ β) =
        S.derivative (e₁ u₀) 0 := by
      have hbe' : e₁ u₀ = e₂ v₀ := hbe
      rw [map_add, map_zero]
      conv_lhs => arg 2; rw [hbe']
      rw [← c₁, ← c₂, ← map_add, hsum, map_zero]
    have h₃ := congrArg Prod.snd ((S.bijective_derivative hm₀).injective h₂)
    change (fderiv ℝ e₁ u₀ α).2 + (fderiv ℝ e₂ v₀ β).2 = 0 at h₃
    rw [he₁v, he₂v] at h₃
    have hαt : tail α = 0 := by
      have h := congrArg Prod.fst h₃
      change tail α + 0 = 0 at h
      rwa [add_zero] at h
    have hβt : tail β = 0 := by
      have h := congrArg Prod.snd h₃
      change 0 + tail β = 0 at h
      rwa [zero_add] at h
    have hperp : ∀ {j : ℕ} (e t : EuclideanSpace ℝ (Fin (j + 1))) (r : ℝ), r ≠ 0 →
        e = cons r 0 → t ∈ (ℝ ∙ e)ᗮ → tail t = 0 → t = 0 := by
      intro j e t r hr he ht htl
      have h := Submodule.mem_orthogonal_singleton_iff_inner_right.1 ht
      have ht0 : t = cons (t 0) 0 := by
        conv_lhs => rw [← cons_tail t, htl]
      rw [he, ht0] at h
      have hin : inner ℝ (cons r (0 : EuclideanSpace ℝ (Fin j))) (cons (t 0) 0) = r * t 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_succ]
        simp [cons, mul_comm]
      rw [hin] at h
      have h0 := (mul_eq_zero.1 h).resolve_left hr
      rw [ht0, h0]
      ext i
      exact Fin.cases rfl (fun _ => rfl) i
    have hαm : α ∈ (ℝ ∙ u₀)ᗮ := by
      have h := range_mvfderiv_subtypeVal (n := p) (E := EuclideanSpace ℝ (Fin (p + 1))) w
      exact (SetLike.ext_iff.1 h _).1 ⟨v, rfl⟩
    have hβm : β ∈ (ℝ ∙ v₀)ᗮ := by
      have h := range_mvfderiv_subtypeVal (n := m) (E := EuclideanSpace ℝ (Fin (m + 1))) z
      exact (SetLike.ext_iff.1 h _).1 ⟨v', rfl⟩
    have hα0 := hperp u₀ α 1 one_ne_zero hw1 hαm hαt
    have hβ0 := hperp v₀ β (-1) (by norm_num) hz1 hβm hβt
    have hv1 : v = 0 := injective_mvfderiv_subtypeVal_sphere (n := p)
      (E := EuclideanSpace ℝ (Fin (p + 1))) w (hα0.trans (map_zero _).symm)
    have hv2 : v' = 0 := injective_mvfderiv_subtypeVal_sphere (n := m)
      (E := EuclideanSpace ℝ (Fin (m + 1))) z (hβ0.trans (map_zero _).symm)
    exact Prod.ext hv1 hv2
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) =
      finrank ℝ (Fin (n + 1 + 1) → ℝ) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_fin_fun]
    exact S.dim
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr
    (f := (D : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) →ₗ[ℝ]
      (Fin (n + 1 + 1) → ℝ)))).1 hDi

theorem exists_birth_local {k p m : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} (hk : 1 ≤ k)
    (hpm : p + m = k + 1) (f : c.MorseFunction) (ξ : f.GradientLikeField) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hreg : ∀ r ∈ f.criticalPoints, f r ≠ a) (x₀ : c.total)
    (hx₀ : f x₀ = a) (hint : (cobordismModel (k + 1)).IsInteriorPoint x₀) (Z : Set c.total)
    (hZ : IsClosed Z) (hx₀Z : x₀ ∉ Z)
    (hhand : ∀ y, f y = a → ∀ r ∈ f.criticalPoints,
      y ∈ ξ.leftHandSet r ∨ y ∈ ξ.rightHandSet r → y ∈ Z) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField) (P Q : c.total) (C : Set c.total),
      IsClosed C ∧ (∀ y ∈ C, (cobordismModel (k + 1)).IsInteriorPoint y) ∧ P ∈ C ∧ Q ∈ C ∧
      EqOn g f Cᶜ ∧ (∀ y ∉ C, η.toFun y = ξ.toFun y) ∧
      g.criticalPoints = f.criticalPoints ∪ {P, Q} ∧ P ∉ f.criticalPoints ∧
      Q ∉ f.criticalPoints ∧ g Q < a ∧ a < g P ∧
      (∀ y l, y ∈ η.criticalOfIndex l ↔
        y ∈ ξ.criticalOfIndex l ∨ y = P ∧ l = p + 1 ∨ y = Q ∧ l = p) ∧
      (∀ r ∈ f.criticalPoints, r ∉ C ∧ η.leftHandSet r = ξ.leftHandSet r ∧
        η.rightHandSet r = ξ.rightHandSet r ∧ Disjoint (ξ.leftHandSet r) C ∧
        Disjoint (ξ.rightHandSet r) C) ∧
      (ξ.IsOrdered → η.IsOrdered) ∧
      (∃ (β : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) → c.total)
        (κ : c.total → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) (ρ : ℝ),
        0 < ρ ∧ ContinuousOn β (ball 0 ρ) ∧ ContinuousOn κ (β '' ball 0 ρ) ∧
        (∀ w ∈ ball 0 ρ, κ (β w) = w) ∧
        (∀ w ∈ ball 0 ρ, ∃ τ z, f z = a ∧ z ∉ Z ∧ β w = flow ξ τ z) ∧
        (∀ w ∈ ball 0 ρ, ∀ y ∈ C, f (β w) < f y) ∧
        (∀ y ∈ C, ∃ w ∈ ball 0 ρ, ∃ τ, y = flow ξ τ (β w)) ∧
        ∃ c₁ < a, ∀ w ∈ ball 0 ρ, f (β w) = c₁ ∧ (cobordismModel (k + 1)).IsInteriorPoint (β w)) ∧
      ∃ (s₁ : HandleSphere (p + 1) → c.total) (s₂ : HandleSphere (m + 1) → c.total)
        (u : HandleSphere (p + 1)) (v : HandleSphere (m + 1)),
        range s₁ = g ⁻¹' {a} ∩ η.leftHandSet P ∧ range s₂ = g ⁻¹' {a} ∩ η.rightHandSet Q ∧
        (∀ w, s₁ w ∈ C ∧ Joined x₀ (s₁ w)) ∧ (∀ z, s₂ z ∈ C ∧ Joined x₀ (s₂ z)) ∧
        (∀ w z, s₁ w = s₂ z ↔ w = u ∧ z = v) ∧
        ∀ L : g.Level a, ∃ (S₁ : HandleSphere (p + 1) → L.manifold)
          (S₂ : HandleSphere (m + 1) → L.manifold),
          L.incl ∘ S₁ = s₁ ∧ L.incl ∘ S₂ = s₂ ∧
          (1 ≤ p → Manifold.IsSmoothEmbedding (𝓡 p) (manifoldModel (k + 1)) ∞ S₁) ∧
          (1 ≤ m → Manifold.IsSmoothEmbedding (𝓡 m) (manifoldModel (k + 1)) ∞ S₂) ∧
          range S₁ ⊆ (manifoldModel (k + 1)).interior L.manifold ∧
          range S₂ ⊆ (manifoldModel (k + 1)).interior L.manifold ∧
          IsTransverse (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin m))
            (manifoldModel (k + 1)) S₁ S₂ := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  obtain ⟨F, hF0, hFW⟩ := exists_flowBox ξ ha hreg hx₀ hint hZ.isOpen_compl hx₀Z
    (R := bigRadius) bigRadius_pos (p := p) (m := m) (by omega)
  set S : Setup ξ a p m := ⟨bigRadius, le_rfl, F, by omega⟩ with hS
  have H : S.Avoids := by
    refine ⟨ha, hreg, fun w hw r hr => ?_⟩
    have hzZ : F.chart (0, w.2) ∈ Zᶜ := hFW w hw
    have hzv : f (F.chart (0, w.2)) = a := by
      rw [F.value _ (Setup.zero_mem_source (S := S) hw), mul_zero, add_zero]
    exact ⟨fun h => hzZ (hhand _ hzv r hr (Or.inl h)), fun h => hzZ (hhand _ hzv r hr (Or.inr h))⟩
  have h0 : (0 : Model p m) ∈ S.box.chart.source := by
    refine (S.mem_source_iff _).2 ⟨?_, ?_⟩
    · change |(0 : ℝ)| < S.radius
      rw [abs_zero]
      exact lt_of_lt_of_le bigRadius_pos S.le_radius
    · change ‖(0 : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m))‖ < S.radius
      rw [norm_zero]
      exact lt_of_lt_of_le bigRadius_pos S.le_radius
  have hpc : ∀ z ∈ S.box.chart.source, Joined x₀ (S.box.chart z) := by
    intro z hz
    have hsrc : Convex ℝ S.box.chart.source := by
      rw [S.box.source_eq]
      have h₁ : {w : Model p m | |w.1| < S.radius ∧ ‖w.2‖ < S.radius} =
          ball (0 : ℝ) S.radius ×ˢ ball 0 S.radius := by
        ext w
        simp [Real.norm_eq_abs]
      rw [h₁]
      exact (convex_ball _ _).prod (convex_ball _ _)
    have h := (hsrc.isPathConnected ⟨0, h0⟩).image' S.box.chart.contMDiffOn_toFun.continuousOn
    have h' := (h.joinedIn _ (mem_image_of_mem _ h0) _ (mem_image_of_mem _ hz)).joined
    have h0x : S.box.chart 0 = x₀ := hF0
    rwa [h0x] at h'
  have hnorm₁ : ∀ w : HandleSphere (p + 1), ‖(w : EuclideanSpace ℝ (Fin (p + 1)))‖ = 1 :=
    fun w => mem_sphere_zero_iff_norm.1 w.2
  have hnorm₂ : ∀ w : HandleSphere (m + 1), ‖(w : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 :=
    fun w => mem_sphere_zero_iff_norm.1 w.2
  set u₀ : EuclideanSpace ℝ (Fin (p + 1)) := cons 1 0 with hu₀
  set v₀ : EuclideanSpace ℝ (Fin (m + 1)) := cons (-1) 0 with hv₀
  have hu₀n : ‖u₀‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [hu₀, norm_sq_cons, norm_zero]
    norm_num
  have hv₀n : ‖v₀‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [hv₀, norm_sq_cons, norm_zero]
    norm_num
  set w₀ : HandleSphere (p + 1) := ⟨u₀, mem_sphere_zero_iff_norm.2 hu₀n⟩ with hw₀
  set z₀ : HandleSphere (m + 1) := ⟨v₀, mem_sphere_zero_iff_norm.2 hv₀n⟩ with hz₀
  set s₁ : HandleSphere (p + 1) → c.total :=
    fun w => S.box.chart (leftMap ((w : EuclideanSpace ℝ (Fin (p + 1))), 0)) with hs₁
  set s₂ : HandleSphere (m + 1) → c.total :=
    fun w => S.box.chart (rightMap (0, (w : EuclideanSpace ℝ (Fin (m + 1))))) with hs₂
  have hinter : ∀ w z, s₁ w = s₂ z ↔ w = w₀ ∧ z = z₀ := by
    intro w z
    have h₁ : s₁ w = s₂ z ↔ leftMap ((w : EuclideanSpace ℝ (Fin (p + 1))),
        (0 : EuclideanSpace ℝ (Fin m))) =
        rightMap ((0 : EuclideanSpace ℝ (Fin p)), (z : EuclideanSpace ℝ (Fin (m + 1)))) :=
      ⟨fun h => (openPartialHomeomorph S.box.chart).injOn
        (S.value_leftSphere (hnorm₁ w)).2.1 (S.value_rightSphere (hnorm₂ z)).2.1 h,
        fun h => congrArg S.box.chart h⟩
    rw [h₁, leftTube_eq_rightTube_iff (hnorm₁ w) (hnorm₂ z)]
    exact and_congr (Subtype.ext_iff (a1 := w) (a2 := w₀)).symm
      (Subtype.ext_iff (a1 := z) (a2 := z₀)).symm
  have hcore₁ : ∀ w : HandleSphere (p + 1), s₁ w ∈ S.core := by
    intro w
    refine mem_image_of_mem _ ?_
    have h := S.value_leftSphere (hnorm₁ w)
    have h₁ := h.2.2.1
    have h₂ := h.2.2.2
    exact ⟨by linarith [eight_le_widthN], by linarith [sixteen_le_widthL]⟩
  have hcore₂ : ∀ w : HandleSphere (m + 1), s₂ w ∈ S.core := by
    intro w
    refine mem_image_of_mem _ ?_
    have h := S.value_rightSphere (hnorm₂ w)
    have h₁ := h.2.2.1
    have h₂ := h.2.2.2
    exact ⟨by linarith [eight_le_widthN], by linarith [sixteen_le_widthL]⟩
  have hr₁ : range s₁ = S.morse ⁻¹' {a} ∩ S.gradient.leftHandSet S.top := by
    refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨w, rfl⟩
      exact ⟨(S.value_leftSphere (hnorm₁ w)).1, S.leftSphere_mem (hnorm₁ w)⟩
    · obtain ⟨w, hw, h⟩ := S.exists_eq_leftSphere H hy.1 hy.2
      exact ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, h.symm⟩
  have hr₂ : range s₂ = S.morse ⁻¹' {a} ∩ S.gradient.rightHandSet S.bottom := by
    refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨w, rfl⟩
      exact ⟨(S.value_rightSphere (hnorm₂ w)).1, S.rightSphere_mem (hnorm₂ w)⟩
    · obtain ⟨w, hw, h⟩ := S.exists_eq_rightSphere H hy.1 hy.2
      exact ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, h.symm⟩
  set x₁ : ℝ := -(2 * widthN + 1) with hx₁
  have hx₁R : |x₁| < S.radius := by
    refine lt_of_lt_of_le ?_ S.le_radius
    rw [hx₁, abs_neg, abs_of_pos (by linarith [widthN_pos])]
    unfold bigRadius
    linarith [widthL_pos]
  have hsrc₁ : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) S.radius,
      ((x₁, w) : Model p m) ∈ S.box.chart.source := fun w hw =>
    (S.mem_source_iff _).2 ⟨hx₁R, mem_ball_zero_iff.1 hw⟩
  have hρ : 0 < S.radius := lt_of_lt_of_le bigRadius_pos S.le_radius
  have hβc : ContinuousOn (fun w => S.box.chart ((x₁, w) : Model p m)) (ball 0 S.radius) :=
    S.box.chart.contMDiffOn_toFun.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hsrc₁
  have hloc : ∃ (β : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m) → c.total)
      (κ : c.total → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) (ρ : ℝ),
      0 < ρ ∧ ContinuousOn β (ball 0 ρ) ∧ ContinuousOn κ (β '' ball 0 ρ) ∧
      (∀ w ∈ ball 0 ρ, κ (β w) = w) ∧
      (∀ w ∈ ball 0 ρ, ∃ τ z, f z = a ∧ z ∉ Z ∧ β w = flow ξ τ z) ∧
      (∀ w ∈ ball 0 ρ, ∀ y ∈ S.core, f (β w) < f y) ∧
      (∀ y ∈ S.core, ∃ w ∈ ball 0 ρ, ∃ τ, y = flow ξ τ (β w)) ∧
      ∃ c₁ < a, ∀ w ∈ ball 0 ρ, f (β w) = c₁ ∧
        (cobordismModel (d + 1 + 1)).IsInteriorPoint (β w) := by
    refine ⟨fun w => S.box.chart ((x₁, w) : Model p m), fun y => (S.box.chart.symm y).2,
      S.radius, hρ, hβc, ?_, fun w hw => ?_, fun w hw => ?_, fun w hw y hy => ?_, fun y hy => ?_,
      a + S.box.scale * x₁, ?_,
      fun w hw => ⟨S.box.value _ (hsrc₁ w hw), S.isInteriorPoint_apply (hsrc₁ w hw)⟩⟩
    · refine (continuous_snd.comp_continuousOn S.box.chart.contMDiffOn_invFun.continuousOn).mono ?_
      rintro _ ⟨w, hw, rfl⟩
      exact S.box.chart.map_source (hsrc₁ w hw)
    · exact congrArg Prod.snd (S.symm_apply (hsrc₁ w hw))
    · obtain ⟨τ, hτ⟩ := S.box.orbit _ (hsrc₁ w hw)
      have h0w : ((0, w) : Model p m) ∈ S.box.chart.source :=
        (S.mem_source_iff _).2 ⟨by simpa using hρ, mem_ball_zero_iff.1 hw⟩
      refine ⟨τ, S.box.chart (0, w), ?_, hFW _ h0w, hτ⟩
      rw [S.box.value _ h0w, mul_zero, add_zero]
    · obtain ⟨u, hu, rfl⟩ := hy
      have hus := S.support_subset hu
      rw [S.box.value _ (hsrc₁ w hw), S.box.value _ hus]
      have h1 : x₁ < u.1 := by
        have h := (abs_le.1 hu.1).1
        linarith
      exact add_lt_add_right (mul_lt_mul_of_pos_left h1 S.box.scale_pos) a
    · obtain ⟨u, hu, rfl⟩ := hy
      have hus := S.support_subset hu
      have hw : u.2 ∈ ball (0 : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) S.radius :=
        mem_ball_zero_iff.2 ((S.mem_source_iff _).1 hus).2
      obtain ⟨τ₁, h₁⟩ := S.box.orbit _ hus
      obtain ⟨τ₂, h₂⟩ := S.box.orbit _ (hsrc₁ u.2 hw)
      refine ⟨u.2, hw, τ₁ - τ₂, ?_⟩
      change S.box.chart u = flow ξ (τ₁ - τ₂) (S.box.chart (x₁, u.2))
      rw [h₂, flow_flow, sub_add_cancel]
      exact h₁
    · have h : x₁ < 0 := by
        rw [hx₁]
        linarith [widthN_pos]
      exact add_lt_of_neg_right a (mul_neg_of_pos_of_neg S.box.scale_pos h)
  refine ⟨S.morse, S.gradient, S.top, S.bottom, S.core, S.isClosed_core, ?_, S.top_mem_core,
    S.bottom_mem_core, fun y hy => S.newValue_of_notMem_core hy,
    fun y hy => S.newField_of_notMem_core hy, S.criticalPoints_morse, S.top_notMem,
    S.bottom_notMem, ?_, ?_, S.mem_criticalOfIndex_iff, fun r hr => ?_,
    S.isOrdered_gradient H, hloc, s₁, s₂, w₀, z₀, hr₁, hr₂,
    fun w => ⟨hcore₁ w, hpc _ (S.value_leftSphere (hnorm₁ w)).2.1⟩,
    fun w => ⟨hcore₂ w, hpc _ (S.value_rightSphere (hnorm₂ w)).2.1⟩, hinter, fun L => ?_⟩
  · intro y hy
    exact S.isInteriorPoint_of_mem (S.core_subset_target hy)
  · change S.newValue S.bottom < a
    rw [S.newValue_bottom]
    exact sub_lt_self a S.box.scale_pos
  · change a < S.newValue S.top
    rw [S.newValue_top]
    exact lt_add_of_pos_right a S.box.scale_pos
  · exact ⟨S.notMem_core_of_mem_criticalPoints hr, S.leftHandSet_old H hr,
      S.rightHandSet_old H hr,
      Set.disjoint_left.2 fun y hy hc => (S.notMem_hand H (S.core_subset_target hc) hr).1 hy,
      Set.disjoint_left.2 fun y hy hc => (S.notMem_hand H (S.core_subset_target hc) hr).2 hy⟩
  have : Nonempty L.manifold := by
    have h : s₁ w₀ ∈ range L.incl := by
      rw [L.range_eq]
      exact (S.value_leftSphere (hnorm₁ w₀)).1
    obtain ⟨y, -⟩ := h
    exact ⟨y⟩
  obtain ⟨H₁, hH₁, hH₁i⟩ := S.exists_tube L (d := p) (e := m) leftTube leftTubeInv
    (leftRegion p m) isOpen_leftRegion (fun w hw => contDiffAt_leftTube hw)
    (fun w hw => contDiffAt_leftTubeInv hw) (fun w hw z => leftTube_spec w hw z)
    (fun w hw h => leftTube_leftTubeInv hw h)
    (fun w hw => S.mem_source_of_core (abs_le.2 ⟨hw.1.le, by
      linarith [hw.2.1, Real.pi_lt_d2]⟩) hw.2.2.1.le) w₀
  obtain ⟨H₂, hH₂, hH₂i⟩ := S.exists_tube L (d := m) (e := p) rightTube rightTubeInv
    (rightRegion p m) isOpen_rightRegion (fun w hw => contDiffAt_rightTube hw)
    (fun w hw => contDiffAt_rightTubeInv hw) (fun w hw z => rightTube_spec w hw z)
    (fun w hw h => rightTube_rightTubeInv hw h)
    (fun w hw => S.mem_source_of_core (abs_le.2 ⟨by linarith [hw.1, Real.pi_lt_d2],
      hw.2.1.le⟩) hw.2.2.1.le) z₀
  set S₁ : HandleSphere (p + 1) → L.manifold := fun w => H₁ (w, 0) with hS₁
  set S₂ : HandleSphere (m + 1) → L.manifold := fun w => H₂ (w, 0) with hS₂
  have hS₁i : ∀ w : HandleSphere (p + 1),
      L.incl (S₁ w) = S.box.chart (leftMap ((w : EuclideanSpace ℝ (Fin (p + 1))), 0)) := by
    intro w
    rw [hS₁]
    change L.incl (H₁ (w, 0)) = _
    rw [hH₁i, leftTube_zero]
  have hS₂i : ∀ w : HandleSphere (m + 1),
      L.incl (S₂ w) = S.box.chart (rightMap (0, (w : EuclideanSpace ℝ (Fin (m + 1))))) := by
    intro w
    rw [hS₂]
    change L.incl (H₂ (w, 0)) = _
    rw [hH₂i, rightTube_zero]
  have hpair₁ : ContMDiff (𝓡 p) ((𝓡 p).prod (𝓡 m)) ∞
      (fun w : HandleSphere (p + 1) => (w, (0 : EuclideanSpace ℝ (Fin m)))) :=
    contMDiff_id.prodMk contMDiff_const
  have hpair₂ : ContMDiff (𝓡 m) ((𝓡 m).prod (𝓡 p)) ∞
      (fun w : HandleSphere (m + 1) => (w, (0 : EuclideanSpace ℝ (Fin p)))) :=
    contMDiff_id.prodMk contMDiff_const
  have hS₁s : ContMDiff (𝓡 p) (manifoldModel (d + 1 + 1)) ∞ S₁ :=
    hH₁.isLocalDiffeomorph.contMDiff.comp hpair₁
  have hS₂s : ContMDiff (𝓡 m) (manifoldModel (d + 1 + 1)) ∞ S₂ :=
    hH₂.isLocalDiffeomorph.contMDiff.comp hpair₂
  refine ⟨S₁, S₂, funext hS₁i, funext hS₂i,
    fun hp => Level.isSmoothEmbedding_slice (k := d + 1) (d := p) (m := m) hp (by omega) hH₁,
    fun hm => Level.isSmoothEmbedding_slice (k := d + 1) (d := m) (m := p) hm (by omega) hH₂,
    ?_, ?_, S.isTransverse_spheres L S₁ S₂ hS₁i hS₂i hS₁s hS₂s⟩
  · rintro _ ⟨w, rfl⟩
    exact ((hH₁.isLocalDiffeomorph (w, 0)).isInteriorPoint_iff (by simp)).mp
      BoundarylessManifold.isInteriorPoint
  · rintro _ ⟨w, rfl⟩
    exact ((hH₂.isLocalDiffeomorph (w, 0)).isInteriorPoint_iff (by simp)).mp
      BoundarylessManifold.isInteriorPoint

theorem exists_birth {k p m : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} (hk : 1 ≤ k)
    (hpm : p + m = k + 1) (f : c.MorseFunction) (ξ : f.GradientLikeField) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hreg : ∀ r ∈ f.criticalPoints, f r ≠ a) (x₀ : c.total)
    (hx₀ : f x₀ = a) (hint : (cobordismModel (k + 1)).IsInteriorPoint x₀) (Z : Set c.total)
    (hZ : IsClosed Z) (hx₀Z : x₀ ∉ Z)
    (hhand : ∀ y, f y = a → ∀ r ∈ f.criticalPoints,
      y ∈ ξ.leftHandSet r ∨ y ∈ ξ.rightHandSet r → y ∈ Z) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField) (P Q : c.total) (C : Set c.total),
      IsClosed C ∧ (∀ y ∈ C, (cobordismModel (k + 1)).IsInteriorPoint y) ∧ P ∈ C ∧ Q ∈ C ∧
      EqOn g f Cᶜ ∧ (∀ y ∉ C, η.toFun y = ξ.toFun y) ∧
      g.criticalPoints = f.criticalPoints ∪ {P, Q} ∧ P ∉ f.criticalPoints ∧
      Q ∉ f.criticalPoints ∧ g Q < a ∧ a < g P ∧
      (∀ y l, y ∈ η.criticalOfIndex l ↔
        y ∈ ξ.criticalOfIndex l ∨ y = P ∧ l = p + 1 ∨ y = Q ∧ l = p) ∧
      (∀ r ∈ f.criticalPoints, r ∉ C ∧ η.leftHandSet r = ξ.leftHandSet r ∧
        η.rightHandSet r = ξ.rightHandSet r ∧ Disjoint (ξ.leftHandSet r) C ∧
        Disjoint (ξ.rightHandSet r) C) ∧
      (ξ.IsOrdered → η.IsOrdered) ∧
      ∃ (s₁ : HandleSphere (p + 1) → c.total) (s₂ : HandleSphere (m + 1) → c.total)
        (u : HandleSphere (p + 1)) (v : HandleSphere (m + 1)),
        range s₁ = g ⁻¹' {a} ∩ η.leftHandSet P ∧ range s₂ = g ⁻¹' {a} ∩ η.rightHandSet Q ∧
        (∀ w, s₁ w ∈ C ∧ Joined x₀ (s₁ w)) ∧ (∀ z, s₂ z ∈ C ∧ Joined x₀ (s₂ z)) ∧
        (∀ w z, s₁ w = s₂ z ↔ w = u ∧ z = v) ∧
        ∀ L : g.Level a, ∃ (S₁ : HandleSphere (p + 1) → L.manifold)
          (S₂ : HandleSphere (m + 1) → L.manifold),
          L.incl ∘ S₁ = s₁ ∧ L.incl ∘ S₂ = s₂ ∧
          (1 ≤ p → Manifold.IsSmoothEmbedding (𝓡 p) (manifoldModel (k + 1)) ∞ S₁) ∧
          (1 ≤ m → Manifold.IsSmoothEmbedding (𝓡 m) (manifoldModel (k + 1)) ∞ S₂) ∧
          range S₁ ⊆ (manifoldModel (k + 1)).interior L.manifold ∧
          range S₂ ⊆ (manifoldModel (k + 1)).interior L.manifold ∧
          IsTransverse (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin m))
            (manifoldModel (k + 1)) S₁ S₂ := by
  obtain ⟨g, η, P, Q, C, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, -, h₁₅⟩ :=
    exists_birth_local hk hpm f ξ ha hreg x₀ hx₀ hint Z hZ hx₀Z hhand
  exact ⟨g, η, P, Q, C, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩

end Novikov.SmoothCobordism.HandleSlide
