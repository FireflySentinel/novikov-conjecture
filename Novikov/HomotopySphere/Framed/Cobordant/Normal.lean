module

public import Novikov.HomotopySphere.Framed.Bundle

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped unitInterval RealInnerProductSpace

namespace Novikov.HomotopySphere.Framed

variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def gram (D : V →L[ℝ] E) : V →L[ℝ] V :=
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ E
  (ContinuousLinearMap.adjoint D).comp D

def leftInverseMap (D : V →L[ℝ] E) : E →L[ℝ] V :=
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ E
  (Ring.inverse (gram D)).comp (ContinuousLinearMap.adjoint D)

theorem isUnit_gram {D : V →L[ℝ] E} (hD : Injective D) : IsUnit (gram D) := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ E
  have hinj : Injective (gram D) := by
    refine (injective_iff_map_eq_zero (gram D)).mpr fun v hv => ?_
    have h : ⟪D v, D v⟫ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left D]
      change ⟪gram D v, v⟫ = 0
      rw [hv, inner_zero_left]
    exact hD ((inner_self_eq_zero.mp h).trans (map_zero D).symm)
  have hs : Surjective (gram D) :=
    LinearMap.injective_iff_surjective.mp (show Injective (gram D).toLinearMap from hinj)
  let l := LinearEquiv.ofBijective (gram D).toLinearMap ⟨hinj, hs⟩
  exact ⟨ContinuousLinearEquiv.toUnit l.toContinuousLinearEquiv, rfl⟩

theorem leftInverseMap_apply_self {D : V →L[ℝ] E} (hD : Injective D) (v : V) :
    leftInverseMap D (D v) = v := by
  change (Ring.inverse (gram D) * gram D) v = v
  rw [Ring.inverse_mul_cancel _ (isUnit_gram hD)]
  rfl

theorem continuousAt_leftInverseMap {X : Type*} [TopologicalSpace X] {D : X → V →L[ℝ] E} {x : X}
    (h : ContinuousAt D x) (hD : Injective (D x)) :
    ContinuousAt (fun y => leftInverseMap (D y)) x := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ E
  have ha : ContinuousAt (fun y => ContinuousLinearMap.adjoint (D y)) x :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.comp h
  have hg : ContinuousAt (fun y => gram (D y)) x := ha.clm_comp h
  obtain ⟨u, hu⟩ := isUnit_gram hD
  have hi : ContinuousAt (fun y => Ring.inverse (gram (D y))) x :=
    ContinuousAt.comp (f := fun y => gram (D y)) (g := Ring.inverse)
      (show ContinuousAt Ring.inverse (gram (D x)) from hu ▸ NormedRing.inverse_continuousAt u) hg
  exact hi.clm_comp ha

theorem continuousOn_leftInverseMap {X : Type*} [TopologicalSpace X] {D : X → V →L[ℝ] E}
    {s : Set X} (h : ContinuousOn D s) (hD : ∀ x ∈ s, Injective (D x)) :
    ContinuousOn (fun y => leftInverseMap (D y)) s := by
  refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun x => ?_)
  exact continuousAt_leftInverseMap (D := s.domRestrict D)
    h.domRestrict.continuousAt (hD x.1 x.2)

theorem starProjection_range_eq {D : V →L[ℝ] E} (hD : Injective D) :
    (LinearMap.range D.toLinearMap).starProjection = D.comp (leftInverseMap D) := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ E
  refine ContinuousLinearMap.ext fun v => ?_
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ _)
    fun w hw => ?_
  obtain ⟨u, rfl⟩ := hw
  change ⟪v - D (leftInverseMap D v), D u⟫ = 0
  have h : gram D (leftInverseMap D v) = ContinuousLinearMap.adjoint D v := by
    change (gram D * Ring.inverse (gram D)) (ContinuousLinearMap.adjoint D v) = _
    rw [Ring.mul_inverse_cancel _ (isUnit_gram hD)]
    rfl
  rw [← ContinuousLinearMap.adjoint_inner_left, map_sub,
    show ContinuousLinearMap.adjoint D (D (leftInverseMap D v)) = gram D (leftInverseMap D v)
      from rfl, h, sub_self, inner_zero_left]

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

theorem continuous_extend_of_eq_zero {Y W G : Type*} [TopologicalSpace Y] [TopologicalSpace W]
    [T2Space W] [TopologicalSpace G] [Zero G] {c : Y → W} (hc : IsOpenEmbedding c) {ψ : Y → G}
    (hψ : Continuous ψ) {K : Set Y} (hK : IsCompact K) (h0 : ∀ y ∉ K, ψ y = 0) :
    Continuous (extend c ψ 0) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w ∈ range c
  · obtain ⟨y, rfl⟩ := hw
    refine hc.continuousAt_iff.1 ?_
    have h : extend c ψ 0 ∘ c = ψ := funext fun z => hc.injective.extend_apply _ _ _
    rw [h]
    exact hψ.continuousAt
  · have h1 : extend c ψ 0 =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [(hK.image hc.continuous).isClosed.isOpen_compl.mem_nhds
        fun h => hw (image_subset_range _ _ h)] with z hz
      by_cases hr : z ∈ range c
      · obtain ⟨y, rfl⟩ := hr
        rw [hc.injective.extend_apply]
        exact h0 y fun hy => hz (mem_image_of_mem _ hy)
      · exact extend_apply' _ _ _ hr
    exact continuousAt_const.congr h1.symm

theorem exists_frame_extension [T2Space X] [CompactSpace X] [CompactSpace M] {P : X → E →L[ℝ] E}
    (hPc : Continuous P) (hP : ∀ x, P x * P x = P x) {c : M × I → X} {O : Set (M × I)}
    {Y : Type*} [TopologicalSpace Y] {d : Y → X} (hd : IsOpenEmbedding d) {ι : M × I → Y}
    (hdc : ∀ p ∈ O, d (ι p) = c p) {h : Y → M} {t : Y → I}
    (hh : Continuous h) (ht : Continuous t) (hht : ∀ p, h (ι p) = p.1 ∧ t (ι p) = p.2)
    {δ : ℝ} (hδ : 0 < δ) {K : Set Y} (hK : IsCompact K) (hKt : ∀ y ∉ K, δ ≤ (t y : ℝ))
    (hO : ∀ x : M, (x, (0 : I)) ∈ O) {i : M → X} (hi : Continuous i) (hci : ∀ x, c (x, 0) = i x)
    (r : C(X, M)) (H : C(I × X, X)) (H0 : ∀ x, H (0, x) = i (r x)) (H1 : ∀ x, H (1, x) = x)
    (J : C(I × M, M)) (J0 : ∀ x, J (0, x) = r (i x)) (J1 : ∀ x, J (1, x) = x)
    {A : M → F →L[ℝ] E} (hA : IsFrameOf (fun x => P (i x)) A) :
    ∃ B : X → F →L[ℝ] E, IsFrameOf P B ∧ ∀ x, B (i x) = A x := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ F
  have h0 : HasFrame F fun x => P (H (0, x)) := by
    refine ⟨fun x => A (r x), hA.continuous.comp r.continuous, fun x => hA.injective (r x),
      fun x => ?_⟩
    rw [H0]
    exact hA.range_eq (r x)
  obtain ⟨B₁, hB₁⟩ := HasFrame.of_homotopy (F := F) (X := X)
    ⟨fun p => P (H p), hPc.comp H.continuous⟩ (fun _ => hP _) h0
  have hB₁' : IsFrameOf P B₁ :=
    ⟨hB₁.continuous, hB₁.injective, fun x => by
      have h := hB₁.range_eq x
      change range (B₁ x) = range (P (H (1, x))) at h
      rwa [H1] at h⟩
  set g : M → F →L[ℝ] F := fun x => (leftInverseMap (A x)).comp (B₁ (i x)) with hg
  have hgc : Continuous g := by
    refine Continuous.clm_comp ?_ (hB₁'.continuous.comp hi)
    exact continuous_iff_continuousAt.2 fun x =>
      continuousAt_leftInverseMap hA.continuous.continuousAt (hA.injective x)
  have hAg : ∀ x v, A x (g x v) = B₁ (i x) v := by
    intro x v
    have hm : B₁ (i x) v ∈ range (A x) := by
      rw [hA.range_eq x, ← hB₁'.range_eq (i x)]
      exact mem_range_self v
    obtain ⟨u, hu⟩ := hm
    change A x (leftInverseMap (A x) (B₁ (i x) v)) = _
    rw [← hu, leftInverseMap_apply_self (hA.injective x)]
  have hginj : ∀ x, Injective (g x) := fun x u v huv => by
    refine hB₁'.injective (i x) ?_
    rw [← hAg, ← hAg, huv]
  have hgu : ∀ x, IsUnit (g x) := fun x => by
    have hs : Surjective (g x) :=
      LinearMap.injective_iff_surjective.mp (show Injective (g x).toLinearMap from hginj x)
    let l := LinearEquiv.ofBijective (g x).toLinearMap ⟨hginj x, hs⟩
    exact ⟨ContinuousLinearEquiv.toUnit l.toContinuousLinearEquiv, rfl⟩
  have hgi : Continuous fun x => Ring.inverse (g x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨u, hu⟩ := hgu x
    exact (show ContinuousAt Ring.inverse (g x) from
      hu ▸ NormedRing.inverse_continuousAt u).comp hgc.continuousAt
  have hinv : ∀ x, g x * Ring.inverse (g x) = 1 := fun x => Ring.mul_inverse_cancel _ (hgu x)
  have hinv' : ∀ x, Ring.inverse (g x) * g x = 1 := fun x => Ring.inverse_mul_cancel _ (hgu x)
  set γ : I × M → F →L[ℝ] F := fun p => g p.2 * Ring.inverse (g (J p)) with hγ
  set γ' : I × M → F →L[ℝ] F := fun p => g (J p) * Ring.inverse (g p.2) with hγ'
  have hγγ' : ∀ p, γ p * γ' p = 1 := fun p => by
    simp only [hγ, hγ']
    rw [mul_assoc, ← mul_assoc (Ring.inverse (g (J p))), hinv', one_mul, hinv]
  have hγ'γ : ∀ p, γ' p * γ p = 1 := fun p => by
    simp only [hγ, hγ']
    rw [mul_assoc, ← mul_assoc (Ring.inverse (g p.2)), hinv', one_mul, hinv]
  have hγ'c : Continuous γ' :=
    (hgc.comp J.continuous).mul (hgi.comp continuous_snd)
  set φ : Y → I := fun y => projIcc 0 1 zero_le_one ((t y : ℝ) / δ) with hφ
  have hφc : Continuous φ :=
    continuous_projIcc.comp ((continuous_subtype_val.comp ht).div_const δ)
  set κ : X → F →L[ℝ] F := fun x => 1 + extend d (fun y => γ' (φ y, h y) - 1) 0 x with hκ
  have hφ1 : ∀ y, δ ≤ (t y : ℝ) → φ y = 1 := fun y hy => by
    refine projIcc_of_right_le zero_le_one ?_
    rwa [le_div_iff₀ hδ, one_mul]
  have hγ'1 : ∀ x, γ' (1, x) = 1 := fun x => by
    simp only [hγ', J1]
    exact hinv x
  have hκc : Continuous κ := by
    refine continuous_const.add (continuous_extend_of_eq_zero hd ?_ hK fun y hy => ?_)
    · exact (hγ'c.comp (hφc.prodMk hh)).sub continuous_const
    · rw [hφ1 y (hKt y hy), hγ'1, sub_self]
  have hκv : ∀ x, ∃ p : I × M, κ x = γ' p := by
    intro x
    by_cases hx : x ∈ range d
    · obtain ⟨y, rfl⟩ := hx
      refine ⟨(φ y, h y), ?_⟩
      change 1 + extend d (fun y => γ' (φ y, h y) - 1) 0 (d y) = _
      rw [hd.injective.extend_apply]
      abel
    · obtain ⟨x₀⟩ : Nonempty M := ⟨r x⟩
      refine ⟨(1, x₀), ?_⟩
      change 1 + extend d (fun y => γ' (φ y, h y) - 1) 0 x = _
      rw [extend_apply' _ _ _ hx, hγ'1]
      exact add_zero _
  set B₂ : X → F →L[ℝ] E := fun x => (B₁ x).comp (Ring.inverse (g (r x))) with hB₂
  set B : X → F →L[ℝ] E := fun x => (B₂ x).comp (κ x) with hB
  have hcomp : ∀ (x : X) (a b : F →L[ℝ] F), a * b = 1 → b * a = 1 →
      Injective ((B₁ x).comp a) ∧ range ((B₁ x).comp a) = range (P x) := by
    intro x a b hab hba
    have h1 : ∀ v, b (a v) = v := fun v => DFunLike.congr_fun hba v
    have h2 : ∀ v, a (b v) = v := fun v => DFunLike.congr_fun hab v
    refine ⟨fun u v huv => ?_, ?_⟩
    · have := congrArg b (hB₁'.injective x huv)
      exact (h1 u).symm.trans (this.trans (h1 v))
    · rw [← hB₁'.range_eq x]
      refine Subset.antisymm (fun z ⟨v, hv⟩ => ⟨a v, hv⟩) ?_
      rintro _ ⟨v, rfl⟩
      exact ⟨b v, congrArg (B₁ x) (h2 v)⟩
  have hframe : ∀ x, Injective (B x) ∧ range (B x) = range (P x) := by
    intro x
    obtain ⟨p, hp⟩ := hκv x
    have h1 : B x = (B₁ x).comp (Ring.inverse (g (r x)) * γ' p) := by
      simp only [hB, hB₂, hp]
      rfl
    rw [h1]
    refine hcomp x _ (γ p * g (r x)) ?_ ?_
    · rw [mul_assoc, ← mul_assoc (γ' p), hγ'γ, one_mul, hinv']
    · rw [mul_assoc, ← mul_assoc (g (r x)), hinv, one_mul, hγγ']
  refine ⟨B, ⟨?_, fun x => (hframe x).1, fun x => (hframe x).2⟩, fun x => ?_⟩
  · exact (hB₁'.continuous.clm_comp (hgi.comp r.continuous)).clm_comp hκc
  · have hx : d (ι (x, 0)) = i x := (hdc _ (hO x)).trans (hci x)
    have h1 : κ (i x) = γ' (0, x) := by
      have h2 : φ (ι (x, 0)) = 0 := by
        refine projIcc_of_le_left zero_le_one ?_
        rw [(hht (x, 0)).2]
        simp
      change 1 + extend d (fun y => γ' (φ y, h y) - 1) 0 (i x) = _
      rw [← hx, hd.injective.extend_apply, h2, (hht (x, 0)).1]
      abel
    refine ContinuousLinearMap.ext fun v => ?_
    change B₁ (i x) (Ring.inverse (g (r (i x))) (κ (i x) v)) = A x v
    rw [h1]
    have h3 : Ring.inverse (g (r (i x))) * γ' (0, x) = Ring.inverse (g x) := by
      simp only [hγ', J0]
      rw [← mul_assoc, hinv', one_mul]
    have h4 : Ring.inverse (g (r (i x))) (γ' (0, x) v) = Ring.inverse (g x) v :=
      DFunLike.congr_fun h3 v
    rw [h4, ← hAg]
    exact congrArg (A x) (DFunLike.congr_fun (hinv x) v)

end Novikov.HomotopySphere.Framed
