module

public import Novikov.SmoothCobordism.Whitney.AdaptedMetric

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]

namespace Ambient

variable (A : Ambient EV V)

local notation "RN" => EuclideanSpace ℝ (Fin A.N)

structure SheetTube [T2Space V] {M : Type*} [TopologicalSpace M] {EM : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [ChartedSpace EM M] {r s : ℕ} (i : M → V)
    (κ : SheetModel r → M) (W₀ : Set (SheetModel r))
    (B : V → RN →L[ℝ] RN →L[ℝ] ℝ) where
  normal : SheetModel r → EuclideanSpace ℝ (Fin (s + 1)) →L[ℝ] RN
  tube : SheetModel r × EuclideanSpace ℝ (Fin (s + 1)) → V
  inv : V → SheetModel r × EuclideanSpace ℝ (Fin (s + 1))
  domain : Set (SheetModel r × EuclideanSpace ℝ (Fin (s + 1)))
  isForm : A.IsForm B
  contDiff_normal : ContDiff ℝ ∞ normal
  isChartEmbedding : IsChartEmbedding (EV := EV) tube inv domain
  core_subset : (Icc (-1 : ℝ) 1 ×ˢ {0}) ×ˢ {0} ⊆ domain
  symm_mem : ∀ z w, (z, w) ∈ domain → (z, -w) ∈ domain ∧ z ∈ W₀
  zero_mem : ∀ z w, (z, w) ∈ domain → (z, (0 : _)) ∈ domain
  tube_eq : ∀ z w, (z, w) ∈ domain → tube (z, w) = A.expA (A.formMetric isForm) (i (κ z))
    (normal z w)
  tube_zero : ∀ z w, (z, w) ∈ domain → tube (z, 0) = i (κ z)
  injective_normal : ∀ z w, (z, w) ∈ domain → Injective (normal z)
  normal_mem : ∀ z w, (z, w) ∈ domain → ∀ u, normal z u ∈ A.tangent (i (κ z))
  normal_orthogonal : ∀ z w, (z, w) ∈ domain → ∀ u a,
    B (i (κ z)) (A.tangentMap (i ∘ κ) z a) (normal z u) = 0

theorem exists_sheetTube [T2Space V] {M : Type*} [TopologicalSpace M] {EM : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [ChartedSpace EM M]
    [IsManifold 𝓘(ℝ, EM) ∞ M] {r s : ℕ} {i : M → V} (hi : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ i)
    (himm : ∀ m, Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) i m)) (hiinj : Injective i)
    {κ : SheetModel r → M} {g : M → SheetModel r} {W₀ : Set (SheetModel r)}
    (hκ : IsChartEmbedding (EV := EM) κ g W₀) (hK : Icc (-1 : ℝ) 1 ×ˢ {0} ⊆ W₀)
    (hdim : finrank ℝ EV = finrank ℝ (SheetModel r) + (s + 1))
    {B : V → RN →L[ℝ] RN →L[ℝ] ℝ} (hB : A.IsForm B) :
    Nonempty (A.SheetTube (EM := EM) (s := s) i κ W₀ B) := by
  have hiκ : ContMDiffOn 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EV) ∞ (i ∘ κ) W₀ :=
    hi.comp_contMDiffOn hκ.contMDiffOn
  have himm' : ∀ z ∈ W₀, Injective (A.tangentMap (i ∘ κ) z) := by
    intro z hz
    have hκd : MDifferentiableAt 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) κ z :=
      (hκ.contMDiffOn.contMDiffAt (hκ.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, SheetModel r) g (κ z) :=
      (hκ.contMDiffOn_inv.contMDiffAt (hκ.isOpen_image.mem_nhds
        (mem_image_of_mem _ hz))).mdifferentiableAt (by simp)
    have hcomp := HasMFDerivAt.comp z hgd.hasMFDerivAt hκd.hasMFDerivAt
    have hid : HasMFDerivAt 𝓘(ℝ, SheetModel r) 𝓘(ℝ, SheetModel r) (g ∘ κ) z
        (ContinuousLinearMap.id ℝ (SheetModel r)) :=
      (hasMFDerivAt_id z).congr_of_eventuallyEq (by
        filter_upwards [hκ.isOpen.mem_nhds hz] with y hy
        exact hκ.left_inv y hy)
    have hκi : Injective (show SheetModel r →L[ℝ] EM from
        mfderiv 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) κ z) :=
      Function.LeftInverse.injective
        (g := show EM →L[ℝ] SheetModel r from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, SheetModel r) g (κ z))
        fun v => (DFunLike.congr_fun (hasMFDerivAt_unique hcomp hid) v :)
    have h1 := HasMFDerivAt.comp z (g := A.e ∘ i) (f := κ)
      ((A.contMDiff.comp hi).mdifferentiableAt (by simp)).hasMFDerivAt hκd.hasMFDerivAt
    have h2 := HasMFDerivAt.comp (κ z) (g := A.e) (f := i)
      (A.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
      (hi.mdifferentiableAt (x := κ z) (by simp)).hasMFDerivAt
    intro a b hab
    have h3 : (show SheetModel r →L[ℝ] RN from
          mfderiv 𝓘(ℝ, SheetModel r) 𝓘(ℝ, RN) ((A.e ∘ i) ∘ κ) z) a =
        (show SheetModel r →L[ℝ] RN from
          mfderiv 𝓘(ℝ, SheetModel r) 𝓘(ℝ, RN) ((A.e ∘ i) ∘ κ) z) b := by
      rw [mfderiv_eq_fderiv]
      exact hab
    rw [show mfderiv 𝓘(ℝ, SheetModel r) 𝓘(ℝ, RN) ((A.e ∘ i) ∘ κ) z = _ from h1.mfderiv] at h3
    change (show EM →L[ℝ] RN from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, RN) (A.e ∘ i) (κ z))
        ((show SheetModel r →L[ℝ] EM from mfderiv 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) κ z) a) =
      (show EM →L[ℝ] RN from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, RN) (A.e ∘ i) (κ z))
        ((show SheetModel r →L[ℝ] EM from mfderiv 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) κ z) b) at h3
    rw [show mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, RN) (A.e ∘ i) (κ z) = _ from h2.mfderiv] at h3
    refine hκi (himm (κ z) (A.injective_mfderiv (i (κ z)) ?_))
    exact h3
  obtain ⟨c, O, hc, hcU, hO, hstar, hKO, hcO, hOW⟩ := exists_segmentClamp hκ.isOpen hK
  obtain ⟨n, hn, hnO⟩ := A.exists_normalFrame hB hκ.isOpen hiκ himm' hc hcU hO hstar hcO hdim
  obtain ⟨W, gi, ν, hW, hKW, hsymm, hzero, hνeq, hν0⟩ := A.exists_tube hB hκ.isOpen hiκ himm' hdim
    hn hO hOW (fun z hz => ⟨(hnO z hz).1, (hnO z hz).2.1, (hnO z hz).2.2.1⟩)
    (isCompact_Icc.prod isCompact_singleton) hKO (fun x hx y hy h => by
      have hx' := hOW (hKO hx)
      have hy' := hOW (hKO hy)
      exact hκ.injOn hx' hy' (hiinj h))
  exact ⟨{
    normal := n
    tube := ν
    inv := gi
    domain := W
    isForm := hB
    contDiff_normal := hn
    isChartEmbedding := hW
    core_subset := hKW
    symm_mem := fun z w h => ⟨(hsymm z w h).1, hOW (hsymm z w h).2⟩
    zero_mem := hzero
    tube_eq := hνeq
    tube_zero := hν0
    injective_normal := fun z w h => (hnO z (hsymm z w h).2).1
    normal_mem := fun z w h => (hnO z (hsymm z w h).2).2.1
    normal_orthogonal := fun z w h => (hnO z (hsymm z w h).2).2.2.1 }⟩

namespace SheetTube

variable {A} [T2Space V] {M : Type*} [TopologicalSpace M] {EM : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [ChartedSpace EM M] {r s : ℕ} {i : M → V}
  {κ : SheetModel r → M} {W₀ : Set (SheetModel r)}
  {B : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ}
  (Θ : A.SheetTube (EM := EM) (s := s) i κ W₀ B)

def source : Set V := Θ.tube '' Θ.domain

def flip (x : V) : V := Θ.tube ((Θ.inv x).1, -(Θ.inv x).2)

theorem isOpen_source : IsOpen Θ.source := Θ.isChartEmbedding.isOpen_image

theorem flip_tube {z : SheetModel r} {w : EuclideanSpace ℝ (Fin (s + 1))}
    (h : (z, w) ∈ Θ.domain) : Θ.flip (Θ.tube (z, w)) = Θ.tube (z, -w) := by
  rw [flip, Θ.isChartEmbedding.left_inv _ h]

theorem mapsTo_flip : MapsTo Θ.flip Θ.source Θ.source := by
  rintro _ ⟨⟨z, w⟩, h, rfl⟩
  rw [Θ.flip_tube h]
  exact mem_image_of_mem _ (Θ.symm_mem z w h).1

theorem flip_flip {x : V} (hx : x ∈ Θ.source) : Θ.flip (Θ.flip x) = x := by
  obtain ⟨⟨z, w⟩, h, rfl⟩ := hx
  rw [Θ.flip_tube h, Θ.flip_tube (Θ.symm_mem z w h).1, neg_neg]

theorem contMDiffOn_flip : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, EV) ∞ Θ.flip Θ.source := by
  set σ : SheetModel r × EuclideanSpace ℝ (Fin (s + 1)) →
      SheetModel r × EuclideanSpace ℝ (Fin (s + 1)) := fun p => (p.1, -p.2) with hσ
  have hσc : ContDiff ℝ ∞ σ := contDiff_fst.prodMk contDiff_snd.neg
  have h1 : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, SheetModel r × EuclideanSpace ℝ (Fin (s + 1))) ∞
      (σ ∘ Θ.inv) Θ.source :=
    hσc.contMDiff.comp_contMDiffOn Θ.isChartEmbedding.contMDiffOn_inv
  refine Θ.isChartEmbedding.contMDiffOn.comp h1 fun x hx => ?_
  have h2 := (Θ.isChartEmbedding.right_inv hx).2
  exact (Θ.symm_mem _ _ h2).1

theorem flip_core {z : SheetModel r} {w : EuclideanSpace ℝ (Fin (s + 1))}
    (h : (z, w) ∈ Θ.domain) : Θ.flip (i (κ z)) = i (κ z) := by
  have h0 := Θ.zero_mem z w h
  rw [← Θ.tube_zero z w h, Θ.flip_tube h0, neg_zero]

theorem eq_core_of_flip_eq {x : V} (hx : x ∈ Θ.source) (h : Θ.flip x = x) : x ∈ range i := by
  obtain ⟨⟨z, w⟩, hzw, rfl⟩ := hx
  rw [Θ.flip_tube hzw] at h
  have h1 := Θ.isChartEmbedding.injOn (Θ.symm_mem z w hzw).1 hzw h
  have h2 : -w = w := congrArg Prod.snd h1
  have h3 : w = 0 := by
    have h4 : (2 : ℝ) • w = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h2]
      exact neg_add_cancel w
    exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
  rw [h3, Θ.tube_zero z w hzw]
  exact mem_range_self _

theorem eventually_expA_mem_range [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ M]
    (hi : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ i) (hie : IsEmbedding i) {g : M → SheetModel r}
    (hκ : IsChartEmbedding (EV := EM) κ g W₀)
    {B' : V → EuclideanSpace ℝ (Fin A.N) →L[ℝ] EuclideanSpace ℝ (Fin A.N) →L[ℝ] ℝ}
    (hB' : A.IsForm B')
    {O : Set V} (hiso : IsIsometryOn (A.formMetric hB') Θ.flip O) (hOS : O ⊆ Θ.source) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (htO : i (κ (t, 0)) ∈ O) :
    ∀ᶠ p in 𝓝 ((i (κ (t, 0)), 0) : V × EuclideanSpace ℝ (Fin A.N)), ∀ m u, i m = p.1 →
      (show EM →L[ℝ] EuclideanSpace ℝ (Fin A.N) from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ i) m) u = p.2 →
      A.expA (A.formMetric hB') p.1 p.2 ∈ range i := by
  set x₀ := i (κ (t, 0)) with hx₀
  have hcore : ((t, 0), (0 : EuclideanSpace ℝ (Fin (s + 1)))) ∈ Θ.domain :=
    Θ.core_subset ⟨⟨ht, rfl⟩, rfl⟩
  have hW₀ : (t, (0 : EuclideanSpace ℝ (Fin r))) ∈ W₀ := (Θ.symm_mem _ _ hcore).2
  set P : Set (SheetModel r) := W₀ ∩ {z | (z, (0 : EuclideanSpace ℝ (Fin (s + 1)))) ∈ Θ.domain}
    with hP
  have hPo : IsOpen P :=
    hκ.isOpen.inter (Θ.isChartEmbedding.isOpen.preimage (continuous_id.prodMk continuous_const))
  have hκP : IsOpen (κ '' P) := hκ.isOpen_image_of_subset hPo inter_subset_left
  have hnear : ∀ᶠ x in 𝓝 x₀, ∀ m, i m = x → m ∈ κ '' P := by
    obtain ⟨Q, hQ, hQi⟩ := hie.isOpen_iff.mp hκP
    have hx₀Q : x₀ ∈ Q := by
      have : κ (t, 0) ∈ i ⁻¹' Q := hQi.symm ▸ mem_image_of_mem _ ⟨hW₀, hcore⟩
      exact this
    filter_upwards [hQ.mem_nhds hx₀Q] with x hx
    rintro m rfl
    exact hQi ▸ hx
  have h1 := A.eventually_isometry_fixes hiso htO
  have h2 : ∀ᶠ p in 𝓝 ((x₀, 0) : V × EuclideanSpace ℝ (Fin A.N)), A.expA (A.formMetric hB') p.1 p.2 ∈ O := by
    have h3 := (A.contMDiffAt_expA (A.formMetric hB') x₀).continuousAt
    refine h3.preimage_mem_nhds (hiso.isOpen.mem_nhds ?_)
    change A.expA (A.formMetric hB') x₀ 0 ∈ O
    rw [A.expA_zero]
    exact htO
  have h4 : ∀ᶠ p in 𝓝 ((x₀, 0) : V × EuclideanSpace ℝ (Fin A.N)), ∀ m, i m = p.1 → m ∈ κ '' P :=
    (continuous_fst.tendsto ((x₀, 0) : V × EuclideanSpace ℝ (Fin A.N))).eventually hnear
  filter_upwards [h1, h2, h4] with p hfix hO hm
  intro m u hmp hu
  obtain ⟨z, hz, hzm⟩ := hm m hmp
  have hflipm : Θ.flip (i m) = i m := by
    rw [← hzm]
    exact Θ.flip_core hz.2
  have hev : ∀ᶠ n in 𝓝 m, Θ.flip (i n) = i n := by
    filter_upwards [hκP.mem_nhds ⟨z, hz, hzm⟩] with n hn
    obtain ⟨y, hy, rfl⟩ := hn
    exact Θ.flip_core hy.2
  have himS : i m ∈ Θ.source := by
    rw [← hzm, ← Θ.tube_zero z 0 hz.2]
    exact mem_image_of_mem _ hz.2
  have hTd : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) Θ.flip (i m) :=
    (Θ.contMDiffOn_flip.contMDiffAt (Θ.isOpen_source.mem_nhds himS)).mdifferentiableAt (by simp)
  have hd := A.lift_of_eventually_fixed hi hTd hev u
  rw [hu, hmp] at hd
  have hfixed := hfix (hmp ▸ hflipm) hd
  exact Θ.eq_core_of_flip_eq (hOS hO) hfixed

end SheetTube

end Ambient

end Novikov.SmoothCobordism.Whitney
