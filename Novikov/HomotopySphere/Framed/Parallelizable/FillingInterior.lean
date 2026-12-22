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

theorem exists_open_injOn_interior {n N k : ℕ} (hN : N = n + k)
    (V : CompactManifold.{u} (manifoldModel (n + 1))) {f : V → (Fin N → ℝ) × ℝ}
    (hfs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ f)
    (hfd : ∀ w (v : TangentSpace (manifoldModel (n + 1)) w),
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) f w v = 0 → v = 0)
    {A : V → (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ}
    (hAs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ) ∞ A)
    {Pn : V → (Fin N → ℝ) × ℝ →L[ℝ] (Fin N → ℝ) × ℝ}
    (hPdf : ∀ w (z : TangentSpace (manifoldModel (n + 1)) w),
      Pn w (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) f w z) = 0)
    (htr : ∀ w v, Pn w (A w v) = 0 → v = 0) :
    ∀ w ∈ (manifoldModel (n + 1)).interior V,
      ∃ O : Set (V × (Fin k → ℝ)), IsOpen O ∧ (w, 0) ∈ O ∧
        InjOn (fun p => f p.1 + A p.1 p.2) O ∧
        ∀ U ⊆ O, IsOpen U → IsOpen ((fun p => f p.1 + A p.1 p.2) '' U) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set Ψ : V × (Fin k → ℝ) → (Fin N → ℝ) × ℝ := fun p => f p.1 + A p.1 p.2 with hΨ
  have hΨs : ContMDiff ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin k → ℝ))
      𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ Ψ :=
    (hfs.comp contMDiff_fst).add ((hAs.comp contMDiff_fst).clm_apply contMDiff_snd)
  intro w hw
  set χc := extChartAt (manifoldModel (n + 1)) w with hχc'
  set S : Set ((Fin (n + 1) → ℝ) × (Fin k → ℝ)) := interior χc.target ×ˢ univ with hS
  have hSo : IsOpen S := isOpen_interior.prod isOpen_univ
  set g : (Fin (n + 1) → ℝ) × (Fin k → ℝ) → (Fin N → ℝ) × ℝ := fun q =>
    Ψ (χc.symm q.1, q.2) with hg
  have hsymm : ContMDiffOn 𝓘(ℝ, (Fin (n + 1) → ℝ) × (Fin k → ℝ))
      ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin k → ℝ)) ∞
      (fun q : (Fin (n + 1) → ℝ) × (Fin k → ℝ) => (χc.symm q.1, q.2)) S := by
    refine ContMDiffOn.prodMk ?_ (contDiff_snd.contMDiff.contMDiffOn)
    exact (contMDiffOn_extChartAt_symm w).comp contDiff_fst.contMDiff.contMDiffOn
      fun q hq => (interior_subset hq.1 : q.1 ∈ χc.target)
  have hgs : ContMDiffOn 𝓘(ℝ, (Fin (n + 1) → ℝ) × (Fin k → ℝ)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ g S :=
    hΨs.comp_contMDiffOn hsymm
  set a := χc w with ha
  have haS : (a, (0 : Fin k → ℝ)) ∈ S := ⟨ModelWithCorners.isInteriorPoint_iff.1 hw, mem_univ _⟩
  have hbij : Bijective (mfderiv 𝓘(ℝ, (Fin (n + 1) → ℝ) × (Fin k → ℝ))
      𝓘(ℝ, (Fin N → ℝ) × ℝ) g (a, 0)) := by
    set D : (Fin (n + 1) → ℝ) × (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ :=
      mfderiv 𝓘(ℝ, (Fin (n + 1) → ℝ) × (Fin k → ℝ)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) g (a, 0) with hD
    have hΨd : MDifferentiableAt ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin k → ℝ))
        𝓘(ℝ, (Fin N → ℝ) × ℝ) Ψ (w, 0) := hΨs.mdifferentiableAt h1
    set DΨ : (Fin (n + 1) → ℝ) × (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ :=
      mfderiv ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, (Fin N → ℝ) × ℝ)
        Ψ (w, 0) with hDΨ
    set Df : (Fin (n + 1) → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ :=
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) f w with hDf
    have hleft : ∀ z, DΨ (z, 0) = Df z := by
      intro z
      have h2 := (hΨd.hasMFDerivAt.comp w ((hasMFDerivAt_id w).prodMk
        (hasMFDerivAt_const (I' := 𝓘(ℝ, Fin k → ℝ)) (0 : Fin k → ℝ) w))).mfderiv
      have e : Ψ ∘ (fun y : V => (id y, (0 : Fin k → ℝ))) = f := funext fun y => by simp [hΨ]
      rw [e] at h2
      exact (DFunLike.congr_fun h2 z).symm
    have hright : ∀ v, DΨ (0, v) = A w v := by
      intro v
      have h2 := (hΨd.hasMFDerivAt.comp (0 : Fin k → ℝ)
        ((hasMFDerivAt_const w (0 : Fin k → ℝ) :
          HasMFDerivAt 𝓘(ℝ, Fin k → ℝ) (manifoldModel (n + 1)) (fun _ => w) (0 : Fin k → ℝ) 0).prodMk
          (hasMFDerivAt_id _))).mfderiv
      have e : Ψ ∘ Prod.mk w = fun v : Fin k → ℝ => f w + A w v := rfl
      rw [e, mfderiv_eq_fderiv, fderiv_const_add, (A w).fderiv] at h2
      exact (DFunLike.congr_fun h2 v).symm
    have hsum : ∀ z v, DΨ (z, v) = Df z + A w v := by
      intro z v
      rw [← hleft, ← hright, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hΨi : Injective DΨ := by
      refine (injective_iff_map_eq_zero DΨ).mpr fun p hp => ?_
      obtain ⟨z, v⟩ := p
      rw [hsum] at hp
      have h2 := congrArg (Pn w) hp
      rw [map_add, map_zero, show Pn w (Df z) = 0 from hPdf w z, zero_add] at h2
      have hv := htr w v h2
      rw [hv, map_zero, add_zero] at hp
      exact Prod.ext (hfd w z hp) hv
    have haint : a ∈ χc.target := interior_subset (ModelWithCorners.isInteriorPoint_iff.1 hw)
    have hsl : χc.symm a = w := by
      rw [ha, hχc', extChartAt_to_inv]
    have hsd : MDifferentiableAt 𝓘(ℝ, (Fin (n + 1) → ℝ) × (Fin k → ℝ))
        ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin k → ℝ))
        (fun q : (Fin (n + 1) → ℝ) × (Fin k → ℝ) => (χc.symm q.1, q.2)) (a, 0) :=
      (hsymm.contMDiffAt (hSo.mem_nhds haS)).mdifferentiableAt h1
    have hcd : MDifferentiableAt ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin k → ℝ))
        𝓘(ℝ, (Fin (n + 1) → ℝ) × (Fin k → ℝ))
        (fun p : V × (Fin k → ℝ) => (χc p.1, p.2)) (w, 0) := by
      have h2 : MDifferentiableAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) χc w :=
        (contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt h1
      exact (h2.comp (w, 0) mdifferentiableAt_fst).prodMk_space mdifferentiableAt_snd
    have hid : (fun q : (Fin (n + 1) → ℝ) × (Fin k → ℝ) => (χc.symm q.1, q.2)) ∘
        (fun p : V × (Fin k → ℝ) => (χc p.1, p.2)) =ᶠ[𝓝 (w, 0)] id := by
      have h2 : ∀ᶠ p : V × (Fin k → ℝ) in 𝓝 (w, 0), p.1 ∈ χc.source :=
        continuous_fst.continuousAt.preimage_mem_nhds
          (show χc.source ∈ 𝓝 w from extChartAt_source_mem_nhds w)
      filter_upwards [h2] with p hp
      exact Prod.ext (χc.left_inv hp) rfl
    have hval : (fun p : V × (Fin k → ℝ) => (χc p.1, p.2)) (w, 0) = (a, 0) := rfl
    have hchain := mfderiv_comp (I' := 𝓘(ℝ, (Fin (n + 1) → ℝ) × (Fin k → ℝ))) (w, 0)
      (g := fun q : (Fin (n + 1) → ℝ) × (Fin k → ℝ) => (χc.symm q.1, q.2))
      (f := fun p : V × (Fin k → ℝ) => (χc p.1, p.2)) (hval ▸ hsd) hcd
    rw [hid.mfderiv_eq, mfderiv_id] at hchain
    have hsw : (fun q : (Fin (n + 1) → ℝ) × (Fin k → ℝ) => (χc.symm q.1, q.2)) (a, 0) =
        (w, 0) := Prod.ext hsl rfl
    have hchain2 := mfderiv_comp (I' := (manifoldModel (n + 1)).prod 𝓘(ℝ, Fin k → ℝ)) (a, 0)
      (g := Ψ) (f := fun q : (Fin (n + 1) → ℝ) × (Fin k → ℝ) => (χc.symm q.1, q.2))
      (hsw ▸ hΨd) hsd
    set S' : (Fin (n + 1) → ℝ) × (Fin k → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ) :=
      mfderiv 𝓘(ℝ, (Fin (n + 1) → ℝ) × (Fin k → ℝ))
        ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin k → ℝ))
        (fun q : (Fin (n + 1) → ℝ) × (Fin k → ℝ) => (χc.symm q.1, q.2)) (a, 0) with hS'
    have hS's : Surjective S' := by
      intro y
      exact ⟨_, (DFunLike.congr_fun hchain y).symm⟩
    have hS'i : Injective S' :=
      (LinearMap.injective_iff_surjective (f := S'.toLinearMap)).2 hS's
    have hDeq : ∀ p, D p = DΨ (S' p) := by
      intro p
      refine (DFunLike.congr_fun hchain2 p).trans ?_
      exact congrArg (fun q : V × (Fin k → ℝ) =>
        (show (Fin (n + 1) → ℝ) × (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ from
          mfderiv ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) Ψ q)
          (S' p)) hsw
    have hDi : Injective D := by
      intro p q hpq
      rw [hDeq, hDeq] at hpq
      exact hS'i (hΨi hpq)
    have hdim : finrank ℝ ((Fin (n + 1) → ℝ) × (Fin k → ℝ)) =
        finrank ℝ ((Fin N → ℝ) × ℝ) := by
      rw [finrank_prod, finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun,
        finrank_self]
      omega
    exact ⟨hDi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := D.toLinearMap)).mp hDi⟩
  obtain ⟨Φg, haΦ, hΦS, hΦg⟩ := exists_partialDiffeomorph_of_bijective_mfderiv _ hSo hgs (a, 0)
    haS hbij
  set O : Set (V × (Fin k → ℝ)) :=
    {p | p.1 ∈ χc.source ∧ (χc p.1, p.2) ∈ Φg.source} with hO
  have hcont : ContinuousOn (fun p : V × (Fin k → ℝ) => (χc p.1, p.2))
      (χc.source ×ˢ univ) :=
    ((continuousOn_extChartAt w).comp continuousOn_fst fun p hp => hp.1).prodMk
      continuousOn_snd
  have hOo : IsOpen O := by
    have h := hcont.isOpen_inter_preimage ((isOpen_extChartAt_source w).prod isOpen_univ)
      Φg.open_source
    have e : O = χc.source ×ˢ univ ∩ (fun p : V × (Fin k → ℝ) => (χc p.1, p.2)) ⁻¹'
        Φg.source := by
      ext p
      simp [hO]
    rw [e]
    exact h
  have hrec : ∀ p ∈ O, Ψ p = Φg (χc p.1, p.2) := by
    intro p hp
    rw [← hΦg hp.2]
    change Ψ p = Ψ (χc.symm (χc p.1), p.2)
    rw [χc.left_inv hp.1]
  refine ⟨O, hOo, ⟨mem_extChartAt_source w, haΦ⟩, fun p hp q hq hpq => ?_, fun U hU hUo => ?_⟩
  · rw [hrec p hp, hrec q hq] at hpq
    have h2 := Φg.toPartialEquiv.injOn hp.2 hq.2 hpq
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact Prod.ext (χc.injOn hp.1 hq.1 h3) h4
  · have e : Ψ '' U = Φg.toOpenPartialHomeomorph ''
        ((fun p : V × (Fin k → ℝ) => (χc p.1, p.2)) '' U) := by
      rw [image_image]
      exact image_congr fun p hp => hrec p (hU hp)
    have hopen : IsOpen ((fun p : V × (Fin k → ℝ) => (χc p.1, p.2)) '' U) := by
      have e2 : (fun p : V × (Fin k → ℝ) => (χc p.1, p.2)) '' U =
          Φg.source ∩ (fun q : (Fin (n + 1) → ℝ) × (Fin k → ℝ) => (χc.symm q.1, q.2)) ⁻¹' U := by
        ext q
        constructor
        · rintro ⟨p, hp, rfl⟩
          refine ⟨(hU hp).2, ?_⟩
          change (χc.symm (χc p.1), p.2) ∈ U
          rwa [χc.left_inv (hU hp).1]
        · rintro ⟨hq, hqU⟩
          have hqt : q.1 ∈ χc.target := interior_subset (hΦS hq).1
          exact ⟨_, hqU, Prod.ext (χc.right_inv hqt) rfl⟩
      rw [e2]
      exact (hsymm.continuousOn.mono hΦS).isOpen_inter_preimage Φg.open_source hUo
    rw [e]
    refine Φg.toOpenPartialHomeomorph.isOpen_image_of_subset_source hopen ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hU hp).2

end Framed

end Novikov.HomotopySphere
