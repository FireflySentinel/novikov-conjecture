module

public import Novikov.WallSurgery.Odd.TrackHomotopy

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module MeasureTheory
open Novikov.SmoothCobordism (HandleSphere CompactManifold)
open Novikov.SmoothCobordism.Slide (ManifoldInterior)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

universe u

theorem exists_generic_family {k : ℕ} {ι : Type} [Finite ι]
    {M : CompactManifold.{u} (manifoldModel (2 * k + 1))}
    (g : ι → ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) → M)
    (hg : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1)) ∞ (g i))
    (hd : ∀ i t, IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => g i (t, p))
    (h0 : Injective fun x : ι × HandleSphere (k + 1) => g x.1 (0, (x.2, 0)))
    (h1 : Injective fun x : ι × HandleSphere (k + 1) => g x.1 (1, (x.2, 0))) :
    ∃ H : ι → C(unitInterval × (ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))), M),
      (∀ i q, H i (0, q) = g i q) ∧
      (∀ i s q, q.1 ∉ Ioo (0 : ℝ) 1 → H i (s, q) = g i q) ∧
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1)) ∞
        fun q => H i (1, q)) ∧
      (∀ i t, IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
        fun p => H i (1, (t, p))) ∧
      {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ ∃ x y : ι × HandleSphere (k + 1), x ≠ y ∧
        H x.1 (1, (t, (x.2, 0))) = H y.1 (1, (t, (y.2, 0)))}.Finite ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y x' y' : ι × HandleSphere (k + 1), x ≠ y →
        H x.1 (1, (t, (x.2, 0))) = H y.1 (1, (t, (y.2, 0))) → x' ≠ y' →
        H x'.1 (1, (t, (x'.2, 0))) = H y'.1 (1, (t, (y'.2, 0))) →
          x' = x ∧ y' = y ∨ x' = y ∧ y' = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ι × HandleSphere (k + 1), x ≠ y →
        H x.1 (1, (t, (x.2, 0))) = H y.1 (1, (t, (y.2, 0))) →
          Bijective fun v : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
            (show Fin (2 * k + 1) → ℝ from
              mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1))
                (fun q => H x.1 (1, q)) (t, (x.2, 0)) (v.1, (v.2.1, 0))) -
            (show Fin (2 * k + 1) → ℝ from
              mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1))
                (fun q => H y.1 (1, q)) (t, (y.2, 0)) (v.1, (v.2.2, 0))) := by
  classical
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun i => isEmptyElim i, fun i => isEmptyElim i, ?_, fun t _ x => isEmptyElim x.1,
      fun t _ x => isEmptyElim x.1⟩
    refine Set.Finite.subset finite_empty fun t ht => ?_
    obtain ⟨-, x, -⟩ := ht
    exact isEmptyElim x.1
  have hint (i q) : g i q ∈ (manifoldModel (2 * k + 1)).interior M := by
    have h := (hd i q.1 q.2).isInteriorPoint_iff hne
    exact h.1 BoundarylessManifold.isInteriorPoint
  let G (i : ι) (q : ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))) :
      ManifoldInterior (manifoldModel (2 * k + 1)) M :=
    ManifoldInterior.mk (g i q) (hint i q)
  have hG (i) : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k))
      𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (G i) := fun q =>
    ManifoldInterior.contMDiffAt_iff_val.2 (hg i q)
  have : Nonempty (ManifoldInterior (manifoldModel (2 * k + 1)) M) :=
    ⟨G (Classical.arbitrary ι) (0, (basePoint k, 0))⟩
  have hGi (i : ι) (t : ℝ) (pt : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :
      Injective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
        (fun p => G i (t, p)) pt) := by
    have h' : Injective (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
        (fun p => g i (t, p)) pt) :=
      ((hd i t pt).mfderivToContinuousLinearEquiv hne).injective
    intro v v' hvv
    refine h' ?_
    have e := ManifoldInterior.mfderiv_eq_val (K := tubeModel (k + 1) k)
      (I := manifoldModel (2 * k + 1)) (M := M) (fun p => G i (t, p)) pt
    exact (DFunLike.congr_fun e v).symm.trans (hvv.trans (DFunLike.congr_fun e v'))
  obtain ⟨K, K0, Koff, Ks, Ki, hfin, huniq, htr⟩ := exists_generic_homotopy G hG hGi
    (fun _ _ e => h0 (congrArg ManifoldInterior.val e))
    (fun _ _ e => h1 (congrArg ManifoldInterior.val e))
  refine ⟨fun i => ⟨fun q => (K i q).val, ManifoldInterior.continuous_val.comp (K i).continuous⟩,
    fun i q => congrArg ManifoldInterior.val (K0 i q),
    fun i s q hq => congrArg ManifoldInterior.val (Koff i s q hq),
    fun i => ManifoldInterior.contMDiff_val.comp (Ks i), fun i t => ?_, ?_,
    fun t ht x y x' y' hxy e hxy' e' => huniq t ht x y x' y' hxy
      (ManifoldInterior.val_injective e) hxy' (ManifoldInterior.val_injective e'),
    fun t ht x y hxy e => ?_⟩
  · have hf : ContMDiff (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
        fun p => (K i (1, (t, p))).val :=
      ManifoldInterior.contMDiff_val.comp
        ((Ks i).comp (contMDiff_const.prodMk contMDiff_id))
    change IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (K i (1, (t, p))).val
    refine isLocalDiffeomorph_of_bijective_mfderiv hf (fun pt => ?_) fun pt =>
      (K i (1, (t, pt))).val_mem
    have e' := ManifoldInterior.mfderiv_eq_val (K := tubeModel (k + 1) k)
      (I := manifoldModel (2 * k + 1)) (M := M) (fun p => K i (1, (t, p))) pt
    have hinj : Injective (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
        (fun p => (K i (1, (t, p))).val) pt) := fun a b hab =>
      Ki i t pt ((DFunLike.congr_fun e' a).trans (hab.trans (DFunLike.congr_fun e' b).symm))
    refine ⟨hinj, ?_⟩
    have hr : finrank ℝ (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) =
        finrank ℝ (Fin (2 * k + 1) → ℝ) := by
      rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_fin_fun]
      omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
      (f := (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ]
        (Fin (2 * k + 1) → ℝ) from mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
          (fun p => (K i (1, (t, p))).val) pt).toLinearMap)).1 hinj
  · refine hfin.subset fun t ht => ?_
    obtain ⟨ht, x, y, hxy, e⟩ := ht
    exact ⟨ht, x, y, hxy, ManifoldInterior.val_injective e⟩
  · have dval (i : ι) (q₀ : ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))) :
        (show (ℝ × EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ]
            (Fin (2 * k + 1) → ℝ) from
          mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1))
            (fun q => (K i (1, q)).val) q₀) =
        mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
          (fun q => K i (1, q)) q₀ :=
      (ManifoldInterior.mfderiv_eq_val (K := 𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k))
        (I := manifoldModel (2 * k + 1)) (M := M) (fun q => K i (1, q)) q₀).symm
    have eT : (fun v : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
        (show Fin (2 * k + 1) → ℝ from
          mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1))
            (fun q => (K x.1 (1, q)).val) (t, (x.2, 0)) (v.1, (v.2.1, 0))) -
        (show Fin (2 * k + 1) → ℝ from
          mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1))
            (fun q => (K y.1 (1, q)).val) (t, (y.2, 0)) (v.1, (v.2.2, 0)))) =
        fun v : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
          (show Fin (2 * k + 1) → ℝ from
            mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
              (fun q => K x.1 (1, q)) (t, (x.2, 0)) (v.1, (v.2.1, 0))) -
          (show Fin (2 * k + 1) → ℝ from
            mfderiv (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
              (fun q => K y.1 (1, q)) (t, (y.2, 0)) (v.1, (v.2.2, 0))) := by
      funext v
      rw [← dval, ← dval]
      rfl
    exact eT ▸ htr t ht x y hxy (ManifoldInterior.val_injective e)

end Novikov.WallSurgery.Odd
