module

public import Novikov.HomotopySphere.OddSurgery.Representation.Embedding

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

open SmoothCobordism (CompactManifold SurgeryTube HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)
open HomotopySphere.OddSurgery.Representation (fibreScale fibreScale_zero contDiff_fibreScale
  norm_fibreScale_lt fibreScale_injective isLocalDiffeomorph_fibreScale
  isLocalDiffeomorphAt_prodMap_id)
open HomotopySphere

universe u

theorem continuous_tangentMap_family {q m n : ℕ} {V : CompactManifold.{u} (manifoldModel n)}
    (F : ℝ × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) → V)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel q m)) (manifoldModel n) ∞ F) :
    Continuous fun p : unitInterval × TangentBundle (tubeModel q m)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
      tangentMap (tubeModel q m) (manifoldModel n) (fun x => F (p.1, x)) p.2 := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let z : unitInterval × TangentBundle (tubeModel q m)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) →
      TangentBundle (𝓘(ℝ, ℝ).prod (tubeModel q m))
        (ℝ × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))) := fun y₀ =>
    (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (tubeModel q m)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))).symm
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm ((y₀.1 : ℝ), (0 : ℝ)), y₀.2)
  have hz : Continuous z := by
    refine (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
      (Continuous.prodMk ?_ continuous_snd)
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
  refine ((hF.continuous_tangentMap (mod_cast le_top)).comp hz).congr fun y₀ => ?_
  have hι : ContMDiff (tubeModel q m) (𝓘(ℝ, ℝ).prod (tubeModel q m)) ∞
      fun p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) => ((y₀.1 : ℝ), p) :=
    contMDiff_const.prodMk contMDiff_id
  have hcomp := tangentMap_comp_at (I := tubeModel q m)
    (I' := 𝓘(ℝ, ℝ).prod (tubeModel q m)) (I'' := manifoldModel n)
    (g := F) (f := fun p => ((y₀.1 : ℝ), p)) y₀.2
    ((hF _).mdifferentiableAt hne) ((hι _).mdifferentiableAt hne)
  have hιq : tangentMap (tubeModel q m) (𝓘(ℝ, ℝ).prod (tubeModel q m))
      (fun p => ((y₀.1 : ℝ), p)) y₀.2 = z y₀ := by
    rw [tangentMap, mfderiv_prod_right]
    rfl
  rw [hιq] at hcomp
  exact hcomp.symm

theorem exists_surgeryTube_of_perturbation {q m n : ℕ}
    {V : CompactManifold.{u} (manifoldModel n)} (h : q + m = n)
    (g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (G : P × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) →
      ManifoldInterior (manifoldModel n) V)
    {r : ℝ} {s : P} (hsr : ‖s‖ < r)
    (hsm : ∀ t p, ‖t‖ < r → ContMDiffAt (𝓘(ℝ, P).prod (tubeModel q m)) 𝓘(ℝ, Fin n → ℝ) ∞ G (t, p))
    (hld : ∀ t, ‖t‖ < r →
      IsLocalDiffeomorph (tubeModel q m) 𝓘(ℝ, Fin n → ℝ) ∞ fun p => G (t, p))
    (hG0 : ∀ p, (G (0, p)).val = g p)
    (hcore : InjOn (fun p => G (s, p))
      (range fun x : HandleSphere q => (x, (0 : EuclideanSpace ℝ (Fin (m + 1)))))) :
    ∃ T : SurgeryTube V q m, RegularHomotopic g T.toFun := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨N, hN, hNinj⟩ := hcore.exists_mem_nhdsSet
    (isCompact_range (continuous_id.prodMk continuous_const))
    (fun p _ => (hld s hsr p).contMDiffAt.continuousAt) fun p _ => by
      have h := hld s hsr p
      refine ⟨h.localInverse.target,
        h.localInverse.open_target.mem_nhds h.localInverse_mem_target, fun a ha b hb e => ?_⟩
      exact (h.localInverse_left_inv ha).symm.trans
        ((congrArg h.localInverse e).trans (h.localInverse_left_inv hb))
  obtain ⟨N', hN'o, hcN, hN'N⟩ := mem_nhdsSet_iff_exists.1 hN
  obtain ⟨a, b, -, hbo, ha, hb, hab⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set (HandleSphere q)))
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin (m + 1))))) hN'o
    (by
      rintro ⟨x, v⟩ ⟨-, hv⟩
      rw [mem_singleton_iff] at hv
      subst hv
      exact hcN ⟨x, rfl⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hbo 0 (hb rfl)
  let Φ : ℝ → HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V := fun t p =>
    (G (Real.smoothTransition t • s,
      (p.1, fibreScale (Real.smoothTransition t * ε⁻¹) p.2))).val
  have hsmul (t : ℝ) : ‖Real.smoothTransition t • s‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (norm_nonneg s) (Real.smoothTransition.le_one t)).trans_lt hsr
  have hΦld (t : ℝ) : IsLocalDiffeomorph (tubeModel q m) (manifoldModel n) ∞
      (Φ t) := fun p => by
    have hρ : IsLocalDiffeomorphAt (tubeModel q m) (tubeModel q m) ∞
        (Prod.map id (fibreScale (Real.smoothTransition t * ε⁻¹))) p :=
      isLocalDiffeomorphAt_prodMap_id (isLocalDiffeomorph_fibreScale
        (mul_nonneg (Real.smoothTransition.nonneg t) (inv_nonneg.2 hε.le)) p.2)
    exact (hρ.comp 𝓘(ℝ, Fin n → ℝ) _ (hld _ (hsmul t) _)).comp
      (manifoldModel n) _ (ManifoldInterior.isLocalDiffeomorphAt_val _)
  have hΦ1 (p) : Φ 1 p = (G (s, (p.1, fibreScale ε⁻¹ p.2))).val := by
    change (G (Real.smoothTransition 1 • s,
      (p.1, fibreScale (Real.smoothTransition 1 * ε⁻¹) p.2))).val = _
    rw [Real.smoothTransition.one, one_smul, one_mul]
  have hinj : Injective (Φ 1) := fun p p' hpq => by
    rw [hΦ1, hΦ1] at hpq
    have hmem (p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) :
        (p.1, fibreScale ε⁻¹ p.2) ∈ N :=
      hN'N (hab ⟨ha (mem_univ _), hball (mem_ball_zero_iff.2 (norm_fibreScale_lt hε _))⟩)
    have h := hNinj (hmem p) (hmem p') (ManifoldInterior.val_injective hpq)
    exact Prod.ext (Prod.ext_iff.1 h).1
      (fibreScale_injective (inv_pos.2 hε) (Prod.ext_iff.1 h).2)
  have hcont : Continuous (Φ 1) := continuous_iff_continuousAt.2 fun p =>
    (hΦld 1 p).contMDiffAt.continuousAt
  refine ⟨⟨h, Φ 1, ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj
    (hΦld 1).isOpenMap, hΦld 1⟩⟩, ⟨fun t => Φ t, ?_, rfl, fun t => hΦld t, ?_⟩⟩
  · funext p
    change (G (Real.smoothTransition 0 • s,
      (p.1, fibreScale (Real.smoothTransition 0 * ε⁻¹) p.2))).val = g p
    rw [Real.smoothTransition.zero, zero_smul, zero_mul, fibreScale_zero]
    exact hG0 p
  · let F : ℝ × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) → V := fun y₀ =>
      Φ y₀.1 y₀.2
    have hF : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel q m)) (manifoldModel n) ∞ F := by
      intro y₀
      have hτ : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel q m)) 𝓘(ℝ, ℝ) ∞
          fun y₀ : ℝ × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
            Real.smoothTransition y₀.1 :=
        Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
      have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel q m)) 𝓘(ℝ, P) ∞
          fun y₀ : ℝ × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
            Real.smoothTransition y₀.1 • s := hτ.smul contMDiff_const
      have h₂ : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel q m)) (𝓡 (m + 1)) ∞
          fun y₀ : ℝ × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
            fibreScale (Real.smoothTransition y₀.1 * ε⁻¹) y₀.2.2 := by
        have h := (hτ.mul (contMDiff_const (c := ε⁻¹))).prodMk_space
          (contMDiff_snd.comp contMDiff_snd)
        exact contDiff_fibreScale.contMDiff.comp h
      have h₃ : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel q m))
          (𝓘(ℝ, P).prod (tubeModel q m)) ∞
          fun y₀ : ℝ × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
            (Real.smoothTransition y₀.1 • s,
              (y₀.2.1, fibreScale (Real.smoothTransition y₀.1 * ε⁻¹) y₀.2.2)) :=
        h₁.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk h₂)
      have hGF : ContMDiffAt (𝓘(ℝ, ℝ).prod (tubeModel q m))
          𝓘(ℝ, Fin n → ℝ) ∞
          (fun y₀ : ℝ × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) =>
            G (Real.smoothTransition y₀.1 • s,
              (y₀.2.1, fibreScale (Real.smoothTransition y₀.1 * ε⁻¹) y₀.2.2))) y₀ :=
        ContMDiffAt.comp (g := G) y₀ (hsm (Real.smoothTransition y₀.1 • s)
          (y₀.2.1, fibreScale (Real.smoothTransition y₀.1 * ε⁻¹) y₀.2.2) (hsmul y₀.1)) (h₃ y₀)
      exact ManifoldInterior.contMDiff_val.contMDiffAt.comp y₀ hGF
    exact continuous_tangentMap_family F hF

end Novikov.WallSurgery.Normal
