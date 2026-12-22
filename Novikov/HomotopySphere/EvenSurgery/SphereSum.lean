module

public import Novikov.HomotopySphere.EvenSurgery.SphereSumGlue
public import Novikov.HomotopySphere.EvenSurgery.SphereSumSetup
public import Novikov.SmoothCobordism.SphereSum.Main
public import Novikov.SmoothCobordism.Slide.IsotopyDiffeomorph
public import Novikov.SmoothCobordism.Slide.Interior

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)
open SmoothCobordism.SphereSum (disc discPoint)
open Framed (HasFrame)

universe u

local instance factFinrankSum (m : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 3))) = m + 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem eq_or_eq_neg_of_zmultiples_eq_top (m : ℕ)
    {a b : Homology ℤ (HandleSphere (m + 3)) (m + 2)} (ha : AddSubgroup.zmultiples a = ⊤)
    (hb : AddSubgroup.zmultiples b = ⊤) : b = a ∨ b = -a := by
  obtain ⟨e, -⟩ := exists_sphere_generator m
  have hunit (c : Homology ℤ (HandleSphere (m + 3)) (m + 2))
      (hc : AddSubgroup.zmultiples c = ⊤) : IsUnit (e c) := by
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1
      (show e.symm 1 ∈ AddSubgroup.zmultiples c from hc ▸ AddSubgroup.mem_top _)
    have h1 := congrArg e hz
    rw [map_zsmul, e.apply_symm_apply, smul_eq_mul] at h1
    exact isUnit_iff_exists_inv.2 ⟨z, by rw [mul_comm]; exact h1⟩
  have h1 : e b = e a ∨ e b = -e a := by
    rcases Int.isUnit_iff.1 (hunit a ha) with h2 | h2 <;>
      rcases Int.isUnit_iff.1 (hunit b hb) with h3 | h3 <;> simp [h2, h3]
  rcases h1 with h1 | h1
  · exact Or.inl (e.injective h1)
  · exact Or.inr (e.injective (h1.trans (map_neg e a).symm))

namespace Filling

variable {n k : ℕ} {M : OrientedHomotopySphere.{u} n} (F : Filling k M)

theorem exists_extends_carries_add (hk : 3 ≤ k) (h : k + k = n + 1) (hodd : Odd k)
    (f g : C(HandleSphere (k + 1), F.total)) (hf : F.IsEmbeddedSphere f)
    (hg : F.IsEmbeddedSphere g) (hfg : Disjoint (range f) (range g)) (x y : F.homology)
    (hx : F.Carries f x) (hy : F.Carries g y) (hfn : ¬F.Extends f) (hgn : ¬F.Extends g) :
    ∃ e : C(HandleSphere (k + 1), F.total),
      F.IsEmbeddedSphere e ∧ F.Carries e (x + y) ∧ F.Extends e := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have heven : Even (m + 3) := hodd.add_one
  have hn : m + 1 + 1 + (m + 1 + 1) = n + 1 := h
  obtain ⟨Df⟩ := F.nonempty_sphereData f hf
  obtain ⟨Dg⟩ := F.nonempty_sphereData g hg
  obtain ⟨f₀, hf₀, hvf⟩ : ∃ f₀ : C(HandleSphere (m + 3),
      ManifoldInterior (manifoldModel (n + 1)) F.total),
      IsSphereImmersion n f₀ ∧ F.interiorInclusion.comp f₀ = f :=
    ⟨Df.lift, ⟨Df.smooth_lift, Df.injective_lift, Df.injective_mfderiv_lift⟩,
      ContinuousMap.ext Df.val_lift⟩
  obtain ⟨g₀, hg₀, hvg⟩ : ∃ g₀ : C(HandleSphere (m + 3),
      ManifoldInterior (manifoldModel (n + 1)) F.total),
      IsSphereImmersion n g₀ ∧ F.interiorInclusion.comp g₀ = g :=
    ⟨Dg.lift, ⟨Dg.smooth_lift, Dg.injective_lift, Dg.injective_mfderiv_lift⟩,
      ContinuousMap.ext Dg.val_lift⟩
  have : Nonempty (ManifoldInterior (manifoldModel (n + 1)) F.total) :=
    ⟨f₀ (southChart 0)⟩
  have := F.pathConnectedSpace_interior_total (m := m) hk
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  obtain ⟨θ, hθ⟩ : ∃ θ : Diffeomorph (𝓡 (m + 2)) (𝓡 (m + 2)) (HandleSphere (m + 3))
      (HandleSphere (m + 3)) ∞,
      Homology.map ℤ (g.comp ⟨θ, θ.continuous⟩) (m + 2) a = y := by
    rcases eq_or_eq_neg_of_zmultiples_eq_top m ha hb with rfl | hab
    · exact ⟨Diffeomorph.refl (𝓡 (m + 2)) (HandleSphere (m + 3)) ∞, hyb⟩
    · refine ⟨lastReflectDiffeomorph m, ?_⟩
      have hr : Homology.map ℤ (OddSurgery.lastReflect m) (m + 2) a = -a :=
        (OddSurgery.exists_homology_sphere_equiv m).2 a
      have h1 : g.comp ⟨lastReflectDiffeomorph m, (lastReflectDiffeomorph m).continuous⟩ =
          g.comp (OddSurgery.lastReflect m) := rfl
      rw [h1, Homology.map_comp, LinearMap.comp_apply, hr, ← hab]
      exact hyb
  obtain ⟨g₁, hg₁, hvg₁⟩ : ∃ g₁ : C(HandleSphere (m + 3),
      ManifoldInterior (manifoldModel (n + 1)) F.total),
      IsSphereImmersion n g₁ ∧ F.interiorInclusion.comp g₁ = g.comp ⟨θ, θ.continuous⟩ :=
    ⟨g₀.comp ⟨θ, θ.continuous⟩, hg₀.comp_diffeomorph θ, by
      rw [← ContinuousMap.comp_assoc, hvg]⟩
  have hdisj : Disjoint (range f₀) (range g₁) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    refine Set.disjoint_left.1 hfg (mem_range_self s) ⟨θ t, ?_⟩
    rw [← hvf]
    exact (DFunLike.congr_fun hvg₁ t).symm.trans (congrArg ManifoldInterior.val ht)
  obtain ⟨C⟩ := nonempty_sumChart (show 1 ≤ m by omega) h hg₁ hdisj
  have hfsemb : Manifold.IsSmoothEmbedding (𝓡 (m + 2)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ f₀ :=
    isSmoothEmbedding_of_injective_mfderiv hf₀.contMDiff hf₀.injective hf₀.injective_mfderiv
  have hdim : finrank ℝ (Fin (n + 1) → ℝ) = m + 2 + 1 + (m + 1) := by
    rw [finrank_fin_fun]
    omega
  obtain ⟨H1, r, K, hH1, hH10, hH1c, hr, -, hK, -, hfix, hdsc, hneck, -⟩ :=
    SmoothCobordism.SphereSum.exists_sphereSum (EM := Fin (n + 1) → ℝ)
      (M := ManifoldInterior (manifoldModel (n + 1)) F.total) (p := m + 2) (n := m + 1)
      (by omega) hdim C.chart C.segment_mem C.disc_subset hfsemb C.disjoint_left
      (sphereStereo (m := m) (-1) neg_one_sq) (mem_univ 0) C.isOpen_tube C.isPreconnected_tube
      C.base_mem C.zero_mem C.disjoint_tube C.isOpen_outer C.tube_subset C.segment_outer one_pos 64
  replace hfix : ∀ s, s ∉ southChart '' ball (0 : EuclideanSpace ℝ (Fin (m + 2))) r →
      H1.slice 1 (f₀ s) = f₀ s := hfix
  replace hdsc : ∀ z : EuclideanSpace ℝ (Fin (m + 2)), ‖z‖ ≤ r / 2 →
      H1.slice 1 (f₀ (southChart z)) = C.chart (discPoint (m + 1) ((K / r) • z)) := hdsc
  replace hneck : ∀ z : EuclideanSpace ℝ (Fin (m + 2)), r / 2 ≤ ‖z‖ → ‖z‖ ≤ r →
      H1.slice 1 (f₀ (southChart z)) ∈ C.outer := hneck
  obtain ⟨Φ, hΦ⟩ := SmoothCobordism.Slide.exists_diffeomorph_slice H1 hH1 1
  obtain ⟨H2, hH2, hH20, -, hH2H1⟩ := SmoothCobordism.Slide.exists_isotopy_extend H1 hH1 hH10 hH1c
  obtain ⟨E1, hE1⟩ := SmoothCobordism.Slide.exists_diffeomorph_slice H2 hH2 1
  have hΦv : ∀ w, Φ w = H1.slice 1 w := fun w => congrFun (congrArg DFunLike.coe hΦ) w
  have hE1v : ∀ w, E1 w = H2.slice 1 w := fun w => congrFun (congrArg DFunLike.coe hE1) w
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = K / r := ⟨_, rfl⟩
  have hκ : 0 < κ := hκdef ▸ div_pos (lt_of_lt_of_le (by norm_num) hK) hr
  have hl : 0 < κ / C.scale := div_pos hκ C.scale_pos
  obtain ⟨f', hf'def⟩ : ∃ f' : C(HandleSphere (m + 3),
      ManifoldInterior (manifoldModel (n + 1)) F.total),
      f' = (⟨Φ, Φ.continuous⟩ : C(_, _)).comp f₀ := ⟨_, rfl⟩
  obtain ⟨g', hg'def⟩ : ∃ g' : C(HandleSphere (m + 3),
      ManifoldInterior (manifoldModel (n + 1)) F.total),
      g' = g₁.comp ⟨dilateDiffeomorph m _ hl, (dilateDiffeomorph m _ hl).continuous⟩ :=
    ⟨_, rfl⟩
  have hf' : IsSphereImmersion n f' := hf'def ▸ hf₀.diffeomorph_comp Φ
  have hg' : IsSphereImmersion n g' := hg'def ▸ hg₁.comp_diffeomorph (dilateDiffeomorph m _ hl)
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 4 / κ := ⟨_, rfl⟩
  have ha₀pos : 0 < a₀ := ha₀ ▸ div_pos four_pos hκ
  have ha₀r : a₀ ≤ r / 16 := by
    rw [ha₀, div_le_iff₀ hκ, hκdef]
    have h1 : r / 16 * (K / r) = K / 16 := by field_simp
    rw [h1]
    linarith
  have hκa₀ : κ * a₀ = 4 := by
    rw [ha₀]
    field_simp
  have hf'D : ∀ z : EuclideanSpace ℝ (Fin (m + 2)), ‖z‖ ≤ r / 2 →
      f' (southChart z) = C.chart (discPoint (m + 1) (κ • z)) := by
    intro z hz
    rw [hf'def, hκdef]
    exact (hΦv _).trans (hdsc z hz)
  have hg'S : ∀ z : EuclideanSpace ℝ (Fin (m + 2)),
      g' (southChart z) = g₁ (southChart (C.scale⁻¹ • κ • z)) := by
    intro z
    rw [hg'def]
    change g₁ (dilate _ hl (chartPointSphere (-1) neg_one_sq z)) = _
    rw [dilate_chartPointSphere, smul_smul, div_eq_inv_mul]
    rfl
  have hg'D : ∀ z : EuclideanSpace ℝ (Fin (m + 2)), a₀ ≤ ‖z‖ →
      g' (southChart z) = C.chart (discPoint (m + 1) (κ • z)) := by
    intro z hz
    rw [hg'S]
    refine (C.apply_discPoint (κ • z) ?_).symm
    rw [norm_smul, Real.norm_of_nonneg hκ.le, ← hκa₀]
    exact mul_le_mul_of_nonneg_left hz hκ.le
  obtain ⟨H, hHdef⟩ : ∃ H, H = discMap C.chart C.disc_subset κ hκ := ⟨_, rfl⟩
  have hfH : ∀ s : HandleSphere (m + 3), capHeight (r / 2) < s.1 0 → f' s = H s := by
    intro s hs
    obtain ⟨z, rfl, hz⟩ := exists_southChart_lt hs (by linarith)
    rw [hf'D z hz.le, hHdef, discMap_southChart]
  have hgH : ∀ s : HandleSphere (m + 3), s.1 0 < capHeight a₀ → g' s = H s := by
    intro s hs
    rcases (sphere_zero_mem (m + 2) s).1.lt_or_eq with h1 | h1
    · obtain ⟨z, rfl⟩ := exists_chartPointSphere_eq neg_one_sq h1
      change g' (southChart z) = H (southChart z)
      rw [hg'D z (le_norm_of_southChart hs.le), hHdef, discMap_southChart]
    · obtain ⟨h2, h3, h4⟩ := discMap_south C.chart C.disc_subset κ hκ s h1.symm
      rw [hHdef, h2, C.apply_south, hg'def, ← h4]
      exact congrArg g₁ (h3 _ hl)
  have hfar : ∀ s : HandleSphere (m + 3), s.1 0 < capHeight r → f' s ∉ range g' := by
    rintro s hs ⟨t, ht⟩
    have h4 : s ∉ southChart '' ball (0 : EuclideanSpace ℝ (Fin (m + 2))) r := by
      rintro ⟨z, hz, rfl⟩
      change (chartPointSphere (-1) neg_one_sq z).1 0 < capHeight r at hs
      rw [chartPointSphere_zero] at hs
      exact not_lt.2 (capHeight_le (norm_nonneg z) (mem_ball_zero_iff.1 hz).le) hs
    have h5 : f' s = f₀ s := by
      rw [hf'def]
      exact (hΦv _).trans (hfix s h4)
    rw [h5, hg'def] at ht
    exact Set.disjoint_left.1 hdisj (mem_range_self s) ⟨_, ht⟩
  obtain ⟨P⟩ := nonempty_pasting hf' hg' hr ha₀pos ha₀r hfH hgH C.outer
    (fun z hz hz' => by
      rw [hf'def]
      change Φ (f₀ (southChart z)) ∈ C.outer
      rw [hΦv]
      exact hneck z hz hz')
    (fun z hz => by
      rw [hg'S]
      refine C.notMem_outer (κ • z) ?_
      rw [norm_smul, Real.norm_of_nonneg hκ.le, ← hκa₀]
      exact mul_le_mul_of_nonneg_left hz.le hκ.le)
    hfar
  have hH : IsSphereImmersion n H := by
    rw [hHdef] at hfH hgH ⊢
    exact isSphereImmersion_discMap C.chart C.disc_subset κ hκ hf' hg' ha₀pos.le (by linarith)
      hfH hgH
  have hfrH : HasFrame (EuclideanSpace ℝ (Fin (m + 2))) (hH.normalData Df.ambient).normal :=
    hasFrame_normal_of_discChart Df.ambient C.chart C.disc_subset hκ hH
      (fun s => by rw [hHdef]; rfl)
      (hasFrame_normal_prod_of_isParallelizable F.isParallelizable _ hn)
  have hvf' : F.interiorInclusion.comp f' =
      (⟨E1, E1.continuous⟩ : C(F.total, F.total)).comp f := by
    refine ContinuousMap.ext fun s => ?_
    rw [hf'def, ← hvf]
    change (Φ (f₀ s)).val = E1 (f₀ s).val
    rw [hΦv, hE1v]
    exact (hH2H1 1 (f₀ s)).symm
  have hvg' : F.interiorInclusion.comp g' = (g.comp ⟨θ, θ.continuous⟩).comp
      ⟨dilateDiffeomorph m _ hl, (dilateDiffeomorph m _ hl).continuous⟩ := by
    rw [hg'def, ← ContinuousMap.comp_assoc, hvg₁]
  have hfa : Homology.map ℤ (F.interiorInclusion.comp f') (m + 2) a = x := by
    have hhom : ((⟨E1, E1.continuous⟩ : C(F.total, F.total)).comp f).Homotopic f := by
      have h1 : Continuous fun p : unitInterval × HandleSphere (m + 3) =>
          H2.slice p.1 (f p.2) := by
        have h2 : (fun p : unitInterval × HandleSphere (m + 3) => H2.slice p.1 (f p.2)) =
            fun p => (H2.toHomeomorph (p.1, f p.2)).2 := rfl
        rw [h2]
        exact continuous_snd.comp (H2.toHomeomorph.continuous.comp
          (continuous_fst.prodMk (f.continuous.comp continuous_snd)))
      refine ContinuousMap.Homotopic.symm ⟨⟨⟨_, h1⟩, fun s => ?_, fun s => ?_⟩⟩
      · change H2.slice 0 (f s) = f s
        rw [hH20]
        rfl
      · exact (hE1v (f s)).symm
    rw [hvf', Homology.map_eq_of_homotopic ℤ hhom]
    exact hxa
  have hga : Homology.map ℤ (F.interiorInclusion.comp g') (m + 2) a = y := by
    have h1 : Homology.map ℤ (⟨dilateDiffeomorph m _ hl,
        (dilateDiffeomorph m _ hl).continuous⟩ : C(_, _)) (m + 2) a = a := by
      refine Eq.trans ?_ (LinearMap.congr_fun (Homology.map_id ℤ _ (m + 2)) a)
      exact (LinearMap.congr_fun
        (Homology.map_eq_of_homotopic ℤ (homotopic_dilate (m := m) _ hl) (m + 2)) a).symm
    rw [hvg', Homology.map_comp, LinearMap.comp_apply, h1]
    exact hθ
  refine F.exists_extends_of_pasting heven hn Df.ambient hf' hg' hH P hfrH ?_ ?_ a ha x y hfa hga
    (hHdef ▸ homology_comp_discMap C.chart C.disc_subset κ hκ F.interiorInclusion a)
  · intro h1
    rw [hvf'] at h1
    exact hfn (F.extends_of_comp_ambient E1 h1)
  · intro h1
    rw [hvg'] at h1
    exact hgn (F.extends_of_comp_diffeomorph θ
      (F.extends_of_comp_diffeomorph (dilateDiffeomorph m _ hl) h1))

end Filling

end Novikov.HomotopySphere.EvenSurgery
