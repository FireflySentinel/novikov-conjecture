module

public import Novikov.SmoothCobordism.SphereSum.Move
public import Novikov.SmoothCobordism.Whitney.IsotopyOps
public import Mathlib.Topology.Subpath

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module OAI OAI.DifferentialTopology
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.HandleSlide

open Whitney

variable {EM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]

omit [FiniteDimensional ℝ EM] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem homotopic_of_mem_chartBall {y : M} {ε : ℝ}
    (hε : ball (chartAt EM y y) ε ⊆ (chartAt EM y).target) {a b : M} (p r : Path a b)
    (hp : ∀ u, p u ∈ (chartAt EM y).symm '' ball (chartAt EM y y) ε)
    (hr : ∀ u, r u ∈ (chartAt EM y).symm '' ball (chartAt EM y y) ε) : p.Homotopic r := by
  set e := chartAt EM y with he
  have key : ∀ z ∈ e.symm '' ball (e y) ε, z ∈ e.source ∧ e z ∈ ball (e y) ε ∧
      e.symm (e z) = z := by
    rintro z ⟨w, hw, rfl⟩
    have hwt := hε hw
    refine ⟨e.map_target hwt, ?_, ?_⟩
    · rwa [e.right_inv hwt]
    · rw [e.right_inv hwt]
  have hc : ∀ (s : Path a b), (∀ u, s u ∈ e.symm '' ball (e y) ε) → Continuous fun u => e (s u) :=
    fun s hs => e.continuousOn.comp_continuous s.continuous fun u => (key _ (hs u)).1
  set L : I × I → EM := fun z => (1 - (z.1 : ℝ)) • e (p z.2) + (z.1 : ℝ) • e (r z.2) with hL
  have hLm : ∀ z, L z ∈ ball (e y) ε := fun z =>
    (convex_ball (e y) ε) (key _ (hp z.2)).2.1 (key _ (hr z.2)).2.1
      (sub_nonneg.mpr z.1.2.2) z.1.2.1 (sub_add_cancel 1 (z.1 : ℝ))
  have hLc : Continuous L :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((hc p hp).comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul ((hc r hr).comp continuous_snd))
  have hH : Continuous fun z => e.symm (L z) :=
    e.continuousOn_symm.comp_continuous hLc fun z => hε (hLm z)
  refine ⟨{
    toFun := fun z => e.symm (L z)
    continuous_toFun := hH
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro u
    change e.symm ((1 - (0 : ℝ)) • e (p u) + (0 : ℝ) • e (r u)) = p u
    rw [sub_zero, one_smul, zero_smul, add_zero]
    exact (key _ (hp u)).2.2
  · intro u
    change e.symm ((1 - (1 : ℝ)) • e (p u) + (1 : ℝ) • e (r u)) = r u
    rw [sub_self, zero_smul, one_smul, zero_add]
    exact (key _ (hr u)).2.2
  · intro s u hu
    have h01 : p u = r u := by
      rcases hu with rfl | hu
      · rw [p.source, r.source]
      · rw [mem_singleton_iff.mp hu, p.target, r.target]
    change e.symm ((1 - (s : ℝ)) • e (p u) + (s : ℝ) • e (r u)) = p u
    rw [← h01, ← add_smul, sub_add_cancel, one_smul]
    exact (key _ (hp u)).2.2

theorem exists_stepPush {y : M} {ε : ℝ} (hε : ball (chartAt EM y y) ε ⊆ (chartAt EM y).target)
    {a b : M} (ha : a ∈ (chartAt EM y).symm '' ball (chartAt EM y y) ε)
    (hb : b ∈ (chartAt EM y).symm '' ball (chartAt EM y y) ε) :
    ∃ F : Isotopy M M,
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M) ∧
      F.slice 0 = Homeomorph.refl M ∧ IsCompact F.support ∧
      F.support ⊆ (chartAt EM y).symm '' ball (chartAt EM y y) ε ∧ F.slice 1 a = b := by
  have : Nonempty M := ⟨y⟩
  obtain ⟨A⟩ := nonempty_ambient EM M
  let _ := A.copyRetract
  set e := chartAt EM y with he
  set U : Set M := e.symm '' ball (e y) ε with hU
  have hUo : IsOpen U := e.symm.isOpen_image_of_subset_source isOpen_ball hε
  have hUc : IsPreconnected U :=
    (convex_ball (e y) ε).isPreconnected.image _ (e.continuousOn_symm.mono hε)
  have hV : IsOpen (A.ofCopy ⁻¹' U) :=
    hUo.preimage (SphereSum.copyHomeomorph A).symm.continuous
  have hVc : IsPreconnected (A.ofCopy ⁻¹' U) :=
    (SphereSum.copyHomeomorph A).symm.isPreconnected_preimage.mpr hUc
  have mem : ∀ x ∈ U, A.toCopy x ∈ A.ofCopy ⁻¹' U := fun x hx => by
    change A.ofCopy (A.toCopy x) ∈ U
    rwa [A.ofCopy_toCopy]
  obtain ⟨e₁, he₁, hp⟩ := isAmbientIsotopyEnd_point hVc (hV.mem_nhdsSet.mpr Subset.rfl)
    (mem _ ha) (mem _ hb)
  obtain ⟨F, hF, hF0, hFc, hFs, hF1⟩ := SphereSum.exists_isotopy_of_isAmbientIsotopyEnd A e₁ he₁
  refine ⟨F, hF, hF0, hFc, hFs, ?_⟩
  rw [hF1, hp, A.ofCopy_toCopy]

theorem exists_pointPush {z₀ z₁ : M} (γ : Path z₀ z₁) {C : Set M} (hC : IsClosed C)
    (h : ∀ t, γ t ∉ C) :
    ∃ F : Isotopy M M,
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M) ∧
      F.slice 0 = Homeomorph.refl M ∧ IsCompact F.support ∧ (∀ t, ∀ x ∈ C, F.slice t x = x) ∧
      F.slice 1 z₀ = z₁ ∧
      ∃ τ : Path z₀ z₁, (∀ t, τ t = F.slice t z₀) ∧ τ.Homotopic γ := by
  have hchart : ∀ t : I, ∃ ε : ℝ, 0 < ε ∧
      ball (chartAt EM (γ t) (γ t)) ε ⊆ (chartAt EM (γ t)).target ∧
      Disjoint ((chartAt EM (γ t)).symm '' ball (chartAt EM (γ t) (γ t)) ε) C := by
    intro t
    set e := chartAt EM (γ t) with he
    have hmem : e (γ t) ∈ e.target ∩ e.symm ⁻¹' Cᶜ := by
      refine ⟨mem_chart_target EM _, ?_⟩
      change e.symm (e (γ t)) ∉ C
      rw [e.left_inv (mem_chart_source EM _)]
      exact h t
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp
      (e.isOpen_inter_preimage_symm hC.isOpen_compl) _ hmem
    refine ⟨ε, hε, fun w hw => (hsub hw).1, disjoint_left.mpr ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (hsub hw).2
  choose ε hε htar hdisj using hchart
  set B : I → Set M := fun s =>
    (chartAt EM (γ s)).symm '' ball (chartAt EM (γ s) (γ s)) (ε s) with hB
  have hBo : ∀ s, IsOpen (B s) := fun s =>
    (chartAt EM (γ s)).symm.isOpen_image_of_subset_source isOpen_ball (htar s)
  have hBm : ∀ s, γ s ∈ B s := fun s =>
    ⟨chartAt EM (γ s) (γ s), mem_ball_self (hε s),
      (chartAt EM (γ s)).left_inv (mem_chart_source EM _)⟩
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, htc⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun s => (hBo s).preimage γ.continuous)
      (fun u _ => mem_iUnion.mpr ⟨u, hBm u⟩)
  have main : ∀ n, ∃ F : Isotopy M M,
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M) ∧
      F.slice 0 = Homeomorph.refl M ∧ IsCompact F.support ∧ (∀ u, ∀ x ∈ C, F.slice u x = x) ∧
      F.slice 1 z₀ = γ (t n) ∧
      ∃ τ : Path (γ 0) (γ (t n)), (∀ u, τ u = F.slice u z₀) ∧ τ.Homotopic (γ.subpath 0 (t n)) := by
    intro n
    induction n with
    | zero =>
      have : Nonempty M := ⟨z₀⟩
      obtain ⟨F, hF, hF0, hFc, hFs, -⟩ := exists_stepPush (EM := EM) (y := γ 0) (htar 0)
        (hBm 0) (hBm 0)
      let G : Isotopy M M := ⟨Homeomorph.refl _, fun _ => rfl⟩
      have hGs : ∀ u x, G.slice u x = x := fun _ _ => rfl
      have hG0 : G.slice 0 = Homeomorph.refl M := Homeomorph.ext (hGs 0)
      have hGsm : G.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M)
          (DiffStructure.ofChartedSpace 𝓘(ℝ, EM) M) :=
        Isotopy.isSmooth_of_contMDiff G contMDiff_id contMDiff_id
      have hGc : IsCompact G.support := by
        have e : G.support = ∅ := by
          refine closure_empty_iff _ |>.mpr ?_
          exact eq_empty_of_forall_notMem fun x ⟨u, hu⟩ => hu (hGs u x)
        rw [e]
        exact isCompact_empty
      have h1 : γ (t 0) = z₀ := by rw [ht0, γ.source]
      refine ⟨G, hGsm, hG0, hGc, fun u x _ => hGs u x, (hGs 1 z₀).trans h1.symm,
        (Path.refl (γ 0)).cast rfl (congrArg γ ht0), fun u => γ.source, ?_⟩
      have e : (Path.refl (γ 0)).cast rfl (congrArg γ ht0) = γ.subpath 0 (t 0) := by
        refine Path.ext (funext fun u => ?_)
        change γ 0 = γ (Set.Icc.convexComb 0 (t 0) u)
        rw [ht0, Set.Icc.convexComb_eq]
      rw [e]
    | succ n ih =>
      obtain ⟨F, hF, hF0, hFc, hFC, hF1, τ, hτ, hτh⟩ := ih
      obtain ⟨s, hs⟩ := htc n
      have hmem : ∀ u ∈ Icc (t n) (t (n + 1)), γ u ∈ B s := fun u hu => hs hu
      have hle : t n ≤ t (n + 1) := htm n.le_succ
      obtain ⟨G, hG, hG0, hGc, hGs, hG1⟩ := exists_stepPush (EM := EM) (y := γ s) (htar s)
        (hmem _ (left_mem_Icc.mpr hle)) (hmem _ (right_mem_Icc.mpr hle))
      have hGfix : ∀ u, ∀ x ∉ B s, G.slice u x = x := by
        intro u x hx
        by_contra hne
        refine hx (hGs (subset_closure ⟨u, ?_⟩))
        rw [hG0]
        exact hne
      have hH := Isotopy.isCompact_support_comp F G hF0 hG0 hFc hGc
      refine ⟨F.comp G, Isotopy.isSmooth_comp F G hF hG, hH.1, hH.2, fun u x hx => ?_, ?_, ?_⟩
      · rw [Isotopy.comp_slice, hFC u x hx]
        exact hGfix u x fun hxB => disjoint_left.mp (hdisj s) hxB hx
      · rw [Isotopy.comp_slice, hF1, hG1]
      · have hGj : Continuous fun z : I × M => G.slice z.1 z.2 :=
          continuous_snd.comp G.toHomeomorph.continuous
        have hG00 : ∀ x, G.slice 0 x = x := fun x => by
          rw [hG0]
          rfl
        let μ : Path (γ (t n)) (γ (t (n + 1))) :=
          { toFun := fun u => G.slice u (γ (t n))
            continuous_toFun := hGj.comp (continuous_id.prodMk continuous_const)
            source' := hG00 _
            target' := hG1 }
        let κ : Path (γ 0) (γ (t (n + 1))) :=
          { toFun := fun u => G.slice u (τ u)
            continuous_toFun := hGj.comp (continuous_id.prodMk τ.continuous)
            source' := by
              rw [hG00, τ.source]
            target' := by
              rw [τ.target, hG1] }
        have hμB : ∀ u, μ u ∈ B s := by
          intro u
          by_contra hc
          have h₁ : G.slice u (μ u) = μ u := hGfix u _ hc
          have h₂ : μ u = G.slice u (γ (t n)) := rfl
          have h₃ : μ u = γ (t n) := (G.slice u).injective (h₁.trans h₂)
          refine hc ?_
          rw [h₃]
          exact hmem _ (left_mem_Icc.mpr hle)
        have hsub : ∀ u, γ.subpath (t n) (t (n + 1)) u ∈ B s := by
          intro u
          refine hmem _ ?_
          have h₁ := Set.Icc.le_convexComb hle u
          have h₂ := Set.Icc.convexComb_le hle u
          exact ⟨h₁, h₂⟩
        have hμh : μ.Homotopic (γ.subpath (t n) (t (n + 1))) :=
          homotopic_of_mem_chartBall (EM := EM) (htar s) μ _ hμB hsub
        have hκ : κ.Homotopic (τ.trans μ) := by
          let d : Path (0 : I) 1 :=
            { toFun := fun u => u
              continuous_toFun := continuous_id
              source' := rfl
              target' := rfl }
          have hsq : Path.Homotopic (((Path.refl (0 : I)).prod d).trans (d.prod (Path.refl 1)))
              (d.prod d) := by
            rw [Path.trans_prod_eq_prod_trans]
            have l₁ : Path.Homotopic ((Path.refl (0 : I)).trans d) d := ⟨Path.Homotopy.reflTrans _⟩
            have l₂ : Path.Homotopic (d.trans (Path.refl (1 : I))) d := ⟨Path.Homotopy.transRefl _⟩
            obtain ⟨p₁⟩ := l₁
            obtain ⟨p₂⟩ := l₂
            exact ⟨Path.Homotopic.prodHomotopy p₁ p₂⟩
          have hKc : Continuous fun z : I × I => G.slice z.1 (τ z.2) :=
            hGj.comp (continuous_fst.prodMk (τ.continuous.comp continuous_snd))
          set K : C(I × I, M) := ⟨_, hKc⟩ with hK
          have hm := hsq.map K
          have h0 : K (0, 0) = γ 0 := by
            change G.slice 0 (τ 0) = γ 0
            rw [hG00, τ.source]
          have h1 : K (1, 1) = γ (t (n + 1)) := by
            change G.slice 1 (τ 1) = _
            rw [τ.target, hG1]
          have l : (((Path.refl (0 : I)).prod d).trans (d.prod (Path.refl 1))).map K.continuous =
              (τ.trans μ).cast h0 h1 := by
            rw [Path.map_trans]
            refine Path.ext (funext fun u => ?_)
            simp only [Path.cast_coe, Path.trans_apply]
            split_ifs
            · exact hG00 _
            · exact congrArg (G.slice _) τ.target
          have r : (d.prod d).map K.continuous = κ.cast h0 h1 := Path.ext (funext fun _ => rfl)
          rw [l, r] at hm
          exact Path.Homotopic.symm hm
        refine ⟨κ, fun u => ?_, ?_⟩
        · change G.slice u (τ u) = (F.comp G).slice u z₀
          rw [Isotopy.comp_slice, hτ]
        · refine hκ.trans ((hτh.hcomp hμh).trans ?_)
          exact ⟨Path.Homotopy.subpathTransSubpath γ 0 (t n) (t (n + 1))⟩
  obtain ⟨F, hF, hF0, hFc, hFC, hF1, τ, hτ, hτh⟩ := main N
  have h1 : γ (t N) = z₁ := by rw [hN N le_rfl, γ.target]
  refine ⟨F, hF, hF0, hFc, hFC, hF1.trans h1, τ.cast γ.source.symm h1.symm, hτ, ?_⟩
  have e : γ = (γ.subpath 0 (t N)).cast γ.source.symm h1.symm := by
    refine Path.ext (funext fun u => ?_)
    change γ u = γ (Set.Icc.convexComb 0 (t N) u)
    rw [hN N le_rfl]
    congr 1
    refine Subtype.ext ?_
    simp [Set.Icc.convexComb]
  conv_rhs => rw [e]
  exact hτh.pathCast _ _

end Novikov.SmoothCobordism.HandleSlide
