module

public import Novikov.ClosedFundamentalClass

@[expose] public section

noncomputable section

open Set Function Metric Topology CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.WallSurgery.Tori

theorem natAbs_apply_eq {A : Type*} [AddCommGroup A] [Module ℤ A] (e e' : A ≃ₗ[ℤ] ℤ) (a : A) :
    (e a).natAbs = (e' a).natAbs := by
  set g : ℤ ≃ₗ[ℤ] ℤ := e.symm.trans e' with hg
  have value : ∀ n : ℤ, g n = n * g 1 := by
    intro n
    have h := g.map_smul n 1
    rwa [smul_eq_mul, smul_eq_mul, mul_one] at h
  have unit : IsUnit (g 1) := by
    refine IsUnit.of_mul_eq_one (g.symm 1) ?_
    have h := value (g.symm 1)
    rw [g.apply_symm_apply] at h
    rw [mul_comm]
    exact h.symm
  have e1 : e' a = e a * g 1 := by
    rw [← value, hg]
    change e' a = e' (e.symm (e a))
    rw [e.symm_apply_apply]
  rw [e1, Int.natAbs_mul, Int.natAbs_of_isUnit unit, mul_one]

def supportRestriction (N : TopCat.{0}) (d : ℕ) {K L : Set N} (h : K ⊆ L) :
    HomologyWithSupports.Cycles.singularHomologyWithSupport N L d ⟶
      HomologyWithSupports.Cycles.singularHomologyWithSupport N K d :=
  LocalHomology.Cycles.relativeSingularHomologyMap (𝟙 N)
    (show Set.MapsTo (𝟙 N) Lᶜ Kᶜ from fun _ hx hK => hx (h hK)) d

theorem supportRestriction_toPoint (N : TopCat.{0}) (d : ℕ) {K L : Set N} (h : K ⊆ L) (x : N)
    (hx : x ∈ K) (a : HomologyWithSupports.Cycles.singularHomologyWithSupport N L d) :
    LocalHomologyPresheaf.Cycles.localHomologyToPoint N K x hx d (supportRestriction N d h a) =
      LocalHomologyPresheaf.Cycles.localHomologyToPoint N L x (h hx) d a := by
  unfold supportRestriction LocalHomologyPresheaf.Cycles.localHomologyToPoint
  refine Eq.trans (ConcreteCategory.congr_hom
    (LocalHomology.Cycles.relativeSingularHomologyMap_comp (𝟙 N) (𝟙 N) _ _ d) a) ?_
  rfl

theorem iso_trans_toLinearEquiv_of_eq {A B C : ModuleCat.{0} ℤ} (f : A ≅ B) (g : B ≅ C) (a : A)
    (c : C) (h : a = f.inv (g.inv c)) : (f ≪≫ g).toLinearEquiv a = c := by
  subst h
  exact ConcreteCategory.congr_hom (f ≪≫ g).inv_hom_id c

theorem exists_centeredChart_ball {d : ℕ} (N : TopCat.{0}) [ChartedSpace (Fin d → ℝ) N]
    (x : N) : ∃ (e : OpenPartialHomeomorph N (TopCat.of (Fin d → ℝ))) (r : ℝ), 0 < r ∧
      x ∈ e.source ∧ e x = (0 : Fin d → ℝ) ∧ closedBall (0 : Fin d → ℝ) r ⊆ e.target := by
  have hxe : x ∈ (centeredChart d (chartAt (Fin d → ℝ) x) x).source :=
    mem_chart_source (Fin d → ℝ) x
  have ex : centeredChart d (chartAt (Fin d → ℝ) x) x x = 0 := centeredChart_at_point d _ x
  have t0 : (0 : Fin d → ℝ) ∈ (centeredChart d (chartAt (Fin d → ℝ) x) x).target :=
    ex ▸ (centeredChart d (chartAt (Fin d → ℝ) x) x).map_source hxe
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((centeredChart d (chartAt (Fin d → ℝ) x) x).open_target.mem_nhds t0)
  exact ⟨centeredChart d (chartAt (Fin d → ℝ) x) x, r, hr, hxe, ex, sub⟩

theorem nonempty_closedBall_supportIso (d : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (S : Set (Fin d → ℝ)) (hS : S = closedBall 0 r) :
    Nonempty (HomologyWithSupports.Cycles.singularHomologyWithSupport
      (TopCat.of (Fin d → ℝ)) S d ≅ ModuleCat.of ℤ ℤ) := by
  subst hS
  exact ⟨ClosedBall.Cycles.realClosedBallTopHomologyIso d r hr⟩

theorem nonempty_chart_supportIso {d : ℕ} {N : TopCat.{0}} [T2Space N]
    (e : OpenPartialHomeomorph N (TopCat.of (Fin d → ℝ))) (K : Set N) (Kc : IsCompact K)
    (Ks : K ⊆ e.source) (r : ℝ) (hr : 0 ≤ r)
    (image : (e '' K : Set (Fin d → ℝ)) = closedBall 0 r) :
    Nonempty (HomologyWithSupports.Cycles.singularHomologyWithSupport N K d ≅
      ModuleCat.of ℤ ℤ) := by
  obtain ⟨i⟩ := nonempty_closedBall_supportIso d r hr _ image
  exact ⟨CompactSupportCharts.Cycles.compactSupportChartHomologyIso
    (Y := TopCat.of (Fin d → ℝ)) e K Kc Ks d ≪≫ i⟩

theorem exists_chart_generator {d : ℕ} {N : TopCat.{0}} [T2Space N]
    (e : OpenPartialHomeomorph N (TopCat.of (Fin d → ℝ))) (K : Set N) (Kc : IsCompact K)
    (Ks : K ⊆ e.source) (y : N) (hy : y ∈ K) :
    ∃ f : LocalHomology.Cycles.localSingularHomology N y d ≃ₗ[ℤ] ℤ,
      f (LocalHomologyPresheaf.Cycles.localHomologyToPoint N K y hy d
        (ManifoldCompactSupport.Cycles.realChartCompactSupportClass d (X := N) e K Kc Ks)) = 1 := by
  have h₁ := ManifoldCompactSupport.Cycles.realChartCompactSupportClass_atPoint d (X := N) e K
    Kc Ks y hy
  have h₂ := chartLocalClass_eq_coordinate d (M := N) e y (Ks hy)
  unfold chartLocalClass at h₂
  exact ⟨(chartIso d (M := N) e y (Ks hy) d ≪≫
    RealLocalHomology.Cycles.topIso d).toLinearEquiv,
    iso_trans_toLinearEquiv_of_eq (chartIso d (M := N) e y (Ks hy) d)
      (RealLocalHomology.Cycles.topIso d) _ (1 : ℤ) (h₁.trans h₂.symm)⟩

theorem exists_chart_compactSupportClass {d : ℕ} (N : TopCat.{0}) [T2Space N]
    [ChartedSpace (Fin d → ℝ) N] (x : N) :
    ∃ (V K : Set N), V ∈ 𝓝 x ∧ V ⊆ K ∧ IsCompact K ∧
      Nonempty (HomologyWithSupports.Cycles.singularHomologyWithSupport N K d ≅ ModuleCat.of ℤ ℤ) ∧
      ∃ β : HomologyWithSupports.Cycles.singularHomologyWithSupport N K d,
        ∀ y (hy : y ∈ K), ∃ f : LocalHomology.Cycles.localSingularHomology N y d ≃ₗ[ℤ] ℤ,
          f (LocalHomologyPresheaf.Cycles.localHomologyToPoint N K y hy d β) = 1 := by
  obtain ⟨e, r, hr, hxe, ex, sub⟩ := exists_centeredChart_ball (d := d) N x
  obtain ⟨K, hK⟩ : ∃ K : Set N, K = e.symm '' closedBall (0 : Fin d → ℝ) r := ⟨_, rfl⟩
  have Kc : IsCompact K := by
    rw [hK]
    exact (isCompact_closedBall (0 : Fin d → ℝ) r).image_of_continuousOn
      (e.continuousOn_symm.mono sub)
  have Ks : K ⊆ e.source := by
    rw [hK]
    rintro _ ⟨w, hw, rfl⟩
    exact e.map_target (sub hw)
  have image : (e '' K : Set (Fin d → ℝ)) = closedBall 0 r := by
    rw [hK, image_image]
    exact Eq.trans (image_congr fun w hw => e.right_inv (sub hw)) (image_id' _)
  have Vn : e.source ∩ e ⁻¹' (show Set (TopCat.of (Fin d → ℝ)) from ball (0 : Fin d → ℝ) r) ∈
      𝓝 x := by
    refine Filter.inter_mem (e.open_source.mem_nhds hxe) ?_
    refine (e.continuousAt hxe).preimage_mem_nhds ?_
    rw [ex]
    exact ball_mem_nhds (0 : Fin d → ℝ) hr
  have VK : e.source ∩ e ⁻¹' (show Set (TopCat.of (Fin d → ℝ)) from ball (0 : Fin d → ℝ) r) ⊆
      K := fun y hy => by
    rw [hK]
    exact ⟨e y, ball_subset_closedBall hy.2, e.left_inv hy.1⟩
  exact ⟨_, K, Vn, VK, Kc, nonempty_chart_supportIso e K Kc Ks r hr.le image,
    ManifoldCompactSupport.Cycles.realChartCompactSupportClass d (X := N) e K Kc Ks,
    fun y hy => exists_chart_generator e K Kc Ks y hy⟩

theorem injective_relativeProjection (N : TopCat.{0}) (d : ℕ) (s : Set N) (hs : s = ∅) :
    Injective (HomologicalComplex.homologyMap
      (LocalHomology.Cycles.relativeChainProjection N s) d) := by
  subst hs
  exact (ConcreteCategory.bijective_of_isIso
    (Point.Cycles.relativeEmptyHomologyIso N d).inv).1

theorem exists_integralFundamentalClass_of_homotopyEquiv {d : ℕ}
    (X : ClosedOrientedManifold.{0} d) (N : TopCat.{0}) [T2Space N] [CompactSpace N]
    [ChartedSpace (Fin d → ℝ) N] [ConnectedSpace N] (h : ContinuousMap.HomotopyEquiv N X.space) :
    ∃ z : integralHomology N d,
      (∀ x : N, ∃ e : localIntegralHomology N x d ≃ₗ[ℤ] ℤ,
        e (localIntegralHomologyMap N x d z) = 1) ∧
      integralHomologyMap (TopCat.ofHom h.toFun) d z = X.fundamentalClass := by
  set z := integralHomologyMap (TopCat.ofHom h.invFun) d X.fundamentalClass with hz
  have push : integralHomologyMap (TopCat.ofHom h.toFun) d z = X.fundamentalClass := by
    obtain ⟨H⟩ := h.right_inv
    set F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
      integralCoefficient with hF
    have e : F.map (TopCat.ofHom h.invFun ≫ TopCat.ofHom h.toFun) = F.map (𝟙 X.space) :=
      TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (C := ModuleCat.{0} ℤ) (f := TopCat.ofHom h.invFun ≫ TopCat.ofHom h.toFun)
        (g := 𝟙 X.space) H integralCoefficient d
    rw [F.map_comp, F.map_id] at e
    exact ConcreteCategory.congr_hom e X.fundamentalClass
  refine ⟨z, ?_, push⟩
  set b : (LocalHomology.Cycles.integralSingularChains N).homology d :=
    HomologicalComplex.homologyMap (RealLocalHomology.Cycles.coefficientIso.inv.app N) d z with hb
  have hzb : HomologicalComplex.homologyMap
      (RealLocalHomology.Cycles.coefficientIso.hom.app N) d b = z := by
    have e : HomologicalComplex.homologyMap (RealLocalHomology.Cycles.coefficientIso.inv.app N) d ≫
        HomologicalComplex.homologyMap (RealLocalHomology.Cycles.coefficientIso.hom.app N) d =
          𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id_app,
        HomologicalComplex.homologyMap_id]
    exact ConcreteCategory.congr_hom e z
  set a : HomologyWithSupports.Cycles.singularHomologyWithSupport N (univ : Set N) d :=
    HomologicalComplex.homologyMap
      (LocalHomology.Cycles.relativeChainProjection N (univ : Set N)ᶜ) d b with ha
  have locz : ∀ x : N, localIntegralHomologyMap N x d z =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) d).mapIso
        (RealLocalHomology.Cycles.localChainsIso N x)).hom
        (LocalHomologyPresheaf.Cycles.localHomologyToPoint N univ x (mem_univ x) d a) := by
    intro x
    have hchain : RealLocalHomology.Cycles.coefficientIso.hom.app N ≫
        cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion N x)) =
        (LocalHomology.Cycles.relativeChainProjection N (univ : Set N)ᶜ ≫
          LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint N univ x (mem_univ x)) ≫
            (RealLocalHomology.Cycles.localChainsIso N x).hom := by
      rw [LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint_projection]
      exact (cokernel.π_desc _ _ _).symm
    have hh := congrArg (fun f => HomologicalComplex.homologyMap f d) hchain
    have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
      (RealLocalHomology.Cycles.coefficientIso.hom.app N)
      (cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion N x))) d) b
    have h₂ := ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
      (LocalHomology.Cycles.relativeChainProjection N (univ : Set N)ᶜ ≫
        LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint N univ x (mem_univ x))
      (RealLocalHomology.Cycles.localChainsIso N x).hom d) b
    have h₃ := ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
      (LocalHomology.Cycles.relativeChainProjection N (univ : Set N)ᶜ)
      (LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint N univ x (mem_univ x)) d) b
    conv_lhs => rw [← hzb]
    exact h₁.symm.trans ((ConcreteCategory.congr_hom hh b).trans (h₂.trans
      (congrArg _ h₃)))
  let q (x : N) := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ)
    d).mapIso (RealLocalHomology.Cycles.localChainsIso N x))
  let zloc (x : N) := LocalHomologyPresheaf.Cycles.localHomologyToPoint N univ x (mem_univ x) d a
  let ε (x : N) : LocalHomology.Cycles.localSingularHomology N x d ≃ₗ[ℤ] ℤ :=
    (chartIso d (chartAt (Fin d → ℝ) x) x (mem_chart_source (Fin d → ℝ) x) d ≪≫
      RealLocalHomology.Cycles.topIso d).toLinearEquiv
  let ν (x : N) : ℕ := (ε x (zloc x)).natAbs
  have chart : ∀ x : N, ∃ (V : Set N) (K : Set N), V ∈ 𝓝 x ∧ V ⊆ K ∧ IsCompact K ∧
      ∃ β : HomologyWithSupports.Cycles.singularHomologyWithSupport N K d, ∃ m : ℤ,
        ∀ y (hy : y ∈ K), zloc y =
            m • LocalHomologyPresheaf.Cycles.localHomologyToPoint N K y hy d β ∧
          ∃ f : LocalHomology.Cycles.localSingularHomology N y d ≃ₗ[ℤ] ℤ,
            f (LocalHomologyPresheaf.Cycles.localHomologyToPoint N K y hy d β) = 1 := by
    intro x
    obtain ⟨V, K, Vn, VK, Kc, ⟨i⟩, β, gen⟩ := exists_chart_compactSupportClass (d := d) N x
    have xK : x ∈ K := VK (mem_of_mem_nhds Vn)
    set φ := i.toLinearEquiv with hφ
    obtain ⟨f, hf⟩ := gen x xK
    have unit : IsUnit (φ β : ℤ) := by
      have e1 : β = (φ β : ℤ) • φ.symm (1 : ℤ) := by
        refine φ.injective ?_
        rw [map_zsmul, φ.apply_symm_apply]
        exact (mul_one (φ β : ℤ)).symm
      have e2 := congrArg (fun w => f (LocalHomologyPresheaf.Cycles.localHomologyToPoint N K x xK d
        w)) e1
      simp only [map_zsmul, hf, smul_eq_mul] at e2
      exact IsUnit.of_mul_eq_one _ e2.symm
    set aK := supportRestriction N d (subset_univ K) a with haK
    have aKβ : aK = ((φ aK : ℤ) * (φ β : ℤ)) • β := by
      apply φ.injective
      rw [map_zsmul]
      change (φ aK : ℤ) = ((φ aK : ℤ) * (φ β : ℤ)) * (φ β : ℤ)
      rw [mul_assoc, Int.isUnit_mul_self unit, mul_one]
    refine ⟨V, K, Vn, VK, Kc, β, (φ aK : ℤ) * (φ β : ℤ), fun y hy => ⟨?_, gen y hy⟩⟩
    have h := supportRestriction_toPoint N d (subset_univ K) y hy a
    rw [← haK, aKβ, map_zsmul] at h
    exact h.symm
  have coefficient : ∀ x : N, ∃ V ∈ 𝓝 x, ∀ y ∈ V, ν y = ν x := by
    intro x
    obtain ⟨V, K, Vn, VK, _, β, m, hm⟩ := chart x
    refine ⟨V, Vn, fun y hy => ?_⟩
    have value : ∀ w ∈ K, ν w = m.natAbs := by
      intro w hw
      obtain ⟨e, f, hf⟩ := hm w hw
      change (ε w (zloc w)).natAbs = _
      rw [natAbs_apply_eq (ε w) f, e, map_zsmul, hf, smul_eq_mul, mul_one]
    rw [value y (VK hy), value x (VK (mem_of_mem_nhds Vn))]
  obtain ⟨x₀⟩ : Nonempty N := inferInstance
  have const : ∀ x, ν x = ν x₀ := by
    have lc : IsLocallyConstant ν := (IsLocallyConstant.iff_eventually_eq ν).mpr fun x => by
      obtain ⟨V, Vn, h⟩ := coefficient x
      exact Filter.eventually_of_mem Vn h
    exact fun x => lc.apply_eq_of_preconnectedSpace x x₀
  set ν₀ := ν x₀ with hν
  have X0 : ∀ x : X.space, ∀ (k : ℕ) (w : integralHomology X.space d),
      (k : ℤ) • w = X.fundamentalClass → k = 1 := by
    intro x k w hw
    obtain ⟨f, hf⟩ := X.localOrientation x
    have e := congrArg (fun u => f (localIntegralHomologyMap X.space x d u)) hw
    simp only [map_zsmul, hf, smul_eq_mul] at e
    have u : IsUnit (k : ℤ) := IsUnit.of_mul_eq_one _ e
    have := Int.isUnit_iff.mp u
    omega
  have ν0 : ν₀ ≠ 0 := by
    intro c
    have za : a = 0 := by
      refine ManifoldCompactSupport.Cycles.realManifold_compactSupport_point_ext d (M := N)
        univ isCompact_univ fun x hx => ?_
      rw [map_zero]
      have h0 : ν x = 0 := (const x).trans c
      exact (ε x).injective ((Int.natAbs_eq_zero.mp h0).trans (map_zero (ε x)).symm)
    have zz : ∀ x, localIntegralHomologyMap N x d z = 0 := by
      intro x
      rw [locz x, za, map_zero]
      exact map_zero (q x).hom.hom
    have bz : z = 0 := by
      have b0 : b = 0 := by
        have inj : Injective (HomologicalComplex.homologyMap
            (LocalHomology.Cycles.relativeChainProjection N (univ : Set N)ᶜ) d) := by
          exact injective_relativeProjection N d _ compl_univ
        exact inj (za.trans (map_zero _).symm)
      rw [← hzb, b0]
      exact map_zero _
    obtain ⟨y⟩ : Nonempty X.space := ⟨h.toFun x₀⟩
    have := X0 y 2 0 (by
      rw [← push, bz, map_zero]
      exact zsmul_zero ((2 : ℕ) : ℤ))
    omega
  have gen : ∀ x, ∃ g : LocalHomology.Cycles.localSingularHomology N x d,
      zloc x = (ν₀ : ℤ) • g ∧ ∃ f : LocalHomology.Cycles.localSingularHomology N x d ≃ₗ[ℤ] ℤ,
        f g = 1 := by
    intro x
    have h : (ε x (zloc x)).natAbs = ν₀ := const x
    obtain ⟨s, hs, es⟩ : ∃ s : ℤ, s * s = 1 ∧ ε x (zloc x) = (ν₀ : ℤ) * s := by
      rcases Int.natAbs_eq (ε x (zloc x)) with c | c
      · exact ⟨1, one_mul 1, by rw [mul_one, ← h]; exact c⟩
      · exact ⟨-1, by norm_num, by rw [mul_neg_one, ← h]; exact c⟩
    refine ⟨s • (ε x).symm 1, (ε x).injective ?_,
      (ε x).trans (LinearEquiv.smulOfUnit (IsUnit.of_mul_eq_one s hs).unit), ?_⟩
    · rw [es, map_zsmul, map_zsmul, LinearEquiv.apply_symm_apply]
      simp
    · change s • ε x (s • (ε x).symm 1) = 1
      rw [map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul, mul_one, hs]
  choose g hg fg using gen
  have compatible : ∀ x : N, ∃ V ∈ 𝓝 x, ∀ C ⊆ V, IsCompact C →
      ∃ w : HomologyWithSupports.Cycles.singularHomologyWithSupport N C d,
        ∀ y (hy : y ∈ C), LocalHomologyPresheaf.Cycles.localHomologyToPoint N C y hy d w = g y := by
    intro x
    obtain ⟨V, K, Vn, VK, _, β, m, hm⟩ := chart x
    have xK : x ∈ K := VK (mem_of_mem_nhds Vn)
    obtain ⟨s, hs⟩ : ∃ s : ℤ, m = (ν₀ : ℤ) * s ∧ s * s = 1 := by
      obtain ⟨e, f, hf⟩ := hm x xK
      have h : m.natAbs = ν₀ := by
        have h := const x
        change (ε x (zloc x)).natAbs = ν₀ at h
        rwa [natAbs_apply_eq (ε x) f, e, map_zsmul, hf, smul_eq_mul, mul_one] at h
      rcases Int.natAbs_eq m with c | c
      · exact ⟨1, by rw [mul_one, ← h]; exact c, one_mul 1⟩
      · exact ⟨-1, by rw [mul_neg_one, ← h]; exact c, by norm_num⟩
    refine ⟨V, Vn, fun C hC _ => ⟨s • supportRestriction N d (hC.trans VK) β, fun y hy => ?_⟩⟩
    have yK : y ∈ K := VK (hC hy)
    obtain ⟨e, f, hf⟩ := hm y yK
    rw [map_zsmul, supportRestriction_toPoint N d (hC.trans VK) y hy]
    have e' : (ν₀ : ℤ) • (s • LocalHomologyPresheaf.Cycles.localHomologyToPoint N K y yK d β) =
        (ν₀ : ℤ) • g y := by
      rw [smul_smul, ← hs.1, ← e, hg y]
    refine f.injective ?_
    have h := congrArg f e'
    rw [map_zsmul, map_zsmul f (ν₀ : ℤ)] at h
    exact smul_right_injective ℤ (Int.natCast_ne_zero.mpr ν0) h
  obtain ⟨w, hw, -⟩ := existsUnique_fundamentalClass_of_compatible d (M := N) g compatible
    univ isCompact_univ
  have aw : a = (ν₀ : ℤ) • w := by
    refine ManifoldCompactSupport.Cycles.realManifold_compactSupport_point_ext d (M := N)
      univ isCompact_univ fun x hx => ?_
    rw [map_zsmul, hw x hx]
    exact hg x
  have one : ν₀ = 1 := by
    obtain ⟨b', hb'⟩ := exists_integralClass_of_supportedOnUniv N d w
    set z' : integralHomology N d := HomologicalComplex.homologyMap
      (RealLocalHomology.Cycles.coefficientIso.hom.app N) d b' with hz'
    have zz : z = (ν₀ : ℤ) • z' := by
      have bb : b = (ν₀ : ℤ) • b' := by
        have inj : Injective (HomologicalComplex.homologyMap
            (LocalHomology.Cycles.relativeChainProjection N (univ : Set N)ᶜ) d) :=
          injective_relativeProjection N d _ compl_univ
        refine inj ?_
        rw [map_zsmul]
        exact aw.trans (congrArg _ hb'.symm)
      rw [← hzb, bb, map_zsmul]
      rfl
    refine X0 (h.toFun x₀) ν₀ (integralHomologyMap (TopCat.ofHom h.toFun) d z') ?_
    rw [← map_zsmul, ← zz, push]
  intro x
  obtain ⟨f, hf⟩ := fg x
  refine ⟨(q x).symm.toLinearEquiv.trans f, ?_⟩
  have e : localIntegralHomologyMap N x d z = (q x).hom (g x) := by
    rw [locz x]
    refine congrArg _ ?_
    change zloc x = g x
    rw [hg x, one, Nat.cast_one, one_smul]
  change f ((q x).inv (localIntegralHomologyMap N x d z)) = 1
  rw [e]
  have h : (q x).inv ((q x).hom (g x)) = g x :=
    ConcreteCategory.congr_hom (q x).hom_inv_id (g x)
  rw [h, hf]

end Novikov.WallSurgery.Tori
