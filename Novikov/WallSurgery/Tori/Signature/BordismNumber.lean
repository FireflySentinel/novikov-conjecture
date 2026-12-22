module

public import Novikov.WallSurgery.Tori.Signature.Bordism
public import Novikov.WallSurgery.Tori.Signature.SurgerySide
public import Novikov.WallSurgery.Tori.Signature.SurgeryGlobal
public import Novikov.WallSurgery.Tori.Signature.SurgeryCupNumber

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

attribute [local instance] ClosedOrientedManifold.charts

open PontryaginDef

variable {d r q : ℕ}

theorem integralHomologyMap_fundamentalClass_surgery (hd : d = r + q) (hq : 0 < q)
    (X P Y : ClosedOrientedManifold.{0} d) {V : TopCat.{0}} (a : X.space ⟶ V) (b : P.space ⟶ V)
    (c : Y.space ⟶ V) (j : C(Torus r × EuclideanSpace ℝ (Fin q), X.space))
    (hj : IsOpenEmbedding j) (p : C(Torus r × EuclideanSpace ℝ (Fin q), P.space))
    (hp : IsOpenEmbedding p) (eX : C(boxComplement X j, Y.space)) (heX : IsOpenEmbedding eX)
    (eP : C(boxComplement P p, Y.space)) (heP : IsOpenEmbedding eP)
    (cover : range eX ∪ range eP = univ)
    (overlap : ∀ u v, eX u = eP v ↔ ∃ t w, 1 < ‖w‖ ∧ ‖w‖ < 2 ∧ u.1 = j (t, w) ∧
      v.1 = p (t, (2 / ‖w‖ ^ 2) • w))
    (glue : ∀ t w, ‖w‖ ≤ 2 → a (j (t, w)) = b (p (t, w)))
    (cX : ∀ u : boxComplement X j, u.1 ∉ openBox X j 2 → c (eX u) = a u.1)
    (cXneck : ∀ (u : boxComplement X j) t w, u.1 = j (t, w) → ‖w‖ < 2 →
      c (eX u) = a (j (t, (2 / ‖w‖) • w)))
    (cP : ∀ v : boxComplement P p, v.1 ∉ openBox P p 2 → c (eP v) = b v.1)
    (cPneck : ∀ (v : boxComplement P p) t w, v.1 = p (t, w) → ‖w‖ < 2 →
      c (eP v) = b (p (t, (2 / ‖w‖) • w)))
    (ε : ℤˣ)
    (oX : ∀ u : boxComplement X j, u.1 ∉ openBox X j 2 → PreservesPointClass X Y eX heX.injective u 1)
    (oP : ∀ v : boxComplement P p, v.1 ∉ openBox P p 2 →
      PreservesPointClass P Y eP heP.injective v ε) :
    integralHomologyMap c d Y.fundamentalClass =
      integralHomologyMap a d X.fundamentalClass +
        (ε : ℤ) • integralHomologyMap b d P.fundamentalClass := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have := X.hausdorff
  have := P.hausdorff
  have := Y.hausdorff
  have := Y.compact
  have rep (M : ClosedOrientedManifold.{0} (m + 1)) :
      ∃ (z : Chains ℤ M.space (m + 1)) (hz : z ∈ (singularComplex ℤ M.space).cycles (m + 1)),
        (singularComplex ℤ M.space).cycleClass z hz =
          integralAbsoluteHomologyEquiv M.space (m + 1) M.fundamentalClass :=
    (singularComplex ℤ M.space).exists_representative (m + 1) _
  obtain ⟨z, hz, hzc⟩ := rep X
  obtain ⟨w, hw, hwc⟩ := rep P
  obtain ⟨y, hy, hyc⟩ := rep Y
  obtain ⟨sX, τX, αX, hsX, hlX, hαX, hdX, hcX⟩ :=
    exists_surgerySide X Y a c j hj eX heX cX cXneck 1 oX z hz hzc y hy hyc
  obtain ⟨sP, τP, αP, hsP, hlP, hαP, hdP, hcP⟩ :=
    exists_surgerySide P Y b c p hp eP heP cP cPneck (ε : ℤ) oP w hw hwc y hy hyc
  let ι : C(Torus r × neck q, Torus r × neck q) :=
    ⟨fun x => (x.1, ⟨(2 / ‖x.2.1‖ ^ 2) • x.2.1, by
      have h0 : 0 < ‖x.2.1‖ := zero_lt_one.trans x.2.2.1
      have e : ‖(2 / ‖x.2.1‖ ^ 2) • x.2.1‖ = 2 / ‖x.2.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
      exact ⟨e ▸ (one_lt_div h0).mpr x.2.2.2, e ▸ (div_lt_iff₀ h0).mpr (by linarith [x.2.2.1])⟩⟩), by
      refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
      refine (continuous_const.div ((continuous_norm.comp
        (continuous_subtype_val.comp continuous_snd)).pow 2) fun x => ?_).smul
        (continuous_subtype_val.comp continuous_snd)
      exact pow_ne_zero 2 (zero_lt_one.trans x.2.2.1).ne'⟩
  have hισ : neckStretch.comp ι = neckStretch := by
    refine ContinuousMap.ext fun x => ?_
    refine Prod.ext rfl ?_
    have h0 : 0 < ‖x.2.1‖ := zero_lt_one.trans x.2.2.1
    have e : ‖(2 / ‖x.2.1‖ ^ 2) • x.2.1‖ = 2 / ‖x.2.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    change (2 / ‖(2 / ‖x.2.1‖ ^ 2) • x.2.1‖) • (2 / ‖x.2.1‖ ^ 2) • x.2.1 =
      (2 / ‖x.2.1‖) • x.2.1
    rw [e, smul_smul]
    congr 1
    field_simp
  let g : C(Torus r × neck q, Y.space) := eX.comp (neckBox j hj)
  have hg : IsOpenEmbedding g := heX.comp (isOpenEmbedding_neckBox j hj)
  have hPg : eP.comp (neckBox p hp) = g.comp ι := by
    refine ContinuousMap.ext fun x => Eq.symm ?_
    refine (overlap _ _).mpr ⟨x.1, (ι x).2.1, (ι x).2.2.1, (ι x).2.2.2, rfl, ?_⟩
    change p (x.1, x.2.1) = p (x.1, (2 / ‖(2 / ‖x.2.1‖ ^ 2) • x.2.1‖ ^ 2) •
      (2 / ‖x.2.1‖ ^ 2) • x.2.1)
    have h0 : 0 < ‖x.2.1‖ := zero_lt_one.trans x.2.2.1
    have e : ‖(2 / ‖x.2.1‖ ^ 2) • x.2.1‖ = 2 / ‖x.2.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    have one : 2 / (2 / ‖x.2.1‖) ^ 2 * (2 / ‖x.2.1‖ ^ 2) = 1 := by field_simp
    rw [e, smul_smul, one, one_smul]
  let u := push ℤ eX (m + 1) sX + (ε : ℤ) • push ℤ eP (m + 1) sP
  let τ := τX + (ε : ℤ) • push ℤ ι m τP
  have hdu : boundary ℤ m u = push ℤ g m τ := by
    have lX : boundary ℤ m (push ℤ eX (m + 1) sX) = push ℤ g m τX := by
      rw [← push_boundary, hsX, push_comp]
    have lP : boundary ℤ m (push ℤ eP (m + 1) sP) = push ℤ g m (push ℤ ι m τP) := by
      rw [← push_boundary, hsP, push_comp, hPg, push_comp]
    change boundary ℤ m (push ℤ eX (m + 1) sX + (ε : ℤ) • push ℤ eP (m + 1) sP) =
      push ℤ g m (τX + (ε : ℤ) • push ℤ ι m τP)
    rw [map_add, map_zsmul, lX, lP, map_add, map_zsmul]
  have εε : (ε : ℤ) * (ε : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hyd : boundary ℤ m y = 0 := hy
  have hlocal : ∀ x ∉ range g, y - u ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔
      supportedIn ℤ ({x}ᶜ : Set Y.space) (m + 1) := by
    intro x hx
    suffices h : u - y ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔
        supportedIn ℤ ({x}ᶜ : Set Y.space) (m + 1) by
      rw [← neg_sub]
      exact Submodule.neg_mem _ h
    have hx' : x ∈ range eX ∪ range eP := cover.symm ▸ mem_univ x
    rcases hx' with ⟨x', rfl⟩ | ⟨x', rfl⟩
    · have outer : x'.1 ∉ openBox X j 2 := by
        rintro ⟨⟨t, v⟩, hv, e⟩
        have h1 : 1 < ‖v‖ := by
          by_contra h
          exact x'.2 ⟨(t, v), ⟨mem_univ _, mem_closedBall_zero_iff.mpr (not_lt.mp h)⟩, e⟩
        exact hx ⟨(t, ⟨v, h1, mem_ball_zero_iff.mp hv.2⟩), congrArg eX (Subtype.ext e)⟩
      have other : push ℤ eP (m + 1) sP ∈ supportedIn ℤ ({eX x'}ᶜ : Set Y.space) (m + 1) := by
        refine push_supportedIn ℤ eP (A := univ)
          (show MapsTo eP univ ({eX x'}ᶜ : Set Y.space) from fun v _ h => ?_) (m + 1)
          (mem_supportedIn_univ sP)
        obtain ⟨t, v', h1, h2, e, -⟩ := (overlap x' v).mp h.symm
        exact outer ⟨(t, v'), ⟨mem_univ _, mem_ball_zero_iff.mpr h2⟩, e.symm⟩
      have e : u - y = (push ℤ eX (m + 1) sX - (1 : ℤ) • y) +
          (ε : ℤ) • push ℤ eP (m + 1) sP := by
        change push ℤ eX (m + 1) sX + (ε : ℤ) • push ℤ eP (m + 1) sP - y = _
        rw [one_zsmul]
        abel
      rw [e]
      exact Submodule.add_mem _ (hlX x' outer)
        (Submodule.mem_sup_right (Submodule.smul_of_tower_mem _ _ other))
    · have outer : x'.1 ∉ openBox P p 2 := by
        rintro ⟨⟨t, v⟩, hv, e⟩
        have h1 : 1 < ‖v‖ := by
          by_contra h
          exact x'.2 ⟨(t, v), ⟨mem_univ _, mem_closedBall_zero_iff.mpr (not_lt.mp h)⟩, e⟩
        let k : Torus r × neck q := (t, ⟨v, h1, mem_ball_zero_iff.mp hv.2⟩)
        have hk : neckBox p hp k = x' := Subtype.ext e
        exact hx ⟨ι k, (DFunLike.congr_fun hPg k).symm.trans (congrArg eP hk)⟩
      have other : push ℤ eX (m + 1) sX ∈ supportedIn ℤ ({eP x'}ᶜ : Set Y.space) (m + 1) := by
        refine push_supportedIn ℤ eX (A := univ)
          (show MapsTo eX univ ({eP x'}ᶜ : Set Y.space) from fun v _ h => ?_) (m + 1)
          (mem_supportedIn_univ sX)
        obtain ⟨t, v', h1, h2, -, e⟩ := (overlap v x').mp h
        have h0 : 0 < ‖v'‖ := zero_lt_one.trans h1
        have n : ‖(2 / ‖v'‖ ^ 2) • v'‖ = 2 / ‖v'‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          field_simp
        exact outer ⟨(t, (2 / ‖v'‖ ^ 2) • v'), ⟨mem_univ _, mem_ball_zero_iff.mpr
          (n ▸ (div_lt_iff₀ h0).mpr (by linarith))⟩, e.symm⟩
      have e : u - y = (ε : ℤ) • (push ℤ eP (m + 1) sP - (ε : ℤ) • y) +
          push ℤ eX (m + 1) sX := by
        change push ℤ eX (m + 1) sX + (ε : ℤ) • push ℤ eP (m + 1) sP - y = _
        rw [smul_sub, smul_smul, εε, one_zsmul]
        abel
      rw [e]
      exact Submodule.add_mem _ (Submodule.smul_of_tower_mem _ _ (hlP x' outer))
        (Submodule.mem_sup_right other)
  have hrel := mem_range_sup_of_forall_local (range g) hg.isOpen_range (y - u) (by
    rw [map_sub, hyd, zero_sub, hdu]
    exact Submodule.neg_mem _ (push_supportedIn ℤ g (A := univ) (fun k _ => mem_range_self k) m
      (mem_supportedIn_univ τ))) hlocal
  obtain ⟨_, ⟨β, rfl⟩, γ, hγ, hsum⟩ := Submodule.mem_sup.mp hrel
  have hγ' : γ ∈ supportedIn ℤ (g '' univ) (m + 1) := by rwa [image_univ]
  obtain ⟨γ₀, -, hγ₀⟩ := exists_push_eq g hg.isInducing univ hγ'
  have hdγ : boundary ℤ m γ₀ = -τ := by
    refine injective_push ℤ g hg.injective m ?_
    have l : push ℤ g m (boundary ℤ m γ₀) = boundary ℤ m γ := by
      rw [push_boundary, hγ₀]
    have dd : boundary ℤ m (boundary ℤ (m + 1) β) = 0 := (singularComplex ℤ Y.space).d_sq m β
    have e := congrArg (boundary ℤ m) hsum
    rw [map_add, map_sub, dd, zero_add, hyd, zero_sub, hdu] at e
    rw [l, map_neg]
    exact e
  let t := αX + (ε : ℤ) • αP + push ℤ neckStretch (m + 1) γ₀
  have hdt : boundary ℤ m t = 0 := by
    have l : boundary ℤ m (push ℤ neckStretch (m + 1) γ₀) =
        -(push ℤ neckStretch m τX + (ε : ℤ) • push ℤ neckStretch m τP) := by
      rw [← push_boundary, hdγ, map_neg]
      change -push ℤ neckStretch m (τX + (ε : ℤ) • push ℤ ι m τP) = _
      rw [map_add, map_zsmul, push_comp, hισ]
    change boundary ℤ m (αX + (ε : ℤ) • αP + push ℤ neckStretch (m + 1) γ₀) = 0
    rw [map_add, map_add, map_zsmul, hdX, hdP, l, add_neg_cancel]
  obtain ⟨σ, hσ⟩ := exists_boundary_torusBox (r := r) (q := q) m (by omega) t hdt
  have hneck : (c.hom.comp g) = (a.hom.comp j).comp neckStretch := by
    refine ContinuousMap.ext fun x => ?_
    exact cXneck (neckBox j hj x) x.1 x.2.1 rfl x.2.2.2
  have hab : push ℤ (b.hom.comp p) (m + 1) αP = push ℤ (a.hom.comp j) (m + 1) αP := by
    refine push_eq_of_eqOn _ _ (univ ×ˢ closedBall 0 2) (fun x hx => ?_) αP hαP
    exact (glue x.1 x.2 (mem_closedBall_zero_iff.mp hx.2)).symm
  obtain ⟨eX', heX'⟩ := hcX
  obtain ⟨eP', heP'⟩ := hcP
  have total : push ℤ c.hom (m + 1) y -
      (push ℤ a.hom (m + 1) z + (ε : ℤ) • push ℤ b.hom (m + 1) w) =
        boundary ℤ (m + 1) (push ℤ c.hom (m + 1 + 1) β + eX' + (ε : ℤ) • eP' +
          push ℤ (a.hom.comp j) (m + 1 + 1) σ) := by
    have ey : y = boundary ℤ (m + 1) β + push ℤ g (m + 1) γ₀ + u := by
      rw [hγ₀, hsum, sub_add_cancel]
    have cy : push ℤ c.hom (m + 1) y = boundary ℤ (m + 1) (push ℤ c.hom (m + 1 + 1) β) +
        push ℤ (a.hom.comp j) (m + 1) (push ℤ neckStretch (m + 1) γ₀) +
        (push ℤ (c.hom.comp eX) (m + 1) sX + (ε : ℤ) • push ℤ (c.hom.comp eP) (m + 1) sP) := by
      have l : push ℤ c.hom (m + 1) u =
          push ℤ (c.hom.comp eX) (m + 1) sX + (ε : ℤ) • push ℤ (c.hom.comp eP) (m + 1) sP := by
        change push ℤ c.hom (m + 1) (push ℤ eX (m + 1) sX + (ε : ℤ) • push ℤ eP (m + 1) sP) = _
        rw [map_add, map_zsmul, push_comp, push_comp]
      conv_lhs => rw [ey]
      rw [map_add, map_add, push_boundary, push_comp, hneck, l, push_comp]
    have ct : push ℤ (a.hom.comp j) (m + 1) αX +
        (ε : ℤ) • push ℤ (a.hom.comp j) (m + 1) αP +
        push ℤ (a.hom.comp j) (m + 1) (push ℤ neckStretch (m + 1) γ₀) =
          boundary ℤ (m + 1) (push ℤ (a.hom.comp j) (m + 1 + 1) σ) := by
      rw [← push_boundary, ← hσ]
      change _ = push ℤ (a.hom.comp j) (m + 1)
        (αX + (ε : ℤ) • αP + push ℤ neckStretch (m + 1) γ₀)
      rw [map_add, map_add, map_zsmul]
    rw [map_add, map_add, map_add, map_zsmul, heX', heP', ← ct, cy, hab, smul_sub, smul_sub]
    abel
  have cy : (Chains.push ℤ c.hom (m + 1) y) ∈ (singularComplex ℤ V).cycles (m + 1) :=
    ChainMap.maps_cycles (inducedMap ℤ c.hom) hy
  have az : (Chains.push ℤ a.hom (m + 1) z) ∈ (singularComplex ℤ V).cycles (m + 1) :=
    ChainMap.maps_cycles (inducedMap ℤ a.hom) hz
  have bw : (Chains.push ℤ b.hom (m + 1) w) ∈ (singularComplex ℤ V).cycles (m + 1) :=
    ChainMap.maps_cycles (inducedMap ℤ b.hom) hw
  have classes : (singularComplex ℤ V).cycleClass _ cy =
      (singularComplex ℤ V).cycleClass _ az +
        (ε : ℤ) • (singularComplex ℤ V).cycleClass _ bw := by
    rw [← sub_eq_zero]
    have h := Submodule.sub_mem _ cy (Submodule.add_mem _ az
      (Submodule.smul_mem _ (ε : ℤ) bw))
    have e : (singularComplex ℤ V).cycleClass _ h = 0 :=
      (Complex.cycleClass_eq_zero_iff _ _).mpr ⟨_, total.symm⟩
    exact e
  apply (integralAbsoluteHomologyEquiv V (m + 1)).injective
  rw [map_add, map_zsmul, integralAbsoluteHomologyEquiv_push, integralAbsoluteHomologyEquiv_push,
    integralAbsoluteHomologyEquiv_push, ← hyc, ← hzc, ← hwc]
  exact classes

end Novikov.WallSurgery.Tori
