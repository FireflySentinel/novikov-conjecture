module

public import Novikov.WallSurgery.Realization.SideFrame

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Realization

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel IsCorner
  RelativeCobordism)
open Novikov.SmoothCobordism.MorseExistence
open Novikov.WallSurgery.Normal

universe u v

section Field

variable {k : ℕ} {Y U : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism Y U B)

def sideTransverse (p : B × unitInterval) : Set (Model k) :=
  {w : Model k | w ∈ posTangentConeAt (range (cobordismModel (k + 1)))
      (extChartAt (cobordismModel (k + 1)) (c.side p) (c.side p)) ∧
    w ∉ range fun z : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) => (show Model k from
      mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side p z)}

theorem sideTransverse_one (b : B) : sideTransverse c (b, 1) = sideTransverse c.reverse (b, 0) := by
  have e : c.reverse.side (b, 0) = c.side (b, 1) := by
    change c.side (b, unitInterval.symm 0) = c.side (b, 1)
    rw [unitInterval.symm_zero]
  have rr : (range fun z : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) => (show Model k from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.reverse.side (b, 0) z)) =
      range fun z : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) => (show Model k from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, 1) z) := by
    ext u
    constructor
    · rintro ⟨⟨z, r⟩, rfl⟩
      exact ⟨(z, mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (0 : unitInterval) r),
        (mfderiv_reverse_side c b z r).symm⟩
    · rintro ⟨⟨z, r⟩, rfl⟩
      set o : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) (1 : unitInterval)) with ho
      have o0 : o 0 ≠ 0 := fun h => oneTangent_ne_zero 1 ((eq_smul_unitUp o).trans
        (by rw [h, zero_smul]; rfl))
      set a : ℝ := r 0 / o 0 with ha
      have hr : r = a • o := by
        refine (eq_smul_unitUp r).trans (Eq.symm ?_)
        conv_lhs => rw [eq_smul_unitUp o]
        rw [smul_smul, ha, div_mul_cancel₀ _ o0]
      set w : EuclideanSpace ℝ (Fin 1) :=
        (-a) • (show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) (0 : unitInterval)))
        with hw
      have hs : (show EuclideanSpace ℝ (Fin 1) from
          mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (0 : unitInterval) w) = r := by
        refine (map_smul (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
          mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (0 : unitInterval)) (-a) _).trans ?_
        change (-a) • (show EuclideanSpace ℝ (Fin 1) from
          mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (0 : unitInterval)
            (1 : TangentSpace (𝓡∂ 1) (0 : unitInterval))) = r
        rw [mfderiv_symm_one, neg_smul, smul_neg, neg_neg, hr]
      refine ⟨(z, w), (mfderiv_reverse_side c b z w).trans ?_⟩
      exact congrArg (fun q : EuclideanSpace ℝ (Fin 1) => (show Model k from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, 1)
          (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, q)))) hs
  refine Set.ext fun w => ?_
  unfold sideTransverse
  rw [mem_ofPred_eq, mem_ofPred_eq, rr, e]

variable {c} {col₀ : B × unitInterval → Y} (e₀ : EndData c col₀) {col₁ : B × unitInterval → U}
  (e₁ : EndData c.reverse col₁)

include e₀ e₁ in
theorem convex_sideTransverse (p : B × unitInterval) : Convex ℝ (sideTransverse c p) := by
  obtain ⟨b, t⟩ := p
  rcases t.2.1.eq_or_lt with h0 | h0
  · obtain rfl : t = 0 := Subtype.ext h0.symm
    exact e₀.convex_transverse b
  rcases t.2.2.eq_or_lt with h1 | h1
  · obtain rfl : t = 1 := Subtype.ext h1
    rw [sideTransverse_one]
    exact e₁.convex_transverse b
  exact convex_transverse_interior c b t h0 h1

include e₀ e₁ in
theorem nonempty_sideTransverse (p : B × unitInterval) : (sideTransverse c p).Nonempty := by
  obtain ⟨b, t⟩ := p
  rcases t.2.1.eq_or_lt with h0 | h0
  · obtain rfl : t = 0 := Subtype.ext h0.symm
    exact e₀.exists_transverse b
  rcases t.2.2.eq_or_lt with h1 | h1
  · obtain rfl : t = 1 := Subtype.ext h1
    rw [sideTransverse_one]
    exact e₁.exists_transverse b
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set q := c.side (b, t) with hq
  set a := extChartAt (cobordismModel (k + 1)) q q with ha
  have ar : a ∈ range (cobordismModel (k + 1)) := by
    rw [ha, extChartAt_coe]
    exact mem_range_self _
  have pint : ((closedModel k).prod (𝓡∂ 1)).IsInteriorPoint (b, t) := by
    have h : (𝓡∂ 1).IsInteriorPoint t := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      intro h
      have h' : t ∈ (𝓡∂ 1).boundary unitInterval := h
      rw [boundary_Icc] at h'
      rcases h' with h' | h'
      · have e : t = 0 := h'
        rw [e] at h0
        exact lt_irrefl _ h0
      · have e : t = 1 := h'
        rw [e] at h1
        exact lt_irrefl _ h1
    have hb : (closedModel k).IsInteriorPoint b := BoundarylessManifold.isInteriorPoint
    have : (b, t) ∈ ((closedModel k).prod (𝓡∂ 1)).interior (B × unitInterval) := by
      rw [ModelWithCorners.interior_prod]
      exact ⟨hb, h⟩
    exact this
  have pbd : q ∈ (cobordismModel (k + 1)).boundary c.total := by
    rw [c.boundary_total]
    exact Or.inl (Or.inr (mem_range_self _))
  obtain ⟨j, hj⟩ : ∃ j, coord k j a = 0 :=
    (mem_boundary_iff (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source _ q)).1 pbd
  refine ⟨axis k j, ?_, fun ⟨z, hz⟩ => ?_⟩
  · rw [← hq, ← ha, mem_cone_iff ar]
    intro i _
    rw [coord_axis]
    split_ifs
    exacts [zero_le_one, le_rfl]
  · have h := coord_mfderiv_eq_zero ((contMDiff_side c).mdifferentiableAt hn) pint j hj z
    have h' := (congrArg (coord k j) hz).symm.trans h
    rw [coord_axis_self] at h'
    exact one_ne_zero h'

theorem eventually_extend_mem_sideTransverse (p : B × unitInterval) {v : Model k}
    (hv : v ∈ sideTransverse c p) :
    ∀ᶠ p' in 𝓝 p, (show Model k from FiberBundle.extend (Model k)
      (E := (TangentSpace (cobordismModel (k + 1)) : c.total → Type _)) (x := c.side p) v
      (c.side p')) ∈ sideTransverse c p' := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set q := c.side p with hq
  set e := trivializationAt (Model k) (TangentSpace (cobordismModel (k + 1)) : c.total → Type _) q
    with he
  set T := trivializationAt ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1))
    (TangentSpace ((closedModel k).prod (𝓡∂ 1)) : B × unitInterval → Type _) p with hT
  set v' : Model k := (e ⟨q, v⟩).2 with hv'
  have vv : v' = v :=
    (tangentBundleCore (cobordismModel (k + 1)) c.total).coordChange_self _ _
      (mem_chart_source _ q) v
  have qe : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  have pT : p ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have sc : Continuous c.side := c.side_isSmoothEmbedding.isEmbedding.continuous
  have ebase : ∀ᶠ p' in 𝓝 p, c.side p' ∈ e.baseSet :=
    sc.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds qe)
  have Tbase : ∀ᶠ p' in 𝓝 p, p' ∈ T.baseSet := T.open_baseSet.mem_nhds pT
  have k4 : ∀ y ∈ e.baseSet, ∀ w : Model k, e.continuousLinearMapAt ℝ y (e.symm y w) = w := by
    intro y hy w
    change e.linearMapAt ℝ y (e.symm y w) = w
    rw [e.coe_linearMapAt_of_mem hy]
    exact congrArg Prod.snd (e.apply_mk_symm hy w)
  have einj : ∀ y ∈ e.baseSet, Injective (e.continuousLinearMapAt ℝ y) := fun y hy a b h => by
    have k : ∀ x, e.symmL ℝ y (e.continuousLinearMapAt ℝ y x) = x := fun x =>
      e.symmL_continuousLinearMapAt hy x
    exact (k a).symm.trans ((congrArg (e.symmL ℝ y) h).trans (k b))
  have cone : ∀ᶠ y in 𝓝 q, y ∈ e.baseSet → (show Model k from e.symm y v') ∈
      posTangentConeAt (range (cobordismModel (k + 1)))
        (extChartAt (cobordismModel (k + 1)) y y) := by
    set φ := chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) q with hφ
    have aq : extChartAt (cobordismModel (k + 1)) q q ∈ range (cobordismModel (k + 1)) := by
      rw [extChartAt_coe]
      exact mem_range_self _
    have pos : ∀ᶠ y in 𝓝 q, ∀ i, coord k i (extChartAt (cobordismModel (k + 1)) q y) = 0 →
        coord k i (extChartAt (cobordismModel (k + 1)) q q) = 0 := by
      refine eventually_all.2 fun i => ?_
      have h₀ : 0 ≤ coord k i (extChartAt (cobordismModel (k + 1)) q q) := by
        have := aq
        rw [range_cobordismModel] at this
        exact this i
      rcases h₀.eq_or_lt with h | h
      · exact Eventually.of_forall fun _ _ => h.symm
      · have hc : ContinuousAt (fun y => coord k i (extChartAt (cobordismModel (k + 1)) q y)) q :=
          (coord k i).continuous.continuousAt.comp (continuousAt_extChartAt q)
        exact (hc.eventually (lt_mem_nhds h)).mono fun y hy h0 => absurd h0 hy.ne'
    filter_upwards [pos] with y hy hye
    have ys : y ∈ φ.source := by
      rw [he, TangentBundle.trivializationAt_baseSet] at hye
      exact hye
    have ay : extChartAt (cobordismModel (k + 1)) q y ∈ range (cobordismModel (k + 1)) := by
      rw [extChartAt_coe]
      exact mem_range_self _
    have cy : v' ∈ posTangentConeAt (range (cobordismModel (k + 1)))
        (extChartAt (cobordismModel (k + 1)) q y) := by
      rw [mem_cone_iff ay]
      intro i hi
      rw [vv]
      exact cone_coord_nonneg hv.1 i (hy i hi)
    have hmd : MDifferentiableAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) φ.symm (φ y) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ q) (φ.map_source ys)
    have m := cone_map (k := k) hmd (v := v') cy
    have back : φ.symm (φ y) = y := φ.left_inv ys
    have val : (show Model k from mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) φ.symm
        (φ y) v') = e.symm y v' := by
      have h2 : e.continuousLinearMapAt ℝ y (mfderiv (cobordismModel (k + 1))
          (cobordismModel (k + 1)) φ.symm (φ y) v') = v' := by
        have h1 := DFunLike.congr_fun ((mdifferentiable_chart (I := cobordismModel (k + 1))
          q).comp_symm_deriv (φ.map_source ys)) v'
        have h3 : e.continuousLinearMapAt ℝ y =
            mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) φ y :=
          (TangentBundle.continuousLinearMapAt_trivializationAt (I := cobordismModel (k + 1))
            ys).trans (HasMFDerivAt.mfderiv (show HasMFDerivAt (cobordismModel (k + 1))
              𝓘(ℝ, Model k) (extChartAt (cobordismModel (k + 1)) q) y
              (mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) φ y) from
                ⟨continuousAt_extChartAt' (by rw [extChartAt_source]; exact ys),
                  (mdifferentiableAt_atlas (I := cobordismModel (k + 1)) (chart_mem_atlas _ q)
                    ys).hasMFDerivAt.2⟩))
        rw [h3]
        have gen : ∀ z : c.total, z = y → ∀ w : Model k,
            (show Model k from mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) φ z w) =
              mfderiv (cobordismModel (k + 1)) (cobordismModel (k + 1)) φ y w := by
          rintro z rfl w
          rfl
        exact (gen _ back _).symm.trans h1
      exact einj y hye (h2.trans (k4 y hye v').symm)
    rw [val] at m
    have gen : ∀ z : c.total, z = y → (show Model k from e.symm y v') ∈
        posTangentConeAt (range (cobordismModel (k + 1)))
          (extChartAt (cobordismModel (k + 1)) z z) →
        (show Model k from e.symm y v') ∈ posTangentConeAt (range (cobordismModel (k + 1)))
          (extChartAt (cobordismModel (k + 1)) y y) := by
      rintro z rfl h
      exact h
    exact gen _ back m
  set D : (p' : B × unitInterval) → ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] Model k :=
    fun p' => mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side p' with hD
  set M : B × unitInterval → ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] Model k :=
    fun p' => (e.continuousLinearMapAt ℝ (c.side p')).comp
      ((D p').comp (T.symmL ℝ p')) with hM
  have Mc : ContinuousAt M p :=
    (((contMDiff_side c).contMDiffAt (x := p)).mfderiv_const (m := 0) (by simp)).continuousAt
  set N : B × unitInterval → (((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) × ℝ) →L[ℝ] Model k :=
    fun p' => (M p').comp (ContinuousLinearMap.fst ℝ _ ℝ) +
      (ContinuousLinearMap.snd ℝ ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) ℝ).smulRight v' with hN
  have Nc : ContinuousAt N p :=
    (Mc.clm_comp continuousAt_const).add continuousAt_const
  have Ni : Injective (N p) := by
    have Mi : Injective (M p) := by
      refine (einj _ qe).comp ((mfderiv_side_injective c p).comp fun a b h => ?_)
      have k : ∀ x, T.continuousLinearMapAt ℝ p (T.symmL ℝ p x) = x := fun x =>
        T.continuousLinearMapAt_symmL pT x
      exact (k a).symm.trans ((congrArg (T.continuousLinearMapAt ℝ p) h).trans (k b))
    have vn : ∀ z, M p z ≠ v' := by
      intro z h
      have h' : e.continuousLinearMapAt ℝ q (D p (T.symmL ℝ p z)) =
          e.continuousLinearMapAt ℝ q v := by
        refine h.trans (Eq.symm ?_)
        change e.linearMapAt ℝ q v = v'
        rw [e.coe_linearMapAt_of_mem qe]
      exact hv.2 ⟨_, einj _ qe h'⟩
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, α⟩ := x
    change M p z + α • v' = 0 at hx
    have α0 : α = 0 := by
      by_contra hα
      refine vn (-(α⁻¹ • z)) ?_
      rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left hx, smul_neg, neg_neg, inv_smul_smul₀ hα]
    rw [α0, zero_smul, add_zero] at hx
    exact Prod.ext ((injective_iff_map_eq_zero _).1 Mi z hx) α0
  have Ne : ∀ᶠ p' in 𝓝 p, Injective (N p') :=
    Nc.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds Ni)
  filter_upwards [Ne, ebase, Tbase, sc.continuousAt.eventually cone] with p' n1 eb tb cn
  have ex : (show Model k from FiberBundle.extend (Model k)
      (E := (TangentSpace (cobordismModel (k + 1)) : c.total → Type _)) (x := q) v (c.side p')) =
      e.symm (c.side p') v' := rfl
  rw [ex]
  refine ⟨cn eb, fun ⟨u, hu⟩ => ?_⟩
  have h : M p' (T.continuousLinearMapAt ℝ p' u) = v' := by
    change e.continuousLinearMapAt ℝ (c.side p')
      (D p' (T.symmL ℝ p' (T.continuousLinearMapAt ℝ p' u))) = v'
    have k : T.symmL ℝ p' (T.continuousLinearMapAt ℝ p' u) = u :=
      T.symmL_continuousLinearMapAt tb u
    have hu' : D p' u = e.symm (c.side p') v' := hu
    exact (congrArg (fun x => e.continuousLinearMapAt ℝ (c.side p') (D p' x)) k).trans
      ((congrArg (e.continuousLinearMapAt ℝ (c.side p')) hu').trans (k4 _ eb v'))
  have z0 : N p' (T.continuousLinearMapAt ℝ p' u, -1) = 0 := by
    change M p' (T.continuousLinearMapAt ℝ p' u) + (-1 : ℝ) • v' = 0
    rw [h, neg_one_smul, add_neg_cancel]
  have := (injective_iff_map_eq_zero _).1 n1 _ z0
  exact (neg_ne_zero.2 one_ne_zero : (-1 : ℝ) ≠ 0) (Prod.ext_iff.1 this).2

include e₀ e₁ in
theorem exists_sideTransverse_field :
    ∃ W : (q : c.total) → TangentSpace (cobordismModel (k + 1)) q,
      (Continuous fun q => (⟨q, W q⟩ : TangentBundle (cobordismModel (k + 1)) c.total)) ∧
        ∀ p, (show Model k from W (c.side p)) ∈ sideTransverse c p := by
  have sc : Continuous c.side := c.side_isSmoothEmbedding.isEmbedding.continuous
  have si : Injective c.side := c.side_isSmoothEmbedding.isEmbedding.injective
  set t : (q : c.total) → Set (TangentSpace (cobordismModel (k + 1)) q) := fun q =>
    {v | ∀ p, c.side p = q → (show Model k from v) ∈ sideTransverse c p} with ht
  have hconv : ∀ q, Convex ℝ (t q) := fun q v hv w hw r s hr hs hrs p hp =>
    convex_sideTransverse e₀ e₁ p (hv p hp) (hw p hp) hr hs hrs
  have hloc : ∀ x₀ : c.total, ∃ O ∈ 𝓝 x₀, ∃ s : (x : c.total) →
        TangentSpace (cobordismModel (k + 1)) x,
      ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)).tangent ∞
        (fun x => (⟨x, s x⟩ : TangentBundle (cobordismModel (k + 1)) c.total)) O ∧
        ∀ y ∈ O, s y ∈ t y := by
    intro x₀
    by_cases hx : x₀ ∈ range c.side
    swap
    · refine ⟨(range c.side)ᶜ, (isCompact_range sc).isClosed.isOpen_compl.mem_nhds hx,
        fun _ => 0, ?_, fun y hy p hp => (hy ⟨p, hp⟩).elim⟩
      exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace (cobordismModel (k + 1))
        (M := c.total))).contMDiffOn
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨v, hv⟩ := nonempty_sideTransverse e₀ e₁ p
    obtain ⟨O, hO, hs⟩ := FiberBundle.exists_contMDiffOn_extend (cobordismModel (k + 1)) (Model k)
      (k := ∞) (V := (TangentSpace (cobordismModel (k + 1)) : c.total → Type _)) (x₀ := c.side p) v
    obtain ⟨N, hN, No, pN⟩ := _root_.eventually_nhds_iff.mp
      (eventually_extend_mem_sideTransverse p hv)
    have far : (c.side '' Nᶜ)ᶜ ∈ 𝓝 (c.side p) := by
      refine (No.isClosed_compl.isCompact.image sc).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨p', hp', h⟩
      exact hp' (si h ▸ pN)
    refine ⟨O ∩ (c.side '' Nᶜ)ᶜ, inter_mem hO far, FiberBundle.extend (Model k) v,
      hs.mono inter_subset_left, fun y hy p' hp' => ?_⟩
    have pn : p' ∈ N := by
      by_contra h
      exact hy.2 ⟨p', h, hp'⟩
    subst hp'
    exact hN p' pn
  obtain ⟨W, hW⟩ := exists_contMDiffSection_forall_mem_convex_of_local (cobordismModel (k + 1))
    (n := (⊤ : ℕ∞)) (F_fiber := Model k)
    (V := (TangentSpace (cobordismModel (k + 1)) : c.total → Type _)) t hconv hloc
  exact ⟨W, W.contMDiff.continuous, fun p => hW (c.side p) p rfl⟩

end Field

section Tangent

variable {k : ℕ} {Y U : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism Y U B)
  {Z : Type*} [TopologicalSpace Z]

theorem continuous_sideTangent (p : Z → B) (t : Z → unitInterval) (z : Z → Fin k → ℝ)
    (w : Z → EuclideanSpace ℝ (Fin 1))
    (h₁ : Continuous fun a => (⟨p a, z a⟩ : TangentBundle (closedModel k) B))
    (h₂ : Continuous fun a => (⟨t a, w a⟩ : TangentBundle (𝓡∂ 1) unitInterval)) :
    Continuous fun a => (⟨c.side (p a, t a), mfderiv ((closedModel k).prod (𝓡∂ 1))
      (cobordismModel (k + 1)) c.side (p a, t a)
        (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z a, w a))⟩ :
      TangentBundle (cobordismModel (k + 1)) c.total) := by
  have g : Continuous fun a => (equivTangentBundleProd (closedModel k) B (𝓡∂ 1) unitInterval).symm
      (⟨p a, z a⟩, ⟨t a, w a⟩) :=
    (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp (h₁.prodMk h₂)
  exact ((contMDiff_side c).continuous_tangentMap (by simp)).comp g

theorem continuous_colTangent {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) M] [IsManifold (manifoldModel (k + 1)) ∞ M]
    {col : B × unitInterval → M} (hcol : ∀ p : B × unitInterval, (p.2 : ℝ) < 1 →
      IsLocalDiffeomorphAt ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) ∞ col p)
    (p : Z → B) (z : Z → Fin k → ℝ)
    (h₁ : Continuous fun a => (⟨p a, z a⟩ : TangentBundle (closedModel k) B))
    (w : EuclideanSpace ℝ (Fin 1)) :
    Continuous fun a => (⟨col (p a, 0), mfderiv ((closedModel k).prod (𝓡∂ 1))
      (manifoldModel (k + 1)) col (p a, 0)
        (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z a, w))⟩ :
      TangentBundle (manifoldModel (k + 1)) M) := by
  set A : Set (B × unitInterval) := {p | (p.2 : ℝ) < 1} with hA
  have Ao : IsOpen A := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have hs : ContMDiffOn ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) ∞ col A :=
    fun p hp => (hcol p hp).contMDiffAt.contMDiffWithinAt
  have htm := hs.continuousOn_tangentMapWithin (by simp) Ao.uniqueMDiffOn
  set g : Z → TangentBundle ((closedModel k).prod (𝓡∂ 1)) (B × unitInterval) := fun a =>
    (equivTangentBundleProd (closedModel k) B (𝓡∂ 1) unitInterval).symm
      (⟨p a, z a⟩, ⟨0, w⟩) with hg
  have gc : Continuous g :=
    (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
      (h₁.prodMk continuous_const)
  have h := htm.comp_continuous gc fun a => by
    change ((0 : unitInterval) : ℝ) < 1
    norm_num
  refine h.congr fun a => ?_
  have m : (p a, (0 : unitInterval)) ∈ A := by
    change ((0 : unitInterval) : ℝ) < 1
    norm_num
  change tangentMapWithin ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col A (g a) = _
  unfold tangentMapWithin
  rw [mfderivWithin_of_isOpen Ao (show (g a).proj ∈ A from m)]
  rfl

end Tangent

section Frames

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k s : ℕ}
  {Y U : CompactManifold.{u} (manifoldModel (k + 1))} {B : CompactManifold.{u} (closedModel k)}
  (c : RelativeCobordism Y U B)
  {EV HV : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace HV] {IV : ModelWithCorners ℝ EV HV} {V : Type*} [TopologicalSpace V]
  [ChartedSpace HV V] [IsManifold IV ∞ V]

theorem exists_sideFramings (ψ : C(c.total, X))
    (K : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) s)
    (b : V → B) (m : V → (EV × ℝ) ≃L[ℝ] ((Fin k → ℝ) × ℝ))
    (hm : Continuous fun z : TangentBundle IV V × ℝ =>
      ((⟨b z.1.proj, (m z.1.proj (z.1.2, z.2)).1⟩ : TangentBundle (closedModel k) B),
        (m z.1.proj (z.1.2, z.2)).2))
    (φ : C(V, X)) (hφ : ∀ x t, ξ.proj (ψ (c.side (b x, t))) = ξ.proj (φ x))
    (Λ : (EV × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ))
    (g : unitInterval → unitInterval) (hg : Continuous g) (A E : unitInterval → V → Model k)
    (hA : Continuous fun z : unitInterval × V =>
      (⟨c.side (b z.2, g z.1), A z.1 z.2⟩ : TangentBundle (cobordismModel (k + 1)) c.total))
    (hE : Continuous fun z : unitInterval × V =>
      (⟨c.side (b z.2, g z.1), E z.1 z.2⟩ : TangentBundle (cobordismModel (k + 1)) c.total))
    (hind : ∀ τ x, Injective (frameMap c (b x) (g τ) (A τ x) (E τ x))) :
    ∃ G : unitInterval → StableFraming IV (ξ.pullback φ) (s + 2),
      (∀ τ x (v : TangentSpace IV x) (w : Fin ξ.amb → ℝ) (d : Fin (s + 2) → ℝ),
        (G τ).toFun x (v, w, d) = resOut ξ.rank (s + 1) Λ (resOut ξ.rank s (lastIso k)
          (K.toFun (c.side (b x, g τ)) (frameMap c (b x) (g τ) (A τ x) (E τ x)
              (m x (show EV from v, d (Fin.last (s + 1))), d (Fin.last s).castSucc), w,
            fun i => d i.castSucc.castSucc)))) ∧ (G 0).Homotopic (G 1) := by
  have hb : Continuous b := by
    have h := (continuous_fst.comp hm).comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace IV (M := V)) (IB := IV)
        (n := ∞)).continuous).prodMk (continuous_const (y := (0 : ℝ))))
    exact (FiberBundle.continuous_proj (Fin k → ℝ)
      (TangentSpace (closedModel k) : B → Type _)).comp h
  set Q := (resOut ξ.rank s (lastIso k)).trans (resOut ξ.rank (s + 1) Λ) with hQ
  set Φ : unitInterval → V → (EV × (Fin (s + 2) → ℝ)) ≃L[ℝ] (Model k × (Fin s → ℝ)) :=
    fun τ x => (resIso (s := s + 1) (m x)).trans (resIso (s := s) (frameEquiv c (hind τ x))) with hΦ
  set f : unitInterval → C(V, c.total) := fun τ =>
    ⟨fun x => c.side (b x, g τ),
      c.side_isSmoothEmbedding.isEmbedding.continuous.comp (hb.prodMk continuous_const)⟩ with hf
  have hΦc : Continuous fun z : unitInterval × TangentBundle IV V × (Fin (s + 2) → ℝ) =>
      ((⟨f z.1 z.2.1.proj, (Φ z.1 z.2.1.proj (z.2.1.2, z.2.2)).1⟩ :
          TangentBundle (cobordismModel (k + 1)) c.total),
        (Φ z.1 z.2.1.proj (z.2.1.2, z.2.2)).2) := by
    have hd : Continuous fun z : unitInterval × TangentBundle IV V × (Fin (s + 2) → ℝ) =>
        z.2.2 := continuous_snd.comp continuous_snd
    have hm' := hm.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_apply (Fin.last (s + 1))).comp hd))
    have hx : Continuous fun z : unitInterval × TangentBundle IV V × (Fin (s + 2) → ℝ) =>
        (z.1, z.2.1.proj) := continuous_fst.prodMk
      ((FiberBundle.continuous_proj EV (TangentSpace IV : V → Type _)).comp
        (continuous_fst.comp continuous_snd))
    have h₀ := continuous_sideTangent c (fun z : unitInterval × TangentBundle IV V ×
        (Fin (s + 2) → ℝ) => b z.2.1.proj) (fun z => g z.1)
      (fun z => (m z.2.1.proj (z.2.1.2, z.2.2 (Fin.last (s + 1)))).1) (fun _ => 0)
      (continuous_fst.comp hm') ((Bundle.contMDiff_zeroSection ℝ
        (TangentSpace (𝓡∂ 1) (M := unitInterval)) (IB := 𝓡∂ 1) (n := ∞)).continuous.comp
          (hg.comp continuous_fst))
    have h₁ := continuous_smul_tangent (hA.comp hx) (continuous_snd.comp hm')
    have h₂ := continuous_smul_tangent (hE.comp hx)
      ((continuous_apply (Fin.last s).castSucc).comp hd)
    have h := continuous_add_tangent (continuous_add_tangent h₀ h₁) h₂
    refine Continuous.prodMk h ?_
    exact continuous_pi fun i => (continuous_apply i.castSucc.castSucc).comp hd
  have hΦτ : ∀ τ, Continuous fun z : TangentBundle IV V × (Fin (s + 2) → ℝ) =>
      ((⟨f τ z.1.proj, (Φ τ z.1.proj (z.1.2, z.2)).1⟩ :
          TangentBundle (cobordismModel (k + 1)) c.total), (Φ τ z.1.proj (z.1.2, z.2)).2) :=
    fun τ => hΦc.comp (continuous_const.prodMk continuous_id)
  have hc : ∀ τ, ∃ G : StableFraming IV (ξ.pullback φ) (s + 2),
      ∀ x p, G.toFun x p = (pullFraming K (f τ) (Φ τ) (hΦτ τ) Q).toFun x p :=
    fun τ => exists_copy (η := ξ) (g := ψ.comp (f τ)) (φ := φ) (fun x => hφ x (g τ))
      (pullFraming K (f τ) (Φ τ) (hΦτ τ) Q)
  choose G hG using hc
  refine ⟨G, fun τ x v w d => (hG τ x (v, w, d)).trans rfl, G, rfl, rfl, ?_⟩
  have e : (fun p : unitInterval × TangentBundle IV V × (Fin ξ.amb → ℝ) × (Fin (s + 2) → ℝ) =>
      (G p.1).toFun p.2.1.proj (p.2.1.2, p.2.2)) = fun p =>
      (pullFraming K (f p.1) (Φ p.1) (hΦτ p.1) Q).toFun p.2.1.proj (p.2.1.2, p.2.2) :=
    funext fun p => hG p.1 p.2.1.proj (p.2.1.2, p.2.2)
  refine Eq.mpr (congrArg Continuous e) ?_
  have hb' : Continuous fun p : unitInterval × TangentBundle IV V × (Fin ξ.amb → ℝ) ×
      (Fin (s + 2) → ℝ) => ((⟨f p.1 p.2.1.proj, (Φ p.1 p.2.1.proj (p.2.1.2, p.2.2.2)).1⟩ :
        TangentBundle (cobordismModel (k + 1)) c.total),
          (Φ p.1 p.2.1.proj (p.2.1.2, p.2.2.2)).2) :=
    hΦc.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  exact Q.continuous.comp (K.continuous.comp ((continuous_fst.comp hb').prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk (continuous_snd.comp hb'))))

end Frames

end Novikov.WallSurgery.Realization
