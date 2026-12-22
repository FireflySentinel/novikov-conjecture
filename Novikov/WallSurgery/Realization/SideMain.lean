module

public import Novikov.WallSurgery.Realization.SideField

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

theorem homotopic_of_side {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k s : ℕ}
    {Y U : CompactManifold.{u} (manifoldModel (k + 1))} {B : CompactManifold.{u} (closedModel k)}
    (c : RelativeCobordism Y U B) (ψ : C(c.total, X))
    (K : StableFraming (cobordismModel (k + 1)) (ξ.pullback ψ) s)
    (ν₀ : (y : Y) → TangentSpace (cobordismModel (k + 1)) (c.lower y))
    (hν₀ : IsInwardNormal (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.lower ν₀)
    (ν₁ : (y : U) → TangentSpace (cobordismModel (k + 1)) (c.upper y))
    (hν₁ : IsInwardNormal (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.upper ν₁)
    {col₀ : B × unitInterval → Y} (e₀ : EndData c col₀) (hc₀ : Continuous col₀)
    {col₁ : B × unitInterval → U} (e₁ : EndData c.reverse col₁) (hc₁ : Continuous col₁)
    {EV HV : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
    [TopologicalSpace HV] {IV : ModelWithCorners ℝ EV HV} {V : Type*} [TopologicalSpace V]
    [ChartedSpace HV V] [IsManifold IV ∞ V]
    (b : V → B) (m : V → (EV × ℝ) ≃L[ℝ] ((Fin k → ℝ) × ℝ))
    (hm : Continuous fun z : TangentBundle IV V × ℝ =>
      ((⟨b z.1.proj, (m z.1.proj (z.1.2, z.2)).1⟩ : TangentBundle (closedModel k) B),
        (m z.1.proj (z.1.2, z.2)).2))
    (φ : C(V, X)) (hφ : ∀ x t, ξ.proj (ψ (c.side (b x, t))) = ξ.proj (φ x))
    (Λ : (EV × ℝ) ≃L[ℝ] (Fin (k + 1) → ℝ))
    (F₀ F₁ : StableFraming IV (ξ.pullback φ) (s + 2))
    (hF₀ : ∀ x (v : TangentSpace IV x) (w : Fin ξ.amb → ℝ) (d : Fin (s + 2) → ℝ),
      F₀.toFun x (v, w, d) = resOut ξ.rank (s + 1) Λ (resOut ξ.rank s (lastIso k)
        (K.toFun (c.lower (col₀ (b x, 0)))
          ((show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.lower
              (col₀ (b x, 0)) (mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col₀
                (b x, 0) (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from
                  ((m x (show EV from v, d (Fin.last (s + 1)))).1,
                    (m x (show EV from v, d (Fin.last (s + 1)))).2 • unitUp)))) +
            d (Fin.last s).castSucc • (show Model k from ν₀ (col₀ (b x, 0))), w,
            fun i => d i.castSucc.castSucc))))
    (hF₁ : ∀ x (v : TangentSpace IV x) (w : Fin ξ.amb → ℝ) (d : Fin (s + 2) → ℝ),
      F₁.toFun x (v, w, d) = resOut ξ.rank (s + 1) Λ (resOut ξ.rank s (lastIso k)
        (K.toFun (c.upper (col₁ (b x, 0)))
          ((show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.upper
              (col₁ (b x, 0)) (mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col₁
                (b x, 0) (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from
                  ((m x (show EV from v, d (Fin.last (s + 1)))).1,
                    (m x (show EV from v, d (Fin.last (s + 1)))).2 • unitUp)))) +
            d (Fin.last s).castSucc • (-(show Model k from ν₁ (col₁ (b x, 0)))), w,
            fun i => d i.castSucc.castSucc)))) :
    F₀.Homotopic F₁ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨W, Wc, hW⟩ := exists_sideTransverse_field (c := c) e₀ e₁
  have sc : Continuous c.side := c.side_isSmoothEmbedding.isEmbedding.continuous
  have hb : Continuous b := by
    have h := (continuous_fst.comp hm).comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace IV (M := V)) (IB := IV)
        (n := ∞)).continuous).prodMk (continuous_const (y := (0 : ℝ))))
    exact (FiberBundle.continuous_proj (Fin k → ℝ)
      (TangentSpace (closedModel k) : B → Type _)).comp h
  have hb2 : Continuous fun z : unitInterval × V => b z.2 := hb.comp continuous_snd
  have hbz : Continuous fun z : unitInterval × V =>
      (⟨b z.2, (0 : Fin k → ℝ)⟩ : TangentBundle (closedModel k) B) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (closedModel k) (M := B)) (IB := closedModel k)
      (n := ∞)).continuous.comp hb2
  set nL : V → Model k := fun x => mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
    c.lower (col₀ (b x, 0)) (mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col₀
      (b x, 0) (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitUp))) with hnL
  set nU : V → Model k := fun x => mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1))
    c.upper (col₁ (b x, 0)) (mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col₁
      (b x, 0) (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitUp))) with hnU
  set νL : V → Model k := fun x => ν₀ (col₀ (b x, 0)) with hνL
  set νU : V → Model k := fun x => -(show Model k from ν₁ (col₁ (b x, 0))) with hνU
  set T : unitInterval → V → Model k := fun t x => mfderiv ((closedModel k).prod (𝓡∂ 1))
    (cobordismModel (k + 1)) c.side (b x, t)
      (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, (1 : TangentSpace (𝓡∂ 1) t))) with hT
  set Yv : unitInterval → V → Model k := fun t x => W (c.side (b x, t)) with hYv
  have hpl : ∀ x, c.side (b x, 0) = c.lower (col₀ (b x, 0)) := fun x => by
    rw [c.side_zero, e₀.col_zero]
  have col₁0 : ∀ q, col₁ (q, 0) = c.boundary₁ q := e₁.col_zero
  have hpu : ∀ x, c.side (b x, 1) = c.upper (col₁ (b x, 0)) := fun x => by
    rw [c.side_one, col₁0]
  have colc : ∀ {M : Type u} [TopologicalSpace M] (col : B × unitInterval → M), Continuous col →
      Continuous fun z : unitInterval × V => col (b z.2, 0) := fun col h =>
    h.comp (hb2.prodMk continuous_const)
  have ctL : Continuous fun z : unitInterval × V =>
      (⟨c.side (b z.2, 0), nL z.2⟩ : TangentBundle (cobordismModel (k + 1)) c.total) := by
    have h := ((show ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ c.lower from
      c.lower_isSmoothEmbedding.isImmersion.contMDiff).continuous_tangentMap (by simp)).comp
        (continuous_colTangent e₀.col_local (fun z : unitInterval × V => b z.2) (fun _ => 0) hbz
          unitUp)
    refine h.congr fun z => ?_
    change (⟨c.lower (col₀ (b z.2, 0)), nL z.2⟩ :
      TangentBundle (cobordismModel (k + 1)) c.total) = ⟨c.side (b z.2, 0), nL z.2⟩
    rw [hpl]
  have ctU : Continuous fun z : unitInterval × V =>
      (⟨c.side (b z.2, 1), nU z.2⟩ : TangentBundle (cobordismModel (k + 1)) c.total) := by
    have h := ((show ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ c.upper from
      c.upper_isSmoothEmbedding.isImmersion.contMDiff).continuous_tangentMap (by simp)).comp
        (continuous_colTangent e₁.col_local (fun z : unitInterval × V => b z.2) (fun _ => 0) hbz
          unitUp)
    refine h.congr fun z => ?_
    change (⟨c.upper (col₁ (b z.2, 0)), nU z.2⟩ :
      TangentBundle (cobordismModel (k + 1)) c.total) = ⟨c.side (b z.2, 1), nU z.2⟩
    rw [hpu]
  have ctνL : Continuous fun z : unitInterval × V =>
      (⟨c.side (b z.2, 0), νL z.2⟩ : TangentBundle (cobordismModel (k + 1)) c.total) := by
    refine (hν₀.continuous.comp (colc col₀ hc₀)).congr fun z => ?_
    change (⟨c.lower (col₀ (b z.2, 0)), νL z.2⟩ :
      TangentBundle (cobordismModel (k + 1)) c.total) = ⟨c.side (b z.2, 0), νL z.2⟩
    rw [hpl]
  have ctνU : Continuous fun z : unitInterval × V =>
      (⟨c.side (b z.2, 1), νU z.2⟩ : TangentBundle (cobordismModel (k + 1)) c.total) := by
    have h : Continuous fun z : unitInterval × V =>
        (⟨c.upper (col₁ (b z.2, 0)), ν₁ (col₁ (b z.2, 0))⟩ :
          TangentBundle (cobordismModel (k + 1)) c.total) := hν₁.continuous.comp (colc col₁ hc₁)
    refine (continuous_smul_tangent h (continuous_const (y := (-1 : ℝ)))).congr fun z => ?_
    have e : (-1 : ℝ) • (show Model k from ν₁ (col₁ (b z.2, 0))) = νU z.2 := neg_one_smul ℝ _
    change (⟨c.upper (col₁ (b z.2, 0)), (-1 : ℝ) • (show Model k from ν₁ (col₁ (b z.2, 0)))⟩ :
      TangentBundle (cobordismModel (k + 1)) c.total) = ⟨c.side (b z.2, 1), νU z.2⟩
    rw [e, hpu]
  have ctT : ∀ g : unitInterval → unitInterval, Continuous g → Continuous fun z : unitInterval × V =>
      (⟨c.side (b z.2, g z.1), T (g z.1) z.2⟩ : TangentBundle (cobordismModel (k + 1)) c.total) :=
    fun g hg => continuous_sideTangent c (fun z : unitInterval × V => b z.2) (fun z => g z.1)
      (fun _ => 0) (fun z => (1 : TangentSpace (𝓡∂ 1) (g z.1))) hbz
      (continuous_oneTangent.comp (hg.comp continuous_fst))
  have ctY : ∀ g : unitInterval → unitInterval, Continuous g → Continuous fun z : unitInterval × V =>
      (⟨c.side (b z.2, g z.1), Yv (g z.1) z.2⟩ : TangentBundle (cobordismModel (k + 1)) c.total) :=
    fun g hg => Wc.comp (sc.comp (hb2.prodMk (hg.comp continuous_fst)))
  have τc : Continuous fun z : unitInterval × V => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have τc' : Continuous fun z : unitInterval × V => 1 - (z.1 : ℝ) := continuous_const.sub τc
  have comb : ∀ (τ : unitInterval) {a a' : ℝ}, 0 < a → 0 < a' →
      0 < (1 - (τ : ℝ)) * a + (τ : ℝ) * a' := fun τ a a' ha ha' =>
    convex_Ioi (0 : ℝ) ha ha' (sub_nonneg.2 τ.2.2) τ.2.1 (sub_add_cancel _ _)
  have ne0 : ∀ r : EuclideanSpace ℝ (Fin 1), r 0 ≠ 0 → r ≠ 0 := fun r h e => h (by rw [e]; rfl)
  have lowgen : ∀ x (y : Y), y = c.boundary₀ (b x) → ∀ u : Fin (k + 1) → ℝ,
      (show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.lower y u) =
        e₀.frame (b x) (u, 0) := by
    rintro x y rfl u
    exact e₀.lower_eq (b x) u
  have upgen : ∀ x (y : U), y = c.boundary₁ (b x) → ∀ u : Fin (k + 1) → ℝ,
      (show Model k from mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.upper y u) =
        e₁.frame (b x) (u, 0) := by
    rintro x y rfl u
    exact e₁.lower_eq (b x) u
  have dn₀ : ∀ x, ∃ n : Fin (k + 1) → ℝ, 0 < n 0 ∧ nL x = e₀.frame (b x) (n, 0) := fun x => by
    obtain ⟨l, lu, -, -, lpos⟩ := exists_boundary_coordinate c.boundary₀ e₀.col_zero e₀.col_local
      (b x)
    exact ⟨_, lpos.trans_eq (lu _), lowgen x _ (e₀.col_zero _) _⟩
  have dn₁ : ∀ x, ∃ n : Fin (k + 1) → ℝ, 0 < n 0 ∧ nU x = e₁.frame (b x) (n, 0) := fun x => by
    obtain ⟨l, lu, -, -, lpos⟩ := exists_boundary_coordinate c.reverse.boundary₀ e₁.col_zero
      e₁.col_local (b x)
    exact ⟨_, lpos.trans_eq (lu _), upgen x _ (col₁0 _) _⟩
  have dT₀ : ∀ x, T 0 x = e₀.frame (b x) (0, e₀.δ⁻¹ • unitUp) := fun x => by
    have h := e₀.side_eq (b x) 0 e₀.δ⁻¹
    rw [mul_inv_cancel₀ e₀.δ_pos.ne', one_smul] at h
    refine Eq.trans ?_ (h.trans (congrArg (fun y : Fin (k + 1) → ℝ =>
      e₀.frame (b x) (y, e₀.δ⁻¹ • unitUp)) (map_zero _)))
    exact congrArg (fun r : EuclideanSpace ℝ (Fin 1) => (show Model k from
      mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b x, 0)
        (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, r))))
      (oneTangent_eq_unitUp 0 (by simp))
  have dT₁ : ∀ x, T 1 x = e₁.frame (b x) (0, -(e₁.δ⁻¹ • unitUp)) := fun x => by
    have h₀ := e₁.side_eq (b x) 0 e₁.δ⁻¹
    rw [mul_inv_cancel₀ e₁.δ_pos.ne', one_smul] at h₀
    have h := h₀.trans (congrArg (fun y : Fin (k + 1) → ℝ =>
      e₁.frame (b x) (y, e₁.δ⁻¹ • unitUp)) (map_zero (show (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ)
        from mfderiv (closedModel k) (manifoldModel (k + 1)) c.reverse.boundary₀.toFun (b x))))
    have h' := mfderiv_reverse_side c (b x) 0
      (show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) (0 : unitInterval)))
    have one : (show EuclideanSpace ℝ (Fin 1) from (1 : TangentSpace (𝓡∂ 1) (0 : unitInterval))) =
        unitUp := oneTangent_eq_unitUp 0 (by simp)
    have neg : (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from
        (0, mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (0 : unitInterval)
          (1 : TangentSpace (𝓡∂ 1) (0 : unitInterval)))) =
        -(show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from
          (0, (1 : TangentSpace (𝓡∂ 1) (1 : unitInterval)))) := by
      refine Prod.ext neg_zero.symm ?_
      exact mfderiv_symm_one
    have h'' : e₁.frame (b x) (0, e₁.δ⁻¹ • unitUp) = -(T 1 x) := by
      refine h.symm.trans ?_
      refine (congrArg (fun r : EuclideanSpace ℝ (Fin 1) => (show Model k from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.reverse.side (b x, 0)
          (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, r)))) one.symm).trans ?_
      refine h'.trans ?_
      refine (congrArg (fun q : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) => (show Model k from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b x, 1) q))
        neg).trans ?_
      exact map_neg (show ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] Model k from
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b x, 1)) _
    have e : ((0, -(e₁.δ⁻¹ • unitUp)) : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) =
        -(0, e₁.δ⁻¹ • unitUp) := Prod.ext neg_zero.symm rfl
    rw [e, map_neg, h'', neg_neg]
  have dν₀ : ∀ x, ∃ u : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
      0 < u.2 0 ∧ νL x = e₀.frame (b x) u := fun x => by
    obtain ⟨u, hu⟩ := (e₀.frame_bijective (b x)).2 (νL x)
    have gen : ∀ y : Y, y = c.boundary₀ (b x) → (show Model k from ν₀ y) ∈
        posTangentConeAt (range (cobordismModel (k + 1)))
          (extChartAt (cobordismModel (k + 1)) (e₀.κ (c.boundary₀ (b x), 0))
            (e₀.κ (c.boundary₀ (b x), 0))) := by
      rintro y rfl
      rw [e₀.κ_zero]
      exact hν₀.mem_cone _
    have cone := gen _ (e₀.col_zero (b x))
    have k₁ := (e₀.cone_iff (b x) u).1 (hu.symm ▸ cone)
    refine ⟨u, lt_of_le_of_ne k₁.2 fun h => hν₀.notMem_range (col₀ (b x, 0)) ?_, hu.symm⟩
    have u2 : u.2 = 0 := (eq_smul_unitUp u.2).trans (by rw [← h, zero_smul])
    have ue : u = (u.1, 0) := Prod.ext rfl u2
    refine ⟨u.1, ?_⟩
    refine (lowgen x _ (e₀.col_zero _) u.1).trans ?_
    rw [← ue]
    exact hu
  have dν₁ : ∀ x, ∃ u : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
      0 < u.2 0 ∧ (show Model k from ν₁ (col₁ (b x, 0))) = e₁.frame (b x) u := fun x => by
    obtain ⟨u, hu⟩ := (e₁.frame_bijective (b x)).2
      (show Model k from ν₁ (col₁ (b x, 0)))
    have gen : ∀ y : U, y = c.boundary₁ (b x) → (show Model k from ν₁ y) ∈
        posTangentConeAt (range (cobordismModel (k + 1)))
          (extChartAt (cobordismModel (k + 1)) (e₁.κ (c.boundary₁ (b x), 0))
            (e₁.κ (c.boundary₁ (b x), 0))) := by
      rintro y rfl
      have h : e₁.κ (c.boundary₁ (b x), 0) = c.upper (c.boundary₁ (b x)) := e₁.κ_zero _
      rw [h]
      exact hν₁.mem_cone _
    have cone := gen _ (col₁0 (b x))
    have k₁ := (e₁.cone_iff (b x) u).1 (hu.symm ▸ cone)
    refine ⟨u, lt_of_le_of_ne k₁.2 fun h => hν₁.notMem_range (col₁ (b x, 0)) ?_, hu.symm⟩
    have u2 : u.2 = 0 := (eq_smul_unitUp u.2).trans (by rw [← h, zero_smul])
    have ue : u = (u.1, 0) := Prod.ext rfl u2
    refine ⟨u.1, ?_⟩
    refine (upgen x _ (col₁0 _) u.1).trans ?_
    rw [← ue]
    exact hu
  have dY₀ : ∀ x, ∃ u : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
      e₀.frame (b x) u = Yv 0 x ∧ 0 < u.1 0 ∧ 0 ≤ u.2 0 := fun x =>
    (e₀.transverse_iff (b x) _).1 (hW (b x, 0))
  have dY₁ : ∀ x, ∃ u : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1),
      e₁.frame (b x) u = Yv 1 x ∧ 0 < u.1 0 ∧ 0 ≤ u.2 0 := fun x => by
    have h := hW (b x, 1)
    rw [sideTransverse_one] at h
    obtain ⟨u, hu, u1, u2⟩ := (e₁.transverse_iff (b x) _).1 h
    exact ⟨u, hu, u1, u2⟩
  have fr : ∀ (q : B) (ea e2 : Model k), frameMap c q 1 ea e2 = frameMap c.reverse q 0 ea e2 := by
    intro q ea e2
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨⟨z, α⟩, β⟩ := w
    rw [frameMap_apply, frameMap_apply]
    have h := mfderiv_reverse_side c q z 0
    rw [show mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (0 : unitInterval)
      (0 : EuclideanSpace ℝ (Fin 1)) = 0 from map_zero _] at h
    rw [h]
    rfl
  obtain ⟨G1, h1, H1⟩ := exists_sideFramings c ψ K b m hm φ hφ Λ (fun _ => 0) continuous_const
    (fun _ x => nL x) (fun τ x => (1 - (τ : ℝ)) • νL x + (τ : ℝ) • T 0 x) ctL
    (continuous_add_tangent (continuous_smul_tangent ctνL τc')
      (continuous_smul_tangent (ctT (fun _ => 0) continuous_const) τc)) (fun τ x => by
      obtain ⟨n, n0, hn'⟩ := dn₀ x
      obtain ⟨u, u2, hu⟩ := dν₀ x
      have e : (1 - (τ : ℝ)) • νL x + (τ : ℝ) • T 0 x = e₀.frame (b x)
          ((1 - (τ : ℝ)) • u.1, (1 - (τ : ℝ)) • u.2 + (τ : ℝ) • (e₀.δ⁻¹ • unitUp)) := by
        have s : (((1 - (τ : ℝ)) • u.1, (1 - (τ : ℝ)) • u.2 + (τ : ℝ) • (e₀.δ⁻¹ • unitUp)) :
            (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) =
            (1 - (τ : ℝ)) • u + (τ : ℝ) • (0, e₀.δ⁻¹ • unitUp) := by
          refine Prod.ext ?_ rfl
          change (1 - (τ : ℝ)) • u.1 = (1 - (τ : ℝ)) • u.1 + (τ : ℝ) • 0
          rw [smul_zero, add_zero]
        rw [s, map_add, map_smul, map_smul, ← hu, ← dT₀]
      change Injective (frameMap c (b x) 0 (nL x) ((1 - (τ : ℝ)) • νL x + (τ : ℝ) • T 0 x))
      rw [e, hn']
      refine e₀.injective_frameMap (b x) n _ 0 _ n0.ne' (ne0 _ (ne_of_gt ?_)) (Or.inl rfl)
      change 0 < (1 - (τ : ℝ)) * u.2 0 + (τ : ℝ) * (e₀.δ⁻¹ * unitUp 0)
      rw [unitUp_apply, mul_one]
      exact comb τ u2 (inv_pos.2 e₀.δ_pos))
  obtain ⟨G2, h2, H2⟩ := exists_sideFramings c ψ K b m hm φ hφ Λ (fun _ => 0) continuous_const
    (fun τ x => (1 - (τ : ℝ)) • nL x + (τ : ℝ) • Yv 0 x) (fun _ x => T 0 x)
    (continuous_add_tangent (continuous_smul_tangent ctL τc')
      (continuous_smul_tangent (ctY (fun _ => 0) continuous_const) τc))
    (ctT (fun _ => 0) continuous_const) (fun τ x => by
      obtain ⟨n, n0, hn'⟩ := dn₀ x
      obtain ⟨u, hu, u1, u2⟩ := dY₀ x
      have e : (1 - (τ : ℝ)) • nL x + (τ : ℝ) • Yv 0 x = e₀.frame (b x)
          ((1 - (τ : ℝ)) • n + (τ : ℝ) • u.1, (τ : ℝ) • u.2) := by
        have s : (((1 - (τ : ℝ)) • n + (τ : ℝ) • u.1, (τ : ℝ) • u.2) :
            (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) =
            (1 - (τ : ℝ)) • (n, 0) + (τ : ℝ) • u := by
          refine Prod.ext rfl ?_
          change (τ : ℝ) • u.2 = (1 - (τ : ℝ)) • 0 + (τ : ℝ) • u.2
          rw [smul_zero, zero_add]
        rw [s, map_add, map_smul, map_smul, ← hn', hu]
      change Injective (frameMap c (b x) 0 ((1 - (τ : ℝ)) • nL x + (τ : ℝ) • Yv 0 x) (T 0 x))
      rw [e, dT₀]
      refine e₀.injective_frameMap (b x) _ 0 _ _ (ne_of_gt ?_) (ne0 _ (ne_of_gt ?_)) (Or.inr rfl)
      · exact comb τ n0 u1
      · change 0 < e₀.δ⁻¹ * unitUp 0
        rw [unitUp_apply, mul_one]
        exact inv_pos.2 e₀.δ_pos)
  obtain ⟨G3, h3, H3⟩ := exists_sideFramings c ψ K b m hm φ hφ Λ id continuous_id
    (fun τ x => Yv τ x) (fun τ x => T τ x) (ctY id continuous_id) (ctT id continuous_id)
    (fun τ x => injective_frameMap_transverse c (b x) τ (Yv τ x) (hW (b x, τ)).2)
  obtain ⟨G4, h4, H4⟩ := exists_sideFramings c ψ K b m hm φ hφ Λ (fun _ => 1) continuous_const
    (fun τ x => (1 - (τ : ℝ)) • Yv 1 x + (τ : ℝ) • nU x) (fun _ x => T 1 x)
    (continuous_add_tangent (continuous_smul_tangent (ctY (fun _ => 1) continuous_const) τc')
      (continuous_smul_tangent ctU τc))
    (ctT (fun _ => 1) continuous_const) (fun τ x => by
      obtain ⟨n, n0, hn'⟩ := dn₁ x
      obtain ⟨u, hu, u1, u2⟩ := dY₁ x
      have e : (1 - (τ : ℝ)) • Yv 1 x + (τ : ℝ) • nU x = e₁.frame (b x)
          ((1 - (τ : ℝ)) • u.1 + (τ : ℝ) • n, (1 - (τ : ℝ)) • u.2) := by
        have s : (((1 - (τ : ℝ)) • u.1 + (τ : ℝ) • n, (1 - (τ : ℝ)) • u.2) :
            (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) =
            (1 - (τ : ℝ)) • u + (τ : ℝ) • (n, 0) := by
          refine Prod.ext rfl ?_
          change (1 - (τ : ℝ)) • u.2 = (1 - (τ : ℝ)) • u.2 + (τ : ℝ) • 0
          rw [smul_zero, add_zero]
        rw [s, map_add, map_smul, map_smul, ← hn', hu]
      change Injective (frameMap c (b x) 1 ((1 - (τ : ℝ)) • Yv 1 x + (τ : ℝ) • nU x) (T 1 x))
      rw [fr, e, dT₁]
      refine e₁.injective_frameMap (b x) _ 0 _ _ (ne_of_gt ?_) (ne0 _ (ne_of_lt ?_)) (Or.inr rfl)
      · exact comb τ u1 n0
      · change -(e₁.δ⁻¹ * unitUp 0) < 0
        rw [unitUp_apply, mul_one, neg_lt_zero]
        exact inv_pos.2 e₁.δ_pos)
  obtain ⟨G5, h5, H5⟩ := exists_sideFramings c ψ K b m hm φ hφ Λ (fun _ => 1) continuous_const
    (fun _ x => nU x) (fun τ x => (1 - (τ : ℝ)) • T 1 x + (τ : ℝ) • νU x) ctU
    (continuous_add_tangent
      (continuous_smul_tangent (ctT (fun _ => 1) continuous_const) τc')
      (continuous_smul_tangent ctνU τc)) (fun τ x => by
      obtain ⟨n, n0, hn'⟩ := dn₁ x
      obtain ⟨u, u2, hu⟩ := dν₁ x
      have e : (1 - (τ : ℝ)) • T 1 x + (τ : ℝ) • νU x = e₁.frame (b x)
          (-((τ : ℝ) • u.1), -((1 - (τ : ℝ)) • (e₁.δ⁻¹ • unitUp)) - (τ : ℝ) • u.2) := by
        have s : ((-((τ : ℝ) • u.1), -((1 - (τ : ℝ)) • (e₁.δ⁻¹ • unitUp)) - (τ : ℝ) • u.2) :
            (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) =
            (1 - (τ : ℝ)) • (0, -(e₁.δ⁻¹ • unitUp)) - (τ : ℝ) • u := by
          refine Prod.ext ?_ ?_
          · change -((τ : ℝ) • u.1) = (1 - (τ : ℝ)) • 0 - (τ : ℝ) • u.1
            rw [smul_zero, zero_sub]
          · change -((1 - (τ : ℝ)) • (e₁.δ⁻¹ • unitUp)) - (τ : ℝ) • u.2 =
              (1 - (τ : ℝ)) • -(e₁.δ⁻¹ • unitUp) - (τ : ℝ) • u.2
            rw [smul_neg]
        have nu : νU x = -(e₁.frame (b x) u) := congrArg Neg.neg hu
        rw [s, map_sub, map_smul, map_smul, ← dT₁, nu, smul_neg, ← sub_eq_add_neg]
      change Injective (frameMap c (b x) 1 (nU x) ((1 - (τ : ℝ)) • T 1 x + (τ : ℝ) • νU x))
      rw [fr, e, hn']
      refine e₁.injective_frameMap (b x) n _ 0 _ n0.ne' (ne0 _ (ne_of_lt ?_)) (Or.inl rfl)
      change -((1 - (τ : ℝ)) * (e₁.δ⁻¹ * unitUp 0)) - (τ : ℝ) * u.2 0 < 0
      rw [unitUp_apply, mul_one]
      have := comb τ (inv_pos.2 e₁.δ_pos) u2
      linarith)
  have key : ∀ p q : c.total, p = q → ∀ a : Model k × (Fin ξ.amb → ℝ) × (Fin s → ℝ),
      (show Model k × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from K.toFun p a) = K.toFun q a := by
    rintro p q rfl a
    rfl
  have split : ∀ (q : B × unitInterval) (col : B × unitInterval → Y) (z : Fin k → ℝ) (r : ℝ),
      (show Fin (k + 1) → ℝ from mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1))
          col q (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, r • unitUp))) =
        (show Fin (k + 1) → ℝ from mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1))
          col q (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, 0))) +
        r • (show Fin (k + 1) → ℝ from mfderiv ((closedModel k).prod (𝓡∂ 1))
          (manifoldModel (k + 1)) col q
            (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitUp))) := by
    intro q col z r
    have e : ((z, r • unitUp) : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) =
        (z, 0) + r • (0, unitUp) := by
      refine Prod.ext ?_ ?_
      · change z = z + r • (0 : Fin k → ℝ)
        rw [smul_zero, add_zero]
      · change r • unitUp = 0 + r • unitUp
        rw [zero_add]
    rw [e]
    let D : ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin (k + 1) → ℝ) :=
      mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col q
    change D ((z, 0) + r • (0, unitUp)) = D (z, 0) + r • D (0, unitUp)
    rw [map_add, map_smul]
  have split' : ∀ (q : B × unitInterval) (col : B × unitInterval → U) (z : Fin k → ℝ) (r : ℝ),
      (show Fin (k + 1) → ℝ from mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1))
          col q (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, r • unitUp))) =
        (show Fin (k + 1) → ℝ from mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1))
          col q (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, 0))) +
        r • (show Fin (k + 1) → ℝ from mfderiv ((closedModel k).prod (𝓡∂ 1))
          (manifoldModel (k + 1)) col q
            (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, unitUp))) := by
    intro q col z r
    have e : ((z, r • unitUp) : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) =
        (z, 0) + r • (0, unitUp) := by
      refine Prod.ext ?_ ?_
      · change z = z + r • (0 : Fin k → ℝ)
        rw [smul_zero, add_zero]
      · change r • unitUp = 0 + r • unitUp
        rw [zero_add]
    rw [e]
    let D : ((Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin (k + 1) → ℝ) :=
      mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col q
    change D ((z, 0) + r • (0, unitUp)) = D (z, 0) + r • D (0, unitUp)
    rw [map_add, map_smul]
  have low : ∀ x (z : Fin k → ℝ) (r : ℝ), (show Model k from
      mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.lower (col₀ (b x, 0))
        (mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col₀ (b x, 0)
          (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, r • unitUp)))) =
      (show Model k from mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side
        (b x, 0) (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, 0))) + r • nL x := by
    intro x z r
    let D : (Fin (k + 1) → ℝ) →L[ℝ] Model k :=
      mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.lower (col₀ (b x, 0))
    have z0 : D (mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col₀ (b x, 0)
        (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, 0))) =
        (show Model k from mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side
          (b x, 0) (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, 0))) := by
      refine (congrArg D (mfderiv_col_zero c.boundary₀ e₀.col_zero e₀.col_local (b x) z)).trans ?_
      exact (lowgen x _ (e₀.col_zero _) _).trans (e₀.side_zero_eq (b x) z).symm
    refine (congrArg D (split (b x, 0) col₀ z r)).trans ?_
    rw [map_add, map_smul]
    exact congrArg (· + r • nL x) z0
  have up : ∀ x (z : Fin k → ℝ) (r : ℝ), (show Model k from
      mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.upper (col₁ (b x, 0))
        (mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col₁ (b x, 0)
          (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, r • unitUp)))) =
      (show Model k from mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side
        (b x, 1) (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, 0))) + r • nU x := by
    intro x z r
    let D : (Fin (k + 1) → ℝ) →L[ℝ] Model k :=
      mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) c.upper (col₁ (b x, 0))
    have z0 : D (mfderiv ((closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) col₁ (b x, 0)
        (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, 0))) =
        (show Model k from mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side
          (b x, 1) (show (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) from (z, 0))) := by
      refine (congrArg D (mfderiv_col_zero c.reverse.boundary₀ e₁.col_zero e₁.col_local (b x)
        z)).trans ?_
      refine (upgen x _ (col₁0 _) _).trans ((e₁.side_zero_eq (b x) z).symm.trans ?_)
      have h := mfderiv_reverse_side c (b x) z 0
      rw [show mfderiv (𝓡∂ 1) (𝓡∂ 1) unitInterval.symm (0 : unitInterval)
        (0 : EuclideanSpace ℝ (Fin 1)) = 0 from map_zero _] at h
      exact h
    refine (congrArg D (split' (b x, 0) col₁ z r)).trans ?_
    rw [map_add, map_smul]
    exact congrArg (· + r • nU x) z0
  have e01 : F₀ = G1 0 := by
    refine StableFraming.ext_toFun fun x p => ?_
    obtain ⟨v, w, d⟩ := p
    refine (hF₀ x v w d).trans (Eq.trans ?_ (h1 0 x v w d).symm)
    dsimp only
    refine congrArg (fun y => resOut ξ.rank (s + 1) Λ (resOut ξ.rank s (lastIso k) y))
      ((key _ _ (hpl x).symm _).trans (congrArg (fun u : Model k =>
        (show Model k × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from K.toFun (c.side (b x, 0))
          (u, w, fun i => d i.castSucc.castSucc))) ?_))
    refine (congrArg (· + d (Fin.last s).castSucc • νL x) (low x _ _)).trans ?_
    rw [frameMap_apply]
    simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  have e56 : G5 1 = F₁ := by
    refine StableFraming.ext_toFun fun x p => ?_
    obtain ⟨v, w, d⟩ := p
    refine (h5 1 x v w d).trans (Eq.trans ?_ (hF₁ x v w d).symm)
    dsimp only
    refine congrArg (fun y => resOut ξ.rank (s + 1) Λ (resOut ξ.rank s (lastIso k) y))
      (Eq.trans ?_ (key _ _ (hpu x) _))
    refine congrArg (fun u : Model k =>
        (show Model k × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from K.toFun (c.side (b x, 1))
          (u, w, fun i => d i.castSucc.castSucc))) ?_
    refine Eq.trans ?_ (congrArg (· + d (Fin.last s).castSucc • νU x) (up x _ _)).symm
    rw [frameMap_apply]
    simp only [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
  have e12 : G1 1 = G2 0 := by
    refine StableFraming.ext_toFun fun x p => ?_
    obtain ⟨v, w, d⟩ := p
    refine (h1 1 x v w d).trans (Eq.trans ?_ (h2 0 x v w d).symm)
    dsimp only
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, sub_self, one_smul, zero_smul, zero_add,
      add_zero]
    rfl
  have e23 : G2 1 = G3 0 := by
    refine StableFraming.ext_toFun fun x p => ?_
    obtain ⟨v, w, d⟩ := p
    refine (h2 1 x v w d).trans (Eq.trans ?_ (h3 0 x v w d).symm)
    dsimp only
    simp only [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add, id_eq]
    rfl
  have e34 : G3 1 = G4 0 := by
    refine StableFraming.ext_toFun fun x p => ?_
    obtain ⟨v, w, d⟩ := p
    refine (h3 1 x v w d).trans (Eq.trans ?_ (h4 0 x v w d).symm)
    dsimp only
    simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, id_eq]
    rfl
  have e45 : G4 1 = G5 0 := by
    refine StableFraming.ext_toFun fun x p => ?_
    obtain ⟨v, w, d⟩ := p
    refine (h4 1 x v w d).trans (Eq.trans ?_ (h5 0 x v w d).symm)
    dsimp only
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, sub_self, one_smul, zero_smul, zero_add,
      add_zero]
    rfl
  rw [e01, ← e56]
  refine H1.trans ?_
  rw [e12]
  refine H2.trans ?_
  rw [e23]
  refine H3.trans ?_
  rw [e34]
  refine H4.trans ?_
  rw [e45]
  exact H5

end Novikov.WallSurgery.Realization
