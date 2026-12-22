module

public import Novikov.WallSurgery.Immersion.CellStepFamily
public import Novikov.WallSurgery.Immersion.HirschParam
public import Novikov.WallSurgery.Immersion.HirschGlueDerivative

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery

universe u

variable {q p n i : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

theorem exists_timeGlue [T2Space M] [IsManifold (closedModel n) ∞ M] {U A : Set 𝔽}
    {F : I → FrameFieldOn n (M := M) U}
    (hFc : ContinuousOn (fun w : I × (𝔽 × 𝔽) => (F w.1).toFun w.2) (univ ×ˢ (U ×ˢ univ)))
    (hF : HolonomicFamily F A) {C W B E₀ : Set 𝔽} (hC : IsCompact C) (hW : IsOpen W)
    (hCW : C ⊆ W) (hWU : W ⊆ U) (hB : IsOpen B) (hBA : B ⊆ A ∩ W) (hE : IsClosed E₀)
    (hdis : Disjoint E₀ C) {σ₀ σ₁ σ₂ : I} (h01 : σ₀ < σ₁) (h12 : σ₁ < σ₂)
    {γ : I → 𝔽 → M} (hγ : IsImmersionFamilyOn n γ W)
    (hγB : ∀ t ∈ Icc σ₀ σ₁, EqOn (γ t) (fieldBase (F t)) B)
    (hγ0 : EqOn (F σ₀).toFun (derivativeField (γ σ₀)) (W ×ˢ univ))
    (c : Parametrisation n M)
    (hcF : ∀ t ∈ Icc σ₀ σ₁, ∀ x ∈ W, fieldBase (F t) x ∈ range c.toFun)
    (hcγ : ∀ t ∈ Icc σ₀ σ₁, ∀ x ∈ W, γ t x ∈ range c.toFun) :
    ∃ (F' : I → FrameFieldOn n (M := M) U) (N S : Set 𝔽), IsOpen N ∧ C ⊆ N ∧ N ⊆ W ∧
      IsCompact S ∧ Disjoint S E₀ ∧ Nonempty (FamilyDeformation F F' S) ∧
      (∀ t ≤ σ₀, (F' t).toFun = (F t).toFun) ∧ (∀ t, σ₂ ≤ t → (F' t).toFun = (F t).toFun) ∧
      (∀ t ∈ Icc σ₀ σ₁, EqOn (F' t).toFun (derivativeField (γ t)) (N ×ˢ univ)) ∧
      (∀ t, ∀ x ∈ B, ∀ v, (F' t).toFun (x, v) = (F t).toFun (x, v)) ∧
      (∀ t ∈ Icc σ₀ σ₁, ∀ x ∈ U, fieldBase (F' t) x = fieldBase (F t) x ∨
        x ∈ W ∧ ∀ d : ℝ, fieldBase (F t) x ∈ c.toFun '' ball 0 d → γ t x ∈ c.toFun '' ball 0 d →
          fieldBase (F' t) x ∈ c.toFun '' ball 0 d) ∧
      ∀ t ∈ Icc σ₁ σ₂, ∀ x ∈ U, (∃ s ∈ Icc σ₁ σ₂, fieldBase (F' t) x = fieldBase (F s) x) ∨
        x ∈ W ∧ ∀ d : ℝ, fieldBase (F σ₁) x ∈ c.toFun '' ball 0 d →
          γ σ₁ x ∈ c.toFun '' ball 0 d → fieldBase (F' t) x ∈ c.toFun '' ball 0 d := by
  set τ₀ : ℝ := (σ₀ : ℝ) with hτ₀
  set τ₁ : ℝ := (σ₁ : ℝ) with hτ₁
  set τ₂ : ℝ := (σ₂ : ℝ) with hτ₂
  have h01' : τ₀ < τ₁ := h01
  have h12' : τ₁ < τ₂ := h12
  have h00 : 0 ≤ τ₀ := σ₀.2.1
  have h11 : τ₁ ≤ 1 := σ₁.2.2
  obtain ⟨K, hK, hCK, hKW'⟩ := exists_compact_between hC (hW.inter hE.isOpen_compl)
    (subset_inter hCW hdis.symm.subset_compl_right)
  obtain ⟨K₁, hK₁, hCK₁, hK₁K⟩ := exists_compact_between hC isOpen_interior hCK
  obtain ⟨K₂, hK₂, hCK₂, hK₂K₁⟩ := exists_compact_between hC isOpen_interior hCK₁
  have hKW : K ⊆ W := hKW'.trans inter_subset_left
  obtain ⟨lam, hlam0, hlam1, hlam⟩ := exists_continuous_zero_one_of_isClosed (X := 𝔽)
    (s := (interior K₁)ᶜ) (t := K₂) isOpen_interior.isClosed_compl hK₂.isClosed
    (disjoint_compl_left.mono_right hK₂K₁)
  have hwI : ∀ a ∈ Icc τ₀ τ₁, projIcc (0 : ℝ) 1 zero_le_one a ∈ Icc σ₀ σ₁ ∧
      (projIcc (0 : ℝ) 1 zero_le_one a : ℝ) = a := by
    intro a ha
    have h : a ∈ Icc (0 : ℝ) 1 := ⟨h00.trans ha.1, ha.2.trans h11⟩
    rw [projIcc_of_mem zero_le_one h]
    exact ⟨ha, rfl⟩
  set Fh : ℝ → FrameFieldOn n (M := M) U := fun a => F (projIcc 0 1 zero_le_one a) with hFh
  set γh : ℝ → 𝔽 → M := fun a => γ (projIcc 0 1 zero_le_one a) with hγh
  have hFhv : ∀ t : I, Fh t = F t := fun t => congrArg F (projIcc_val zero_le_one t)
  have hγhv : ∀ t : I, γh t = γ t := fun t => congrArg γ (projIcc_val zero_le_one t)
  have hr1 : ∀ a ∈ Icc τ₀ τ₁, ∀ x ∈ W, fieldBase (Fh a) x ∈ range c.toFun := fun a ha x hx =>
    hcF _ (hwI a ha).1 x hx
  have hr2 : ∀ a ∈ Icc τ₀ τ₁, ∀ x ∈ W, γh a x ∈ range c.toFun := fun a ha x hx =>
    hcγ _ (hwI a ha).1 x hx
  have hFhc : ContinuousOn (fun w : ℝ × (𝔽 × 𝔽) => (Fh w.1).toFun w.2) (univ ×ˢ (U ×ˢ univ)) :=
    hFc.comp (f := fun w : ℝ × (𝔽 × 𝔽) => (projIcc (0 : ℝ) 1 zero_le_one w.1, w.2))
      ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun w hw => ⟨mem_univ _, hw.2⟩
  have hγhc : ContinuousOn (fun w : ℝ × (𝔽 × 𝔽) => derivativeField (n := n) (γh w.1) w.2)
      (univ ×ˢ (W ×ˢ univ)) :=
    hγ.continuousOn_derivativeField.comp
      (f := fun w : ℝ × (𝔽 × 𝔽) => (projIcc (0 : ℝ) 1 zero_le_one w.1, w.2))
      ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun w hw => ⟨mem_univ _, hw.2⟩
  set iF : ℝ × (𝔽 × 𝔽) → TangentBundle 𝓘(ℝ, 𝔼 n) (𝔼 n) := fun w =>
    tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv ((Fh w.1).toFun w.2) with hiF
  set iG : ℝ × (𝔽 × 𝔽) → TangentBundle 𝓘(ℝ, 𝔼 n) (𝔼 n) := fun w =>
    tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv (derivativeField (γh w.1) w.2) with hiG
  set Af : ℝ × (𝔽 × 𝔽) → 𝔼 n := fun w => (iF w).2 with hAf
  set Bf : ℝ × (𝔽 × 𝔽) → 𝔼 n := fun w => (iG w).2 with hBf
  set b1 : ℝ → 𝔽 → 𝔼 n := fun a x => c.inv (fieldBase (Fh a) x) with hb1
  set b2 : ℝ → 𝔽 → 𝔼 n := fun a x => c.inv (γh a x) with hb2
  set Dm : Set (ℝ × (𝔽 × 𝔽)) := Icc τ₀ τ₁ ×ˢ (W ×ˢ univ) with hDm
  have hsnd : Continuous fun v : TangentBundle 𝓘(ℝ, 𝔼 n) (𝔼 n) => (v.2 : 𝔼 n) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔼 n)).continuous
  have hiFc : ContinuousOn iF Dm := by
    refine c.continuousOn_tangentMap_inv.comp
      (hFhc.mono fun w hw => ⟨mem_univ _, hWU hw.2.1, mem_univ _⟩) fun w hw => ?_
    change ((Fh w.1).toFun w.2).proj ∈ range c.toFun
    rw [toFun_proj (Fh w.1) (hWU hw.2.1)]
    exact hr1 _ hw.1 _ hw.2.1
  have hiGc : ContinuousOn iG Dm :=
    c.continuousOn_tangentMap_inv.comp (hγhc.mono fun w hw => ⟨mem_univ _, hw.2⟩)
      fun w hw => hr2 _ hw.1 _ hw.2.1
  have hAc : ContinuousOn Af Dm := hsnd.comp_continuousOn hiFc
  have hBc : ContinuousOn Bf Dm := hsnd.comp_continuousOn hiGc
  have hbc1 : ContinuousOn (fun w : ℝ × 𝔽 => b1 w.1 w.2) (Icc τ₀ τ₁ ×ˢ W) := by
    have h1 : ContinuousOn (fun w : ℝ × 𝔽 => fieldBase (Fh w.1) w.2) (Icc τ₀ τ₁ ×ˢ W) :=
      (FiberBundle.continuous_proj (Fin n → ℝ) (TangentSpace (closedModel n))).comp_continuousOn
        (hFhc.comp (f := fun w : ℝ × 𝔽 => (w.1, (w.2, (0 : 𝔽)))) (by fun_prop)
          fun w hw => ⟨mem_univ _, hWU hw.2, mem_univ _⟩)
    exact c.contMDiffOn_inv.continuousOn.comp h1 fun w hw => hr1 _ hw.1 _ hw.2
  have hbc2 : ContinuousOn (fun w : ℝ × 𝔽 => b2 w.1 w.2) (Icc τ₀ τ₁ ×ˢ W) := by
    have h1 : ContinuousOn (fun w : ℝ × 𝔽 => γh w.1 w.2) (Icc τ₀ τ₁ ×ˢ W) :=
      (FiberBundle.continuous_proj (Fin n → ℝ) (TangentSpace (closedModel n))).comp_continuousOn
        (hγhc.comp (f := fun w : ℝ × 𝔽 => (w.1, (w.2, (0 : 𝔽)))) (by fun_prop)
          fun w hw => ⟨mem_univ _, hw.2, mem_univ _⟩)
    exact c.contMDiffOn_inv.continuousOn.comp h1 fun w hw => hr2 _ hw.1 _ hw.2
  have hDinj : ∀ y ∈ range c.toFun, Injective
      (show (Fin n → ℝ) →L[ℝ] 𝔼 n from mfderiv (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv y) := by
    intro y hy a d had
    have h : (⟨y, a⟩ : TangentBundle (closedModel n) M) = ⟨y, d⟩ := by
      rw [← c.tangentMap_tangentMap_inv (v := ⟨y, a⟩) hy,
        ← c.tangentMap_tangentMap_inv (v := ⟨y, d⟩) hy]
      exact congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq had))
    exact eq_of_heq (Bundle.TotalSpace.mk.inj h).2
  have hAlin : ∀ a ∈ Icc τ₀ τ₁, ∀ x ∈ W, ∃ L : 𝔽 →ₗ[ℝ] 𝔼 n, Injective L ∧
      ∀ v, Af (a, (x, v)) = L v := by
    intro a ha x hx
    obtain ⟨y, Lf, hLf, hf⟩ := (Fh a).linear x (hWU hx)
    have hy : y = fieldBase (Fh a) x := by rw [fieldBase, hf]
    refine ⟨(show (Fin n → ℝ) →L[ℝ] 𝔼 n from
      mfderiv (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv y).toLinearMap ∘ₗ Lf,
      (hDinj y (hy ▸ hr1 a ha x hx)).comp hLf, fun v => ?_⟩
    change (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv ((Fh a).toFun (x, v))).2 = _
    rw [hf]
    rfl
  have hBlin : ∀ a ∈ Icc τ₀ τ₁, ∀ x ∈ W, ∃ L : 𝔽 →ₗ[ℝ] 𝔼 n, Injective L ∧
      ∀ v, Bf (a, (x, v)) = L v := by
    intro a ha x hx
    refine ⟨(show (Fin n → ℝ) →L[ℝ] 𝔼 n from
      mfderiv (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv (γh a x)).toLinearMap ∘ₗ
      (show 𝔽 →L[ℝ] (Fin n → ℝ) from mfderiv 𝓘(ℝ, 𝔽) (closedModel n) (γh a) x).toLinearMap,
      (hDinj _ (hr2 a ha x hx)).comp ((hγ.isImmersionOn _).injective_mfderiv x hx),
      fun v => rfl⟩
  have hag0 : ∀ x ∈ W, ∀ v, (Fh τ₀).toFun (x, v) = derivativeField (γh τ₀) (x, v) := by
    intro x hx v
    rw [hτ₀, hFhv, hγhv]
    exact hγ0 ⟨hx, mem_univ _⟩
  have hagB : ∀ a ∈ Icc τ₀ τ₁, ∀ x ∈ B, ∀ v,
      (Fh a).toFun (x, v) = derivativeField (γh a) (x, v) := by
    intro a ha x hx v
    have e : γh a =ᶠ[𝓝 x] fieldBase (Fh a) :=
      Filter.eventually_of_mem (hB.mem_nhds hx) (hγB _ (hwI a ha).1)
    have h1 : derivativeField (n := n) (γh a) (x, v) =
        derivativeField (fieldBase (Fh a)) (x, v) := by
      refine Bundle.TotalSpace.ext e.self_of_nhds (heq_of_eq ?_)
      change mfderiv 𝓘(ℝ, 𝔽) (closedModel n) (γh a) x v =
        mfderiv 𝓘(ℝ, 𝔽) (closedModel n) (fieldBase (Fh a)) x v
      rw [e.mfderiv_eq]
      rfl
    rw [h1]
    exact hF.eqOn _ ⟨(hBA hx).1, mem_univ _⟩
  have hBW : B ⊆ W := fun x hx => (hBA hx).2
  have heqB : ∀ a ∈ Icc τ₀ τ₁, ∀ x ∈ closure B, x ∈ W →
      b1 a x = b2 a x ∧ ∀ v, Af (a, (x, v)) = Bf (a, (x, v)) := by
    intro a ha x hx hxW
    have key : ∀ f g : 𝔽 → 𝔼 n, ContinuousOn f W → ContinuousOn g W → EqOn f g B → f x = g x :=
      fun f g hf hg h => h.of_subset_closure (t := closure B ∩ W) (hf.mono inter_subset_right)
        (hg.mono inter_subset_right) (subset_inter subset_closure hBW) inter_subset_left
        ⟨hx, hxW⟩
    refine ⟨key (b1 a) (b2 a) ?_ ?_ fun y hy => ?_, fun v =>
      key (fun x => Af (a, (x, v))) (fun x => Bf (a, (x, v))) ?_ ?_ fun y hy => ?_⟩
    · exact hbc1.comp (f := fun x : 𝔽 => (a, x)) (by fun_prop) fun y hy => ⟨ha, hy⟩
    · exact hbc2.comp (f := fun x : 𝔽 => (a, x)) (by fun_prop) fun y hy => ⟨ha, hy⟩
    · exact congrArg (fun z => c.inv z.proj) (hagB a ha y hy 0)
    · exact hAc.comp (f := fun x : 𝔽 => (a, (x, v))) (by fun_prop)
        fun y hy => ⟨ha, hy, mem_univ _⟩
    · exact hBc.comp (f := fun x : 𝔽 => (a, (x, v))) (by fun_prop)
        fun y hy => ⟨ha, hy, mem_univ _⟩
    · exact congrArg (fun z => (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv z).2)
        (hagB a ha y hy v)
  set Z : Set 𝔽 := closure B ∩ K with hZ
  have hZc : IsClosed Z := isClosed_closure.inter hK.isClosed
  set Y : Set 𝔽 := {x | x ∈ K ∧ ∃ a ∈ Icc τ₀ τ₁, ∃ μ ∈ Icc (0 : ℝ) 1, ∃ v ∈ sphere (0 : 𝔽) 1,
    Af (a, (x, v)) + μ • (Bf (a, (x, v)) - Af (a, (x, v))) = 0} with hY
  have hYc : IsCompact Y := by
    set Q : Set (ℝ × ℝ × 𝔽 × 𝔽) := Icc τ₀ τ₁ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (K ×ˢ sphere (0 : 𝔽) 1))
      with hQ
    have hQc : IsCompact Q :=
      isCompact_Icc.prod (isCompact_Icc.prod (hK.prod (isCompact_sphere _ _)))
    have hmap : MapsTo (fun w : ℝ × ℝ × 𝔽 × 𝔽 => (w.1, (w.2.2.1, w.2.2.2))) Q Dm :=
      fun w hw => ⟨hw.1, hKW hw.2.2.1, mem_univ _⟩
    have hpc : Continuous fun w : ℝ × ℝ × 𝔽 × 𝔽 => (w.1, (w.2.2.1, w.2.2.2)) := by fun_prop
    have hA' := hAc.comp hpc.continuousOn hmap
    have hB' := hBc.comp hpc.continuousOn hmap
    have hg := hA'.add ((continuous_fst.comp continuous_snd).continuousOn.smul (hB'.sub hA'))
    have hQ0 := hg.preimage_isClosed_of_isClosed hQc.isClosed (isClosed_singleton (x := (0 : 𝔼 n)))
    have e : Y = (fun w : ℝ × ℝ × 𝔽 × 𝔽 => w.2.2.1) '' (Q ∩
        (fun w : ℝ × ℝ × 𝔽 × 𝔽 => Af (w.1, (w.2.2.1, w.2.2.2)) +
          w.2.1 • (Bf (w.1, (w.2.2.1, w.2.2.2)) - Af (w.1, (w.2.2.1, w.2.2.2)))) ⁻¹' {0}) := by
      ext x
      constructor
      · rintro ⟨hx, a, ha, μ, hμ, v, hv, h⟩
        exact ⟨(a, μ, x, v), ⟨⟨ha, hμ, hx, hv⟩, h⟩, rfl⟩
      · rintro ⟨w, ⟨⟨ha, hμ, hx, hv⟩, h⟩, rfl⟩
        exact ⟨hx, _, ha, _, hμ, _, hv, h⟩
    rw [e]
    exact (hQc.of_isClosed_subset hQ0 inter_subset_left).image (by fun_prop)
  have hYZ : ∀ x ∈ Y, x ∉ Z := by
    rintro x ⟨hx, a, ha, μ, -, v, hv, h⟩ hxZ
    have he := (heqB a ha x hxZ.1 (hKW hx)).2 v
    rw [he, sub_self, smul_zero, add_zero, ← he] at h
    obtain ⟨L, hL, hLv⟩ := hAlin a ha x (hKW hx)
    rw [hLv] at h
    have hv0 := hL (h.trans (map_zero L).symm)
    rw [hv0, mem_sphere_zero_iff_norm, norm_zero] at hv
    exact zero_ne_one hv
  obtain ⟨ε, hε, hεY⟩ : ∃ ε : ℝ, 0 < ε ∧ (Z.Nonempty → ∀ y ∈ Y, ε ≤ infDist y Z) := by
    by_cases hZne : Z.Nonempty
    · obtain ⟨ε, hε, h⟩ := hYc.exists_forall_le' (f := fun y => infDist y Z)
        (continuous_infDist_pt Z).continuousOn (a := 0) fun y hy =>
          (hZc.notMem_iff_infDist_pos hZne).1 (hYZ y hy)
      exact ⟨ε, hε, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => (hZne h).elim⟩
  classical
  set θ : 𝔽 → ℝ := fun x => if Z.Nonempty then min 1 (infDist x Z / ε) else 1 with hθ
  have hθc : Continuous θ := by
    by_cases hZne : Z.Nonempty
    · have e : θ = fun x => min 1 (infDist x Z / ε) := funext fun x => ite_eq_left hZne
      rw [e]
      exact continuous_const.min ((continuous_infDist_pt Z).div_const ε)
    · have e : θ = fun _ => 1 := funext fun x => ite_eq_right hZne
      rw [e]
      exact continuous_const
  have hθ0 : ∀ x, 0 ≤ θ x := fun x => by
    change (0 : ℝ) ≤ if Z.Nonempty then min 1 (infDist x Z / ε) else 1
    split_ifs
    · exact le_min zero_le_one (div_nonneg infDist_nonneg hε.le)
    · exact zero_le_one
  have hθ1 : ∀ x, θ x ≤ 1 := fun x => by
    change (if Z.Nonempty then min 1 (infDist x Z / ε) else 1) ≤ (1 : ℝ)
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hθZ : ∀ x ∈ Z, θ x = 0 := fun x hx => by
    have e : θ x = min 1 (infDist x Z / ε) := ite_eq_left ⟨x, hx⟩
    rw [e, infDist_zero_of_mem hx, zero_div, min_eq_right zero_le_one]
  have hθmem : ∀ x, θ x = 0 → x ∈ Z := fun x hx => by
    by_cases hZne : Z.Nonempty
    swap
    · have e : θ x = 1 := ite_eq_right hZne
      exact absurd (e.symm.trans hx) one_ne_zero
    have e : θ x = min 1 (infDist x Z / ε) := ite_eq_left hZne
    rw [e] at hx
    have h : infDist x Z / ε = 0 := by
      rcases min_choice (1 : ℝ) (infDist x Z / ε) with h | h
      · exact absurd (h.symm.trans hx) one_ne_zero
      · exact h.symm.trans hx
    rcases div_eq_zero_iff.1 h with h | h
    · exact (hZc.mem_iff_infDist_zero hZne).2 h
    · exact absurd h hε.ne'
  have hθY : ∀ y ∈ Y, θ y = 1 := fun y hy => by
    by_cases hZne : Z.Nonempty
    swap
    · exact ite_eq_right hZne
    have e : θ y = min 1 (infDist y Z / ε) := ite_eq_left hZne
    rw [e, min_eq_left]
    rw [le_div_iff₀ hε, one_mul]
    exact hεY hZne y hy
  set τc : ℝ → ℝ := fun t => max τ₀ (min t τ₁) with hτc
  have hτcm : ∀ t, τc t ∈ Icc τ₀ τ₁ := fun t =>
    ⟨le_max_left _ _, max_le h01'.le (min_le_right _ _)⟩
  have hτcv : ∀ t ∈ Icc τ₀ τ₁, τc t = t := fun t ht => by
    change max τ₀ (min t τ₁) = t
    rw [min_eq_left ht.2, max_eq_right ht.1]
  set am : ℝ × ℝ × 𝔽 × 𝔽 → ℝ := fun w => τc w.2.1 - (τc w.2.1 - τ₀) *
    max 0 (min (w.1 * (2 * θ w.2.2.1 + 1))
      (min (θ w.2.2.1) (2 * θ w.2.2.1 + 1 - w.1 * (2 * θ w.2.2.1 + 1)))) with ham
  set mu : ℝ × ℝ × 𝔽 × 𝔽 → ℝ := fun w =>
    max 0 (min 1 (w.1 * (2 * θ w.2.2.1 + 1) - θ w.2.2.1)) with hmu
  have hamm : ∀ w, am w ∈ Icc τ₀ τ₁ := by
    intro w
    set m : ℝ := max 0 (min (w.1 * (2 * θ w.2.2.1 + 1))
      (min (θ w.2.2.1) (2 * θ w.2.2.1 + 1 - w.1 * (2 * θ w.2.2.1 + 1)))) with hm
    have hm0 : 0 ≤ m := le_max_left _ _
    have hm1 : m ≤ 1 := max_le zero_le_one
      ((min_le_right _ _).trans ((min_le_left _ _).trans (hθ1 _)))
    have hc := hτcm w.2.1
    have h1 := mul_nonneg (sub_nonneg.2 hc.1) hm0
    have h2 := mul_le_of_le_one_right (sub_nonneg.2 hc.1) hm1
    change τc w.2.1 - (τc w.2.1 - τ₀) * m ∈ Icc τ₀ τ₁
    exact ⟨by linarith, by linarith [hc.2]⟩
  have hmum : ∀ w, mu w ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  set zf : ℝ × ℝ × 𝔽 × 𝔽 → 𝔼 n := fun w => b1 (τc w.2.1) w.2.2.1 +
    w.1 • (b2 (τc w.2.1) w.2.2.1 - b1 (τc w.2.1) w.2.2.1) with hzf
  set wf : ℝ × ℝ × 𝔽 × 𝔽 → 𝔼 n := fun w => Af (am w, (w.2.2.1, w.2.2.2)) +
    mu w • (Bf (am w, (w.2.2.1, w.2.2.2)) - Af (am w, (w.2.2.1, w.2.2.2))) with hwf
  set P : ℝ × ℝ × 𝔽 × 𝔽 → TangentBundle (closedModel n) M := fun w =>
    tangentMap 𝓘(ℝ, 𝔼 n) (closedModel n) c.toFun
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔼 n)).symm (zf w, wf w)) with hP
  set OW : Set (ℝ × ℝ × 𝔽 × 𝔽) := {w | w.2.2.1 ∈ W} with hOW
  have hOWo : IsOpen OW := hW.preimage (by fun_prop)
  have hτcc : Continuous τc := continuous_const.max (continuous_id.min continuous_const)
  have hθw : Continuous fun w : ℝ × ℝ × 𝔽 × 𝔽 => θ w.2.2.1 := hθc.comp (by fun_prop)
  have hpw : Continuous fun w : ℝ × ℝ × 𝔽 × 𝔽 => w.1 * (2 * θ w.2.2.1 + 1) :=
    continuous_fst.mul ((continuous_const.mul hθw).add continuous_const)
  have htw : Continuous fun w : ℝ × ℝ × 𝔽 × 𝔽 => τc w.2.1 := hτcc.comp (by fun_prop)
  have hamc : Continuous am :=
    htw.sub ((htw.sub continuous_const).mul (continuous_const.max (hpw.min
      (hθw.min (((continuous_const.mul hθw).add continuous_const).sub hpw)))))
  have hmuc : Continuous mu := continuous_const.max (continuous_const.min (hpw.sub hθw))
  have hPc : ContinuousOn P OW := by
    have hb : ∀ b : ℝ → 𝔽 → 𝔼 n, ContinuousOn (fun w : ℝ × 𝔽 => b w.1 w.2) (Icc τ₀ τ₁ ×ˢ W) →
        ContinuousOn (fun w : ℝ × ℝ × 𝔽 × 𝔽 => b (τc w.2.1) w.2.2.1) OW := fun b hbc =>
      hbc.comp (f := fun w : ℝ × ℝ × 𝔽 × 𝔽 => (τc w.2.1, w.2.2.1))
        (htw.prodMk (by fun_prop)).continuousOn fun w hw => ⟨hτcm _, hw⟩
    have hfr : ∀ f : ℝ × (𝔽 × 𝔽) → 𝔼 n, ContinuousOn f Dm →
        ContinuousOn (fun w : ℝ × ℝ × 𝔽 × 𝔽 => f (am w, (w.2.2.1, w.2.2.2))) OW := fun f hf =>
      hf.comp (f := fun w : ℝ × ℝ × 𝔽 × 𝔽 => (am w, (w.2.2.1, w.2.2.2)))
        (hamc.prodMk (by fun_prop)).continuousOn fun w hw => ⟨hamm _, hw, mem_univ _⟩
    have hz : ContinuousOn zf OW :=
      (hb b1 hbc1).add (continuous_fst.continuousOn.smul ((hb b2 hbc2).sub (hb b1 hbc1)))
    have hw : ContinuousOn wf OW :=
      (hfr Af hAc).add (hmuc.continuousOn.smul ((hfr Bf hBc).sub (hfr Af hAc)))
    exact (c.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔼 n)).symm.continuous.comp_continuousOn
        (hz.prodMk hw))
  have hPat : ∀ w : ℝ × ℝ × 𝔽 × 𝔽, w.2.2.1 ∈ W → ContinuousAt P w := fun w hw =>
    hPc.continuousAt (hOWo.mem_nhds hw)
  set Framed : (𝔽 → TangentBundle (closedModel n) M) → Prop := fun G =>
    ∃ (y : M) (L : 𝔽 →ₗ[ℝ] (Fin n → ℝ)), Injective L ∧ ∀ v, G v = ⟨y, L v⟩ with hFramed
  have hPfr : ∀ r t : ℝ, ∀ x ∈ W, x ∈ K → Framed fun v => P (r, t, x, v) := by
    intro r t x hx hxK
    set a := am (r, t, x, 0) with ha
    set μ := mu (r, t, x, 0) with hμ
    have haI : a ∈ Icc τ₀ τ₁ := hamm _
    have hμI : μ ∈ Icc (0 : ℝ) 1 := hmum _
    obtain ⟨LA, hLA, hLAv⟩ := hAlin a haI x hx
    obtain ⟨LB, hLB, hLBv⟩ := hBlin a haI x hx
    set L : 𝔽 →ₗ[ℝ] 𝔼 n := LA + μ • (LB - LA) with hL
    have hLv : ∀ v, wf (r, t, x, v) = L v := fun v => by
      change Af (a, (x, v)) + μ • (Bf (a, (x, v)) - Af (a, (x, v))) = LA v + μ • (LB v - LA v)
      rw [hLAv, hLBv]
    have hLi : Injective L := by
      rcases hμI.1.eq_or_lt with h0 | h0
      · rw [hL, ← h0, zero_smul, add_zero]
        exact hLA
      rcases hμI.2.eq_or_lt with h1 | h1
      · rw [hL, h1, one_smul, add_sub_cancel]
        exact hLB
      have hμe : μ = r * (2 * θ x + 1) - θ x := by
        change max 0 (min 1 (r * (2 * θ x + 1) - θ x)) = r * (2 * θ x + 1) - θ x
        have e : μ = max 0 (min 1 (r * (2 * θ x + 1) - θ x)) := rfl
        rw [e] at h0 h1
        have h2 : 0 < min 1 (r * (2 * θ x + 1) - θ x) := by
          rcases lt_max_iff.1 h0 with h | h
          · exact absurd h (lt_irrefl 0)
          · exact h
        rw [max_eq_right h2.le] at h1 ⊢
        rcases min_lt_iff.1 h1 with h | h
        · exact absurd h (lt_irrefl 1)
        · exact min_eq_right h.le
      have hp1 : θ x < r * (2 * θ x + 1) := by linarith
      have hp2 : r * (2 * θ x + 1) < θ x + 1 := by linarith
      have hae : a = τc t - (τc t - τ₀) * θ x := by
        change τc t - (τc t - τ₀) * max 0 (min (r * (2 * θ x + 1))
          (min (θ x) (2 * θ x + 1 - r * (2 * θ x + 1)))) = _
        rw [min_eq_left (show θ x ≤ 2 * θ x + 1 - r * (2 * θ x + 1) by linarith),
          min_eq_right hp1.le, max_eq_right (hθ0 x)]
      rcases (hθ1 x).eq_or_lt with h2 | h2
      · have hat : a = τ₀ := by rw [hae, h2]; ring
        have e : LB = LA := by
          refine LinearMap.ext fun v => ?_
          rw [← hLAv, ← hLBv, hat]
          exact (congrArg (fun z => (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv z).2)
            (hag0 x hx v)).symm
        rw [hL, e, sub_self, smul_zero, add_zero]
        exact hLA
      refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
      by_contra hv0
      have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
      have hu : ‖v‖⁻¹ • v ∈ sphere (0 : 𝔽) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      have h3 : L (‖v‖⁻¹ • v) = 0 := by rw [map_smul, hv, smul_zero]
      refine h2.ne (hθY x ⟨hxK, a, haI, μ, hμI, _, hu, ?_⟩)
      rw [hLAv, hLBv]
      exact h3
    refine ⟨c.toFun (zf (r, t, x, 0)), (show 𝔼 n →L[ℝ] (Fin n → ℝ) from
      mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) c.toFun (zf (r, t, x, 0))).toLinearMap ∘ₗ L,
      (c.injective_mfderiv _).comp hLi, fun v => ?_⟩
    change P (r, t, x, v) = _
    have e : P (r, t, x, v) = tangentMap 𝓘(ℝ, 𝔼 n) (closedModel n) c.toFun
        ⟨zf (r, t, x, 0), L v⟩ := by
      rw [← hLv]
      rfl
    rw [e]
    rfl
  have hbF : ∀ a ∈ Icc τ₀ τ₁, ∀ x ∈ W, ∀ v, tangentMap 𝓘(ℝ, 𝔼 n) (closedModel n) c.toFun
      ⟨b1 a x, Af (a, (x, v))⟩ = (Fh a).toFun (x, v) := by
    intro a ha x hx v
    have hp : ((Fh a).toFun (x, v)).proj ∈ range c.toFun := by
      rw [toFun_proj (Fh a) (hWU hx)]
      exact hr1 a ha x hx
    have e : iF (a, (x, v)) = ⟨b1 a x, Af (a, (x, v))⟩ :=
      Bundle.TotalSpace.ext (congrArg c.inv (toFun_proj (Fh a) (hWU hx) v)) HEq.rfl
    rw [← e]
    exact c.tangentMap_tangentMap_inv hp
  have hbG : ∀ a ∈ Icc τ₀ τ₁, ∀ x ∈ W, ∀ v, tangentMap 𝓘(ℝ, 𝔼 n) (closedModel n) c.toFun
      ⟨b2 a x, Bf (a, (x, v))⟩ = derivativeField (γh a) (x, v) := by
    intro a ha x hx v
    have hp : (derivativeField (n := n) (γh a) (x, v)).proj ∈ range c.toFun := hr2 a ha x hx
    exact c.tangentMap_tangentMap_inv hp
  have hPv : ∀ w z u, zf w = z → wf w = u →
      P w = tangentMap 𝓘(ℝ, 𝔼 n) (closedModel n) c.toFun ⟨z, u⟩ := by
    rintro w z u rfl rfl
    rfl
  have hP0 : ∀ t : ℝ, ∀ x ∈ W, ∀ v, P (0, t, x, v) = (Fh (τc t)).toFun (x, v) := by
    intro t x hx v
    have h1 : am (0, t, x, v) = τc t := by
      change τc t - (τc t - τ₀) * max 0 (min (0 * (2 * θ x + 1))
        (min (θ x) (2 * θ x + 1 - 0 * (2 * θ x + 1)))) = τc t
      rw [zero_mul, sub_zero,
        min_eq_left (le_min (hθ0 x) (by linarith [hθ0 x]) : (0 : ℝ) ≤ min (θ x) (2 * θ x + 1)),
        max_self, mul_zero, sub_zero]
    have h2 : mu (0, t, x, v) = 0 := by
      change max 0 (min 1 (0 * (2 * θ x + 1) - θ x)) = 0
      rw [zero_mul, zero_sub]
      exact max_eq_left ((min_le_right _ _).trans (neg_nonpos.2 (hθ0 x)))
    rw [← hbF _ (hτcm t) x hx v]
    refine hPv _ _ _ ?_ ?_
    · change b1 (τc t) x + (0 : ℝ) • (b2 (τc t) x - b1 (τc t) x) = b1 (τc t) x
      rw [zero_smul, add_zero]
    · change Af (am (0, t, x, v), (x, v)) + mu (0, t, x, v) • _ = _
      rw [h2, zero_smul, add_zero, h1]
  have hP1 : ∀ t : ℝ, ∀ x ∈ W, ∀ v, P (1, t, x, v) = derivativeField (γh (τc t)) (x, v) := by
    intro t x hx v
    have h1 : am (1, t, x, v) = τc t := by
      change τc t - (τc t - τ₀) * max 0 (min (1 * (2 * θ x + 1))
        (min (θ x) (2 * θ x + 1 - 1 * (2 * θ x + 1)))) = τc t
      rw [one_mul, sub_self, min_eq_right (hθ0 x),
        min_eq_right (by linarith [hθ0 x] : (0 : ℝ) ≤ 2 * θ x + 1), max_self, mul_zero, sub_zero]
    have h2 : mu (1, t, x, v) = 1 := by
      change max 0 (min 1 (1 * (2 * θ x + 1) - θ x)) = 1
      rw [one_mul, min_eq_left (by linarith [hθ0 x]), max_eq_right zero_le_one]
    rw [← hbG _ (hτcm t) x hx v]
    refine hPv _ _ _ ?_ ?_
    · change b1 (τc t) x + (1 : ℝ) • (b2 (τc t) x - b1 (τc t) x) = b2 (τc t) x
      rw [one_smul, add_sub_cancel]
    · change Af (am (1, t, x, v), (x, v)) + mu (1, t, x, v) •
        (Bf (am (1, t, x, v), (x, v)) - Af (am (1, t, x, v), (x, v))) = _
      rw [h2, one_smul, add_sub_cancel, h1]
  have hPσ : ∀ r : ℝ, ∀ x ∈ W, ∀ v, P (r, τ₀, x, v) = (Fh τ₀).toFun (x, v) := by
    intro r x hx v
    have hc : τc τ₀ = τ₀ := hτcv τ₀ (left_mem_Icc.2 h01'.le)
    have h1 : am (r, τ₀, x, v) = τ₀ := by
      change τc τ₀ - (τc τ₀ - τ₀) * _ = τ₀
      rw [hc, sub_self, zero_mul, sub_zero]
    have hm : τ₀ ∈ Icc τ₀ τ₁ := left_mem_Icc.2 h01'.le
    have hb : b2 τ₀ x = b1 τ₀ x := (congrArg (fun z => c.inv z.proj) (hag0 x hx 0)).symm
    have hf : Bf (τ₀, (x, v)) = Af (τ₀, (x, v)) :=
      (congrArg (fun z => (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv z).2) (hag0 x hx v)).symm
    rw [← hbF _ hm x hx v]
    refine hPv _ _ _ ?_ ?_
    · change b1 (τc τ₀) x + r • (b2 (τc τ₀) x - b1 (τc τ₀) x) = b1 τ₀ x
      rw [hc, hb, sub_self, smul_zero, add_zero]
    · change Af (am (r, τ₀, x, v), (x, v)) + mu (r, τ₀, x, v) •
        (Bf (am (r, τ₀, x, v), (x, v)) - Af (am (r, τ₀, x, v), (x, v))) = _
      rw [h1, hf, sub_self, smul_zero, add_zero]
  have hPZ : ∀ r t : ℝ, ∀ x ∈ W, θ x = 0 → ∀ v, P (r, t, x, v) = (Fh (τc t)).toFun (x, v) := by
    intro r t x hx h0 v
    have hxZ := hθmem x h0
    have h1 : am (r, t, x, v) = τc t := by
      change τc t - (τc t - τ₀) * max 0 (min (r * (2 * θ x + 1))
        (min (θ x) (2 * θ x + 1 - r * (2 * θ x + 1)))) = τc t
      rw [max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans h0.le)), mul_zero,
        sub_zero]
    have he := heqB _ (hτcm t) x hxZ.1 hx
    rw [← hbF _ (hτcm t) x hx v]
    refine hPv _ _ _ ?_ ?_
    · change b1 (τc t) x + r • (b2 (τc t) x - b1 (τc t) x) = b1 (τc t) x
      rw [← he.1, sub_self, smul_zero, add_zero]
    · change Af (am (r, t, x, v), (x, v)) + mu (r, t, x, v) •
        (Bf (am (r, t, x, v), (x, v)) - Af (am (r, t, x, v), (x, v))) = _
      rw [h1, ← he.2 v, sub_self, smul_zero, add_zero]
  set uf : ℝ × ℝ × 𝔽 × 𝔽 → ℝ := fun w => (w.2.1 - τ₁) / (τ₂ - τ₁) with huf
  set κ : ℝ × ℝ × 𝔽 × 𝔽 → ℝ := fun w => w.1 * θ w.2.2.1 with hκ
  set ρ : ℝ × ℝ × 𝔽 × 𝔽 → ℝ := fun w => w.1 * (1 - 2 * uf w / κ w) with hρ
  set bt : ℝ × ℝ × 𝔽 × 𝔽 → ℝ := fun w =>
    τ₁ + (τ₂ - τ₁) * ((uf w - κ w / 2) / (1 - κ w / 2)) with hbt
  set G1 : ℝ × ℝ × 𝔽 × 𝔽 → TangentBundle (closedModel n) M := fun w =>
    P (ρ w, τ₁, w.2.2.1, w.2.2.2) with hG1
  set G2 : ℝ × ℝ × 𝔽 × 𝔽 → TangentBundle (closedModel n) M := fun w =>
    (Fh (bt w)).toFun (w.2.2.1, w.2.2.2) with hG2
  set Hf : ℝ × ℝ × 𝔽 × 𝔽 → TangentBundle (closedModel n) M := fun w =>
    if uf w ≤ κ w / 2 then G1 w else G2 w with hHf
  set Fw : ℝ × ℝ × 𝔽 × 𝔽 → TangentBundle (closedModel n) M := fun w =>
    (Fh w.2.1).toFun (w.2.2.1, w.2.2.2) with hFw
  set E : ℝ × ℝ × 𝔽 × 𝔽 → TangentBundle (closedModel n) M := fun w =>
    if w.2.1 ≤ τ₁ then (if w.2.1 ≤ τ₀ then Fw w else P w)
    else (if w.2.1 ≤ τ₂ then Hf w else Fw w) with hEdef
  set S : Set (ℝ × ℝ × 𝔽 × 𝔽) := {w | w.1 ∈ Icc (0 : ℝ) 1 ∧ w.2.2.1 ∈ K} with hS
  have hd : 0 < τ₂ - τ₁ := sub_pos.2 h12'
  have hucont : Continuous uf :=
    ((continuous_fst.comp continuous_snd).sub continuous_const).div_const _
  have hκc : Continuous κ := continuous_fst.mul hθw
  have hκI : ∀ w ∈ S, κ w ∈ Icc (0 : ℝ) 1 := fun w hw =>
    ⟨mul_nonneg hw.1.1 (hθ0 _), (mul_le_of_le_one_left (hθ0 _) hw.1.2).trans (hθ1 _)⟩
  have hTc : τc τ₁ = τ₁ := hτcv τ₁ (right_mem_Icc.2 h01'.le)
  have hG10 : ∀ w ∈ S, uf w = 0 → κ w = 0 → G1 w = (Fh τ₁).toFun (w.2.2.1, w.2.2.2) := by
    intro w hw h0 hk
    have hx : w.2.2.1 ∈ W := hKW hw.2
    have e : ρ w = w.1 := by
      change w.1 * (1 - 2 * uf w / κ w) = w.1
      rw [h0, mul_zero, zero_div, sub_zero, mul_one]
    change P (ρ w, τ₁, w.2.2.1, w.2.2.2) = _
    rw [e]
    rcases mul_eq_zero.1 hk with h | h
    · rw [h, hP0 τ₁ _ hx, hTc]
    · rw [hPZ w.1 τ₁ _ hx h, hTc]
  have hHτ₁ : ∀ w ∈ S, uf w = 0 → Hf w = P (w.1, τ₁, w.2.2.1, w.2.2.2) := by
    intro w hw h0
    have h : uf w ≤ κ w / 2 := by
      rw [h0]
      exact div_nonneg (hκI w hw).1 zero_le_two
    have e : ρ w = w.1 := by
      change w.1 * (1 - 2 * uf w / κ w) = w.1
      rw [h0, mul_zero, zero_div, sub_zero, mul_one]
    change (if uf w ≤ κ w / 2 then G1 w else G2 w) = _
    rw [ite_eq_left h]
    change P (ρ w, τ₁, w.2.2.1, w.2.2.2) = _
    rw [e]
  have hHτ₂ : ∀ w ∈ S, w.2.1 = τ₂ → Hf w = (Fh τ₂).toFun (w.2.2.1, w.2.2.2) := by
    intro w hw ht
    have hu : uf w = 1 := by
      change (w.2.1 - τ₁) / (τ₂ - τ₁) = 1
      rw [ht, div_self hd.ne']
    have hk := hκI w hw
    have h : ¬uf w ≤ κ w / 2 := by
      rw [hu, not_le]
      linarith [hk.2]
    have e : bt w = τ₂ := by
      change τ₁ + (τ₂ - τ₁) * ((uf w - κ w / 2) / (1 - κ w / 2)) = τ₂
      rw [hu, div_self (by linarith [hk.2] : 1 - κ w / 2 ≠ 0)]
      ring
    change (if uf w ≤ κ w / 2 then G1 w else G2 w) = _
    rw [ite_eq_right h]
    change (Fh (bt w)).toFun _ = _
    rw [e]
  have hFwc : ContinuousOn Fw S :=
    hFhc.comp (f := fun w : ℝ × ℝ × 𝔽 × 𝔽 => (w.2.1, (w.2.2.1, w.2.2.2))) (by fun_prop)
      fun w hw => ⟨mem_univ _, hWU (hKW hw.2), mem_univ _⟩
  set S₁ : Set (ℝ × ℝ × 𝔽 × 𝔽) := S ∩ {w | τ₁ ≤ w.2.1} with hS₁
  have hu0 : ∀ w ∈ S₁, 0 ≤ uf w := fun w hw => div_nonneg (sub_nonneg.2 hw.2) hd.le
  have hρI : ∀ w ∈ S₁, uf w ≤ κ w / 2 → 0 ≤ ρ w ∧ ρ w ≤ w.1 := by
    intro w hw h
    have hl := hw.1.1.1
    have hq : 0 ≤ 2 * uf w / κ w ∧ 2 * uf w / κ w ≤ 1 := by
      have hk := (hκI w hw.1).1
      refine ⟨div_nonneg (mul_nonneg zero_le_two (hu0 w hw)) hk, ?_⟩
      exact div_le_one_of_le₀ (by linarith) hk
    refine ⟨mul_nonneg hl (by linarith [hq.2]), ?_⟩
    exact mul_le_of_le_one_right hl (by linarith [hq.1])
  have hG1c : ContinuousOn G1 (S₁ ∩ {w | uf w ≤ κ w / 2}) := by
    intro w₀ hw₀
    have hx₀ : w₀.2.2.1 ∈ W := hKW hw₀.1.1.2
    have hcoord : Continuous fun q : ℝ × ℝ × 𝔽 × 𝔽 => (q.1, τ₁, q.2.2.1, q.2.2.2) := by fun_prop
    by_cases hk : κ w₀ = 0
    swap
    · have h1 : ContinuousAt ρ w₀ :=
        continuous_fst.continuousAt.mul (continuousAt_const.sub
          ((continuousAt_const.mul hucont.continuousAt).div hκc.continuousAt hk))
      have h2 : ContinuousAt (fun q : ℝ × ℝ × 𝔽 × 𝔽 => (ρ q, τ₁, q.2.2.1, q.2.2.2)) w₀ :=
        h1.prodMk (by fun_prop : Continuous fun q : ℝ × ℝ × 𝔽 × 𝔽 =>
          (τ₁, q.2.2.1, q.2.2.2)).continuousAt
      exact (ContinuousAt.comp (g := P) (hPat _ hx₀) h2).continuousWithinAt
    have hu : uf w₀ = 0 := by
      have h : uf w₀ ≤ κ w₀ / 2 := hw₀.2
      rw [hk, zero_div] at h
      exact le_antisymm h (hu0 w₀ hw₀.1)
    have hval : G1 w₀ = (Fh τ₁).toFun (w₀.2.2.1, w₀.2.2.2) := hG10 w₀ hw₀.1.1 hu hk
    change Tendsto G1 (𝓝[S₁ ∩ {w | uf w ≤ κ w / 2}] w₀) (𝓝 (G1 w₀))
    rcases mul_eq_zero.1 hk with hl | hθx
    · have h1 : Tendsto ρ (𝓝[S₁ ∩ {w | uf w ≤ κ w / 2}] w₀) (𝓝 0) := by
        have h2 : Tendsto (fun q : ℝ × ℝ × 𝔽 × 𝔽 => q.1)
            (𝓝[S₁ ∩ {w | uf w ≤ κ w / 2}] w₀) (𝓝 0) :=
          hl ▸ continuous_fst.continuousWithinAt
        exact squeeze_zero' (Filter.eventually_of_mem self_mem_nhdsWithin
          fun q hq => (hρI q hq.1 hq.2).1) (Filter.eventually_of_mem self_mem_nhdsWithin
          fun q hq => (hρI q hq.1 hq.2).2) h2
      have h3 : Tendsto (fun q : ℝ × ℝ × 𝔽 × 𝔽 => (ρ q, τ₁, q.2.2.1, q.2.2.2))
          (𝓝[S₁ ∩ {w | uf w ≤ κ w / 2}] w₀) (𝓝 (0, τ₁, w₀.2.2.1, w₀.2.2.2)) :=
        h1.prodMk_nhds ((by fun_prop : Continuous fun q : ℝ × ℝ × 𝔽 × 𝔽 =>
          (τ₁, q.2.2.1, q.2.2.2)).continuousWithinAt)
      have h4 : G1 w₀ = P (0, τ₁, w₀.2.2.1, w₀.2.2.2) := by
        rw [hval, hP0 τ₁ _ hx₀, hTc]
      rw [h4]
      exact (hPat (0, τ₁, w₀.2.2.1, w₀.2.2.2) hx₀).tendsto.comp h3
    · intro V hV
      have h1 : ∀ᶠ y in 𝓝 (w₀.2.2.1, w₀.2.2.2), ∀ r ∈ Icc (0 : ℝ) 1,
          P (r, τ₁, y.1, y.2) ∈ V := by
        refine isCompact_Icc.eventually_forall_of_forall_eventually fun r _ => ?_
        have h2 : P (r, τ₁, w₀.2.2.1, w₀.2.2.2) = G1 w₀ := by
          rw [hval, hPZ r τ₁ _ hx₀ hθx, hTc]
        have h3 : ContinuousAt (fun z : (𝔽 × 𝔽) × ℝ => P (z.2, τ₁, z.1.1, z.1.2))
            ((w₀.2.2.1, w₀.2.2.2), r) :=
          ContinuousAt.comp (g := P) (f := fun z : (𝔽 × 𝔽) × ℝ => (z.2, τ₁, z.1.1, z.1.2))
            (hPat _ hx₀) (by fun_prop : Continuous fun z : (𝔽 × 𝔽) × ℝ =>
              (z.2, τ₁, z.1.1, z.1.2)).continuousAt
        exact h3.preimage_mem_nhds (h2.symm ▸ hV)
      have h4 : ∀ᶠ q in 𝓝[S₁ ∩ {w | uf w ≤ κ w / 2}] w₀, ∀ r ∈ Icc (0 : ℝ) 1,
          P (r, τ₁, q.2.2.1, q.2.2.2) ∈ V :=
        ((by fun_prop : Continuous fun q : ℝ × ℝ × 𝔽 × 𝔽 =>
          (q.2.2.1, q.2.2.2)).continuousWithinAt).eventually h1
      refine mem_map.2 ?_
      filter_upwards [h4, self_mem_nhdsWithin] with q hq hqm
      exact hq (ρ q) ⟨(hρI q hqm.1 hqm.2).1, (hρI q hqm.1 hqm.2).2.trans hqm.1.1.1.2⟩
  have hG2c : ContinuousOn G2 (S₁ ∩ {w | κ w / 2 ≤ uf w}) := by
    have h1 : ContinuousOn bt (S₁ ∩ {w | κ w / 2 ≤ uf w}) :=
      continuousOn_const.add (continuousOn_const.mul
        ((hucont.sub (hκc.div_const 2)).continuousOn.div
          (continuous_const.sub (hκc.div_const 2)).continuousOn
          fun w hw => by
            have := (hκI w hw.1.1).2
            exact ne_of_gt (by linarith)))
    exact hFhc.comp (f := fun w : ℝ × ℝ × 𝔽 × 𝔽 => (bt w, (w.2.2.1, w.2.2.2)))
      (h1.prodMk (by fun_prop : Continuous fun w : ℝ × ℝ × 𝔽 × 𝔽 =>
        (w.2.2.1, w.2.2.2)).continuousOn)
      fun w hw => ⟨mem_univ _, hWU (hKW hw.1.1.2), mem_univ _⟩
  have hHc : ContinuousOn Hf S₁ := by
    refine ContinuousOn.if (fun w hw => ?_) (hG1c.mono fun w hw => ⟨hw.1, ?_⟩)
      (hG2c.mono fun w hw => ⟨hw.1, ?_⟩)
    · have he : uf w = κ w / 2 := frontier_le_subset_eq hucont (hκc.div_const 2) hw.2
      have hx : w.2.2.1 ∈ W := hKW hw.1.1.2
      have e2 : G2 w = (Fh τ₁).toFun (w.2.2.1, w.2.2.2) := by
        have e : bt w = τ₁ := by
          change τ₁ + (τ₂ - τ₁) * ((uf w - κ w / 2) / (1 - κ w / 2)) = τ₁
          rw [he, sub_self, zero_div, mul_zero, add_zero]
        change (Fh (bt w)).toFun _ = _
        rw [e]
      rw [e2]
      by_cases hk : κ w = 0
      · exact hG10 w hw.1.1 (by rw [he, hk, zero_div]) hk
      have e : ρ w = 0 := by
        change w.1 * (1 - 2 * uf w / κ w) = 0
        rw [he, show 2 * (κ w / 2) = κ w by ring, div_self hk, sub_self, mul_zero]
      change P (ρ w, τ₁, w.2.2.1, w.2.2.2) = _
      rw [e, hP0 τ₁ _ hx, hTc]
    · exact closure_minimal Subset.rfl (isClosed_le hucont (hκc.div_const 2)) hw.2
    · exact closure_minimal (show {q | ¬uf q ≤ κ q / 2} ⊆ {q | κ q / 2 ≤ uf q} from
        fun q hq => (not_le.1 hq).le) (isClosed_le (hκc.div_const 2) hucont) hw.2
  have htc : Continuous fun w : ℝ × ℝ × 𝔽 × 𝔽 => w.2.1 := by fun_prop
  have hEc : ContinuousOn E S := by
    have hE1 : ContinuousOn (fun w => if w.2.1 ≤ τ₀ then Fw w else P w) S := by
      refine ContinuousOn.if (fun w hw => ?_) (hFwc.mono inter_subset_left)
        (hPc.mono fun w hw => hKW hw.1.2)
      have he : w.2.1 = τ₀ := frontier_le_subset_eq htc continuous_const hw.2
      have hx : w.2.2.1 ∈ W := hKW hw.1.2
      have e : w = (w.1, τ₀, w.2.2.1, w.2.2.2) := by rw [← he]
      conv_rhs => rw [e]
      rw [hPσ _ _ hx]
      change (Fh w.2.1).toFun _ = _
      rw [he]
    have hE2 : ContinuousOn (fun w => if w.2.1 ≤ τ₂ then Hf w else Fw w) S₁ := by
      refine ContinuousOn.if (fun w hw => ?_) (hHc.mono inter_subset_left)
        (hFwc.mono fun w hw => hw.1.1)
      have he : w.2.1 = τ₂ := frontier_le_subset_eq htc continuous_const hw.2
      rw [hHτ₂ w hw.1.1 he]
      change _ = (Fh w.2.1).toFun _
      rw [he]
    refine ContinuousOn.if (fun w hw => ?_) (hE1.mono inter_subset_left)
      (hE2.mono fun w hw => ⟨hw.1, ?_⟩)
    · have he : w.2.1 = τ₁ := frontier_le_subset_eq htc continuous_const hw.2
      have hu : uf w = 0 := by
        change (w.2.1 - τ₁) / (τ₂ - τ₁) = 0
        rw [he, sub_self, zero_div]
      rw [ite_eq_right (show ¬w.2.1 ≤ τ₀ by rw [he]; exact not_le.2 h01'),
        ite_eq_left (show w.2.1 ≤ τ₂ by rw [he]; exact h12'.le), hHτ₁ w hw.1 hu, ← he]
    · exact closure_minimal (show {q : ℝ × ℝ × 𝔽 × 𝔽 | ¬q.2.1 ≤ τ₁} ⊆ {q | τ₁ ≤ q.2.1} from
        fun q hq => (not_le.1 hq).le) (isClosed_le continuous_const htc) hw.2
  have hEA : ∀ w : ℝ × ℝ × 𝔽 × 𝔽, w.2.1 ≤ τ₀ → E w = Fw w := fun w h => by
    change (if w.2.1 ≤ τ₁ then _ else _) = _
    rw [ite_eq_left (h.trans h01'.le), ite_eq_left h]
  have hEB : ∀ w : ℝ × ℝ × 𝔽 × 𝔽, τ₀ < w.2.1 → w.2.1 ≤ τ₁ → E w = P w := fun w h h' => by
    change (if w.2.1 ≤ τ₁ then _ else _) = _
    rw [ite_eq_left h', ite_eq_right (not_le.2 h)]
  have hEC : ∀ w : ℝ × ℝ × 𝔽 × 𝔽, τ₁ < w.2.1 → w.2.1 ≤ τ₂ → E w = Hf w := fun w h h' => by
    change (if w.2.1 ≤ τ₁ then _ else _) = _
    rw [ite_eq_right (not_le.2 h), ite_eq_left h']
  have hED : ∀ w : ℝ × ℝ × 𝔽 × 𝔽, τ₂ < w.2.1 → E w = Fw w := fun w h => by
    change (if w.2.1 ≤ τ₁ then _ else _) = _
    rw [ite_eq_right (not_le.2 (h12'.trans h)), ite_eq_right (not_le.2 h)]
  have hH0 : ∀ w : ℝ × ℝ × 𝔽 × 𝔽, τ₁ < w.2.1 → κ w = 0 → Hf w = Fw w := by
    intro w ht hk
    have hu : 0 < uf w := div_pos (sub_pos.2 ht) hd
    have h : ¬uf w ≤ κ w / 2 := by
      rw [hk, zero_div]
      exact not_le.2 hu
    have e : bt w = w.2.1 := by
      change τ₁ + (τ₂ - τ₁) * ((uf w - κ w / 2) / (1 - κ w / 2)) = w.2.1
      rw [hk, zero_div, sub_zero, sub_zero, div_one]
      change τ₁ + (τ₂ - τ₁) * ((w.2.1 - τ₁) / (τ₂ - τ₁)) = w.2.1
      rw [mul_div_cancel₀ _ hd.ne']
      ring
    change (if uf w ≤ κ w / 2 then G1 w else G2 w) = _
    rw [ite_eq_right h]
    change (Fh (bt w)).toFun _ = (Fh w.2.1).toFun _
    rw [e]
  have hE0 : ∀ t : ℝ, ∀ x ∈ W, ∀ v, E (0, t, x, v) = (Fh t).toFun (x, v) := by
    intro t x hx v
    rcases le_or_gt t τ₀ with h | h
    · exact hEA _ h
    rcases le_or_gt t τ₁ with h1 | h1
    · rw [hEB _ h h1, hP0 t x hx, hτcv t ⟨h.le, h1⟩]
    rcases le_or_gt t τ₂ with h2 | h2
    · rw [hEC _ h1 h2, hH0 _ h1 (zero_mul _)]
    · exact hED _ h2
  have hEfr : ∀ l t : ℝ, ∀ x ∈ K, Framed fun v => E (l, t, x, v) := by
    intro l t x hxK
    have hx : x ∈ W := hKW hxK
    have hF' : ∀ a : ℝ, Framed fun v => (Fh a).toFun (x, v) := fun a => (Fh a).linear x (hWU hx)
    rcases le_or_gt t τ₀ with h | h
    · have e : (fun v => E (l, t, x, v)) = fun v => (Fh t).toFun (x, v) :=
        funext fun v => hEA _ h
      exact e ▸ hF' t
    rcases le_or_gt t τ₁ with h1 | h1
    · have e : (fun v => E (l, t, x, v)) = fun v => P (l, t, x, v) := funext fun v => hEB _ h h1
      exact e ▸ hPfr l t x hx hxK
    rcases le_or_gt t τ₂ with h2 | h2
    swap
    · have e : (fun v => E (l, t, x, v)) = fun v => (Fh t).toFun (x, v) :=
        funext fun v => hED _ h2
      exact e ▸ hF' t
    by_cases h3 : uf (l, t, x, 0) ≤ κ (l, t, x, 0) / 2
    · have e : (fun v => E (l, t, x, v)) = fun v => P (ρ (l, t, x, 0), τ₁, x, v) :=
        funext fun v => (hEC _ h1 h2).trans (ite_eq_left h3)
      exact e ▸ hPfr _ τ₁ x hx hxK
    · have e : (fun v => E (l, t, x, v)) = fun v => (Fh (bt (l, t, x, 0))).toFun (x, v) :=
        funext fun v => (hEC _ h1 h2).trans (ite_eq_right h3)
      exact e ▸ hF' _
  set Φ : I → I → 𝔽 × 𝔽 → TangentBundle (closedModel n) M := fun s t z =>
    if z.1 ∈ K then E ((s : ℝ) * lam z.1, (t : ℝ), z.1, z.2) else (F t).toFun z with hΦ
  have hΦin : ∀ s t z, z.1 ∈ K → Φ s t z = E ((s : ℝ) * lam z.1, (t : ℝ), z.1, z.2) :=
    fun s t z h => ite_eq_left h
  have hΦout : ∀ s t z, z.1 ∉ K → Φ s t z = (F t).toFun z := fun s t z h => ite_eq_right h
  have hΦF : ∀ (s t : I) (z : 𝔽 × 𝔽), (s : ℝ) * lam z.1 = 0 → Φ s t z = (F t).toFun z := by
    intro s t z h
    by_cases hz : z.1 ∈ K
    swap
    · exact hΦout s t z hz
    rw [hΦin s t z hz, h, hE0 _ _ (hKW hz), hFhv]
  have hK₁sub : K₁ ⊆ interior K := hK₁K
  have hΦc : ContinuousOn (fun w : (I × I) × (𝔽 × 𝔽) => Φ w.1.1 w.1.2 w.2)
      (univ ×ˢ (U ×ˢ univ)) := by
    refine continuousOn_of_locally_continuousOn fun w _ => ?_
    have hpr : Continuous fun w : (I × I) × (𝔽 × 𝔽) => w.2.1 := by fun_prop
    by_cases hw : w.2.1 ∈ interior K
    · refine ⟨(fun w : (I × I) × (𝔽 × 𝔽) => w.2.1) ⁻¹' interior K,
        isOpen_interior.preimage hpr, hw, ?_⟩
      have hs : Continuous fun w : (I × I) × (𝔽 × 𝔽) =>
          ((w.1.1 : ℝ) * lam w.2.1, (w.1.2 : ℝ), w.2.1, w.2.2) :=
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
          (lam.continuous.comp hpr)).prodMk
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
            (hpr.prodMk (continuous_snd.comp continuous_snd)))
      refine (hEc.comp hs.continuousOn fun q hq => ?_).congr fun q hq =>
        hΦin _ _ _ (interior_subset hq.2)
      exact ⟨⟨mul_nonneg q.1.1.2.1 (hlam _).1, (mul_le_of_le_one_left (hlam _).1 q.1.1.2.2).trans (hlam _).2⟩,
        interior_subset hq.2⟩
    · refine ⟨(fun w : (I × I) × (𝔽 × 𝔽) => w.2.1) ⁻¹' K₁ᶜ,
        hK₁.isClosed.isOpen_compl.preimage hpr, fun h => hw (hK₁sub h), ?_⟩
      have h1 : ContinuousOn (fun w : (I × I) × (𝔽 × 𝔽) => (F w.1.2).toFun w.2)
          (univ ×ˢ (U ×ˢ univ)) :=
        hFc.comp (f := fun w : (I × I) × (𝔽 × 𝔽) => (w.1.2, w.2)) (by fun_prop)
          fun q hq => ⟨mem_univ _, hq.2⟩
      refine (h1.mono inter_subset_left).congr fun q hq => hΦF _ _ _ ?_
      have h0 : lam q.2.1 = 0 := hlam0 fun h => hq.2 (interior_subset h)
      rw [h0, mul_zero]
  have hΦfr : ∀ (s t : I), ∀ x ∈ U, Framed fun v => Φ s t (x, v) := by
    intro s t x hx
    by_cases hxK : x ∈ K
    · have e : (fun v => Φ s t (x, v)) = fun v => E ((s : ℝ) * lam x, (t : ℝ), x, v) :=
        funext fun v => hΦin _ _ _ hxK
      exact e ▸ hEfr _ _ x hxK
    · have e : (fun v => Φ s t (x, v)) = fun v => (F t).toFun (x, v) :=
        funext fun v => hΦout _ _ _ hxK
      exact e ▸ (F t).linear x hx
  set fam : I → I → FrameFieldOn n (M := M) U := fun s t =>
    ⟨Φ s t, hΦc.comp (f := fun z : 𝔽 × 𝔽 => ((s, t), z)) (by fun_prop)
      fun z hz => ⟨mem_univ _, hz⟩, hΦfr s t⟩ with hfam
  have hsub : interior K₂ ⊆ K :=
    interior_subset.trans (hK₂K₁.trans (interior_subset.trans (hK₁sub.trans interior_subset)))
  have h1v : ((1 : I) : ℝ) = 1 := rfl
  have hfin : ∀ (t : I) (x : 𝔽) (v : 𝔽), x ∈ K → Φ 1 t (x, v) = E (lam x, (t : ℝ), x, v) := by
    intro t x v hx
    rw [hΦin _ _ _ hx, h1v, one_mul]
  have hlamS : ∀ x ∈ K, (lam x, (0 : ℝ), x, (0 : 𝔽)) ∈ S := fun x hx => ⟨hlam x, hx⟩
  refine ⟨fun t => fam 1 t, interior K₂, K, isOpen_interior, hCK₂, hsub.trans hKW, hK,
    disjoint_left.2 fun x hx => (hKW' hx).2, ⟨⟨fam, ?_, fun t => ?_, fun t => rfl,
      fun s t x v hx => hΦout s t (x, v) hx, fun s t ht => ?_⟩⟩, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t x hx v => ?_, fun t ht x hx => ?_,
    fun t ht x hx => ?_⟩
  · exact hΦc
  · refine funext fun z => hΦF 0 t z ?_
    rw [show ((0 : I) : ℝ) = 0 from rfl, zero_mul]
  · refine funext fun z => ?_
    change Φ s t z = (F t).toFun z
    by_cases hz : z.1 ∈ K
    swap
    · exact hΦout s t z hz
    rw [hΦin s t z hz, ← hFhv t]
    rcases ht with rfl | rfl
    · exact hEA _ h00
    have h21 : τ₂ ≤ 1 := σ₂.2.2
    rcases h21.lt_or_eq with h | h
    · exact hED _ h
    have h1 : ((1 : I) : ℝ) = τ₂ := h.symm
    have hw : ((s : ℝ) * lam z.1, ((1 : I) : ℝ), z.1, z.2) ∈ S :=
      ⟨⟨mul_nonneg s.2.1 (hlam _).1, (mul_le_of_le_one_left (hlam _).1 s.2.2).trans (hlam _).2⟩, hz⟩
    rw [hEC _ (by rw [h1]; exact h12') h1.le, hHτ₂ _ hw h1]
    change _ = (Fh ((1 : I) : ℝ)).toFun _
    rw [h1]
  · refine funext fun z => ?_
    change Φ 1 t z = (F t).toFun z
    by_cases hz : z.1 ∈ K
    swap
    · exact hΦout 1 t z hz
    rw [hfin t z.1 z.2 hz, ← hFhv t]
    exact hEA _ (show (t : ℝ) ≤ τ₀ from ht)
  · refine funext fun z => ?_
    change Φ 1 t z = (F t).toFun z
    by_cases hz : z.1 ∈ K
    swap
    · exact hΦout 1 t z hz
    rw [hfin t z.1 z.2 hz, ← hFhv t]
    have h : τ₂ ≤ (t : ℝ) := ht
    rcases h.lt_or_eq with h | h
    · exact hED _ h
    have hw : (lam z.1, (t : ℝ), z.1, z.2) ∈ S := ⟨hlam _, hz⟩
    rw [hEC _ (by change τ₁ < (t : ℝ); rw [← h]; exact h12') h.symm.le, hHτ₂ _ hw h.symm]
    change _ = (Fh (t : ℝ)).toFun _
    rw [← h]
  · rintro ⟨x, v⟩ ⟨hx, -⟩
    have hxK := hsub hx
    have hxW := hKW hxK
    change Φ 1 t (x, v) = derivativeField (γ t) (x, v)
    have h1 : lam x = 1 := hlam1 (interior_subset hx)
    have htI : (t : ℝ) ∈ Icc τ₀ τ₁ := ht
    rw [hfin t x v hxK, h1, ← hγhv t]
    rcases htI.1.lt_or_eq with h | h
    · rw [hEB _ h htI.2, hP1 _ x hxW, hτcv _ htI]
    · rw [hEA _ h.symm.le]
      change (Fh (t : ℝ)).toFun (x, v) = _
      rw [← h]
      exact hag0 x hxW v
  · change Φ 1 t (x, v) = (F t).toFun (x, v)
    by_cases hxK : x ∈ K
    swap
    · exact hΦout 1 t (x, v) hxK
    have hxW := hKW hxK
    have h0 : θ x = 0 := hθZ x ⟨subset_closure hx, hxK⟩
    rw [hfin t x v hxK, ← hFhv t]
    rcases le_or_gt (t : ℝ) τ₀ with h | h
    · exact hEA _ h
    rcases le_or_gt (t : ℝ) τ₁ with h1 | h1
    · rw [hEB _ h h1, hPZ _ _ x hxW h0, hτcv _ ⟨h.le, h1⟩]
    rcases le_or_gt (t : ℝ) τ₂ with h2 | h2
    · rw [hEC _ h1 h2, hH0 _ h1 (show lam x * θ x = 0 by rw [h0, mul_zero])]
    · exact hED _ h2
  · have htI : (t : ℝ) ∈ Icc τ₀ τ₁ := ht
    by_cases hxK : x ∈ K
    swap
    · exact Or.inl (congrArg Bundle.TotalSpace.proj (hΦout 1 t (x, 0) hxK))
    have hxW := hKW hxK
    have hb : fieldBase (fam 1 t) x = (E (lam x, (t : ℝ), x, 0)).proj :=
      congrArg Bundle.TotalSpace.proj (hfin t x 0 hxK)
    rcases htI.1.lt_or_eq with h | h
    swap
    · refine Or.inl (hb.trans ?_)
      rw [hEA _ h.symm.le, ← hFhv t]
      rfl
    refine Or.inr ⟨hxW, fun d hd1 hd2 => ?_⟩
    rw [hb, hEB _ h htI.2]
    have hm1 : b1 (t : ℝ) x ∈ Metric.ball (0 : 𝔼 n) d := by
      obtain ⟨u, hu, hue⟩ := hd1
      change c.inv (fieldBase (Fh (t : ℝ)) x) ∈ _
      rw [hFhv, ← hue, c.left_inv]
      exact hu
    have hm2 : b2 (t : ℝ) x ∈ Metric.ball (0 : 𝔼 n) d := by
      obtain ⟨u, hu, hue⟩ := hd2
      change c.inv (γh (t : ℝ) x) ∈ _
      rw [hγhv, ← hue, c.left_inv]
      exact hu
    refine ⟨zf (lam x, (t : ℝ), x, 0), ?_, rfl⟩
    change b1 (τc t) x + lam x • (b2 (τc t) x - b1 (τc t) x) ∈ Metric.ball (0 : 𝔼 n) d
    rw [hτcv _ htI]
    exact (convex_ball _ _).add_smul_sub_mem hm1 hm2 (hlam x)
  · have htI : (t : ℝ) ∈ Icc τ₁ τ₂ := ht
    by_cases hxK : x ∈ K
    swap
    · exact Or.inl ⟨t, ht, congrArg Bundle.TotalSpace.proj (hΦout 1 t (x, 0) hxK)⟩
    have hxW := hKW hxK
    have hb : fieldBase (fam 1 t) x = (E (lam x, (t : ℝ), x, 0)).proj :=
      congrArg Bundle.TotalSpace.proj (hfin t x 0 hxK)
    have hw : (lam x, (t : ℝ), x, (0 : 𝔽)) ∈ S₁ := ⟨⟨hlam x, hxK⟩, htI.1⟩
    have key : ∀ r ∈ Icc (0 : ℝ) 1, ∀ d : ℝ, fieldBase (F σ₁) x ∈ c.toFun '' Metric.ball 0 d →
        γ σ₁ x ∈ c.toFun '' Metric.ball 0 d →
          (P (r, τ₁, x, 0)).proj ∈ c.toFun '' Metric.ball 0 d := by
      intro r hr d hd1 hd2
      have hm1 : b1 τ₁ x ∈ Metric.ball (0 : 𝔼 n) d := by
        obtain ⟨u, hu, hue⟩ := hd1
        change c.inv (fieldBase (Fh τ₁) x) ∈ _
        rw [hτ₁, hFhv, ← hue, c.left_inv]
        exact hu
      have hm2 : b2 τ₁ x ∈ Metric.ball (0 : 𝔼 n) d := by
        obtain ⟨u, hu, hue⟩ := hd2
        change c.inv (γh τ₁ x) ∈ _
        rw [hτ₁, hγhv, ← hue, c.left_inv]
        exact hu
      refine ⟨zf (r, τ₁, x, 0), ?_, rfl⟩
      change b1 (τc τ₁) x + r • (b2 (τc τ₁) x - b1 (τc τ₁) x) ∈ Metric.ball (0 : 𝔼 n) d
      rw [hTc]
      exact (convex_ball _ _).add_smul_sub_mem hm1 hm2 hr
    rcases htI.1.lt_or_eq with h | h
    swap
    · refine Or.inr ⟨hxW, fun d hd1 hd2 => ?_⟩
      have e : E (lam x, (t : ℝ), x, 0) = P (lam x, τ₁, x, 0) := by
        rw [hEB _ (by change τ₀ < (t : ℝ); rw [← h]; exact h01') h.symm.le]
        rw [← h]
      rw [hb, e]
      exact key _ (hlam x) d hd1 hd2
    by_cases h3 : uf (lam x, (t : ℝ), x, 0) ≤ κ (lam x, (t : ℝ), x, 0) / 2
    · refine Or.inr ⟨hxW, fun d hd1 hd2 => ?_⟩
      have e : E (lam x, (t : ℝ), x, 0) = P (ρ (lam x, (t : ℝ), x, 0), τ₁, x, 0) :=
        (hEC _ h htI.2).trans (ite_eq_left h3)
      rw [hb, e]
      have hr := hρI _ hw h3
      exact key _ ⟨hr.1, hr.2.trans (hlam x).2⟩ d hd1 hd2
    · have e : E (lam x, (t : ℝ), x, 0) =
          (Fh (bt (lam x, (t : ℝ), x, 0))).toFun (x, 0) :=
        (hEC _ h htI.2).trans (ite_eq_right h3)
      set w : ℝ × ℝ × 𝔽 × 𝔽 := (lam x, (t : ℝ), x, 0) with hwdef
      have hk := hκI w hw.1
      have hu1 : uf w ≤ 1 := by
        change ((t : ℝ) - τ₁) / (τ₂ - τ₁) ≤ 1
        rw [div_le_one hd]
        linarith [htI.2]
      have hq0 : 0 ≤ (uf w - κ w / 2) / (1 - κ w / 2) :=
        div_nonneg (by linarith [not_le.1 h3]) (by linarith [hk.2])
      have hq1 : (uf w - κ w / 2) / (1 - κ w / 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by linarith [hk.2])
      have hbtI : bt w ∈ Icc τ₁ τ₂ := by
        have h1 := mul_nonneg hd.le hq0
        have h2 := mul_le_of_le_one_right hd.le hq1
        change τ₁ + (τ₂ - τ₁) * ((uf w - κ w / 2) / (1 - κ w / 2)) ∈ Icc τ₁ τ₂
        exact ⟨by linarith, by linarith⟩
      have hb01 : bt w ∈ Icc (0 : ℝ) 1 :=
        ⟨σ₁.2.1.trans hbtI.1, hbtI.2.trans σ₂.2.2⟩
      refine Or.inl ⟨projIcc 0 1 zero_le_one (bt w), ?_, ?_⟩
      · rw [projIcc_of_mem zero_le_one hb01]
        exact hbtI
      · rw [hb, e]
        rfl

end Novikov.WallSurgery
