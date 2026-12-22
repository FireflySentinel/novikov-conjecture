module

public import Novikov.WallSurgery.Immersion.HirschCell
public import Novikov.WallSurgery.Immersion.HirschGrid
public import Novikov.WallSurgery.Immersion.DiscFamilyCover

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery

universe u

variable {q p n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

variable [IsManifold (closedModel n) ∞ M]

theorem exists_hirschFaceStep [T2Space M] (hqp : q + p = n) {U : Set 𝔽} (hU : IsOpen U)
    (hKU : discCore q p ⊆ U) {K F : I → FrameFieldOn n (M := M) U}
    (hKe : ∀ t : I, t = 0 ∨ t = 1 → Holonomic (K t) U) {s : ℝ} (hs : 0 < s) (σf : GridFace q)
    (hσ : σf.set s ⊆ closedBall 0 1) (hσn : σf.dim < n) {N : ℕ} {τ : ℕ → I}
    {c₀ : ℕ → Parametrisation n M} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (h0 : τ 0 = 0)
    (h1 : τ (N + 1) = 1) (hτ : ∀ j ≤ N, τ j < τ (j + 1))
    (htr : ∀ j < N, (c₀ j).toFun '' closedBall 0 r ⊆ (c₀ (j + 1)).toFun '' Metric.ball 0 (1 / 2))
    {Ac Kc : Set 𝔽} (hAco : IsOpen Ac)
    (hAcU : Ac ⊆ U) (hhF : HolonomicFamily F Ac) (D : FamilyDeformation K F Kc)
    (hbd : ∃ Bd : Set (𝔼 q), IsCompact Bd ∧ (∀ z ∈ Bd, ((z, 0) : 𝔽) ∈ Ac) ∧
      ∀ z ∈ σf.set s, z ∉ σf.inner s → z ∈ Bd)
    (hval : ∀ j ≤ N, ∀ t ∈ Icc (τ j) (τ (j + 1)), ∀ y ∈ σf.set s,
      fieldBase (F t) (y, 0) ∈ (c₀ j).toFun '' Metric.ball 0 (r / 2))
    {E : Set (𝔼 q)} (hEc : IsClosed E) (hEσ : ∀ z ∈ E, z ∉ σf.inner s) :
    ∃ (F' : I → FrameFieldOn n (M := M) U) (Ac' S : Set 𝔽), IsOpen Ac' ∧ Ac' ⊆ U ∧
      HolonomicFamily F' Ac' ∧ IsCompact S ∧ Disjoint S (E ×ˢ {0}) ∧
      Nonempty (FamilyDeformation F F' S) ∧
      (∀ z ∈ E, ((z, 0) : 𝔽) ∈ Ac → ((z, 0) : 𝔽) ∈ Ac') ∧
      (∀ z ∈ σf.set s, ((z, 0) : 𝔽) ∈ Ac') ∧
      ∀ t, ∀ x ∈ U, fieldBase (F' t) x = fieldBase (F t) x ∨
        ∃ j ≤ N, t ∈ Icc (τ j) (τ (j + 1)) ∧ fieldBase (F' t) x ∈ range (c₀ j).toFun := by
  obtain ⟨Bd₀, hBd₀c, hBd₀A, hBd₀⟩ := hbd
  have hBdc : IsCompact ((fun z : 𝔼 q => ((z, 0) : 𝔽)) '' Bd₀) :=
    hBd₀c.image (continuous_id.prodMk continuous_const)
  obtain ⟨η, hη, hηA⟩ := hBdc.exists_cthickening_subset_open hAco
    (image_subset_iff.2 hBd₀A)
  obtain ⟨B, hB0, hB⟩ := exists_cubeStep_bound
  obtain ⟨c, hc, hcη, hcB, hc4⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ η / s ∧ c ≤ 1 / (2 * B) ∧ c ≤ 1 / 4 :=
    ⟨min (min (η / s) (1 / (2 * B))) (1 / 4),
      lt_min (lt_min (div_pos hη hs) (by positivity)) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (σf.dim : ℝ) (show (1 : ℝ) < 1 + c by linarith)
  have hcc : 1 - (1 - c) = c := by ring
  obtain ⟨Θ⟩ := exists_faceChart hqp (s := s) (c := 1 - c) hs (by linarith) (by linarith) hB
    (by
      rw [hcc]
      have h1 := mul_le_mul_of_nonneg_right hcB hB0.le
      have h2 : 1 / (2 * B) * B = 1 / 2 := by field_simp
      linarith) σf hσn.le (m := m) (by
      rw [hcc]
      exact hm.le.trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have hnearA : ∀ x, x ∈ Θ.toFun '' roundRim σf.dim n ∨ (x.2 = 0 ∧ x.1 ∈ σf.set s ∧
      x ∉ Θ.toFun '' roundCore σf.dim n) → x ∈ Ac := by
    intro x hx
    obtain ⟨w, hw, hwn, hd⟩ := Θ.boundary x hx
    refine hηA (mem_cthickening_of_dist_le _ ((w, 0) : 𝔽) _ _
      (mem_image_of_mem _ (hBd₀ w hw hwn)) (hd.trans ?_))
    rw [hcc]
    have h1 : s * c ≤ η := by
      have := mul_le_mul_of_nonneg_left hcη hs.le
      rwa [mul_div_cancel₀ _ hs.ne'] at this
    have h2 : (1 - c) / (1 + c) = 1 - 2 * c / (1 + c) := by
      have : (1 + c) ≠ 0 := by linarith
      field_simp
      ring
    have h3 : 2 * c / (1 + c) ≤ 2 * c := div_le_self (by linarith) (by linarith)
    rw [h2, sub_sub_cancel]
    calc s / 2 * (2 * c / (1 + c)) ≤ s / 2 * (2 * c) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = s * c := by ring
      _ ≤ η := h1
  have hE₀c : IsClosed (E ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin p)))) :=
    hEc.prod isClosed_singleton
  have hdis : Disjoint (E ×ˢ {0}) (Θ.toFun '' roundCore σf.dim n) := by
    refine Set.disjoint_left.2 fun x hxE hxc => ?_
    obtain ⟨-, hxi⟩ := Θ.core x hxc
    exact hEσ _ hxE.1 hxi
  have hcU : Θ.toFun '' roundCore σf.dim n ⊆ U := by
    intro x hx
    obtain ⟨h1, h2⟩ := Θ.core x hx
    exact hKU ⟨hσ (σf.inner_subset h2), h1⟩
  have hcP : ∀ j ≤ N, ∀ t ∈ Icc (τ j) (τ (j + 1)), ∀ x ∈ Θ.toFun '' roundCore σf.dim n,
      fieldBase (F t) x ∈ (c₀ j).toFun '' Metric.ball 0 (r / 2) ∨
        j = 0 ∧ t ≤ 0 ∧ fieldBase (F t) x ∈ (c₀ 0).toFun '' Metric.ball 0 (1 / 2) := by
    intro j hj t ht x hx
    obtain ⟨h1, h2⟩ := Θ.core x hx
    rw [show x = (x.1, 0) from Prod.ext rfl h1]
    exact Or.inl (hval j hj t ht _ (σf.inner_subset h2))
  have hends : ∀ t : I, t = 0 ∨ t = 1 → Holonomic (F t) U := by
    intro t ht
    have h2 : (F t).toFun = (K t).toFun := (D.one t).symm.trans (D.ends 1 t ht)
    have h3 : F t = K t := by
      rcases hFt : F t with ⟨a, _, _⟩
      rcases hKt : K t with ⟨b, _, _⟩
      rw [hFt, hKt] at h2
      subst h2
      rfl
    rw [h3]
    exact hKe t ht
  have m1 : (0 : I) < τ 1 := by
    have a := hτ 0 (Nat.zero_le _)
    rwa [h0] at a
  obtain ⟨G, near, rim, S, ⟨Dc⟩, Sc, Sd, nearo, cnear, nearU, rimo, rimA, Ghol, Grim, Gout, Gbase⟩ :=
    exists_hirschCellStep (i := σf.dim) hσn Θ.contDiff Θ.contDiff_inv Θ.left_inv Θ.right_inv hr0
      hr1 N hU hAco hU D.continuousOn_one hhF hends hcU hcU
      (fun x hx => hnearA x (Or.inl hx)) hE₀c hdis τ c₀ 0 h0 h1 hτ m1 hcP htr
  have hres : ∀ t x v, x ∉ S →
      (G t).toFun (x, v) = (F t).toFun (x, v) := by
    intro t x v hx
    rw [← Dc.one]
    exact Dc.outside 1 t x v hx
  have hkeep : ∀ y ∈ E, ((y, 0) : 𝔽) ∉ S := fun y hy h =>
    Sd.le_bot ⟨h, hy, rfl⟩
  have hhol : HolonomicFamily G ((Ac \ S) ∪ rim ∪ (near ∩ U)) := by
    refine holonomicFamily_of_local fun x hx => ?_
    rcases hx with (hx | hx) | hx
    · have ho : IsOpen (Ac \ S) := hAco.sdiff Sc.isClosed
      refine ⟨fun t => fieldBase (F t), Ac \ S, ho, hx,
        hhF.isImmersionFamilyOn.mono_open ho sdiff_subset, fun t => ?_⟩
      rintro ⟨y, v⟩ ⟨hy, -⟩
      rw [hres t y v hy.2]
      exact hhF.eqOn t ⟨hy.1, mem_univ _⟩
    · refine ⟨fun t => fieldBase (F t), rim, rimo, hx,
        hhF.isImmersionFamilyOn.mono_open rimo rimA, fun t => ?_⟩
      rintro ⟨y, v⟩ ⟨hy, -⟩
      rw [Grim t y hy v]
      exact hhF.eqOn t ⟨rimA hy, mem_univ _⟩
    · exact ⟨fun t => fieldBase (G t), near, nearo, hx.1,
        Ghol.isImmersionFamilyOn, Ghol.eqOn⟩
  refine ⟨G, (Ac \ S) ∪ rim ∪ (near ∩ U), S,
    ((hAco.sdiff Sc.isClosed).union rimo).union
      (nearo.inter hU),
    union_subset (union_subset (sdiff_subset.trans hAcU) (rimA.trans hAcU))
      inter_subset_right, hhol, Sc, Sd,
    ⟨Dc⟩, fun z hz hzA => Or.inl (Or.inl ⟨hzA, hkeep z hz⟩),
    fun y hyσ => ?_, Gbase⟩
  obtain ⟨u, hu, -, hc'⟩ := Θ.onPlane y hyσ
  by_cases hin : coordinateInclusion σf.dim n u ∈ roundCore σf.dim n
  · have h1 : ((y, 0) : 𝔽) ∈ Θ.toFun '' roundCore σf.dim n := ⟨_, hin, hu⟩
    exact Or.inr ⟨cnear h1, hcU h1⟩
  have hu1 := hc'.resolve_right hin
  by_cases hk : ((y, 0) : 𝔽) ∈ S
  · refine Or.inl (Or.inr ?_)
    rw [← hu] at hk ⊢
    refine Gout _ ?_ hk
    rw [prCoords_coordinateInclusion]
    exact hu1.le
  · refine Or.inl (Or.inl ⟨hnearA _ (Or.inr ⟨rfl, hyσ, ?_⟩), hk⟩)
    rintro ⟨w, hw, hwe⟩
    rw [← hu] at hwe
    exact hin (Θ.left_inv.injective hwe ▸ hw)

theorem exists_hirschGridInduction [T2Space M] (hqp : q + p = n) (hp : 0 < p) {A U : Set 𝔽} (hA : IsOpen A)
    (hU : IsOpen U) (hKU : discCore q p ⊆ U) {K : I → FrameFieldOn n (M := M) U}
    (hK : ContinuousOn (fun w : I × (𝔽 × 𝔽) => (K w.1).toFun w.2) (univ ×ˢ (U ×ˢ univ)))
    (hhol : HolonomicFamily K (A ∩ U))
    (hhole : ∀ t : I, t = 0 ∨ t = 1 → Holonomic (K t) U) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hsδ : s * (q + 1) < δ / 2)
    (hann : ∀ y : 𝔼 q, 1 - 3 * δ ≤ ‖y‖ → ‖y‖ ≤ 1 → ((y, 0) : 𝔽) ∈ A ∩ U)
    {N : ℕ} {τ : ℕ → I} {c : GridFace q → ℕ → Parametrisation n M} {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 2) (h0 : τ 0 = 0) (h1 : τ (N + 1) = 1) (hτ : ∀ j ≤ N, τ j < τ (j + 1))
    (hinit : ∀ σf : GridFace q, σf.set s ⊆ closedBall 0 1 → ∀ j ≤ N,
      ∀ t ∈ Icc (τ j) (τ (j + 1)), ∀ y ∈ σf.set s,
        fieldBase (K t) (y, 0) ∈ (c σf j).toFun '' Metric.ball 0 (r / 2))
    (hnest : ∀ σf τf : GridFace q, σf.set s ⊆ closedBall 0 1 → τf.set s ⊆ closedBall 0 1 →
      σf.set s ⊆ τf.set s → σf ≠ τf → ∀ j ≤ N, ∀ j' ≤ N, j ≤ j' + 1 → j' ≤ j + 1 →
        range (c σf j').toFun ⊆ (c τf j).toFun '' Metric.ball 0 (r / 2))
    (htr : ∀ σf : GridFace q, σf.set s ⊆ closedBall 0 1 → ∀ j < N,
      (c σf j).toFun '' closedBall 0 r ⊆ (c σf (j + 1)).toFun '' Metric.ball 0 (1 / 2)) :
    ∃ (F : I → FrameFieldOn n (M := M) U) (Ac Kc : Set 𝔽), IsOpen Ac ∧ Ac ⊆ U ∧
      HolonomicFamily F Ac ∧ discCore q p ⊆ Ac ∧ IsCompact Kc ∧ Disjoint Kc (discRim q p) ∧
      Nonempty (FamilyDeformation K F Kc) := by
  classical
  have τmono : ∀ a b, a < b → b ≤ N + 1 → τ a < τ b := by
    intro a b hab
    induction b, Nat.succ_le_of_lt hab using Nat.le_induction with
    | base => exact fun h => hτ a (by omega)
    | succ b hb ihb => exact fun h => (ihb (by omega) (by omega)).trans (hτ b (by omega))
  have adj : ∀ (t : I) (j j' : ℕ), j ≤ N → j' ≤ N → t ∈ Icc (τ j) (τ (j + 1)) →
      t ∈ Icc (τ j') (τ (j' + 1)) → j ≤ j' + 1 := by
    intro t j j' hj _ ht ht'
    by_contra h
    exact absurd (ht.1.trans ht'.2) (not_le.2 (τmono (j' + 1) j (by omega) (by omega)))
  have hA₀o : IsOpen (A ∩ U) := hA.inter hU
  obtain ⟨Kin, hKin⟩ : ∃ Kin : Finset (GridFace q),
      ∀ f, f ∈ Kin ↔ f.set s ⊆ closedBall 0 1 ∧ ¬GridOuter s δ f := by
    have hfin : {f : GridFace q | f.set s ⊆ closedBall 0 1 ∧ ¬GridOuter s δ f}.Finite :=
      (finite_gridFace (q := q) hs 1).subset fun f hf => hf.1
    exact ⟨hfin.toFinset, fun f => hfin.mem_toFinset⟩
  have key : ∀ S : Finset (GridFace q), S ⊆ Kin →
      (∀ τ ∈ S, ∀ ρ ∈ Kin, ρ.set s ⊆ τ.set s → ρ ∈ S) →
      ∃ (F : I → FrameFieldOn n (M := M) U) (Ac Kc : Set 𝔽), IsOpen Ac ∧ Ac ⊆ U ∧
        HolonomicFamily F Ac ∧
        (∀ y ∈ gridDone s δ S, ((y, 0) : 𝔽) ∈ Ac) ∧ IsCompact Kc ∧ Disjoint Kc (discRim q p) ∧
        Nonempty (FamilyDeformation K F Kc) ∧
        ∀ τf ∈ Kin, τf ∉ S → ∀ j ≤ N, ∀ t ∈ Icc (τ j) (τ (j + 1)), ∀ y ∈ τf.set s,
          fieldBase (F t) (y, 0) ∈ (c τf j).toFun '' Metric.ball 0 (r / 2) := by
    intro S
    induction S using Finset.induction_on_max_value (f := GridFace.dim) with
    | empty =>
      intro _ _
      refine ⟨K, A ∩ U, ∅, hA₀o, inter_subset_right, hhol, fun y hy => ?_, isCompact_empty,
        empty_disjoint _, ⟨FamilyDeformation.refl K hK⟩, fun τf hτf _ =>
          hinit τf ((hKin τf).1 hτf).1⟩
      have h1 := norm_of_mem_gridDone_empty hs hsδ hδ hy
      exact hann y h1.1 h1.2
    | insert f S hfS hmax ih =>
      intro hsub hclos
      have hf : f ∈ Kin := hsub (Finset.mem_insert_self _ _)
      have hfb : f.set s ⊆ closedBall 0 1 := ((hKin f).1 hf).1
      have hSK : S ⊆ Kin := (Finset.subset_insert _ _).trans hsub
      have hnot : ∀ τ ∈ S, ¬f.set s ⊆ τ.set s := by
        intro τ hτ h
        have h1 := GridFace.dim_le_of_subset hs h
        have h2 : f.free = τ.free := Finset.eq_of_subset_of_card_le h1 (hmax τ hτ)
        exact hfS (GridFace.eq_of_subset hs h h2 ▸ hτ)
      have hclosS : ∀ τ ∈ S, ∀ ρ ∈ Kin, ρ.set s ⊆ τ.set s → ρ ∈ S := by
        intro τ hτ ρ hρ h
        rcases Finset.mem_insert.1 (hclos τ (Finset.mem_insert_of_mem hτ) ρ hρ h) with rfl | h'
        · exact absurd h (hnot τ hτ)
        · exact h'
      obtain ⟨F, Ac, Kc, hAco, hAcU, hhF, hdn, hKcc, hKcd, ⟨D⟩, hval⟩ := ih hSK hclosS
      have hdn' : f.dim < n := by
        have h1 : f.dim ≤ q := (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
        omega
      obtain ⟨Bd, hBdc, hBdd, hBd⟩ := exists_gridBoundary (S := S) hs hKin hf fun g hg hgf hgd => by
        rcases Finset.mem_insert.1 (hclos f (Finset.mem_insert_self _ _) g hg hgf) with rfl | h'
        · exact absurd hgd (lt_irrefl _)
        · exact h'
      obtain ⟨E, hEc, hEf, hdoneE, hrimE, hfaceE⟩ := exists_gridProtection hs hδ hKin hf hSK hnot
      obtain ⟨F', Ac', S', hAco', hAcU', hhF', hSc, hSd, ⟨D'⟩, hkeepA, hnew, hbm⟩ :=
        exists_hirschFaceStep hqp hU hKU hhole hs f hfb hdn' hr0 hr1 h0 h1 hτ (htr f hfb) hAco
          hAcU hhF D ⟨Bd, hBdc, fun z hz => hdn z (hBdd hz), hBd⟩ (hval f hf hfS) hEc hEf
      refine ⟨F', Ac', Kc ∪ S', hAco', hAcU', hhF', fun y hy => ?_, hKcc.union hSc, ?_,
        nonempty_familyDeformation_trans D D', fun τf hτf hτfn j hj t ht y hy => ?_⟩
      · have hold : y ∈ gridDone s δ S → ((y, 0) : 𝔽) ∈ Ac' := fun h1 =>
          hkeepA y (hdoneE h1) (hdn y h1)
        rcases hy with (hy | hy) | hy
        · exact hold (Or.inl (Or.inl hy))
        · exact hold (Or.inl (Or.inr hy))
        · obtain ⟨τ, hτ, hyτ⟩ := mem_iUnion₂.1 hy
          rcases Finset.mem_insert.1 hτ with rfl | hτ'
          · exact hnew y hyτ
          · exact hold (Or.inr (mem_iUnion₂.2 ⟨τ, hτ', hyτ⟩))
      · refine disjoint_union_left.2 ⟨hKcd, Set.disjoint_left.2 fun x hx hxr => ?_⟩
        have h1 := mem_sphere_zero_iff_norm.1 hxr.1
        exact hSd.le_bot ⟨hx, hrimE _ (by linarith) h1.le, hxr.2⟩
      · have hτb : τf.set s ⊆ closedBall 0 1 := ((hKin τf).1 hτf).1
        rw [Finset.mem_insert, not_or] at hτfn
        by_cases hfτ : f.set s ⊆ τf.set s
        · have hyU : ((y, 0) : 𝔽) ∈ U := hKU ⟨hτb hy, rfl⟩
          rcases hbm t _ hyU with h2 | ⟨j', hj', ht', h2⟩
          · rw [h2]
            exact hval τf hτf hτfn.2 j hj t ht y hy
          · exact hnest f τf hfb hτb hfτ (Ne.symm hτfn.1) j hj j' hj' (adj t j j' hj hj' ht ht')
              (adj t j' j hj' hj ht' ht) h2
        · have h1' : y ∈ E := hfaceE τf hτb hfτ hy
          have h3 : ((y, 0) : 𝔽) ∉ S' := fun h => hSd.le_bot ⟨h, h1', rfl⟩
          have h2 : fieldBase (F' t) (y, 0) = fieldBase (F t) (y, 0) :=
            congrArg Bundle.TotalSpace.proj
              ((congrFun (D'.one t).symm _).trans (D'.outside 1 t _ 0 h3))
          rw [h2]
          exact hval τf hτf hτfn.2 j hj t ht y hy
  obtain ⟨F, Ac, Kc, hAco, hAcU, hhF, hdn, hKcc, hKcd, hD, -⟩ :=
    key Kin Subset.rfl fun _ _ ρ hρ _ => hρ
  refine ⟨F, Ac, Kc, hAco, hAcU, hhF, ?_, hKcc, hKcd, hD⟩
  rintro ⟨y, y'⟩ ⟨hy, hy'⟩
  obtain rfl : y' = 0 := hy'
  exact hdn y (closedBall_subset_gridDone hs hsδ hKin (mem_closedBall_zero_iff.1 hy))

theorem exists_regularHomotopy_disc_relative [T2Space M] (hqp : q + p = n) (hp : 0 < p)
    {A U : Set 𝔽} (hA : IsOpen A) (hRA : discRim q p ⊆ A) (hU : IsOpen U)
    (hKU : discCore q p ⊆ U) {h : I → 𝔽 → M} (hh : IsImmersionFamilyOn n h A) {g₀ g₁ : 𝔽 → M}
    (h₀ : IsImmersionOn n g₀ U) (h₁ : IsImmersionOn n g₁ U) (K : I → FrameFieldOn n (M := M) U)
    (hK : ContinuousOn (fun w : I × (𝔽 × 𝔽) => (K w.1).toFun w.2) (univ ×ˢ (U ×ˢ univ)))
    (h0 : EqOn (K 0).toFun (derivativeField g₀) (U ×ˢ univ))
    (h1 : EqOn (K 1).toFun (derivativeField g₁) (U ×ˢ univ))
    (hKA : ∀ t, EqOn (K t).toFun (derivativeField (h t)) ((A ∩ U) ×ˢ univ)) :
    ∃ (W B : Set 𝔽) (G : I → 𝔽 → M), IsOpen W ∧ discCore q p ⊆ W ∧ W ⊆ U ∧ IsOpen B ∧
      discRim q p ⊆ B ∧ B ⊆ A ∩ W ∧ IsImmersionFamilyOn n G W ∧
      EqOn (G 0) g₀ W ∧ EqOn (G 1) g₁ W ∧ (∀ t, EqOn (G t) (h t) B) ∧
      ∃ Λ : I × I → FrameFieldOn n (M := M) W,
        ContinuousOn (fun w : (I × I) × (𝔽 × 𝔽) => (Λ w.1).toFun w.2)
          (univ ×ˢ (W ×ˢ univ)) ∧
        (∀ t, EqOn (Λ (0, t)).toFun (derivativeField (G t)) (W ×ˢ univ)) ∧
        (∀ t, EqOn (Λ (1, t)).toFun (K t).toFun (W ×ˢ univ)) ∧
        (∀ s, EqOn (Λ (s, 0)).toFun (derivativeField g₀) (W ×ˢ univ)) ∧
        (∀ s, EqOn (Λ (s, 1)).toFun (derivativeField g₁) (W ×ˢ univ)) ∧
        ∀ s t, EqOn (Λ (s, t)).toFun (K t).toFun (B ×ˢ univ) := by
  classical
  have hA₀o : IsOpen (A ∩ U) := hA.inter hU
  have hrimA : discRim q p ⊆ A ∩ U := fun x hx =>
    ⟨hRA hx, hKU ⟨sphere_subset_closedBall hx.1, hx.2⟩⟩
  have hhol : HolonomicFamily K (A ∩ U) :=
    holonomicFamily_of_local fun x hx => ⟨h, A ∩ U, hA₀o, hx,
      hh.mono_open hA₀o inter_subset_left, hKA⟩
  have hhole : ∀ t : I, t = 0 ∨ t = 1 → Holonomic (K t) U := by
    rintro t (rfl | rfl)
    · exact holonomic_of_local fun x hx => ⟨g₀, U, hU, hx, h₀, h0⟩
    · exact holonomic_of_local fun x hx => ⟨g₁, U, hU, hx, h₁, h1⟩
  have hrc : IsCompact (discRim q p) := (isCompact_sphere _ _).prod isCompact_singleton
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := hrc.exists_cthickening_subset_open hA₀o hrimA
  obtain ⟨δ, hδ, hδ0, hδ8⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ / 4 ∧ δ ≤ 1 / 8 :=
    ⟨min (δ₀ / 4) (1 / 8), lt_min (by linarith) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hann : ∀ y : 𝔼 q, 1 - 3 * δ ≤ ‖y‖ → ‖y‖ ≤ 1 → ((y, 0) : 𝔽) ∈ A ∩ U := by
    intro y h1 h2
    have h3 : y ≠ 0 := by
      intro h3
      rw [h3, norm_zero] at h1
      linarith
    have h4 : 0 < ‖y‖ := norm_pos_iff.2 h3
    refine hsub₀ (mem_cthickening_of_dist_le _ ((‖y‖⁻¹ • y, 0) : 𝔽) _ _
      ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) h3), rfl⟩ ?_)
    have h5 : y - ‖y‖⁻¹ • y = (‖y‖ - 1) • (‖y‖⁻¹ • y) := by
      rw [sub_smul, one_smul, smul_inv_smul₀ h4.ne']
    rw [dist_prod_same_right, dist_eq_norm, h5, norm_smul, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ h4.ne', mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hb0c : ContinuousOn (fun w : I × 𝔽 => fieldBase (K w.1) w.2) (univ ×ˢ U) :=
    (FiberBundle.continuous_proj (Fin n → ℝ) (TangentSpace (closedModel n))).comp_continuousOn
      (hK.comp (f := fun w : I × 𝔽 => (w.1, (w.2, (0 : 𝔽))))
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        fun w hw => ⟨mem_univ _, hw.2, mem_univ _⟩)
  obtain ⟨s, N, τ, c, r, hs, hsδ, hr0, hr1, h0τ, h1τ, hτ, hinit, hnest, htr⟩ :=
    exists_hirschGridData (n := n) (b0 := fun t => fieldBase (K t)) hU hKU hb0c hδ
  obtain ⟨F, Ac, Kc, hAco, hAcU, hhF, hcoreA, hKcc, hKcd, ⟨D⟩⟩ :=
    exists_hirschGridInduction hqp hp hA hU hKU hK hhol hhole hs hδ hsδ hann hr0 hr1 h0τ h1τ hτ
      hinit hnest htr
  have hFK : ∀ t, ∀ x ∉ Kc, ∀ v, (F t).toFun (x, v) = (K t).toFun (x, v) := fun t x hx v => by
    rw [← D.one]
    exact D.outside 1 t x v hx
  have hrim : discRim q p ⊆ ((A ∩ U) ∩ Ac) ∩ Kcᶜ := fun x hx =>
    ⟨⟨hrimA hx, hcoreA ⟨sphere_subset_closedBall hx.1, hx.2⟩⟩, fun h => hKcd.le_bot ⟨h, hx⟩⟩
  have hFe : ∀ t : I, t = 0 ∨ t = 1 → (F t).toFun = (K t).toFun := fun t ht =>
    (D.one t).symm.trans (D.ends 1 t ht)
  have hbase : ∀ (g : 𝔽 → M) (t : I), (F t).toFun = (K t).toFun →
      EqOn (K t).toFun (derivativeField g) (U ×ˢ univ) → EqOn (fieldBase (F t)) g Ac := by
    intro g t h2 h3 x hx
    have h4 : (F t).toFun (x, 0) = derivativeField g (x, 0) := by
      rw [h2]
      exact h3 ⟨hAcU hx, mem_univ _⟩
    exact congrArg Bundle.TotalSpace.proj h4
  have hgh : ∀ t, EqOn (fieldBase (F t)) (h t) (((A ∩ U) ∩ Ac) ∩ Kcᶜ) := by
    intro t x hx
    have h2 : (F t).toFun (x, 0) = derivativeField (h t) (x, 0) := by
      rw [hFK t x hx.2 0]
      exact hKA t ⟨hx.1.1, mem_univ _⟩
    exact congrArg Bundle.TotalSpace.proj h2
  refine ⟨Ac, ((A ∩ U) ∩ Ac) ∩ Kcᶜ, fun t => fieldBase (F t), hAco, hcoreA, hAcU,
    (hA₀o.inter hAco).inter hKcc.isClosed.isOpen_compl, hrim,
    fun x hx => ⟨hx.1.1.1, hx.1.2⟩, hhF.isImmersionFamilyOn,
    hbase g₀ 0 (hFe 0 (Or.inl rfl)) h0, hbase g₁ 1 (hFe 1 (Or.inr rfl)) h1, hgh,
    fun w => ⟨(D.family (unitInterval.symm w.1) w.2).toFun,
      (D.family (unitInterval.symm w.1) w.2).continuousOn_toFun.mono (prod_mono hAcU Subset.rfl),
      fun x hx => (D.family (unitInterval.symm w.1) w.2).linear x (hAcU hx)⟩,
    ?_, fun t => ?_, fun t => ?_, fun s' => ?_, fun s' => ?_, fun s' t => ?_⟩
  · exact D.continuousOn.comp (f := fun w : (I × I) × (𝔽 × 𝔽) =>
      ((unitInterval.symm w.1.1, w.1.2), w.2))
      (Continuous.continuousOn (((unitInterval.continuous_symm.comp
        (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
      fun w hw => ⟨mem_univ _, hAcU hw.2.1, mem_univ _⟩
  · intro w hw
    change (D.family (unitInterval.symm 0) t).toFun w = derivativeField (fieldBase (F t)) w
    rw [unitInterval.symm_zero, D.one]
    exact hhF.eqOn t hw
  · intro w _
    change (D.family (unitInterval.symm 1) t).toFun w = (K t).toFun w
    rw [unitInterval.symm_one, D.zero]
  · intro w hw
    change (D.family (unitInterval.symm s') 0).toFun w = derivativeField g₀ w
    rw [D.ends _ 0 (Or.inl rfl)]
    exact h0 ⟨hAcU hw.1, hw.2⟩
  · intro w hw
    change (D.family (unitInterval.symm s') 1).toFun w = derivativeField g₁ w
    rw [D.ends _ 1 (Or.inr rfl)]
    exact h1 ⟨hAcU hw.1, hw.2⟩
  · rintro ⟨x, v⟩ ⟨hx, -⟩
    exact D.outside _ t x v hx.2

end Novikov.WallSurgery
