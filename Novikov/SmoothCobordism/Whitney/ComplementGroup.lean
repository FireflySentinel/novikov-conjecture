module

public import Novikov.SmoothCobordism.Whitney.DiskEmbedding
public import Novikov.SmoothCobordism.Whitney.ArcTube
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Whitney

theorem injective_fundamentalGroup_compl_subset {EV V EM M : Type*} [NormedAddCommGroup EV]
    [NormedSpace ℝ EV] [FiniteDimensional ℝ EV] [TopologicalSpace V] [ChartedSpace EV V]
    [IsManifold 𝓘(ℝ, EV) ∞ V] (A : Ambient EV V) [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    (AM : Ambient EM M) {r : M → V} (hr : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ r)
    {Z : Set V} (hZ : IsClosed Z) (hZr : Z ⊆ range r) (h4 : 4 < finrank ℝ EV)
    (hcodim : 2 + finrank ℝ EM < finrank ℝ EV) (v : ↥Zᶜ) :
    Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Zᶜ, V)) v) := by
  refine (injective_iff_map_eq_one _).mpr fun p hp => ?_
  obtain ⟨ℓ, hℓ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p)
  have hpℓ : p = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) := by
    rw [hℓ]
  rw [hpℓ] at hp ⊢
  set ι : C(↥Zᶜ, V) := ⟨Subtype.val, continuous_subtype_val⟩ with hι
  have hnull : (ℓ.map ι.continuous).Homotopic (Path.refl (ι v)) := by
    refine Path.Homotopic.Quotient.exact ?_
    rw [Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_refl]
    exact congrArg FundamentalGroup.toPath hp
  obtain ⟨H⟩ := hnull
  set f : ℝ × ℝ → V := fun x =>
    H (projIcc (0 : ℝ) 1 zero_le_one x.1, projIcc (0 : ℝ) 1 zero_le_one x.2) with hf
  have hfc : Continuous f :=
    H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))
  set c : ℝ × ℝ := (1 / 2, 1 / 2) with hc
  set K : Set (ℝ × ℝ) := closedBall c (1 / 2) with hK
  set S : Set (ℝ × ℝ) := sphere c (1 / 2) with hS
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hSc : IsCompact S := isCompact_sphere _ _
  have hSK : S ⊆ K := sphere_subset_closedBall
  have hcoord : ∀ x : ℝ × ℝ, dist x c = max |x.1 - 1 / 2| |x.2 - 1 / 2| := fun x => by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hfS : ∀ x ∈ S, f x ∈ Zᶜ := by
    intro x hx
    rw [hS, mem_sphere, hcoord] at hx
    have h1 : |x.1 - 1 / 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hx.le
    have h2 : |x.2 - 1 / 2| ≤ 1 / 2 := le_trans (le_max_right _ _) hx.le
    rw [abs_le] at h1 h2
    have hx1 : x.1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hx2 : x.2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have hb : x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1 := by
      rcases le_total |x.1 - 1 / 2| |x.2 - 1 / 2| with h | h
      · rw [max_eq_right h] at hx
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hx with h' | h'
        · exact Or.inr (Or.inr (Or.inr (by linarith)))
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · rw [max_eq_left h] at hx
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hx with h' | h'
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (by linarith)
    change H (projIcc 0 1 zero_le_one x.1, projIcc 0 1 zero_le_one x.2) ∈ Zᶜ
    rw [projIcc_of_mem zero_le_one hx1, projIcc_of_mem zero_le_one hx2]
    rcases hb with h | h | h | h
    · have e : (⟨x.1, hx1⟩ : I) = 0 := Subtype.ext h
      rw [e, H.apply_zero]
      exact (ℓ ⟨x.2, hx2⟩).2
    · have e : (⟨x.1, hx1⟩ : I) = 1 := Subtype.ext h
      rw [e, H.apply_one]
      exact v.2
    · have e : (⟨x.2, hx2⟩ : I) = 0 := Subtype.ext h
      rw [e, H.source]
      exact v.2
    · have e : (⟨x.2, hx2⟩ : I) = 1 := Subtype.ext h
      rw [e, H.target]
      exact v.2
  set F : ℝ → V → V → V := fun τ y z => A.retract ((1 - τ) • A.e y + τ • A.e z) with hF
  obtain ⟨ε, hε, hgood⟩ : ∃ ε > 0, ∀ x ∈ S, ∀ w : EuclideanSpace ℝ (Fin A.N),
      dist w (A.e (f x)) < ε → w ∈ A.smoothSet ∧ A.retract w ∈ Zᶜ := by
    have hO : IsOpen (A.smoothSet ∩ A.retract ⁻¹' Zᶜ) :=
      (A.contMDiffOn_retract.continuousOn).isOpen_inter_preimage A.isOpen_smoothSet
        hZ.isOpen_compl
    have hcpt : IsCompact ((A.e ∘ f) '' S) := hSc.image (A.contMDiff.continuous.comp hfc)
    have hsub : (A.e ∘ f) '' S ⊆ A.smoothSet ∩ A.retract ⁻¹' Zᶜ := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨A.e_mem_smoothSet _, ?_⟩
      change A.retract (A.e (f x)) ∈ Zᶜ
      rw [A.retract_e]
      exact hfS x hx
    obtain ⟨ε, hε, h⟩ := hcpt.exists_thickening_subset_open hO hsub
    refine ⟨ε, hε, fun x hx w hw => h ?_⟩
    rw [mem_thickening_iff]
    exact ⟨A.e (f x), ⟨x, hx, rfl⟩, hw⟩
  have hcov : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, dist (A.e (f y)) (A.e (f x)) < ε / 4 := by
    intro x _
    have h := (A.contMDiff.continuous.comp hfc).continuousAt (x := x)
    exact Metric.tendsto_nhds.mp h _ (by positivity)
  choose! ρ hρ0 hρ using fun x hx => Metric.eventually_nhds_iff_ball.mp (hcov x hx)
  obtain ⟨T, hTS, hTc⟩ := hSc.elim_nhds_subcover (fun x => ball x (ρ x / 2))
    fun x hx => ball_mem_nhds _ (half_pos (hρ0 x hx))
  set C : T → Set (ℝ × ℝ) := fun n => S ∩ closedBall (n : ℝ × ℝ) (ρ n / 2) with hC
  set O : T → Set V := fun n => A.e ⁻¹' ball (A.e (f n)) (ε / 2) with hO
  have hCc : ∀ n, IsCompact (C n) := fun n => hSc.inter_right isClosed_closedBall
  have hOo : ∀ n, IsOpen (O n) := fun n => isOpen_ball.preimage A.contMDiff.continuous
  have hfO : ∀ n, MapsTo f (C n) (O n) := by
    intro n y hy
    have hn := hTS n n.2
    have h := hρ n hn y (closedBall_subset_ball (half_lt_self (hρ0 n hn)) hy.2)
    exact h.trans (by linarith)
  obtain ⟨a, hasm, -, -, -, haR, haO⟩ := exists_disk_embedding A AM hr h4 hcodim
    (K := K) (L := ∅) hKc isCompact_empty (f := f) (g := f) hfc.continuousOn (U := ∅) isOpen_empty
    Subset.rfl (fun x hx => absurd hx (notMem_empty x)) (fun x hx => absurd hx (notMem_empty x))
    (injOn_empty _) (fun x hx => absurd hx.1 (notMem_empty x)) (C := C) (O := O) hCc
    (fun n x hx => hSK hx.1) hOo hfO
  have hac : ContinuousOn a K := fun x hx =>
    ((hasm x hx).self_of_nhds).continuousAt.continuousWithinAt
  have haK : ∀ x ∈ K, a x ∈ Zᶜ := fun x hx h => haR x hx (notMem_empty x) (hZr h)
  have hclose : ∀ x ∈ S, dist (A.e (a x)) (A.e (f x)) < ε := by
    intro x hx
    obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp (hTc hx)
    have h1 := haO ⟨n, hn⟩ ⟨hx, ball_subset_closedBall hxn⟩
    have h2 := hfO ⟨n, hn⟩ ⟨hx, ball_subset_closedBall hxn⟩
    have h3 : dist (A.e (a x)) (A.e (f n)) < ε / 2 := h1
    have h4 : dist (A.e (f x)) (A.e (f n)) < ε / 4 := by
      have hn' := hTS n hn
      exact hρ n hn' x (ball_subset_ball (half_le_self (hρ0 n hn').le) hxn)
    have h5 := dist_triangle_right (A.e (a x)) (A.e (f x)) (A.e (f n))
    linarith
  have hseg : ∀ x ∈ S, ∀ τ ∈ Icc (0 : ℝ) 1,
      (1 - τ) • A.e (a x) + τ • A.e (f x) ∈ A.smoothSet ∧ F τ (a x) (f x) ∈ Zᶜ := by
    intro x hx τ hτ
    refine hgood x hx _ ?_
    have h : (1 - τ) • A.e (a x) + τ • A.e (f x) - A.e (f x) =
        (1 - τ) • (A.e (a x) - A.e (f x)) := by
      rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
      abel
    rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ.2), ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (sub_le_self 1 hτ.1)).trans_lt (hclose x hx)
  set rad : ℝ × ℝ → ℝ × ℝ := fun x => c + (2 * dist x c)⁻¹ • (x - c) with hrad
  have hradS : ∀ x, x ≠ c → rad x ∈ S := by
    intro x hx
    have h0 : 0 < dist x c := dist_pos.mpr hx
    rw [hS, mem_sphere, dist_eq_norm]
    change ‖c + (2 * dist x c)⁻¹ • (x - c) - c‖ = 1 / 2
    rw [add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm]
    field_simp
  set in2 : ℝ × ℝ → ℝ × ℝ := fun x => c + (2 : ℝ) • (x - c) with hin2
  have hin2K : ∀ x, dist x c ≤ 1 / 4 → in2 x ∈ K := by
    intro x hx
    rw [hK, mem_closedBall, dist_eq_norm]
    change ‖c + (2 : ℝ) • (x - c) - c‖ ≤ 1 / 2
    rw [add_sub_cancel_left, norm_smul, Real.norm_two, ← dist_eq_norm]
    linarith
  set Ψ : ℝ × ℝ → V := fun x =>
    if dist x c ≤ 1 / 4 then a (in2 x) else F (4 * dist x c - 1) (a (rad x)) (f (rad x)) with hΨ
  have hFa : ∀ x ∈ K, F 0 (a x) (f x) = a x := by
    intro x _
    change A.retract ((1 - (0 : ℝ)) • A.e (a x) + (0 : ℝ) • A.e (f x)) = a x
    rw [sub_zero, one_smul, zero_smul, add_zero, A.retract_e]
  have hFf : ∀ x, F 1 (a x) (f x) = f x := by
    intro x
    change A.retract ((1 - (1 : ℝ)) • A.e (a x) + (1 : ℝ) • A.e (f x)) = f x
    rw [sub_self, zero_smul, one_smul, zero_add, A.retract_e]
  have hΨc : ContinuousOn Ψ K := by
    refine ContinuousOn.if (fun x hx => ?_) ?_ ?_
    · have h1 : dist x c = 1 / 4 := frontier_le_subset_eq (continuous_id.dist continuous_const)
        continuous_const hx.2
      have hne : x ≠ c := fun h => by
        rw [h, dist_self] at h1
        norm_num at h1
      have h2 : rad x = in2 x := by
        change c + (2 * dist x c)⁻¹ • (x - c) = c + (2 : ℝ) • (x - c)
        rw [h1]
        norm_num
      rw [h1, h2]
      norm_num
      exact (hFa _ (hin2K x h1.le)).symm
    · have hcl : closure {x | dist x c ≤ 1 / 4} = {x | dist x c ≤ 1 / 4} :=
        (isClosed_le (continuous_id.dist continuous_const) continuous_const).closure_eq
      rw [hcl]
      refine hac.comp (by fun_prop : Continuous in2).continuousOn fun x hx => hin2K x hx.2
    · have hsub : K ∩ closure {x | ¬dist x c ≤ 1 / 4} ⊆ K ∩ {x | 1 / 4 ≤ dist x c} := by
        refine inter_subset_inter_right _ (closure_minimal (fun x hx => ?_)
          (isClosed_le continuous_const (continuous_id.dist continuous_const)))
        exact (not_le.mp hx).le
      refine ContinuousOn.mono ?_ hsub
      have hne : ∀ x ∈ K ∩ {x | 1 / 4 ≤ dist x c}, x ≠ c := fun x hx h => by
        have h2 : (1 : ℝ) / 4 ≤ dist x c := hx.2
        rw [h, dist_self] at h2
        norm_num at h2
      have hradc : ContinuousOn rad (K ∩ {x | 1 / 4 ≤ dist x c}) := by
        intro x hx
        have h1 : ContinuousAt (fun y : ℝ × ℝ => 2 * dist y c) x :=
          (continuous_const.mul (continuous_id.dist continuous_const)).continuousAt
        have h2 : ContinuousAt (fun y : ℝ × ℝ => (2 * dist y c)⁻¹) x :=
          h1.inv₀ (mul_pos two_pos (dist_pos.mpr (hne x hx))).ne'
        have h3 : ContinuousAt (fun y : ℝ × ℝ => y - c) x :=
          (continuous_id.sub continuous_const).continuousAt
        have h4 : ContinuousAt rad x := continuousAt_const.add (h2.smul h3)
        exact h4.continuousWithinAt
      have har : ContinuousOn (fun x => A.e (a (rad x))) (K ∩ {x | 1 / 4 ≤ dist x c}) :=
        A.contMDiff.continuous.comp_continuousOn (hac.comp hradc fun x hx =>
          hSK (hradS x (hne x hx)))
      have hfr : ContinuousOn (fun x => A.e (f (rad x))) (K ∩ {x | 1 / 4 ≤ dist x c}) :=
        (A.contMDiff.continuous.comp hfc).comp_continuousOn hradc
      have hτ : ContinuousOn (fun x : ℝ × ℝ => 4 * dist x c - 1)
          (K ∩ {x | 1 / 4 ≤ dist x c}) :=
        ((continuous_const.mul (continuous_id.dist continuous_const)).sub
          continuous_const).continuousOn
      have hcomb := (((continuousOn_const (c := (1 : ℝ))).sub hτ).smul har).add (hτ.smul hfr)
      refine A.contMDiffOn_retract.continuousOn.comp hcomb fun x hx => ?_
      have hd : dist x c ≤ 1 / 2 := hx.1
      have h2 : (1 : ℝ) / 4 ≤ dist x c := hx.2
      exact (hseg _ (hradS x (hne x hx)) _ ⟨by linarith, by linarith⟩).1
  have hΨr : ∀ x ∈ K, Ψ x ∈ Zᶜ := by
    intro x hx
    simp only [hΨ]
    split_ifs with h
    · exact haK _ (hin2K x h)
    · have hne : x ≠ c := fun h' => h (by rw [h', dist_self]; norm_num)
      have hd : dist x c ≤ 1 / 2 := hx
      exact (hseg _ (hradS x hne) _ ⟨by linarith [not_le.mp h], by linarith⟩).2
  have hΨS : ∀ x ∈ S, Ψ x = f x := by
    intro x hx
    have hd : dist x c = 1 / 2 := hx
    have h : ¬dist x c ≤ 1 / 4 := by rw [hd]; norm_num
    have h2 : rad x = x := by
      change c + (2 * dist x c)⁻¹ • (x - c) = x
      rw [hd]
      norm_num
    simp only [hΨ, ite_eq_right h]
    rw [h2, hd]
    norm_num
    exact hFf x
  have hsq : ∀ z : I × I, ((z.1 : ℝ), (z.2 : ℝ)) ∈ K := by
    intro z
    rw [hK, mem_closedBall, hcoord]
    have h1 := z.1.2
    have h2 := z.2.2
    refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor
    · linarith [h1.1]
    · linarith [h1.2]
    · linarith [h2.1]
    · linarith [h2.2]
  have hsqS : ∀ z : I × I, (z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1) →
      ((z.1 : ℝ), (z.2 : ℝ)) ∈ S := by
    intro z hz
    refine le_antisymm (hsq z) ?_
    rw [hcoord]
    rcases hz with h | h | h | h
    · refine le_trans ?_ (le_max_left _ _)
      rw [h]
      norm_num
    · refine le_trans ?_ (le_max_left _ _)
      rw [h]
      norm_num
    · refine le_trans ?_ (le_max_right _ _)
      rw [h]
      norm_num
    · refine le_trans ?_ (le_max_right _ _)
      rw [h]
      norm_num
  have hfz : ∀ z : I × I, f ((z.1 : ℝ), (z.2 : ℝ)) = H z := by
    intro z
    change H (projIcc 0 1 zero_le_one (z.1 : ℝ), projIcc 0 1 zero_le_one (z.2 : ℝ)) = H z
    rw [projIcc_val, projIcc_val]
  have hhom : ℓ.Homotopic (Path.refl v) := by
    refine ⟨{
      toFun := fun z => ⟨Ψ ((z.1 : ℝ), (z.2 : ℝ)), hΨr _ (hsq z)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (hΨc.comp_continuous ?_ hsq) _
        exact (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)
      map_zero_left := fun t => Subtype.ext ?_
      map_one_left := fun t => Subtype.ext ?_
      prop' := fun s t ht => Subtype.ext ?_ }⟩
    · change Ψ (((0 : I) : ℝ), (t : ℝ)) = (ℓ t).1
      rw [hΨS _ (hsqS (0, t) (Or.inl rfl)), hfz (0, t), H.apply_zero]
      rfl
    · change Ψ (((1 : I) : ℝ), (t : ℝ)) = v.1
      rw [hΨS _ (hsqS (1, t) (Or.inr (Or.inl rfl))), hfz (1, t), H.apply_one]
      rfl
    · change Ψ ((s : ℝ), (t : ℝ)) = (ℓ t).1
      rcases ht with rfl | ht
      · rw [hΨS _ (hsqS (s, 0) (Or.inr (Or.inr (Or.inl rfl)))), hfz (s, 0), H.source, ℓ.source]
        rfl
      · rw [mem_singleton_iff] at ht
        subst ht
        rw [hΨS _ (hsqS (s, 1) (Or.inr (Or.inr (Or.inr rfl)))), hfz (s, 1), H.target, ℓ.target]
        rfl
  have h := Path.Homotopic.Quotient.eq.mpr hhom
  rw [Path.Homotopic.Quotient.mk_refl] at h
  exact congrArg FundamentalGroup.fromPath h

theorem injective_fundamentalGroup_compl {EV V EM M : Type*} [NormedAddCommGroup EV]
    [NormedSpace ℝ EV] [FiniteDimensional ℝ EV] [TopologicalSpace V] [ChartedSpace EV V]
    [IsManifold 𝓘(ℝ, EV) ∞ V] (A : Ambient EV V) [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    (AM : Ambient EM M) {r : M → V} (hr : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ r)
    (hrc : IsClosed (range r)) (h4 : 4 < finrank ℝ EV) (hcodim : 2 + finrank ℝ EM < finrank ℝ EV)
    (v : ↥(range r)ᶜ) :
    Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range r)ᶜ, V)) v) :=
  injective_fundamentalGroup_compl_subset A AM hr hrc Subset.rfl h4 hcodim v

end Novikov.SmoothCobordism.Whitney
