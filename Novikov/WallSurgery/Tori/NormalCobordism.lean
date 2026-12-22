module

public import Novikov.WallSurgery.Tori.Cobordism
public import Novikov.WallSurgery.Tori.Tools
public import Novikov.WallSurgery.Tori.Cover
public import Novikov.WallSurgery.Tori.StandardBijective
public import Novikov.WallSurgery.Tori.Normal.Cells
public import Novikov.WallSurgery.Tori.Normal.Embedding
public import Novikov.WallSurgery.Tori.Normal.Framing
public import Novikov.WallSurgery.Tori.Normal.StructureCover
public import Novikov.WallSurgery.Tori.Normal.Transverse
public import Novikov.WallSurgery.Tori.Normal.MappingSpace
public import Novikov.WallSurgery.Tori.Normal.Degree

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere openUnitBall)
open _root_.Novikov.WallSurgery.Normal (exists_partialDiffeomorph)

theorem isStructureCover_mul {k n : ℕ} {l l' : ℕ} {y y₁ y₂ : StructureRep k n}
    (h₂ : IsStructureCover (fun _ => l') y₂ y₁) (h₁ : IsStructureCover (fun _ => l) y₁ y) :
    IsStructureCover (fun _ => l * l') y₂ y := by
  obtain ⟨p₂, hp₂⟩ := h₂
  obtain ⟨p₁, hp₁⟩ := h₁
  have hc : ∀ z : Target k n, coverMap (fun _ => l * l') z =
      coverMap (fun _ => l) (coverMap (fun _ => l') z) := fun z =>
    Prod.ext rfl (funext fun i => mul_nsmul' _ _ _)
  refine ⟨p₁ ∘ p₂, fun q => ?_, fun q => ?_, fun a z haz => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (K := manifoldModel (k + n)) (P := y.manifold) (hp₂.1 q)
      (hp₁.1 (p₂ q))
  · rw [hc, ← hp₂.2.1, ← hp₁.2.1]
    rfl
  · rw [hc] at haz
    obtain ⟨b, ⟨hb₁, hb₂⟩, hbu⟩ := hp₁.2.2 a _ haz
    obtain ⟨q, ⟨hq₁, hq₂⟩, hqu⟩ := hp₂.2.2 b z hb₂
    refine ⟨q, ⟨?_, hq₂⟩, fun q' hq' => hqu q' ⟨?_, hq'.2⟩⟩
    · change p₁ (p₂ q) = a
      rw [hq₁, hb₁]
    · refine hbu (p₂ q') ⟨hq'.1, ?_⟩
      rw [hp₂.2.1, hq'.2]

theorem isLocalHomeomorph_prodMap {X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] {f : X → Y} {g : X' → Y'}
    (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) : IsLocalHomeomorph (Prod.map f g) := by
  intro x
  obtain ⟨e₁, h₁, he₁⟩ := hf x.1
  obtain ⟨e₂, h₂, he₂⟩ := hg x.2
  exact ⟨e₁.prod e₂, ⟨h₁, h₂⟩, by rw [he₁, he₂]; rfl⟩

namespace TwistedEmbedding

variable {K k n : ℕ} {γ : Twist k K} {y y' : StructureRep k n}

theorem collapse_eq_of_fibres (e : TwistedEmbedding K γ y) (e' : TwistedEmbedding K γ y')
    (t t' : Torus n)
    (h : ∀ (d : Disc k) (s : FibreSphere K) (v : Fibre K),
      (∃ q : y'.manifold × Fibre K, q.2 = v ∧ (e'.toFun q).1 = (d, t') ∧
          ((e'.toFun q).2 : FibreSphere K) = s) ↔
        ∃ q : y.manifold × Fibre K, q.2 = v ∧ (e.toFun q).1 = (d, t) ∧
          ((e.toFun q).2 : FibreSphere K) = s) :
    e'.collapse t' = e.collapse t := by
  refine Subtype.ext (ContinuousMap.ext fun z => ?_)
  change e'.collapseFun ((z.1, t'), z.2) = e.collapseFun ((z.1, t), z.2)
  have key : ∀ v : Fibre K, e'.collapseFun ((z.1, t'), z.2) = (v : FibreSphere K) ↔
      e.collapseFun ((z.1, t), z.2) = (v : FibreSphere K) := fun v =>
    (e'.collapseFun_eq_coe_iff _ _ _).trans
      ((h z.1 z.2 v).trans (e.collapseFun_eq_coe_iff _ _ _).symm)
  rcases eq_or_ne (e'.collapseFun ((z.1, t'), z.2)) OnePoint.infty with h₁ | h₁
  · rcases eq_or_ne (e.collapseFun ((z.1, t), z.2)) OnePoint.infty with h₂ | h₂
    · rw [h₁, h₂]
    · obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 h₂
      rw [← hv]
      exact (key v).2 hv.symm
  · obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 h₁
    rw [← hv, (key v).1 hv.symm]

theorem exists_of_sEquiv (e : TwistedEmbedding K γ y) (h : SEquiv y y') :
    ∃ e' : TwistedEmbedding K γ y', e'.collapse = e.collapse := by
  obtain ⟨G, hG, hH⟩ := h
  set J := manifoldModel (k + n) with hJ
  set C := y.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2} with hC
  set C' := y'.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2} with hC'
  set H : y.manifold × Fibre K ≃ₜ y'.manifold × Fibre K :=
    G.toHomeomorph.prodCongr (Homeomorph.refl _) with hHdef
  set E : y'.manifold × Fibre K → Target k n × Fibre K := fun q => e.toFun (G.symm q.1, q.2)
    with hE
  have hEo : IsOpenEmbedding E := e.isOpenEmbedding.comp H.symm.isOpenEmbedding
  have hsm : ∀ p, ∃ U ∈ 𝓝 p, ∃ L : y'.manifold × Fibre K →
        (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K,
      ContMDiffOn (J.prod 𝓘(ℝ, Fibre K))
          𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) ∞ L U ∧
        (∀ q ∈ U, ((E q).1.1 : EuclideanSpace ℝ (Fin k)) = (L q).1.1 ∧
          (E q).1.2 = torusMk (L q).1.2 ∧ (E q).2 = (L q).2) ∧
        (mfderiv (J.prod 𝓘(ℝ, Fibre K))
          𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) L p).IsInvertible := by
    intro p
    obtain ⟨U, hU, L, hL, hLE, hLi⟩ := e.smooth (G.symm p.1, p.2)
    set ψ : (y'.manifold × Fibre K) ≃ₘ⟮J.prod 𝓘(ℝ, Fibre K), J.prod 𝓘(ℝ, Fibre K)⟯
        (y.manifold × Fibre K) := G.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, Fibre K) (Fibre K) ∞) with hψ
    have hUo := interior_mem_nhds.2 hU
    have hLo : ContMDiffOn (J.prod 𝓘(ℝ, Fibre K))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) ∞ L (interior U) :=
      hL.mono interior_subset
    refine ⟨ψ ⁻¹' interior U, ψ.continuous.continuousAt.preimage_mem_nhds hUo, L ∘ ψ,
      hLo.comp ψ.contMDiff.contMDiffOn (fun _ h => h),
      fun q hq => hLE (ψ q) (interior_subset (s := U) hq), ?_⟩
    have h₁ : MDifferentiableAt (J.prod 𝓘(ℝ, Fibre K))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) L (ψ p) :=
      (hLo.contMDiffAt (isOpen_interior.mem_nhds (mem_of_mem_nhds hUo))).mdifferentiableAt
        (by simp)
    rw [mfderiv_comp p h₁ (ψ.mdifferentiable (by simp) p),
      ← ψ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact hLi.comp (ContinuousLinearMap.isInvertible_equiv)
  have hcol : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v,
      E (y'.collar.toFun a, v) = (collarPoint a.1, (γ a.1.1 : Fibre K →L[ℝ] Fibre K) v) := by
    intro a ha v
    change e.toFun (G.symm (y'.collar.toFun a), v) = _
    rw [← hG a ha, G.symm_apply_apply]
    exact e.collar a ha v
  have hG' : ∀ x ∈ C', G.symm x ∈ C := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, by rw [← hG a ha, G.symm_apply_apply]⟩
  have hGs : C(y'.manifold, y.manifold) := ⟨G.symm, G.symm.continuous⟩
  have hhom : ContinuousMap.HomotopicRel
      ⟨fun x => (E (x, 0)).1, continuous_fst.comp
        (hEo.continuous.comp (continuous_id.prodMk continuous_const))⟩ y'.map C' := by
    obtain ⟨H₁⟩ := e.homotopic
    obtain ⟨H₂⟩ := hH
    set f₁ : C(y'.manifold, Target k n) := ⟨fun x => (E (x, 0)).1, continuous_fst.comp
      (hEo.continuous.comp (continuous_id.prodMk continuous_const))⟩ with hf₁
    set f₂ : C(y'.manifold, Target k n) :=
      y.map.comp ⟨G.symm, G.symm.continuous⟩ with hf₂
    have h₁ : f₁.HomotopicRel f₂ C' := ⟨
      { toFun := fun z => H₁ (z.1, G.symm z.2)
        continuous_toFun := H₁.continuous.comp
          (continuous_fst.prodMk (G.symm.continuous.comp continuous_snd))
        map_zero_left := fun x => H₁.apply_zero _
        map_one_left := fun x => H₁.apply_one _
        prop' := fun t x hx => H₁.eq_fst t (hG' x hx) }⟩
    have h₂ : y'.map.HomotopicRel f₂ C' := by
      refine ⟨{ toFun := fun z => H₂ (z.1, G.symm z.2)
                continuous_toFun := H₂.continuous.comp
                  (continuous_fst.prodMk (G.symm.continuous.comp continuous_snd))
                map_zero_left := fun x => ?_
                map_one_left := fun x => H₂.apply_one _
                prop' := fun t x hx => ?_ }⟩
      · exact (H₂.apply_zero _).trans (congrArg y'.map (G.apply_symm_apply x))
      · exact (H₂.eq_fst t (hG' x hx)).trans (congrArg y'.map (G.apply_symm_apply x))
    exact h₁.trans h₂.symm
  refine ⟨⟨E, hEo, hsm, hcol, hhom⟩, ContinuousMap.ext fun t => ?_⟩
  refine collapse_eq_of_fibres e _ t t fun d s v => ?_
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨(G.symm q.1, q.2), hq⟩
  · rintro ⟨q, hq⟩
    refine ⟨(G q.1, q.2), ?_⟩
    change q.2 = v ∧ (e.toFun (G.symm (G q.1), q.2)).1 = (d, t) ∧
      ((e.toFun (G.symm (G q.1), q.2)).2 : FibreSphere K) = s
    rw [G.symm_apply_apply]
    exact hq

theorem exists_of_cover (e : TwistedEmbedding K γ y) (l : ℕ) (hl : l ≠ 0)
    (h : IsStructureCover (fun _ => l) y' y) :
    ∃ e' : TwistedEmbedding K γ y', e'.collapse = e.collapse.comp (torusNsmul n l) := by
  obtain ⟨p, hp⟩ := h
  set J := manifoldModel (k + n) with hJ
  set π : C(Target k n, Target k n) := coverMap (fun _ => l) with hπdef
  have hπ : IsCoveringMap π := isCoveringMap_coverMap _ fun _ => hl
  obtain ⟨H₁⟩ := e.homotopic
  have hpc : Continuous p := hp.1.contMDiff.continuous
  have hec : Continuous e.toFun := e.isOpenEmbedding.continuous
  set C := y.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2} with hC
  set β : y.manifold → Fibre K → ℝ → Target k n := fun m v t =>
    if t ≤ 1 / 2 then H₁ (unitInterval.symm (projIcc 0 1 zero_le_one (2 * t)), m)
    else (e.toFun (m, (2 * t - 1) • v)).1 with hβ
  have hβc : Continuous fun z : (y.manifold × Fibre K) × ℝ => β z.1.1 z.1.2 z.2 := by
    refine continuous_if_le continuous_snd continuous_const ?_ ?_ fun z hz => ?_
    · exact (H₁.continuous.comp ((unitInterval.continuous_symm.comp (continuous_projIcc.comp
        (continuous_const.mul continuous_snd))).prodMk
          (continuous_fst.comp continuous_fst))).continuousOn
    · exact (continuous_fst.comp (hec.comp ((continuous_fst.comp continuous_fst).prodMk
        (((continuous_const.mul continuous_snd).sub continuous_const).smul
          (continuous_snd.comp continuous_fst))))).continuousOn
    · rw [hz, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right,
        show (⟨1, right_mem_Icc.2 zero_le_one⟩ : unitInterval) = 1 from rfl,
        unitInterval.symm_one, H₁.apply_zero, sub_self, zero_smul]
      rfl
  have hβ0 : ∀ m v, β m v 0 = y.map m := fun m v => by
    rw [hβ]
    dsimp only
    rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero, projIcc_left,
      show (⟨0, left_mem_Icc.2 zero_le_one⟩ : unitInterval) = 0 from rfl, unitInterval.symm_zero,
      H₁.apply_one]
  have hβ1 : ∀ m v, β m v 1 = (e.toFun (m, v)).1 := fun m v => by
    rw [hβ]
    dsimp only
    rw [ite_eq_right (by norm_num : ¬(1 : ℝ) ≤ 1 / 2), show (2 : ℝ) * 1 - 1 = 1 by norm_num,
      one_smul]
  set B : C(unitInterval × (y'.manifold × Fibre K), Target k n) :=
    ⟨fun z => β (p z.2.1) z.2.2 z.1, hβc.comp (((hpc.comp (continuous_fst.comp
      continuous_snd)).prodMk (continuous_snd.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp continuous_fst))⟩ with hB
  set f₀ : C(y'.manifold × Fibre K, Target k n) := ⟨fun a => y'.map a.1,
    y'.map.continuous.comp continuous_fst⟩ with hf₀
  have H0 : ∀ a, B (0, a) = π (f₀ a) := fun a => (hβ0 _ _).trans (hp.2.1 a.1)
  set G := hπ.liftHomotopy B f₀ H0 with hG
  have hGπ : ∀ t a, π (G (t, a)) = β (p a.1) a.2 t := fun t a =>
    congrFun (hπ.liftHomotopy_lifts B f₀ H0) (t, a)
  have hG0 : ∀ a, G (0, a) = y'.map a.1 := fun a => hπ.liftHomotopy_zero B f₀ H0 a
  have hGc : ∀ a, Continuous fun t : unitInterval => G (t, a) := fun a =>
    G.continuous.comp (continuous_id.prodMk continuous_const)
  set lf : y'.manifold × Fibre K → Target k n := fun a => G (1, a) with hlf
  have hlfc : Continuous lf := G.continuous.comp (continuous_const.prodMk continuous_id)
  have hlfπ : ∀ a, π (lf a) = (e.toFun (p a.1, a.2)).1 := fun a => (hGπ 1 a).trans (hβ1 _ _)
  have huniq : ∀ q q' : y'.manifold, p q = p q' → y'.map q = y'.map q' → q = q' :=
    fun q q' h₁ h₂ => (hp.2.2 (p q) (y'.map q) (hp.2.1 q)).unique ⟨rfl, rfl⟩ ⟨h₁.symm, h₂.symm⟩
  have hU : ∀ (m : y.manifold) (v : Fibre K) (z : Target k n), (e.toFun (m, v)).1 = π z →
      ∃ q, p q = m ∧ lf (q, v) = z := by
    intro m v z hz
    set rv : C(unitInterval, Target k n) := ⟨fun s => β m v (unitInterval.symm s),
      hβc.comp ((continuous_const (y := (m, v))).prodMk
        (continuous_subtype_val.comp unitInterval.continuous_symm))⟩ with hrv
    have h0 : rv 0 = π z := by
      change β m v (unitInterval.symm 0 : unitInterval) = π z
      rw [unitInterval.symm_zero, Icc.coe_one, hβ1, hz]
    set ρ := hπ.liftPath rv z h0 with hρ
    have hρπ : ∀ s, π (ρ s) = β m v (unitInterval.symm s) := fun s =>
      congrFun (hπ.liftPath_lifts rv z h0) s
    have hρ0 : ρ 0 = z := hπ.liftPath_zero rv z h0
    have h1 : y.map m = coverMap (fun _ => l) (ρ 1) := by
      change y.map m = π (ρ 1)
      rw [hρπ, unitInterval.symm_one, Icc.coe_zero, hβ0]
    obtain ⟨q, ⟨hq₁, hq₂⟩, -⟩ := hp.2.2 m (ρ 1) h1
    refine ⟨q, hq₁, ?_⟩
    have heq : (fun t => G (t, (q, v))) = fun t => ρ (unitInterval.symm t) := by
      refine hπ.eq_of_comp_eq (hGc _) (ρ.continuous.comp unitInterval.continuous_symm)
        (funext fun t => ?_) 0 ?_
      · change π (G (t, (q, v))) = π (ρ (unitInterval.symm t))
        rw [hGπ, hρπ, unitInterval.symm_symm, hq₁]
      · rw [hG0, unitInterval.symm_zero]
        exact hq₂
    change G (1, (q, v)) = z
    rw [congrFun heq 1, unitInterval.symm_one, hρ0]
  have hUu : ∀ (q q' : y'.manifold) (v : Fibre K), p q = p q' → lf (q, v) = lf (q', v) →
      q = q' := by
    intro q q' v h₁ h₂
    have heq : (fun t => G (t, (q, v))) = fun t => G (t, (q', v)) := by
      refine hπ.eq_of_comp_eq (hGc _) (hGc _) (funext fun t => ?_) 1 h₂
      change π (G (t, (q, v))) = π (G (t, (q', v)))
      rw [hGπ, hGπ, h₁]
    refine huniq q q' h₁ ?_
    rw [← hG0 (q, v), ← hG0 (q', v)]
    exact congrFun heq 0
  set E : y'.manifold × Fibre K → Target k n × Fibre K :=
    fun a => (lf a, (e.toFun (p a.1, a.2)).2) with hE
  have hEc : Continuous E := hlfc.prodMk (continuous_snd.comp (hec.comp
    ((hpc.comp continuous_fst).prodMk continuous_snd)))
  have hsq : Prod.map π id ∘ E = e.toFun ∘ Prod.map p id := funext fun a =>
    Prod.ext (hlfπ a) rfl
  have hEi : Injective E := by
    rintro ⟨q, v⟩ ⟨q', v'⟩ hqq
    have h₁ : e.toFun (p q, v) = e.toFun (p q', v') := by
      have h₂ := congrArg (Prod.map π id) hqq
      exact (congrFun hsq (q, v)).symm.trans (h₂.trans (congrFun hsq (q', v')))
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 (e.isOpenEmbedding.injective h₁)
    change v = v' at h₃
    subst h₃
    exact Prod.ext (hUu q q' v h₂ (congrArg Prod.fst hqq)) rfl
  have hEo : IsOpenEmbedding E := by
    refine IsLocalHomeomorph.isOpenEmbedding_of_injective ?_ hEi
    refine IsLocalHomeomorph.of_comp (g := Prod.map π id) ?_
      (isLocalHomeomorph_prodMap (isLocalHomeomorph_coverMap _ fun _ => hl)
        (Homeomorph.refl (Fibre K)).isLocalHomeomorph) hEc
    rw [hsq]
    exact e.isOpenEmbedding.isLocalHomeomorph.comp
      (isLocalHomeomorph_prodMap hp.1.isLocalHomeomorph
        (Homeomorph.refl (Fibre K)).isLocalHomeomorph)
  have hsm : ∀ a, ∃ U ∈ 𝓝 a, ∃ L : y'.manifold × Fibre K →
        (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K,
      ContMDiffOn (J.prod 𝓘(ℝ, Fibre K))
          𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) ∞ L U ∧
        (∀ b ∈ U, ((E b).1.1 : EuclideanSpace ℝ (Fin k)) = (L b).1.1 ∧
          (E b).1.2 = torusMk (L b).1.2 ∧ (E b).2 = (L b).2) ∧
        (mfderiv (J.prod 𝓘(ℝ, Fibre K))
          𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) L a).IsInvertible := by
    intro a
    set P : y'.manifold × Fibre K → y.manifold × Fibre K := Prod.map p id with hP
    have hPc : Continuous P := hpc.prodMap continuous_id
    obtain ⟨U, hU', L, hL, hLE, hLi⟩ := e.smooth (P a)
    have hUo := interior_mem_nhds.2 hU'
    have hLo : ContMDiffOn (J.prod 𝓘(ℝ, Fibre K))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) ∞ L (interior U) :=
      hL.mono interior_subset
    have hPd : IsLocalDiffeomorph (J.prod 𝓘(ℝ, Fibre K)) (J.prod 𝓘(ℝ, Fibre K)) ∞ P := fun b =>
      _root_.Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_prodMap (hp.1 b.1)
        ((Diffeomorph.refl 𝓘(ℝ, Fibre K) (Fibre K) ∞).isLocalDiffeomorph b.2)
    have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl
    have hlift : ∀ i, ∃ m : ℤ, (lf a).2 i =
        (((l : ℝ)⁻¹ * ((L (P a)).1.2 i + m) : ℝ) : AddCircle (1 : ℝ)) := by
      intro i
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective ((lf a).2 i)
      have h₁ : ((l • r : ℝ) : AddCircle (1 : ℝ)) = ((L (P a)).1.2 i : AddCircle (1 : ℝ)) := by
        rw [AddCircle.coe_nsmul]
        refine (congrArg (l • ·) hr).trans ?_
        have h₂ := congrFun (congrArg Prod.snd (hlfπ a)) i
        exact h₂.trans (congrFun (hLE (P a) (mem_of_mem_nhds hU')).2.1 i)
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h₁
      obtain ⟨m, hm⟩ := h₁
      rw [zsmul_one, nsmul_eq_mul] at hm
      refine ⟨m, hr.symm.trans (congrArg _ ?_)⟩
      rw [hm]
      field_simp
      ring
    choose b hb using hlift
    set A : ((EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) ≃L[ℝ]
        ((EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) :=
      ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin k))).prodCongr
        (ContinuousLinearEquiv.smulLeft (Units.mk0 ((l : ℝ)⁻¹) (inv_ne_zero hl')))).prodCongr
          (ContinuousLinearEquiv.refl ℝ (Fibre K)) with hA
    set c₀ : (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K :=
      ((0, fun i => (l : ℝ)⁻¹ * b i), 0) with hc₀
    set Fa : (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K →
        (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K := fun z => A z + c₀ with hFa
    set L' : y'.manifold × Fibre K → (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K :=
      Fa ∘ (L ∘ P) with hL'
    have hFac : ContDiff ℝ ∞ Fa := A.contDiff.add contDiff_const
    have h1 : ∀ z, (Fa z).1.1 = z.1.1 := fun z => add_zero _
    have h2 : ∀ z i, (Fa z).1.2 i = (l : ℝ)⁻¹ * (z.1.2 i + b i) := fun z i => by
      change (l : ℝ)⁻¹ * z.1.2 i + (l : ℝ)⁻¹ * b i = _
      rw [mul_add]
    have h3 : ∀ z, (Fa z).2 = z.2 := fun z => add_zero _
    set δ : y'.manifold × Fibre K → Torus n := fun x => (lf x).2 - torusMk (L' x).1.2 with hδ
    set W := P ⁻¹' interior U with hW
    have hWo : IsOpen W := isOpen_interior.preimage hPc
    have haW : a ∈ W := show P a ∈ interior U from mem_of_mem_nhds hUo
    have hL'c : ContMDiffOn (J.prod 𝓘(ℝ, Fibre K))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) ∞ L' W :=
      hFac.contMDiff.comp_contMDiffOn (hLo.comp hPd.contMDiff.contMDiffOn (fun _ h => h))
    have hδc : ContinuousOn δ W :=
      (continuous_snd.comp hlfc).continuousOn.sub ((continuous_torusMk n).comp_continuousOn
        ((continuous_snd.comp continuous_fst).comp_continuousOn hL'c.continuousOn))
    have hδt : ∀ x ∈ W, ∀ i, l • δ x i = 0 := by
      intro x hx i
      have h₁ : l • (lf x).2 i = ((L (P x)).1.2 i : AddCircle (1 : ℝ)) :=
        (congrFun (congrArg Prod.snd (hlfπ x)) i).trans
          (congrFun (hLE (P x) (interior_subset (s := U) hx)).2.1 i)
      have h₂ : l • (torusMk (L' x).1.2 i) = ((L (P x)).1.2 i : AddCircle (1 : ℝ)) := by
        change l • (((Fa (L (P x))).1.2 i : ℝ) : AddCircle (1 : ℝ)) = _
        rw [← AddCircle.coe_nsmul, h2, nsmul_eq_mul, mul_inv_cancel_left₀ hl', AddCircle.coe_add,
          add_eq_left, AddCircle.coe_eq_zero_iff]
        exact ⟨b i, zsmul_one _⟩
      change l • ((lf x).2 i - torusMk (L' x).1.2 i) = 0
      rw [smul_sub, h₁, h₂, sub_self]
    have hδ0 : δ a = 0 := by
      funext i
      change (lf a).2 i - (((Fa (L (P a))).1.2 i : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [h2, ← hb i, sub_self]
    set T : Set (Torus n) := {z | ∀ i, l • z i = 0} with hT
    have hTf : T.Finite := by
      have h₁ : {z : AddCircle (1 : ℝ) | l • z = 0}.Finite :=
        AddCircle.finite_torsion_of_isSMulRegular 1 l fun u v huv => by
          simpa [nsmul_eq_mul, hl] using huv
      have h₂ : T = Set.univ.pi fun _ => {z : AddCircle (1 : ℝ) | l • z = 0} := by
        ext z
        simp [hT]
      rw [h₂]
      exact Set.Finite.pi fun _ => h₁
    have hT0 : (T \ {0})ᶜ ∈ 𝓝 (0 : Torus n) :=
      (hTf.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    have hδN : δ ⁻¹' (T \ {0})ᶜ ∈ 𝓝 a := by
      refine (hδc.continuousAt (hWo.mem_nhds haW)).preimage_mem_nhds ?_
      rw [hδ0]
      exact hT0
    refine ⟨W ∩ δ ⁻¹' (T \ {0})ᶜ, inter_mem (hWo.mem_nhds haW) hδN, L',
      hL'c.mono inter_subset_left, fun x hx => ?_, ?_⟩
    · have hxW : P x ∈ U := interior_subset (s := U) hx.1
      have hδx : δ x = 0 := by
        by_contra h
        exact hx.2 ⟨hδt x hx.1, h⟩
      refine ⟨?_, sub_eq_zero.1 hδx, ?_⟩
      · change ((lf x).1 : EuclideanSpace ℝ (Fin k)) = (Fa (L (P x))).1.1
        rw [h1, ← (hLE _ hxW).1]
        have h₄ := congrArg (fun z : Target k n => (z.1 : EuclideanSpace ℝ (Fin k))) (hlfπ x)
        exact h₄
      · change (e.toFun (P x)).2 = (Fa (L (P x))).2
        rw [h3]
        exact (hLE _ hxW).2.2
    · have hLd : MDifferentiableAt (J.prod 𝓘(ℝ, Fibre K))
          𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) L (P a) :=
        (hLo.contMDiffAt (isOpen_interior.mem_nhds (mem_of_mem_nhds hUo))).mdifferentiableAt
          (by simp)
      have hPda : MDifferentiableAt (J.prod 𝓘(ℝ, Fibre K)) (J.prod 𝓘(ℝ, Fibre K)) P a :=
        (hPd a).mdifferentiableAt (by simp)
      have hFad : MDifferentiableAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K)
          𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) Fa ((L ∘ P) a) :=
        (hFac.contMDiff.contMDiffAt (x := (L ∘ P) a)).mdifferentiableAt (by simp)
      have hFaD : (mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K)
          𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) Fa
            ((L ∘ P) a)).IsInvertible := by
        have h₁ := (A.hasFDerivAt.add_const c₀ (x := (L ∘ P) a)).hasMFDerivAt.mfderiv
        rw [show Fa = fun z => A z + c₀ from rfl]
        exact h₁.symm ▸ ContinuousLinearMap.isInvertible_equiv
      have hLPd : MDifferentiableAt (J.prod 𝓘(ℝ, Fibre K))
          𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) (L ∘ P) a :=
        hLd.comp a hPda
      rw [hL', mfderiv_comp a hFad hLPd, mfderiv_comp a hLd hPda,
        ← (hPd a).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact hFaD.comp (hLi.comp ContinuousLinearMap.isInvertible_equiv)
  have hcollar : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 →
      p (y'.collar.toFun a) = y.collar.toFun (scaleCollar (fun _ => l) a) := by
    intro a _
    have h₁ : y.map (p (y'.collar.toFun a)) =
        collarPoint (scaleCollar (fun _ => l) a).1 := by
      rw [hp.2.1, y'.collar.map_toFun, collarPoint_scaleCollar]
    have h₂ : 1 / 2 < ‖((y.map (p (y'.collar.toFun a))).1 : EuclideanSpace ℝ (Fin k))‖ := by
      rw [hp.2.1]
      exact norm_eq_of_collar
    obtain ⟨b, hb⟩ := exists_collar_eq y h₂
    rw [← hb]
    refine collar_eq_of_collarPoint_eq y ?_
    rw [← y.collar.map_toFun, hb, h₁]
  have hconst : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 → ∀ (v : Fibre K) t,
      G (t, (y'.collar.toFun a, v)) = collarPoint a.1 := by
    intro a ha v t
    set q := y'.collar.toFun a with hq
    have hpq : p q = y.collar.toFun (scaleCollar (fun _ => l) a) := hcollar a ha
    have hmC : p q ∈ C := ⟨scaleCollar (fun _ => l) a, ha, hpq.symm⟩
    have hym : y.map (p q) = π (collarPoint a.1) := by
      rw [hpq, y.collar.map_toFun, collarPoint_scaleCollar]
    have hbase : ∀ t : unitInterval, β (p q) v t = π (collarPoint a.1) := by
      intro t
      rw [hβ]
      dsimp only
      split_ifs with ht
      · rw [H₁.eq_snd _ hmC, hym]
      · rw [hpq, e.collar (scaleCollar (fun _ => l) a) ha, collarPoint_scaleCollar]
    have heq : (fun t => G (t, (q, v))) = fun _ => (collarPoint a.1 : Target k n) := by
      refine hπ.eq_of_comp_eq (hGc _) continuous_const (funext fun t => ?_) 0 ?_
      · exact (hGπ t (q, v)).trans (hbase t)
      · exact (hG0 (q, v)).trans (y'.collar.map_toFun a)
    exact congrFun heq t
  have hcol : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v,
      E (y'.collar.toFun a, v) = (collarPoint a.1, (γ a.1.1 : Fibre K →L[ℝ] Fibre K) v) := by
    intro a ha v
    refine Prod.ext (hconst a ha v 1) ?_
    change (e.toFun (p (y'.collar.toFun a), v)).2 = _
    rw [hcollar a ha, e.collar (scaleCollar (fun _ => l) a) ha]
    rfl
  have hhom : ContinuousMap.HomotopicRel
      ⟨fun x => (E (x, 0)).1, continuous_fst.comp
        (hEo.continuous.comp (continuous_id.prodMk continuous_const))⟩ y'.map
      (y'.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2}) := by
    refine ContinuousMap.HomotopicRel.symm ⟨?_⟩
    exact
      { toFun := fun z => G (z.1, (z.2, 0))
        continuous_toFun := G.continuous.comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
        map_zero_left := fun x => hG0 (x, 0)
        map_one_left := fun _ => rfl
        prop' := by
          rintro t _ ⟨a, ha, rfl⟩
          exact (hconst a ha 0 t).trans (y'.collar.map_toFun a).symm }
  refine ⟨⟨E, hEo, hsm, hcol, hhom⟩, ContinuousMap.ext fun t => ?_⟩
  refine collapse_eq_of_fibres e _ (l • t) t fun d s v => ?_
  have hπd : π (d, t) = (d, l • t) := rfl
  constructor
  · rintro ⟨⟨q, w⟩, hv, h₁, h₂⟩
    refine ⟨(p q, w), hv, ?_, h₂⟩
    rw [← hlfπ (q, w), show lf (q, w) = (d, t) from h₁, hπd]
  · rintro ⟨⟨m, w⟩, hv, h₁, h₂⟩
    obtain ⟨q, hq₁, hq₂⟩ := hU m w (d, t) (h₁.trans hπd.symm)
    refine ⟨(q, w), hv, hq₂, ?_⟩
    change ((e.toFun (p q, w)).2 : FibreSphere K) = s
    rw [hq₁]
    exact h₂

end TwistedEmbedding

theorem homotopic_const_of_joined {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b : Y}
    (h : Joined a b) : (ContinuousMap.const X a).Homotopic (ContinuousMap.const X b) := by
  obtain ⟨p⟩ := h
  exact ⟨{ toFun := fun z => p z.1
           continuous_toFun := p.continuous.comp continuous_fst
           map_zero_left := fun _ => p.source
           map_one_left := fun _ => p.target }⟩

theorem isOfFinOrder_of_twisted {K k n : ℕ} {γ : Twist k K} (hK : n + k + 2 ≤ K)
    (c : C(Torus n, TwistedSphereMap γ)) :
    ∃ l : ℕ, l ≠ 0 ∧ (c.comp (torusNsmul n l)).Nullhomotopic := by
  refine exists_nsmul_nullhomotopic c fun s e _ _ _ _ _ a _ => ?_
  have hs : s + 1 ≤ n := by simpa using Fintype.card_le_of_embedding e
  have : Finite (HomotopyGroup (Fin (s + 1)) (TwistedSphereMap γ) (c 0)) :=
    finite_pi_twistedSphereMap (by omega) (by omega) _
  exact isOfFinOrder_of_finite _


theorem exists_twistedEmbedding_of_isStandard {K n : ℕ} (γ : Twist 0 K) {y : StructureRep 0 n}
    (h : IsStandard y) (r : Fibre K ≃L[ℝ] Fibre K) :
    ∃ e : TwistedEmbedding K γ y, e.collapse = ContinuousMap.const (Torus n) (sphereMap γ r) := by
  obtain ⟨hbij, hloc⟩ := bijective_map_of_isStandard h
  set J := manifoldModel (0 + n) with hJ
  set f : y.manifold ≃ₜ Target 0 n := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective y.map hbij) y.map.continuous with hf
  set E : y.manifold × Fibre K → Target 0 n × Fibre K := Prod.map y.map r with hE
  have hEo : IsOpenEmbedding E := (f.prodCongr r.toHomeomorph).isOpenEmbedding
  have hsm : ∀ p, ∃ U ∈ 𝓝 p, ∃ L : y.manifold × Fibre K →
        (EuclideanSpace ℝ (Fin 0) × (Fin n → ℝ)) × Fibre K,
      ContMDiffOn (J.prod 𝓘(ℝ, Fibre K))
          𝓘(ℝ, (EuclideanSpace ℝ (Fin 0) × (Fin n → ℝ)) × Fibre K) ∞ L U ∧
        (∀ q ∈ U, ((E q).1.1 : EuclideanSpace ℝ (Fin 0)) = (L q).1.1 ∧
          (E q).1.2 = torusMk (L q).1.2 ∧ (E q).2 = (L q).2) ∧
        (mfderiv (J.prod 𝓘(ℝ, Fibre K))
          𝓘(ℝ, (EuclideanSpace ℝ (Fin 0) × (Fin n → ℝ)) × Fibre K) L p).IsInvertible := by
    intro p
    obtain ⟨z, Φ, hz, hzp, hΦ⟩ := hloc p.1
    set pt : openUnitBall 0 := ⟨0, mem_ball_self one_pos⟩ with hpt
    set U : Set (y.manifold × Fibre K) := Prod.fst ⁻¹' Φ.target with hU
    have hUo : IsOpen U := Φ.open_target.preimage continuous_fst
    have hpU : p ∈ U := by
      change p.1 ∈ Φ.target
      rw [← hzp]
      exact Φ.map_source' hz
    set L : y.manifold × Fibre K → (EuclideanSpace ℝ (Fin 0) × (Fin n → ℝ)) × Fibre K :=
      fun q => ((0, (Φ.invFun q.1).2), r q.2) with hL
    set M : (EuclideanSpace ℝ (Fin 0) × (Fin n → ℝ)) × Fibre K → y.manifold × Fibre K :=
      fun w => (Φ (pt, w.1.2), r.symm w.2) with hM
    have hLs : ContMDiffOn (J.prod 𝓘(ℝ, Fibre K))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin 0) × (Fin n → ℝ)) × Fibre K) ∞ L U := by
      have h₁ : ContMDiffOn (J.prod 𝓘(ℝ, Fibre K)) 𝓘(ℝ, Fin n → ℝ) ∞
          (fun q : y.manifold × Fibre K => (Φ.invFun q.1).2) U :=
        contMDiff_snd.comp_contMDiffOn (Φ.contMDiffOn_invFun.comp contMDiff_fst.contMDiffOn
          fun _ h => h)
      have h₂ : ContMDiffOn (J.prod 𝓘(ℝ, Fibre K)) 𝓘(ℝ, Fibre K) ∞
          (fun q : y.manifold × Fibre K => r q.2) U :=
        (r.contDiff.contMDiff.comp contMDiff_snd).contMDiffOn
      exact (contMDiffOn_const.prodMk_space h₁).prodMk_space h₂
    have hLp : L p = ((0, z), r p.2) := by
      have h₁ : Φ.invFun p.1 = (pt, z) := by
        rw [← hzp]
        exact Φ.left_inv' hz
      rw [hL]
      dsimp only
      rw [h₁]
    have hLM : ∀ᶠ w in 𝓝 (L p), (L ∘ M) w = w := by
      have h₁ : ∀ᶠ w : (EuclideanSpace ℝ (Fin 0) × (Fin n → ℝ)) × Fibre K in 𝓝 (L p),
          (pt, w.1.2) ∈ Φ.source := by
        have hc : Continuous fun w : (EuclideanSpace ℝ (Fin 0) × (Fin n → ℝ)) × Fibre K =>
            ((pt, w.1.2) : openUnitBall 0 × (Fin n → ℝ)) :=
          continuous_const.prodMk (continuous_snd.comp continuous_fst)
        refine hc.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds ?_)
        rw [hLp]
        exact hz
      filter_upwards [h₁] with w hw
      have h₂ : Φ.invFun (Φ (pt, w.1.2)) = (pt, w.1.2) := Φ.left_inv' hw
      change ((0, (Φ.invFun (Φ (pt, w.1.2))).2), r (r.symm w.2)) = w
      rw [h₂, r.apply_symm_apply]
      exact Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl
    have hML : ∀ᶠ q in 𝓝 p, (M ∘ L) q = q := by
      filter_upwards [hUo.mem_nhds hpU] with q hq
      have h₁ : (pt, (Φ.invFun q.1).2) = Φ.invFun q.1 :=
        Prod.ext (Subtype.ext (Subsingleton.elim _ _)) rfl
      change (Φ (pt, (Φ.invFun q.1).2), r.symm (r q.2)) = q
      rw [h₁, r.symm_apply_apply]
      exact Prod.ext (Φ.right_inv' hq) rfl
    have hMs : MDifferentiableAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin 0) × (Fin n → ℝ)) × Fibre K)
        (J.prod 𝓘(ℝ, Fibre K)) M (L p) := by
      have h₁ : ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin 0) × (Fin n → ℝ)) × Fibre K) J ∞
          (fun w => Φ (pt, w.1.2)) (L p) := by
        have hΦs : ContMDiffAt ((𝓡 0).prod 𝓘(ℝ, Fin n → ℝ)) J ∞ Φ (pt, z) :=
          Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hz)
        have hi : ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin 0) × (Fin n → ℝ)) × Fibre K)
            ((𝓡 0).prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun w => (pt, w.1.2)) (L p) :=
          contMDiffAt_const.prodMk
            (contDiff_snd.comp contDiff_fst).contMDiff.contMDiffAt
        have e₁ : (pt, (L p).1.2) = (pt, z) := by rw [hLp]
        exact (e₁ ▸ hΦs).comp (L p) hi
      exact (h₁.prodMk (r.symm.contDiff.comp contDiff_snd).contMDiff.contMDiffAt).mdifferentiableAt
        (by simp)
    have hLd : MDifferentiableAt (J.prod 𝓘(ℝ, Fibre K))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin 0) × (Fin n → ℝ)) × Fibre K) L p :=
      (hLs.contMDiffAt (hUo.mem_nhds hpU)).mdifferentiableAt (by simp)
    have hMLp : M (L p) = p := hML.self_of_nhds
    have c₁ := mfderiv_comp (L p) (hMLp.symm ▸ hLd) hMs
    have c₂ := mfderiv_comp p hMs hLd
    rw [Filter.EventuallyEq.mfderiv_eq (show L ∘ M =ᶠ[𝓝 (L p)] id from hLM), mfderiv_id] at c₁
    rw [Filter.EventuallyEq.mfderiv_eq (show M ∘ L =ᶠ[𝓝 p] id from hML), mfderiv_id] at c₂
    rw [hMLp] at c₁
    refine ⟨U, hUo.mem_nhds hpU, L, hLs, fun q hq => ?_,
      ContinuousLinearMap.IsInvertible.of_inverse c₁.symm c₂.symm⟩
    have h₁ : y.map q.1 = y.map (Φ (Φ.invFun q.1)) := congrArg y.map (Φ.right_inv' hq).symm
    rw [hΦ _ (Φ.map_target' hq)] at h₁
    exact ⟨Subsingleton.elim _ _, congrArg Prod.snd h₁, rfl⟩
  have hcol : ∀ a : collarDomain 0 n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v,
      E (y.collar.toFun a, v) = (collarPoint a.1, (γ a.1.1 : Fibre K →L[ℝ] Fibre K) v) :=
    fun a => isEmptyElim a.1.1
  have hhom : ContinuousMap.HomotopicRel
      ⟨fun x => (E (x, 0)).1, continuous_fst.comp
        (hEo.continuous.comp (continuous_id.prodMk continuous_const))⟩ y.map
      (y.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2}) := by
    have e₁ : (⟨fun x => (E (x, 0)).1, continuous_fst.comp
        (hEo.continuous.comp (continuous_id.prodMk continuous_const))⟩ :
          C(y.manifold, Target 0 n)) = y.map := rfl
    rw [e₁]
    exact ⟨ContinuousMap.HomotopyRel.refl _ _⟩
  let e : TwistedEmbedding K γ y := ⟨E, hEo, hsm, hcol, hhom⟩
  refine ⟨e, ContinuousMap.ext fun t => Subtype.ext (ContinuousMap.ext fun q => ?_)⟩
  obtain ⟨d, s⟩ := q
  change e.collapseFun ((d, t), s) = Homeomorph.onePointCongr r.symm.toHomeomorph s
  induction s using OnePoint.rec with
  | infty => rfl
  | coe w =>
    obtain ⟨m, hm⟩ := hbij.2 (d, t)
    have h₁ := e.collapseFun_apply (m, r.symm w)
    have h₂ : (e.toFun (m, r.symm w)) = ((d, t), w) := Prod.ext hm (r.apply_symm_apply w)
    rw [h₂] at h₁
    exact h₁

theorem exists_finite_cobordism_representatives {k n : ℕ} (h : k + n = 6) (hk : 1 ≤ k)
    (hk' : k ≤ 4) : ∃ (ι : Type) (_ : Finite ι) (r : ι → StructureRep k n),
      ∀ y : StructureRep k n, IsCoveringInvariant y → ∃ i, Nonempty (Cobordism (r i) y) := by
  obtain ⟨K, hK, ι, hι, γ, hF⟩ := exists_twistedEmbedding_cover k n (Or.inl ⟨h, hk, hk'⟩)
  have main : ∀ y : StructureRep k n, IsCoveringInvariant y →
      ∃ i, ∃ e : TwistedEmbedding K (γ i) y, ∃ x, e.collapse.Homotopic (ContinuousMap.const _ x) := by
    intro y hy
    obtain ⟨l, hl, y', hc, i, ⟨e⟩⟩ := hF y
    obtain ⟨l₂, hl₂, x, hx⟩ := isOfFinOrder_of_twisted (by omega : n + k + 2 ≤ K) e.collapse
    obtain ⟨y'', hc''⟩ := exists_isStructureCover_general y' (fun _ => l₂) fun _ => hl₂
    obtain ⟨e'', he''⟩ := e.exists_of_cover l₂ hl₂ hc''
    obtain ⟨z, hz, hzy⟩ := hy (l * l₂) (mul_ne_zero hl hl₂)
    have hs : SEquiv y'' y := sEquiv_trans (sEquiv_of_isStructureCover
      (fun _ => mul_ne_zero hl hl₂) (isStructureCover_mul hc'' hc) hz) hzy
    obtain ⟨e₁, he₁⟩ := e''.exists_of_sEquiv hs
    exact ⟨i, e₁, x, by rwa [he₁, he'']⟩
  have hfin : ∀ i, Finite (ZerothHomotopy (TwistedSphereMap (γ i))) := by
    intro i
    rcases isEmpty_or_nonempty (TwistedSphereMap (γ i)) with he | ⟨⟨c⟩⟩
    · have : IsEmpty (ZerothHomotopy (TwistedSphereMap (γ i))) :=
        ⟨fun q => Quotient.inductionOn q fun x => isEmptyElim x⟩
      infer_instance
    · have : Finite (HomotopyGroup (Fin 0) (TwistedSphereMap (γ i)) c) :=
        finite_pi_twistedSphereMap (by omega) (by omega) c
      exact Finite.of_equiv _ (HomotopyGroup.pi0EquivZerothHomotopy (x := c))
  set Real : (Σ i, ZerothHomotopy (TwistedSphereMap (γ i))) → Prop := fun j =>
    ∃ y : StructureRep k n, ∃ e : TwistedEmbedding K (γ j.1) y, ∃ x,
      Quotient.mk (pathSetoid _) x = j.2 ∧ e.collapse.Homotopic (ContinuousMap.const _ x) with hReal
  refine ⟨{j // Real j}, inferInstance, fun j => j.2.choose, fun y hy => ?_⟩
  obtain ⟨i, e, x, hx⟩ := main y hy
  refine ⟨⟨⟨i, Quotient.mk (pathSetoid _) x⟩, y, e, x, rfl, hx⟩, ?_⟩
  set j : {j // Real j} := ⟨⟨i, Quotient.mk (pathSetoid _) x⟩, y, e, x, rfl, hx⟩ with hj
  obtain ⟨e₀, x₀, hq, hx₀⟩ := j.2.choose_spec
  have hjoin : Joined x₀ x := Quotient.exact hq
  exact e₀.nonempty_cobordism e
    (hx₀.trans ((homotopic_const_of_joined hjoin).trans hx.symm))

theorem exists_cover_cobordism_standard {n : ℕ} (hn : 6 ≤ n)
    (y₀ : StructureRep 0 n) (h₀ : IsStandard y₀) (y : StructureRep 0 n) :
    ∃ l : ℕ, l ≠ 0 ∧ ∃ y' : StructureRep 0 n,
      IsStructureCover (fun _ => l) y' y ∧ Nonempty (Cobordism y₀ y') := by
  obtain ⟨K, hK, ι, -, γ, hF⟩ := exists_twistedEmbedding_cover 0 n (Or.inr ⟨rfl, hn⟩)
  obtain ⟨l, hl, y', hc, i, ⟨e⟩⟩ := hF y
  obtain ⟨l₂, hl₂, x, hx⟩ := isOfFinOrder_of_twisted (by omega : n + 0 + 2 ≤ K) e.collapse
  obtain ⟨y'', hc''⟩ := exists_isStructureCover_general y' (fun _ => l₂) fun _ => hl₂
  obtain ⟨e'', he''⟩ := e.exists_of_cover l₂ hl₂ hc''
  have hx'' : e''.collapse.Homotopic (ContinuousMap.const _ x) := by rwa [he'']
  obtain ⟨r, hr⟩ := exists_joined_sphereMap_collapse (by omega : 2 ≤ K) e'' 0
  have hjx : Joined (e''.collapse 0) x := by
    obtain ⟨H⟩ := hx''
    exact ⟨⟨(H.evalAt 0).toContinuousMap, (H.evalAt 0).source, (H.evalAt 0).target⟩⟩
  obtain ⟨e₀, he₀⟩ := exists_twistedEmbedding_of_isStandard (γ i) h₀ r
  refine ⟨l * l₂, mul_ne_zero hl hl₂, y'', isStructureCover_mul hc'' hc,
    e₀.nonempty_cobordism e'' ?_⟩
  rw [he₀]
  exact (homotopic_const_of_joined (hr.trans hjx)).trans hx''.symm

end Novikov.WallSurgery.Tori
