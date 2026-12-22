module

public import Novikov.WallSurgery.Tori.Signature.ClosureFoldData
public import Novikov.WallSurgery.Tori.Signature.ClosureSpace
public import Novikov.WallSurgery.Tori.Signature.ClosureTorusChart
public import Novikov.WallSurgery.Tori.Signature.ClosureBandDiffeo
public import Novikov.WallSurgery.Tori.Signature.ClosureInterior

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n : ℕ}

def closureCollar {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) M] {f : C(M, Target (k + 1) n)}
    (C : Collar f (equatorBand k))
    (z : (HandleSphere k × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1) : M :=
  C.toFun (seamBandPoint z.1.1 z.1.2 z.2.1 (halfValue z.2.2))

theorem isLocalDiffeomorphAt_closureCollar {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) M] {f : C(M, Target (k + 1) n)}
    (C : Collar f (equatorBand k))
    (z : (HandleSphere k × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1) (hθ : |z.2.1| < 1 / 4)
    (hs : halfValue z.2.2 < 1 / 4) :
    IsLocalDiffeomorphAt (((𝓡 (k - 1)).prod 𝓘(ℝ, Fin n → ℝ)).prod (𝓘(ℝ).prod (𝓡∂ 1)))
      (manifoldModel (k + 1 + n)) ∞ (closureCollar C) z := by
  cases k with
  | zero => exact isEmptyElim z.1.1
  | succ q =>
    exact IsLocalDiffeomorphAt.comp (K := manifoldModel (q + 1 + 1 + n)) (P := M)
      (isLocalDiffeomorphAt_seamBandPoint z hθ hs) (C.isLocalDiffeomorph _)

theorem closureCollar_mem_boundary {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) M] {f : C(M, Target (k + 1) n)}
    (C : Collar f (equatorBand k))
    (z : (HandleSphere k × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1)
    (hs : halfValue z.2.2 ≤ 1 / 4) :
    closureCollar C z ∈ (manifoldModel (k + 1 + n)).boundary M ↔ halfValue z.2.2 = 0 := by
  unfold closureCollar
  rw [C.mem_boundary_iff, seamBandPoint_time (halfValue_nonneg _) hs]

theorem eq_of_cornerPoint_eq {v v' : HandleSphere k} {θ θ' : ℝ} (hθ : |θ| ≤ 1 / 4)
    (hθ' : |θ'| ≤ 1 / 4) (h : cornerPoint v θ = cornerPoint v' θ') : θ = θ' ∧ v = v' := by
  have hp := Real.pi_gt_three
  have mem (x : ℝ) (hx : |x| ≤ 1 / 4) : x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    obtain ⟨a, b⟩ := abs_le.1 hx
    exact ⟨by linarith, by linarith⟩
  have last := congrArg (fun u : HandleSphere (k + 1) =>
    (u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) h
  simp only [cornerPoint_last] at last
  have e : θ = θ' := Real.injOn_sin (mem θ hθ) (mem θ' hθ') last
  refine ⟨e, Subtype.ext ?_⟩
  have head := congrArg (fun u : HandleSphere (k + 1) =>
    headPart (u : EuclideanSpace ℝ (Fin (k + 1)))) h
  simp only [headPart_cornerPoint] at head
  rw [e] at head
  have cpos : 0 < Real.cos θ' := by
    obtain ⟨a, b⟩ := abs_le.1 hθ'
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  exact smul_right_injective _ cpos.ne' head

theorem closureCollar_eq {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) M] {f : C(M, Target (k + 1) n)}
    (C : Collar f (equatorBand k))
    (z z' : (HandleSphere k × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1)
    (hθ : |z.2.1| < 1 / 4) (hs : halfValue z.2.2 < 1 / 4) (hθ' : |z'.2.1| < 1 / 4)
    (hs' : halfValue z'.2.2 < 1 / 4) (h : closureCollar C z = closureCollar C z') :
    z.2.1 = z'.2.1 ∧ z.2.2 = z'.2.2 ∧ z.1.1 = z'.1.1 ∧ torusMk z.1.2 = torusMk z'.1.2 := by
  obtain ⟨h1, h2, h3⟩ := (C.eq_iff _ _).1 h
  have b := seamBandPoint_val (v := z.1.1) (t := z.1.2) hθ.le hs.le
  have b' := seamBandPoint_val (v := z'.1.1) (t := z'.1.2) hθ'.le hs'.le
  rw [b, b'] at h1 h2 h3
  obtain ⟨e1, e2⟩ := eq_of_cornerPoint_eq hθ.le hθ'.le h1
  have time : halfValue z.2.2 = halfValue z'.2.2 := by
    have r (x : ℝ) (x0 : 0 ≤ x) (x1 : x < 1 / 4) : (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = x := by
      rw [projIcc_of_mem zero_le_one ⟨x0, (x1.trans (by norm_num)).le⟩]
    have c := congrArg (fun u : unitInterval => (u : ℝ)) h3
    change (projIcc (0 : ℝ) 1 zero_le_one (halfValue z.2.2) : ℝ) =
      (projIcc (0 : ℝ) 1 zero_le_one (halfValue z'.2.2) : ℝ) at c
    rwa [r _ (halfValue_nonneg _) hs, r _ (halfValue_nonneg _) hs'] at c
  refine ⟨e1, ?_, e2, h2⟩
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact time

theorem exists_interior_chart_of_eq {b e : ℕ} (hb : b = e + 1) {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace b) M] [IsManifold (manifoldModel b) ∞ M] {p : M}
    (hp : p ∉ (manifoldModel b).boundary M) :
    ∃ χ : (Fin b → ℝ) → M,
      (∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, Fin b → ℝ) (manifoldModel b) ∞ χ v) ∧
        Injective χ ∧ (∀ v, χ v ∉ (manifoldModel b).boundary M) ∧ p ∈ range χ := by
  subst hb
  exact exists_interior_chart hp

theorem Cobordism.exists_closureData {y : StructureRep k n} {c : Cobordism y y} (m : c.Marking)
    (h : 5 ≤ k + n) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace (Fin (k + n + 1) → ℝ) Z)
      (glue : C(c.data.2.manifold, Z)),
      T2Space Z ∧ CompactSpace Z ∧ SecondCountableTopology Z ∧
      IsManifold 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ Z ∧ Surjective glue ∧
      (∀ p p', glue p = glue p' ↔ Cobordism.FoldRel m p p') ∧
      ContMDiff (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ glue ∧
      (∀ p, (¬ ∃ q, m.lower q = p ∧ m.upper q = p) →
        Injective (mfderiv (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ) glue p)) ∧
      (∃ (Φ : HandleSphere k × (Fin n → ℝ) × ℂ → Z) (δ : ℝ), 0 < δ ∧
        (∀ z : HandleSphere k × (Fin n → ℝ) × ℂ, ‖z.2.2‖ < δ ^ 2 →
          IsLocalDiffeomorphAt ((𝓡 (k - 1)).prod ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, ℂ)))
            𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ Φ z) ∧
        ∀ (v : HandleSphere k) (t : Fin n → ℝ) (α : ℝ) (a : collarDomain (k + 1) n (equatorBand k)),
          a.1.1 = cornerPoint v α → a.1.2.1 = t → α ^ 2 + (a.1.2.2 : ℝ) ^ 2 < δ ^ 2 →
            Φ (v, t, ((α : ℂ) + (a.1.2.2 : ℝ) * Complex.I) ^ 2) = glue (c.data.2.collar.toFun a)) ∧
      ∃ torus : C(Z, Torus n), ∀ p, torus (glue p) = (c.data.2.map p).2 := by
  obtain ⟨j, hj⟩ : ∃ j, k + n = j + 1 := ⟨k + n - 1, by omega⟩
  obtain ⟨ψ, hψ, hψ0, hψi⟩ := exists_seamCharts hj
  let lower : C(y.manifold, c.data.2.manifold) :=
    ⟨m.lower, m.isSmoothEmbedding_lower.isEmbedding.continuous⟩
  let upper : C(y.manifold, c.data.2.manifold) :=
    ⟨m.upper, m.isSmoothEmbedding_upper.isEmbedding.continuous⟩
  let B : Set y.manifold := (manifoldModel (k + n)).boundary y.manifold
  let γ : (HandleSphere k × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1 → c.data.2.manifold :=
    closureCollar c.data.2.collar
  have hhalf : halfValue (HomotopySphere.halfLine 0 le_rfl) = 0 := halfValue_halfLine 0 le_rfl
  have γ0 (v : HandleSphere k) (t : Fin n → ℝ) (θ : ℝ) :
      γ ((v, t), θ, HomotopySphere.halfLine 0 le_rfl) =
        c.data.2.collar.toFun (seamBandPoint v t θ 0) := by
    change c.data.2.collar.toFun (seamBandPoint v t θ (halfValue (HomotopySphere.halfLine 0 le_rfl))) = _
    rw [hhalf]
  have face_mem (q : y.manifold) : m.lower q ∈ lowerFace c.data.2 := m.range_lower ▸ mem_range_self q
  have face_mem' (q : y.manifold) : m.upper q ∈ upperFace c.data.2 :=
    m.range_upper ▸ mem_range_self q
  have boundaryPoint (q : y.manifold) (hq : q ∈ B) :
      ∃ (v : HandleSphere k) (t : Fin n → ℝ),
        m.lower q = γ ((v, t), 0, HomotopySphere.halfLine 0 le_rfl) ∧
          m.upper q = γ ((v, t), 0, HomotopySphere.halfLine 0 le_rfl) := by
    obtain ⟨a, ha, ha0⟩ := y.exists_collar_of_mem_boundary hq
    obtain ⟨q', hq', hl, hu⟩ := m.exists_fold a.1.1 a.1.2.1 (θ := 0) (by norm_num) le_rfl
    have e : q' = q := by
      rw [← hq', ← ha]
      refine congrArg _ (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))))
      change (projIcc (0 : ℝ) 1 zero_le_one (-4 * 0 / Real.pi) : ℝ) = (a.1.2.2 : ℝ)
      rw [mul_zero, zero_div, projIcc_left, ha0]
    refine ⟨a.1.1, a.1.2.1, ?_, ?_⟩
    · rw [γ0, ← e, hl]
    · rw [γ0, ← e, hu, neg_zero]
  have gluing : IsBoundaryGluing ((manifoldModel (k + 1 + n)).boundary c.data.2.manifold) lower
      upper B :=
    { union := by
        refine Subset.antisymm (union_subset ?_ ?_) fun p hp => ?_
        · rintro _ ⟨q, rfl⟩
          exact (face_mem q).1
        · rintro _ ⟨q, rfl⟩
          exact (face_mem' q).1
        · have hn := c.data.2.norm_map p hp
          rcases le_total (((c.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) 0
            with h0 | h0
          · have : p ∈ range m.lower := by
              rw [m.range_lower]
              exact ⟨hp, hn, h0⟩
            exact Or.inl this
          · have : p ∈ range m.upper := by
              rw [m.range_upper]
              exact ⟨hp, hn, h0⟩
            exact Or.inr this
      injective_lower := m.isSmoothEmbedding_lower.isEmbedding.injective
      injective_upper := m.isSmoothEmbedding_upper.isEmbedding.injective
      eq_iff := fun q q' => by
        refine ⟨fun e => by
          obtain ⟨rfl, h1⟩ := (m.lower_eq_upper_iff _ _).1 e
          exact ⟨rfl, StructureRep.mem_boundary_of_norm_eq_one h1⟩, ?_⟩
        rintro ⟨rfl, hq⟩
        obtain ⟨v, t, hl, hu⟩ := boundaryPoint q hq
        exact hl.trans hu.symm }
  have hne : ((manifoldModel (k + 1 + n)).boundary c.data.2.manifold).Nonempty := by
    obtain ⟨e, -⟩ := y.isHomotopyEquiv
    have z : Target k n := (⟨0, mem_closedBall_self zero_le_one⟩, fun _ => 0)
    exact ⟨m.lower (e.invFun z), (face_mem _).1⟩
  let K : Set (HandleSphere k × (Fin n → ℝ)) :=
    univ ×ˢ Set.pi univ fun _ => Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hKp : ∀ p : HandleSphere k × (Fin n → ℝ), ∃ p' ∈ K, ∀ θ s, γ (p, θ, s) = γ (p', θ, s) := by
    intro p
    refine ⟨(p.1, fun i => Int.fract (p.2 i)), ⟨mem_univ _, fun i _ =>
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, fun θ s => ?_⟩
    refine (c.data.2.collar.eq_iff _ _).2 ⟨rfl, funext fun i => ?_, rfl⟩
    change ((p.2 i : ℝ) : AddCircle (1 : ℝ)) = ((Int.fract (p.2 i) : ℝ) : AddCircle (1 : ℝ))
    rw [← Int.self_sub_floor, AddCircle.coe_sub, eq_comm, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨⌊p.2 i⌋, by rw [zsmul_eq_mul, mul_one]⟩
  have hu : ∀ z z' : (HandleSphere k × (Fin n → ℝ)) × ℝ × EuclideanHalfSpace 1,
      |z.2.1| < 1 / 4 → z.2.2.1 0 < 1 / 4 → |z'.2.1| < 1 / 4 → z'.2.2.1 0 < 1 / 4 → γ z = γ z' →
        z.2.1 = z'.2.1 ∧ z.2.2 = z'.2.2 ∧
          ∀ (θ : ℝ) (s : EuclideanHalfSpace 1), γ (z.1, θ, s) = γ (z'.1, θ, s) := by
    intro z z' a b d e heq
    obtain ⟨h1, h2, h3, h4⟩ := closureCollar_eq c.data.2.collar z z' a b d e heq
    refine ⟨h1, h2, fun θ s => (c.data.2.collar.eq_iff _ _).2 ⟨?_, h4, rfl⟩⟩
    change cornerPoint z.1.1 (seamClamp θ) = cornerPoint z'.1.1 (seamClamp θ)
    rw [h3]
  have hψi' : ∀ a w w', γ (ψ a w, 0, HomotopySphere.halfLine 0 le_rfl) = γ (ψ a w', 0, HomotopySphere.halfLine 0 le_rfl) →
      w = w' := by
    intro a w w' heq
    have q : |(0 : ℝ)| < 1 / 4 := by norm_num
    have s : halfValue (HomotopySphere.halfLine 0 le_rfl) < 1 / 4 := by
      rw [hhalf]
      norm_num
    obtain ⟨-, -, h3, h4⟩ := closureCollar_eq c.data.2.collar
      (ψ a w, 0, HomotopySphere.halfLine 0 le_rfl) (ψ a w', 0, HomotopySphere.halfLine 0 le_rfl) q s q s heq
    exact hψi a w w' h3 h4
  have hfold : ∀ p θ, |θ| < 1 / 4 → θ ≤ 0 →
      ∃ q, lower q = γ (p, θ, HomotopySphere.halfLine 0 le_rfl) ∧ upper q = γ (p, -θ, HomotopySphere.halfLine 0 le_rfl) := by
    intro p θ hθ h0
    obtain ⟨q, -, hl, hr⟩ := m.exists_fold p.1 p.2 hθ.le h0
    exact ⟨q, hl.trans (γ0 _ _ _).symm, hr.trans (γ0 _ _ _).symm⟩
  have hcover : ∀ q ∈ B, ∃ p, lower q = γ (p, 0, HomotopySphere.halfLine 0 le_rfl) := by
    intro q hq
    obtain ⟨v, t, hl, -⟩ := boundaryPoint q hq
    exact ⟨(v, t), hl⟩
  have hface : ∀ q ∉ B, ∃ η : (Fin (k + n) → ℝ) → y.manifold, (∀ v, η v ∉ B) ∧ q ∈ range η ∧
      Injective (lower ∘ η) ∧ Injective (upper ∘ η) ∧
      ContMDiff 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + 1 + n)) ∞ (lower ∘ η) ∧
      ContMDiff 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + 1 + n)) ∞ (upper ∘ η) ∧
      (∀ v, Injective (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + 1 + n)) (lower ∘ η) v)) ∧
      ∀ v, Injective
        (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + 1 + n)) (upper ∘ η) v) := by
    intro q hq
    obtain ⟨η, hη, inj, int, mem⟩ := exists_interior_chart_of_eq hj hq
    have n0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have ηs : ContMDiff 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + n)) ∞ η := fun v =>
      (hη v).contMDiffAt
    have comp (g : y.manifold → c.data.2.manifold)
        (hg : Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞ g) :
        Injective (g ∘ η) ∧
          ContMDiff 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + 1 + n)) ∞ (g ∘ η) ∧
          ∀ v, Injective
            (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + 1 + n)) (g ∘ η) v) := by
      have gs := hg.isImmersion.contMDiff
      refine ⟨hg.isEmbedding.injective.comp inj, gs.comp ηs, fun v => ?_⟩
      rw [mfderiv_comp v (gs.mdifferentiableAt n0) (ηs.mdifferentiableAt n0)]
      exact (hg.isImmersion.mfderiv_injective n0 _).comp (injective_mfderiv_of_localDiffeo (hη v))
    obtain ⟨il, sl, dl⟩ := comp m.lower m.isSmoothEmbedding_lower
    obtain ⟨iu, su, du⟩ := comp m.upper m.isSmoothEmbedding_upper
    exact ⟨η, int, mem, il, iu, sl, su, dl, du⟩
  obtain ⟨Z, tZ, cZ, glue, t2, cpt, sc, man, surj, rel, smooth, imm, Φ, δ, δpos, Φd, Φv⟩ :=
    exists_closureSpace (N := k + n) (d := k + 1 + n) (by omega) lower upper B gluing hne
      ((𝓡 (k - 1)).prod 𝓘(ℝ, Fin n → ℝ)) γ (α0 := 1 / 4) (by norm_num) hK hKp
      (fun z a b => isLocalDiffeomorphAt_closureCollar c.data.2.collar z a b)
      (fun z _ b => closureCollar_mem_boundary c.data.2.collar z (le_of_lt b))
      (fun p θ => (closureCollar_mem_boundary c.data.2.collar (p, θ, HomotopySphere.halfLine 0 le_rfl)
        (by change halfValue (HomotopySphere.halfLine 0 le_rfl) ≤ 1 / 4; rw [hhalf]; norm_num)).2 hhalf)
      hu hj ψ hψ hψ0 hψi' hfold hcover hface
  have q : IsQuotientMap glue :=
    (glue.continuous.isClosedMap).isQuotientMap glue.continuous surj
  have factors : FactorsThrough
      (⟨fun p => (c.data.2.map p).2, continuous_snd.comp c.data.2.map.continuous⟩ :
        C(c.data.2.manifold, Torus n)) glue := by
    intro p p' e
    change (c.data.2.map p).2 = (c.data.2.map p').2
    have face (x : y.manifold) : (c.data.2.map (m.lower x)).2 = (c.data.2.map (m.upper x)).2 :=
      (m.map_lower x).2.trans (m.map_upper x).2.symm
    rcases (rel p p').1 e with rfl | ⟨x, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rfl
    · rw [h1, h2]
      exact face x
    · rw [h1, h2]
      exact (face x).symm
  set δ' := min δ (1 / 4) with hδ'
  have δ'pos : 0 < δ' := lt_min δpos (by norm_num)
  have δ'le : δ' ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ δ'pos.le (min_le_left _ _) 2
  refine ⟨Z, tZ, cZ, glue, t2, cpt, sc, man, surj, rel, smooth, imm,
    ⟨fun z => Φ ((z.1, z.2.1), z.2.2), δ', δ'pos, fun z hz => ?_, fun v t α a ha ht hsq => ?_⟩,
    q.lift _ factors, fun p => ?_⟩
  · let A : (HandleSphere k × (Fin n → ℝ) × ℂ) ≃ₘ^∞⟮(𝓡 (k - 1)).prod
        ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, ℂ)), ((𝓡 (k - 1)).prod 𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, ℂ)⟯
        ((HandleSphere k × (Fin n → ℝ)) × ℂ) :=
      { toEquiv := (Equiv.prodAssoc (HandleSphere k) (Fin n → ℝ) ℂ).symm
        contMDiff_toFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
          (contMDiff_snd.comp contMDiff_snd)
        contMDiff_invFun := (contMDiff_fst.comp contMDiff_fst).prodMk
          ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd) }
    have d1 := A.isLocalDiffeomorph z
    exact IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, Fin (k + n + 1) → ℝ)) (P := Z) d1
      (Φd ((z.1, z.2.1), z.2.2) (lt_of_lt_of_le hz δ'le))
  · have s0 : 0 ≤ (a.1.2.2 : ℝ) := a.1.2.2.2.1
    have small : α ^ 2 + (a.1.2.2 : ℝ) ^ 2 < δ' ^ 2 := hsq
    have q4 : δ' ≤ 1 / 4 := min_le_right _ _
    have hα : |α| ≤ 1 / 4 := (abs_lt_of_sq_lt_sq (b := δ') (by nlinarith) δ'pos.le).le.trans q4
    have hs : (a.1.2.2 : ℝ) ≤ 1 / 4 :=
      (le_abs_self _).trans ((abs_lt_of_sq_lt_sq (b := δ') (by nlinarith) δ'pos.le).le.trans q4)
    have e := Φv (v, t) α (a.1.2.2 : ℝ) s0 (lt_of_lt_of_le small δ'le)
    have z : (⟨α, (a.1.2.2 : ℝ)⟩ : ℂ) = (α : ℂ) + (a.1.2.2 : ℝ) * Complex.I :=
      Complex.mk_eq_add_mul_I _ _
    rw [← z]
    refine e.trans (congrArg glue ?_)
    change c.data.2.collar.toFun
      (seamBandPoint v t α (halfValue (HomotopySphere.halfLine (a.1.2.2 : ℝ) s0))) = _
    rw [halfValue_halfLine]
    refine congrArg _ (Subtype.ext ?_)
    rw [seamBandPoint_val hα hs]
    refine Prod.ext ha.symm (Prod.ext ht.symm (Subtype.ext ?_))
    change (projIcc (0 : ℝ) 1 zero_le_one (a.1.2.2 : ℝ) : ℝ) = (a.1.2.2 : ℝ)
    rw [projIcc_of_mem zero_le_one a.1.2.2.2]
  · exact DFunLike.congr_fun (q.lift_comp _ factors) p

end Novikov.WallSurgery.Tori
