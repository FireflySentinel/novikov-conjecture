module

public import Novikov.SmoothCobordism.Slide.Moves
public import Novikov.SmoothCobordism.Slide.Remove
public import Novikov.SmoothCobordism.HandleSlide.Stabilize
public import Novikov.SmoothCobordism.HandleSlide.Transvection
public import Novikov.SmoothCobordism.LevelGroup.Basic
public import Novikov.SmoothCobordism.Rearrange.Isotopy

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s n l : ℕ}
  {x : c.total}

def IsRealised (c : RelativeCobordism V V' B) (q s : ℕ) (x : c.total) {n l : ℕ}
    (X : Matrix (Fin n) (Fin l) (MonoidAlgebra ℤ (FundamentalGroup c.total x))) : Prop :=
  ∃ (f : c.MorseFunction) (ξ : f.GradientLikeField) (m : Marking ξ q s n l x),
    f.criticalPoints = range m.low ∪ range m.high ∧ ξ.IsOrdered ∧ Matrix.of m.entry = X

theorem IsRealised.diagonal_mul
    {X : Matrix (Fin n) (Fin l) (MonoidAlgebra ℤ (FundamentalGroup c.total x))}
    (h : IsRealised c q s x X) (i : Fin n) (ε : ℤˣ) (γ : FundamentalGroup c.total x) :
    IsRealised c q s x (diagonal (update 1 i (MonoidAlgebra.single γ (ε : ℤ))) * X) := by
  obtain ⟨f, ξ, m, hcrit, hord, rfl⟩ := h
  obtain ⟨m', -, hlow, hhigh, hentry⟩ := m.exists_smul_row i ε γ
  refine ⟨f, ξ, m', by rw [hlow, hhigh]; exact hcrit, hord, Matrix.ext fun a b => ?_⟩
  rw [Matrix.diagonal_mul]
  change m'.entry a b = _ * m.entry a b
  rw [hentry]
  rcases eq_or_ne a i with rfl | ha
  · rw [update_self, ite_eq_left rfl]
  · rw [update_of_ne ha, ite_eq_right ha, Pi.one_apply, one_mul]

theorem IsRealised.transvection_mul [ConnectedSpace c.total] [PathConnectedSpace V]
    (hlr : LevelGroup.Reflects
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v))
    {X : Matrix (Fin n) (Fin l) (MonoidAlgebra ℤ (FundamentalGroup c.total x))}
    (h : IsRealised c q s x X) {i j : Fin n} (hij : i ≠ j) :
    IsRealised c q s x
      (((1 : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ (FundamentalGroup c.total x))) +
        single i j 1) * X) := by
  obtain ⟨f, ξ, m, hcrit, hord, rfl⟩ := h
  have hlow : ∀ b, m.low b ∈ ξ.criticalOfIndex (q + 2) := fun b => m.range_low ▸ mem_range_self b
  have hhigh : ∀ a, m.high a ∈ ξ.criticalOfIndex (q + 3) := fun a =>
    m.range_high ▸ mem_range_self a
  have huniq : ∀ (p : c.total) (d d' : ℕ), p ∈ ξ.criticalOfIndex d →
      p ∈ ξ.criticalOfIndex d' → d = d' := by
    rintro p d d' ⟨_, h⟩ ⟨_, h'⟩
    exact h.symm.trans h'
  have hcases : ∀ p ∈ f.criticalPoints, (∃ b, p = m.low b) ∨ ∃ a, p = m.high a := by
    intro p hp
    rw [hcrit] at hp
    rcases hp with ⟨b, rfl⟩ | ⟨a, rfl⟩
    exacts [Or.inl ⟨b, rfl⟩, Or.inr ⟨a, rfl⟩]
  have hmin : ∀ p ∈ f.criticalPoints, ∀ d, p ∈ ξ.criticalOfIndex d → q + 2 ≤ d := by
    intro p hp d hd
    rcases hcases p hp with ⟨b, rfl⟩ | ⟨a, rfl⟩
    · exact (huniq _ _ _ (hlow b) hd).le
    · have := huniq _ _ _ (hhigh a) hd
      omega
  have hsep : ∀ p ∈ f.criticalPoints, f p < m.value ↔ p ∈ ξ.criticalOfIndex (q + 2) := by
    intro p hp
    rcases hcases p hp with ⟨b, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨fun _ => hlow b, fun _ => m.apply_low_lt b⟩
    · refine ⟨fun h => absurd h (not_lt.2 (m.lt_apply_high a).le), fun h => ?_⟩
      have := huniq _ _ _ (hhigh a) h
      omega
  have hreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value := by
    intro p hp
    rcases hcases p hp with ⟨b, rfl⟩ | ⟨a, rfl⟩
    exacts [(m.apply_low_lt b).ne, (m.lt_apply_high a).ne']
  obtain ⟨g, η, m', hg, -, -, hηord, hl, hh, -, -, hentry, -⟩ :=
    HandleSlide.exists_handle_slide hlr hls m hord hmin hsep hreg hij
  refine ⟨g, η, m', by rw [hg, hcrit, hl, hh], hηord, Matrix.ext fun a b => ?_⟩
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.of_apply, hentry]
  rcases eq_or_ne a i with rfl | ha
  · rw [ite_eq_left rfl, single_mul_apply_same, one_mul]
    rfl
  · rw [ite_eq_right ha, single_mul_apply_of_ne _ _ _ _ _ ha, add_zero]
    rfl

theorem IsRealised.elementary_mul [ConnectedSpace c.total] [PathConnectedSpace V]
    (hlr : LevelGroup.Reflects
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v))
    {E : GL (Fin n) (MonoidAlgebra ℤ (FundamentalGroup c.total x))}
    (hE : E ∈ whiteheadElementary (FundamentalGroup c.total x) n)
    {X : Matrix (Fin n) (Fin l) (MonoidAlgebra ℤ (FundamentalGroup c.total x))}
    (h : IsRealised c q s x X) : IsRealised c q s x (E.val * X) := by
  induction hE using Subgroup.closure_induction'' generalizing X with
  | mem E hE =>
    rcases hE with ⟨i, ε, γ, hE⟩ | ⟨i, j, hij, hE⟩
    · rw [hE]
      exact h.diagonal_mul i ε γ
    · rw [hE]
      exact h.transvection_mul hlr hls hij
  | inv_mem E hE =>
    rcases hE with ⟨i, ε, γ, hE⟩ | ⟨i, j, hij, hE⟩
    · have hinv : (E⁻¹).val = diagonal (update 1 i (MonoidAlgebra.single γ⁻¹ (ε : ℤ))) := by
        refine Units.inv_eq_of_mul_eq_one_right ?_
        rw [hE, diagonal_mul_diagonal, ← diagonal_one]
        refine congrArg diagonal (funext fun a => ?_)
        rcases eq_or_ne a i with rfl | ha
        · rw [update_self, update_self, MonoidAlgebra.single_mul_single, mul_inv_cancel,
            ← Units.val_mul, Int.units_mul_self, Units.val_one, ← MonoidAlgebra.one_def]
        · simp [ha]
      rw [hinv]
      exact h.diagonal_mul i ε γ⁻¹
    · have hinv : (E⁻¹).val = 1 - single i j 1 := by
        refine Units.inv_eq_of_mul_eq_one_right ?_
        rw [hE, mul_sub, add_mul, add_mul, one_mul, one_mul, mul_one,
          single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, add_sub_cancel_right]
      have hD : diagonal (update 1 i (MonoidAlgebra.single (1 : FundamentalGroup c.total x)
          ((-1 : ℤˣ) : ℤ))) = diagonal (update (1 : Fin n → _) i
            (-1 : MonoidAlgebra ℤ (FundamentalGroup c.total x))) := by
        rw [Units.val_neg, Units.val_one, MonoidAlgebra.single_neg, ← MonoidAlgebra.one_def]
      rw [hinv, ← diagonal_mul_transvection_mul_diagonal hij, ← hD, Matrix.mul_assoc,
        Matrix.mul_assoc]
      exact ((h.diagonal_mul i (-1) 1).transvection_mul hlr hls hij).diagonal_mul i (-1) 1
  | one =>
    rw [Units.val_one, Matrix.one_mul]
    exact h
  | mul E F _ _ hE hF =>
    rw [Units.val_mul, Matrix.mul_assoc]
    exact hE (hF h)

theorem IsRealised.stabilize
    {X : Matrix (Fin n) (Fin l) (MonoidAlgebra ℤ (FundamentalGroup c.total x))}
    (h : IsRealised c q s x X) :
    IsRealised c q s x
      (reindex finSumFinEquiv finSumFinEquiv (fromBlocks X 0 0 (1 : Matrix (Fin 1) (Fin 1) _))) := by
  obtain ⟨f, ξ, m, hcrit, hord, rfl⟩ := h
  exact HandleSlide.exists_stabilize m hcrit hord

theorem IsRealised.cancel [ConnectedSpace c.total] [PathConnectedSpace V] [Nonempty V']
    (hlr : LevelGroup.Reflects
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v)) (hq : q ≠ 0)
    {X : Matrix (Fin (n + 1)) (Fin (l + 1)) (MonoidAlgebra ℤ (FundamentalGroup c.total x))}
    (hX : ∀ b, X (Fin.last n) b = if b = Fin.last l then 1 else 0)
    (h : IsRealised c q s x X) :
    IsRealised c q s x (X.submatrix Fin.castSucc Fin.castSucc) := by
  obtain ⟨f, ξ, m, hcrit, hord, rfl⟩ := h
  have := LevelGroup.pathConnectedSpace_interior ξ m hlr hls hcrit
  obtain ⟨F, Φ, hF, hF0, hFsupp, hFΦ, hfix, htr, hone, hmiss⟩ :=
    m.exists_isolate
      (fun v => (LevelGroup.reflects_interior ξ m hlr hls hcrit m.interiorInclusion
        fun _ => rfl).injective v)
      (fun h0 => absurd h0 hq) (Fin.last n) (Fin.last l) hX
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun a => f (m.high a)
  set b : ℝ := (m.value + f (m.high i₀)) / 2 with hb
  have hvb : m.value < b := by
    have := m.lt_apply_high i₀
    linarith
  have hbh : ∀ a, b < f (m.high a) := fun a => by
    have h₁ := m.lt_apply_high i₀
    have h₂ := hi₀ a
    linarith
  have hb1 : b < 1 := (hbh i₀).trans_le (f.mem_Icc _).2
  have hreg : ∀ p ∈ f.criticalPoints, f p ∉ Icc m.value b := by
    intro p hp h
    rw [hcrit] at hp
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact absurd h.1 (not_le.mpr (m.apply_low_lt a))
    · exact absurd h.2 (not_le.mpr (hbh a))
  obtain ⟨ζ, heq, hidx, hleft, hright⟩ :=
    ξ.exists_field_of_isotopy m.level m.value_pos hvb hb1 hreg F hF hF0 hFsupp
  have hordζ : ζ.IsOrdered := m.isOrdered_of_field hcrit hord hvb.le hbh heq hidx hreg
  have hmem : ∀ a, m.high a ∈ ξ.criticalOfIndex (q + 3) := fun a =>
    m.range_high ▸ mem_range_self a
  have hmemlow : ∀ a, m.low a ∈ ξ.criticalOfIndex (q + 2) := fun a =>
    m.range_low ▸ mem_range_self a
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have harc : ∀ a : Fin n, Φ (m.sphere a.castSucc m.spherePoint) =
      m.sphere a.castSucc m.spherePoint := fun a => hfix _ (Fin.castSucc_lt_last a).ne _
  let γ : ∀ a, Path x (m.level.incl (Φ (m.sphere a m.spherePoint))) := fun a =>
    if h : a = Fin.last n then PathConnectedSpace.somePath _ _
    else (m.arc a).cast rfl (congrArg m.level.incl (hfix a h m.spherePoint))
  let m' : Marking ζ q s (n + 1) (l + 1) x :=
    { dim_eq := m.dim_eq
      value := m.value
      value_pos := m.value_pos
      value_lt_one := m.value_lt_one
      level := m.level
      low := m.low
      low_injective := m.low_injective
      range_low := m.range_low.trans (hidx _).symm
      high := m.high
      high_injective := m.high_injective
      range_high := m.range_high.trans (hidx _).symm
      apply_low_lt := m.apply_low_lt
      lt_apply_high := m.lt_apply_high
      model := m.model
      sphere := fun a => Φ ∘ m.sphere a
      isSmoothEmbedding_sphere := fun a =>
        isSmoothEmbedding_diffeomorph_comp Φ (m.isSmoothEmbedding_sphere a)
      range_sphere := fun a => by
        have h := hleft (m.high a) (hmem a).1 (m.lt_apply_high a)
        rw [h, ← m.range_sphere, hFΦ, range_comp]
        rfl
      sphere_interior := by
        rintro a _ ⟨z, rfl⟩
        exact ((Φ.isLocalDiffeomorph (m.sphere a z)).isInteriorPoint_iff (by simp)).mp
          (m.sphere_interior a (mem_range_self z))
      belt := m.belt
      isSmoothEmbedding_belt := m.isSmoothEmbedding_belt
      range_belt := fun a => by
        rw [m.range_belt, hright (m.low a) (hmemlow a).1 (m.apply_low_lt a)]
      belt_interior := m.belt_interior
      isTransverse := htr
      orient := m.orient
      normal := m.normal
      spherePoint := m.spherePoint
      beltPoint := m.beltPoint
      arc := γ
      arc' := m.arc' }
  obtain ⟨g, η, m'', hcrit'', hord'', hentry''⟩ := m'.exists_remove hcrit hordζ hone hmiss
  refine ⟨g, η, m'', hcrit'', hord'', Matrix.ext fun a b => ?_⟩
  have hsphere : Φ ∘ m.sphere a.castSucc = m.sphere a.castSucc :=
    funext fun y => hfix _ (Fin.castSucc_lt_last a).ne y
  have key : ∀ (S : HandleSphere (q + 3) → m.level.manifold) (hS : Continuous S)
      (e : S = m.sphere a.castSucc),
      m.entryWith S hS (m.orient a.castSucc)
        ((m.arc a.castSucc).cast rfl (congrArg m.level.incl (congrFun e m.spherePoint)))
        b.castSucc = m.entry a.castSucc b.castSucc := by
    rintro S hS rfl
    rfl
  have h₁ : m'.entry a.castSucc b.castSucc = m.entry a.castSucc b.castSucc := by
    have hγ : γ a.castSucc = (m.arc a.castSucc).cast rfl (congrArg m.level.incl (harc a)) :=
      dite_eq_right (Fin.castSucc_lt_last a).ne
    refine Eq.trans ?_ (key (Φ ∘ m.sphere a.castSucc)
      (Φ.continuous.comp (m.isSmoothEmbedding_sphere _).isEmbedding.continuous) hsphere)
    change m.entryWith (Φ ∘ m.sphere a.castSucc)
      (Φ.continuous.comp (m.isSmoothEmbedding_sphere _).isEmbedding.continuous)
      (m.orient a.castSucc) (γ a.castSucc) b.castSucc = _
    rw [hγ]
  exact (hentry'' a b).trans h₁

theorem IsRealised.cancel_all [ConnectedSpace c.total] [PathConnectedSpace V] [Nonempty V']
    (hlr : LevelGroup.Reflects
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v)) (hq : q ≠ 0) (r : ℕ) :
    ∀ n, IsRealised c q s x (Matrix.of fun (i : Fin (r + n)) (j : Fin n) =>
        if i = Fin.natAdd r j then (1 : MonoidAlgebra ℤ (FundamentalGroup c.total x)) else 0) →
      IsRealised c q s x (0 : Matrix (Fin r) (Fin 0) (MonoidAlgebra ℤ (FundamentalGroup c.total x)))
  | 0, h => by
    convert h
    exact Matrix.ext fun _ j => j.elim0
  | n + 1, h => by
    refine IsRealised.cancel_all hlr hls hq r n ?_
    have e : Fin.last (r + n) = Fin.natAdd r (Fin.last n) := Fin.ext rfl
    have h' := IsRealised.cancel (n := r + n) (l := n) hlr hls hq (fun b => by
      change (if Fin.last (r + n) = Fin.natAdd r b then _ else _) = _
      rw [e]
      exact if_congr ((Fin.natAdd_injective _ _).eq_iff.trans eq_comm) rfl rfl) h
    convert h' using 1
    refine Matrix.ext fun i j => ?_
    change _ = if i.castSucc = Fin.natAdd r j.castSucc then _ else _
    exact if_congr (by rw [Fin.natAdd_castSucc, Fin.castSucc_inj]) rfl rfl

theorem reindex_fromBlocks_one_succ {R : Type*} [Zero R] [One R] {n l m : ℕ}
    (X : Matrix (Fin n) (Fin l) R) :
    reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks X 0 0 (1 : Matrix (Fin m) (Fin m) R))) 0 0 (1 : Matrix (Fin 1) (Fin 1) R)) =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks X 0 0 (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) := by
  have hl : ∀ N : ℕ, finSumFinEquiv.symm (Fin.last N) = (Sum.inr 0 : Fin N ⊕ Fin 1) := fun N =>
    finSumFinEquiv.symm_apply_eq.2 (Fin.ext (by simp))
  have hc : ∀ {N : ℕ} (i : Fin N),
      finSumFinEquiv.symm i.castSucc = (Sum.inl i : Fin N ⊕ Fin 1) := fun i =>
    finSumFinEquiv.symm_apply_eq.2 rfl
  have h₁ : ∀ {N : ℕ} (i : Fin N), (finSumFinEquiv : Fin N ⊕ Fin (m + 1) ≃ Fin (N + (m + 1))).symm
      (Fin.castAdd m i).castSucc = Sum.inl i := fun i =>
    finSumFinEquiv.symm_apply_eq.2 rfl
  have h₂ : ∀ {N : ℕ} (i : Fin m), (finSumFinEquiv : Fin N ⊕ Fin (m + 1) ≃ Fin (N + (m + 1))).symm
      (Fin.natAdd N i).castSucc = Sum.inr i.castSucc := fun i =>
    finSumFinEquiv.symm_apply_eq.2 rfl
  have h₃ : ∀ N : ℕ, (finSumFinEquiv : Fin N ⊕ Fin (m + 1) ≃ Fin (N + (m + 1))).symm
      (Fin.last (N + m)) = Sum.inr (Fin.last m) := fun N =>
    finSumFinEquiv.symm_apply_eq.2 rfl
  have h₄ : ∀ {N : ℕ} (i : Fin N),
      finSumFinEquiv.symm (Fin.castAdd m i) = (Sum.inl i : Fin N ⊕ Fin m) := fun i =>
    finSumFinEquiv.symm_apply_eq.2 rfl
  have h₅ : ∀ {N : ℕ} (i : Fin m),
      finSumFinEquiv.symm (Fin.natAdd N i) = (Sum.inr i : Fin N ⊕ Fin m) := fun i =>
    finSumFinEquiv.symm_apply_eq.2 rfl
  refine Matrix.ext fun (i : Fin (n + m + 1)) (j : Fin (l + m + 1)) => ?_
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [reindex_apply, hl, h₃]
    | cast j =>
      induction j using Fin.addCases with
      | left j => simp [reindex_apply, hl, hc, h₁, h₃]
      | right j =>
        simp [-Fin.castSucc_natAdd, reindex_apply, hl, hc, h₂, h₃, one_apply, (Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.lastCases with
      | last => simp [reindex_apply, hl, hc, h₁, h₃]
      | cast j =>
        induction j using Fin.addCases with
        | left j => simp [reindex_apply, hc, h₁, h₄]
        | right j =>
          simp [-Fin.castSucc_natAdd, reindex_apply, hc, h₁, h₂, h₄, h₅]
    | right i =>
      induction j using Fin.lastCases with
      | last =>
        simp [-Fin.castSucc_natAdd, reindex_apply, hl, hc, h₂, h₃, one_apply, (Fin.castSucc_lt_last i).ne]
      | cast j =>
        induction j using Fin.addCases with
        | left j =>
          simp [-Fin.castSucc_natAdd, reindex_apply, hc, h₁, h₂, h₄, h₅]
        | right j =>
          simp [-Fin.castSucc_natAdd, reindex_apply, hc, h₂, h₅, one_apply]

theorem reindex_fromBlocks_one_zero {R : Type*} [Zero R] [One R] {n l : ℕ}
    (X : Matrix (Fin n) (Fin l) R) :
    reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks X 0 0 (1 : Matrix (Fin 0) (Fin 0) R)) = X := by
  have h : ∀ {N : ℕ} (i : Fin (N + 0)),
      finSumFinEquiv.symm i = (Sum.inl i : Fin N ⊕ Fin 0) := fun i =>
    finSumFinEquiv.symm_apply_eq.2 rfl
  refine Matrix.ext fun (i : Fin (n + 0)) (j : Fin (l + 0)) => ?_
  simp [reindex_apply, h]

theorem IsRealised.stabilize_many
    {X : Matrix (Fin n) (Fin l) (MonoidAlgebra ℤ (FundamentalGroup c.total x))}
    (h : IsRealised c q s x X) : ∀ m : ℕ, IsRealised c q s x
      (reindex finSumFinEquiv finSumFinEquiv (fromBlocks X 0 0 (1 : Matrix (Fin m) (Fin m) _)))
  | 0 => by
    rw [reindex_fromBlocks_one_zero]
    exact h
  | m + 1 => by
    rw [← reindex_fromBlocks_one_succ]
    exact (h.stabilize_many m).stabilize

theorem IsRealised.destabilize_many [ConnectedSpace c.total] [PathConnectedSpace V] [Nonempty V']
    (hlr : LevelGroup.Reflects
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v)) (hq : q ≠ 0)
    {X : Matrix (Fin n) (Fin l) (MonoidAlgebra ℤ (FundamentalGroup c.total x))} :
    ∀ m : ℕ, IsRealised c q s x
      (reindex finSumFinEquiv finSumFinEquiv (fromBlocks X 0 0 (1 : Matrix (Fin m) (Fin m) _))) →
      IsRealised c q s x X
  | 0, h => by rwa [reindex_fromBlocks_one_zero] at h
  | m + 1, h => by
    rw [← reindex_fromBlocks_one_succ] at h
    refine IsRealised.destabilize_many hlr hls hq m ?_
    set Y := reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks X 0 0 (1 : Matrix (Fin m) (Fin m)
        (MonoidAlgebra ℤ (FundamentalGroup c.total x)))) with hY
    have hl : ∀ N : ℕ, finSumFinEquiv.symm (Fin.last N) = (Sum.inr 0 : Fin N ⊕ Fin 1) := fun N =>
      finSumFinEquiv.symm_apply_eq.2 (Fin.ext (by simp))
    have hc : ∀ {N : ℕ} (i : Fin N),
        finSumFinEquiv.symm i.castSucc = (Sum.inl i : Fin N ⊕ Fin 1) := fun i =>
      finSumFinEquiv.symm_apply_eq.2 rfl
    have h' := IsRealised.cancel hlr hls hq (fun b => by
      induction b using Fin.lastCases with
      | last => simp [reindex_apply, hl]
      | cast b => simp [reindex_apply, hl, hc, (Fin.castSucc_lt_last b).ne]) h
    convert h' using 1
    exact Matrix.ext fun i j => by simp [reindex_apply, hc]

end Novikov.SmoothCobordism.Slide
