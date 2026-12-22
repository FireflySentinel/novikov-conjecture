module

public import Novikov.SmoothCobordism.HandleSlide.Birth
public import Novikov.SmoothCobordism.HandleSlide.Point
public import Novikov.SmoothCobordism.Slide.Presentation
public import Novikov.SmoothCobordism.Slide.Orientation
public import Novikov.SmoothCobordism.Level.Sphere
public import Novikov.SmoothCobordism.Flow
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Slide Whitney Level

universe u

attribute [local instance] continuousSMul_model

theorem crossingElement_cast {V M N : Type*} [TopologicalSpace V] [TopologicalSpace M]
    [TopologicalSpace N] [PathConnectedSpace M] [PathConnectedSpace N] {i i' : M → V}
    {j j' : N → V} (h : i' = i) (h' : j' = j) (hi : Continuous i) (hj : Continuous j)
    (hi' : Continuous i') (hj' : Continuous j') {v₀ : V} {m₀ : M} {n₀ : N}
    (δ : Path v₀ (i m₀)) (δ' : Path (j n₀) v₀) (x : M) (y : N) (hxy : i x = j y)
    (hxy' : i' x = j' y) :
    crossingElement hi' hj' (δ.cast rfl (congrFun h m₀)) (δ'.cast (congrFun h' n₀) rfl) x y hxy' =
      crossingElement hi hj δ δ' x y hxy := by
  subst h h'
  rfl

theorem crossingElement_trans_left {V M N : Type*} [TopologicalSpace V] [TopologicalSpace M]
    [TopologicalSpace N] [PathConnectedSpace M] [PathConnectedSpace N] {i : M → V} {j : N → V}
    (hi : Continuous i) (hj : Continuous j) {v₀ : V} {m₀ : M} {n₀ : N} (ℓ : Path v₀ v₀)
    (δ : Path v₀ (i m₀)) (δ' : Path (j n₀) v₀) (x : M) (y : N) (h : i x = j y) :
    crossingElement hi hj (ℓ.trans δ) δ' x y h =
      crossingElement hi hj δ δ' x y h *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) := by
  unfold crossingElement
  rw [Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.trans_assoc ℓ δ _)]
  rfl

theorem exists_stabilize {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s n l : ℕ}
    {x : c.total} {f : c.MorseFunction} {ξ : f.GradientLikeField} (m : Marking ξ q s n l x)
    (hcrit : f.criticalPoints = range m.low ∪ range m.high) (hord : ξ.IsOrdered) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField) (m' : Marking η q s (n + 1) (l + 1) x),
      g.criticalPoints = range m'.low ∪ range m'.high ∧ η.IsOrdered ∧
        Matrix.of m'.entry = reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks (Matrix.of m.entry) 0 0 (1 : Matrix (Fin 1) (Fin 1) _)) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by have := m.dim_eq; omega⟩
  have hdim := m.dim_eq
  set a := m.value with ha_def
  have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨m.value_pos, m.value_lt_one⟩
  have hreg : ∀ r ∈ f.criticalPoints, f r ≠ a := by
    intro r hr
    rw [hcrit] at hr
    rcases hr with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact (m.apply_low_lt j).ne
    · exact (m.lt_apply_high i).ne'
  set L := m.level with hL
  obtain ⟨x₀, hx₀a, hx₀i, hxx₀, hx₀s, hx₀b⟩ := exists_basepoint m hcrit
  set Z : Set c.total := (⋃ i, range (L.incl ∘ m.sphere i)) ∪
    ⋃ j, range (L.incl ∘ m.belt j) with hZdef
  have hZ : IsClosed Z := by
    refine IsClosed.union (isClosed_iUnion_of_finite fun i => ?_)
      (isClosed_iUnion_of_finite fun j => ?_)
    · have : CompactSpace (HandleSphere (q + 3)) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
      exact (isCompact_range (m.continuous_incl_sphere i)).isClosed
    · have : CompactSpace (HandleSphere (s + 4)) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
      exact (isCompact_range (m.continuous_incl_belt j)).isClosed
  have hx₀Z : x₀ ∉ Z := by
    rintro (h | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hx₀s i hi
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hx₀b j hj
  have hhand : ∀ z, f z = a → ∀ r ∈ f.criticalPoints,
      z ∈ ξ.leftHandSet r ∨ z ∈ ξ.rightHandSet r → z ∈ Z := by
    intro z hzv r hr h
    obtain ⟨y, hy⟩ : z ∈ range L.incl := by
      rw [L.range_eq]
      exact hzv
    have hr' := hr
    rw [hcrit] at hr'
    rcases h with h | h
    · have hle : a ≤ f r := by
        obtain ⟨γ, h0, hγ, hlim⟩ := id h
        have h₁ := ξ.apply_le_of_mem_leftHandSet hγ hlim le_rfl
        change f.toFun (γ 0) ≤ f.toFun r at h₁
        rw [h0] at h₁
        exact hzv ▸ h₁
      rcases hr' with ⟨j, rfl⟩ | ⟨i, rfl⟩
      · exact absurd hle (m.apply_low_lt j).not_ge
      refine Or.inl (mem_iUnion.2 ⟨i, ?_⟩)
      have h₁ : y ∈ range (m.sphere i) := by
        rw [m.range_sphere, mem_preimage, hy]
        exact h
      obtain ⟨w, hw⟩ := h₁
      exact ⟨w, by rw [Function.comp_apply, hw, hy]⟩
    · have hle : f r ≤ a := by
        obtain ⟨γ, h0, hγ, hlim⟩ := id h
        have h₁ := ξ.le_apply_of_mem_rightHandSet hγ hlim le_rfl
        change f.toFun r ≤ f.toFun (γ 0) at h₁
        rw [h0] at h₁
        exact hzv ▸ h₁
      rcases hr' with ⟨j, rfl⟩ | ⟨i, rfl⟩
      swap
      · exact absurd hle (m.lt_apply_high i).not_ge
      refine Or.inr (mem_iUnion.2 ⟨j, ?_⟩)
      have h₁ : y ∈ range (m.belt j) := by
        rw [m.range_belt, mem_preimage, hy]
        exact h
      obtain ⟨w, hw⟩ := h₁
      exact ⟨w, by rw [Function.comp_apply, hw, hy]⟩
  obtain ⟨g, η, P, Q, C, hC, -, -, -, heq, -, hgc, hPf, hQf, hQa, haP, hidx, hold, hηo,
      s₁, s₂, w₀, z₀, hr₁, hr₂, hj₁, hj₂, hinter₀, hlev⟩ :=
    exists_birth (p := q + 2) (m := s + 3) (by omega : 1 ≤ d + 1) (by omega) f ξ ha hreg x₀ hx₀a
      hx₀i Z hZ hx₀Z hhand
  have hlowcrit : ∀ j, m.low j ∈ f.criticalPoints := fun j => by
    rw [hcrit]
    exact Or.inl (mem_range_self j)
  have hhighcrit : ∀ i, m.high i ∈ f.criticalPoints := fun i => by
    rw [hcrit]
    exact Or.inr (mem_range_self i)
  have hvlow : ∀ j, g (m.low j) = f (m.low j) := fun j => heq (hold _ (hlowcrit j)).1
  have hvhigh : ∀ i, g (m.high i) = f (m.high i) := fun i => heq (hold _ (hhighcrit i)).1
  have hgreg : ∀ r ∈ g.criticalPoints, g r ≠ a := by
    intro r hr
    rw [hgc] at hr
    rcases hr with hr | rfl | rfl
    · rw [heq (hold r hr).1]
      exact hreg r hr
    · exact haP.ne'
    · exact hQa.ne
  obtain ⟨L'⟩ := exists_level g (by omega : 1 ≤ d + 1) ha.1 ha.2 hgreg
  set I := cobordismModel (d + 1 + 1) with hI
  set J := manifoldModel (d + 1 + 1) with hJ
  have hic' : Continuous L'.incl := L'.isSmoothEmbedding.isEmbedding.continuous
  have hinj : Injective L.incl := L.isSmoothEmbedding.isEmbedding.injective
  have hinj' : Injective L'.incl := L'.isSmoothEmbedding.isEmbedding.injective
  have hLv' : ∀ y, g (L'.incl y) = a := fun y => by
    have h : L'.incl y ∈ range L'.incl := mem_range_self y
    rwa [L'.range_eq] at h
  have : Nonempty L'.manifold := by
    have h : s₁ w₀ ∈ range L'.incl := by
      rw [L'.range_eq]
      exact (hr₁.subset (mem_range_self w₀)).1
    obtain ⟨y, -⟩ := h
    exact ⟨y⟩
  have : Nonempty L.manifold := by
    have h : x₀ ∈ range L.incl := by
      rw [L.range_eq]
      exact hx₀a
    obtain ⟨y, -⟩ := h
    exact ⟨y⟩
  obtain ⟨S₁, S₂, hS₁s₁, hS₂s₂, hS₁e', hS₂e', hS₁int, hS₂int, htrans⟩ := hlev L'
  have hS₁e := hS₁e' (by omega)
  have hS₂e := hS₂e' (by omega)
  have hS₁i : ∀ w, L'.incl (S₁ w) = s₁ w := fun w => congrFun hS₁s₁ w
  have hS₂i : ∀ w, L'.incl (S₂ w) = s₂ w := fun w => congrFun hS₂s₂ w
  have hinter : ∀ w z, S₁ w = S₂ z ↔ w = w₀ ∧ z = z₀ := by
    intro w z
    rw [← hinter₀ w z, ← hinj'.eq_iff, hS₁i, hS₂i]
  obtain ⟨τ, hτs, hτi⟩ := exists_levelDiffeomorph hC heq L L'
  have hsph : ∀ i w, m.sphere i w ∈ τ.source := by
    intro i w
    rw [hτs]
    have h : m.sphere i w ∈ range (m.sphere i) := mem_range_self w
    rw [m.range_sphere] at h
    exact Set.disjoint_left.1 (hold _ (hhighcrit i)).2.2.2.1 h
  have hblt : ∀ j w, m.belt j w ∈ τ.source := by
    intro j w
    rw [hτs]
    have h : m.belt j w ∈ range (m.belt j) := mem_range_self w
    rw [m.range_belt] at h
    exact Set.disjoint_left.1 (hold _ (hlowcrit j)).2.2.2.2 h
  have hbc : ∀ j, Continuous (m.belt j) := fun j =>
    (m.isSmoothEmbedding_belt j).isEmbedding.continuous
  have hbi : ∀ j w, J.IsInteriorPoint (m.belt j w) := fun j w =>
    m.belt_interior j (mem_range_self w)
  have hτS : ∀ i, L'.incl ∘ (τ ∘ m.sphere i) = L.incl ∘ m.sphere i := fun i =>
    funext fun w => hτi _ (hsph i w)
  have hτB : ∀ j, L'.incl ∘ (τ ∘ m.belt j) = L.incl ∘ m.belt j := fun j =>
    funext fun w => hτi _ (hblt j w)
  have hτint : ∀ y ∈ τ.source, J.IsInteriorPoint y → J.IsInteriorPoint (τ y) := fun y hy h =>
    ((τ.isLocalDiffeomorphAt _ _ _ hy).isInteriorPoint_iff (by simp)).mp h
  have hj₃ : Joined x (L'.incl (S₁ m.spherePoint)) := by
    rw [hS₁i]
    exact hxx₀.trans (hj₁ _).2
  have hj₄ : Joined x (L'.incl (S₂ m.beltPoint)) := by
    rw [hS₂i]
    exact hxx₀.trans (hj₂ _).2
  set γ₁ : Path x (L'.incl (S₁ m.spherePoint)) := hj₃.somePath with hγ₁
  set γ₂ : Path (L'.incl (S₂ m.beltPoint)) x := hj₄.somePath.symm with hγ₂
  obtain ⟨o₀⟩ := nonempty_manifoldOrientation_sphere q
  obtain ⟨ν⟩ := nonempty_normalOrientation_sphere (n := d + 1 + 1) (s := s) hS₂e hS₂int
  set σ := intersectionSign m.model o₀ ν S₁ w₀ z₀ with hσ
  have hσu : σ = 1 ∨ σ = -1 := by
    have hwz : S₁ w₀ = S₂ z₀ := (hinter _ _).2 ⟨rfl, rfl⟩
    exact intersectionSign_eq_one_or m.model o₀ ν (htrans w₀ z₀ hwz)
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, (ε : ℤ) = σ := by
    rcases hσu with h | h
    · exact ⟨1, h.symm⟩
    · exact ⟨-1, h.symm⟩
  set o : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)) :=
    { sign := fun y => ε * o₀.sign y
      compatible := fun y => (o₀.compatible y).mono fun t ht => by
        rw [Units.val_mul, Units.val_mul, ht, mul_assoc] } with ho
  have hosign : intersectionSign m.model o ν S₁ w₀ z₀ = 1 := by
    have h : intersectionSign m.model o ν S₁ w₀ z₀ = (ε : ℤ) * σ := by
      rw [hσ]
      unfold intersectionSign
      change ((ε * o₀.sign w₀ : ℤˣ) : ℤ) * _ * _ = _
      rw [Units.val_mul]
      ring
    rw [h, ← hε, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hc₁ : Continuous (L'.incl ∘ S₁) := hic'.comp hS₁e.isEmbedding.continuous
  have hc₂ : Continuous (L'.incl ∘ S₂) := hic'.comp hS₂e.isEmbedding.continuous
  have hwz : (L'.incl ∘ S₁) w₀ = (L'.incl ∘ S₂) z₀ :=
    congrArg L'.incl ((hinter _ _).2 ⟨rfl, rfl⟩)
  set κ := crossingElement hc₁ hc₂ γ₁ γ₂ w₀ z₀ hwz with hκ
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Path x x,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) = κ⁻¹ := by
    obtain ⟨ℓ, hℓ⟩ := Path.Homotopic.Quotient.mk_surjective
      (FundamentalGroup.toPath (κ⁻¹ : FundamentalGroup c.total x))
    exact ⟨ℓ, congrArg FundamentalGroup.fromPath hℓ⟩
  have hnew : crossingElement hc₁ hc₂ (ℓ.trans γ₁) γ₂ w₀ z₀ hwz = 1 := by
    rw [crossingElement_trans_left, ← hκ, hℓ, mul_inv_cancel]
  set arc₁ : Path x (L'.incl (S₁ m.spherePoint)) := ℓ.trans γ₁ with harc₁
  let Hi : Fin (n + 1) → Σ T : HandleSphere (q + 3) → L'.manifold,
      ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)) ×
        Path x (L'.incl (T m.spherePoint)) :=
    Fin.snoc (α := fun _ => Σ T : HandleSphere (q + 3) → L'.manifold,
        ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)) ×
          Path x (L'.incl (T m.spherePoint)))
      (fun i => ⟨τ ∘ m.sphere i, m.orient i,
        (m.arc i).cast rfl (congrFun (hτS i) m.spherePoint)⟩)
      ⟨S₁, o, arc₁⟩
  let Lo : Fin (l + 1) → Σ T : HandleSphere (s + 4) → L'.manifold,
      NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) J T ×
        Path (L'.incl (T m.beltPoint)) x :=
    Fin.snoc (α := fun _ => Σ T : HandleSphere (s + 4) → L'.manifold,
        NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) J T ×
          Path (L'.incl (T m.beltPoint)) x)
      (fun j => ⟨τ ∘ m.belt j, pushNormal τ (hbc j) (hblt j) (hbi j) (m.normal j),
        (m.arc' j).cast (congrFun (hτB j) m.beltPoint) rfl⟩)
      ⟨S₂, ν, γ₂⟩
  have hHic : ∀ i : Fin n, Hi i.castSucc = ⟨τ ∘ m.sphere i, m.orient i,
      (m.arc i).cast rfl (congrFun (hτS i) m.spherePoint)⟩ := fun i => by
    simp only [Hi, Fin.snoc_castSucc]
  have hHil : Hi (Fin.last n) = ⟨S₁, o, arc₁⟩ := by simp only [Hi, Fin.snoc_last]
  have hLoc : ∀ j : Fin l, Lo j.castSucc = ⟨τ ∘ m.belt j,
      pushNormal τ (hbc j) (hblt j) (hbi j) (m.normal j),
      (m.arc' j).cast (congrFun (hτB j) m.beltPoint) rfl⟩ := fun j => by
    simp only [Lo, Fin.snoc_castSucc]
  have hLol : Lo (Fin.last l) = ⟨S₂, ν, γ₂⟩ := by simp only [Lo, Fin.snoc_last]
  set low : Fin (l + 1) → c.total := Fin.snoc (α := fun _ => c.total) m.low Q with hlow
  set high : Fin (n + 1) → c.total := Fin.snoc (α := fun _ => c.total) m.high P with hhigh
  have hlowc : ∀ j : Fin l, low j.castSucc = m.low j := fun j => by
    rw [hlow, Fin.snoc_castSucc]
  have hlowl : low (Fin.last l) = Q := by rw [hlow, Fin.snoc_last]
  have hhighc : ∀ i : Fin n, high i.castSucc = m.high i := fun i => by
    rw [hhigh, Fin.snoc_castSucc]
  have hhighl : high (Fin.last n) = P := by rw [hhigh, Fin.snoc_last]
  have hrlow : range low = η.criticalOfIndex (q + 2) := by
    rw [hlow, Fin.range_snoc, m.range_low]
    refine Set.ext fun r => ?_
    rw [hidx, mem_insert_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr (Or.inr ⟨h, rfl⟩)
      · exact Or.inl h
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact Or.inr h
      · omega
      · exact Or.inl h
  have hrhigh : range high = η.criticalOfIndex (q + 3) := by
    rw [hhigh, Fin.range_snoc, m.range_high]
    refine Set.ext fun r => ?_
    rw [hidx, mem_insert_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr (Or.inl ⟨h, rfl⟩)
      · exact Or.inl h
    · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
      · exact Or.inr h
      · exact Or.inl h
      · omega
  have hsphere : ∀ i, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) J ∞
        (Hi i).1 ∧ range (Hi i).1 = L'.incl ⁻¹' η.leftHandSet (high i) ∧
        range (Hi i).1 ⊆ J.interior L'.manifold := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hHil, hhighl]
      refine ⟨hS₁e, ?_, hS₁int⟩
      have h : L'.incl ⁻¹' η.leftHandSet P = L'.incl ⁻¹' range s₁ := by
        rw [hr₁]
        ext y
        exact ⟨fun hy => ⟨hLv' y, hy⟩, fun hy => hy.2⟩
      rw [h, ← hS₁s₁, range_comp, hinj'.preimage_image]
    · rw [hHic, hhighc]
      have hmem : ∀ w, m.sphere i w ∈ τ.source := hsph i
      refine ⟨isSmoothEmbedding_comp_partialDiffeomorph τ (m.isSmoothEmbedding_sphere i) hmem,
        ?_, ?_⟩
      · change range (τ ∘ m.sphere i) = L'.incl ⁻¹' η.leftHandSet (m.high i)
        rw [(hold _ (hhighcrit i)).2.1]
        refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
        · rintro ⟨w, rfl⟩
          rw [mem_preimage, Function.comp_apply, hτi _ (hmem w)]
          have h : m.sphere i w ∈ range (m.sphere i) := mem_range_self w
          rwa [m.range_sphere] at h
        · have hnc : L'.incl y ∉ C := Set.disjoint_left.1 (hold _ (hhighcrit i)).2.2.2.1 hy
          obtain ⟨z, hz⟩ : L'.incl y ∈ range L.incl := by
            rw [L.range_eq]
            change f (L'.incl y) = a
            exact (heq hnc).symm.trans (hLv' y)
          have h₁ : z ∈ range (m.sphere i) := by
            rw [m.range_sphere, mem_preimage, hz]
            exact hy
          obtain ⟨w, rfl⟩ := h₁
          exact ⟨w, hinj' (by rw [Function.comp_apply, hτi _ (hmem w), hz])⟩
      · rintro _ ⟨w, rfl⟩
        exact hτint _ (hmem w) (m.sphere_interior i (mem_range_self w))
  have hbelt : ∀ j, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) J ∞
        (Lo j).1 ∧ range (Lo j).1 = L'.incl ⁻¹' η.rightHandSet (low j) ∧
        range (Lo j).1 ⊆ J.interior L'.manifold := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [hLol, hlowl]
      refine ⟨hS₂e, ?_, hS₂int⟩
      have h : L'.incl ⁻¹' η.rightHandSet Q = L'.incl ⁻¹' range s₂ := by
        rw [hr₂]
        ext y
        exact ⟨fun hy => ⟨hLv' y, hy⟩, fun hy => hy.2⟩
      rw [h, ← hS₂s₂, range_comp, hinj'.preimage_image]
    · rw [hLoc, hlowc]
      have hmem : ∀ w, m.belt j w ∈ τ.source := hblt j
      refine ⟨isSmoothEmbedding_comp_partialDiffeomorph τ (m.isSmoothEmbedding_belt j) hmem,
        ?_, ?_⟩
      · change range (τ ∘ m.belt j) = L'.incl ⁻¹' η.rightHandSet (m.low j)
        rw [(hold _ (hlowcrit j)).2.2.1]
        refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
        · rintro ⟨w, rfl⟩
          rw [mem_preimage, Function.comp_apply, hτi _ (hmem w)]
          have h : m.belt j w ∈ range (m.belt j) := mem_range_self w
          rwa [m.range_belt] at h
        · have hnc : L'.incl y ∉ C := Set.disjoint_left.1 (hold _ (hlowcrit j)).2.2.2.2 hy
          obtain ⟨z, hz⟩ : L'.incl y ∈ range L.incl := by
            rw [L.range_eq]
            change f (L'.incl y) = a
            exact (heq hnc).symm.trans (hLv' y)
          have h₁ : z ∈ range (m.belt j) := by
            rw [m.range_belt, mem_preimage, hz]
            exact hy
          obtain ⟨w, rfl⟩ := h₁
          exact ⟨w, hinj' (by rw [Function.comp_apply, hτi _ (hmem w), hz])⟩
      · rintro _ ⟨w, rfl⟩
        exact hτint _ (hmem w) (m.belt_interior j (mem_range_self w))
  have hdisj₁ : ∀ i w z, τ (m.sphere i w) ≠ S₂ z := by
    intro i w z h
    have h₁ := congrArg L'.incl h
    rw [hτi _ (hsph i w), hS₂i] at h₁
    have h₂ := hsph i w
    rw [hτs] at h₂
    exact h₂ (h₁ ▸ (hj₂ z).1)
  have hdisj₂ : ∀ j w z, S₁ w ≠ τ (m.belt j z) := by
    intro j w z h
    have h₁ := congrArg L'.incl h
    rw [hτi _ (hblt j z), hS₁i] at h₁
    have h₂ := hblt j z
    rw [hτs] at h₂
    exact h₂ (h₁ ▸ (hj₁ w).1)
  have hsd : ∀ i w, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) J (m.sphere i) w :=
    fun i w => ((m.isSmoothEmbedding_sphere i).isImmersion.contMDiff w).mdifferentiableAt
      (by simp)
  have hbd : ∀ j z, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) J (m.belt j) z :=
    fun j z => ((m.isSmoothEmbedding_belt j).isImmersion.contMDiff z).mdifferentiableAt
      (by simp)
  have htr : ∀ i j, IsTransverse (EuclideanSpace ℝ (Fin (q + 2)))
      (EuclideanSpace ℝ (Fin (s + 3))) J (Hi i).1 (Lo j).1 := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [hHil, hLol]
        exact htrans
      · rw [hHil, hLoc]
        exact fun w z h => absurd h (hdisj₂ j w z)
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [hHic, hLol]
        exact fun w z h => absurd h (hdisj₁ i w z)
      · rw [hHic, hLoc]
        exact isTransverse_comp τ (hsph i) (hblt j) (hsd i) (hbd j) (m.isTransverse i j)
  let m' : Marking η q s (n + 1) (l + 1) x :=
    { dim_eq := m.dim_eq
      value := a
      value_pos := m.value_pos
      value_lt_one := m.value_lt_one
      level := L'
      low := low
      low_injective := by
        rw [hlow]
        refine Fin.snoc_injective_iff.2 ⟨m.low_injective, ?_⟩
        rintro ⟨j, hj⟩
        exact hQf (hj ▸ hlowcrit j)
      range_low := hrlow
      high := high
      high_injective := by
        rw [hhigh]
        refine Fin.snoc_injective_iff.2 ⟨m.high_injective, ?_⟩
        rintro ⟨i, hi⟩
        exact hPf (hi ▸ hhighcrit i)
      range_high := hrhigh
      apply_low_lt := fun j => by
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [hlowl]
          exact hQa
        · rw [hlowc, hvlow]
          exact m.apply_low_lt j
      lt_apply_high := fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [hhighl]
          exact haP
        · rw [hhighc, hvhigh]
          exact m.lt_apply_high i
      model := m.model
      sphere := fun i => (Hi i).1
      isSmoothEmbedding_sphere := fun i => (hsphere i).1
      range_sphere := fun i => (hsphere i).2.1
      sphere_interior := fun i => (hsphere i).2.2
      belt := fun j => (Lo j).1
      isSmoothEmbedding_belt := fun j => (hbelt j).1
      range_belt := fun j => (hbelt j).2.1
      belt_interior := fun j => (hbelt j).2.2
      isTransverse := htr
      orient := fun i => (Hi i).2.1
      normal := fun j => (Lo j).2.1
      spherePoint := m.spherePoint
      beltPoint := m.beltPoint
      arc := fun i => (Hi i).2.2
      arc' := fun j => (Lo j).2.2 }
  refine ⟨g, η, m', ?_, hηo hord, ?_⟩
  · change g.criticalPoints = range low ∪ range high
    rw [hgc, hcrit, hlow, hhigh, Fin.range_snoc, Fin.range_snoc]
    ext r
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  have hentry : ∀ (i : Fin (n + 1)) (j : Fin (l + 1))
      (T : HandleSphere (q + 3) → L'.manifold) (U : HandleSphere (s + 4) → L'.manifold)
      (oT : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)))
      (oU : NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) J U)
      (αT : Path x (L'.incl (T m.spherePoint))) (αU : Path (L'.incl (U m.beltPoint)) x),
      Hi i = ⟨T, oT, αT⟩ → Lo j = ⟨U, oU, αU⟩ →
      ∀ (hT : Continuous (L'.incl ∘ T)) (hU : Continuous (L'.incl ∘ U)),
      m'.entry i j = ∑ᶠ pt : HandleSphere (q + 3) × HandleSphere (s + 4),
        ∑ᶠ h : T pt.1 = U pt.2,
          MonoidAlgebra.single (crossingElement (i := L'.incl ∘ T) (j := L'.incl ∘ U) hT hU αT αU
              pt.1 pt.2 (congrArg L'.incl h))⁻¹
            (intersectionSign m.model oT oU T pt.1 pt.2) := by
    intro i j T U oT oU αT αU hi hj hT hU
    have key : ∀ (Y : Σ T : HandleSphere (q + 3) → L'.manifold,
          ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)) ×
            Path x (L'.incl (T m.spherePoint)))
        (Z : Σ T : HandleSphere (s + 4) → L'.manifold,
          NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) J T ×
            Path (L'.incl (T m.beltPoint)) x), Hi i = Y → Lo j = Z →
        ∀ (hY : Continuous (L'.incl ∘ Y.1)) (hZ : Continuous (L'.incl ∘ Z.1)),
        m'.entry i j = ∑ᶠ pt : HandleSphere (q + 3) × HandleSphere (s + 4),
          ∑ᶠ h : Y.1 pt.1 = Z.1 pt.2,
            MonoidAlgebra.single (crossingElement (i := L'.incl ∘ Y.1) (j := L'.incl ∘ Z.1) hY hZ
                Y.2.2 Z.2.2 pt.1 pt.2 (congrArg L'.incl h))⁻¹
              (intersectionSign m.model Y.2.1 Z.2.1 Y.1 pt.1 pt.2) := by
      intro Y Z hY' hZ' hY hZ
      subst hY' hZ'
      rfl
    exact key ⟨T, oT, αT⟩ ⟨U, oU, αU⟩ hi hj hT hU
  have hzero : ∀ (F : HandleSphere (q + 3) × HandleSphere (s + 4) → Prop)
      (val : ∀ pt, F pt → MonoidAlgebra ℤ (FundamentalGroup c.total x)), (∀ pt, ¬F pt) →
      ∑ᶠ pt, ∑ᶠ h : F pt, val pt h = 0 := by
    intro F val hF
    refine finsum_eq_zero_of_forall_eq_zero fun pt => ?_
    have : IsEmpty (F pt) := ⟨hF pt⟩
    exact finsum_of_isEmpty _
  have hoo : ∀ (i : Fin n) (j : Fin l), m'.entry i.castSucc j.castSucc = m.entry i j := by
    intro i j
    have hT : Continuous (L'.incl ∘ (τ ∘ m.sphere i)) := hτS i ▸ m.continuous_incl_sphere i
    have hU : Continuous (L'.incl ∘ (τ ∘ m.belt j)) := hτB j ▸ m.continuous_incl_belt j
    rw [hentry _ _ _ _ _ _ _ _ (hHic i) (hLoc j) hT hU]
    unfold Marking.entry
    refine finsum_congr fun pt => ?_
    have hiff : τ (m.sphere i pt.1) = τ (m.belt j pt.2) ↔ m.sphere i pt.1 = m.belt j pt.2 :=
      ⟨fun h => (openPartialHomeomorph τ).injOn (hsph i pt.1) (hblt j pt.2) h, congrArg τ⟩
    refine finsum_congr_Prop (propext hiff) fun h => ?_
    have h' : (τ ∘ m.sphere i) pt.1 = (τ ∘ m.belt j) pt.2 := hiff.2 h
    refine congrArg₂ MonoidAlgebra.single (congrArg (·⁻¹) ?_) ?_
    · exact crossingElement_cast (hτS i) (hτB j) (m.continuous_incl_sphere i)
        (m.continuous_incl_belt j) hT hU (m.arc i) (m.arc' j) pt.1 pt.2
        (congrArg L.incl h) (congrArg L'.incl h')
    · exact intersectionSign_comp τ h (hsph i pt.1) (hsd i pt.1) (hbd j pt.2) (hbc j) (hblt j)
        (hbi j) m.model (m.orient i) (m.normal j)
  have hon : ∀ i : Fin n, m'.entry i.castSucc (Fin.last l) = 0 := by
    intro i
    have hT : Continuous (L'.incl ∘ (τ ∘ m.sphere i)) := hτS i ▸ m.continuous_incl_sphere i
    rw [hentry _ _ _ _ _ _ _ _ (hHic i) hLol hT hc₂]
    exact hzero _ _ fun pt => hdisj₁ i pt.1 pt.2
  have hno : ∀ j : Fin l, m'.entry (Fin.last n) j.castSucc = 0 := by
    intro j
    have hU : Continuous (L'.incl ∘ (τ ∘ m.belt j)) := hτB j ▸ m.continuous_incl_belt j
    rw [hentry _ _ _ _ _ _ _ _ hHil (hLoc j) hc₁ hU]
    exact hzero _ _ fun pt => hdisj₂ j pt.1 pt.2
  have hnn : m'.entry (Fin.last n) (Fin.last l) = 1 := by
    rw [hentry _ _ _ _ _ _ _ _ hHil hLol hc₁ hc₂]
    rw [finsum_eq_single _ (w₀, z₀)]
    · have h : S₁ w₀ = S₂ z₀ := (hinter _ _).2 ⟨rfl, rfl⟩
      have : Nonempty (S₁ w₀ = S₂ z₀) := ⟨h⟩
      rw [finsum_eq_single _ h fun h' hne => absurd rfl hne]
      change MonoidAlgebra.single (crossingElement hc₁ hc₂ arc₁ γ₂ w₀ z₀ hwz)⁻¹
        (intersectionSign m.model o ν S₁ w₀ z₀) = 1
      rw [harc₁, hnew, inv_one, hosign, MonoidAlgebra.one_def]
    · intro pt hpt
      have : IsEmpty (S₁ pt.1 = S₂ pt.2) := ⟨fun h => by
        obtain ⟨h₁, h₂⟩ := (hinter _ _).1 h
        exact hpt (Prod.ext h₁ h₂)⟩
      exact finsum_of_isEmpty _
  refine Matrix.ext fun i j => ?_
  change m'.entry i j = _
  rw [reindex_apply, submatrix_apply]
  have hc : ∀ {n : ℕ} (i : Fin n), finSumFinEquiv.symm i.castSucc = (Sum.inl i : Fin n ⊕ Fin 1) := by
    intro n i
    rw [Equiv.symm_apply_eq]
    rfl
  have hl : ∀ {n : ℕ}, finSumFinEquiv.symm (Fin.last n) = (Sum.inr 0 : Fin n ⊕ Fin 1) := by
    intro n
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [hnn, hl, fromBlocks_apply₂₂, one_apply_eq]
    · rw [hno, hl, hc, fromBlocks_apply₂₁, Matrix.zero_apply]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [hon, hc, hl, fromBlocks_apply₁₂, Matrix.zero_apply]
    · rw [hoo, hc, hc, fromBlocks_apply₁₁, of_apply]

end Novikov.SmoothCobordism.HandleSlide
