module

public import Novikov.Induced
public import Novikov.Vanishing
public import Novikov.WittEquiv
public import Mathlib.Algebra.Group.Action.Prod

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct

namespace Novikov

variable {G : Type*} [Group G] (H : Subgroup G)
variable {A : Type*} [NonUnitalCStarAlgebra A]
variable {S : Type*} [MulAction G S]

theorem representative_smul_base (q : DiscreteCosets H) :
    representative H q • coset H 1 = q := by
  rw [coset_smul, mul_one, coset_representative]

theorem representative_inv_smul (q : DiscreteCosets H) :
    (representative H q)⁻¹ • q = coset H 1 :=
  (congrArg ((representative H q)⁻¹ • ·) (representative_smul_base H q).symm).trans
    (inv_smul_smul _ _)

def reducedPoint (p : S × DiscreteCosets H) : S :=
  (representative H p.2)⁻¹ • p.1

theorem resolved_match_iff (p q : S × DiscreteCosets H) (g : G) :
    (representative H q.2 * g * (representative H p.2)⁻¹) • p = q ↔
      g • reducedPoint H p = reducedPoint H q ∧ g ∈ H := by
  rw [Prod.ext_iff]
  change (representative H q.2 * g * (representative H p.2)⁻¹) • p.1 = q.1 ∧
    (representative H q.2 * g * (representative H p.2)⁻¹) • p.2 = q.2 ↔ _
  simp only [mul_smul, representative_inv_smul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · exact (inv_smul_eq_iff.mpr h1.symm).symm
    · have he : g • coset H 1 = coset H 1 :=
        smul_left_cancel _ (h2.trans (representative_smul_base H q.2).symm)
      have hm : g ∈ MulAction.stabilizer G ((1 : G) : G ⧸ H) := he
      rwa [MulAction.stabilizer_quotient] at hm
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · exact (inv_smul_eq_iff.mp h1.symm).symm
    · have he : g • coset H 1 = coset H 1 :=
        show g ∈ MulAction.stabilizer G ((1 : G) : G ⧸ H) from
          (MulAction.stabilizer_quotient H).symm ▸ h2
      rw [he, representative_smul_base]

variable (β : IsometricAction ℂ H A)

def ResolvedMatches (p q : S × DiscreteCosets H)
    (b : CrossedProduct (inducedAction H β)) : Prop :=
  (∀ g, g • p ≠ q → b g = 0) ∧ (∀ g c, c ≠ q.2 → b g c = 0)

def ReducedMatches (p q : S × DiscreteCosets H) (a : CrossedProduct β) : Prop :=
  ∀ h : H, h • reducedPoint H p ≠ reducedPoint H q → a h = 0

def resolvedEmbedding (p q : S × DiscreteCosets H) :
    CrossedProduct β →+ CrossedProduct (inducedAction H β) :=
  (translateAddEquiv (inducedAction H β) (representative H q.2)⁻¹
    (representative H p.2)⁻¹).toAddMonoidHom.comp (cornerCrossedMap H β).toAddMonoidHom

omit [MulAction G S] in
theorem resolvedEmbedding_apply (p q : S × DiscreteCosets H) (a : CrossedProduct β) (g : G) :
    resolvedEmbedding H β p q a g = inducedAction H β (representative H q.2)
      (cornerCrossedMap H β a ((representative H q.2)⁻¹ * g * representative H p.2)) := by
  change inducedAction H β ((representative H q.2)⁻¹)⁻¹
    (cornerCrossedMap H β a ((representative H q.2)⁻¹ * g * ((representative H p.2)⁻¹)⁻¹)) = _
  rw [inv_inv, inv_inv]

omit [MulAction G S] in
theorem norm_resolvedEmbedding (p q : S × DiscreteCosets H) (a : CrossedProduct β) :
    ‖resolvedEmbedding H β p q a‖ = ‖a‖ := by
  change ‖translate (inducedAction H β) _ _ (cornerCrossedMap H β a)‖ = ‖a‖
  rw [norm_translate, norm_cornerCrossedMap]

omit [MulAction G S] in
theorem resolvedEmbedding_injective (p q : S × DiscreteCosets H) :
    Function.Injective (resolvedEmbedding H β p q) :=
  (translateAddEquiv _ _ _).injective.comp (cornerCrossedMap_injective H β)

omit [MulAction G S] in
theorem resolvedEmbedding_mul (p q r : S × DiscreteCosets H) (a b : CrossedProduct β) :
    resolvedEmbedding H β p r (a * b) =
      resolvedEmbedding H β q r a * resolvedEmbedding H β p q b := by
  change translate (inducedAction H β) _ _ (cornerCrossedMap H β (a*b)) =
    translate (inducedAction H β) _ _ (cornerCrossedMap H β a) *
      translate (inducedAction H β) _ _ (cornerCrossedMap H β b)
  rw [map_mul]
  exact translate_mul _ _ _ _ _ _

omit [MulAction G S] in
theorem resolvedEmbedding_star [β.PreservesStar] (p q : S × DiscreteCosets H) (a : CrossedProduct β) :
    resolvedEmbedding H β q p (star a) = star (resolvedEmbedding H β p q a) := by
  change translate (inducedAction H β) _ _ (cornerCrossedMap H β (star a)) =
    star (translate (inducedAction H β) _ _ (cornerCrossedMap H β a))
  rw [cornerCrossedMap_star, translate_star]

theorem resolvedEmbedding_matches (p q : S × DiscreteCosets H) {a : CrossedProduct β}
    (ha : ReducedMatches H β p q a) : ResolvedMatches H β p q (resolvedEmbedding H β p q a) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    let g := (representative H q.2)⁻¹ * k * representative H p.2
    have he : representative H q.2 * g * (representative H p.2)⁻¹ = k := by
      dsimp [g]
      group
    rw [resolvedEmbedding_apply]
    change inducedAction H β (representative H q.2) (cornerCrossedMap H β a g) = 0
    by_cases hH : g ∈ H
    · let h : H := ⟨g, hH⟩
      change inducedAction H β (representative H q.2) (cornerCrossedMap H β a (h : G)) = 0
      rw [cornerCrossedMap_apply_in, ha h (by
        intro hmatch
        exact hk (he ▸ (resolved_match_iff H p q g).mpr ⟨hmatch, hH⟩)), map_zero, map_zero]
    · rw [cornerCrossedMap_apply_out H β a hH, map_zero]
  · intro g c hc
    rw [resolvedEmbedding_apply]
    let k := (representative H q.2)⁻¹ * g * representative H p.2
    let s := representative H q.2
    have hbase : s⁻¹ • c ≠ coset H 1 := by
      intro h
      apply hc
      rw [← representative_smul_base H q.2]
      exact (inv_smul_eq_iff.mp h)
    change β (cocycle H s (s⁻¹ • c)) (cornerCrossedMap H β a k (s⁻¹ • c)) = 0
    have hs := (cornerCrossedMap_range H β).mp ⟨a, rfl⟩
    rw [hs.2 k _ hbase, map_zero]

theorem translateResolved_baseCorner (p q : S × DiscreteCosets H)
    {b : CrossedProduct (inducedAction H β)} (hb : ResolvedMatches H β p q b) :
    IsBaseCorner H β
      (translate (inducedAction H β) (representative H q.2) (representative H p.2) b) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rw [CrossedProduct.translate_apply, hb.1 _ (by
      intro hm
      exact hg ((resolved_match_iff H p q g).mp hm).2), map_zero]
  · intro g c hc
    let s := representative H q.2
    let t := representative H p.2
    have h : s • c ≠ q.2 := by
      intro he
      apply hc
      exact smul_left_cancel s (he.trans (representative_smul_base H q.2).symm)
    change β (cocycle H s⁻¹ (s⁻¹⁻¹ • c)) (b (s*g*t⁻¹) (s⁻¹⁻¹ • c)) = 0
    rw [inv_inv, hb.2 _ _ h, map_zero]

theorem resolvedEmbedding_range (p q : S × DiscreteCosets H)
    (b : CrossedProduct (inducedAction H β)) :
    (∃ a, ReducedMatches H β p q a ∧ resolvedEmbedding H β p q a = b) ↔
      ResolvedMatches H β p q b := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact resolvedEmbedding_matches H β p q ha
  · intro hb
    let s := representative H q.2
    let t := representative H p.2
    let b' := translate (inducedAction H β) s t b
    obtain ⟨a, ha⟩ := (cornerCrossedMap_range H β).mpr (translateResolved_baseCorner H β p q hb)
    refine ⟨a, ?_, ?_⟩
    · intro h hh
      have hzero : b (s * (h : G) * t⁻¹) = 0 := hb.1 _ (by
        intro he
        exact hh ((resolved_match_iff H p q h).mp he).1)
      have hc : cornerCrossedMap H β a (h : G) = 0 := by
        rw [ha, CrossedProduct.translate_apply, hzero, map_zero]
      rw [cornerCrossedMap_apply_in] at hc
      have h' := congrArg (fun f : InducedAlgebra H (A := A) => f (coset H 1)) hc
      change singletonCoefficient H (coset H 1) (a h) (coset H 1) = 0 at h'
      simpa using h'
    · change translate (inducedAction H β) s⁻¹ t⁻¹ (cornerCrossedMap H β a) = b
      rw [ha, translate_inv]

omit [MulAction G S] in
theorem resolvedEmbedding_smul (p q : S × DiscreteCosets H)
    (c : ℂ) (a : CrossedProduct β) :
    resolvedEmbedding H β p q (c • a) = c • resolvedEmbedding H β p q a := by
  apply CrossedProduct.ext
  intro g
  rw [resolvedEmbedding_apply, cornerCrossedMap_smul, CrossedProduct.smul_apply, IsometricAction.map_smul,
    CrossedProduct.smul_apply, resolvedEmbedding_apply]

theorem single_resolvedMatches (s t : S) (g : G) (c : DiscreteCosets H) (a : A)
    (ha : g • s ≠ t → a = 0) :
    ResolvedMatches H β (s, g⁻¹ • c) (t, c)
      (CrossedProduct.single g (singletonCoefficient H c a)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro k hk
    by_cases he : k = g
    · subst k
      rw [CrossedProduct.single_apply_self, ha (by
        intro ht
        exact hk (Prod.ext ht (smul_inv_smul g c)))]
      ext q
      change singletonCoefficient H c (0 : A) q = 0
      simp
    · exact CrossedProduct.single_apply_of_ne he _
  · intro k q hq
    by_cases he : k = g
    · subst k
      rw [CrossedProduct.single_apply_self, singletonCoefficient_apply, ite_eq_right hq]
    · rw [CrossedProduct.single_apply_of_ne he]
      rfl

theorem sum_singletonCoefficient_eq (L : Finset (DiscreteCosets H))
    (f : InducedAlgebra H (A := A)) (hf : ∀ c, c ∉ L → f c = 0) :
    ∑ c ∈ L, singletonCoefficient H c (f c) = f := by
  classical
  ext c
  have hEval : (∑ c' ∈ L, singletonCoefficient H c' (f c')) c =
      ∑ c' ∈ L, singletonCoefficient H c' (f c') c := by
    let ev : InducedAlgebra H (A := A) →+ A :=
      { toFun := fun f => f c
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact map_sum ev _ _
  rw [hEval]
  simp only [singletonCoefficient_apply]
  by_cases hc : c ∈ L
  · simp [hc]
  · simp [hc, hf c hc]

theorem sum_single_crossed_eq (K : Finset G) (a : CrossedProduct (inducedAction H β))
    (ha : ∀ g, g ∉ K → a g = 0) :
    ∑ g ∈ K, CrossedProduct.single g (a g) = a := by
  classical
  apply CrossedProduct.ext
  intro k
  change (CrossedProduct.eval k) (∑ g ∈ K, CrossedProduct.single g (a g)) = a k
  rw [map_sum]
  simp only [eval_apply, single_apply]
  by_cases hk : k ∈ K
  · simp [hk]
  · simp [hk, ha k hk]

theorem finite_resolved_arrow_approx (s t : S)
    (a : CrossedProduct (inducedAction H β))
    (ha : ∀ g, g • s ≠ t → a g = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Finset G) (L : Finset (DiscreteCosets H))
      (b : G → DiscreteCosets H → CrossedProduct β),
      ‖a - ∑ g ∈ K, ∑ c ∈ L, resolvedEmbedding H β (s, g⁻¹ • c) (t, c) (b g c)‖ < ε ∧
      ∀ g c, ReducedMatches H β (s, g⁻¹ • c) (t, c) (b g c) := by
  obtain ⟨a', K, L, he, hs, h0⟩ := exists_finite_arrow_coset_approx H β a hε
  have hsingle (g : G) (c : DiscreteCosets H) :
      ResolvedMatches H β (s, g⁻¹ • c) (t, c)
        (CrossedProduct.single g (singletonCoefficient H c (a' g c))) := by
    apply single_resolvedMatches
    intro h
    exact h0 g c (by rw [ha g h]; rfl)
  choose b hb hbe using fun g c =>
    (resolvedEmbedding_range H β (s, g⁻¹ • c) (t, c)
      (CrossedProduct.single g (singletonCoefficient H c (a' g c)))).mpr (hsingle g c)
  refine ⟨K, L, b, ?_, hb⟩
  have hsum : ∑ g ∈ K, ∑ c ∈ L, resolvedEmbedding H β (s, g⁻¹ • c) (t, c) (b g c) = a' := by
    calc
      _ = ∑ g ∈ K, ∑ c ∈ L, CrossedProduct.single g (singletonCoefficient H c (a' g c)) := by
        simp only [hbe]
      _ = ∑ g ∈ K, CrossedProduct.single g (a' g) := by
        apply Finset.sum_congr rfl
        intro g _
        change (∑ c ∈ L, CrossedProduct.singleₗ g (singletonCoefficient H c (a' g c))) = _
        rw [← map_sum, sum_singletonCoefficient_eq H L (a' g) (fun c hc => hs g c (Or.inr hc))]
        rfl
      _ = a' := sum_single_crossed_eq H β K a' (fun g hg => by ext c; exact hs g c (Or.inl hg))
  rwa [hsum]

variable [β.PreservesStar] {ι : Type*} [Fintype ι]

def resolvedMatrixMap (p : ι → S × DiscreteCosets H) :
    matchingAlgebra β (reducedPoint H ∘ p) →⋆ₙₐ[ℂ]
      Matrix ι ι (CrossedProduct (inducedAction H β)) where
  toFun M i j := resolvedEmbedding H β (p j) (p i) (M.val i j)
  map_zero' := by
    apply Matrix.ext
    intro i j
    exact map_zero _
  map_add' M N := by
    apply Matrix.ext
    intro i j
    exact map_add _ _ _
  map_smul' c M := by
    apply Matrix.ext
    intro i j
    exact resolvedEmbedding_smul H β (p j) (p i) c (M.val i j)
  map_mul' M N := by
    apply Matrix.ext
    intro i j
    change resolvedEmbedding H β (p j) (p i) ((M.val * N.val) i j) =
      (Matrix.of (fun i j => resolvedEmbedding H β (p j) (p i) (M.val i j)) *
        Matrix.of (fun i j => resolvedEmbedding H β (p j) (p i) (N.val i j))) i j
    rw [Matrix.mul_apply, map_sum, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    exact resolvedEmbedding_mul H β (p j) (p k) (p i) _ _
  map_star' M := by
    apply Matrix.ext
    intro i j
    exact resolvedEmbedding_star H β (p i) (p j) (M.val j i)

theorem resolvedMatrixMap_injective (p : ι → S × DiscreteCosets H) :
    Function.Injective (resolvedMatrixMap H β p) := by
  intro M N h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact resolvedEmbedding_injective H β (p j) (p i)
    (congrArg (fun R : Matrix ι ι (CrossedProduct (inducedAction H β)) => R i j) h)

def resolvedMatrixAlgebra (p : ι → S × DiscreteCosets H) :
    NonUnitalStarSubalgebra ℂ (Matrix ι ι (CrossedProduct (inducedAction H β))) :=
  (resolvedMatrixMap H β p).range

theorem mem_resolvedMatrixAlgebra (p : ι → S × DiscreteCosets H)
    (M : Matrix ι ι (CrossedProduct (inducedAction H β))) :
    M ∈ resolvedMatrixAlgebra H β p ↔ ∀ i j, ResolvedMatches H β (p j) (p i) (M i j) := by
  constructor
  · rintro ⟨N, rfl⟩ i j
    exact resolvedEmbedding_matches H β (p j) (p i) (N.property i j)
  · intro h
    choose a ha he using fun i j => (resolvedEmbedding_range H β (p j) (p i) (M i j)).mpr (h i j)
    let N : matchingAlgebra β (reducedPoint H ∘ p) :=
      ⟨Matrix.of a, fun i j => ha i j⟩
    refine ⟨N, ?_⟩
    apply Matrix.ext
    intro i j
    exact he i j

def resolvedMatrixEquiv (p : ι → S × DiscreteCosets H) :
    matchingAlgebra β (reducedPoint H ∘ p) ≃⋆+* resolvedMatrixAlgebra H β p :=
  StarRingEquiv.ofBijective (NonUnitalStarRingHom.ofClass (resolvedMatrixMap H β p).rangeRestrict)
    ⟨fun _ _ h => resolvedMatrixMap_injective H β p (congrArg Subtype.val h),
      fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

def resolvedMatrixAlgEquiv (p : ι → S × DiscreteCosets H) :
    matchingAlgebra β (reducedPoint H ∘ p) ≃⋆ₐ[ℂ] resolvedMatrixAlgebra H β p :=
  { resolvedMatrixEquiv H β p with
    map_smul' c a := map_smul (resolvedMatrixMap H β p).rangeRestrict c a }

def resolvedMatrixRationalWittEquiv (p : ι → S × DiscreteCosets H) :
    ReducedRationalWitt (matchingAlgebra β (reducedPoint H ∘ p)) ≃+
      ReducedRationalWitt (resolvedMatrixAlgebra H β p) :=
  reducedRationalWittEquiv (resolvedMatrixAlgEquiv H β p)

end Novikov
