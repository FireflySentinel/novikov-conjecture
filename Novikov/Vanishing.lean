module

public import Novikov.Witt
public import Novikov.CrossedProduct.StarSubgroup

@[expose] public section

noncomputable section

open scoped Pointwise

namespace Novikov

variable {G : Type*} [Group G] {J : Type*}

theorem finite_tupleStabilizer (S : J → Set G) (j : J) (hn : (S j).Nonempty) (hf : (S j).Finite) :
    Finite (MulAction.stabilizer G S) := by
  have hle : (MulAction.stabilizer G S : Set G) ⊆ MulAction.stabilizer G (S j) := by
    intro g hg
    change g ∈ MulAction.stabilizer G S at hg
    change g ∈ MulAction.stabilizer G (S j)
    rw [MulAction.mem_stabilizer_iff] at hg ⊢
    exact congrFun hg j
  exact ((MulAction.stabilizer_finite hn hf).subset hle).to_subtype

theorem translate_match_iff {X : Type*} [MulAction G X] (x : X) (s t g : G) :
    g • (t • x) = s • x ↔ s⁻¹ * g * t ∈ MulAction.stabilizer G x := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul]
  constructor
  · intro h
    rw [h, inv_smul_smul]
  · intro h
    have hh := congrArg (fun y => s • y) h
    simpa only [smul_inv_smul] using hh

end Novikov

namespace Bost.CrossedProduct

variable {G A : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (α : IsometricAction ℂ G A)

def translate (s t : G) (a : CrossedProduct α) : CrossedProduct α :=
  mk (fun g => α s⁻¹ (a (s * g * t⁻¹))) (by
    simp only [α.norm_apply]
    exact ((Equiv.mulLeft s).trans (Equiv.mulRight t⁻¹)).summable_iff.mpr a.summable_norm)

@[simp] theorem translate_apply (s t : G) (a : CrossedProduct α) (g : G) :
    translate α s t a g = α s⁻¹ (a (s * g * t⁻¹)) := rfl

@[simp] theorem translate_inv (s t : G) (a : CrossedProduct α) :
    translate α s⁻¹ t⁻¹ (translate α s t a) = a := by
  ext g
  simp only [translate_apply, inv_inv, ← α.mul_apply, mul_inv_cancel, α.one_apply]
  congr 1
  group

@[simp] theorem norm_translate (s t : G) (a : CrossedProduct α) :
    ‖translate α s t a‖ = ‖a‖ := by
  simp only [norm_eq_tsum, translate_apply, α.norm_apply]
  exact ((Equiv.mulLeft s).trans (Equiv.mulRight t⁻¹)).tsum_eq fun g => ‖a g‖

def translateAddEquiv (s t : G) : CrossedProduct α ≃+ CrossedProduct α where
  toFun := translate α s t
  invFun := translate α s⁻¹ t⁻¹
  left_inv := translate_inv α s t
  right_inv a := by simpa only [inv_inv] using translate_inv α s⁻¹ t⁻¹ a
  map_add' a b := by ext g; simp

theorem translate_star [StarRing A] [CStarRing A] [α.PreservesStar] [CompleteSpace A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (s t : G) (a : CrossedProduct α) :
    star (translate α s t a) = translate α t s (star a) := by
  ext g
  simp only [star_apply, translate_apply, ← IsometricAction.PreservesStar.map_star, ← α.mul_apply]
  congr 2 <;> group

theorem translate_mul [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (s t u : G) (a b : CrossedProduct α) :
    translate α s u (a * b) = translate α s t a * translate α t u b := by
  ext k
  simp only [translate_apply, mul_apply]
  rw [(summable_mul_conv a b (s * k * u⁻¹)).map_tsum (α s⁻¹) (α.continuous s⁻¹)]
  rw [← ((Equiv.mulLeft s).trans (Equiv.mulRight t⁻¹)).tsum_eq]
  apply tsum_congr
  intro g
  change α s⁻¹ (a (s * g * t⁻¹) * α (s * g * t⁻¹) (b ((s * g * t⁻¹)⁻¹ * (s * k * u⁻¹)))) = _
  rw [map_mul, ← α.mul_apply, ← α.mul_apply]
  congr 3 <;> group

section Matching

variable {X ι : Type*} [MulAction G X] [Fintype ι]
    [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [StarRing A] [CStarRing A] [α.PreservesStar]

def Matches (x : ι → X) (M : Matrix ι ι (CrossedProduct α)) : Prop :=
  ∀ i j g, g • x j ≠ x i → M i j g = 0

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [α.PreservesStar] in
theorem matches_mul (x : ι → X) {M N : Matrix ι ι (CrossedProduct α)}
    (hM : Matches α x M) (hN : Matches α x N) : Matches α x (M * N) := by
  intro i j k hk
  rw [Matrix.mul_apply]
  change (eval k) (∑ l, M i l * N l j) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro l _
  rw [eval_apply, mul_apply]
  suffices h : ∀ g, M i l g * α g (N l j (g⁻¹ * k)) = 0 by simp only [h, tsum_zero]
  intro g
  by_cases hg : g • x l = x i
  · have h : (g⁻¹ * k) • x j ≠ x l := by
      intro he
      apply hk
      calc
        k • x j = g • ((g⁻¹ * k) • x j) := by rw [← mul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
        _ = x i := by rw [he, hg]
    rw [hN l j _ h, map_zero, mul_zero]
  · rw [hM i l g hg, zero_mul]

omit [Fintype ι] in
theorem matches_star (x : ι → X) {M : Matrix ι ι (CrossedProduct α)}
    (hM : Matches α x M) : Matches α x (star M) := by
  intro i j g hg
  rw [Matrix.star_apply, star_apply]
  have h : g⁻¹ • x i ≠ x j := by
    intro he
    apply hg
    rw [← he, smul_inv_smul]
  rw [hM j i _ h, star_zero, map_zero]

def matchingAlgebra (x : ι → X) : NonUnitalStarSubalgebra ℂ (Matrix ι ι (CrossedProduct α)) where
  carrier := {M | Matches α x M}
  zero_mem' := by intro i j g hg; rfl
  add_mem' := by intro a b ha hb i j g hg; simp [ha i j g hg, hb i j g hg]
  smul_mem' := by intro c a ha i j g hg; simp [ha i j g hg]
  mul_mem' := matches_mul α x
  star_mem' := matches_star α x

theorem isClosed_matchingAlgebra (x : ι → X) :
    IsClosed (matchingAlgebra α x : Set (Matrix ι ι (CrossedProduct α))) := by
  have h : (matchingAlgebra α x : Set (Matrix ι ι (CrossedProduct α))) =
      ⋂ i, ⋂ j, ⋂ (g : G), ⋂ (_ : g • x j ≠ x i), {M | M i j g = 0} := by
    ext M
    have hmem : M ∈ (matchingAlgebra α x : Set (Matrix ι ι (CrossedProduct α))) ↔ Matches α x M := Iff.rfl
    simp only [hmem, Set.mem_iInter, Set.mem_ofPred_eq, Matches]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun g =>
    isClosed_iInter fun _ => isClosed_eq ((continuous_eval g).comp (continuous_apply_apply i j)) continuous_const

def translateMatrix (s : ι → G) : Matrix ι ι (CrossedProduct α) ≃⋆+* Matrix ι ι (CrossedProduct α) where
  toFun M i j := translate α (s i) (s j) (M i j)
  invFun M i j := translate α (s i)⁻¹ (s j)⁻¹ (M i j)
  left_inv M := Matrix.ext fun i j => translate_inv α (s i) (s j) (M i j)
  right_inv M := Matrix.ext fun i j => by simpa only [inv_inv] using translate_inv α (s i)⁻¹ (s j)⁻¹ (M i j)
  map_add' M N := Matrix.ext fun i j => (translateAddEquiv α (s i) (s j)).map_add (M i j) (N i j)
  map_mul' M N := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply]
    change (translateAddEquiv α (s i) (s j)) (∑ l, M i l * N l j) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun l _ => translate_mul α (s i) (s l) (s j) (M i l) (N l j))
  map_star' M := Matrix.ext fun i j => by
    change translate α (s i) (s j) (star (M j i)) = star (translate α (s j) (s i) (M j i))
    exact (translate_star α (s j) (s i) (M j i)).symm

@[simp] theorem translateMatrix_apply (s : ι → G) (M : Matrix ι ι (CrossedProduct α)) (i j : ι) :
    translateMatrix α s M i j = translate α (s i) (s j) (M i j) := rfl

@[simp] theorem translateMatrix_symm_apply (s : ι → G) (M : Matrix ι ι (CrossedProduct α)) (i j : ι) :
    (translateMatrix α s).symm M i j = translate α (s i)⁻¹ (s j)⁻¹ (M i j) := rfl

theorem translateMatrix_matches (x : X) (s : ι → G) (M : Matrix ι ι (CrossedProduct α)) :
    Matches α (fun i => s i • x) M ↔ Matches α (fun _ => x) (translateMatrix α s M) := by
  constructor
  · intro h i j g hg
    rw [translateMatrix_apply, translate_apply, h, map_zero]
    intro he
    have h' := (Novikov.translate_match_iff x (s i) (s j) (s i * g * (s j)⁻¹)).mp he
    apply hg
    simpa [MulAction.mem_stabilizer_iff, mul_assoc] using h'
  · intro h i j g hg
    have h' : ((s i)⁻¹ * g * s j) • x ≠ x := by
      intro he
      apply hg
      exact (Novikov.translate_match_iff x (s i) (s j) g).mpr he
    have hm := h i j ((s i)⁻¹ * g * s j) h'
    rw [translateMatrix_apply, translate_apply] at hm
    rw [show s i * ((s i)⁻¹ * g * s j) * (s j)⁻¹ = g by group] at hm
    exact (α (s i)⁻¹).injective (by simpa using hm)

def subgroupEntry (H : Subgroup G) (a : CrossedProduct α) : CrossedProduct (α.restrict H.subtype) :=
  mk (fun h : H => a h) (a.summable_norm.comp_injective Subtype.val_injective)

omit [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [α.PreservesStar] in
theorem extend_subgroupEntry (H : Subgroup G) (a : CrossedProduct α)
    (ha : ∀ g, g ∉ H → a g = 0) :
    extend H.subtype Subtype.val_injective (subgroupEntry α H a) = a := by
  ext g
  by_cases hg : g ∈ H
  · exact extend_apply H.subtype Subtype.val_injective (subgroupEntry α H a) ⟨g, hg⟩
  · rw [ha g hg, extend_apply_of_notMem H.subtype Subtype.val_injective]
    intro ⟨h, hh⟩
    exact hg (hh ▸ h.property)

def fromStabilizerMatrix (x : X) (s : ι → G) :
    Matrix ι ι (CrossedProduct (α.restrict (MulAction.stabilizer G x).subtype)) →⋆ₙ+*
      matchingAlgebra α (fun i => s i • x) where
  toFun M := ⟨(translateMatrix α s).symm
      (M.map (extendStarHom α (MulAction.stabilizer G x).subtype Subtype.val_injective)), by
    apply (translateMatrix_matches α x s _).mpr
    rw [StarRingEquiv.apply_symm_apply]
    intro i j g hg
    change extend _ Subtype.val_injective (M i j) g = 0
    apply extend_apply_of_notMem
    rintro ⟨h, rfl⟩
    exact hg (MulAction.mem_stabilizer_iff.mp h.property)⟩
  map_zero' := by
    apply Subtype.ext
    simp [Matrix.map_zero]
  map_add' M N := by
    apply Subtype.ext
    change (translateMatrix α s).symm ((M+N).map _) =
      (translateMatrix α s).symm (M.map _) + (translateMatrix α s).symm (N.map _)
    rw [← map_add]
    congr 1
    ext i j
    simp
  map_mul' M N := by
    apply Subtype.ext
    change (translateMatrix α s).symm ((M*N).map _) =
      (translateMatrix α s).symm (M.map _) * (translateMatrix α s).symm (N.map _)
    rw [Matrix.map_mul, map_mul]
  map_star' M := by
    apply Subtype.ext
    change (translateMatrix α s).symm ((star M).map _) = star ((translateMatrix α s).symm (M.map _))
    rw [← map_star]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.star_apply, map_star]

theorem fromStabilizerMatrix_bijective (x : X) (s : ι → G) :
    Function.Bijective (fromStabilizerMatrix α x s) := by
  constructor
  · intro M N hMN
    have h := (translateMatrix α s).symm.injective (congrArg Subtype.val hMN)
    apply Matrix.ext
    intro i j
    exact (isometry_extend (α := α) (MulAction.stabilizer G x).subtype Subtype.val_injective).injective
      (congrArg (fun a => a i j) h)
  · intro M
    let H := MulAction.stabilizer G x
    let N := translateMatrix α s M.val
    have hN : Matches α (fun _ => x) N := (translateMatrix_matches α x s M.val).mp M.property
    let P := fun i j => subgroupEntry α H (N i j)
    refine ⟨P, Subtype.ext ?_⟩
    apply (translateMatrix α s).injective
    change translateMatrix α s ((translateMatrix α s).symm (Matrix.map P _)) = N
    rw [StarRingEquiv.apply_symm_apply]
    apply Matrix.ext
    intro i j
    exact extend_subgroupEntry α H (N i j) (fun g hg => hN i j g (by
      intro h
      exact hg (MulAction.mem_stabilizer_iff.mpr h)))

def stabilizerMatrixEquiv (x : X) (s : ι → G) :
    matchingAlgebra α (fun i => s i • x) ≃⋆+*
      Matrix ι ι (CrossedProduct (α.restrict (MulAction.stabilizer G x).subtype)) :=
  (StarRingEquiv.ofBijective (fromStabilizerMatrix α x s) (fromStabilizerMatrix_bijective α x s)).symm

end Matching

theorem exists_finitelyGeneratedSubgroup_approx (a : CrossedProduct α) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : Subgroup G, H.FG ∧ ∃ b : CrossedProduct (α.restrict H.subtype),
      dist (extend H.subtype Subtype.val_injective b) a < ε := by
  classical
  have ht := a.hasSum_single
  have he : ∀ᶠ S : Finset G in Filter.atTop, (∑ g ∈ S, single (α := α) g (a g)) ∈ Metric.ball a ε :=
    ht (Metric.ball_mem_nhds a hε)
  obtain ⟨S, hS⟩ := he.exists
  let H := Subgroup.closure (S : Set G)
  let p : CrossedProduct α := ∑ g ∈ S, single g (a g)
  have hp : ∀ g, g ∉ H → p g = 0 := by
    intro g hg
    change (eval g) (∑ j ∈ S, single j (a j)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : g ≠ j := fun h => hg (h.symm ▸ Subgroup.subset_closure hj)
    exact single_apply_of_ne (α := α) hne (a j)
  refine ⟨H, (Subgroup.fg_iff H).mpr ⟨S, rfl, S.finite_toSet⟩, subgroupEntry α H p, ?_⟩
  rw [extend_subgroupEntry α H p hp]
  exact hS

end Bost.CrossedProduct
