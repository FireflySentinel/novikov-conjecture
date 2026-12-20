module

public import Novikov.InducedTransport
public import Novikov.ReducedWittContinuity

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct

namespace Novikov

variable {G A S : Type*} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
variable (H : Subgroup G) (β : IsometricAction ℂ H A)

theorem resolved_mul_zero (p q r u : S × DiscreteCosets H) (hqr : q.2 ≠ r.2)
    {a b : CrossedProduct (inducedAction H β)}
    (ha : ResolvedMatches H β q u a) (hb : ResolvedMatches H β p r b) :
    a*b = 0 := by
  apply CrossedProduct.ext
  intro k
  rw [CrossedProduct.mul_apply, CrossedProduct.zero_apply]
  suffices h : ∀ g, a g * inducedAction H β g (b (g⁻¹ * k)) = 0 by simp only [h, tsum_zero]
  intro g
  by_cases hg : g • q = u
  · apply ZeroAtInftyContinuousMap.ext
    intro c
    change a g c * β (cocycle H g (g⁻¹ • c)) (b (g⁻¹ * k) (g⁻¹ • c)) = 0
    by_cases hc : c = u.2
    · have he : g⁻¹ • c = q.2 := by
        rw [hc, ← congrArg Prod.snd hg]
        exact inv_smul_smul g q.2
      rw [hb.2 _ _ (he ▸ hqr), map_zero, mul_zero]
    · rw [ha.2 _ _ hc, zero_mul]
  · rw [ha.1 g hg, zero_mul]

def splitResolvedArrow (d c : DiscreteCosets H) (a : CrossedProduct (inducedAction H β)) :
    CrossedProduct (inducedAction H β) :=
  CrossedProduct.mk (fun g => by
    classical
    exact if g • d = c then singletonCoefficient H c (a g c) else 0)
    (by
      classical
      apply a.summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _)
      intro g
      split_ifs with h
      · rw [norm_singletonCoefficient]
        exact (a g).toBCF.norm_coe_le_norm c
      · simp)

theorem splitResolvedArrow_apply (d c : DiscreteCosets H)
    (a : CrossedProduct (inducedAction H β)) (g : G) (q : DiscreteCosets H) [DecidableEq (DiscreteCosets H)] :
    splitResolvedArrow H β d c a g q = if g • d = c ∧ q = c then a g c else 0 := by
  classical
  by_cases h : g • d = c
  · simp [splitResolvedArrow, h, singletonCoefficient_apply]
  · simp [splitResolvedArrow, h]

theorem splitResolvedArrow_matches (s t : S) (d c : DiscreteCosets H)
    {a : CrossedProduct (inducedAction H β)} (ha : ∀ g, g • s ≠ t → a g = 0) :
    ResolvedMatches H β (s, d) (t, c) (splitResolvedArrow H β d c a) := by
  classical
  refine ⟨?_, ?_⟩
  · intro g hg
    ext q
    rw [splitResolvedArrow_apply]
    split_ifs with h
    · have hs : g • s ≠ t := fun he => hg (Prod.ext he h.1)
      rw [ha g hs]
      rfl
    · rfl
  · intro g q hq
    rw [splitResolvedArrow_apply, ite_eq_right (fun h => hq h.2)]

theorem sum_splitResolvedArrow (L : Finset (DiscreteCosets H))
    (a : CrossedProduct (inducedAction H β)) (ha : ∀ g q, q ∉ L ∨ g⁻¹ • q ∉ L → a g q = 0) :
    ∑ c ∈ L, ∑ d ∈ L, splitResolvedArrow H β d c a = a := by
  classical
  apply CrossedProduct.ext
  intro g
  ext q
  let ev : InducedAlgebra H (A := A) →+ A :=
    { toFun := fun f => f q
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (CrossedProduct.eval g (∑ c ∈ L, ∑ d ∈ L, splitResolvedArrow H β d c a)) = a g q
  simp only [map_sum, eval_apply]
  change (∑ c ∈ L, ∑ d ∈ L, splitResolvedArrow H β d c a g q) = a g q
  simp only [splitResolvedArrow_apply]
  by_cases hq : q ∈ L
  · rw [Finset.sum_eq_single q (by
      intro c _ hc
      simp [Ne.symm hc]) (fun h => (h hq).elim)]
    simp only [and_true]
    have hEq (d : DiscreteCosets H) : g • d = q ↔ d = g⁻¹ • q := by
      exact smul_eq_iff_eq_inv_smul g
    simp only [hEq]
    by_cases hgq : g⁻¹ • q ∈ L
    · simp [hgq]
    · simp [ha g q (Or.inr hgq)]
  · have hzero : ∀ c ∈ L, (∑ d ∈ L, if g • d = c ∧ q = c then a g c else 0) = 0 := by
      intro c hc
      have h : q ≠ c := fun e => hq (e.symm ▸ hc)
      simp [h]
    rw [Finset.sum_eq_zero hzero]
    exact (ha g q (Or.inl hq)).symm

section Matrices

variable [β.PreservesStar]
variable {ι : Type*} [Fintype ι]

abbrev CosetIndex (L : Finset (DiscreteCosets H)) := {c : DiscreteCosets H // c ∈ L}

def positionedCosets (x : ι → S) (L : Finset (DiscreteCosets H)) :
    ι × CosetIndex H L → S × DiscreteCosets H :=
  fun ic => (x ic.1, ic.2.val)

def collapseMatrix (_x : ι → S) (L : Finset (DiscreteCosets H))
    (M : Matrix (ι × CosetIndex H L) (ι × CosetIndex H L) (CrossedProduct (inducedAction H β))) :
    Matrix ι ι (CrossedProduct (inducedAction H β)) :=
  fun i j => ∑ c : CosetIndex H L, ∑ d : CosetIndex H L, M (i, c) (j, d)

theorem collapseMatrix_matches (x : ι → S) (L : Finset (DiscreteCosets H))
    (M : resolvedMatrixAlgebra H β (positionedCosets H x L)) :
    Matches (inducedAction H β) x (collapseMatrix H β x L M.val) := by
  intro i j g hg
  have hs := (mem_resolvedMatrixAlgebra H β _ M.val).mp M.property
  change eval g (∑ c : CosetIndex H L, ∑ d : CosetIndex H L, M.val (i,c) (j,d)) = 0
  simp only [map_sum, eval_apply]
  apply Finset.sum_eq_zero
  intro c _
  apply Finset.sum_eq_zero
  intro d _
  have h := (hs (i,c) (j,d)).1 g (fun he => hg (congrArg Prod.fst he))
  exact h

theorem collapseMatrix_mul (x : ι → S) (L : Finset (DiscreteCosets H))
    (M N : resolvedMatrixAlgebra H β (positionedCosets H x L)) :
    collapseMatrix H β x L (M.val * N.val) =
      collapseMatrix H β x L M.val * collapseMatrix H β x L N.val := by
  classical
  have hM := (mem_resolvedMatrixAlgebra H β _ M.val).mp M.property
  have hN := (mem_resolvedMatrixAlgebra H β _ N.val).mp N.property
  apply Matrix.ext
  intro i j
  change (∑ c : CosetIndex H L, ∑ d : CosetIndex H L,
      (M.val * N.val) (i,c) (j,d)) = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, collapseMatrix, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ c : CosetIndex H L, ∑ k : ι, ∑ d : CosetIndex H L, ∑ e : CosetIndex H L,
        M.val (i,c) (k,e) * N.val (k,e) (j,d) := by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ = ∑ k : ι, ∑ c : CosetIndex H L, ∑ d : CosetIndex H L, ∑ e : CosetIndex H L,
        M.val (i,c) (k,e) * N.val (k,e) (j,d) := Finset.sum_comm
    _ = ∑ k : ι, ∑ c : CosetIndex H L, ∑ e : CosetIndex H L, ∑ d : CosetIndex H L,
        M.val (i,c) (k,e) * N.val (k,e) (j,d) := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ = ∑ k : ι, ∑ e : CosetIndex H L, ∑ c : CosetIndex H L, ∑ d : CosetIndex H L,
        M.val (i,c) (k,e) * N.val (k,e) (j,d) := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = ∑ k : ι, ∑ e : CosetIndex H L, ∑ d : CosetIndex H L, ∑ c : CosetIndex H L,
        M.val (i,c) (k,e) * N.val (k,e) (j,d) := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro c _
      symm
      apply Finset.sum_eq_single e
      · intro f _ hfe
        exact resolved_mul_zero H β _ _ _ _ (by
          intro he
          exact hfe (Subtype.ext he)) (hM (i,c) (k,f)) (hN (k,e) (j,d))
      · intro h
        exact (h (Finset.mem_univ _)).elim

def collapseResolvedMatrix (x : ι → S) (L : Finset (DiscreteCosets H)) :
    resolvedMatrixAlgebra H β (positionedCosets H x L) →⋆ₙₐ[ℂ] matchingAlgebra (inducedAction H β) x where
  toFun M := ⟨collapseMatrix H β x L M.val, collapseMatrix_matches H β x L M⟩
  map_zero' := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    simp [collapseMatrix]
  map_add' M N := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change (∑ c : CosetIndex H L, ∑ d : CosetIndex H L,
      (M.val (i,c) (j,d) + N.val (i,c) (j,d))) =
      (∑ c : CosetIndex H L, ∑ d : CosetIndex H L, M.val (i,c) (j,d)) +
      (∑ c : CosetIndex H L, ∑ d : CosetIndex H L, N.val (i,c) (j,d))
    simp [Finset.sum_add_distrib]
  map_mul' M N := Subtype.ext (collapseMatrix_mul H β x L M N)
  map_smul' r M := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change (∑ c : CosetIndex H L, ∑ d : CosetIndex H L, r • M.val (i,c) (j,d)) =
      r • ∑ c : CosetIndex H L, ∑ d : CosetIndex H L, M.val (i,c) (j,d)
    simp [Finset.smul_sum]
  map_star' M := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change (∑ c : CosetIndex H L, ∑ d : CosetIndex H L, star (M.val (j,d) (i,c))) =
      star (∑ c : CosetIndex H L, ∑ d : CosetIndex H L, M.val (j,c) (i,d))
    simp only [star_sum]
    exact Finset.sum_comm

omit [β.PreservesStar] in
theorem resolved_eval_zero {p q : S × DiscreteCosets H}
    {a : CrossedProduct (inducedAction H β)} (ha : ResolvedMatches H β p q a)
    (g : G) (c : DiscreteCosets H) (h : c ≠ q.2 ∨ g⁻¹ • c ≠ p.2) :
    a g c = 0 := by
  by_cases hc : c = q.2
  · rw [ha.1 g (fun hg => (h.resolve_left (fun h => h hc))
      (inv_smul_eq_iff.mpr (hc.trans (congrArg Prod.snd hg).symm)))]
    rfl
  · exact ha.2 _ _ hc

omit [MulAction G S] [β.PreservesStar] [Fintype ι] in
theorem collapseMatrix_eval (x : ι → S) (L : Finset (DiscreteCosets H))
    (M : Matrix (ι × CosetIndex H L) (ι × CosetIndex H L) (CrossedProduct (inducedAction H β)))
    (i j : ι) (g : G) (q : DiscreteCosets H) :
    collapseMatrix H β x L M i j g q = ∑ c : CosetIndex H L, ∑ d : CosetIndex H L,
      M (i,c) (j,d) g q := by
  let ev : InducedAlgebra H (A := A) →+ A :=
    { toFun := fun f => f q
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (eval g (∑ c : CosetIndex H L, ∑ d : CosetIndex H L, M (i,c) (j,d))) = _
  simp only [map_sum, eval_apply]
  rfl

theorem collapseMatrix_entry_eval (x : ι → S) (L : Finset (DiscreteCosets H))
    (M : resolvedMatrixAlgebra H β (positionedCosets H x L))
    (i j : ι) (c d : CosetIndex H L) (g : G) (hc : g • d.val = c.val) :
    collapseMatrix H β x L M.val i j g c.val = M.val (i,c) (j,d) g c.val := by
  classical
  have hs := (mem_resolvedMatrixAlgebra H β _ M.val).mp M.property
  rw [collapseMatrix_eval]
  rw [Finset.sum_eq_single c (by
    intro c' _ hcc'
    apply Finset.sum_eq_zero
    intro d' _
    exact resolved_eval_zero H β (hs (i,c') (j,d')) g c.val
      (Or.inl (fun he => hcc' (Subtype.ext he.symm)))) (fun h => (h (Finset.mem_univ _)).elim)]
  apply Finset.sum_eq_single d
  · intro d' _ hdd'
    refine resolved_eval_zero H β (hs (i,c) (j,d')) g c.val (Or.inr ?_)
    rw [← hc, inv_smul_smul]
    exact fun he => hdd' (Subtype.ext he.symm)
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem collapseResolvedMatrix_injective (x : ι → S) (L : Finset (DiscreteCosets H)) :
    Function.Injective (collapseResolvedMatrix H β x L) := by
  intro M N h
  have hM := (mem_resolvedMatrixAlgebra H β _ M.val).mp M.property
  have hN := (mem_resolvedMatrixAlgebra H β _ N.val).mp N.property
  apply Subtype.ext
  apply Matrix.ext
  rintro ⟨i,c⟩ ⟨j,d⟩
  apply CrossedProduct.ext
  intro g
  ext q
  by_cases hq : q = c.val
  · subst q
    by_cases hc : g • d.val = c.val
    · have he := congrArg (fun K : matchingAlgebra (inducedAction H β) x => K.val i j g c.val) h
      change collapseMatrix H β x L M.val i j g c.val = collapseMatrix H β x L N.val i j g c.val at he
      rwa [collapseMatrix_entry_eval H β x L M i j c d g hc,
        collapseMatrix_entry_eval H β x L N i j c d g hc] at he
    · have hn : g⁻¹ • c.val ≠ d.val := fun he => hc (inv_smul_eq_iff.mp he).symm
      rw [resolved_eval_zero H β (hM (i,c) (j,d)) g c.val (Or.inr hn),
        resolved_eval_zero H β (hN (i,c) (j,d)) g c.val (Or.inr hn)]
  · rw [resolved_eval_zero H β (hM (i,c) (j,d)) g q (Or.inl hq),
      resolved_eval_zero H β (hN (i,c) (j,d)) g q (Or.inl hq)]

def collapsedAlgebra (x : ι → S) (L : Finset (DiscreteCosets H)) :
    NonUnitalStarSubalgebra ℂ (matchingAlgebra (inducedAction H β) x) :=
  (collapseResolvedMatrix H β x L).range

theorem mem_collapsedAlgebra (x : ι → S) (L : Finset (DiscreteCosets H))
    (M : matchingAlgebra (inducedAction H β) x) :
    M ∈ collapsedAlgebra H β x L ↔
      ∀ i j g q, q ∉ L ∨ g⁻¹ • q ∉ L → M.val i j g q = 0 := by
  classical
  constructor
  · rintro ⟨N, rfl⟩ i j g q h
    have hs := (mem_resolvedMatrixAlgebra H β _ N.val).mp N.property
    change collapseMatrix H β x L N.val i j g q = 0
    rw [collapseMatrix_eval]
    apply Finset.sum_eq_zero
    intro c _
    apply Finset.sum_eq_zero
    intro d _
    apply resolved_eval_zero H β (hs (i,c) (j,d)) g q
    exact h.imp (fun hc he => hc (he.symm ▸ c.property)) (fun hd he => hd (he.symm ▸ d.property))
  · intro h
    let N : Matrix (ι × CosetIndex H L) (ι × CosetIndex H L) (CrossedProduct (inducedAction H β)) :=
      fun i j => splitResolvedArrow H β j.2.val i.2.val (M.val i.1 j.1)
    have hN : N ∈ resolvedMatrixAlgebra H β (positionedCosets H x L) :=
      (mem_resolvedMatrixAlgebra H β _ N).mpr (fun i j =>
        splitResolvedArrow_matches H β (x j.1) (x i.1) j.2.val i.2.val (M.property i.1 j.1))
    refine ⟨⟨N, hN⟩, ?_⟩
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change (∑ c : CosetIndex H L, ∑ d : CosetIndex H L,
      splitResolvedArrow H β d.val c.val (M.val i j)) = M.val i j
    have he : (∑ c : CosetIndex H L, ∑ d : CosetIndex H L,
      splitResolvedArrow H β d.val c.val (M.val i j)) =
      ∑ c ∈ L, ∑ d ∈ L, splitResolvedArrow H β d c (M.val i j) := by
        change (∑ c ∈ L.attach, ∑ d ∈ L.attach, splitResolvedArrow H β d.val c.val (M.val i j)) = _
        calc
          _ = ∑ c ∈ L.attach, ∑ d ∈ L, splitResolvedArrow H β d c.val (M.val i j) := by
            apply Finset.sum_congr rfl
            intro c _
            exact Finset.sum_attach L (fun d => splitResolvedArrow H β d c.val (M.val i j))
          _ = _ := Finset.sum_attach L (fun c => ∑ d ∈ L, splitResolvedArrow H β d c (M.val i j))
    rw [he, sum_splitResolvedArrow H β L (M.val i j) (h i j)]

def collapsedAlgebraEquiv (x : ι → S) (L : Finset (DiscreteCosets H)) :
    resolvedMatrixAlgebra H β (positionedCosets H x L) ≃⋆ₐ[ℂ] collapsedAlgebra H β x L where
  toStarRingEquiv := StarRingEquiv.ofBijective (NonUnitalStarRingHom.ofClass
    (collapseResolvedMatrix H β x L).rangeRestrict)
    ⟨fun _ _ h => collapseResolvedMatrix_injective H β x L (congrArg Subtype.val h),
      fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  map_smul' r a := map_smul (collapseResolvedMatrix H β x L).rangeRestrict r a

theorem collapsedAlgebra_mono (x : ι → S) {K L : Finset (DiscreteCosets H)} (h : K ⊆ L) :
    collapsedAlgebra H β x K ≤ collapsedAlgebra H β x L := by
  intro M hM
  apply (mem_collapsedAlgebra H β x L M).mpr
  intro i j g q he
  exact (mem_collapsedAlgebra H β x K M).mp hM i j g q
    (he.imp (fun he hk => he (h hk)) (fun he hk => he (h hk)))

theorem collapsedAlgebra_directed (x : ι → S) :
    Directed (· ≤ ·) (collapsedAlgebra H β x) := by
  classical
  exact fun K L => ⟨K ∪ L, collapsedAlgebra_mono H β x Finset.subset_union_left,
    collapsedAlgebra_mono H β x Finset.subset_union_right⟩

theorem continuous_inducedEval (q : DiscreteCosets H) :
    Continuous (fun f : InducedAlgebra H (A := A) => f q) := by
  let ev : InducedAlgebra H (A := A) →+ A :=
    { toFun := fun f => f q
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact AddMonoidHomClass.continuous_of_bound ev 1 (fun f => by
    rw [one_mul]
    exact f.toBCF.norm_coe_le_norm q)

theorem collapsedAlgebra_closed (x : ι → S) (L : Finset (DiscreteCosets H)) :
    IsClosed (collapsedAlgebra H β x L : Set (matchingAlgebra (inducedAction H β) x)) := by
  have he : (collapsedAlgebra H β x L : Set (matchingAlgebra (inducedAction H β) x)) =
      ⋂ i, ⋂ j, ⋂ g, ⋂ q, ⋂ (_ : q ∉ L ∨ g⁻¹ • q ∉ L),
        {M | M.val i j g q = 0} := by
    ext M
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    exact mem_collapsedAlgebra H β x L M
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun g =>
    isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_inducedEval H q).comp
        ((continuous_eval g).comp ((continuous_apply_apply i j).comp continuous_subtype_val))) continuous_const

open scoped Matrix.Norms.Operator NNReal

theorem matrix_norm_le_sum_nonunital {R : Type*} [NonUnitalNormedRing R] (M : Matrix ι ι R) :
    ‖M‖ ≤ ∑ i, ∑ j, ‖M i j‖ := by
  have he : ‖M‖₊ ≤ ∑ i, ∑ j, ‖M i j‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.sup_le (fun i hi => Finset.single_le_sum
      (f := fun k : ι => ∑ j : ι, ‖M k j‖₊) (fun _ _ => zero_le) hi)
  simpa only [coe_nnnorm, NNReal.coe_sum] using NNReal.coe_le_coe.2 he

theorem matrix_norm_entry_le_nonunital {R : Type*} [NonUnitalNormedRing R] (M : Matrix ι ι R) (i j : ι) :
    ‖M i j‖ ≤ ‖M‖ := by
  have h : ‖M i j‖₊ ≤ ‖M‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    apply le_trans (Finset.single_le_sum (f := fun k : ι => ‖M i k‖₊)
      (fun _ _ => zero_le) (Finset.mem_univ j))
    exact Finset.le_sup (f := fun k : ι => ∑ l : ι, ‖M k l‖₊) (Finset.mem_univ i)
  exact NNReal.coe_le_coe.2 h

def finiteCosetClosure (K : Finset G) (L : Finset (DiscreteCosets H)) :
    Finset (DiscreteCosets H) := by
  classical
  exact L ∪ K.biUnion (fun g => L.image (g⁻¹ • ·))

theorem finiteCosetClosure_mem (K : Finset G) (L : Finset (DiscreteCosets H)) {g : G}
    {q : DiscreteCosets H} (hg : g ∈ K) (hq : q ∈ L) :
    q ∈ finiteCosetClosure H K L ∧ g⁻¹ • q ∈ finiteCosetClosure H K L := by
  classical
  exact ⟨Finset.mem_union_left _ hq, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨g, hg, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩)⟩

def combinedCosetClosure (K : ι → ι → Finset G) (L : ι → ι → Finset (DiscreteCosets H)) :
    Finset (DiscreteCosets H) := by
  classical
  exact Finset.univ.biUnion (fun ij : ι × ι => finiteCosetClosure H (K ij.1 ij.2) (L ij.1 ij.2))

theorem finiteCosetClosure_subset (K : ι → ι → Finset G) (L : ι → ι → Finset (DiscreteCosets H)) (i j : ι) :
    finiteCosetClosure H (K i j) (L i j) ⊆ combinedCosetClosure H K L := by
  classical
  intro q hq
  unfold combinedCosetClosure
  exact Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _, hq⟩

omit [MulAction G S] [β.PreservesStar] in
theorem combinedCosetClosure_support (a : Matrix ι ι (CrossedProduct (inducedAction H β)))
    (K : ι → ι → Finset G) (L : ι → ι → Finset (DiscreteCosets H))
    (hsupport : ∀ i j g q, g ∉ K i j ∨ q ∉ L i j → a i j g q = 0) :
    ∀ i j g q, q ∉ combinedCosetClosure H K L ∨ g⁻¹ • q ∉ combinedCosetClosure H K L →
      a i j g q = 0 := by
  intro i j g q hn
  by_contra hz
  have hg : g ∈ K i j := by by_contra h; exact hz (hsupport i j g q (Or.inl h))
  have hq : q ∈ L i j := by by_contra h; exact hz (hsupport i j g q (Or.inr h))
  obtain ⟨h1, h2⟩ := finiteCosetClosure_mem H (K i j) (L i j) hg hq
  have hsub := finiteCosetClosure_subset H K L i j
  exact hn.elim (fun h => h (hsub h1)) (fun h => h (hsub h2))

theorem collapsedAlgebra_dense (x : ι → S) :
    Dense (⋃ L, (collapsedAlgebra H β x L : Set (matchingAlgebra (inducedAction H β) x))) := by
  classical
  apply Metric.dense_iff.mpr
  intro M ε hε
  let C : ℝ := Fintype.card ι * (Fintype.card ι : ℝ)
  let δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := by dsimp [δ, C]; positivity
  choose a K L ha hsupport hzero using fun i j =>
    exists_finite_arrow_coset_approx H β (M.val i j) hδ
  let L' : Finset (DiscreteCosets H) := combinedCosetClosure H K L
  have hNsupport := combinedCosetClosure_support H β (Matrix.of a) K L hsupport
  have hM : Matches (inducedAction H β) x (Matrix.of a) := by
    intro i j g hg
    ext q
    exact hzero i j g q (by rw [M.property i j g hg]; rfl)
  let N : matchingAlgebra (inducedAction H β) x := ⟨Matrix.of a, hM⟩
  refine ⟨N, ?_, Set.mem_iUnion.mpr ⟨L', ?_⟩⟩
  · rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    change ‖M.val - N.val‖ < ε
    calc
      _ ≤ ∑ i, ∑ j, ‖(M.val - N.val) i j‖ := matrix_norm_le_sum_nonunital _
      _ ≤ ∑ _i : ι, ∑ _j : ι, δ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (ha i j).le
      _ = C*δ := by simp [C, Finset.sum_const, nsmul_eq_mul]; ring
      _ < ε := by
        dsimp [δ]
        rw [← mul_div_assoc]
        exact (div_lt_iff₀ (by dsimp [C]; positivity)).mpr (by nlinarith)
  · exact (mem_collapsedAlgebra H β x L' N).mpr hNsupport

def resolvedCornerStageMap (x : ι → S) (L : Finset (DiscreteCosets H)) :
    matchingAlgebra β (reducedPoint H ∘ positionedCosets H x L) →⋆ₙₐ[ℂ]
      matchingAlgebra (inducedAction H β) x :=
  (collapseResolvedMatrix H β x L).comp (resolvedMatrixMap H β (positionedCosets H x L)).rangeRestrict


end Matrices

end Novikov
