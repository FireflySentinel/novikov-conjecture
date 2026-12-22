module

public import Novikov.WallSurgery.LGroup.OddGroup

@[expose] public section

noncomputable section

namespace Novikov.Wall

open Matrix
open scoped Matrix

variable {π : Type*} [Group π] {w : π →* ℤˣ} {k N : ℕ}

local notation "Λ" => OrientedGroupRing w

def planeIndicator (w : π →* ℤˣ) (S : Finset (Fin N)) :
    Matrix (Fin N) (Fin N) (OrientedGroupRing w) :=
  diagonal fun i => if i ∈ S then 1 else 0

def setEmbedding (S : Finset (Fin N)) : Fin S.card ↪ Fin N :=
  S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem range_setEmbedding (S : Finset (Fin N)) : Set.range (setEmbedding S) = S := by
  ext i
  constructor
  · rintro ⟨a, rfl⟩
    exact (S.equivFin.symm a).2
  · intro h
    exact ⟨S.equivFin ⟨i, h⟩, by simp [setEmbedding]⟩

def sigmaOn (w : π →* ℤˣ) (k : ℕ) (S : Finset (Fin N)) : SU w k N :=
  embSU w k (setEmbedding S) (sigmaSU w k S.card)

theorem val_sigmaOn (S : Finset (Fin N)) : (sigmaOn w k S).1.val =
    fromBlocks (1 - planeIndicator w S) (planeIndicator w S) (sign k • planeIndicator w S)
      (1 - planeIndicator w S) := by
  change extendMatrix ((setEmbedding S).sumMap (setEmbedding S))
    (fromBlocks 0 1 (sign k • 1) 0) = _
  have mem (a : Fin S.card) : setEmbedding S a ∈ S := (S.equivFin.symm a).2
  have out (i : Fin N) (hi : i ∉ S) (a : Fin S.card) : i ≠ setEmbedding S a :=
    fun h => hi (h ▸ mem a)
  have pre (i : Fin N) (hi : i ∈ S) : ∃ a, setEmbedding S a = i := by
    have : i ∈ Set.range (setEmbedding S) := by
      rw [range_setEmbedding]
      exact hi
    exact this
  have key (i : Fin N ⊕ Fin N) (hi : i ∉ Set.range ((setEmbedding S).sumMap (setEmbedding S))) :
      Sum.elim _root_.id _root_.id i ∉ S := by
    intro h
    obtain ⟨a, ha⟩ := pre _ h
    refine hi ?_
    rcases i with i | i
    · exact ⟨Sum.inl a, congrArg Sum.inl ha⟩
    · exact ⟨Sum.inr a, congrArg Sum.inr ha⟩
  refine extendMatrix_eq_of _ _ _ (Matrix.ext fun a b => ?_) (fun i hi j => ?_) fun i j hj => ?_
  · rcases a with a | a <;> rcases b with b | b <;>
      simp [planeIndicator, mem, one_apply, diagonal_apply, (setEmbedding S).injective.eq_iff,
        Matrix.intCast_apply]
  · have h := key i hi
    rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr,
      _root_.id_eq] at h <;> simp [planeIndicator, h, one_apply, diagonal_apply,
      Matrix.intCast_apply]
    all_goals
      intros
      subst_vars
      contradiction
  · have h := key j hj
    rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr,
      _root_.id_eq] at h <;> simp [planeIndicator, h, one_apply, diagonal_apply,
      Matrix.intCast_apply]
    all_goals
      intros
      subst_vars
      contradiction

theorem planeIndicator_union {S T : Finset (Fin N)} (h : Disjoint S T) :
    planeIndicator w (S ∪ T) = planeIndicator w S + planeIndicator w T := by
  rw [planeIndicator, planeIndicator, planeIndicator, diagonal_add]
  refine congrArg diagonal (funext fun i => ?_)
  by_cases hS : i ∈ S
  · simp [hS, Finset.disjoint_left.1 h hS]
  · simp [hS]

theorem planeIndicator_mul (S T : Finset (Fin N)) :
    planeIndicator w S * planeIndicator w T = planeIndicator w (S ∩ T) := by
  rw [planeIndicator, planeIndicator, planeIndicator, diagonal_mul_diagonal]
  refine congrArg diagonal (funext fun i => ?_)
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

theorem sigmaOn_mul_sigmaOn {S T : Finset (Fin N)} (h : Disjoint S T) :
    sigmaOn w k S * sigmaOn w k T = sigmaOn w k (S ∪ T) := by
  refine Subtype.ext (Units.ext ?_)
  change (sigmaOn w k S).1.val * (sigmaOn w k T).1.val = (sigmaOn w k (S ∪ T)).1.val
  have h0 : planeIndicator w S * planeIndicator w T = 0 := by
    rw [planeIndicator_mul, Finset.disjoint_iff_inter_eq_empty.1 h]
    simp [planeIndicator]
  rw [val_sigmaOn, val_sigmaOn, val_sigmaOn, fromBlocks_multiply, planeIndicator_union h]
  congr 1 <;>
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, h0, smul_zero, sub_zero, zero_add, add_zero, smul_add] <;>
    abel

theorem sigmaOn_empty : sigmaOn w k (∅ : Finset (Fin N)) = 1 := by
  refine Subtype.ext (Units.ext ?_)
  change (sigmaOn w k ∅).1.val = 1
  have h : planeIndicator w (∅ : Finset (Fin N)) = 0 := by simp [planeIndicator]
  rw [val_sigmaOn, h, sub_zero, smul_zero, fromBlocks_one]

theorem sigmaOn_univ : sigmaOn w k (Finset.univ : Finset (Fin N)) = sigmaSU w k N := by
  refine Subtype.ext (Units.ext ?_)
  change (sigmaOn w k Finset.univ).1.val = fromBlocks 0 1 (sign k • 1) 0
  have h : planeIndicator w (Finset.univ : Finset (Fin N)) = 1 := by simp [planeIndicator]
  rw [val_sigmaOn, h, sub_self]

theorem embSU_sigmaOn {M : ℕ} (f : Fin N ↪ Fin M) (S : Finset (Fin N)) :
    embSU w k f (sigmaOn w k S) = sigmaOn w k (S.map f) := by
  refine Subtype.ext (Units.ext ?_)
  change extendMatrix (f.sumMap f) (sigmaOn w k S).1.val = (sigmaOn w k (S.map f)).1.val
  have mem (i : Fin N) : f i ∈ S.map f ↔ i ∈ S := Finset.mem_map' f
  have out (i : Fin M) (hi : i ∉ Set.range f) : i ∉ S.map f := fun h => by
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
    exact hi ⟨a, ha⟩
  have key (i : Fin M ⊕ Fin M) (hi : i ∉ Set.range (f.sumMap f)) :
      Sum.elim _root_.id _root_.id i ∉ Set.range f := by
    rintro ⟨a, ha⟩
    refine hi ?_
    rcases i with i | i
    · exact ⟨Sum.inl a, congrArg Sum.inl ha⟩
    · exact ⟨Sum.inr a, congrArg Sum.inr ha⟩
  rw [val_sigmaOn, val_sigmaOn]
  refine extendMatrix_eq_of _ _ _ (Matrix.ext fun a b => ?_) (fun i hi j => ?_) fun i j hj => ?_
  · rcases a with a | a <;> rcases b with b | b <;>
      simp [planeIndicator, one_apply, diagonal_apply, f.injective.eq_iff,
        Matrix.intCast_apply]
  · have h := out _ (key i hi)
    rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr,
      _root_.id_eq] at h <;> simp [planeIndicator, one_apply, diagonal_apply,
      Matrix.intCast_apply]
    all_goals
      intros
      subst_vars
      exact absurd (Finset.mem_map_of_mem f ‹_›) h
  · have h := out _ (key j hj)
    rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr,
      _root_.id_eq] at h <;> simp [planeIndicator, one_apply, diagonal_apply,
      Matrix.intCast_apply]
    all_goals
      intros
      subst_vars
      exact absurd (Finset.mem_map_of_mem f ‹_›) h

theorem sigmaOn_commute_embSU {r : ℕ} (f : Fin r ↪ Fin N) {S : Finset (Fin N)}
    (h : ∀ i, f i ∉ S) (U : SU w k r) : Commute (sigmaOn w k S) (embSU w k f U) := by
  refine embSU_commute _ _ ?_ _ _
  rw [range_setEmbedding]
  refine Set.disjoint_left.2 ?_
  rintro _ hS ⟨a, rfl⟩
  exact h a hS

def upperPlanes (M n : ℕ) : Finset (Fin M) := Finset.univ.filter fun i => n ≤ i.val

theorem mem_upperPlanes {M n : ℕ} (i : Fin M) : i ∈ upperPlanes M n ↔ n ≤ i.val := by
  simp [upperPlanes]

def padSU {M : ℕ} (h : N ≤ M) (U : SU w k N) : SU w k M :=
  embSU w k (Fin.castLEEmb h) U * sigmaOn w k (upperPlanes M N)

theorem padSU_refl (U : SU w k N) : padSU le_rfl U = U := by
  have h : upperPlanes N N = ∅ := by
    ext i
    simp [mem_upperPlanes, i.isLt]
  have e : embSU w k (Fin.castLEEmb le_rfl) U = U := by
    refine Subtype.ext (Units.ext ?_)
    change extendMatrix ((Fin.castLEEmb (le_refl N)).sumMap (Fin.castLEEmb le_rfl)) U.1.val = _
    have h' : (Fin.castLEEmb (le_refl N)).sumMap (Fin.castLEEmb (le_refl N)) =
        Function.Embedding.refl _ := by
      ext (a | a) <;> rfl
    rw [h', extendMatrix_refl]
  rw [padSU, h, sigmaOn_empty, mul_one, e]

theorem padSU_padSU {M K : ℕ} (h : N ≤ M) (h' : M ≤ K) (U : SU w k N) :
    padSU h' (padSU h U) = padSU (h.trans h') U := by
  have hf : (Fin.castLEEmb h).trans (Fin.castLEEmb h') = Fin.castLEEmb (h.trans h') := by
    ext
    rfl
  have hd : Disjoint ((upperPlanes M N).map (Fin.castLEEmb h')) (upperPlanes K M) := by
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    rw [mem_upperPlanes] at hx'
    exact absurd a.isLt (not_lt.2 hx')
  have hu : (upperPlanes M N).map (Fin.castLEEmb h') ∪ upperPlanes K M = upperPlanes K N := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, mem_upperPlanes]
    constructor
    · rintro (⟨a, ha, rfl⟩ | hx)
      · exact ha
      · exact h.trans hx
    · intro hx
      by_cases hM : x.val < M
      · exact Or.inl ⟨⟨x.val, hM⟩, hx, rfl⟩
      · exact Or.inr (not_lt.1 hM)
  change embSU w k (Fin.castLEEmb h') (embSU w k (Fin.castLEEmb h) U *
    sigmaOn w k (upperPlanes M N)) * sigmaOn w k (upperPlanes K M) = _
  rw [map_mul, embSU_trans, embSU_sigmaOn, mul_assoc, sigmaOn_mul_sigmaOn hd, hf, hu]
  rfl

theorem sumSU_sigmaSU_eq_padSU (U : SU w k N) (n : ℕ) :
    sumSU U (sigmaSU w k n) = padSU (Nat.le_add_right N n) U := by
  have h : upperPlanes (N + n) N = (Finset.univ : Finset (Fin n)).map (rightPlanes N n) := by
    ext x
    simp only [mem_upperPlanes, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨⟨x.val - N, by omega⟩, Fin.ext ?_⟩
      change N + (x.val - N) = x.val
      omega
    · rintro ⟨a, rfl⟩
      exact Nat.le_add_right _ _
  rw [sumSU, padSU, h, ← embSU_sigmaOn, sigmaOn_univ]
  rfl

theorem sumSU_sigma_one {M : ℕ} (h : N ≤ M) (U : SU w k N) :
    sumSU (padSU h U) (sigmaSU w k 1) = padSU (h.trans (Nat.le_succ M)) U := by
  rw [sumSU_sigmaSU_eq_padSU, padSU_padSU]

theorem padSU_mul_sigmaOn {M : ℕ} (h : N ≤ M) (p : Fin N) (U : SU w k N) :
    padSU h (sigmaOn w k {p} * U) = sigmaOn w k {Fin.castLE h p} * padSU h U := by
  have e : ({p} : Finset (Fin N)).map (Fin.castLEEmb h) = {Fin.castLE h p} := by
    rw [Finset.map_singleton]
    rfl
  rw [padSU, padSU, map_mul, embSU_sigmaOn, e, mul_assoc]

end Novikov.Wall
