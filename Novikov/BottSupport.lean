module

public import NovikovDefinitions.BottSupport

public import Novikov.BottGaps
public import Novikov.CrossedProduct.Involution
public import Novikov.BanachUnitizationStar

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Bost WithLp

namespace Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {α : IsometricAction ℂ G A}

omit [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem supported_mono {S T : Set G} (h : S ⊆ T) {a : CrossedProduct α}
    (ha : Supported S a) : Supported T a :=
  fun g hg => ha g fun hgs => hg (h hgs)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem supported_zero (S : Set G) : Supported S (0 : CrossedProduct α) := by
  intro g _
  simp

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem supported_add {S : Set G} {a b : CrossedProduct α}
    (ha : Supported S a) (hb : Supported S b) : Supported S (a + b) := by
  intro g hg
  simp [ha g hg, hb g hg]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem supported_neg {S : Set G} {a : CrossedProduct α}
    (ha : Supported S a) : Supported S (-a) := by
  intro g hg
  simp [ha g hg]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem supported_smul {S : Set G} {a : CrossedProduct α} (c : ℂ)
    (ha : Supported S a) : Supported S (c • a) := by
  intro g hg
  simp [ha g hg]

omit [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem supported_mul {S T U : Set G} {a b : CrossedProduct α}
    (ha : Supported S a) (hb : Supported T b)
    (h : ∀ g ∈ S, ∀ k ∈ T, g * k ∈ U) : Supported U (a * b) := by
  intro k hk
  rw [CrossedProduct.mul_apply]
  rw [← tsum_zero (α := A) (β := G)]
  congr 1
  funext g
  by_cases hg : g ∈ S
  · have hg' : g⁻¹ * k ∉ T := fun hgt => hk (by simpa using h g hg _ hgt)
    simp [hb _ hg']
  · simp [ha _ hg]

theorem entry_zero (S : Set G) : EntrySupported S (0 : CutAlgebra α) := by
  simp [EntrySupported, supported_zero]

theorem entry_add {S : Set G} {a b : CutAlgebra α}
    (ha : EntrySupported S a) (hb : EntrySupported S b) : EntrySupported S (a + b) := by
  rw [EntrySupported, ofLp_add, Unitization.fst_add, Unitization.snd_add]
  refine ⟨fun h => ?_, supported_add ha.2 hb.2⟩
  by_cases h0 : (ofLp a).fst = 0
  · exact hb.1 (by rwa [h0, zero_add] at h)
  · exact ha.1 h0

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem entry_neg {S : Set G} {a : CutAlgebra α}
    (ha : EntrySupported S a) : EntrySupported S (-a) := by
  rw [EntrySupported, ofLp_neg, Unitization.fst_neg, Unitization.snd_neg]
  exact ⟨fun h => ha.1 (neg_ne_zero.mp h), supported_neg ha.2⟩

theorem entry_mul {S T U : Set G} {a b : CutAlgebra α}
    (ha : EntrySupported S a) (hb : EntrySupported T b)
    (h : ∀ g ∈ S, ∀ k ∈ T, g * k ∈ U) : EntrySupported U (a * b) := by
  rw [EntrySupported, unitization_mul, Unitization.fst_mul, Unitization.snd_mul]
  refine ⟨fun hne => ?_, supported_add (supported_add ?_ ?_) ?_⟩
  · obtain ⟨ha', hb'⟩ := mul_ne_zero_iff.mp hne
    simpa using h 1 (ha.1 ha') 1 (hb.1 hb')
  · by_cases h0 : (ofLp a).fst = 0
    · rw [h0,zero_smul]
      exact supported_zero _
    · exact supported_smul _ (supported_mono (fun g hg => by simpa using h 1 (ha.1 h0) g hg) hb.2)
  · by_cases h0 : (ofLp b).fst = 0
    · rw [h0,zero_smul]
      exact supported_zero _
    · exact supported_smul _ (supported_mono (fun g hg => by simpa using h g hg 1 (hb.1 h0)) ha.2)
  · exact supported_mul ha.2 hb.2 h

theorem entry_one {S : Set G} (h : (1 : G) ∈ S) :
    EntrySupported S (1 : CutAlgebra α) := by
  simp [EntrySupported, supported_zero, h, unitization_ofLp_one]

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem matrixSupported_zero (S : ι → ι → Set G) :
    MatrixSupported S (0 : Matrix ι ι (CutAlgebra α)) :=
  fun _ _ => entry_zero _

omit [Fintype ι] in
theorem matrixSupported_add {S : ι → ι → Set G} {M N : Matrix ι ι (CutAlgebra α)}
    (hM : MatrixSupported S M) (hN : MatrixSupported S N) : MatrixSupported S (M + N) :=
  fun i k => entry_add (hM i k) (hN i k)

omit [Fintype ι] in
omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem matrixSupported_neg {S : ι → ι → Set G} {M : Matrix ι ι (CutAlgebra α)}
    (hM : MatrixSupported S M) : MatrixSupported S (-M) :=
  fun i k => entry_neg (hM i k)

theorem matrixSupported_mul {S T U : ι → ι → Set G} {M N : Matrix ι ι (CutAlgebra α)}
    (hM : MatrixSupported S M) (hN : MatrixSupported T N)
    (h : ∀ i k l, ∀ g ∈ S i k, ∀ s ∈ T k l, g * s ∈ U i l) :
    MatrixSupported U (M * N) := by
  intro i k
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ _ (fun _ _ => entry_add) (entry_zero _) fun l _ => ?_
  exact entry_mul (hM i l) (hN l k) (h i l k)

omit [Fintype ι] in
theorem matrixSupported_one [DecidableEq ι] {S : ι → ι → Set G}
    (h : ∀ i, (1 : G) ∈ S i i) : MatrixSupported S (1 : Matrix ι ι (CutAlgebra α)) := by
  intro i k
  rw [Matrix.one_apply]
  split
  · subst k
    exact entry_one (h i)
  · exact entry_zero _

omit [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem entry_mono {S T : Set G} {a : CutAlgebra α} (h : S ⊆ T)
    (ha : EntrySupported S a) : EntrySupported T a :=
  ⟨fun hne => h (ha.1 hne),supported_mono h ha.2⟩

omit [Fintype ι] in
omit [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem matrixSupported_mono {S T : ι → ι → Set G} {M : Matrix ι ι (CutAlgebra α)}
    (h : ∀ i k, S i k ⊆ T i k) (hM : MatrixSupported S M) : MatrixSupported T M :=
  fun i k => entry_mono (h i k) (hM i k)

def PropagationSet (z : ι → EFin G) (r : ℝ) (i k : ι) : Set G :=
  {g | dist1 (z i) (translate g (z k)) ≤ r}

def Propagates (z : ι → EFin G) (r : ℝ) (M : Matrix ι ι (CutAlgebra α)) : Prop :=
  MatrixSupported (PropagationSet z r) M

omit [Fintype ι] in
theorem propagates_add {z : ι → EFin G} {r : ℝ} {M N : Matrix ι ι (CutAlgebra α)}
    (hM : Propagates z r M) (hN : Propagates z r N) : Propagates z r (M+N) :=
  matrixSupported_add hM hN

omit [Fintype ι] in
theorem propagates_sub {z : ι → EFin G} {r : ℝ} {M N : Matrix ι ι (CutAlgebra α)}
    (hM : Propagates z r M) (hN : Propagates z r N) : Propagates z r (M-N) :=
  sub_eq_add_neg M N ▸ matrixSupported_add hM (matrixSupported_neg hN)

omit [Fintype ι] in
omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem propagates_neg {z : ι → EFin G} {r : ℝ} {M : Matrix ι ι (CutAlgebra α)}
    (hM : Propagates z r M) : Propagates z r (-M) := matrixSupported_neg hM

theorem propagates_mul {z : ι → EFin G} {r s : ℝ} {M N : Matrix ι ι (CutAlgebra α)}
    (hM : Propagates z r M) (hN : Propagates z s N) : Propagates z (r+s) (M*N) := by
  refine matrixSupported_mul hM hN fun i k l g hg h hh => ?_
  change dist1 (z i) (translate g (z k)) ≤ r at hg
  change dist1 (z k) (translate h (z l)) ≤ s at hh
  change dist1 (z i) (translate (g * h) (z l)) ≤ r+s
  rw [translate_mul]
  calc
    _ ≤ dist1 (z i) (translate g (z k)) +
        dist1 (translate g (z k)) (translate g (translate h (z l))) := dist1_triangle _ _ _
    _ = dist1 (z i) (translate g (z k)) + dist1 (z k) (translate h (z l)) := by
      rw [dist1_translate]
    _ ≤ _ := add_le_add hg hh

omit [Fintype ι] in
omit [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem propagates_mono {z : ι → EFin G} {r s : ℝ} (h : r ≤ s)
    {M : Matrix ι ι (CutAlgebra α)} (hM : Propagates z r M) : Propagates z s M :=
  matrixSupported_mono (fun _ _ _ hg => hg.trans h) hM

omit [Fintype ι] in
theorem propagates_one [DecidableEq ι] (z : ι → EFin G) :
    Propagates z 0 (1 : Matrix ι ι (CutAlgebra α)) :=
  matrixSupported_one fun i => by simp [PropagationSet, translate_one, dist1_self]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem entry_smul {S : Set G} {a : CutAlgebra α} (c : ℂ)
    (ha : EntrySupported S a) : EntrySupported S (c • a) := by
  rw [EntrySupported,ofLp_smul,Unitization.fst_smul,Unitization.snd_smul]
  exact ⟨fun h => ha.1 (by intro h0; simp [h0] at h), supported_smul c ha.2⟩

omit [Fintype ι] in
omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem matrixSupported_smul {S : ι → ι → Set G} {M : Matrix ι ι (CutAlgebra α)}
    (c : ℂ) (hM : MatrixSupported S M) : MatrixSupported S (c • M) :=
  fun i k => entry_smul c (hM i k)

omit [Fintype ι] in
theorem propagates_diag [DecidableEq ι] (z : ι → EFin G) (D : ι → ℂ) :
    Propagates z 0 (Matrix.diagonal fun i => algebraMap ℂ (CutAlgebra α) (D i)) := by
  intro i k
  rw [Matrix.diagonal_apply]
  split
  · subst k
    rw [Algebra.algebraMap_eq_smul_one]
    exact entry_smul _ (entry_one (by simp [PropagationSet, translate_one,dist1_self]))
  · exact entry_zero _

section Involution

variable [StarRing A] [CStarRing A] [α.PreservesStar] [StarModule ℂ A]

theorem entry_star {S T : Set G} {a : CutAlgebra α}
    (hST : ∀ g ∈ S, g⁻¹ ∈ T) (ha : EntrySupported S a) : EntrySupported T (star a) := by
  rw [EntrySupported,unitizationStar_apply,Unitization.fst_star,Unitization.snd_star]
  refine ⟨fun h => by simpa using hST 1 (ha.1 (by simpa using h)),?_⟩
  intro g hg
  rw [CrossedProduct.star_apply, ha.2 g⁻¹ (fun h' => hg (by simpa using hST _ h'))]
  simp

omit [Fintype ι] in
theorem matrixSupported_star {S T : ι → ι → Set G} {M : Matrix ι ι (CutAlgebra α)}
    (hST : ∀ i k g, g ∈ S k i → g⁻¹ ∈ T i k) (hM : MatrixSupported S M) :
    MatrixSupported T Mᴴ := by
  intro i k
  exact entry_star (hST i k) (hM k i)

omit [Fintype ι] in
theorem propagates_star {z : ι → EFin G} {r : ℝ} {M : Matrix ι ι (CutAlgebra α)}
    (hM : Propagates z r M) : Propagates z r Mᴴ := by
  refine matrixSupported_star (fun i k g hg => ?_) hM
  change dist1 (z k) (translate g (z i)) ≤ r at hg
  change dist1 (z i) (translate g⁻¹ (z k)) ≤ r
  rw [dist1_comm,← dist1_translate g, ← translate_mul, mul_inv_cancel, translate_one]
  exact hg

end Involution

def Isolated {κ : Type*} (orig : ι → κ) (E : Set κ) (M : Matrix ι ι (CutAlgebra α)) : Prop :=
  ∀ i k, orig i ∈ E ∨ orig k ∈ E →
    (ofLp (M i k)).snd = 0 ∧ (orig i ≠ orig k → M i k = 0)

omit [Fintype ι] in
theorem isolated_zero {κ : Type*} (orig : ι → κ) (E : Set κ) :
    Isolated orig E (0 : Matrix ι ι (CutAlgebra α)) :=
  fun _ _ _ => ⟨rfl,fun _ => rfl⟩

omit [Fintype ι] in
theorem isolated_add {κ : Type*} {orig : ι → κ} {E : Set κ} {M N : Matrix ι ι (CutAlgebra α)}
    (hM : Isolated orig E M) (hN : Isolated orig E N) : Isolated orig E (M + N) := by
  intro i k h
  simp only [Matrix.add_apply,ofLp_add,Unitization.snd_add,hM i k h |>.1,
    hN i k h |>.1,add_zero,true_and]
  intro hne
  rw [(hM i k h).2 hne,(hN i k h).2 hne,add_zero]

omit [Fintype ι] in
theorem isolated_neg {κ : Type*} {orig : ι → κ} {E : Set κ} {M : Matrix ι ι (CutAlgebra α)}
    (hM : Isolated orig E M) : Isolated orig E (-M) := by
  intro i k h
  rw [Matrix.neg_apply,ofLp_neg,Unitization.snd_neg,(hM i k h).1,neg_zero]
  exact ⟨rfl,fun hne => by rw [(hM i k h).2 hne,neg_zero]⟩

theorem isolated_mul {κ : Type*} {orig : ι → κ} {E : Set κ} {M N : Matrix ι ι (CutAlgebra α)}
    (hM : Isolated orig E M) (hN : Isolated orig E N) : Isolated orig E (M * N) := by
  intro i k h
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x : CutAlgebra α => (ofLp x).snd = 0 ∧
    (orig i ≠ orig k → x = 0)) ?_ ?_ fun l _ => ?_
  · intro a b ha hb
    simp only [ofLp_add,Unitization.snd_add,ha.1,hb.1,add_zero,true_and]
    intro hn
    rw [ha.2 hn,hb.2 hn,add_zero]
  · exact ⟨rfl,fun _ => rfl⟩
  · rcases h with hi | hk
    · by_cases hl : orig i = orig l
      · have hli : orig l ∈ E := hl ▸ hi
        have hM' := hM i l (Or.inl hi)
        have hN' := hN l k (Or.inl hli)
        refine ⟨?_,fun hn => ?_⟩
        · rw [unitization_mul,Unitization.snd_mul,hM'.1,hN'.1]
          simp
        · rw [hN'.2 (fun he => hn (hl.trans he)),mul_zero]
      · rw [(hM i l (Or.inl hi)).2 hl,zero_mul]
        exact ⟨rfl,fun _ => rfl⟩
    · by_cases hl : orig l = orig k
      · have hlk : orig l ∈ E := hl.symm ▸ hk
        have hM' := hM i l (Or.inr hlk)
        have hN' := hN l k (Or.inr hk)
        refine ⟨?_,fun hn => ?_⟩
        · rw [unitization_mul,Unitization.snd_mul,hM'.1,hN'.1]
          simp
        · rw [hM'.2 (fun he => hn (he.trans hl)),zero_mul]
      · rw [(hN l k (Or.inr hk)).2 hl,mul_zero]
        exact ⟨rfl,fun _ => rfl⟩

omit [Fintype ι] in
theorem isolated_diag {κ : Type*} [DecidableEq ι] (orig : ι → κ) (E : Set κ) (d : ι → ℂ) :
    Isolated orig E (Matrix.diagonal fun i => algebraMap ℂ (CutAlgebra α) (d i)) := by
  intro i k _
  rw [Matrix.diagonal_apply]
  split
  · subst k
    exact ⟨rfl,fun h => (h rfl).elim⟩
  · exact ⟨rfl,fun _ => rfl⟩

omit [Fintype ι] in
theorem isolated_one {κ : Type*} [DecidableEq ι] (orig : ι → κ) (E : Set κ) :
    Isolated orig E (1 : Matrix ι ι (CutAlgebra α)) := by
  simpa using isolated_diag (α := α) orig E (fun _ => (1 : ℂ))

omit [Fintype ι] in
theorem isolated_smul {κ : Type*} {orig : ι → κ} {E : Set κ} {M : Matrix ι ι (CutAlgebra α)}
    (c : ℂ) (hM : Isolated orig E M) : Isolated orig E (c • M) := by
  intro i k h
  refine ⟨?_,?_⟩
  · rw [Matrix.smul_apply,ofLp_smul,Unitization.snd_smul,(hM i k h).1,smul_zero]
  · intro hne
    rw [Matrix.smul_apply,(hM i k h).2 hne,smul_zero]

omit [Fintype ι] in
theorem isolated_star {κ : Type*} [StarRing A] [CStarRing A] [α.PreservesStar] [StarModule ℂ A]
    {orig : ι → κ} {E : Set κ} {M : Matrix ι ι (CutAlgebra α)}
    (hM : Isolated orig E M) : Isolated orig E Mᴴ := by
  intro i k h
  refine ⟨?_,?_⟩
  · rw [Matrix.conjTranspose_apply,unitizationStar_apply,Unitization.snd_star,
      (hM k i h.symm).1,star_zero]
  · intro hn
    rw [Matrix.conjTranspose_apply,(hM k i h.symm).2 hn.symm,star_zero]

def isolatedSubring {κ : Type*} [DecidableEq ι] (orig : ι → κ) (E : Set κ) :
    Subring (Matrix ι ι (CutAlgebra α)) where
  carrier := {M | Isolated orig E M}
  one_mem' := isolated_one orig E
  zero_mem' := isolated_zero orig E
  mul_mem' := isolated_mul
  add_mem' := isolated_add
  neg_mem' := isolated_neg

omit [Fintype ι] in
theorem matchSet_one (z : ι → EFin G) {m : ℕ} (t : ℕ → ℝ) (i : ι) :
    (1 : G) ∈ MatchSet z (m := m) t i i := by
  intro j _ _
  ext g
  simp

omit [Fintype ι] in
theorem matchSet_mul {z : ι → EFin G} {m : ℕ} {t : ℕ → ℝ} {i k l : ι} {g h : G}
    (hg : g ∈ MatchSet z (m := m) t i k) (hh : h ∈ MatchSet z (m := m) t k l) :
    g * h ∈ MatchSet z (m := m) t i l := by
  intro j hj ht
  rw [hg j hj ht, hh j hj ht, Finset.map_map]
  congr 1
  ext a
  simp [mul_assoc]

def matchingSubring [DecidableEq ι] (z : ι → EFin G) {m : ℕ} (t : ℕ → ℝ) :
    Subring (Matrix ι ι (CutAlgebra α)) where
  carrier := {M | MatrixSupported (MatchSet z (m := m) t) M}
  zero_mem' := matrixSupported_zero _
  add_mem' := matrixSupported_add
  neg_mem' := matrixSupported_neg
  one_mem' := matrixSupported_one (matchSet_one z t)
  mul_mem' hM hN := matrixSupported_mul hM hN fun _ _ _ _ hg _ hh => matchSet_mul hg hh

theorem entry_isClosed (S : Set G) : IsClosed {a : CutAlgebra α | EntrySupported S a} := by
  have hfst : Continuous fun a : CutAlgebra α => (ofLp a).fst :=
    continuous_fst.comp ((homeomorphProd 1 ℂ (CrossedProduct α)).continuous.comp
      (uniformEquiv_unitization_addEquiv_prod ℂ (CrossedProduct α)).continuous)
  have hsnd : Continuous fun a : CutAlgebra α => (ofLp a).snd :=
    continuous_snd.comp ((homeomorphProd 1 ℂ (CrossedProduct α)).continuous.comp
      (uniformEquiv_unitization_addEquiv_prod ℂ (CrossedProduct α)).continuous)
  simp only [EntrySupported, Supported, Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter
  · by_cases h : (1 : G) ∈ S
    · simp [h]
    · simpa [h] using isClosed_eq hfst continuous_const
  · refine isClosed_iInter fun g => isClosed_iInter fun _ => ?_
    exact isClosed_eq ((CrossedProduct.continuous_eval g).comp hsnd) continuous_const

theorem matchingSubring_closed [DecidableEq ι] (z : ι → EFin G) {m : ℕ} (t : ℕ → ℝ) :
    IsClosed (matchingSubring (α := α) z (m := m) t).carrier := by
  change IsClosed {M : Matrix ι ι (CutAlgebra α) | MatrixSupported (MatchSet z (m := m) t) M}
  simp only [MatrixSupported,Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro k
  change IsClosed ((fun M : Matrix ι ι (CutAlgebra α) => M i k) ⁻¹'
    {a : CutAlgebra α | EntrySupported (MatchSet z (m := m) t i k) a})
  exact (entry_isClosed _).preimage (continuous_apply_apply i k)

theorem isolatedSubring_closed {κ : Type*} [DecidableEq ι] (orig : ι → κ) (E : Set κ) :
    IsClosed (isolatedSubring (α := α) orig E).carrier := by
  have hsnd : Continuous fun a : CutAlgebra α => (ofLp a).snd :=
    continuous_snd.comp ((homeomorphProd 1 ℂ (CrossedProduct α)).continuous.comp
      (uniformEquiv_unitization_addEquiv_prod ℂ (CrossedProduct α)).continuous)
  change IsClosed {M : Matrix ι ι (CutAlgebra α) | Isolated orig E M}
  simp only [Isolated,Set.ofPred_forall,Set.ofPred_and]
  refine isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun (_ : orig i ∈ E ∨ orig k ∈ E) => ?_
  apply IsClosed.inter
  · exact isClosed_eq (hsnd.comp (continuous_apply_apply i k)) continuous_const
  · refine isClosed_iInter fun (_ : orig i ≠ orig k) => ?_
    change IsClosed ((fun M : Matrix ι ι (CutAlgebra α) => M i k) ⁻¹'
      ({0} : Set (CutAlgebra α)))
    exact isClosed_singleton.preimage (continuous_apply_apply i k)

omit [Fintype ι] in
theorem window_to_match {κ : Type*} {orig : ι → κ} {z : κ → EFin G}
    {m : ℕ} {t : ℕ → ℝ} {r : ℝ} {M : Matrix ι ι (CutAlgebra α)}
    (hprop : Propagates (fun i => z (orig i)) r M) (hr : r < delta m / m)
    (hiso : ∀ j ∈ Finset.Icc 1 m,
      Isolated orig {i | 3 * delta m ≤ |t j - gap (z i) j|} M) :
    MatrixSupported (MatchSet (fun i => z (orig i)) (m := m) t) M := by
  intro i k
  refine ⟨fun hne => ?_,fun g hg => ?_⟩
  · intro j hj ht
    by_cases hw : |t j - gap (z (orig i)) j| < 3 * delta m
    · have hclose := (hprop i k).1 hne
      exact matching_topSets _ _ 1 hj _ ht hw (hclose.trans_lt hr)
    · have hi : orig i ∈ {i | 3 * delta m ≤ |t j - gap (z i) j|} := le_of_not_gt hw
      have heq : orig i = orig k := by
        by_contra hn
        exact hne (by rw [(hiso j hj i k (Or.inl hi)).2 hn]; rfl)
      change topSet (z (orig i)) j =
        (topSet (z (orig k)) j).map (MulAction.toPerm (1 : G)).toEmbedding
      rw [heq]
      ext g
      simp
  · by_contra hne
    apply hg
    intro j hj ht
    have hw : |t j - gap (z (orig i)) j| < 3 * delta m := by
      by_contra! h'
      exact hne (by rw [(hiso j hj i k (Or.inl h')).1]; rfl)
    have hclose : g ∈ PropagationSet (fun i => z (orig i)) r i k := by
      by_contra h'
      exact hne ((hprop i k).2 _ h')
    exact matching_topSets _ _ _ hj _ ht hw (hclose.trans_lt hr)

end Novikov.Cut
