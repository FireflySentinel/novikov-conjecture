module

public import Novikov.PathIntegratedInterchange
public import Novikov.PathSlotAlgebra

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory Function
open scoped NNReal

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instRealPathIntegratedAlgebra : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem integrated_slot_linear {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : Side) (a : WordSlot)
    (ha : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m) (φ : Times m→ℝ)
    (T : ℝ) (hT : 0≤T) (hφ : ContinuousOn φ (orthant m)) (hSup : ∀ u∈orthant m,T<totalTime u→φ u=0)
    (x y : ChartTestValue G) (h : G) (L : List (ℝ × IntegratedWord m))
    (hL : ∀ q∈L,q.2.multiplier=φ)
    (he : ∀ u : Times m, ∀ g : Fin (m+1)→G,
      rawSlotBracket (R.connection τ) s a u g x y =
        (L.map fun q=>q.1*wordScalar (R.connection τ) q.2.word u g x y).sum) :
    let C := R.connection τ
    evaluateIntegratedWord C α p (slotBracketLeft s a ha φ) x y h -
      Novikov.IntegratedWords.paritySign a.letter • evaluateIntegratedWord C α p (slotBracketRight s a ha φ) x y h =
      (L.map fun q=>q.1 • evaluateIntegratedWord C α p q.2 x y h).sum := by
  dsimp only
  let C := R.connection τ
  let F := fun q : IntegratedWord m=>fun g=>wordFiber C α p q g x y h
  let E := fun q : IntegratedWord m=>evaluateIntegratedWord C α p q x y h
  let B := slotBracketLeft s a ha φ
  let Q := slotBracketRight s a ha φ
  have hg (q : IntegratedWord m) (hq : q.multiplier=φ) :
      Summable (F q) ∧ E q = ∑' g,F q g := by
    apply wordFiber_general_summable R τ α p q x y h T hT
    · simpa only [hq] using hφ
    · simpa only [hq] using hSup
  have hsum (J : List (ℝ × IntegratedWord m)) (hJ : ∀ q∈J,q.2.multiplier=φ) :
      Summable (fun g=>(J.map fun q=>q.1•F q.2 g).sum) ∧
      (J.map fun q=>q.1•E q.2).sum = ∑' g,(J.map fun q=>q.1•F q.2 g).sum := by
    induction J with
    | nil => simp
    | cons q J ih =>
      obtain ⟨hq,hqe⟩ := hg q.2 (hJ q (by simp))
      obtain ⟨hJ',hJe⟩ := ih (fun r hr=>hJ r (List.mem_cons_of_mem _ hr))
      refine ⟨(hq.const_smul q.1).add hJ',?_⟩
      simp only [List.map_cons,List.sum_cons]
      rw [hqe,hJe,← hq.tsum_const_smul q.1,(hq.const_smul q.1).tsum_add hJ']
  have hint (g : Fin (m+1)→G) (J : List (ℝ × IntegratedWord m)) (hJ : ∀ q∈J,q.2.multiplier=φ) :
      IntegrableOn (fun u=>φ u*(J.map fun q=>q.1*wordScalar C q.2.word u g x y).sum) (orthant m) ∧
      (((∫ u in orthant m, φ u*(J.map fun q=>q.1*wordScalar C q.2.word u g x y).sum):ℝ):ℂ) • coefficientAt α p (List.ofFn g) h =
        (J.map fun q=>q.1•F q.2 g).sum := by
    induction J with
    | nil => simp
    | cons q J ih =>
      obtain ⟨hJ',hJe⟩ := ih (fun r hr=>hJ r (List.mem_cons_of_mem _ hr))
      have hq := (timeMultiplier_integrable φ (fun u=>wordScalar C q.2.word u g x y) hφ
        (wordScalar_continuousOn _ _ _ _ _) T hSup).const_mul q.1
      simp only [List.map_cons,List.sum_cons,mul_add]
      simp_rw [mul_left_comm (φ _) q.1]
      refine ⟨hq.add hJ',?_⟩
      have he := integral_add hq hJ'
      change (∫ u in orthant m, q.1*(φ u*wordScalar C q.2.word u g x y)+
        φ u*(J.map fun r=>r.1*wordScalar C r.2.word u g x y).sum) = _ at he
      rw [he,integral_const_mul,Complex.ofReal_add,add_smul,hJe]
      change _ = q.1 • wordFiber C α p q.2 g x y h+_
      rw [wordFiber_eq,hJ q (by simp)]
      simp only [Complex.ofReal_mul,mul_smul]
      rfl
  obtain ⟨hB,hBe⟩ := hg B rfl
  obtain ⟨hQ,hQe⟩ := hg Q rfl
  change E B-Novikov.IntegratedWords.paritySign a.letter•E Q=_
  rw [hBe,hQe,(hsum L hL).2,← hQ.tsum_const_smul (Novikov.IntegratedWords.paritySign a.letter),← hB.tsum_sub (hQ.const_smul _)]
  apply tsum_congr
  intro g
  change wordFiber C α p B g x y h-Novikov.IntegratedWords.paritySign a.letter•wordFiber C α p Q g x y h=_
  rw [slotBracketFiber_eq _ α p _ a ha φ T hφ hSup g x y h]
  have hh : (fun u=>φ u*rawSlotBracket C s a u g x y) =
      fun u=>(φ u*(L.map fun q=>q.1*wordScalar C q.2.word u g x y).sum) :=
    funext fun u=>congrArg (fun z=>φ u*z) (he u g)
  rw [hh]
  exact (hint g L hL).2

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory
open scoped NNReal

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instRealPathIntegratedAlgebraSlot : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem integratedSlotBracket_zero {m : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : Side) (a : WordSlot)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=m) (φ : Times m→ℝ)
    (T : ℝ) (hT : 0≤T) (hφ : ContinuousOn φ (orthant m)) (hSup : ∀ u∈orthant m,T<totalTime u→φ u=0)
    (x y : ChartTestValue G) (h : G)
    (ha : a.letter.kind=.O ∨ s≠a.letter.side) :
    let C := R.connection τ
    evaluateIntegratedWord C α p (slotBracketLeft s a hlen φ) x y h -
      Novikov.IntegratedWords.paritySign a.letter • evaluateIntegratedWord C α p (slotBracketRight s a hlen φ) x y h = 0 := by
  have he (u : Times m) (g : Fin (m+1)→G) : rawSlotBracket (R.connection τ) s a u g x y=0 := by
    rcases ha with ha|hs
    · exact rawSlotBracket_zero_instant R τ s a (Or.inl ha) u g x y
    by_cases hD : a.letter.kind=.D
    · exact rawSlotBracket_zero_instant R τ s a (Or.inr ⟨hD,hs⟩) u g x y
    by_cases hO : a.letter.kind=.O
    · exact rawSlotBracket_zero_instant R τ s a (Or.inl hO) u g x y
    have hi : a.letter.kind.intervalCount=1 := by
      cases hk : a.letter.kind <;> simp_all [OperatorKind.intervalCount]
    have hm : 0 < m := by
      simp only [wordIntervals_append,show wordIntervals [a.letter]=1 from hi] at hlen
      omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    exact rawSlotBracket_zero_other R τ s a hs hi hlen u g x y
  simpa using integrated_slot_linear R τ α p s a hlen φ T hT hφ hSup x y h [] (by simp) (by simpa using he)

theorem integratedSlotBracket_K {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (a : WordSlot) (ha : a.letter.kind=.K)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1) (φ : Times (n+1)→ℝ)
    (T : ℝ) (hT : 0≤T) (hφ : ContinuousOn φ (orthant (n+1)))
    (hSup : ∀ u∈orthant (n+1),T<totalTime u→φ u=0) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    let hc : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
    let L : IntegratedWord (n+1) := ⟨slotIntervalWord a .L,(slotIntervalWord_length a .L hc).trans hlen,φ⟩
    evaluateIntegratedWord C α p (slotBracketLeft a.letter.side a hlen φ) x y h -
      Novikov.IntegratedWords.paritySign a.letter • evaluateIntegratedWord C α p (slotBracketRight a.letter.side a hlen φ) x y h =
      (if a.letter.side=.x then (-1:ℝ) else 1) • evaluateIntegratedWord C α p L x y h := by
  dsimp only
  have hc : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  let L : IntegratedWord (n+1) := ⟨slotIntervalWord a .L,(slotIntervalWord_length a .L hc).trans hlen,φ⟩
  let σ : ℝ := if a.letter.side=.x then -1 else 1
  simpa only [List.map_cons,List.map_nil,List.sum_singleton] using
    integrated_slot_linear R τ α p a.letter.side a hlen φ T hT hφ hSup x y h [(σ,L)]
      (by simp [L]) (by simpa only [List.map_cons,List.map_nil,List.sum_singleton] using rawSlotBracket_K R τ a ha hlen · · x y)

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Set MeasureTheory
open scoped NNReal

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instRealPathIntegratedAlgebraL : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem integratedSlotBracket_L {n : ℕ} (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (a : WordSlot) (ha : a.letter.kind=.L)
    (hlen : wordIntervals (a.leftWord++[a.letter]++a.rightWord)=n+1) (φ : Times (n+1)→ℝ)
    (T : ℝ) (hT : 0≤T) (hφ : ContinuousOn φ (orthant (n+1)))
    (hSup : ∀ u∈orthant (n+1),T<totalTime u→φ u=0) (x y : ChartTestValue G) (h : G) :
    let C := R.connection τ
    let hc : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
    let O := fun b=> (⟨slotCurvatureIntervalWord a a.letter.side .K b,
      (slotCurvatureIntervalWord_length a a.letter.side .K b hc).trans hlen,φ⟩ : IntegratedWord (n+1))
    let σ : ℝ := if a.letter.side=.x then -1 else 1
    evaluateIntegratedWord C α p (slotBracketLeft a.letter.side a hlen φ) x y h -
      Novikov.IntegratedWords.paritySign a.letter • evaluateIntegratedWord C α p (slotBracketRight a.letter.side a hlen φ) x y h =
      σ • evaluateIntegratedWord C α p (O true) x y h - σ • evaluateIntegratedWord C α p (O false) x y h := by
  dsimp only
  have hc : a.letter.kind.intervalCount=1 := by simp [ha,OperatorKind.intervalCount]
  let O := fun b=> (⟨slotCurvatureIntervalWord a a.letter.side .K b,
    (slotCurvatureIntervalWord_length a a.letter.side .K b hc).trans hlen,φ⟩ : IntegratedWord (n+1))
  let σ : ℝ := if a.letter.side=.x then -1 else 1
  have he := integrated_slot_linear R τ α p a.letter.side a hlen φ T hT hφ hSup x y h [(σ,O true),(-σ,O false)]
    (by simp [O]) (by
      intro u g
      rw [rawSlotBracket_L R τ a ha hlen u g x y]
      change σ*(_-_) = ([(σ,O true),(-σ,O false)].map fun q=>q.1*wordScalar (R.connection τ) q.2.word u g x y).sum
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,O]
      ring)
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,neg_smul,sub_eq_add_neg] using he

end Novikov.PathCalculus
