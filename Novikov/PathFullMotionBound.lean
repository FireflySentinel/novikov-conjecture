module

public import Novikov.ChartFacePullback
public import Novikov.PathTerminalBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Function
open scoped BigOperators

variable {G : Type*} [Group G]

theorem supportedOn_ins_outside {S : Finset ℤ} {f : Gr ℝ} (hf : supportedOn S f) {j : ℤ} (hj : j∉S) :
    Gr.ins j f = 0 := by
  ext I
  by_cases h : j∈I
  · simp [Gr.ins_apply,h]
  · have hh : ¬insert j I⊆S := fun q => hj (q (Finset.mem_insert_self _ _))
    simp [Gr.ins_apply,h,hf _ hh]

theorem supportedOn_interior {S : Finset ℤ} {f : Gr ℝ} (hf : supportedOn S f) (T : Finset ℤ) :
    supportedOn S (Gr.interior T f) := by
  intro I hi
  rw [Gr.interior_apply,Gr.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  by_cases h : j∈I
  · simp [Gr.ins_apply,h]
  · have hh : ¬insert j I⊆S := fun q => hi (fun k hk => q (Finset.mem_insert_of_mem hk))
    simp [Gr.ins_apply,h,hf _ hh]

theorem supportedOn_omitAxis_outside {S : Finset ℤ} {f : Gr ℝ} (hf : supportedOn S f) {j : ℤ} (hj : j∉S) :
    Gr.omitAxis j f=f := by
  ext I
  by_cases hi : j∈I
  · simp [Gr.omitAxis_apply,hi,hf I (fun q => hj (q hi))]
  · simp [Gr.omitAxis_apply,hi]

theorem motionVertical_zero_eq_full {n : ℕ} (f : LocalForm) (v : ℤ→ℝ)
    (a : Gr ℝ) (ha : supportedOn (chartAxes n) a)
    (h : f (update v (n:ℤ) 0) = a) :
    motionVertical (chartAxes n) (n:ℤ) f (update v (n:ℤ) 0) =
      -Gr.interior (chartAxes n) a := by
  unfold motionVertical horizontal
  simp only [moveCuts_zero,h]
  have hnot : (n:ℤ)∉chartAxes n := by simp [chartAxes]
  have hinter : Gr.interior (insert (n:ℤ) (chartAxes n)) a = Gr.interior (chartAxes n) a := by
    rw [Gr.interior_apply,Finset.sum_insert hnot,supportedOn_ins_outside ha hnot,zero_add,← Gr.interior_apply]
  rw [hinter]
  have hneg : Gr.omitAxis (n:ℤ) (-Gr.interior (chartAxes n) a) = -Gr.omitAxis (n:ℤ) (Gr.interior (chartAxes n) a) := by
    ext I; by_cases hi : (n:ℤ)∈I  <;> simp [Gr.omitAxis_apply,hi]
  rw [hneg,supportedOn_omitAxis_outside (supportedOn_interior ha _) hnot]

theorem regular_fullContractions_bound (R : RegularPathConnection G) :
    ∃ B : ℝ, 0 ≤ B  ∧  ∀ τ n labels (v : Fin n → ℝ), validCutCoordinates v → ∀ I,
      |Gr.interior (chartAxes n) ((R.connection τ).form n labels (cutCoordinates v)) I| ≤ B  ∧ 
      |Gr.interior (chartAxes n) (Gr.d ((R.connection τ).form n labels) (cutCoordinates v)) I| ≤ B := by
  obtain ⟨B,hB,h⟩ := R.uniformMotionDerivs 0
  obtain ⟨a,b,ha,hab,hb,hcompat⟩ := R.interiorSupport
  refine ⟨B,hB,?_⟩
  intro τ n labels v hv I
  let j : ℤ := n
  let f : ChartFamily G := (R.connection τ).form
  let w : Fin (n+1)→ℝ := Fin.snoc v 0
  have hw : validCutCoordinates w := by
    refine ⟨?_,?_⟩
    · intro i k hik
      induction k using Fin.lastCases with
      | last =>
        simp only [w,Fin.snoc_last]
        induction i using Fin.lastCases  <;> simp [hv.2]
      | cast k =>
        induction i using Fin.lastCases with
        | last =>
          change n≤k.val at hik
          exact (not_le_of_gt k.isLt hik).elim
        | cast i => simpa [w] using hv.1 (show i ≤ k by exact hik)
    · intro i
      induction i using Fin.lastCases  <;> simp [w,hv.2]
  have hs : chartSmooth f := fun n labels => Gr.GCD.oneForm ((R.connection τ).smooth n labels)
  have hnew : b  <  w (Fin.last n) := by simpa [w] using hb
  have hlabels : (fun i : Fin (n+1) => (Fin.snoc labels (1:G) : Fin (n+2)→G) i.castSucc) = labels := by funext i; simp
  have hcoords : cutCoordinates w = update (cutCoordinates v) j 0 := cutCoordinates_snoc_zero v
  have hbase : f n labels (cutCoordinates w) = f n labels (cutCoordinates v) := by
    apply R.finiteDependence τ
    intro i hi
    rw [hcoords,update_of_ne (show i ≠ j from fun e => by have := Finset.mem_Ico.mp hi; dsimp [j] at e; omega)]
  have hbaseD : Gr.d (f n labels) (cutCoordinates w) = Gr.d (f n labels) (cutCoordinates v) := by
    apply chartFiniteDependence_d (R.finiteDependence τ)
    intro i hi
    rw [hcoords,update_of_ne (show i ≠ j from fun e => by have := Finset.mem_Ico.mp hi; dsimp [j] at e; omega)]
  have hnewform : f (n+1) (Fin.snoc labels 1) (update (cutCoordinates v) j 0) = f n labels (cutCoordinates v) := by
    rw [← hcoords,← hbase]
    ext I
    have e := forgetLast_derivs f hs (R.finiteAxes τ) (R.finiteDependence τ) (hcompat τ) (Fin.snoc labels 1) I [] w hw hnew
    simpa [formCoordinateDerivs,hlabels] using e
  have hnewD : Gr.d (f (n+1) (Fin.snoc labels 1)) (update (cutCoordinates v) j 0) = Gr.d (f n labels) (cutCoordinates v) := by
    rw [← hcoords,← hbaseD]
    ext I
    have e := forgetLast_d_derivs f hs (R.finiteAxes τ) (R.finiteDependence τ) (hcompat τ) (Fin.snoc labels 1) I [] w hw hnew
    simpa [formCoordinateDerivs,hlabels] using e
  have H := h τ n labels v hv 0 le_rfl I [] rfl
  have hform := motionVertical_zero_eq_full _ _ _ (fun I hI => R.finiteAxes τ n labels (cutCoordinates v) I hI) hnewform
  have hD := motionVertical_zero_eq_full _ _ _
    (fun I hI => chartFiniteAxes_d (R.finiteAxes τ) (R.finiteDependence τ) n labels (cutCoordinates v) I hI) hnewD
  have hh := H.2.1
  change |motionVertical (chartAxes n) j (f (n+1) (Fin.snoc labels 1)) (update (cutCoordinates v) j 0) I| ≤ B at hh
  constructor
  · rw [hform] at hh
    simpa [Gr.neg_apply] using hh
  · have H' := h τ n labels v hv 0 le_rfl I [] rfl
    have hh := H'.2.2.2
    change |motionVertical (chartAxes n) j (Gr.d (f (n+1) (Fin.snoc labels 1))) (update (cutCoordinates v) j 0) I| ≤ B at hh
    rw [hD] at hh
    simpa [Gr.neg_apply] using hh

end Novikov.PathCalculus
