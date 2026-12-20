module

public import Novikov.IntegratedWords
public import Mathlib.Analysis.Calculus.TangentCone.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Set Filter
open scoped Topology

theorem orthant_uniqueDiff (m : ℕ) : UniqueDiffOn ℝ (orthant m) := by
  have he : orthant m = Set.pi Set.univ (fun _ : Fin m => Ici (0:ℝ)) := by ext u; simp [orthant]; rfl
  rw [he]
  apply UniqueDiffOn.pi
  intro i hi x hx
  exact (uniqueDiffWithinAt_Ici x).mono (Ici_subset_Ici.mpr hx)

theorem update_hasDerivAt {m : ℕ} (u : Times m) (i : Fin m) :
    HasDerivAt (fun t => Function.update u i t) (Pi.single i (1:ℝ)) (u i) := by
  classical
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : j = i
  · subst j; simpa using hasDerivAt_id' (u i)
  · simpa [Function.update_of_ne h,Pi.single_apply,h] using (hasDerivAt_const (u i) (u j))

theorem coordDeriv_fderivWithin {m : ℕ} (f : Times m → ℝ) (hf : DifferentiableOn ℝ f (orthant m))
    (i : Fin m) (u : Times m) (hu : u ∈ orthant m) :
    coordDeriv i f u = fderivWithin ℝ f (orthant m) u (Pi.single i (1:ℝ)) := by
  have hF := (hf u hu).hasFDerivWithinAt
  have hU := (update_hasDerivAt u i).hasDerivWithinAt (s := Ici 0)
  have hmaps : MapsTo (Function.update u i) (Ici 0) (orthant m) := by
    intro t ht j; by_cases h : j=i
    · subst j; simpa using ht
    · simpa [Function.update_of_ne h] using hu j
  have h := hF.comp_hasDerivWithinAt_of_eq (u i) hU hmaps (by simp)
  exact h.derivWithin ((uniqueDiffWithinAt_Ici (u i)).mono (Ici_subset_Ici.mpr (hu i)))

theorem coordDeriv_smooth {m : ℕ} (f : Times m → ℝ) (hf : ContDiffOn ℝ (⊤:ℕ∞) f (orthant m))
    (i : Fin m) : ContDiffOn ℝ (⊤:ℕ∞) (coordDeriv i f) (orthant m) := by
  have h := hf.fderivWithin (orthant_uniqueDiff m) (m := (⊤:ℕ∞)) (by simp)
  have h' := h.clm_apply (contDiffOn_const : ContDiffOn ℝ (⊤:ℕ∞) (fun _ : Times m => Pi.single i (1:ℝ)) (orthant m))
  exact h'.congr fun u hu => coordDeriv_fderivWithin f (hf.differentiableOn (by simp)) i u hu

theorem coordDerivs_smooth {m : ℕ} (f : Times m → ℝ) (hf : ContDiffOn ℝ (⊤:ℕ∞) f (orthant m))
    (l : List (Fin m)) : ContDiffOn ℝ (⊤:ℕ∞) (coordDerivs l f) (orthant m) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact coordDeriv_smooth _ ih i

theorem coordDeriv_support {m : ℕ} (f : Times m → ℝ) (T : ℝ)
    (hf : ∀ u ∈ orthant m, T < totalTime u → f u = 0) (i : Fin m) (u : Times m) (hu : u ∈ orthant m)
    (ht : T < totalTime u) : coordDeriv i f u = 0 := by
  have hE : (fun t => f (Function.update u i t)) =ᶠ[𝓝[Ici (0:ℝ)] (u i)] (fun _ => (0:ℝ)) := by
    have h1 : T-totalTime u+u i < u i := by linarith
    have h2 : ∀ᶠ t in 𝓝[Ici 0] (u i), T-totalTime u+u i < t := Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds h1)
    filter_upwards [self_mem_nhdsWithin,h2] with t ht0 htT
    apply hf
    · intro j; by_cases h : j=i
      · subst j; simpa using ht0
      · simpa [Function.update_of_ne h] using hu j
    · rw [totalTime_update]; linarith
  unfold coordDeriv
  rw [hE.derivWithin_eq_of_mem (hu i)]
  simp

theorem coordDerivs_support {m : ℕ} (f : Times m → ℝ) (T : ℝ)
    (hf : ∀ u ∈ orthant m, T < totalTime u → f u = 0) (l : List (Fin m)) (u : Times m) (hu : u ∈ orthant m)
    (ht : T < totalTime u) : coordDerivs l f u = 0 := by
  induction l generalizing u with
  | nil => exact hf u hu ht
  | cons i l ih => exact coordDeriv_support _ T ih i u hu ht

theorem coordDerivs_append {m : ℕ} (l k : List (Fin m)) (f : Times m → ℝ) :
    coordDerivs l (coordDerivs k f) = coordDerivs (l++k) f := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [coordDerivs,ih]

def differentiatedRaw (s : RawSeries) (l : (m : ℕ) → IntegratedWord m → List (Fin m)) : RawSeries := fun m =>
  (s m).map fun q => {q with multiplier := coordDerivs (l m q) q.multiplier}

theorem differentiatedRaw_admissible (s : RawSeries) (hs : IsAdmissible s)
    (l : (m : ℕ) → IntegratedWord m → List (Fin m)) (k : ℕ) (hl : ∀ m q, q ∈ s m → (l m q).length ≤ k) :
    IsAdmissible (differentiatedRaw s l) := by
  obtain ⟨T,c,C,hT,hC,hcount,hword⟩ := hs
  let B := fun j => 1 + ∑ i ∈ Finset.range (j+k+1), C i
  have hB (j i : ℕ) (hi : i ≤ j+k) : C i ≤ B j := by
    have h : C i ≤ ∑ x ∈ Finset.range (j+k+1), C x := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range.mpr (by omega))
    dsimp [B]; linarith
  refine ⟨T,c,B,hT,fun j => by dsimp [B]; have h := Finset.sum_nonneg (s:=Finset.range (j+k+1)) (fun i _ => hC i); linarith,?_,?_⟩
  · intro m j; simp only [differentiatedRaw,List.length_map]
    exact (hcount m j).trans (pow_le_pow_left₀ (hC j) (hB j j (by omega)) _)
  · intro m q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hshape,hsmooth,hsup,hbound⟩ := hword m r hr
    refine ⟨hshape,coordDerivs_smooth r.multiplier hsmooth _,coordDerivs_support r.multiplier T hsup _,?_⟩
    intro L u hu
    change |coordDerivs L (coordDerivs (l m r) r.multiplier) u| ≤ _
    rw [coordDerivs_append]
    exact (hbound _ u hu).trans (pow_le_pow_left₀ (hC _) (hB _ _ (by simp only [List.length_append]; have := hl m r hr; omega)) _)

end Novikov.IntegratedWords
