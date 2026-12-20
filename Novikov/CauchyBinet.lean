module

public import Novikov.RowIndex

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Matrix Finset
open scoped BigOperators

variable {n k : ℕ}

def chosenMinorLeft (A : Matrix (Fin k) (Fin n) ℝ) (I : Finset (Fin n)) (h : I.card=k) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => A i (I.orderEmbOfFin h j)

def chosenMinorRight (B : Matrix (Fin n) (Fin k) ℝ) (I : Finset (Fin n)) (h : I.card=k) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => B (I.orderEmbOfFin h i) j

theorem det_rect_expansion (A : Matrix (Fin k) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) :
    (A*B).det = ∑ f : Fin k → Fin n, (∏ j, B (f j) j) *
      (Matrix.of fun i j : Fin k => A i (f j)).det := by
  classical
  rw [← Matrix.det_transpose]
  let D : (Fin k → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ := Matrix.detRowAlternating
  have he : (A*B)ᵀ = Matrix.of (fun j => ∑ s : Fin n, B s j • (fun i : Fin k => A i s)) := by
    ext i j
    simp [Matrix.mul_apply,mul_comm,Finset.sum_apply]
  rw [he]
  change D.toMultilinearMap (fun j => ∑ s : Fin n, B s j • (fun i : Fin k => A i s)) = _
  rw [D.toMultilinearMap.map_sum (fun j s => B s j • (fun i : Fin k => A i s))]
  apply Finset.sum_congr rfl
  intro f _
  have H := D.toMultilinearMap.map_smul_univ (fun j => B (f j) j)
    (fun j i => A i (f j))
  change D.toMultilinearMap (fun j => B (f j) j • (fun i => A i (f j))) = _ 
  rw [H]
  change (∏ j, B (f j) j) • (Matrix.of fun j i : Fin k => A i (f j)).det = _
  rw [show Matrix.of (fun j i : Fin k => A i (f j)) =
      (Matrix.of fun i j : Fin k => A i (f j))ᵀ from rfl,Matrix.det_transpose,smul_eq_mul]

def injectionFinset (k n : ℕ) : Finset (Fin k → Fin n) :=
  Finset.univ.filter Function.Injective

theorem det_rect_injection_expansion (A : Matrix (Fin k) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) :
    (A*B).det = ∑ f ∈ injectionFinset k n, (∏ j, B (f j) j) *
      (Matrix.of fun i j : Fin k => A i (f j)).det := by
  classical
  rw [det_rect_expansion]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro f _ hf
  have hn : ¬ Function.Injective f := by simpa [injectionFinset] using hf
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hn
  rw [Matrix.det_zero_of_column_eq hne (fun r => by simp [he]),mul_zero]

def injectionImage (f : Fin k → Fin n) : Finset (Fin n) := Finset.univ.image f

theorem injectionImage_card {f : Fin k → Fin n} (h : Function.Injective f) :
    (injectionImage f).card=k := by
  simp [injectionImage,Finset.card_image_of_injective _ h]

def permutationOfImage (I : Finset (Fin n)) (hI : I.card=k)
    (f : Fin k → Fin n) (hf : Function.Injective f) (himage : injectionImage f = I) :
    Equiv.Perm (Fin k) :=
  (Equiv.ofBijective (fun j => (⟨f j, by rw [← himage]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ : I))
    ⟨fun i j h => hf (congrArg Subtype.val h), by
      intro x
      have hx : x.val ∈ injectionImage f := himage.symm ▸ x.property
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hx
      exact ⟨j,Subtype.ext hj⟩⟩).trans (I.orderIsoOfFin hI).toEquiv.symm

theorem permutationOfImage_spec (I : Finset (Fin n)) (hI : I.card=k)
    (f : Fin k → Fin n) (hf : Function.Injective f) (himage : injectionImage f=I) (j : Fin k) :
    I.orderEmbOfFin hI (permutationOfImage I hI f hf himage j) = f j := by
  change (I.orderIsoOfFin hI ((I.orderIsoOfFin hI).symm ⟨f j,_⟩)).val = _
  simp

theorem injectionImage_permutation (I : Finset (Fin n)) (hI : I.card=k) (σ : Equiv.Perm (Fin k)) :
    injectionImage (I.orderEmbOfFin hI ∘ σ) = I := by
  ext x
  constructor
  · rintro hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact I.orderEmbOfFin_mem hI (σ j)
  · intro hx
    obtain ⟨j,hj⟩ := (I.orderIsoOfFin hI).surjective ⟨x,hx⟩
    exact Finset.mem_image.mpr ⟨σ.symm j,Finset.mem_univ _,by
      change I.orderEmbOfFin hI (σ (σ.symm j))=x
      rw [σ.apply_symm_apply]
      exact congrArg Subtype.val hj⟩

theorem det_rect_fiber (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ)
    (I : Finset (Fin n)) (hI : I.card=k) :
    (∑ f ∈ (injectionFinset k n).filter (fun f => injectionImage f=I),
      (∏ j, B (f j) j) * (Matrix.of fun i j : Fin k => A i (f j)).det) =
    (chosenMinorLeft A I hI).det * (chosenMinorRight B I hI).det := by
  classical
  let e (σ : Equiv.Perm (Fin k)) : Fin k → Fin n := I.orderEmbOfFin hI ∘ σ
  have hm (σ : Equiv.Perm (Fin k)) : e σ ∈ (injectionFinset k n).filter (fun f => injectionImage f=I) := by
    simp [injectionFinset,e,(I.orderEmbOfFin hI).injective.comp σ.injective,injectionImage_permutation]
  have hi : Function.Injective e := by
    intro σ τ h
    apply Equiv.ext
    intro j
    exact (I.orderEmbOfFin hI).injective (congrFun h j)
  have hs (f : Fin k → Fin n) (hf : f ∈ (injectionFinset k n).filter (fun f => injectionImage f=I)) :
      ∃ σ, e σ = f := by
    have hh := Finset.mem_filter.mp hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hh.1).2
    exact ⟨permutationOfImage I hI f hinj hh.2,funext (permutationOfImage_spec _ _ _ _ _)⟩
  have he : (Finset.univ : Finset (Equiv.Perm (Fin k))).image e =
    (injectionFinset k n).filter (fun f => injectionImage f=I) := by
    ext f
    constructor
    · rintro hf
      obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hf
      exact hm σ
    · intro hf
      obtain ⟨σ,hσ⟩ := hs _ hf
      exact Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,hσ⟩
  rw [← he,Finset.sum_image hi.injOn,Matrix.det_apply (chosenMinorRight B I hI),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hdet : (Matrix.of fun i j : Fin k => A i (e σ j)).det =
      (Equiv.Perm.sign σ : ℤ) • (chosenMinorLeft A I hI).det := by
    rw [show Matrix.of (fun i j : Fin k => A i (e σ j)) =
      (chosenMinorLeft A I hI).submatrix id σ from rfl,Matrix.det_permute']
    simp
  rw [hdet]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
    simp [hs,chosenMinorRight,e] <;> ring

theorem det_rect_mul (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    (A*B).det = ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
      if hI : I.card=k then (chosenMinorLeft A I hI).det * (chosenMinorRight B I hI).det else 0 := by
  classical
  rw [det_rect_injection_expansion,← Finset.sum_fiberwise_of_maps_to
    (t := (Finset.univ : Finset (Fin n)).powerset)
    (fun f hf => Finset.mem_powerset.mpr (Finset.subset_univ (injectionImage f)))]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases hc : I.card=k
  · rw [dite_eq_left hc,det_rect_fiber _ _ _ hc]
  · rw [dite_eq_right hc]
    apply Finset.sum_eq_zero
    intro f hf
    have hh := Finset.mem_filter.mp hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hh.1).2
    exact False.elim (hc (hh.2 ▸ injectionImage_card hinj))

end Novikov.Sampling
