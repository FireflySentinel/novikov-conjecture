module

public import NovikovDefinitions.Orders

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

variable {G : Type*}

structure Chart (G : Type*) (n : ℕ) where
  labels : Fin (n+1) → G
  cuts : Fin n → ℝ
  ordered : Monotone cuts
  nonpos : ∀ i, cuts i ≤ 0

namespace Chart

variable {n : ℕ}

def cutIndex (v : Fin n → ℝ) (t : ℝ) : Fin (n+1) :=
  ⟨(Finset.univ.filter fun i => v i ≤ t).card, by
    have h := Finset.card_le_card (Finset.filter_subset (fun i => v i ≤ t) Finset.univ)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega⟩

def path (c : Chart G n) : Path G where
  value t := c.labels (cutIndex c.cuts t)
  step := by
    classical
    refine ⟨Finset.univ.image c.cuts, ?_⟩
    intro s t hst hc
    congr 1
    apply Fin.ext
    change (Finset.univ.filter (fun i => c.cuts i ≤ (s : ℝ))).card =
      (Finset.univ.filter (fun i => c.cuts i ≤ (t : ℝ))).card
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.trans hst
    · intro h
      by_contra! h'
      exact hc (c.cuts i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ⟨h', h⟩

def Interior (v : Fin n → ℝ) : Prop := StrictMono v ∧ ∀ i, -1 < v i ∧ v i < 0

end Chart

end Novikov.PathCalculus
