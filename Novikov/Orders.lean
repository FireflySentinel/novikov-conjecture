module

public import Novikov.PathCore

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

variable {G : Type*} [Group G]

theorem rawX_prefixes (p : Path G) (b : G) (l : List (Interval G)) :
    rawX (p.translate b⁻¹) l = (p.concatenate Side.x (prefixes b l)).translate (total b l)⁻¹ := by
  induction l generalizing p b with
  | nil => rfl
  | cons i l ih =>
    simp only [rawX, prefixes, Path.concatenate_cons, total]
    have hh : (p.translate b⁻¹).appendOn Side.x i.side 1 i.length =
        (p.appendOn Side.x i.side b i.length).translate b⁻¹ := by
      rw [Path.translate_appendOn, inv_mul_cancel]
    rw [hh, Path.translate_translate, ← mul_inv_rev]
    exact ih _ _

theorem rawY_prefixes (p : Path G) (b : G) (l : List (Interval G)) :
    rawY b l p = (p.translate (total b l)).concatenate Side.y (prefixes b l).reverse := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih =>
    simp only [rawY, ih, Path.translate_appendOn, mul_one, Path.translate_concatenate,
      Path.translate_translate, prefixes, List.reverse_cons, Path.concatenate_append,
      Path.concatenate_cons, Path.concatenate_nil]
    rw [List.map_reverse, ← prefixes_mul, ← total_mul, total]

end Novikov.PathCalculus
