module

public import Novikov.ProductDomination
public import Novikov.ConcatIntegral

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords MeasureTheory Set Bost Filter
open scoped Classical

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  {α : IsometricAction ℂ G A} {l r : RawSeries}
  (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : CrossedProduct α)
  (x y : ChartTestValue G) (h : G)

theorem evaluateSeries_productIntegral (hp : p*p=p) (hl : IsAdmissible l) (hr : IsAdmissible r) :
    evaluateSeries (R.connection τ) α p (mulRaw l r) x y h =
      ∫ a, ∫ b, productIntegrand R τ p x y h (a,b) ∂wordMeasure G r ∂wordMeasure G l := by
  have hi := productIntegrand_integrable R τ p x y h hl hr
  rw [← integral_prod _ hi,integral_wordMeasure_prod_grouped hi,evaluateSeries_mulRaw_eq]
  refine tsum_congr fun m => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  exact (productWordFiberIntegral_of_expansion R τ p hp x y h hi ⟨m,z,j,j'⟩
    (fun _ _ _ _ => rfl)).symm

end Novikov.PathCalculus
