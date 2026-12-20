module

public import Novikov.ScorePositionField
public import Novikov.Curvature.ConnectionExteriorBound

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {G A : Type*} [Group G] [Fintype A] [DecidableEq G]

theorem scoreWordMetric_ballCard (P : Group.Generators G A) (r : ℝ) (S : Finset G) (g : S) :
    let := P.normedGroup
    (Finset.univ.filter fun h : S=>dist g h<r).card ≤ (scoreWordBall P ⌈r⌉₊).card := by
  classical
  let := P.normedGroup
  apply Finset.card_le_card_of_injOn (fun h : S=>(g:G)⁻¹*(h:G))
  · intro h hh
    have hd : dist g h < r := (Finset.mem_filter.mp hh).2
    change (P.wordLength ((g:G)⁻¹*(h:G)):ℝ)<r at hd
    exact (scoreWordBall_mem P _ _).mpr (by exact_mod_cast hd.le.trans (Nat.le_ceil r))
  · intro a ha b hb hab
    exact Subtype.ext (mul_left_cancel hab)

theorem scoreConnection_curvatureExteriorLimit_fixed (P : Group.Generators G A)
    [MeasurableSpace G] [MeasurableSingletonClass G] (c : ℝ)
    (hrow : ∀ r : ℝ, 1≤r → ∀ (S : Finset G) (j : S), letI := P.normedGroup; ∑ i : S,scoreKernel r i j≤Real.exp (c*r)) :
    ∃ Cext : ℝ, 0≤Cext ∧ ∀ η : ℝ, ∀ hη0 : 0<η, ∀ hη1 : η≤1/1000,
      ∀ ε : ℝ,0<ε → ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ hL : (1:ℝ)≤L, ∃ hn : (0:ℝ)<n, ∃ J : ℕ, ∃ hJ : dyadicRadius L n J≤1/32,
        (1/64:ℝ)<dyadicRadius L n J ∧
        let := P.normedGroup
        let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
        ∀ {d k : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ (τ : Set.Icc (0:ℝ) 1)
        (idx : ℤ→Fin d) (I : Finset ℤ), I.card=2*k → (∀ i∈I,((idx i).val:ℤ)=i) → ∀ s : Fin k→ℝ,
        |(List.ofFn fun a => Gr.d ((p.connection τ).form d b) (fun i=>cutCoordinates v i-s a)).prod I| ≤
          (Cext*ε*(n:ℝ)^(3/4:ℝ)*(I.card:ℝ)^(1/4:ℝ))^I.card * ∏ i∈I, (1+dist (b (idx i).castSucc) (b (idx i).succ)) := by
  let N (L : ℕ) := (scoreWordBall P ⌈4*(L:ℝ)^2⌉₊).card
  obtain ⟨C,hCG,hC,hbound⟩ := chartCurvatureExteriorLimit_fixed c scorePositionRadius scorePositionRadius_pos (scorePositionRadius_le.trans (by norm_num))
  refine ⟨C,hC,?_⟩
  intro η hη0 hη1 ε hε
  filter_upwards [hbound η hη0 hη1 ε hε N,eventually_ge_atTop 1] with L hL hL1
  filter_upwards [hL,eventually_ge_atTop 1] with n hn hn1
  obtain ⟨J,hJ0,hJ,h⟩ := hn
  have hL' : (1:ℝ)≤L := by exact_mod_cast hL1
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  refine ⟨hL',hn',J,hJ,hJ0,?_⟩
  let := P.normedGroup
  let p := CurvatureParameters.ofScore P c L n hL' hn' η hη0 hη1 J hJ
  dsimp only
  intro d k b v hv τ idx I hI hidx s
  let S := p.siteSet b
  have hrow' (j : S) : ∑ i : S,scoreMatrix ((L:ℝ)^2) i j≤Real.exp (c*(L:ℝ)^2) := hrow _ (by nlinarith) S j
  have hball (g : S) : (Finset.univ.filter fun h : S=>dist g h<4*(L:ℝ)^2).card≤N L := scoreWordMetric_ballCard P _ S g
  obtain ⟨hη,hlam,hE⟩ := h S hrow' hball
  have ht : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
  have E := hE (p.siteLabels b) v hv idx I hI s τ ht
  rw [p.connection_curvature_time_product τ b (cutCoordinates v) s I idx hidx]
  unfold CurvatureParameters.absoluteCurvatureEntry
  simp only [cutCoordinates_axis]
  exact E

theorem scoreConnection_curvatureExteriorLimit (P : Group.Generators G A)
    [MeasurableSpace G] [MeasurableSingletonClass G] :
    ∃ c Cext : ℝ, 0<c ∧ 0≤Cext ∧ ∀ η : ℝ, ∀ hη0 : 0<η, ∀ hη1 : η≤1/1000,
      ∀ ε : ℝ,0<ε → ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ hL : (1:ℝ)≤L, ∃ hn : (0:ℝ)<n, ∃ J : ℕ, ∃ hJ : dyadicRadius L n J≤1/32,
        (1/64:ℝ)<dyadicRadius L n J ∧
        let := P.normedGroup
        let p := CurvatureParameters.ofScore P c L n hL hn η hη0 hη1 J hJ
        ∀ {d k : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ (τ : Set.Icc (0:ℝ) 1)
        (idx : ℤ→Fin d) (I : Finset ℤ), I.card=2*k → (∀ i∈I,((idx i).val:ℤ)=i) → ∀ s : Fin k→ℝ,
        |(List.ofFn fun a => Gr.d ((p.connection τ).form d b) (fun i=>cutCoordinates v i-s a)).prod I| ≤
          (Cext*ε*(n:ℝ)^(3/4:ℝ)*(I.card:ℝ)^(1/4:ℝ))^I.card * ∏ i∈I, (1+dist (b (idx i).castSucc) (b (idx i).succ)) := by
  obtain ⟨c,hc,hrow⟩ := scoreWordMetric_row_bound P
  obtain ⟨C,hC,h⟩ := scoreConnection_curvatureExteriorLimit_fixed P c hrow
  exact ⟨c,C,hc,hC,h⟩

end
end Novikov
