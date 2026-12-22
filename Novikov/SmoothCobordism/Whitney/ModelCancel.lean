module

public import Novikov.SmoothCobordism.Whitney.ModelPush
public import Novikov.SmoothCobordism.Whitney.AmbientIsotopy

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

theorem exists_isotopy_of_model {EV V Z₁ Z₂ : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV]
    [TopologicalSpace V] [T2Space V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [FiniteDimensional ℝ Z₁]
    [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [FiniteDimensional ℝ Z₂]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : whitneyDisc ⊆ U)
    {W : Set ((ℝ × ℝ) × Z₁ × Z₂)} (hW : ∀ z, z ∈ W ↔ z.1 ∈ U)
    {φ : (ℝ × ℝ) × Z₁ × Z₂ → V} {ψ : V → (ℝ × ℝ) × Z₁ × Z₂}
    (hφ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × Z₁ × Z₂) 𝓘(ℝ, EV) ∞ φ W)
    (hφo : IsOpen (φ '' W)) (hψ : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, (ℝ × ℝ) × Z₁ × Z₂) ∞ ψ (φ '' W))
    (hψφ : ∀ z ∈ W, ψ (φ z) = z) {A B : Set V}
    (hA : ∀ z ∈ W, φ z ∈ A ↔ z.1.2 = 0 ∧ z.2.2 = 0)
    (hB : ∀ z ∈ W, φ z ∈ B ↔ z.1.2 = 1 - z.1.1 ^ 2 ∧ z.2.1 = 0)
    {p q : V} (hp : φ ((-1, 0), 0, 0) = p) (hq : φ ((1, 0), 0, 0) = q) :
    ∃ F : Isotopy V V,
      F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EV) V) ∧
      F.slice 0 = Homeomorph.refl V ∧ IsCompact F.support ∧
      F.IsRel ((A ∩ B) \ {p, q}) ∧ F.slice 1 '' A ∩ B = (A ∩ B) \ {p, q} := by
  classical
  obtain ⟨m⟩ := nonempty_modelPush (Z₁ × Z₂) hU hD
  have hSW : m.support ⊆ W := fun z hz => (hW z).mpr (m.support_subset z hz)
  have hpreserve : ∀ (f g : (ℝ × ℝ) × Z₁ × Z₂ → (ℝ × ℝ) × Z₁ × Z₂), (∀ z, g (f z) = z) →
      (∀ z, z ∉ m.support → f z = z) → (∀ z, z ∉ m.support → g z = z) →
      ∀ z ∈ W, f z ∈ W := by
    intro f g hgf hf hg z hz
    by_contra hfz
    have h1 : f z ∉ m.support := fun h => hfz (hSW h)
    have h2 := hgf z
    rw [hg _ h1] at h2
    exact hfz (h2.symm ▸ hz)
  have hpull_fix : ∀ t z, z ∉ m.support → m.pull t z = z := by
    intro t z hz
    conv_lhs => rw [← m.push_of_notMem t z hz]
    exact m.pull_push t z
  have hpushW : ∀ t, ∀ z ∈ W, m.push t z ∈ W := fun t =>
    hpreserve _ _ (m.pull_push t) (m.push_of_notMem t) (hpull_fix t)
  have hpullW : ∀ t, ∀ z ∈ W, m.pull t z ∈ W := fun t =>
    hpreserve _ _ (m.push_pull t) (hpull_fix t) (m.push_of_notMem t)
  have hφψ : ∀ v ∈ φ '' W, φ (ψ v) = v ∧ ψ v ∈ W := by
    rintro v ⟨z, hz, rfl⟩
    rw [hψφ z hz]
    exact ⟨rfl, hz⟩
  have hKc : IsCompact (φ '' m.support) :=
    m.isCompact_support.image_of_continuousOn (hφ.continuousOn.mono hSW)
  set conj : (ℝ → (ℝ × ℝ) × Z₁ × Z₂ → (ℝ × ℝ) × Z₁ × Z₂) → ℝ → V → V :=
    fun f t v => if v ∈ φ '' W then φ (f t (ψ v)) else v with hconj
  have hsmooth : ∀ f : ℝ → (ℝ × ℝ) × Z₁ × Z₂ → (ℝ × ℝ) × Z₁ × Z₂, ContDiff ℝ ∞ (uncurry f) →
      (∀ t z, z ∉ m.support → f t z = z) → (∀ t, ∀ z ∈ W, f t z ∈ W) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EV)) 𝓘(ℝ, EV) ∞ (uncurry (conj f)) := by
    intro f hf hfix hfW x
    by_cases hx : x.2 ∈ φ '' W
    · have hn : ∀ᶠ y in 𝓝 x, y.2 ∈ φ '' W :=
        continuous_snd.continuousAt.preimage_mem_nhds (hφo.mem_nhds hx)
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EV)) 𝓘(ℝ, (ℝ × ℝ) × Z₁ × Z₂) ∞
          (fun y : ℝ × V => ψ y.2) x :=
        (hψ.contMDiffAt (hφo.mem_nhds hx)).comp x contMDiffAt_snd
      have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EV)) 𝓘(ℝ, (ℝ × ℝ) × Z₁ × Z₂) ∞
          (fun y : ℝ × V => f y.1 (ψ y.2)) x := by
        have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EV))
            𝓘(ℝ, ℝ × (ℝ × ℝ) × Z₁ × Z₂) ∞ (fun y : ℝ × V => (y.1, ψ y.2)) x :=
          contMDiffAt_fst.prodMk_space h1
        exact hf.contMDiff.contMDiffAt.comp x h3
      have hW' : W ∈ 𝓝 (f x.1 (ψ x.2)) := by
        have hWo : IsOpen W := by
          have : W = Prod.fst ⁻¹' U := Set.ext hW
          rw [this]
          exact hU.preimage continuous_fst
        exact hWo.mem_nhds (hfW _ _ (hφψ _ hx).2)
      have h4 := (hφ.contMDiffAt hW').comp x h2
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [hn] with y hy
      change conj f y.1 y.2 = φ (f y.1 (ψ y.2))
      simp only [hconj, ite_eq_left hy]
    · have hx' : x.2 ∉ φ '' m.support := fun h => hx (image_mono hSW h)
      have hn : ∀ᶠ y in 𝓝 x, y.2 ∉ φ '' m.support :=
        continuous_snd.continuousAt.preimage_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds hx')
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [hn] with y hy
      change conj f y.1 y.2 = y.2
      simp only [hconj]
      split_ifs with h
      · have h1 : ψ y.2 ∉ m.support := fun hs => hy ⟨_, hs, (hφψ _ h).1⟩
        rw [hfix _ _ h1, (hφψ _ h).1]
      · rfl
  have hinv : ∀ f g : ℝ → (ℝ × ℝ) × Z₁ × Z₂ → (ℝ × ℝ) × Z₁ × Z₂, (∀ t z, g t (f t z) = z) →
      (∀ t, ∀ z ∈ W, f t z ∈ W) → ∀ t v, conj g t (conj f t v) = v := by
    intro f g hgf hfW t v
    by_cases hv : v ∈ φ '' W
    · have h1 : f t (ψ v) ∈ W := hfW _ _ (hφψ _ hv).2
      have h2 : φ (f t (ψ v)) ∈ φ '' W := mem_image_of_mem _ h1
      simp only [hconj, ite_eq_left hv, ite_eq_left h2, hψφ _ h1, hgf, (hφψ _ hv).1]
    · simp only [hconj, ite_eq_right hv]
  have hfix : ∀ (t : ℝ) (v : V), v ∉ φ '' m.support → conj m.push t v = v := by
    intro t v hv
    simp only [hconj]
    split_ifs with h
    · have h1 : ψ v ∉ m.support := fun hs => hv ⟨_, hs, (hφψ _ h).1⟩
      rw [m.push_of_notMem _ _ h1, (hφψ _ h).1]
    · rfl
  have h0 : ∀ v, conj m.push 0 v = v := by
    intro v
    simp only [hconj]
    split_ifs with h
    · rw [m.push_zero]
      exact (hφψ _ h).1
    · rfl
  obtain ⟨F, hFs, hF0, hFc, -, hFrel, hF1⟩ :=
    Isotopy.exists_of_inverse (I := 𝓘(ℝ, EV)) (Φ := conj m.push) (Ψ := conj m.pull)
      (hsmooth m.push m.contDiff_push m.push_of_notMem hpushW)
      (hsmooth m.pull m.contDiff_pull hpull_fix hpullW)
      (hinv m.push m.pull m.pull_push hpushW) (hinv m.pull m.push m.push_pull hpullW) h0 hKc hfix
  have hpw : ((-1, 0), 0, 0) ∈ W := (hW _).mpr (hD ⟨le_rfl, by norm_num⟩)
  have hqw : ((1, 0), 0, 0) ∈ W := (hW _).mpr (hD ⟨le_rfl, by norm_num⟩)
  have hinter : ∀ z ∈ W, φ z ∈ A → φ z ∈ B → φ z = p ∨ φ z = q := by
    rintro ⟨⟨x, y⟩, z₁, z₂⟩ hz hzA hzB
    obtain ⟨hy, h2⟩ := (hA _ hz).mp hzA
    obtain ⟨hx, h1⟩ := (hB _ hz).mp hzB
    dsimp only at hy h2 hx h1
    subst hy h1 h2
    have h3 : (x - 1) * (x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h3 with h | h
    · rw [show x = 1 by linarith]
      exact Or.inr hq
    · rw [show x = -1 by linarith]
      exact Or.inl hp
  have hpq : p ∈ A ∩ B ∧ q ∈ A ∩ B := by
    refine ⟨⟨hp ▸ (hA _ hpw).mpr ⟨rfl, rfl⟩, hp ▸ (hB _ hpw).mpr ⟨by norm_num, rfl⟩⟩,
      ⟨hq ▸ (hA _ hqw).mpr ⟨rfl, rfl⟩, hq ▸ (hB _ hqw).mpr ⟨by norm_num, rfl⟩⟩⟩
  have hout : Disjoint ((A ∩ B) \ {p, q}) (φ '' m.support) := by
    refine disjoint_left.mpr ?_
    rintro v ⟨⟨hvA, hvB⟩, hv⟩ ⟨z, hz, rfl⟩
    exact hv (hinter z (hSW hz) hvA hvB)
  have himage : ∀ v, v ∈ φ '' W → v ∈ A → conj m.push 1 v ∉ B := by
    rintro v ⟨z, hz, rfl⟩ hvA hvB
    have h1 : conj m.push 1 (φ z) = φ (m.push 1 z) := by
      simp only [hconj, ite_eq_left (mem_image_of_mem φ hz), hψφ _ hz]
    rw [h1] at hvB
    obtain ⟨hy, h2⟩ := (hA _ hz).mp hvA
    obtain ⟨hb, h3⟩ := (hB _ (hpushW _ _ hz)).mp hvB
    rw [m.snd_push] at h3
    obtain ⟨⟨x, y⟩, z₁, z₂⟩ := z
    dsimp only at hy h2 h3
    subst hy h2 h3
    have h4 := m.fst_fst_push 1 ((x, 0), 0)
    change (m.push 1 ((x, 0), 0)).1.2 = 1 - (m.push 1 ((x, 0), 0)).1.1 ^ 2 at hb
    rw [h4] at hb
    exact m.push_one_ne x hb
  have hoff : ∀ v, v ∉ φ '' W → conj m.push 1 v = v := fun v hv => by
    simp only [hconj, ite_eq_right hv]
  have hmem : ∀ v, v ∈ φ '' W → conj m.push 1 v ∈ φ '' W := by
    rintro v ⟨z, hz, rfl⟩
    simp only [hconj, ite_eq_left (mem_image_of_mem φ hz), hψφ _ hz]
    exact mem_image_of_mem _ (hpushW _ _ hz)
  refine ⟨F, hFs, hF0, hFc, hFrel _ hout, ?_⟩
  ext v
  constructor
  · rintro ⟨⟨u, huA, rfl⟩, hvB⟩
    rw [hF1] at hvB ⊢
    by_cases hu : u ∈ φ '' W
    · exact absurd hvB (himage u hu huA)
    · rw [hoff u hu] at hvB ⊢
      refine ⟨⟨huA, hvB⟩, ?_⟩
      rintro (rfl | rfl)
      · exact hu ⟨_, hpw, hp⟩
      · exact hu ⟨_, hqw, hq⟩
  · rintro ⟨⟨hvA, hvB⟩, hv⟩
    have hnW : v ∉ φ '' W := by
      rintro ⟨z, hz, rfl⟩
      exact hv (hinter z hz hvA hvB)
    exact ⟨⟨v, hvA, (hF1 v).trans (hoff v hnW)⟩, hvB⟩

end Novikov.SmoothCobordism.Whitney
