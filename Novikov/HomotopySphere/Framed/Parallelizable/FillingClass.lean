module

public import Novikov.HomotopySphere.Framed.Parallelizable.TubeEmbedding
public import Novikov.HomotopySphere.Framed.Parallelizable.NullHomotopic
public import Novikov.HomotopySphere.Framed.Parallelizable.Orient
public import Novikov.HomotopySphere.Framed.Cobordant.Embedding
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff unitInterval Topology.Homotopy RealInnerProductSpace

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization IsSmoothOpenEmbedding)

namespace Framed

theorem cls_pontryaginThomLoop_of_radius {n k : ℕ} [NeZero (n + k)] [Nonempty (Fin (n + k))]
    (M : OrientedHomotopySphere.{u} n) (V : CompactManifold.{u} (manifoldModel (n + 1)))
    [Nonempty V] {c : M.space × EuclideanHalfSpace 1 → V} {β : M.space → V}
    (hc0 : ∀ x, c (x, halfLine 0 le_rfl) = β x) {j₀ : M.space → Fin (n + k) → ℝ}
    {f : V → (Fin (n + k) → ℝ) × ℝ}
    (hfs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin (n + k) → ℝ) × ℝ) ∞ f)
    {δ : ℝ} (hδ : 0 < δ)
    (hfc : ∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ δ → f (c (x, s)) = (j₀ x, s.1 0))
    (hfcube : ∀ w, (f w).1 ∈ cubeInterior (n + k)) (hfI : ∀ w, (f w).2 ∈ Icc (0 : ℝ) 1)
    (hf0 : ∀ w, (f w).2 = 0 → w ∈ range β) (hf1 : ∀ w, (f w).2 ≠ 1)
    {δ' : ℝ} (hδ'0 : 0 < δ') {A₀ : M.space → (Fin k → ℝ) →L[ℝ] (Fin (n + k) → ℝ)}
    {A : V → (Fin k → ℝ) →L[ℝ] (Fin (n + k) → ℝ) × ℝ}
    (hAs : ContMDiff (manifoldModel (n + 1))
      𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin (n + k) → ℝ) × ℝ) ∞ A)
    (hcol : ∀ x (s : EuclideanHalfSpace 1) (v : Fin k → ℝ), s.1 0 ≤ 2 * δ' →
      f (c (x, s)) + A (c (x, s)) v = (j₀ x + A₀ x v, s.1 0))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hinj : InjOn (fun p => f p.1 + A p.1 p.2) (univ ×ˢ ball (0 : Fin k → ℝ) ρ))
    (hgood : ∀ p ∈ (univ : Set V) ×ˢ ball (0 : Fin k → ℝ) ρ, ∀ U ∈ 𝓝 p,
      (fun p => f p.1 + A p.1 p.2) '' U ∈
        𝓝[{q : (Fin (n + k) → ℝ) × ℝ | 0 ≤ q.2}] (f p.1 + A p.1 p.2))
    (hsh : ∀ p ∈ (univ : Set V) ×ˢ ball (0 : Fin k → ℝ) ρ, 0 ≤ (f p.1 + A p.1 p.2).2)
    {comp uncomp : (Fin k → ℝ) → (Fin k → ℝ)} (hcompn : ∀ a, ‖comp a‖ < ρ)
    (huc : ∀ a, uncomp (comp a) = a) (hrange'o : IsOpen (range comp))
    (huncompd : ∀ b ∈ range comp, ContDiffAt ℝ ∞ uncomp b) (hcomp0 : comp 0 = 0)
    (r : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (Fr : FramedEmbedding M k)
    (hcubeF : ∀ x a, Fr.cubeTube (x, a) = j₀ x + A₀ x (comp (r a))) :
    (Quotient.mk _ (pontryaginThomLoop Fr) : StableGroup (n + k) k) =
      Quotient.mk _ GenLoop.const := by
  set Ψ : V × (Fin k → ℝ) → (Fin (n + k) → ℝ) × ℝ := fun p => f p.1 + A p.1 p.2 with hΨ
  have hΨs : ContMDiff ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin k → ℝ))
      𝓘(ℝ, (Fin (n + k) → ℝ) × ℝ) ∞ Ψ :=
    (hfs.comp contMDiff_fst).add ((hAs.comp contMDiff_fst).clm_apply contMDiff_snd)
  have hΨcol : ∀ x (s : EuclideanHalfSpace 1) (v : Fin k → ℝ), s.1 0 ≤ 2 * δ' →
      Ψ (c (x, s), v) = (j₀ x + A₀ x v, s.1 0) := hcol
  set S : Set (V × (Fin k → ℝ)) := univ ×ˢ ball 0 ρ with hS
  set H : Set ((Fin (n + k) → ℝ) × ℝ) := {q | 0 ≤ q.2} with hH
  have hSinj : InjOn Ψ S := hinj
  have hSgood : ∀ p ∈ S, ∀ U ∈ 𝓝 p, Ψ '' U ∈ 𝓝[H] (Ψ p) := hgood
  have hSH : ∀ p ∈ S, Ψ p ∈ H := hsh
  set U : Set ((Fin (n + k) → ℝ) × ℝ) := Ψ '' S with hU
  set inv : (Fin (n + k) → ℝ) × ℝ → V × (Fin k → ℝ) := invFunOn Ψ S with hinv
  have hinvS : ∀ q ∈ U, inv q ∈ S := fun q hq => invFunOn_mem hq
  have hinvr : ∀ q ∈ U, Ψ (inv q) = q := fun q hq => invFunOn_eq hq
  have hinvl : ∀ p ∈ S, inv (Ψ p) = p := fun p hp => hSinj.leftInvOn_invFunOn hp
  have hUrel : ∀ q ∈ U, ∀ O' ∈ 𝓝 (inv q), Ψ '' (O' ∩ S) ∈ 𝓝[H] q := by
    intro q hq O' hO'
    have h := hSgood _ (hinvS q hq) (O' ∩ S)
      (inter_mem hO' ((isOpen_univ.prod isOpen_ball).mem_nhds (hinvS q hq)))
    rwa [hinvr q hq] at h
  have hinvc : ContinuousOn inv U := by
    intro q hq
    refine fun O' hO' => ?_
    have h := hUrel q hq O' hO'
    have h2 : 𝓝[U] q ≤ 𝓝[H] q := nhdsWithin_mono q (by
      rintro _ ⟨p, hp, rfl⟩
      exact hSH p hp)
    have h3 : Ψ '' (O' ∩ S) ∈ 𝓝[U] q := h2 h
    change inv ⁻¹' O' ∈ 𝓝[U] q
    refine mem_of_superset h3 ?_
    rintro _ ⟨p, ⟨hpO, hpS⟩, rfl⟩
    change inv (Ψ p) ∈ O'
    rw [hinvl p hpS]
    exact hpO
  set clip : (Fin (n + k) → ℝ) × ℝ → (Fin (n + k) → ℝ) × ℝ := fun p => (p.1, max p.2 0) with hclip
  have hclipc : Continuous clip :=
    continuous_fst.prodMk (continuous_snd.max continuous_const)
  have hclipH : ∀ p, clip p ∈ H := fun p => show (0 : ℝ) ≤ max p.2 0 from le_max_right _ _
  set W' : Set ((Fin (n + k) → ℝ) × ℝ) := clip ⁻¹' U with hW'
  have hW'o : IsOpen W' := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    have h := hUrel (clip p) hp univ univ_mem
    rw [univ_inter] at h
    have h2 : Tendsto clip (𝓝 p) (𝓝[H] (clip p)) :=
      tendsto_nhdsWithin_iff.2 ⟨hclipc.continuousAt, Eventually.of_forall hclipH⟩
    exact h2 h
  set G : (Fin (n + k) → ℝ) × ℝ → (Fin k → ℝ) := fun p => r.symm (uncomp (inv (clip p)).2) with hG
  set Wg : Set ((Fin (n + k) → ℝ) × ℝ) := W' ∩ (fun p => (inv (clip p)).2) ⁻¹' range comp with hWg
  have hinvclip : ContinuousOn (fun p => inv (clip p)) W' :=
    hinvc.comp hclipc.continuousOn fun p hp => hp
  have hWgo : IsOpen Wg :=
    (continuous_snd.comp_continuousOn hinvclip).isOpen_inter_preimage hW'o hrange'o
  have hGc : ContinuousOn G Wg := by
    intro p hp
    have h2 : ContinuousWithinAt (fun q => (inv (clip q)).2) Wg p :=
      ((continuous_snd.comp_continuousOn hinvclip) p hp.1).mono inter_subset_left
    have h3 : ContinuousAt uncomp (inv (clip p)).2 := (huncompd _ hp.2).continuousAt
    exact r.symm.continuous.continuousAt.comp_continuousWithinAt
      (ContinuousAt.comp_continuousWithinAt (g := uncomp) (f := fun q => (inv (clip q)).2) h3 h2)
  have huncomp0 : uncomp 0 = 0 := by
    have h := huc 0
    rwa [hcomp0] at h
  have hfS : ∀ w : V, (w, (0 : Fin k → ℝ)) ∈ S := fun w => ⟨mem_univ _, mem_ball_self hρ⟩
  have hΨ0 : ∀ w : V, Ψ (w, 0) = f w := fun w => by simp [hΨ]
  have hclipf : ∀ w : V, clip (f w) = f w := fun w =>
    Prod.ext rfl (max_eq_left (hfI w).1)
  have hfW : ∀ w : V, f w ∈ Wg ∧ G (f w) = 0 := by
    intro w
    have hinvf : inv (f w) = (w, 0) := by
      rw [← hΨ0]
      exact hinvl _ (hfS w)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change clip (f w) ∈ U
      rw [hclipf]
      exact ⟨(w, 0), hfS w, hΨ0 w⟩
    · change (inv (clip (f w))).2 ∈ range comp
      rw [hclipf, hinvf]
      exact ⟨0, hcomp0⟩
    · change r.symm (uncomp (inv (clip (f w))).2) = 0
      rw [hclipf, hinvf, huncomp0, map_zero]
  have hZG : ∀ p, p ∈ Wg → p.2 ∈ Icc (0 : ℝ) 1 → G p = 0 → p ∈ range f := by
    intro p hp hI h0
    have e : clip p = p := Prod.ext rfl (max_eq_left hI.1)
    obtain ⟨a, ha⟩ := hp.2
    have h2 : uncomp (inv (clip p)).2 = 0 :=
      r.symm.injective (h0.trans (map_zero r.symm).symm)
    have ha' : comp a = (inv (clip p)).2 := ha
    rw [← ha', huc] at h2
    rw [h2, hcomp0] at ha'
    have h3 := hinvr (clip p) hp.1
    rw [e] at h3 ha'
    refine ⟨(inv p).1, ?_⟩
    rw [← hΨ0]
    conv_rhs => rw [← h3]
    exact congrArg Ψ (Prod.ext rfl ha')
  set D₁ : Datum (n + k) k :=
    { dom := ∅
      isOpen_dom := isOpen_empty
      dom_subset := empty_subset _
      map := fun _ => 0
      continuousOn_map := continuousOn_const
      isCompact_zeros := by
        have e : {y : Fin (n + k) → ℝ | y ∈ (∅ : Set (Fin (n + k) → ℝ)) ∧
            (0 : Fin k → ℝ) = 0} = ∅ := by
          ext
          simp
        rw [e]
        exact isCompact_empty } with hD₁
  have hD₁cls : D₁.cls = Quotient.mk _ GenLoop.const := by
    have ha : D₁.Admissible ∅ 1 := ⟨isCompact_empty, Subset.rfl,
      fun y hy => hy.1.elim, one_pos, fun y hy => hy.elim⟩
    rw [Datum.cls_eq ha]
    refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun y => ?_)
    rw [Datum.loop_apply]
    exact ite_eq_right (notMem_empty _)
  have hcls : Fr.datum.cls = D₁.cls := by
    refine Datum.cls_eq_of_family Fr.datum D₁ Wg hWgo G hGc ?_ ?_ ?_ ?_ ?_ ?_
    · have e : {p : (Fin (n + k) → ℝ) × ℝ | p ∈ Wg ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ G p = 0} =
          range f := by
        ext p
        constructor
        · rintro ⟨hp, hI, h0⟩
          exact hZG p hp hI h0
        · rintro ⟨w, rfl⟩
          exact ⟨(hfW w).1, hfI w, (hfW w).2⟩
      rw [e]
      exact isCompact_range hfs.continuous
    · intro p hp hI h0
      obtain ⟨w, rfl⟩ := hZG p hp hI h0
      exact hfcube w
    · intro y
      rw [Fr.datum_zeros]
      constructor
      · rintro ⟨hp, h0⟩
        obtain ⟨w, hw⟩ := hZG (y, 0) hp (by simp) h0
        obtain ⟨x, hx⟩ := hf0 w (by rw [hw])
        refine ⟨x, ?_⟩
        change Fr.cubeTube (x, 0) = y
        have e : f (β x) = (j₀ x, 0) :=
          (congrArg f (hc0 x).symm).trans (hfc x _ hδ.le)
        have h2 : y = j₀ x := by
          have h3 := congrArg Prod.fst hw
          rw [← hx, e] at h3
          exact h3.symm
        refine (hcubeF x 0).trans ?_
        rw [map_zero, hcomp0, h2]
        rw [map_zero, add_zero]
      · rintro ⟨x, rfl⟩
        have e : (Fr.cubeTube (x, 0), (0 : ℝ)) = f (β x) := by
          refine Eq.trans ?_ ((congrArg f (hc0 x).symm).trans (hfc x _ hδ.le)).symm
          refine Prod.ext ((hcubeF x 0).trans ?_) rfl
          rw [map_zero, hcomp0]
          change j₀ x + A₀ x 0 = j₀ x
          rw [map_zero, add_zero]
        change (Fr.cubeTube (x, 0), (0 : ℝ)) ∈ Wg ∧ G (Fr.cubeTube (x, 0), 0) = 0
        rw [e]
        exact hfW _
    · intro y
      constructor
      · rintro ⟨hp, h0⟩
        obtain ⟨w, hw⟩ := hZG (y, 1) hp (by simp) h0
        exact (hf1 w (by rw [hw])).elim
      · rintro ⟨h, -⟩
        exact h.elim
    · rintro y ⟨⟨x, a⟩, rfl⟩ -
      have h2 : Ψ (c (x, halfLine 0 le_rfl), comp (r a)) = (Fr.cubeTube (x, a), 0) := by
        rw [hΨcol x _ _ (show (0 : ℝ) ≤ 2 * δ' by positivity), hcubeF]
        rfl
      have hS' : (c (x, halfLine 0 le_rfl), comp (r a)) ∈ S :=
        ⟨mem_univ _, mem_ball_zero_iff.2 (hcompn _)⟩
      have e : clip (Fr.cubeTube (x, a), 0) = (Fr.cubeTube (x, a), 0) :=
        Prod.ext rfl (max_self _)
      change r.symm (uncomp (inv (clip (Fr.cubeTube (x, a), 0))).2) = Fr.datum.map (Fr.cubeTube (x, a))
      rw [e, ← h2, hinvl _ hS', huc, r.symm_apply_apply, Fr.datum_map_cubeTube]
    · intro y hy
      exact hy.elim
  rw [← Fr.cls_datum, hcls, hD₁cls]

end Framed

end Novikov.HomotopySphere
