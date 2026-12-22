module

public import Novikov.TopologicalPontryagin
public import Novikov.SmoothStructure.Basic
public import OAI.GeometricTopology.InvarianceOfDomain.Embeddings

@[expose] public section

noncomputable section

open Set Topology

namespace Novikov

def halfSpaceInterior (m : ℕ) :
    OpenPartialHomeomorph (ManifoldHalfSpace m) (Fin m → ℝ) where
  toFun u := u.val
  invFun v := ⟨fun i => if i.val = 0 then max (v i) 0 else v i, fun i hi => by simp [hi]⟩
  source := {u | ∀ i : Fin m, i.val = 0 → 0 < u.val i}
  target := {v | ∀ i : Fin m, i.val = 0 → 0 < v i}
  map_source' _ h := h
  map_target' v h i hi := by
    change 0 < if i.val = 0 then max (v i) 0 else v i
    rw [ite_eq_left hi]
    exact lt_max_of_lt_left (h i hi)
  left_inv' u h := Subtype.ext <| funext fun i => by
    change (if i.val = 0 then max (u.val i) 0 else u.val i) = u.val i
    split_ifs with hi
    exacts [max_eq_left (h i hi).le, rfl]
  right_inv' v h := funext fun i => by
    change (if i.val = 0 then max (v i) 0 else v i) = v i
    split_ifs with hi
    exacts [max_eq_left (h i hi).le, rfl]
  open_source := by
    rw [ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
  open_target := by
    rw [ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_apply i)
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by
    refine (Continuous.subtype_mk (continuous_pi fun i => ?_) _).continuousOn
    split_ifs
    exacts [(continuous_apply i).max continuous_const, continuous_apply i]

theorem exists_boundaryless_chart_of_microbundle {m k : ℕ} {L T : Type*} [TopologicalSpace L]
    [ChartedSpace (ManifoldHalfSpace m) L] [TopologicalSpace T]
    [ChartedSpace (Fin (m + k) → ℝ) T] {total : Set T} (htotal : IsOpen total)
    (b : TopologicalMicrobundle L total (Fin k → ℝ)) (x : L) :
    ∃ e : OpenPartialHomeomorph L (Fin m → ℝ), x ∈ e.source := by
  obtain ⟨ψ, hx, -, hs⟩ := b.localCoordinates x
  have : Nonempty total := ⟨b.sectionMap x⟩
  let c := chartAt (ManifoldHalfSpace m) x
  let t := chartAt (Fin (m + k) → ℝ) (b.sectionMap x : T)
  let ι := htotal.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : total → T)
  let Φ := ((c.prod (OpenPartialHomeomorph.refl (Fin k → ℝ))).symm.trans ψ.symm).trans
    (ι.trans t)
  have hψ : ψ (b.sectionMap x) = (x, 0) := hs x hx
  have hmem : (c x, (0 : Fin k → ℝ)) ∈ Φ.source := by
    have hc : c.symm (c x) = x := c.left_inv (mem_chart_source _ x)
    have h₁ : (c x, (0 : Fin k → ℝ)) ∈
        ((c.prod (OpenPartialHomeomorph.refl (Fin k → ℝ))).symm.trans ψ.symm).source := by
      refine ⟨⟨mem_chart_target _ x, mem_univ _⟩, ?_⟩
      change (c.symm (c x), (0 : Fin k → ℝ)) ∈ ψ.target
      rw [hc, ← hψ]
      exact ψ.map_source hx
    refine ⟨h₁, ?_⟩
    change ψ.symm (c.symm (c x), (0 : Fin k → ℝ)) ∈ (ι.trans t).source
    rw [hc, ← hψ, ψ.left_inv hx]
    refine ⟨by simp [ι], ?_⟩
    exact mem_chart_source _ _
  let g : (Fin (m + k) → ℝ) → (Fin m → ℝ) × (Fin k → ℝ) := fun v =>
    ((Φ.symm v).1.val, (Φ.symm v).2)
  have hg : ContinuousOn g Φ.target :=
    (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd).comp_continuousOn
      Φ.continuousOn_symm
  have hinj : InjOn g Φ.target := by
    intro v hv w hw h
    have h' : Φ.symm v = Φ.symm w :=
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h :)
    rw [← Φ.right_inv hv, ← Φ.right_inv hw, h']
  have hrank : Module.finrank ℝ (Fin (m + k) → ℝ) =
      Module.finrank ℝ ((Fin m → ℝ) × (Fin k → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
  have hopen := OAI.GeometricTopology.InvarianceOfDomain.open_eqdim hrank hg hinj Φ.open_target
  have himg : ((c x).val, (0 : Fin k → ℝ)) ∈ g '' Φ.target := by
    refine ⟨Φ (c x, 0), Φ.map_source hmem, ?_⟩
    change ((Φ.symm (Φ (c x, 0))).1.val, (Φ.symm (Φ (c x, 0))).2) = _
    rw [Φ.left_inv hmem]
  have hpos : ∀ i : Fin m, i.val = 0 → 0 < (c x).val i := by
    intro i hi
    refine lt_of_le_of_ne ((c x).property i hi) fun h0 => ?_
    have hline : Continuous fun s : ℝ =>
        (Function.update (c x).val i s, (0 : Fin k → ℝ)) :=
      (Continuous.update (f := fun _ : ℝ => (c x).val) continuous_const i
        continuous_id).prodMk continuous_const
    have h0' : (Function.update (c x).val i 0, (0 : Fin k → ℝ)) = ((c x).val, 0) := by
      exact congrArg (fun v => (v, (0 : Fin k → ℝ)))
        ((congrArg (Function.update (c x).val i) h0).trans (Function.update_eq_self i _))
    have hmemnhds : (fun s : ℝ => (Function.update (c x).val i s, (0 : Fin k → ℝ))) ⁻¹'
        (g '' Φ.target) ∈ 𝓝 (0 : ℝ) :=
      (hopen.preimage hline).mem_nhds (show (Function.update (c x).val i 0, (0 : Fin k → ℝ)) ∈
        g '' Φ.target from h0' ▸ himg)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmemnhds
    have hneg : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg (by positivity)]
      linarith
    obtain ⟨v, -, hv⟩ := hball hneg
    have hv' := congrFun (congrArg Prod.fst hv) i
    change (Φ.symm v).1.val i = Function.update (c x).val i (-(ε / 2)) i at hv'
    rw [Function.update_self] at hv'
    have := (Φ.symm v).1.property i hi
    linarith
  exact ⟨c.trans (halfSpaceInterior m), mem_chart_source _ x, hpos⟩

end Novikov
