module

public import Novikov.SmoothCobordism.Fundamental.CoreClass
public import Novikov.SmoothCobordism.HandleHomology.Disc

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

universe u

open Novikov.Fibering HandleHomology Whitney Inverse RelativeCobordism
  RelativeCobordism.MorseFunction RelativeCobordism.MorseFunction.GradientLikeField Rearrange

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {g : c.MorseFunction}

variable {E π : Type u} [TopologicalSpace E] [Group π] [MulAction π E] [ContinuousConstSMul π E]
  (p : C(E, c.total))

theorem bijective_orbitSum_coreDisc (η : g.GradientLikeField) {a level b : ℝ} (ha : 0 < a)
    (hal : a < level) (hlb : level < b) (hb : b < 1)
    (hcrit : ∀ z ∈ g.criticalPoints, g z ∈ Icc a b → g z = level) {l : ℕ} (hl2 : 2 ≤ l)
    (hl : ∀ z ∈ g.criticalPoints, g z = level → z ∈ η.criticalOfIndex l)
    (hp : IsQuotientCoveringMap p π) (hπ : ∀ (s : π) x, p (s • x) = p x)
    (F : {z // z ∈ g.criticalPoints ∧ g z = level} → C(Disc l, p ⁻¹' (g ⁻¹' Iic b)))
    (hFi : ∀ i, Injective fun w => p (F i w).1)
    (hFr : ∀ i y, y ∈ range (fun w => p (F i w).1) ↔ y ∈ η.leftHandSet i.1 ∧ a ≤ g y)
    (hFo : ∀ i w, g (p (F i w).1) = a → w ∈ discSphere l)
    (hFm : ∀ i, MapsTo (F i) (discSphere l) (sublevelPair p (g ⁻¹' Iic a) (g ⁻¹' Iic b))) :
    Bijective (orbitSum p hπ (g ⁻¹' Iic a) (g ⁻¹' Iic b) l fun i =>
      (Relative.inducedMap ℤ (discSphere l) (sublevelPair p (g ⁻¹' Iic a) (g ⁻¹' Iic b)) (F i)
        (hFm i)).homologyMap l (discClass l hl2)) := by
  classical
  obtain ⟨Φ, hΦ, hrest⟩ := exists_disc_basis η ha hal hlb hb hcrit hl2 hl p hp hπ
  obtain ⟨-, -, hbij, hdet, hleft, hlt, hpos, -⟩ := hrest
  set β := fun i => (Relative.inducedMap ℤ (discSphere l) (sublevelPair p (g ⁻¹' Iic a) (g ⁻¹' Iic b)) (Φ i)
    (hΦ i)).homologyMap l (discClass l hl2) with hβ
  set cl := fun i => (Relative.inducedMap ℤ (discSphere l) (sublevelPair p (g ⁻¹' Iic a) (g ⁻¹' Iic b)) (F i)
    (hFm i)).homologyMap l (discClass l hl2) with hcl
  have hcov := hp.isCoveringMap
  have hmain : ∀ i, ∃ (n : ℤ) (s : π),
      β i = n • translateHomology p hπ (g ⁻¹' Iic a) (g ⁻¹' Iic b) s l (cl i) := by
    intro i
    have hi : i.1 ∈ g.criticalPoints := i.2.1
    set P : Disc l → c.total := fun w => p (Φ i w).1 with hPdef
    have hPc : Continuous P := p.continuous.comp (continuous_subtype_val.comp (Φ i).continuous)
    have hPl : ∀ w, P w ∈ η.leftHandSet i.1 := hleft i
    have hPle : ∀ w, g (P w) ≤ level := fun w => by
      have h := apply_le_of_mem_leftHandSet' η (hPl w)
      rwa [i.2.2] at h
    have hPI : ∀ w, g (P w) ∈ Ioo (0 : ℝ) 1 := fun w =>
      ⟨hpos i w, (hPle w).trans_lt (hlb.trans hb)⟩
    have hreg : ∀ z ∈ g.criticalPoints, g z ≠ a := fun z hz h => by
      have := hcrit z hz ⟨h.ge, h.le.trans (hal.trans hlb).le⟩
      linarith
    have hdom : ∀ w, g (P w) ≤ a → P w ∈ levelDomain η a := by
      intro w hw
      have hn : P w ∉ g.criticalPoints := fun h => by
        have e := eq_of_mem_leftHandSet_of_mem_criticalPoints hi h (hPl w)
        rw [e, i.2.2] at hw
        linarith
      have htop := (Rearrange.mem_leftHandSet_iff η (hPI w) hi).1 (hPl w)
      have h1 := (g.contMDiff.continuous.tendsto i.1).comp htop
      rw [i.2.2] at h1
      obtain ⟨t, ht, ht0⟩ := ((h1.eventually (lt_mem_nhds hal)).and
        (eventually_ge_atTop (0 : ℝ))).exists
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht0
        (g.contMDiff.continuous.comp (continuous_flow_time η (P w))).continuousOn
        (show a ∈ Icc (g (flow η 0 (P w))) (g (flow η t (P w))) from
          ⟨by rw [flow_zero]; exact hw, le_of_lt ht⟩)
      exact ⟨hPI w, s, hs⟩
    set τ : Disc l → ℝ := fun w => if a ≤ g (P w) then 0 else levelTime η a (P w) with hτ
    have hT0 : ∀ w, g (P w) = a → levelTime η a (P w) = 0 := fun w hw =>
      levelTime_eq hreg (hPI w) (by rw [flow_zero]; exact hw)
    have hτc : Continuous τ := by
      refine continuous_if_le continuous_const (g.contMDiff.continuous.comp hPc)
        continuousOn_const ?_ fun w hw => (hT0 w hw.symm).symm
      exact (continuousOn_levelTime hreg).comp hPc.continuousOn fun w hw => hdom w hw
    have hτ0 : ∀ w, 0 ≤ τ w := by
      intro w
      change 0 ≤ if a ≤ g (P w) then 0 else levelTime η a (P w)
      split_ifs with h
      · exact le_rfl
      have hm := apply_levelPush (hdom w (not_le.1 h).le)
      by_contra hn
      have h1 := monotone_value_flow η (P w) (not_le.1 hn).le
      simp only [flow_zero] at h1
      change g (flow η (levelTime η a (P w)) (P w)) = a at hm
      linarith
    have hτv : ∀ w, ¬a ≤ g (P w) → g (flow η (τ w) (P w)) = a := by
      intro w h
      have e : τ w = levelTime η a (P w) := ite_eq_right h
      rw [e]
      exact apply_levelPush (hdom w (not_le.1 h).le)
    set H : C(I × Disc l, c.total) := ⟨fun q => flow η ((q.1 : ℝ) * τ q.2) (P q.2),
      (continuous_flow η).comp (((continuous_subtype_val.comp continuous_fst).mul
        (hτc.comp continuous_snd)).prodMk (hPc.comp continuous_snd))⟩ with hH
    have hHl : ∀ q, H q ∈ η.leftHandSet i.1 := fun q =>
      (flow_mem_leftHandSet_iff (ξ := η) (hPI _) hi _).2 (hPl _)
    have hHle : ∀ q, g (H q) ≤ level := fun q => by
      have h := apply_le_of_mem_leftHandSet' η (hHl q)
      rwa [i.2.2] at h
    have hH1 : ∀ w, H (1, w) ∈ range (fun w => p (F i w).1) := by
      intro w
      refine (hFr i _).2 ⟨hHl _, ?_⟩
      change a ≤ g (flow η (((1 : I) : ℝ) * τ w) (P w))
      rw [Set.Icc.coe_one, one_mul]
      by_cases h : a ≤ g (P w)
      · have e : τ w = 0 := ite_eq_left h
        rw [e, flow_zero]
        exact h
      · rw [hτv w h]
    set base : C(Disc l, c.total) := ⟨fun w => p (F i w).1,
      p.continuous.comp (continuous_subtype_val.comp (F i).continuous)⟩ with hbase
    set emb := (base.continuous.isClosedEmbedding (hFi i)).isEmbedding.toHomeomorph with hemb
    set h : C(Disc l, Disc l) := ⟨fun w => emb.symm ⟨H (1, w), hH1 w⟩,
      emb.symm.continuous.comp ((H.continuous.comp
        (continuous_const.prodMk continuous_id)).subtype_mk _)⟩ with hh
    have hbh : ∀ w, p (F i (h w)).1 = H (1, w) := fun w =>
      congrArg Subtype.val (emb.apply_symm_apply ⟨H (1, w), hH1 w⟩)
    have hPS : ∀ w ∈ discSphere l, g (P w) ≤ a := fun w hw => hΦ i hw
    have hHS : ∀ (t : I), ∀ w ∈ discSphere l, g (H (t, w)) ≤ a := by
      intro t w hw
      change g (flow η ((t : ℝ) * τ w) (P w)) ≤ a
      refine (monotone_value_flow η (P w)
        (mul_le_of_le_one_left (hτ0 w) t.2.2)).trans ?_
      by_cases h : a ≤ g (P w)
      · have e : τ w = 0 := ite_eq_left h
        simp only [e, flow_zero]
        exact hPS w hw
      · exact (hτv w h).le
    have hH1a : ∀ w ∈ discSphere l, g (H (1, w)) = a := by
      intro w hw
      refine le_antisymm (hHS 1 w hw) ?_
      obtain ⟨y, hy⟩ := hH1 w
      rw [← hy]
      exact ((hFr i _).1 ⟨y, rfl⟩).2
    have hhS : MapsTo h (discSphere l) (discSphere l) := fun w hw =>
      hFo i _ (by rw [hbh, hH1a w hw])
    set E1 := Classical.choice (nonempty_discHomologyEquiv l hl2) with hE1
    set n := E1 ((Relative.inducedMap ℤ (discSphere l) (discSphere l) h hhS).homologyMap l
      (discClass l hl2)) with hn
    have hε : (Relative.inducedMap ℤ (discSphere l) (discSphere l) h hhS).homologyMap l
        (discClass l hl2) = n • discClass l hl2 := by
      refine E1.injective ?_
      have hκ : E1 (discClass l hl2) = 1 := E1.apply_symm_apply 1
      rw [map_zsmul, hκ, smul_eq_mul, mul_one]
    set val : C(p ⁻¹' (g ⁻¹' Iic b), E) := ⟨Subtype.val, continuous_subtype_val⟩ with hval
    have hHv : ∀ w, H (0, w) = p (Φ i w).1 := fun w => by
      change flow η (((0 : I) : ℝ) * τ w) (P w) = P w
      rw [Set.Icc.coe_zero, zero_mul, flow_zero]
    set L := hcov.liftHomotopy H (val.comp (Φ i)) hHv with hL
    have hLp : ∀ q, p (L q) = H q := fun q => congrFun (hcov.liftHomotopy_lifts H _ hHv) q
    have hL0 : ∀ w, L (0, w) = (Φ i w).1 := fun w => hcov.liftHomotopy_zero H _ hHv w
    set w0 : Disc l := ⟨0, mem_closedBall_self zero_le_one⟩ with hw0
    have horb : p (L (1, w0)) = p (F i (h w0)).1 := by rw [hLp, hbh]
    obtain ⟨s, hs⟩ := hp.apply_eq_iff_mem_orbit.1 horb
    have : ContractibleSpace (Disc l) := (convex_closedBall _ _).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
    have hL1 : ∀ w, L (1, w) = s • (F i (h w)).1 := by
      have h1 : Continuous fun w => L (1, w) := L.continuous.comp
        (continuous_const.prodMk continuous_id)
      have h2 : Continuous fun w => s • (F i (h w)).1 := (continuous_const_smul s).comp
        (continuous_subtype_val.comp ((F i).continuous.comp h.continuous))
      have key := hcov.eq_of_comp_eq h1 h2 (funext fun w => by
        change p (L (1, w)) = p (s • (F i (h w)).1)
        rw [hLp, hπ, hbh]) w0 hs.symm
      exact congrFun key
    have hLb : ∀ q, L q ∈ p ⁻¹' (g ⁻¹' Iic b) := fun q => by
      change g (p (L q)) ≤ b
      rw [hLp]
      exact (hHle q).trans hlb.le
    set Φ1 : C(Disc l, p ⁻¹' (g ⁻¹' Iic b)) := ⟨fun w => ⟨L (1, w), hLb _⟩, (L.continuous.comp
      (continuous_const.prodMk continuous_id)).subtype_mk _⟩ with hΦ1
    let K : ContinuousMap.Homotopy (Φ i) Φ1 :=
      { toFun := fun q => ⟨L q, hLb q⟩
        continuous_toFun := L.continuous.subtype_mk _
        map_zero_left := fun w => Subtype.ext (hL0 w)
        map_one_left := fun w => rfl }
    have hK : ∀ t, ∀ w ∈ discSphere l, K (t, w) ∈ sublevelPair p (g ⁻¹' Iic a) (g ⁻¹' Iic b) := fun t w hw => by
      change g (p (L (t, w))) ≤ a
      rw [hLp]
      exact hHS t w hw
    have hΦ1m : MapsTo Φ1 (discSphere l) (sublevelPair p (g ⁻¹' Iic a) (g ⁻¹' Iic b)) := fun w hw => by
      have h' := hK 1 w hw
      rwa [K.apply_one] at h'
    have h1 := relative_eq_of_homotopy (A := discSphere l) (B := sublevelPair p (g ⁻¹' Iic a) (g ⁻¹' Iic b)) K hK
      (hΦ i) hΦ1m l
    have hcomp : Φ1 = (coverTranslate p hπ (g ⁻¹' Iic b) s).comp ((F i).comp h) :=
      ContinuousMap.ext fun w => Subtype.ext (hL1 w)
    have hFh : MapsTo ((F i).comp h) (discSphere l) (sublevelPair p (g ⁻¹' Iic a) (g ⁻¹' Iic b)) := (hFm i).comp hhS
    have h2 : (Relative.inducedMap ℤ (discSphere l) (sublevelPair p (g ⁻¹' Iic a) (g ⁻¹' Iic b)) Φ1 hΦ1m).homologyMap l
        (discClass l hl2) =
        translateHomology p hπ (g ⁻¹' Iic a) (g ⁻¹' Iic b) s l ((Relative.inducedMap ℤ (discSphere l)
          (sublevelPair p (g ⁻¹' Iic a) (g ⁻¹' Iic b)) ((F i).comp h) hFh).homologyMap l (discClass l hl2)) :=
      (relative_apply_comp ((F i).comp h) (coverTranslate p hπ (g ⁻¹' Iic b) s) Φ1 hcomp.symm hFh
        (mapsTo_coverTranslate p hπ (g ⁻¹' Iic a) (g ⁻¹' Iic b) s) hΦ1m l _).symm
    have h3 : (Relative.inducedMap ℤ (discSphere l) (sublevelPair p (g ⁻¹' Iic a) (g ⁻¹' Iic b)) ((F i).comp h)
        hFh).homologyMap l (discClass l hl2) = n • cl i := by
      refine (relative_apply_comp h (F i) ((F i).comp h) rfl hhS (hFm i) hFh l _).symm.trans ?_
      rw [hε, map_zsmul]
    refine ⟨n, s, ?_⟩
    change (Relative.inducedMap ℤ (discSphere l) (sublevelPair p (g ⁻¹' Iic a) (g ⁻¹' Iic b)) (Φ i)
      (hΦ i)).homologyMap l (discClass l hl2) = _
    rw [h1, h2, h3, map_zsmul]
  have hmain' : ∀ i, ∃ (n : ℤˣ) (s : π),
      β i = (n : ℤ) • translateHomology p hπ (g ⁻¹' Iic a) (g ⁻¹' Iic b) s l (cl i) := by
    intro i
    obtain ⟨n, s, h⟩ := hmain i
    obtain ⟨h0, _, e', he'⟩ := hdet 1 i
    have h1 : translateHomology p hπ (g ⁻¹' Iic a) (g ⁻¹' Iic b) 1 l (β i) = β i :=
      DFunLike.congr_fun (map_one (translateHom p hπ (g ⁻¹' Iic a) (g ⁻¹' Iic b) l)) (β i)
    change e' ((_ : _ →ₗ[ℤ] _)
      (translateHomology p hπ (g ⁻¹' Iic a) (g ⁻¹' Iic b) 1 l (β i))) = 1 at he'
    rw [h1, h] at he'
    erw [map_zsmul, map_zsmul, smul_eq_mul] at he'
    obtain ⟨ε, hε⟩ := IsUnit.of_mul_eq_one _ he'
    exact ⟨ε, s, by rw [hε]; exact h⟩
  choose n s hn using hmain'
  have hunit : ∀ i, β i = (n i : ℤ) • translateHom p hπ (g ⁻¹' Iic a) (g ⁻¹' Iic b) l (s i)
      (cl i) := hn
  obtain ⟨e, he⟩ := exists_rescale (translateHom p hπ (g ⁻¹' Iic a) (g ⁻¹' Iic b) l) cl β s n hunit
  have hfun : (orbitSum p hπ (g ⁻¹' Iic a) (g ⁻¹' Iic b) l cl : (π × _ →₀ ℤ) → _) =
      orbitSum p hπ (g ⁻¹' Iic a) (g ⁻¹' Iic b) l β ∘ e.symm := by
    funext v
    have h := he (e.symm v)
    rw [e.apply_symm_apply] at h
    exact h.symm
  change Bijective (orbitSum p hπ (g ⁻¹' Iic a) (g ⁻¹' Iic b) l cl)
  rw [hfun]
  exact hbij.comp e.symm.bijective

end Novikov.SmoothCobordism.Slide
