module

public import Novikov.SmoothCobordism.Fundamental.CoreClass

@[expose] public section

noncomputable section

open Set Function Filter Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open Slide Slide.Inverse Whitney HandleHomology

universe u

variable {q : ℕ} {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]

def discCycleClass (a : Chains ℤ (HandleSphere (q + 3)) (q + 2))
    (d : Chains ℤ (Disc (q + 3)) (q + 3))
    (hd : boundary ℤ (q + 2) d = push ℤ (sphereIncl (q + 3)) (q + 2) a) :
    Relative.Homology ℤ (discSphere (q + 3)) (q + 3) :=
  (Relative.complex ℤ (discSphere (q + 3))).cycleClass _ (cycle_disc a d hd)

section RelativeClass

variable {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]

theorem mk_mem_relativeCycles (A : Set P) (n : ℕ) (x : Chains ℤ P (n + 1))
    (h : boundary ℤ n x ∈ supportedIn ℤ A n) :
    (Submodule.Quotient.mk x : (Relative.complex ℤ A).M (n + 1)) ∈
      (Relative.complex ℤ A).cycles (n + 1) :=
  (Submodule.Quotient.mk_eq_zero _).2 h

def relativeClass (A : Set P) (n : ℕ) (x : Chains ℤ P (n + 1))
    (h : boundary ℤ n x ∈ supportedIn ℤ A n) : Relative.Homology ℤ A (n + 1) :=
  (Relative.complex ℤ A).cycleClass _ (mk_mem_relativeCycles A n x h)

theorem relativeClass_of_eq_add_boundary (A : Set P) (n : ℕ) (x y : Chains ℤ P (n + 1))
    (w : Chains ℤ P (n + 2)) (hx : boundary ℤ n x ∈ supportedIn ℤ A n)
    (hy : boundary ℤ n y ∈ supportedIn ℤ A n) (u : Chains ℤ P (n + 1))
    (hu : u ∈ supportedIn ℤ A (n + 1)) (e : x = y + u + boundary ℤ (n + 1) w) :
    relativeClass A n x hx = relativeClass A n y hy := by
  have hdiff : (Submodule.Quotient.mk (x - y) : (Relative.complex ℤ A).M (n + 1)) ∈
      (Relative.complex ℤ A).cycles (n + 1) :=
    Submodule.sub_mem _ (mk_mem_relativeCycles A n x hx) (mk_mem_relativeCycles A n y hy)
  have h0 : (Relative.complex ℤ A).cycleClass _ hdiff = 0 := by
    refine ((Relative.complex ℤ A).cycleClass_eq_zero_iff hdiff).2 ⟨Submodule.Quotient.mk w, ?_⟩
    refine (Submodule.Quotient.eq (supportedIn ℤ A (n + 1))).2 ?_
    have e' : boundary ℤ (n + 1) w - (x - y) = -u := by
      rw [e]
      abel
    change boundary ℤ (n + 1) w - (x - y) ∈ supportedIn ℤ A (n + 1)
    rw [e']
    exact Submodule.neg_mem _ hu
  exact sub_eq_zero.1 h0

theorem inducedMap_relativeClass (A : Set P) (C : Set Y)
    (f : C(P, Y)) (hf : MapsTo f A C) (n : ℕ) (x : Chains ℤ P (n + 1))
    (h : boundary ℤ n x ∈ supportedIn ℤ A n) (h' : boundary ℤ n (push ℤ f (n + 1) x) ∈
      supportedIn ℤ C n) :
    (Relative.inducedMap ℤ A C f hf).homologyMap (n + 1) (relativeClass A n x h) =
      relativeClass C n (push ℤ f (n + 1) x) h' :=
  rfl

theorem boundary_push_mem (A : Set P) (C : Set Y)
    (f : C(P, Y)) (hf : MapsTo f A C) (n : ℕ) (x : Chains ℤ P (n + 1))
    (h : boundary ℤ n x ∈ supportedIn ℤ A n) :
    boundary ℤ n (push ℤ f (n + 1) x) ∈ supportedIn ℤ C n := by
  rw [← push_boundary]
  exact push_supportedIn ℤ f hf _ h

theorem push_mem_of_forall (C : Set Y) (f : C(P, Y))
    (hf : ∀ x, f x ∈ C) (n : ℕ) (x : Chains ℤ P n) : push ℤ f n x ∈ supportedIn ℤ C n :=
  push_supportedIn ℤ f (A := univ) (fun y _ => hf y) _ (mem_supportedIn_univ x)

end RelativeClass

theorem collar_class_eq (A : Set X) [ContractibleSpace Z] (Zo : Set Z)
    (a b : Chains ℤ (HandleSphere (q + 3)) (q + 2))
    (ha : (Submodule.Quotient.mk a : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).M
      (q + 2)) ∈ (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2))
    (hb : (Submodule.Quotient.mk b : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).M
      (q + 2)) ∈ (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2))
    (d d' : Chains ℤ (Disc (q + 3)) (q + 3))
    (hd : boundary ℤ (q + 2) d = push ℤ (sphereIncl (q + 3)) (q + 2) a)
    (hd' : boundary ℤ (q + 2) d' = push ℤ (sphereIncl (q + 3)) (q + 2) b)
    (G N : C(Disc (q + 3), X)) (K : C(unitInterval × HandleSphere (q + 3), X))
    (hGA : MapsTo G (discSphere (q + 3)) A) (hNA : MapsTo N (discSphere (q + 3)) A)
    (hK0 : ∀ θ, K (0, θ) = G (sphereIncl _ θ))
    (hK1 : ∀ θ, K (1, θ) ∈ A)
    (hNG : ∀ z w : Disc (q + 3), (w : EuclideanSpace ℝ (Fin (q + 3))) =
      (2 : ℝ) • (z : EuclideanSpace ℝ (Fin (q + 3))) → N z = G w)
    (hNK : ∀ (z : Disc (q + 3)) (t : unitInterval) (θ : HandleSphere (q + 3)),
      (z : EuclideanSpace ℝ (Fin (q + 3))) =
        ((1 + (t : ℝ)) / 2) • (θ : EuclideanSpace ℝ (Fin (q + 3))) → N z = K (t, θ))
    (Φ : C(Z, X)) (hΦ : MapsTo Φ Zo A)
    (H : C(unitInterval × HandleSphere (q + 3), Z))
    (W W₀ : Set (HandleSphere (q + 3))) (hW : IsOpen W) (hW₀ : IsClosed W₀) (hWW : W₀ ⊆ W)
    (hKH : ∀ t, ∀ θ ∈ W, K (t, θ) = Φ (H (t, θ)))
    (hKA : ∀ t, ∀ θ ∉ W₀, K (t, θ) ∈ A) (hHo : ∀ t, ∀ θ ∉ W₀, H (t, θ) ∈ Zo)
    (Q Q₀ Δs : C(HandleSphere (q + 3), Zo)) (hQ : ∀ θ, (Q θ : Z) = H (1, θ))
    (hQ₀ : ∀ θ, (Q₀ θ : Z) = H (0, θ))
    (h₀ : (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Q₀
      (mapsTo_empty _ _)).homologyMap (q + 2)
        ((Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ ha) = 0)
    (Δ : C(Disc (q + 3), Z)) (hΔ : ∀ θ, Δ (sphereIncl _ θ) = (Δs θ : Z))
    (hΔA : MapsTo (Φ.comp Δ) (discSphere (q + 3)) A)
    (h₁ : (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Q
        (mapsTo_empty _ _)).homologyMap (q + 2)
          ((Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ ha) =
      (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Δs
        (mapsTo_empty _ _)).homologyMap (q + 2)
          ((Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ hb)) :
    (Relative.inducedMap ℤ (discSphere (q + 3)) A N hNA).homologyMap (q + 3)
        (discCycleClass a d hd) =
      (Relative.inducedMap ℤ (discSphere (q + 3)) A G hGA).homologyMap (q + 3)
          (discCycleClass a d hd) +
        (Relative.inducedMap ℤ (discSphere (q + 3)) A (Φ.comp Δ) hΔA).homologyMap (q + 3)
          (discCycleClass b d' hd') := by
  have hcyc (e : Chains ℤ (HandleSphere (q + 3)) (q + 2))
      (he : (Submodule.Quotient.mk e : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).M
        (q + 2)) ∈ (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2)) :
      e ∈ (singularComplex ℤ (HandleSphere (q + 3))).cycles (q + 2) := by
    have h : boundary ℤ (q + 1) e ∈ supportedIn ℤ (∅ : Set (HandleSphere (q + 3))) (q + 1) :=
      (Submodule.Quotient.mk_eq_zero _).1 he
    rw [supportedIn_empty_eq_bot] at h
    exact (Submodule.mem_bot ℤ).1 h
  let i (t : unitInterval) : C(HandleSphere (q + 3), unitInterval × HandleSphere (q + 3)) :=
    (ContinuousMap.const _ t).prodMk (ContinuousMap.id _)
  have hia (t : unitInterval) : push ℤ (i t) (q + 2) a ∈
      (singularComplex ℤ (unitInterval × HandleSphere (q + 3))).cycles (q + 2) :=
    (OAI.Topology.SingularHomology.inducedMap ℤ (i t)).maps_cycles (hcyc a ha)
  have hi : (i 0).Homotopic (i 1) :=
    ⟨{ toContinuousMap := ContinuousMap.id _
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl }⟩
  have hcl : (singularComplex ℤ (unitInterval × HandleSphere (q + 3))).cycleClass _ (hia 0) =
      (singularComplex ℤ (unitInterval × HandleSphere (q + 3))).cycleClass _ (hia 1) :=
    LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ hi (q + 2))
      ((singularComplex ℤ (HandleSphere (q + 3))).cycleClass a (hcyc a ha))
  have hdiff : push ℤ (i 1) (q + 2) a - push ℤ (i 0) (q + 2) a ∈
      (singularComplex ℤ (unitInterval × HandleSphere (q + 3))).cycles (q + 2) :=
    Submodule.sub_mem _ (hia 1) (hia 0)
  have h0 : (singularComplex ℤ (unitInterval × HandleSphere (q + 3))).cycleClass _ hdiff = 0 := by
    have e : (singularComplex ℤ (unitInterval × HandleSphere (q + 3))).cycleClass _ hdiff =
        (singularComplex ℤ (unitInterval × HandleSphere (q + 3))).cycleClass _ (hia 1) -
          (singularComplex ℤ (unitInterval × HandleSphere (q + 3))).cycleClass _ (hia 0) := rfl
    rw [e, hcl, sub_self]
  obtain ⟨c, hc⟩ : ∃ c : Chains ℤ (unitInterval × HandleSphere (q + 3)) (q + 3),
      boundary ℤ (q + 2) c = push ℤ (i 1) (q + 2) a - push ℤ (i 0) (q + 2) a :=
    ((singularComplex ℤ (unitInterval × HandleSphere (q + 3))).cycleClass_eq_zero_iff hdiff).1 h0
  let μ : C(Disc (q + 3), Disc (q + 3)) :=
    ⟨fun z => ⟨(1 / 2 : ℝ) • z.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 z.2]⟩,
      by fun_prop⟩
  let κ : C(unitInterval × HandleSphere (q + 3), Disc (q + 3)) :=
    ⟨fun p => ⟨((1 + (p.1 : ℝ)) / 2) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 p.2.2, mul_one,
        Real.norm_of_nonneg (by linarith [p.1.2.1])]
      linarith [p.1.2.2]⟩,
      by fun_prop⟩
  have hμ : μ.comp (sphereIncl (q + 3)) = κ.comp (i 0) := ContinuousMap.ext fun θ => by
    refine Subtype.ext ?_
    change (1 / 2 : ℝ) • θ.1 = ((1 + ((0 : unitInterval) : ℝ)) / 2) • θ.1
    rw [Set.Icc.coe_zero, add_zero]
  have hκ : κ.comp (i 1) = sphereIncl (q + 3) := ContinuousMap.ext fun θ => by
    refine Subtype.ext ?_
    change ((1 + ((1 : unitInterval) : ℝ)) / 2) • θ.1 = θ.1
    rw [Set.Icc.coe_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_smul]
  have hD : d - push ℤ μ (q + 3) d - push ℤ κ (q + 3) c ∈
      (singularComplex ℤ (Disc (q + 3))).cycles (q + 3) := by
    change boundary ℤ (q + 2) (d - push ℤ μ (q + 3) d - push ℤ κ (q + 3) c) = 0
    rw [map_sub, map_sub, ← push_boundary, ← push_boundary, hd, hc, map_sub, push_comp,
      push_comp, push_comp, hμ, hκ]
    abel
  have : ContractibleSpace (Disc (q + 3)) := (convex_closedBall _ _).contractibleSpace
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have : Subsingleton ((singularComplex ℤ (Disc (q + 3))).Homology (q + 3)) :=
    Chains.subsingleton_of_contractible ℤ (q + 2)
  obtain ⟨e, he⟩ : ∃ e : Chains ℤ (Disc (q + 3)) (q + 4),
      boundary ℤ (q + 3) e = d - push ℤ μ (q + 3) d - push ℤ κ (q + 3) c :=
    ((singularComplex ℤ (Disc (q + 3))).cycleClass_eq_zero_iff hD).1 (Subsingleton.elim _ _)
  have hNμ : N.comp μ = G := ContinuousMap.ext fun z => hNG (μ z) z (by
    change z.1 = (2 : ℝ) • (1 / 2 : ℝ) • z.1
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul])
  have hNκ : N.comp κ = K := ContinuousMap.ext fun p => hNK (κ p) p.1 p.2 rfl
  have hdm : boundary ℤ (q + 2) d ∈ supportedIn ℤ (discSphere (q + 3)) (q + 2) := by
    rw [hd]
    exact push_sphereIncl_mem q _ a
  have hdm' : boundary ℤ (q + 2) d' ∈ supportedIn ℤ (discSphere (q + 3)) (q + 2) := by
    rw [hd']
    exact push_sphereIncl_mem q _ b
  let E : Set (unitInterval × HandleSphere (q + 3)) := {p | p.1 = 0 ∨ p.1 = 1}
  have hcE : boundary ℤ (q + 2) c ∈ supportedIn ℤ E (q + 2) := by
    rw [hc]
    exact Submodule.sub_mem _ (push_mem_of_forall E (i 1) (fun _ => Or.inr rfl) _ _)
      (push_mem_of_forall E (i 0) (fun _ => Or.inl rfl) _ _)
  have hKE : MapsTo K E A := by
    rintro ⟨t, θ⟩ (h | h)
    · change t = 0 at h
      subst h
      rw [hK0]
      exact hGA (mem_sphere_zero_iff_norm.1 θ.2)
    · change t = 1 at h
      subst h
      exact hK1 θ
  let r : C(unitInterval, unitInterval) :=
    ⟨fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1 / 2),
      continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)⟩
  have hr0 (t : unitInterval) (h : (t : ℝ) < 1 / 4) : r t = 0 :=
    projIcc_of_le_left zero_le_one (by linarith)
  have hr1 (t : unitInterval) (h : 3 / 4 < (t : ℝ)) : r t = 1 :=
    projIcc_of_right_le zero_le_one (by linarith)
  let ρ : C(unitInterval × HandleSphere (q + 3), unitInterval × HandleSphere (q + 3)) :=
    r.prodMap (ContinuousMap.id _)
  let V : Set (unitInterval × HandleSphere (q + 3)) :=
    {p | (p.1 : ℝ) < 1 / 4 ∨ 3 / 4 < (p.1 : ℝ) ∨ p.2 ∉ W₀}
  have hVo : IsOpen V :=
    (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).union
      ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).union
        (hW₀.isOpen_compl.preimage continuous_snd))
  have hEV : E ⊆ V := by
    rintro ⟨t, θ⟩ (h | h)
    · change t = 0 at h
      subst h
      exact Or.inl (by norm_num)
    · change t = 1 at h
      subst h
      exact Or.inr (Or.inl (by norm_num))
  have hKV : MapsTo (K.comp ρ) V A := by
    rintro ⟨t, θ⟩ (h | h | h)
    · change K (r t, θ) ∈ A
      rw [hr0 t h]
      exact hKE (Or.inl rfl)
    · change K (r t, θ) ∈ A
      rw [hr1 t h]
      exact hK1 θ
    · exact hKA _ θ h
  have hHV : MapsTo (H.comp ρ) V Zo := by
    rintro ⟨t, θ⟩ (h | h | h)
    · change H (r t, θ) ∈ Zo
      rw [hr0 t h, ← hQ₀]
      exact (Q₀ θ).2
    · change H (r t, θ) ∈ Zo
      rw [hr1 t h, ← hQ]
      exact (Q θ).2
    · exact hHo _ θ h
  have hΦHV : MapsTo (Φ.comp (H.comp ρ)) V A := hΦ.comp hHV
  have hcV : boundary ℤ (q + 2) c ∈ supportedIn ℤ V (q + 2) := supportedComplex_mono (R := ℤ) hEV (q + 2) hcE
  have hGd := boundary_push_mem (discSphere (q + 3)) A G hGA (q + 2) d hdm
  have hNd := boundary_push_mem (discSphere (q + 3)) A N hNA (q + 2) d hdm
  have hΔd := boundary_push_mem (discSphere (q + 3)) A (Φ.comp Δ) hΔA (q + 2) d' hdm'
  have hKc := boundary_push_mem E A K hKE (q + 2) c hcE
  have hK'c := boundary_push_mem V A (K.comp ρ) hKV (q + 2) c hcV
  have hΦc := boundary_push_mem V A (Φ.comp (H.comp ρ)) hΦHV (q + 2) c hcV
  have step1 : relativeClass A (q + 2) (push ℤ N (q + 3) d) hNd =
      relativeClass A (q + 2) (push ℤ G (q + 3) d) hGd +
        relativeClass A (q + 2) (push ℤ K (q + 3) c) hKc := by
    have hsum : boundary ℤ (q + 2) (push ℤ G (q + 3) d + push ℤ K (q + 3) c) ∈
        supportedIn ℤ A (q + 2) := by
      rw [map_add]
      exact Submodule.add_mem _ hGd hKc
    refine (relativeClass_of_eq_add_boundary A (q + 2) _ _ (push ℤ N (q + 4) e) hNd hsum 0
      (Submodule.zero_mem _) ?_).trans rfl
    rw [add_zero, ← push_boundary, he, map_sub, map_sub, push_comp, push_comp, hNμ, hNκ]
    abel
  have step2 : relativeClass A (q + 2) (push ℤ K (q + 3) c) hKc =
      relativeClass A (q + 2) (push ℤ (K.comp ρ) (q + 3) c) hK'c := by
    have hmem (s t : unitInterval) :
        (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * (r t : ℝ) ∈ unitInterval :=
      convex_Icc (0 : ℝ) 1 t.2 (r t).2 (sub_nonneg.2 s.2.2) s.2.1 (by ring)
    let Ht : ContinuousMap.Homotopy K (K.comp ρ) :=
      { toFun := fun w => K (⟨_, hmem w.1 w.2.1⟩, w.2.2)
        continuous_toFun := by
          refine K.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _)
            (continuous_snd.comp continuous_snd))
          exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
              ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
                (r.continuous.comp (continuous_fst.comp continuous_snd))))
        map_zero_left := fun p => by
          refine congrArg K (Prod.ext (Subtype.ext ?_) rfl)
          change (1 - ((0 : unitInterval) : ℝ)) * (p.1 : ℝ) +
            ((0 : unitInterval) : ℝ) * (r p.1 : ℝ) = p.1
          rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
        map_one_left := fun p => by
          refine congrArg K (Prod.ext (Subtype.ext ?_) rfl)
          change (1 - ((1 : unitInterval) : ℝ)) * (p.1 : ℝ) +
            ((1 : unitInterval) : ℝ) * (r p.1 : ℝ) = r p.1
          rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add] }
    have hfix (s : unitInterval) : ∀ p ∈ E, Ht (s, p) ∈ A := by
      rintro ⟨t, θ⟩ hp
      have ht : r t = t := by
        rcases hp with h | h <;> change t = _ at h <;> subst h
        · exact hr0 0 (by norm_num)
        · exact hr1 1 (by norm_num)
      have e : Ht (s, (t, θ)) = K (t, θ) := by
        refine congrArg K (Prod.ext (Subtype.ext ?_) rfl)
        change (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * (r t : ℝ) = t
        rw [ht]
        ring
      rw [e]
      exact hKE hp
    have hK'E : MapsTo (K.comp ρ) E A := hKV.mono_left hEV
    exact LinearMap.congr_fun (relative_eq_of_homotopy Ht hfix hKE hK'E (q + 3))
      (relativeClass E (q + 2) c hcE)
  have step3 : relativeClass A (q + 2) (push ℤ (K.comp ρ) (q + 3) c) hK'c =
      relativeClass A (q + 2) (push ℤ (Φ.comp (H.comp ρ)) (q + 3) c) hΦc := by
    let j : C(unitInterval × W, unitInterval × HandleSphere (q + 3)) :=
      (ContinuousMap.id _).prodMap ⟨Subtype.val, continuous_subtype_val⟩
    have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap hW.isOpenEmbedding_subtypeVal
    have hcover : range j ∪ V = univ := by
      refine eq_univ_of_forall fun p => ?_
      by_cases hp : p.2 ∈ W
      · exact Or.inl ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
      · exact Or.inr (Or.inr (Or.inr fun h => hp (hWW h)))
    obtain ⟨y, hy⟩ := (Relative.excision ℤ j hVo hj hcover (q + 3)).2
      (relativeClass V (q + 2) c hcV)
    have hjV : MapsTo j (j ⁻¹' V) V := fun _ h => h
    have h1 : MapsTo ((K.comp ρ).comp j) (j ⁻¹' V) A := hKV.comp hjV
    have h2 : MapsTo ((Φ.comp (H.comp ρ)).comp j) (j ⁻¹' V) A := hΦHV.comp hjV
    have hagree : (K.comp ρ).comp j = (Φ.comp (H.comp ρ)).comp j :=
      ContinuousMap.ext fun p => hKH (r p.1) p.2.1 p.2.2
    have hcomp : (Relative.inducedMap ℤ V A (K.comp ρ) hKV).homologyMap (q + 3)
          (relativeClass V (q + 2) c hcV) =
        (Relative.inducedMap ℤ V A (Φ.comp (H.comp ρ)) hΦHV).homologyMap (q + 3)
          (relativeClass V (q + 2) c hcV) := by
      rw [← hy]
      refine (relative_apply_comp j (K.comp ρ) _ rfl hjV hKV h1 (q + 3) y).trans ?_
      refine Eq.trans ?_
        (relative_apply_comp j (Φ.comp (H.comp ρ)) _ rfl hjV hΦHV h2 (q + 3) y).symm
      revert h1
      rw [hagree]
      exact fun _ => rfl
    exact hcomp
  have step4 : relativeClass A (q + 2) (push ℤ (Φ.comp (H.comp ρ)) (q + 3) c) hΦc =
      relativeClass A (q + 2) (push ℤ (Φ.comp Δ) (q + 3) d') hΔd := by
    let ι : C(Zo, Z) := ⟨Subtype.val, continuous_subtype_val⟩
    have hQa : (Relative.complex ℤ (∅ : Set Zo)).cycleClass _
        ((Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Q
          (mapsTo_empty _ _)).maps_cycles ha) =
        (Relative.complex ℤ (∅ : Set Zo)).cycleClass _
          ((Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Δs
            (mapsTo_empty _ _)).maps_cycles hb) := h₁
    have hQ₀a : (Relative.complex ℤ (∅ : Set Zo)).cycleClass _
        ((Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Q₀
          (mapsTo_empty _ _)).maps_cycles ha) = 0 := h₀
    have hsub : (Submodule.Quotient.mk
        (push ℤ Q (q + 2) a - push ℤ Q₀ (q + 2) a - push ℤ Δs (q + 2) b) :
          (Relative.complex ℤ (∅ : Set Zo)).M (q + 2)) ∈
        (Relative.complex ℤ (∅ : Set Zo)).cycles (q + 2) :=
      Submodule.sub_mem _ (Submodule.sub_mem _
        ((Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Q
          (mapsTo_empty _ _)).maps_cycles ha)
        ((Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Q₀
          (mapsTo_empty _ _)).maps_cycles ha))
        ((Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Δs
          (mapsTo_empty _ _)).maps_cycles hb)
    have hzero : (Relative.complex ℤ (∅ : Set Zo)).cycleClass _ hsub = 0 := by
      have e : (Relative.complex ℤ (∅ : Set Zo)).cycleClass _ hsub =
          (Relative.complex ℤ (∅ : Set Zo)).cycleClass _
              ((Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Q
                (mapsTo_empty _ _)).maps_cycles ha) -
            (Relative.complex ℤ (∅ : Set Zo)).cycleClass _
              ((Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Q₀
                (mapsTo_empty _ _)).maps_cycles ha) -
            (Relative.complex ℤ (∅ : Set Zo)).cycleClass _
              ((Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Δs
                (mapsTo_empty _ _)).maps_cycles hb) := rfl
      rw [e, hQa, hQ₀a, sub_zero, sub_self]
    obtain ⟨ww, hww⟩ :=
      ((Relative.complex ℤ (∅ : Set Zo)).cycleClass_eq_zero_iff hsub).1 hzero
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (supportedIn ℤ (∅ : Set Zo) (q + 3)) ww
    have hw : boundary ℤ (q + 2) w =
        push ℤ Q (q + 2) a - push ℤ Q₀ (q + 2) a - push ℤ Δs (q + 2) b := by
      have h : boundary ℤ (q + 2) w -
            (push ℤ Q (q + 2) a - push ℤ Q₀ (q + 2) a - push ℤ Δs (q + 2) b) ∈
          supportedIn ℤ (∅ : Set Zo) (q + 2) :=
        (Submodule.Quotient.eq _).1 hww
      rw [supportedIn_empty_eq_bot] at h
      exact sub_eq_zero.1 ((Submodule.mem_bot ℤ).1 h)
    have e1 : (H.comp ρ).comp (i 1) = ι.comp Q := ContinuousMap.ext fun θ => by
      change H (r 1, θ) = (Q θ : Z)
      rw [hr1 1 (by norm_num), hQ]
    have e0 : (H.comp ρ).comp (i 0) = ι.comp Q₀ := ContinuousMap.ext fun θ => by
      change H (r 0, θ) = (Q₀ θ : Z)
      rw [hr0 0 (by norm_num), hQ₀]
    have eΔ : Δ.comp (sphereIncl (q + 3)) = ι.comp Δs := ContinuousMap.ext hΔ
    have hz : push ℤ (H.comp ρ) (q + 3) c - push ℤ Δ (q + 3) d' - push ℤ ι (q + 3) w ∈
        (singularComplex ℤ Z).cycles (q + 3) := by
      change boundary ℤ (q + 2)
        (push ℤ (H.comp ρ) (q + 3) c - push ℤ Δ (q + 3) d' - push ℤ ι (q + 3) w) = 0
      rw [map_sub, map_sub, ← push_boundary, ← push_boundary, ← push_boundary, hc, hd', hw,
        map_sub, map_sub, map_sub, push_comp, push_comp, push_comp, e1, e0, eΔ, push_comp,
        push_comp, push_comp]
      abel
    have : Subsingleton ((singularComplex ℤ Z).Homology (q + 3)) :=
      Chains.subsingleton_of_contractible ℤ (q + 2)
    obtain ⟨y, hy⟩ : ∃ y : Chains ℤ Z (q + 4), boundary ℤ (q + 3) y =
        push ℤ (H.comp ρ) (q + 3) c - push ℤ Δ (q + 3) d' - push ℤ ι (q + 3) w :=
      ((singularComplex ℤ Z).cycleClass_eq_zero_iff hz).1 (Subsingleton.elim _ _)
    refine relativeClass_of_eq_add_boundary A (q + 2) _ _ (push ℤ Φ (q + 4) y) hΦc hΔd
      (push ℤ (Φ.comp ι) (q + 3) w)
      (push_mem_of_forall A (Φ.comp ι) (fun z => hΦ z.2) _ _) ?_
    rw [← push_boundary, hy, map_sub, map_sub, push_comp, push_comp, push_comp]
    abel
  change relativeClass A (q + 2) (push ℤ N (q + 3) d) hNd =
    relativeClass A (q + 2) (push ℤ G (q + 3) d) hGd +
      relativeClass A (q + 2) (push ℤ (Φ.comp Δ) (q + 3) d') hΔd
  rw [step1, step2, step3, step4]

end Novikov.SmoothCobordism.HandleSlide
