module

public import Novikov.SimplexCoordinates
public import Novikov.FiberModel

@[expose] public section

noncomputable section

open Set Function
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup

namespace Novikov

def coordinateTail (N : ℕ) : C(Simplex N, Fin N → ℝ) :=
  ⟨fun s i => s.1 i.succ,
    continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val⟩

theorem coordinateTail_closed {N : ℕ} (s : Simplex N) : coordinateTail N s ∈ closedCoordinates N := by
  have h : ∑ i, s.1 i = 1 := s.2.2
  rw [Fin.sum_univ_succ] at h
  refine ⟨fun i => s.2.1 i.succ,?_⟩
  change ∑ i : Fin N, s.1 i.succ ≤ 1
  linarith [show 0 ≤ s.1 0 from s.2.1 0]

theorem coordinatePoint_tail {N : ℕ} (s : Simplex N) :
    coordinatePoint ⟨coordinateTail N s,coordinateTail_closed s⟩ = s := by
  have h : ∑ i, s.1 i = 1 := s.2.2
  rw [Fin.sum_univ_succ] at h
  refine Subtype.ext (funext fun i => ?_)
  cases i using Fin.cases with
  | zero =>
    change 1 - ∑ i : Fin N, s.1 i.succ = s.1 0
    linarith
  | succ i => rfl

theorem coordinateTail_injective (N : ℕ) : Function.Injective (coordinateTail N) := by
  intro a b h
  rw [← coordinatePoint_tail a,← coordinatePoint_tail b]
  exact congrArg coordinatePoint (Subtype.ext h)

theorem not_mem_boundary_of_open {N : ℕ} {s : Simplex N}
    (h : coordinateTail N s ∈ openCoordinates N) : s ∉ SimplexBoundary.boundary N := by
  rintro ⟨i,hi⟩
  have hsum : ∑ i, s.1 i = 1 := s.2.2
  rw [Fin.sum_univ_succ] at hsum
  cases i using Fin.cases with
  | zero =>
    have h2 : ∑ i : Fin N, s.1 i.succ < 1 := h.2
    have h0 : s.1 0 = 0 := hi
    linarith
  | succ i => exact (h.1 i).ne' hi

def barycenterCoordinates (N : ℕ) : Fin N → ℝ := fun _ => ((N:ℝ)+1)⁻¹

theorem barycenterCoordinates_mem (N : ℕ) : barycenterCoordinates N ∈ openCoordinates N := by
  refine ⟨fun _ => inv_pos.mpr (by positivity),?_⟩
  unfold barycenterCoordinates
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← div_eq_mul_inv,
    div_lt_one (by positivity)]
  exact lt_add_one _

def centeredTail {N : ℕ} (y : Fin N → ℝ) : C(Simplex N, Fin N → ℝ) :=
  ⟨fun s => coordinateTail N s - y,(coordinateTail N).continuous.sub continuous_const⟩

def simplexCycle {N : ℕ} (y : Fin N → ℝ) : Chains ℤ (Fin N → ℝ) N :=
  Chains.push ℤ (centeredTail y) N (Chains.generator (ContinuousMap.id (Simplex N)))

theorem simplexCycle_nontorsion (N : ℕ) (y : Fin (N+1) → ℝ) (hy : y ∈ openCoordinates (N+1))
    (k : ℚ) (w : Chains ℚ (Fin (N+1) → ℝ) (N+1))
    (hw : w ∈ Chains.supportedIn ℚ {0}ᶜ (N+1))
    (h : Chains.boundary ℚ N w = k • Chains.boundary ℚ N
      (Chains.generator (centeredTail y))) : k = 0 := by
  induction N generalizing k with
  | zero =>
    let φ : Chains ℚ (Fin (0+1) → ℝ) 0 →ₗ[ℚ] ℚ :=
      Chains.linearExtend fun σ₀ => if 0 < σ₀ (vertex 0) 0 then 1 else 0
    have : ContractibleSpace (Simplex 1) :=
      (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin 2)).contractibleSpace
        ⟨_,(vertex (0 : Fin 2)).2⟩
    have hφ (σ₀ : SingularSimplex (Fin (0+1) → ℝ) 1) :
        φ (Chains.boundary ℚ 0 (Chains.generator σ₀)) =
          (if 0 < σ₀ (vertex 1) 0 then 1 else 0) - (if 0 < σ₀ (vertex 0) 0 then 1 else 0) := by
      rw [Chains.boundary_generator,Fin.sum_univ_two,map_add,map_smul,map_smul]
      simp only [φ,Chains.linearExtend_generator,ContinuousMap.comp_apply,facet_vertex,
        Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul]
      exact (sub_eq_add_neg _ _).symm
    have hzero : φ (Chains.boundary ℚ 0 w) = 0 := by
      have key : w ∈ LinearMap.ker (φ.comp (Chains.boundary ℚ 0)) := by
        refine (Chains.supported_le (R := ℚ) (S := Chains.simplicesIn {0}ᶜ 1)
          (M := LinearMap.ker (φ.comp (Chains.boundary ℚ 0))) fun σ₀ hσ => ?_) hw
        have hne (t : Simplex 1) : σ₀ t 0 ≠ 0 := fun e =>
          hσ t (funext fun i => by rw [Fin.eq_zero i]; exact e)
        have hc : Continuous fun t : Simplex 1 => σ₀ t 0 :=
          (continuous_apply 0).comp σ₀.continuous
        have hs (a b : Simplex 1) (ha : 0 < σ₀ a 0) : 0 < σ₀ b 0 := by
          by_contra hb
          obtain ⟨t,ht⟩ := intermediate_value_univ b a hc ⟨not_lt.mp hb,ha.le⟩
          exact hne t ht
        rw [LinearMap.mem_ker,LinearMap.comp_apply,hφ,sub_eq_zero]
        exact ite_congr (propext ⟨hs _ _,hs _ _⟩) (fun _ => rfl) fun _ => rfl
      exact LinearMap.mem_ker.mp key
    have h0 := hy.1 0
    have h1 : y 0 < 1 := by
      have h := hy.2
      rwa [Fin.sum_univ_one] at h
    have e1 : centeredTail y (vertex (1 : Fin 2)) 0 = 1 - y 0 := by
      change (vertex (1 : Fin 2) : Simplex 1).1 (Fin.succ 0) - y 0 = 1 - y 0
      rw [show (vertex (1 : Fin 2) : Simplex 1).1 (Fin.succ 0) = 1 from
        Pi.single_eq_same (M := fun _ : Fin 2 => ℝ) 1 1]
    have e0 : centeredTail y (vertex (0 : Fin 2)) 0 = 0 - y 0 := by
      change (vertex (0 : Fin 2) : Simplex 1).1 (Fin.succ 0) - y 0 = 0 - y 0
      rw [show (vertex (0 : Fin 2) : Simplex 1).1 (Fin.succ 0) = 0 from
        Pi.single_eq_of_ne (M := fun _ : Fin 2 => ℝ) (show (1 : Fin 2) ≠ 0 by decide) 1]
    rw [h,map_smul,hφ,e1,e0,ite_eq_left (sub_pos.mpr h1),
      ite_eq_right (by linarith : ¬ (0:ℝ) < 0 - y 0),sub_zero,smul_eq_mul,mul_one] at hzero
    exact hzero
  | succ N ih =>
    let U : Set (Fin (N+2) → ℝ) :=
      {x | (∃ i : Fin (N+1), x i.castSucc ≠ 0) ∨ 0 < x (Fin.last (N+1))}
    let V : Set (Fin (N+2) → ℝ) :=
      {x | (∃ i : Fin (N+1), x i.castSucc ≠ 0) ∨ x (Fin.last (N+1)) < 0}
    have hex : IsOpen {x : Fin (N+2) → ℝ | ∃ i : Fin (N+1), x i.castSucc ≠ 0} := by
      rw [ofPred_exists]
      exact isOpen_iUnion fun i => isOpen_ne_fun (continuous_apply _) continuous_const
    have hU : IsOpen U := hex.union (isOpen_lt continuous_const (continuous_apply _))
    have hV : IsOpen V := hex.union (isOpen_lt (continuous_apply _) continuous_const)
    have hUV : U ∪ V = {0}ᶜ := by
      ext x
      constructor
      · rintro ((⟨i,hi⟩ | hl) | (⟨i,hi⟩ | hl)) rfl
        · exact hi rfl
        · exact lt_irrefl _ hl
        · exact hi rfl
        · exact lt_irrefl _ hl
      · intro hx
        by_cases hc : ∃ i : Fin (N+1), x i.castSucc ≠ 0
        · exact Or.inl (Or.inl hc)
        have hl : x (Fin.last (N+1)) ≠ 0 := by
          intro hl
          refine hx (funext fun i => ?_)
          cases i using Fin.lastCases with
          | last => exact hl
          | cast i => exact not_not.mp fun hi => hc ⟨i,hi⟩
        rcases lt_or_gt_of_ne hl with hl | hl
        · exact Or.inr (Or.inr hl)
        · exact Or.inl (Or.inr hl)
    let τ (i : Fin (N+3)) : C(Simplex (N+1), Fin (N+2) → ℝ) := (centeredTail y).comp (facet i)
    have htail (i : Fin (N+3)) (s : Simplex (N+1)) (j : Fin (N+2)) :
        τ i s j = (facet i s : Simplex (N+2)).1 j.succ - y j := rfl
    have hself (i : Fin (N+3)) (s : Simplex (N+1)) : (facet i s : Simplex (N+2)).1 i = 0 :=
      SimplexCone.facet_apply_self i s
    have hlast (s : Simplex (N+1)) : τ (Fin.last (N+2)) s (Fin.last (N+1)) < 0 := by
      rw [htail,Fin.succ_last,hself,zero_sub,neg_lt_zero]
      exact hy.1 _
    have hτV (s : Simplex (N+1)) : τ (Fin.last (N+2)) s ∈ V := Or.inr (hlast s)
    have hτU (i : Fin (N+3)) (hi : i ≠ Fin.last (N+2)) (s : Simplex (N+1)) : τ i s ∈ U := by
      by_cases hc : ∃ j : Fin (N+1), τ i s j.castSucc ≠ 0
      · exact Or.inl hc
      have hz (j : Fin (N+1)) : (facet i s : Simplex (N+2)).1 j.castSucc.succ = y j.castSucc :=
        sub_eq_zero.mp (not_not.mp fun hj => hc ⟨j,hj⟩)
      have hi0 : i = 0 := by
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.lastCases with
          | last => exact (hi (Fin.succ_last _)).elim
          | cast i =>
            have h := hz i
            rw [hself] at h
            exact ((hy.1 _).ne h).elim
      subst i
      refine Or.inr ?_
      have hsum : ∑ j, (facet 0 s : Simplex (N+2)).1 j = 1 := (facet 0 s).2.2
      rw [Fin.sum_univ_succ,hself,zero_add,Fin.sum_univ_castSucc] at hsum
      simp only [hz] at hsum
      have hs := hy.2
      rw [Fin.sum_univ_castSucc] at hs
      rw [htail]
      linarith
    let A : Chains ℚ (Fin (N+2) → ℝ) (N+1) := ∑ i : Fin (N+2),
      (-1 : ℚ)^(i.castSucc : Fin (N+3)).val • Chains.generator (τ i.castSucc)
    let G : Chains ℚ (Fin (N+2) → ℝ) (N+1) := Chains.generator (τ (Fin.last (N+2)))
    have hA : A ∈ Chains.supportedIn ℚ U (N+1) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Chains.generator_mem_supported (R := ℚ) (hτU _ (Fin.castSucc_lt_last i).ne))
    have hB : G ∈ Chains.supportedIn ℚ V (N+1) :=
      Chains.generator_mem_supported (R := ℚ) hτV
    have hbd : Chains.boundary ℚ (N+1) (Chains.generator (centeredTail y)) =
        A + (-1 : ℚ)^(Fin.last (N+2)).val • G := by
      rw [Chains.boundary_generator,Fin.sum_univ_castSucc]
    obtain ⟨y0,-,hy0⟩ := Excision.exists_small_representative (R := ℚ) hU hV w
      (show w ∈ Chains.supportedIn ℚ (U ∪ V) (N+2) from hUV.symm ▸ hw) (by
        refine (Subcomplex.projection_mem_cycles _).mpr ?_
        change Chains.boundary ℚ (N+1) w ∈ Excision.smallChains ℚ U V (N+1)
        rw [Excision.smallChains_eq_sup,h,hbd]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.mem_sup_left hA)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ hB))))
    rw [Excision.smallChains_eq_sup] at hy0
    obtain ⟨aU,haU,aV,haV,haUV⟩ := Submodule.mem_sup.mp hy0
    have hsum : Chains.boundary ℚ (N+1) aU + Chains.boundary ℚ (N+1) aV =
        k • A + (k * (-1 : ℚ)^(Fin.last (N+2)).val) • G := by
      rw [← map_add,haUV,map_sub,boundary_square,sub_zero,h,hbd,smul_add,smul_smul]
    let c := (k * (-1 : ℚ)^(Fin.last (N+2)).val) • G - Chains.boundary ℚ (N+1) aV
    have hcV : c ∈ Chains.supportedIn ℚ V (N+1) :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hB) ((Chains.supportedComplex ℚ V).d_mem haV)
    have hcU : c ∈ Chains.supportedIn ℚ U (N+1) := by
      have e : c = Chains.boundary ℚ (N+1) aU - k • A := by
        rw [eq_sub_iff_add_eq]
        change (_ - _) + _ = _
        rw [eq_sub_of_add_eq hsum]
        abel
      rw [e]
      exact Submodule.sub_mem _ ((Chains.supportedComplex ℚ U).d_mem haU) (Submodule.smul_mem _ _ hA)
    have hc : c ∈ Chains.supportedIn ℚ (U ∩ V) (N+1) := by
      change c ∈ Finsupp.supported ℚ ℚ (Chains.simplicesIn (U ∩ V) (N+1))
      rw [show Chains.simplicesIn (U ∩ V) (N+1) =
          Chains.simplicesIn U (N+1) ∩ Chains.simplicesIn V (N+1) from
        Set.ext fun σ₀ => ⟨fun h => ⟨fun t => (h t).1,fun t => (h t).2⟩,
          fun h t => ⟨h.1 t,h.2 t⟩⟩,Finsupp.supported_inter]
      exact ⟨hcU,hcV⟩
    let π : C(Fin (N+2) → ℝ, Fin (N+1) → ℝ) :=
      ⟨fun x i => x i.castSucc,continuous_pi fun i => continuous_apply i.castSucc⟩
    let y' : Fin (N+1) → ℝ := fun i => y i.castSucc
    have hy' : y' ∈ openCoordinates (N+1) := by
      refine ⟨fun i => hy.1 _,?_⟩
      have hs := hy.2
      rw [Fin.sum_univ_castSucc] at hs
      exact lt_of_le_of_lt (le_add_of_nonneg_right (hy.1 (Fin.last (N+1))).le) hs
    have hπ : MapsTo π (U ∩ V) {0}ᶜ := by
      rintro x ⟨hu,hv⟩ h0
      have hz (i : Fin (N+1)) : x i.castSucc = 0 := congrFun h0 i
      rcases hu with ⟨i,hi⟩ | hu
      · exact hi (hz i)
      rcases hv with ⟨i,hi⟩ | hv
      · exact hi (hz i)
      exact lt_asymm hu hv
    have hπτ : π.comp (τ (Fin.last (N+2))) = centeredTail y' := by
      refine ContinuousMap.ext fun s => funext fun j => ?_
      change (facet (Fin.last (N+2)) s : Simplex (N+2)).1 j.castSucc.succ - y j.castSucc =
        s.1 j.succ - y j.castSucc
      have e := SimplexCone.facet_apply_succAbove (Fin.last (N+2)) s j.succ
      rw [Fin.succAbove_last,← Fin.succ_castSucc] at e
      exact congrArg (· - y j.castSucc) e
    have key := ih y' hy' (k * (-1 : ℚ)^(Fin.last (N+2)).val)
      (Chains.push ℚ π (N+1) c) (chains_push_supported π hπ hc) (by
        rw [← Chains.push_boundary]
        change Chains.push ℚ π N (Chains.boundary ℚ N
          ((k * (-1 : ℚ)^(Fin.last (N+2)).val) • G - Chains.boundary ℚ (N+1) aV)) = _
        rw [map_sub,boundary_square,sub_zero,map_smul,map_smul,Chains.push_boundary,
          Chains.push_generator,hπτ])
    exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero _ (by norm_num))

end Novikov
