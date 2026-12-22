module

public import Novikov.WallSurgery.Odd.StablyBasedStabilizeAlgebra

@[expose] public section

noncomputable section

open Set Function Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd.Stabilize

theorem pathConnected_of_relative_one {E : Type*} [TopologicalSpace E] [PathConnectedSpace E]
    {S : Set E} (hS : S.Nonempty) (h1 : Subsingleton (Relative.Homology ℤ S 1)) :
    PathConnectedSpace S := by
  classical
  have : Nonempty S := hS.to_subtype
  refine ⟨‹_›, fun a b => ?_⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined (a : E) (b : E)
  set c := Endpoints.pathChain ℤ γ with hc
  have dc : boundary ℤ 0 c = push ℤ (Chains.inclusion S) 0
      (Endpoints.pointChain ℤ b - Endpoints.pointChain ℤ a) := by
    rw [hc, Endpoints.boundary_pathChain, map_sub]
    unfold Endpoints.pointChain
    rw [push_generator, push_generator]
    rfl
  have cyc : (supportedComplex ℤ S).projection.f 1 c ∈ (Relative.complex ℤ S).cycles 1 := by
    refine (Subcomplex.projection_mem_cycles _).2 ?_
    change boundary ℤ 0 c ∈ supportedIn ℤ S 0
    rw [dc]
    exact push_inclusion_mem ℤ S _
  have bd : (supportedComplex ℤ S).projection.f 1 c ∈ (Relative.complex ℤ S).boundaries 1 :=
    ((Relative.complex ℤ S).cycleClass_eq_zero_iff cyc).1 (Subsingleton.elim _ _)
  obtain ⟨d, hd⟩ := ((supportedComplex ℤ S).projection_mem_boundaries).1 bd
  change Chains ℤ E 2 at d
  change c - boundary ℤ 1 d ∈ supportedIn ℤ S 1 at hd
  obtain ⟨w, hw⟩ : c - boundary ℤ 1 d ∈ LinearMap.range (push ℤ (Chains.inclusion S) 1) := by
    rw [range_push_inclusion]
    exact hd
  have dw : boundary ℤ 0 w = Endpoints.pointChain ℤ b - Endpoints.pointChain ℤ a := by
    refine injective_push ℤ (Chains.inclusion S)
      (show Injective (Chains.inclusion S) from Subtype.val_injective) 0 ?_
    rw [push_boundary, hw, map_sub,
      show boundary ℤ 0 (boundary ℤ 1 d) = 0 from (singularComplex ℤ E).d_sq 0 d, sub_zero]
    exact dc
  let χ : Chains ℤ S 0 →ₗ[ℤ] ℤ := linearExtend fun τ => if Joined a (τ (vertex 0)) then 1 else 0
  have pt : ∀ x : S, χ (Endpoints.pointChain ℤ x) = if Joined a x then 1 else 0 := fun x =>
    linearExtend_generator _ _
  have zero : χ.comp (boundary ℤ 0) = 0 := by
    refine hom_ext fun τ => ?_
    have joined : Joined (τ (vertex 0)) (τ (vertex 1)) := by
      let e := Endpoints.intervalHomeomorph
      have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
        ((convex_Icc (𝕜 := ℝ) 0 1).isPathConnected (nonempty_Icc.2 zero_le_one))
      have h := (PathConnectedSpace.joined (e (vertex 0)) (e (vertex 1))).map
        (f := fun t => τ (e.symm t)) (τ.continuous.comp e.symm.continuous)
      simpa only [Homeomorph.symm_apply_apply] using h
    have iff : Joined a (τ (vertex 0)) ↔ Joined a (τ (vertex 1)) :=
      ⟨fun h => h.trans joined, fun h => h.trans joined.symm⟩
    rw [LinearMap.comp_apply, boundary_generator, Fin.sum_univ_two, Endpoints.facet_zero,
      Endpoints.facet_one, map_add, map_smul, map_smul, pt, pt, LinearMap.zero_apply,
      if_congr iff rfl rfl]
    split <;> simp
  have h := LinearMap.congr_fun zero w
  rw [LinearMap.comp_apply, dw, map_sub, pt, pt, LinearMap.zero_apply,
    ite_eq_left (Joined.refl a), sub_eq_zero] at h
  by_contra hn
  rw [ite_eq_right hn] at h
  exact zero_ne_one h

section Fibre

variable {E X Γ : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E] (p : C(E, X)) (hpg : ∀ (g : Γ) e, p (g • e) = p e)

def fibre (S : Set X) : SubMulAction Γ E :=
  ⟨p ⁻¹' S, fun g e he => by
    change p (g • e) ∈ S
    rw [hpg]
    exact he⟩

instance continuousConstSMul_fibre (S : Set X) : ContinuousConstSMul Γ (fibre p hpg S) :=
  ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

include hpg in
theorem mapsTo_smulC_preimage (C : Set X) (g : Γ) :
    MapsTo (smulC (E := E) Γ g) (p ⁻¹' C) (p ⁻¹' C) := fun e he => by
  change p (g • e) ∈ C
  rw [hpg]
  exact he

theorem mapsTo_smulC_fibre (S C : Set X) (g : Γ) :
    MapsTo (smulC (E := fibre p hpg S) Γ g) (Subtype.val ⁻¹' (p ⁻¹' C))
      (Subtype.val ⁻¹' (p ⁻¹' C)) := fun e he => by
  change p (g • e.1) ∈ C
  rw [hpg]
  exact he

theorem quasiIso_inclusion_of_deforms (hp : IsCoveringMap p) {S T : Set X} (hTS : T ⊆ S)
    (h : Deforms S T univ) :
    (OAI.Topology.SingularHomology.inducedMap ℤ (liftIncl p hTS)).QuasiIso := by
  obtain ⟨H, H0, H1, HT, -⟩ := exists_liftDeformation hp h
  let r : C((p ⁻¹' S : Set E), (p ⁻¹' T : Set E)) :=
    ⟨fun e => ⟨(H (1, e)).1, H1 e⟩, (continuous_subtype_val.comp (H.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  refine quasiIso_of_strongDeformation (liftIncl p hTS) r H H0 (fun e => Subtype.ext rfl)
    fun e => Subtype.ext ?_
  change (H (1, liftIncl p hTS e)).1 = e.1
  rw [HT 1 (liftIncl p hTS e) e.2]
  rfl

theorem exists_excisionEquiv (hp : IsCoveringMap p) {O P Ka Kb C : Set X} (hO : IsOpen O)
    (hP : IsOpen P) (hOP : O ∪ P = univ) (hKa : Ka ⊆ O) (hKb : Kb ⊆ P) (hCa : C ⊆ Ka)
    (hCb : C ⊆ Kb) (dO : Deforms O Ka univ) (dP : Deforms P Kb O) (dC : Deforms (Kb ∩ O) C univ)
    (n : ℕ) :
    ∃ Φ : Relative.Homology ℤ (Subtype.val ⁻¹' (p ⁻¹' C) : Set (fibre p hpg Kb)) n ≃ₗ[ℤ]
        Relative.Homology ℤ (p ⁻¹' Ka) n,
      ∀ (g : Γ) x, Φ (relMap _ _ (smulC Γ g) (mapsTo_smulC_fibre p hpg Kb C g) n x) =
        relMap _ _ (smulC Γ g) (mapsTo_smulC_preimage p hpg Ka g) n (Φ x) := by
  have dC' : Deforms (Kb ∩ O) (Kb ∩ C) univ := by
    rwa [inter_eq_right.2 hCb]
  have hCO : C ⊆ O := hCa.trans hKa
  let incP : C((p ⁻¹' P : Set E), E) := ⟨Subtype.val, continuous_subtype_val⟩
  let m₁ := relMap (traceSet p Kb C) (traceSet p Kb O) (ContinuousMap.id _)
    (fun _ he => hCO he) n
  let m₂ := relMap (traceSet p Kb O) (traceSet p P O) (liftIncl p hKb) (fun _ he => he) n
  let m₃ := relMap (traceSet p P O) (p ⁻¹' O) incP (fun _ he => he) n
  let m₄ := relMap (p ⁻¹' Ka) (p ⁻¹' O) (ContinuousMap.id E) (fun _ he => hKa he) n
  have b₁ : Bijective m₁ := quasiIso_enlarge hp hCO dC' n
  have b₂ : Bijective m₂ := quasiIso_liftIncl hp hKb dP n
  have b₃ : Bijective m₃ := by
    refine Relative.excision ℤ incP (hO.preimage p.continuous)
      (hP.preimage p.continuous).isOpenEmbedding_subtypeVal (eq_univ_of_forall fun e => ?_) n
    rcases (hOP.symm ▸ mem_univ (p e) : p e ∈ O ∪ P) with h | h
    · exact Or.inr h
    · exact Or.inl ⟨⟨e, h⟩, rfl⟩
  have b₄ : Bijective m₄ := by
    refine Relative.quasiIso_of_pair ℤ (p ⁻¹' Ka) (p ⁻¹' O) (ContinuousMap.id E)
      (fun _ he => hKa he) (fun m => ?_) (quasiIso_inclusion_of_deforms p hp hKa dO) n
    change Bijective (Homology.map ℤ (ContinuousMap.id E) m)
    rw [Homology.map_id]
    exact bijective_id
  let E₄ := LinearEquiv.ofBijective m₄ b₄
  let Φ := (((LinearEquiv.ofBijective m₁ b₁).trans (LinearEquiv.ofBijective m₂ b₂)).trans
    (LinearEquiv.ofBijective m₃ b₃)).trans E₄.symm
  have spec : ∀ x, m₄ (Φ x) = m₃ (m₂ (m₁ x)) := fun x => E₄.apply_symm_apply _
  refine ⟨Φ, fun g x => b₄.1 ?_⟩
  have c₄ : ∀ y, m₄ (relMap _ _ (smulC Γ g) (mapsTo_smulC_preimage p hpg Ka g) n y) =
      relMap _ _ (smulC Γ g) (mapsTo_smulC_preimage p hpg O g) n (m₄ y) := fun y => by
    refine (relMap_comp (smulC (E := E) Γ g) (ContinuousMap.id E) _ _ n y).trans
      (Eq.trans ?_ (relMap_comp (ContinuousMap.id E) (smulC (E := E) Γ g) _ _ n y).symm)
    rfl
  have c₁ : ∀ y, m₁ (relMap _ _ (smulC Γ g) (mapsTo_smulC_fibre p hpg Kb C g) n y) =
      relMap _ _ (smulC Γ g) (mapsTo_smulC_fibre p hpg Kb O g) n (m₁ y) := fun y => by
    simp only [m₁]
    refine (relMap_comp (smulC (E := fibre p hpg Kb) Γ g) (ContinuousMap.id _) _ _ n y).trans
      (Eq.trans ?_ (relMap_comp (ContinuousMap.id _) (smulC (E := fibre p hpg Kb) Γ g) _ _ n
        y).symm)
    rfl
  have c₂ : ∀ y, m₂ (relMap _ _ (smulC Γ g) (mapsTo_smulC_fibre p hpg Kb O g) n y) =
      relMap _ _ (smulC Γ g) (mapsTo_smulC_fibre p hpg P O g) n (m₂ y) := fun y => by
    refine (relMap_comp (smulC (E := fibre p hpg Kb) Γ g) (liftIncl p hKb) _ _ n y).trans
      (Eq.trans ?_ (relMap_comp (liftIncl p hKb) (smulC (E := fibre p hpg P) Γ g) _ _ n y).symm)
    rfl
  have c₃ : ∀ y, m₃ (relMap _ _ (smulC Γ g) (mapsTo_smulC_fibre p hpg P O g) n y) =
      relMap _ _ (smulC Γ g) (mapsTo_smulC_preimage p hpg O g) n (m₃ y) := fun y => by
    refine (relMap_comp (smulC (E := fibre p hpg P) Γ g) incP _ _ n y).trans
      (Eq.trans ?_ (relMap_comp incP (smulC (E := E) Γ g) _ _ n y).symm)
    rfl
  exact (spec _).trans (((congrArg (fun y => m₃ (m₂ y)) (c₁ x)).trans
    ((congrArg m₃ (c₂ _)).trans (c₃ _))).trans
    ((congrArg (relMap _ _ (smulC (E := E) Γ g) (mapsTo_smulC_preimage p hpg O g) n)
      (spec x).symm).trans (c₄ _).symm))

end Fibre

end Novikov.WallSurgery.Odd.Stabilize
