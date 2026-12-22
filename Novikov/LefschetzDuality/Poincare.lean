module

public import Novikov.LefschetzDuality.Sheets
public import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public section

noncomputable section

open Set Function Topology Metric OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.LefschetzDuality

universe u v w

set_option maxSynthPendingDepth 3

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E M : Type u} [TopologicalSpace E]
  [TopologicalSpace M] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, M)}
  {hf : IsQuotientCoveringMap f π} {N : ℕ} {μ : OrientationFamily M N}

variable (R) in
def augmentSheets (S : C(Fin N → ℝ, E)) : Chains R E 0 →ₗ[R] MonoidAlgebra R π := by
  classical
  exact linearExtend fun σ =>
    if h : ∃ p : π × SingularSimplex (Fin N → ℝ) 0, σ = ((translate π p.1).comp S).comp p.2
    then MonoidAlgebra.single h.choose.1 1 else 0

variable {V : Set M} {e : (Fin N → ℝ) ≃ₜ V} (S : Sheet hf V e)

include S in
lemma augmentSheets_push (g : π) (c : Chains R (Fin N → ℝ) 0) :
    augmentSheets R S.lift (push R ((translate π g).comp S.lift) 0 c) =
      Chains.augment R c • MonoidAlgebra.single g 1 := by
  classical
  induction c using Chains.induction with
  | z => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, add_smul]
  | unit τ a =>
    have h : ∃ p : π × SingularSimplex (Fin N → ℝ) 0,
        ((translate π g).comp S.lift).comp τ = ((translate π p.1).comp S.lift).comp p.2 :=
      ⟨(g, τ), rfl⟩
    rw [map_smul, map_smul, push_generator, map_smul]
    unfold augmentSheets
    rw [linearExtend_generator, dite_eq_left h, ← (S.inj h.choose_spec).1]
    congr 1
    rw [show Chains.augment R (generator τ : Chains R (Fin N → ℝ) 0) = 1 from
      linearExtend_generator _ _]
    rw [smul_eq_mul, mul_one]

include S in
lemma augmentSheets_sum (y : π →₀ Chains R (Fin N → ℝ) 0) :
    augmentSheets R S.lift (sheetSum R S.lift 0 y) =
      y.sum fun g c => Chains.augment R c • MonoidAlgebra.single g 1 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, Finsupp.sum_add_index']
    · intro g
      rw [map_zero, zero_smul]
    · intro g c d
      rw [map_add, add_smul]
  | single g c =>
    rw [sheetSum_single, augmentSheets_push S, Finsupp.sum_single_index]
    rw [map_zero, zero_smul]

lemma augment_boundary (w : Chains R (Fin N → ℝ) 1) :
    Chains.augment R (boundary R 0 w) = 0 := by
  induction w using Chains.induction with
  | z => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | unit τ a =>
    rw [map_smul, map_smul, boundary_generator, map_sum, Fin.sum_univ_two]
    have h : ∀ σ : SingularSimplex (Fin N → ℝ) 0, Chains.augment R (generator σ) = 1 :=
      fun σ => linearExtend_generator _ _
    simp [h]

include S in
lemma augmentSheets_boundary (w : Chains R E 1) (hw : w ∈ supportedIn R (f ⁻¹' V) 1) :
    augmentSheets R S.lift (boundary R 0 w) = (0 : MonoidAlgebra R π) := by
  obtain ⟨y, -, rfl⟩ := exists_sheetSum S Subset.rfl w hw
  rw [sheetSum_boundary, augmentSheets_sum S]
  refine Finset.sum_eq_zero fun g _ => ?_
  change Chains.augment R (y.mapRange (boundary R 0) (map_zero _) g) • _ = 0
  rw [Finsupp.mapRange_apply, augment_boundary, zero_smul]

include S in
lemma augmentSheets_deck (a : MonoidAlgebra R π) (c : Chains R (Fin N → ℝ) 0) :
    augmentSheets R S.lift (deckSum R π 0 a (push R S.lift 0 c)) =
      Chains.augment R c • bar a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, smul_add]
  | single g r =>
    rw [deckSum_single, map_smul, push_comp, augmentSheets_push S, bar_single, smul_comm]
    congr 1
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

lemma cycle_point (c : Chains R (Fin N → ℝ) 0) :
    ∃ w, c - Chains.augment R c • generator (ContinuousMap.const (Simplex 0) (0 : Fin N → ℝ)) =
      boundary R 0 w := by
  set c' := c - Chains.augment R c • generator (ContinuousMap.const (Simplex 0) (0 : Fin N → ℝ))
    with hc'
  have h0 : Chains.augment R c' = 0 := by
    rw [hc', map_sub, map_smul, show Chains.augment R
      (generator (ContinuousMap.const (Simplex 0) (0 : Fin N → ℝ))) = 1 from
        linearExtend_generator _ _, smul_eq_mul, mul_one, sub_self]
  have hcyc : c' ∈ (singularComplex R (Fin N → ℝ)).cycles 0 := Complex.mem_cycles_zero _ _
  have h1 : (singularComplex R (Fin N → ℝ)).cycleClass c' hcyc = 0 := by
    refine (OAI.Topology.SingularHomology.Homology.equivOfPathConnected R (Fin N → ℝ)).injective ?_
    rw [map_zero]
    exact (OAI.Topology.SingularHomology.Homology.augment_cycleClass R c' hcyc).trans h0
  obtain ⟨w, hw⟩ := ((singularComplex R (Fin N → ℝ)).cycleClass_eq_zero_iff hcyc).mp h1
  exact ⟨w, hw.symm⟩

lemma cycle_boundary (p : ℕ) (c : Chains R (Fin N → ℝ) (p + 1))
    (hc : boundary R p c = 0) : ∃ w, c = boundary R (p + 1) w := by
  have : Subsingleton ((singularComplex R (Fin N → ℝ)).Homology (p + 1)) :=
    Chains.subsingleton_of_contractible R p
  have hcyc : c ∈ (singularComplex R (Fin N → ℝ)).cycles (p + 1) := hc
  obtain ⟨w, hw⟩ := ((singularComplex R (Fin N → ℝ)).cycleClass_eq_zero_iff hcyc).mp
    (Subsingleton.elim (α := (singularComplex R (Fin N → ℝ)).Homology (p + 1)) _ _)
  exact ⟨w, hw.symm⟩

include S in
lemma groupCap_point (ψ : Chains R E N →ₗ[R] MonoidAlgebra R π)
    (c : Chains R (Fin N → ℝ) N) :
    Bounds R f V 0 (groupCapAt R π 0 N N (zero_add N) ψ (push R S.lift N c) -
      deckSum R π 0 (ψ (push R S.lift N c))
        (push R S.lift 0 (generator (ContinuousMap.const (Simplex 0) (0 : Fin N → ℝ))))) := by
  induction c using Chains.induction with
  | z =>
    simp only [map_zero, LinearMap.zero_apply, sub_self]
    exact Bounds.zero
  | add x y hx hy =>
    have e' := hx.add hy
    simp only [map_add, LinearMap.add_apply] at e' ⊢
    rwa [sub_add_sub_comm] at e'
  | unit τ a =>
    simp only [map_smul, LinearMap.smul_apply, ← smul_sub]
    refine Bounds.smul ?_ a
    rw [push_generator, groupCapAt_generator]
    have hback : (S.lift.comp τ).comp (backFace N N (by omega)) = S.lift.comp τ := by
      have h : backFace N N (by omega) = ContinuousMap.id (Simplex N) := by
        have h' : (fun i : Fin (N + 1) => (⟨N - N + i.val, by omega⟩ : Fin (N + 1))) = id := by
          funext i
          exact Fin.ext (show N - N + i.val = i.val by omega)
        unfold backFace
        rw [h']
        ext1 x
        exact OAI.Analysis.FunctionSimplex.stdSimplex.map_id_apply x
      rw [h, ContinuousMap.comp_id]
    have hfront : (S.lift.comp τ).comp (frontFace 0 N (by omega)) =
        S.lift.comp (τ.comp (frontFace 0 N (by omega))) := rfl
    rw [hback, hfront, ← push_generator R S.lift, ← push_generator R S.lift, ← map_sub]
    obtain ⟨w, hw⟩ := cycle_point (R := R)
      (generator (τ.comp (frontFace 0 N (by omega))) : Chains R (Fin N → ℝ) 0)
    rw [show Chains.augment R (generator (τ.comp (frontFace 0 N (by omega))) :
      Chains R (Fin N → ℝ) 0) = 1 from linearExtend_generator _ _, one_smul] at hw
    rw [← map_sub (push R S.lift 0), hw]
    refine ⟨deckSum R π 1 (ψ (push R S.lift N (generator τ))) (push R S.lift 1 w), ?_, ?_⟩
    · refine deckSum_supported R π (fun g x hx => preimage_invariant hf V g x hx) _
        (push_supportedIn R S.lift (A := univ) (fun x _ => ?_) 1 (mem_supportedIn_univ w))
      change f (S.lift x) ∈ V
      rw [S.lift_spec]
      exact (e x).2
    · rw [deckSum_boundary]
      exact congrArg _ (push_boundary R S.lift 0 w)

include S in
lemma sheet_boundary (p : ℕ) (y : π →₀ Chains R (Fin N → ℝ) (p + 1))
    (hcy : boundary R p (sheetSum R S.lift (p + 1) y) = 0) :
    Bounds R f V (p + 1) (sheetSum R S.lift (p + 1) y) := by
  have hy : ∀ g, boundary R p (y g) = 0 := by
    intro g
    have h1 := congrArg (sheetPart S.lift g p) hcy
    rwa [sheetSum_boundary, sheetPart_sum S, Finsupp.mapRange_apply, map_zero] at h1
  rw [sheetSum, Finsupp.lsum_apply]
  refine Finset.sum_induction _ (Bounds R f V (p + 1)) (fun _ _ => Bounds.add) Bounds.zero
    fun g _ => ?_
  obtain ⟨w, hw⟩ := cycle_boundary p (y g) (hy g)
  refine ⟨push R ((translate π g).comp S.lift) (p + 2) w, ?_, ?_⟩
  · refine push_supportedIn R _ (A := univ) (fun x _ => ?_) (p + 2) (mem_supportedIn_univ w)
    change f (g • S.lift x) ∈ V
    rw [map_smul_eq hf, S.lift_spec]
    exact (e x).2
  · change push R ((translate π g).comp S.lift) (p + 1) (y g) = _
    rw [hw, push_boundary]

include S in
lemma dual_sheet [T2Space M] (hV : IsOpen V) : Dual R hf μ V := by
  classical
  have hMlc : True := trivial
  let j : C(Fin N → ℝ, M) := ⟨fun x => (e x).1, continuous_subtype_val.comp e.continuous⟩
  have hj : IsOpenEmbedding j := hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hjr : range j = V := by
    refine Subset.antisymm (range_subset_iff.mpr fun x => (e x).2) fun y hy => ?_
    exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hfs : f.comp S.lift = j := ContinuousMap.ext S.lift_spec
  set K : ℝ → Set M := fun r => j '' closedBall 0 r with hKdef
  have hKc : ∀ r, IsCompact (K r) := fun r => (isCompact_closedBall 0 r).image j.continuous
  have hKV : ∀ r, K r ⊆ V := fun r => by
    rw [← hjr]
    exact image_subset_range _ _
  have hpre : ∀ r, j ⁻¹' (K r)ᶜ = ballRadius N r := fun r => by
    rw [preimage_compl, hj.injective.preimage_image]
    rfl
  have hcof : ∀ L : Set M, IsCompact L → L ⊆ V → ∃ r, 0 ≤ r ∧ L ⊆ K r := by
    intro L hL hLV
    have hc : IsCompact (j ⁻¹' L) := hj.isInducing.isCompact_preimage' hL (hjr ▸ hLV)
    obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
    refine ⟨max r 0, le_max_right _ _, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ : y ∈ range j := hjr ▸ hLV hy
    exact mem_image_of_mem j (closedBall_subset_closedBall (le_max_left _ _) (hr hy))
  have data : ∀ r, 0 ≤ r → ∀ z, IsRep μ V (K r) (hKc r) z →
      ∃ z₀ : Chains ℤ (Fin N → ℝ) N, push ℤ j N z₀ = z ∧
        IsRelCycle ℤ (ballRadius N r) N z₀ ∧
        ∀ h : (supportedComplex ℤ ({0}ᶜ : Set (Fin N → ℝ))).projection.f N z₀ ∈
            (Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).cycles N,
          ∃ ε : Relative.Homology ℤ ({0}ᶜ : Set (Fin N → ℝ)) N ≃ₗ[ℤ] ℤ,
            ε ((Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).cycleClass _ h) = 1 := by
    intro r hr z hz
    have hzm : z ∈ (supportedIn ℤ (univ : Set (Fin N → ℝ)) N).map (push ℤ j N) := by
      rw [map_supportedIn ℤ j hj.isInducing, image_univ, hjr]
      exact hz.supported
    obtain ⟨z₀, -, hz₀⟩ := hzm
    refine ⟨z₀, hz₀, ?_, fun h => ?_⟩
    · have key : ∀ (n : ℕ) (z₀ : Chains ℤ (Fin N → ℝ) n) (L : Set M),
          (supportedComplex ℤ L).projection.f n (push ℤ j n z₀) ∈ (Relative.complex ℤ L).cycles n →
            IsRelCycle ℤ (j ⁻¹' L) n z₀ := by
        intro n z₀ L h
        cases n with
        | zero => trivial
        | succ n =>
          change boundary ℤ n z₀ ∈ supportedIn ℤ (j ⁻¹' L) n
          refine supportedIn_preimage ℤ j hj.isEmbedding _ ?_
          rw [push_boundary]
          exact (Subcomplex.projection_mem_cycles _).mp h
      have := key N z₀ (K r)ᶜ (by rw [hz₀]; exact hz.relative)
      rwa [hpre] at this
    · have h0K : j 0 ∈ K r := mem_image_of_mem j (mem_closedBall_self hr)
      obtain ⟨hμ, ε, hε⟩ := μ.isLocalGenerator (K r) (hKc r) (j 0) h0K
      have hsame : ∀ hz' : (supportedComplex ℤ ({j 0}ᶜ : Set M)).projection.f N z ∈
          (Relative.complex ℤ ({j 0}ᶜ : Set M)).cycles N,
          (Relative.complex ℤ ({j 0}ᶜ : Set M)).cycleClass _ hz' =
            (Relative.complex ℤ ({j 0}ᶜ : Set M)).cycleClass _ hμ := by
        intro hz'
        refine ((Relative.complex ℤ ({j 0}ᶜ : Set M)).cycleClass_eq_iff hz' hμ).mpr ?_
        have hsub : supportedIn ℤ (K r)ᶜ N ≤ supportedIn ℤ ({j 0}ᶜ : Set M) N :=
          fun c hc => supportedComplex_mono
            (compl_subset_compl.mpr (singleton_subset_iff.mpr h0K)) N hc
        obtain ⟨b, ⟨y, rfl⟩, s, hs, he⟩ := Submodule.mem_sup.mp hz.homologous
        have h1 : (supportedComplex ℤ ({j 0}ᶜ : Set M)).projection.f N (z - μ.chain (K r) (hKc r)) ∈
            (Relative.complex ℤ ({j 0}ᶜ : Set M)).boundaries N := by
          refine (Subcomplex.projection_mem_boundaries _).mpr ⟨y, ?_⟩
          change z - μ.chain (K r) (hKc r) - boundary ℤ N y ∈ supportedIn ℤ ({j 0}ᶜ : Set M) N
          rw [← he, add_sub_cancel_left]
          exact hsub hs
        exact (map_sub ((supportedComplex ℤ ({j 0}ᶜ : Set M)).projection.f N) z
          (μ.chain (K r) (hKc r))) ▸ h1
      have hq : ∀ (T : Set (Fin N → ℝ)), T = j ⁻¹' {j 0}ᶜ →
          ∀ hm : MapsTo j T ({j 0}ᶜ : Set M),
            (Relative.inducedMap ℤ T ({j 0}ᶜ : Set M) j hm).QuasiIso := by
        rintro T rfl hm
        refine Relative.excision ℤ j isOpen_compl_singleton hj ?_
        refine eq_univ_of_forall fun y => ?_
        by_cases hy : y = j 0
        · exact Or.inl ⟨0, hy.symm⟩
        · exact Or.inr hy
      have hT : ({0}ᶜ : Set (Fin N → ℝ)) = j ⁻¹' {j 0}ᶜ := by
        ext x
        exact ⟨fun hx h => hx (hj.injective h), fun hx h => hx (congrArg j h)⟩
      have hm : MapsTo j ({0}ᶜ : Set (Fin N → ℝ)) ({j 0}ᶜ : Set M) :=
        fun x hx h' => hx (hj.injective h')
      set ρ := Relative.inducedMap ℤ ({0}ᶜ : Set (Fin N → ℝ)) ({j 0}ᶜ : Set M) j hm with hρ
      have hρq : ρ.QuasiIso := hq _ hT hm
      have hρz : ρ.f N ((supportedComplex ℤ ({0}ᶜ : Set (Fin N → ℝ))).projection.f N z₀) =
          (supportedComplex ℤ ({j 0}ᶜ : Set M)).projection.f N z := by
        rw [← hz₀]
        rfl
      have hz' : (supportedComplex ℤ ({j 0}ᶜ : Set M)).projection.f N z ∈
          (Relative.complex ℤ ({j 0}ᶜ : Set M)).cycles N := by
        rw [← hρz]
        exact ρ.maps_cycles h
      refine ⟨(ρ.homologyEquiv hρq N).trans ε, ?_⟩
      have e1 : ρ.homologyMap N ((Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).cycleClass _ h) =
          (Relative.complex ℤ ({j 0}ᶜ : Set M)).cycleClass _ hz' := by
        rw [ρ.homologyMap_cycleClass]
        change (Relative.complex ℤ ({j 0}ᶜ : Set M)).quotientMap N _ =
          (Relative.complex ℤ ({j 0}ᶜ : Set M)).quotientMap N _
        exact congrArg _ (Subtype.ext hρz)
      change ε (ρ.homologyMap N _) = 1
      rw [e1, hsame hz', hε]
  set g₀ : Chains ℤ (Fin N → ℝ) N → Chains R E N := fun z₀ => push R S.lift N (intCast R N z₀)
    with hg₀
  have split : ∀ r, 0 ≤ r → ∀ z₀ : Chains ℤ (Fin N → ℝ) N,
      IsRelCycle ℤ (ballRadius N r) N z₀ →
      (∀ h : (supportedComplex ℤ ({0}ᶜ : Set (Fin N → ℝ))).projection.f N z₀ ∈
          (Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).cycles N,
        ∃ ε : Relative.Homology ℤ ({0}ᶜ : Set (Fin N → ℝ)) N ≃ₗ[ℤ] ℤ,
          ε ((Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).cycleClass _ h) = 1) →
      ∃ D : SplitData R π E, D.total = f ⁻¹' V ∧ D.left = f ⁻¹' (V ∩ (K r)ᶜ) ∧
        D.right = f ⁻¹' (V ∩ (K r)ᶜ) ∧ (∃ h : D.degree = N, h ▸ D.fundamental = g₀ z₀) ∧
        D.IsSplit ∧ (∀ a : MonoidAlgebra R π, deckSum R π D.degree a D.fundamental = 0 → a = 0) := by
    intro r hr z₀ hz hgen
    obtain ⟨hgens, hfree⟩ := ball_homology R N r hr hz hgen
    have hg₀m : g₀ z₀ ∈ supportedIn R (f ⁻¹' V) N := by
      refine push_supportedIn R S.lift (A := univ) (fun x _ => ?_) N (mem_supportedIn_univ _)
      change f (S.lift x) ∈ V
      rw [S.lift_spec]
      exact (e x).2
    let D : SplitData R π E :=
      { total := f ⁻¹' V
        left := f ⁻¹' (V ∩ (K r)ᶜ)
        right := f ⁻¹' (V ∩ (K r)ᶜ)
        total_invariant := preimage_invariant hf _
        left_invariant := preimage_invariant hf _
        right_invariant := preimage_invariant hf _
        free := free_of_covering hf
        degree := N
        fundamental := g₀ z₀
        fundamental_mem := hg₀m }
    have hsmall : ∀ q, D.small q = supportedIn R (f ⁻¹' (V ∩ (K r)ᶜ)) q := fun q => sup_idem _
    have hB : ((fun x => (e x).1) ⁻¹' (V ∩ (K r)ᶜ) : Set (Fin N → ℝ)) = ballRadius N r := by
      rw [← hpre r]
      ext x
      exact ⟨fun h => h.2, fun h => ⟨(e x).2, h⟩⟩
    have hfreeD : ∀ a : MonoidAlgebra R π,
        deckSum R π N a (g₀ z₀) ∈
          (supportedIn R (f ⁻¹' V) (N + 1)).map (boundary R N) ⊔
            supportedIn R (f ⁻¹' (V ∩ (K r)ᶜ)) N → a = 0 := by
      intro a ha
      obtain ⟨b, ⟨y, hy, rfl⟩, s, hs, he⟩ := Submodule.mem_sup.mp ha
      have hcoeff : ∀ g : π, a.coeff g⁻¹ = 0 := by
        intro g
        refine hfree _ ?_
        have h1 := sheetPart_deck S a g (intCast R N z₀)
        rw [show push R S.lift N (intCast R N z₀) = g₀ z₀ from rfl, ← he, map_add] at h1
        rw [← h1]
        obtain ⟨y', -, rfl⟩ := exists_sheetSum S Subset.rfl y hy
        rw [sheetSum_boundary, sheetPart_sum S, Finsupp.mapRange_apply]
        refine add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
          (Submodule.mem_sup_right ?_)
        rw [← hB]
        exact sheetPart_supported S inter_subset_left g hs
      apply (MonoidAlgebra.coeffLinearEquiv R).injective
      rw [map_zero]
      refine Finsupp.ext fun g => ?_
      have := hcoeff g⁻¹
      rwa [inv_inv] at this
    have hD : D.IsSplit := by
      refine ⟨?_, fun a ha => ?_, fun q x hx hr' => ?_⟩
      · change D.IsRelativeCycle N (g₀ z₀)
        have key : ∀ (n : ℕ) (c : Chains ℤ (Fin N → ℝ) n), IsRelCycle ℤ (ballRadius N r) n c →
            D.IsRelativeCycle n (push R S.lift n (intCast R n c)) := by
          intro n c hc
          cases n with
          | zero => trivial
          | succ n =>
            change boundary R n (push R S.lift (n + 1) (intCast R (n + 1) c)) ∈ D.small n
            rw [hsmall, ← push_boundary, ← intCast_boundary]
            refine push_supportedIn R S.lift (A := ballRadius N r) (fun x hx => ?_) n
              (intCast_supported R hc)
            change f (S.lift x) ∈ V ∩ (K r)ᶜ
            rw [S.lift_spec]
            rw [← hB] at hx
            exact hx
        exact key N z₀ hz
      · change deckSum R π N a (g₀ z₀) = 0
        change deckSum R π N a (g₀ z₀) ∈
          (supportedIn R (f ⁻¹' V) (N + 1)).map (boundary R N) ⊔ D.small N at ha
        rw [hsmall] at ha
        rw [hfreeD a ha, map_zero, LinearMap.zero_apply]
      · change x ∈ supportedIn R (f ⁻¹' V) q at hx
        obtain ⟨y, -, rfl⟩ := exists_sheetSum S Subset.rfl x hx
        let T : Submodule R (Chains R E q) :=
          (supportedIn R (f ⁻¹' V) (q + 1)).map (boundary R q) ⊔ (D.small q ⊔ D.span q)
        have hT : sheetSum R S.lift q y ∈ T := by
          rw [sheetSum, Finsupp.lsum_apply]
          refine Submodule.sum_mem _ fun g _ => ?_
          have hyg : IsRelCycle R (ballRadius N r) q (y g) := by
            cases q with
            | zero => trivial
            | succ k =>
              change boundary R k (y g) ∈ supportedIn R (ballRadius N r) k
              have h1 : boundary R k (sheetSum R S.lift (k + 1) y) ∈
                  supportedIn R (f ⁻¹' (V ∩ (K r)ᶜ)) k := by
                rw [← hsmall]
                exact hr'
              have h2 := sheetPart_supported S inter_subset_left g h1
              rw [sheetSum_boundary, sheetPart_sum S, Finsupp.mapRange_apply, hB] at h2
              exact h2
          obtain ⟨w, hw⟩ := hgens q _ hyg
          have hsplit : y g = boundary R q w + (y g - boundary R q w) := by
            rw [add_sub_cancel]
          change push R ((translate π g).comp S.lift) q (y g) ∈ T
          rw [hsplit, map_add]
          refine add_mem (Submodule.mem_sup_left ⟨_, ?_, (push_boundary R _ q w).symm⟩)
            (Submodule.mem_sup_right ?_)
          · refine push_supportedIn R _ (A := univ) (fun x _ => ?_) (q + 1)
              (mem_supportedIn_univ w)
            change f (g • S.lift x) ∈ V
            rw [map_smul_eq hf, S.lift_spec]
            exact (e x).2
          · obtain ⟨t, ht, s, hs, hts⟩ := Submodule.mem_sup.mp hw
            rw [← hts, map_add]
            refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
            · rw [hsmall]
              refine push_supportedIn R _ (A := ballRadius N r) (fun x hx => ?_) q ht
              change f (g • S.lift x) ∈ V ∩ (K r)ᶜ
              rw [map_smul_eq hf, S.lift_spec]
              rw [← hB] at hx
              exact hx
            · unfold SplitData.span
              by_cases hNq : N = q
              · subst hNq
                rw [dite_eq_left (rfl : N = N)] at hs
                rw [dite_eq_left (show D.degree = N from rfl)]
                obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hs
                refine ⟨MonoidAlgebra.single g⁻¹ b, ?_⟩
                change deckSum R π N (MonoidAlgebra.single g⁻¹ b) (g₀ z₀) =
                  push R ((translate π g).comp S.lift) N s
                rw [deckSum_single, inv_inv, ← hb, map_smul, ← push_comp]
              · rw [dite_eq_right hNq] at hs
                rw [(Submodule.mem_bot R).mp hs, map_zero]
                exact Submodule.zero_mem _
        obtain ⟨b, ⟨w, hw, rfl⟩, s, hs, hbs⟩ := Submodule.mem_sup.mp hT
        refine ⟨w, hw, ?_⟩
        rwa [← hbs, add_sub_cancel_left]
    exact ⟨D, rfl, rfl, rfl, ⟨rfl, rfl⟩, hD, fun a ha =>
      hfreeD a (by
        change deckSum R π N a (g₀ z₀) = 0 at ha
        rw [ha]
        exact Submodule.zero_mem _)⟩
  have hunion : ∀ r, V ∪ (K r)ᶜ = univ := fun r => by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ K r
    exacts [Or.inl (hKV r hx), Or.inr hx]
  have cobound : ∀ r, 0 ≤ r → ∀ z₀ : Chains ℤ (Fin N → ℝ) N,
      IsRelCycle ℤ (ballRadius N r) N z₀ →
      (∀ h : (supportedComplex ℤ ({0}ᶜ : Set (Fin N → ℝ))).projection.f N z₀ ∈
          (Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).cycles N,
        ∃ ε : Relative.Homology ℤ ({0}ᶜ : Set (Fin N → ℝ)) N ≃ₗ[ℤ] ℤ,
          ε ((Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).cycleClass _ h) = 1) →
      ∀ (q : ℕ) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π), IsEquivariantCochain ψ →
        IsCocycle ψ → Off f (K r) ψ → (∀ h : N = q, ψ (h ▸ g₀ z₀) = 0) → Cobound f V q ψ := by
    intro r hr z₀ hz hgen q ψ hψ hψc ho hg
    obtain ⟨D, ht, hl, hrr, ⟨hdeg, hfund⟩, hD, -⟩ := split r hr z₀ hz hgen
    obtain ⟨total, left, right, ti, li, ri, fr, degree, fundamental, fm⟩ := D
    dsimp only at ht hl hrr hdeg hfund
    subst ht hl hrr hdeg
    dsimp only at hfund
    subst hfund
    set D : SplitData R π E :=
      ⟨f ⁻¹' V, f ⁻¹' (V ∩ (K r)ᶜ), f ⁻¹' (V ∩ (K r)ᶜ), ti, li, ri, fr, degree, g₀ z₀, fm⟩
      with hDdef
    have hsub : ∀ q, ∀ c ∈ supportedIn R (f ⁻¹' (V ∩ (K r)ᶜ)) q,
        c ∈ supportedIn R (f ⁻¹' (K r)ᶜ) q := fun q c hc =>
      supportedComplex_mono (preimage_mono inter_subset_right) q hc
    have hs : ∀ c ∈ D.small q, ψ c = 0 := by
      have h : D.small q ≤ LinearMap.ker ψ :=
        sup_le (fun c hc => ho c (hsub q c hc)) (fun c hc => ho c (hsub q c hc))
      exact fun c hc => h hc
    cases q with
    | zero =>
      have h0 : ∀ c ∈ supportedIn R (f ⁻¹' V) 0, ψ c = 0 := fun c hc =>
        SplitData.vanishing_zero hD hψ hs (fun y _ => DFunLike.congr_fun hψc y) hg c hc
      exact cochain_zero_cover (hunion r) h0 ho
    | succ k =>
      set χ := ψ.comp (D.contraction k) with hχ
      have hχe : IsEquivariantCochain χ := fun g c => by
        rw [hχ, LinearMap.comp_apply, LinearMap.comp_apply, D.contraction_translate, hψ]
      have hχo : Off f (K r) χ := by
        intro c hc
        have h : supportedIn R (f ⁻¹' (K r)ᶜ) k ≤ LinearMap.ker χ := by
          refine supported_le fun σ hσ => ?_
          rw [LinearMap.mem_ker, hχ, LinearMap.comp_apply, D.contraction_of_not k, map_zero]
          rintro ⟨h1, h2⟩
          exact h2 (Or.inl fun t => ⟨h1 t, hσ t⟩)
        exact h hc
      set θ := ψ - χ.comp (boundary R k) with hθ
      have hθV : ∀ c ∈ supportedIn R (f ⁻¹' V) (k + 1), θ c = 0 := by
        intro c hc
        have h := SplitData.vanishing_succ hD hψ hs (fun y _ => DFunLike.congr_fun hψc y) hg c hc
        rw [hθ, LinearMap.sub_apply, LinearMap.comp_apply, hχ, LinearMap.comp_apply, ← h,
          sub_self]
      have hθK : Off f (K r) θ := ho.sub hχo.comp_boundary
      have hθc : IsCocycle θ := cocycle_sub hψc (cocycle_comp_boundary χ)
      obtain ⟨χ', hχ'e, -, hχ'K, hθχ⟩ := cocycle_cover hf hV (hKc r).isClosed.isOpen_compl
        (hunion r) (eq_sub hψ (eq_comp_boundary hχe)) hθc hθV hθK
      refine ⟨χ + χ', ⟨eq_add hχe hχ'e, K r, hKc r, hKV r, hχo.add hχ'K⟩, ?_⟩
      rw [LinearMap.add_comp, ← hθχ]
      exact (add_sub_cancel _ _).symm
  have capzero : ∀ (z₀ : Chains ℤ (Fin N → ℝ) N) (z : Chains ℤ M N), push ℤ j N z₀ = z →
      ∀ ψ : Chains R E N →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain ψ →
        cap R hf 0 N (zero_add N) ψ z = groupCapAt R π 0 N N (zero_add N) ψ (g₀ z₀) := by
    intro z₀ z hz ψ hψ
    have h : intCast R N z = push R f N (g₀ z₀) := by
      change intCast R N z = push R f N (push R S.lift N (intCast R N z₀))
      rw [push_comp, hfs, ← hz, intCast_push]
    unfold cap
    rw [h, baseCap_push hf _ hψ]
  have aug : ∀ (z₀ : Chains ℤ (Fin N → ℝ) N) (a : MonoidAlgebra R π),
      augmentSheets R S.lift (deckSum R π 0 a
        (push R S.lift 0 (generator (ContinuousMap.const (Simplex 0) (0 : Fin N → ℝ))))) =
        bar a := by
    intro _ a
    rw [augmentSheets_deck S, show Chains.augment R
      (generator (ContinuousMap.const (Simplex 0) (0 : Fin N → ℝ))) = 1 from
        linearExtend_generator _ _, one_smul]
  have bar_bar : ∀ a : MonoidAlgebra R π, bar (bar a) = a := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single g r => rw [bar_single, bar_single, inv_inv]
  have vanHo : ∀ p, N < p → VanHo R f V p := by
    intro p hp c hc hcy
    obtain ⟨y, -, rfl⟩ := exists_sheetSum S Subset.rfl c hc
    obtain ⟨p, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    exact sheet_boundary S p y hcy
  refine ⟨fun p q h c hc hcy => ?_, fun p q h ψ L hL hLV hψ hψc ho z hz hb => ?_,
    fun q hq ψ hψV hψc => ?_, vanHo⟩
  · obtain ⟨y, -, rfl⟩ := exists_sheetSum S Subset.rfl c hc
    obtain ⟨z, hz⟩ := exists_rep μ hV (hKc 0) (hKV 0)
    obtain ⟨z₀, hz₀, hzc, hgen⟩ := data 0 le_rfl z hz
    have hsheet : ∀ (m : ℕ) (w : π →₀ Chains R (Fin N → ℝ) m),
        sheetSum R S.lift m w ∈ supportedIn R (f ⁻¹' V) m := fun m w =>
      sheetSum_supported S (W := V) fun g => by
        have : ((fun x => (e x).1) ⁻¹' V : Set (Fin N → ℝ)) = univ :=
          eq_univ_of_forall fun x => (e x).2
        rw [this]
        exact mem_supportedIn_univ _
    cases p with
    | zero =>
      set a : MonoidAlgebra R π := bar (augmentSheets R S.lift (sheetSum R S.lift 0 y)) with ha
      obtain ⟨D, ht, hl, hrr, ⟨hdeg, hfund⟩, hD, hfr⟩ := split 0 le_rfl z₀ hzc hgen
      obtain rfl : q = N := by omega
      obtain ⟨total, left, right, ti, li, ri, fr, degree, fundamental, fm⟩ := D
      dsimp only at ht hl hrr hdeg hfund hfr
      subst ht hl hrr hdeg
      dsimp only at hfund
      subst hfund
      obtain ⟨ψ₁, hψ₁, hψ₁s, hψ₁c, hψ₁g⟩ := SplitData.exists_cocycle hD hfr a
      dsimp only at ψ₁ hψ₁ hψ₁s hψ₁c hψ₁g
      let keep : Chains R E degree →ₗ[R] MonoidAlgebra R π :=
        ψ₁ - cut (f ⁻¹' V) ψ₁
      have hkeep : IsEquivariantCochain keep :=
        eq_sub hψ₁ (cut_equivariant (preimage_invariant hf V) hψ₁)
      have hkV : ∀ c ∈ supportedIn R (f ⁻¹' V) degree, keep c = ψ₁ c := fun c hc => by
        change ψ₁ c - cut (f ⁻¹' V) ψ₁ c = ψ₁ c
        rw [cut_off _ _ c hc, sub_zero]
      have hkK : Off f (K 0) keep := by
        intro c hc
        have h : supportedIn R (f ⁻¹' (K 0)ᶜ) degree ≤ LinearMap.ker keep := by
          refine supported_le fun σ hσ => ?_
          rw [LinearMap.mem_ker]
          change ψ₁ (generator σ) - cut (f ⁻¹' V) ψ₁ (generator σ) = 0
          unfold cut
          rw [linearExtend_generator]
          split_ifs with hV'
          · rw [sub_zero]
            refine hψ₁s _ (Submodule.mem_sup_left (generator_mem_supported fun t => ?_))
            exact ⟨hV' t, hσ t⟩
          · rw [sub_self]
        exact h hc
      have hg₀V : g₀ z₀ ∈ supportedIn R (f ⁻¹' V) degree := fm
      have hext : ∃ ψ : Chains R E degree →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain ψ ∧
          IsCocycle ψ ∧ Off f (K 0) ψ ∧ ψ (g₀ z₀) = a := by
        have hdV : ∀ c ∈ supportedIn R (f ⁻¹' V) (degree + 1),
            (keep.comp (boundary R degree)) c = 0 := fun c hc => by
          have hd : boundary R degree c ∈ supportedIn R (f ⁻¹' V) degree :=
            (supportedComplex R (f ⁻¹' V)).d_mem hc
          rw [LinearMap.comp_apply, hkV _ hd]
          exact hψ₁c c hc
        have hdK := hkK.comp_boundary
        obtain ⟨χ, hχ, hχV, hχK, hkχ⟩ := cocycle_cover hf hV (hKc 0).isClosed.isOpen_compl
          (hunion 0) (eq_comp_boundary hkeep) (cocycle_comp_boundary keep) hdV hdK
        refine ⟨keep - χ, eq_sub hkeep hχ, ?_, hkK.sub hχK, ?_⟩
        · unfold IsCocycle
          rw [LinearMap.sub_comp, hkχ, sub_self]
        · rw [LinearMap.sub_apply, hkV _ hg₀V, hχV _ hg₀V, sub_zero]
          exact hψ₁g
      obtain ⟨ψ, hψ, hψc, hψo, hψg⟩ := hext
      refine ⟨ψ, hψ, hψc, K 0, hKc 0, hKV 0, hψo, z, hz, ?_⟩
      rw [capzero z₀ z hz₀ ψ hψ]
      have h1 := groupCap_point S ψ (intCast R degree z₀)
      rw [show push R S.lift degree (intCast R degree z₀) = g₀ z₀ from rfl, hψg] at h1
      have h2 : Bounds R f V 0 (sheetSum R S.lift 0 y - deckSum R π 0 a
          (push R S.lift 0 (generator (ContinuousMap.const (Simplex 0) (0 : Fin degree → ℝ))))) := by
        set pt := push R S.lift 0
          (generator (ContinuousMap.const (Simplex 0) (0 : Fin degree → ℝ))) with hpt
        have h3 : ∀ w : π →₀ Chains R (Fin degree → ℝ) 0, Bounds R f V 0 (sheetSum R S.lift 0 w -
            deckSum R π 0 (bar (augmentSheets R S.lift (sheetSum R S.lift 0 w))) pt) := by
          intro w
          induction w using Finsupp.induction_linear with
          | zero =>
            simp only [map_zero, LinearMap.zero_apply, sub_self]
            exact Bounds.zero
          | add a b ha hb =>
            have := ha.add hb
            simp only [map_add, LinearMap.add_apply]
            rwa [sub_add_sub_comm] at this
          | single g c =>
            rw [sheetSum_single, augmentSheets_push S, map_smul, bar_single, map_smul,
              LinearMap.smul_apply, deckSum_single, one_smul, inv_inv, hpt, push_comp, ← map_smul,
              ← map_sub]
            obtain ⟨b, hb⟩ := cycle_point c
            rw [hb]
            refine ⟨push R ((translate π g).comp S.lift) 1 b, ?_, push_boundary _ _ _ _⟩
            refine push_supportedIn R _ (A := univ) (fun x _ => ?_) 1 (mem_supportedIn_univ b)
            change f (g • S.lift x) ∈ V
            rw [map_smul_eq hf, S.lift_spec]
            exact (e x).2
        exact h3 y
      have h4 := h2.sub h1
      rwa [sub_sub_sub_cancel_right] at h4
    | succ p =>
      refine ⟨0, eq_zero' q, LinearMap.zero_comp _, K 0, hKc 0, hKV 0, fun _ _ => rfl, z, hz, ?_⟩
      have h0 : cap R hf (p + 1) q h (0 : Chains R E q →ₗ[R] MonoidAlgebra R π) z = 0 :=
        baseCap_zero hf h _
      rw [h0, sub_zero]
      exact sheet_boundary S p y hcy
  · obtain ⟨r, hr, hLr⟩ := hcof L hL hLV
    obtain ⟨zr, hzr⟩ := exists_rep μ hV (hKc r) (hKV r)
    obtain ⟨z₀, hz₀, hzc, hgen⟩ := data r hr zr hzr
    have hor : Off f (K r) ψ := ho.mono hLr
    refine cobound r hr z₀ hzc hgen q ψ hψ hψc hor fun hNq => ?_
    subst hNq
    obtain rfl : p = 0 := by omega
    have hzrL : IsRep μ V L hL zr := hzr.mono μ (hK := hL) hLr
    have hind := cap_indep (hf := hf) (μ := μ) hV h hψ hψc hLV ho hzrL hz
    have hb' := hind.add hb
    rw [sub_add_cancel] at hb'
    have e1 : cap R hf 0 N h ψ zr = groupCapAt R π 0 N N (zero_add N) ψ (g₀ z₀) :=
      capzero z₀ zr hz₀ ψ hψ
    rw [e1] at hb'
    have h1 := groupCap_point S ψ (intCast R N z₀)
    rw [show push R S.lift N (intCast R N z₀) = g₀ z₀ from rfl] at h1
    have h2 := hb'.sub h1
    rw [sub_sub_cancel] at h2
    obtain ⟨w, hw, he⟩ := h2
    have h3 := congrArg (augmentSheets (π := π) R S.lift) he
    rw [aug z₀, augmentSheets_boundary S w hw] at h3
    have h4 := congrArg bar h3
    rwa [bar_bar, map_zero] at h4
  · obtain ⟨hψ, L, hL, hLV, ho⟩ := hψV
    obtain ⟨r, hr, hLr⟩ := hcof L hL hLV
    obtain ⟨zr, hzr⟩ := exists_rep μ hV (hKc r) (hKV r)
    obtain ⟨z₀, -, hzc, hgen⟩ := data r hr zr hzr
    exact cobound r hr z₀ hzc hgen q ψ hψ hψc (ho.mono hLr) fun hNq => absurd hNq (by omega)

end Novikov.LefschetzDuality
