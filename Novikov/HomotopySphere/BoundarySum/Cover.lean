module

public import Novikov.HomotopySphere.PontryaginThom
public import OAI.Topology.SingularHomology.Excision
public import OAI.Topology.VanKampen.Descent
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Topology.VanKampen
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (CompactManifold)

theorem exists_boundary_of_contractible {Y : Type*} [TopologicalSpace Y] [ContractibleSpace Y]
    (k : ℕ) (w : Chains ℤ Y (k + 1)) (hw : Chains.boundary ℤ k w = 0) :
    ∃ d : Chains ℤ Y (k + 2), Chains.boundary ℤ (k + 1) d = w := by
  have : Subsingleton (Homology ℤ Y (k + 1)) := Chains.subsingleton_of_contractible ℤ k
  have hc : w ∈ (singularComplex ℤ Y).cycles (k + 1) := hw
  exact ((singularComplex ℤ Y).cycleClass_eq_zero_iff hc).1 (Subsingleton.elim
    (α := Homology ℤ Y (k + 1)) _ _)

theorem exists_boundary_of_augment_eq_zero {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]
    (w : Chains ℤ Y 0) (hw : Chains.augment ℤ w = 0) :
    ∃ d : Chains ℤ Y 1, Chains.boundary ℤ 0 d = w := by
  have hc : w ∈ (singularComplex ℤ Y).cycles 0 := (singularComplex ℤ Y).mem_cycles_zero _
  refine ((singularComplex ℤ Y).cycleClass_eq_zero_iff hc).1 ?_
  refine (Homology.equivOfPathConnected ℤ Y).injective ?_
  rw [map_zero]
  exact (Homology.augment_cycleClass ℤ w hc).trans hw

theorem exists_overlap_chain {X : Type*} [TopologicalSpace X] {U V : Set X}
    [ContractibleSpace (U ∩ V : Set X)] (k : ℕ) (a : Chains ℤ X (k + 1))
    (ha : a ∈ supportedIn ℤ U (k + 1)) (hb : Chains.boundary ℤ k a ∈ supportedIn ℤ V k) :
    ∃ d ∈ supportedIn ℤ (U ∩ V) (k + 1), Chains.boundary ℤ k d = Chains.boundary ℤ k a := by
  have hUV : Chains.boundary ℤ k a ∈ supportedIn ℤ (U ∩ V) k := by
    change Chains.boundary ℤ k a ∈ (supportedComplex ℤ (U ∩ V)).chains k
    rw [supportedComplex_inter]
    exact ⟨(supportedComplex ℤ U).d_mem ha, hb⟩
  rw [← range_push_inclusion] at hUV
  obtain ⟨w, hw⟩ := hUV
  have hinj := injective_push ℤ (Chains.inclusion (U ∩ V))
    (show Injective (Chains.inclusion (U ∩ V)) from Subtype.val_injective)
  obtain ⟨d, hd⟩ : ∃ d : Chains ℤ (U ∩ V : Set X) (k + 1), Chains.boundary ℤ k d = w := by
    cases k with
    | zero =>
      refine exists_boundary_of_augment_eq_zero w ?_
      have h := augment_push ℤ (Chains.inclusion (U ∩ V)) w
      rw [hw, augment_boundary] at h
      exact h.symm
    | succ j =>
      refine exists_boundary_of_contractible j w (hinj j ?_)
      rw [push_boundary, hw, map_zero]
      exact (singularComplex ℤ X).d_sq j a
  refine ⟨push ℤ (Chains.inclusion (U ∩ V)) (k + 1) d, push_inclusion_mem ℤ (U ∩ V) d, ?_⟩
  rw [← push_boundary, hd, hw]

theorem bijective_homology_of_cover {X : Type u} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ) [ContractibleSpace (U ∩ V : Set X)]
    (m : ℕ) :
    Bijective fun z : Homology ℤ U (m + 1) × Homology ℤ V (m + 1) =>
      Homology.map ℤ (Chains.inclusion U) (m + 1) z.1 +
        Homology.map ℤ (Chains.inclusion V) (m + 1) z.2 := by
  set f := (Homology.map ℤ (Chains.inclusion U) (m + 1)).coprod
    (Homology.map ℤ (Chains.inclusion V) (m + 1)) with hf
  change Bijective f
  have lift {W : Set X} (a : Chains ℤ X (m + 1)) (ha : a ∈ supportedIn ℤ W (m + 1))
      (h0 : Chains.boundary ℤ m a = 0) :
      ∃ (α : Chains ℤ W (m + 1)) (hα : α ∈ (singularComplex ℤ W).cycles (m + 1)),
        push ℤ (Chains.inclusion W) (m + 1) α = a := by
    rw [← range_push_inclusion] at ha
    obtain ⟨α, hα⟩ := ha
    refine ⟨α, ?_, hα⟩
    change Chains.boundary ℤ m α = 0
    refine injective_push ℤ (Chains.inclusion W)
      (show Injective (Chains.inclusion W) from Subtype.val_injective) m ?_
    rw [push_boundary, hα, h0, map_zero]
  have value {W : Set X} (α : Chains ℤ W (m + 1))
      (hα : α ∈ (singularComplex ℤ W).cycles (m + 1)) :
      Homology.map ℤ (Chains.inclusion W) (m + 1) ((singularComplex ℤ W).cycleClass α hα) =
        (singularComplex ℤ X).cycleClass (push ℤ (Chains.inclusion W) (m + 1) α)
          ((OAI.Topology.SingularHomology.inducedMap ℤ (Chains.inclusion W)).maps_cycles hα) :=
    rfl
  constructor
  · refine (injective_iff_map_eq_zero f).2 fun z hz => ?_
    obtain ⟨α, hα, e₁⟩ := (singularComplex ℤ U).exists_representative (m + 1) z.1
    obtain ⟨β, hβ, e₂⟩ := (singularComplex ℤ V).exists_representative (m + 1) z.2
    set a := push ℤ (Chains.inclusion U) (m + 1) α with haa
    set b := push ℤ (Chains.inclusion V) (m + 1) β with hbb
    have haU : a ∈ supportedIn ℤ U (m + 1) := push_inclusion_mem ℤ U α
    have hbV : b ∈ supportedIn ℤ V (m + 1) := push_inclusion_mem ℤ V β
    have ha0 : Chains.boundary ℤ m a = 0 :=
      (OAI.Topology.SingularHomology.inducedMap ℤ (Chains.inclusion U)).maps_cycles hα
    have hb0 : Chains.boundary ℤ m b = 0 :=
      (OAI.Topology.SingularHomology.inducedMap ℤ (Chains.inclusion V)).maps_cycles hβ
    have hab : a + b ∈ supportedIn ℤ U (m + 1) ⊔ supportedIn ℤ V (m + 1) :=
      Submodule.add_mem_sup haU hbV
    have hab0 : (⟨a + b, hab⟩ : (Excision.smallComplex ℤ U V).complex.M (m + 1)) ∈
        (Excision.smallComplex ℤ U V).complex.cycles (m + 1) := by
      refine Subtype.ext ?_
      change Chains.boundary ℤ m (a + b) = 0
      rw [map_add, ha0, hb0, add_zero]
    have hsmall : (Excision.smallComplex ℤ U V).complex.cycleClass _ hab0 = 0 := by
      refine (Excision.coverEquiv ℤ hU hV hc (m + 1)).injective ?_
      rw [map_zero]
      change (singularComplex ℤ X).cycleClass (a + b) _ = 0
      refine Eq.trans ?_ hz
      rw [hf, LinearMap.coprod_apply, ← e₁, ← e₂, value α hα, value β hβ]
      rfl
    obtain ⟨c, hc'⟩ := ((Excision.smallComplex ℤ U V).complex.cycleClass_eq_zero_iff hab0).1 hsmall
    let c' : Chains ℤ X (m + 2) := c.1
    have hc'' : Chains.boundary ℤ (m + 1) c' = a + b := congrArg Subtype.val hc'
    have hcm : c' ∈ supportedIn ℤ U (m + 2) ⊔ supportedIn ℤ V (m + 2) := c.2
    obtain ⟨c₁, hc₁, c₂, hc₂, hsum⟩ := Submodule.mem_sup.1 hcm
    rw [← hsum, map_add] at hc''
    have hw : a - Chains.boundary ℤ (m + 1) c₁ = Chains.boundary ℤ (m + 1) c₂ - b := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm (Chains.boundary ℤ (m + 1) c₂)]
      exact hc''.symm
    have hwU : a - Chains.boundary ℤ (m + 1) c₁ ∈ supportedIn ℤ U (m + 1) :=
      sub_mem haU ((supportedComplex ℤ U).d_mem hc₁)
    have hwV : a - Chains.boundary ℤ (m + 1) c₁ ∈ supportedIn ℤ V (m + 1) := by
      rw [hw]
      exact sub_mem ((supportedComplex ℤ V).d_mem hc₂) hbV
    have hwUV : a - Chains.boundary ℤ (m + 1) c₁ ∈ supportedIn ℤ (U ∩ V) (m + 1) := by
      change _ ∈ (supportedComplex ℤ (U ∩ V)).chains (m + 1)
      rw [supportedComplex_inter]
      exact ⟨hwU, hwV⟩
    rw [← range_push_inclusion] at hwUV
    obtain ⟨w, hwp⟩ := hwUV
    have hdd : Chains.boundary ℤ m (Chains.boundary ℤ (m + 1) c₁) = 0 :=
      (singularComplex ℤ X).d_sq m c₁
    have hw0 : Chains.boundary ℤ m w = 0 := by
      refine injective_push ℤ (Chains.inclusion (U ∩ V))
        (show Injective (Chains.inclusion (U ∩ V)) from Subtype.val_injective) m ?_
      rw [push_boundary, hwp, map_sub, ha0, hdd, sub_zero, map_zero]
    obtain ⟨e, he⟩ := exists_boundary_of_contractible m w hw0
    set e' := push ℤ (Chains.inclusion (U ∩ V)) (m + 2) e with he'
    have heUV : e' ∈ supportedIn ℤ (U ∩ V) (m + 2) := push_inclusion_mem ℤ (U ∩ V) e
    have heU : e' ∈ supportedIn ℤ U (m + 2) := supportedComplex_mono inter_subset_left _ heUV
    have heV : e' ∈ supportedIn ℤ V (m + 2) := supportedComplex_mono inter_subset_right _ heUV
    have hbe : Chains.boundary ℤ (m + 1) e' = a - Chains.boundary ℤ (m + 1) c₁ := by
      rw [he', ← push_boundary, he, hwp]
    have bound {W : Set X} (γ : Chains ℤ W (m + 1))
        (hγ : γ ∈ (singularComplex ℤ W).cycles (m + 1)) (d : Chains ℤ X (m + 2))
        (hd : d ∈ supportedIn ℤ W (m + 2))
        (h : Chains.boundary ℤ (m + 1) d = push ℤ (Chains.inclusion W) (m + 1) γ) :
        (singularComplex ℤ W).cycleClass γ hγ = 0 := by
      rw [← range_push_inclusion] at hd
      obtain ⟨δ, hδ⟩ := hd
      refine ((singularComplex ℤ W).cycleClass_eq_zero_iff hγ).2 ⟨δ, ?_⟩
      change Chains.boundary ℤ (m + 1) δ = γ
      refine injective_push ℤ (Chains.inclusion W)
        (show Injective (Chains.inclusion W) from Subtype.val_injective) (m + 1) ?_
      rw [push_boundary, hδ, h]
    refine Prod.ext ?_ ?_
    · rw [← e₁]
      refine bound α hα (c₁ + e') (add_mem hc₁ heU) ?_
      rw [map_add, hbe, add_sub_cancel]
    · rw [← e₂]
      refine bound β hβ (c₂ - e') (sub_mem hc₂ heV) ?_
      rw [map_sub, hbe, hw, sub_sub_cancel]
  · intro z
    obtain ⟨y, hy, hye⟩ := (Excision.smallComplex ℤ U V).complex.exists_representative (m + 1)
      ((Excision.coverEquiv ℤ hU hV hc (m + 1)).symm z)
    let y' : Chains ℤ X (m + 1) := y.1
    have hy0 : Chains.boundary ℤ m y' = 0 := congrArg Subtype.val hy
    have hym : y' ∈ supportedIn ℤ U (m + 1) ⊔ supportedIn ℤ V (m + 1) := y.2
    obtain ⟨a, haU, b, hbV, hab⟩ := Submodule.mem_sup.1 hym
    have hbd : Chains.boundary ℤ m a ∈ supportedIn ℤ V m := by
      have h : Chains.boundary ℤ m a = -Chains.boundary ℤ m b := by
        rw [eq_neg_iff_add_eq_zero, ← map_add, hab, hy0]
      rw [h]
      exact neg_mem ((supportedComplex ℤ V).d_mem hbV)
    obtain ⟨d, hd, hdd⟩ := exists_overlap_chain m a haU hbd
    have hdU : d ∈ supportedIn ℤ U (m + 1) := supportedComplex_mono inter_subset_left _ hd
    have hdV : d ∈ supportedIn ℤ V (m + 1) := supportedComplex_mono inter_subset_right _ hd
    obtain ⟨α, hα, hαa⟩ := lift (W := U) (a - d) (sub_mem haU hdU)
      (by rw [map_sub, hdd, sub_self])
    obtain ⟨β, hβ, hβb⟩ := lift (W := V) (b + d) (add_mem hbV hdV)
      (by rw [map_add, hdd, add_comm, ← map_add, hab, hy0])
    refine ⟨((singularComplex ℤ U).cycleClass α hα, (singularComplex ℤ V).cycleClass β hβ), ?_⟩
    have hz : Excision.coverEquiv ℤ hU hV hc (m + 1)
        ((Excision.smallComplex ℤ U V).complex.cycleClass y hy) = z := by
      rw [hye, LinearEquiv.apply_symm_apply]
    refine Eq.trans ?_ hz
    change _ = (singularComplex ℤ X).cycleClass y' hy0
    rw [hf, LinearMap.coprod_apply, value α hα, value β hβ]
    refine ((singularComplex ℤ X).cycleClass_add _ _).symm.trans ?_
    congr 1
    change push ℤ (Chains.inclusion U) (m + 1) α + push ℤ (Chains.inclusion V) (m + 1) β = y'
    rw [hαa, hβb, ← hab]
    abel

theorem simplyConnectedSpace_of_isOpen_cover {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ) [SimplyConnectedSpace U]
    [SimplyConnectedSpace V] (hUV : IsPathConnected (U ∩ V)) : SimplyConnectedSpace X := by
  classical
  obtain ⟨x₀, hx₀⟩ := hUV.nonempty
  have hpc : PathConnectedSpace X := by
    have hUp : IsPathConnected U := isPathConnected_iff_pathConnectedSpace.2 inferInstance
    have hVp : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.2 inferInstance
    rw [pathConnectedSpace_iff_univ, ← hc]
    exact hUp.union hVp hUV.nonempty
  let u₀ : U := ⟨x₀, hx₀.1⟩
  let v₀ : V := ⟨x₀, hx₀.2⟩
  let iU : C(U, X) := OAI.Topology.VanKampen.inclusion U
  let iV : C(V, X) := OAI.Topology.VanKampen.inclusion V
  have hex : ∀ y : X, ∃ a : Arrow x₀ y,
      (∀ (h : y ∈ U) (p : Arrow u₀ (⟨y, h⟩ : U)), a = p.map iU) ∧
        ∀ (h : y ∈ V) (q : Arrow v₀ (⟨y, h⟩ : V)), a = q.map iV := by
    intro y
    have hy : y ∈ U ∪ V := hc ▸ mem_univ y
    by_cases hyU : y ∈ U
    · set p₀ : Arrow u₀ (⟨y, hyU⟩ : U) :=
        Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _) with hp₀
      refine ⟨p₀.map iU, fun _ p => by rw [Subsingleton.elim p p₀], fun hyV q => ?_⟩
      have hj : JoinedIn (U ∩ V) x₀ y := hUV.joinedIn x₀ hx₀ y ⟨hyU, hyV⟩
      let r := hj.somePath
      let rU : Path u₀ (⟨y, hyU⟩ : U) :=
        { toFun := fun t => ⟨r t, (hj.somePath_mem t).1⟩
          continuous_toFun := r.continuous.subtype_mk _
          source' := Subtype.ext r.source
          target' := Subtype.ext r.target }
      let rV : Path v₀ (⟨y, hyV⟩ : V) :=
        { toFun := fun t => ⟨r t, (hj.somePath_mem t).2⟩
          continuous_toFun := r.continuous.subtype_mk _
          source' := Subtype.ext r.source
          target' := Subtype.ext r.target }
      rw [Subsingleton.elim p₀ (Path.Homotopic.Quotient.mk rU),
        Subsingleton.elim q (Path.Homotopic.Quotient.mk rV)]
      rfl
    · have hyV : y ∈ V := hy.resolve_left hyU
      set q₀ : Arrow v₀ (⟨y, hyV⟩ : V) :=
        Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _) with hq₀
      exact ⟨q₀.map iV, fun h => (hyU h).elim, fun _ q => by rw [Subsingleton.elim q q₀]⟩
  choose γ hγU hγV using hex
  let S : Transport X (Loops X x₀) :=
    { val := fun {a b} p => toLoop (γ a ▷ p ▷ (γ b).symm)
      val_id := fun a => by simp
      val_trans := fun p q => by
        rw [← toLoop_trans]
        simp }
  let W : Bool → Set X := fun i => bif i then U else V
  let T : ∀ i, Transport (W i) (Loops X x₀) := fun i =>
    { val := fun _ => 1
      val_id := fun _ => rfl
      val_trans := fun _ _ => (mul_one 1).symm }
  have hd : DescentData T :=
    { isOpen := fun i => by cases i; exacts [hV, hU]
      cover := fun y => by
        have : y ∈ U ∪ V := hc ▸ mem_univ y
        rcases this with h | h
        exacts [⟨true, h⟩, ⟨false, h⟩]
      agree := fun _ _ _ _ _ _ _ _ _ => rfl }
  have hS : ∀ i, S.pull (OAI.Topology.VanKampen.inclusion (W i)) = T i := by
    intro i
    refine Transport.ext _ _ fun a b p => ?_
    change toLoop (γ a.1 ▷ p.map (OAI.Topology.VanKampen.inclusion (W i)) ▷ (γ b.1).symm) = 1
    have key : γ a.1 ▷ p.map (OAI.Topology.VanKampen.inclusion (W i)) = γ b.1 := by
      cases i with
      | true =>
        have ha : a.1 ∈ U := a.2
        have hb : b.1 ∈ U := b.2
        set pa : Arrow u₀ (⟨a.1, ha⟩ : U) :=
          Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
        set p' : Arrow (⟨a.1, ha⟩ : U) ⟨b.1, hb⟩ := p
        rw [hγU a.1 ha pa, hγU b.1 hb (pa ▷ p')]
        induction pa using Path.Homotopic.Quotient.ind
        induction p' using Path.Homotopic.Quotient.ind
        simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans,
          Path.map_trans]
        rfl
      | false =>
        have ha : a.1 ∈ V := a.2
        have hb : b.1 ∈ V := b.2
        set pa : Arrow v₀ (⟨a.1, ha⟩ : V) :=
          Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
        set p' : Arrow (⟨a.1, ha⟩ : V) ⟨b.1, hb⟩ := p
        rw [hγV a.1 ha pa, hγV b.1 hb (pa ▷ p')]
        induction pa using Path.Homotopic.Quotient.ind
        induction p' using Path.Homotopic.Quotient.ind
        simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans,
          Path.map_trans]
        rfl
    exact congrArg toLoop ((Path.Homotopic.Quotient.trans_assoc _ _ _).symm.trans
      ((congrArg (fun w => w ▷ (γ b.1).symm) key).trans (Path.Homotopic.Quotient.trans_symm _)))
  let one : Transport X (Loops X x₀) :=
    { val := fun _ => 1
      val_id := fun _ => rfl
      val_trans := fun _ _ => (mul_one 1).symm }
  have hone : S = one := hd.descent.unique hS fun i => Transport.ext _ _ fun _ _ _ => rfl
  have h₀ : γ x₀ = Path.Homotopic.Quotient.refl x₀ := by
    rw [hγU x₀ hx₀.1 (Path.Homotopic.Quotient.refl u₀)]
    rfl
  have hloops (ℓ : Path x₀ x₀) : (Path.Homotopic.Quotient.mk ℓ : Arrow x₀ x₀) =
      Path.Homotopic.Quotient.refl x₀ := by
    have h := congrArg (fun T : Transport X (Loops X x₀) => ofLoop (T.val
      (Path.Homotopic.Quotient.mk ℓ))) hone
    change γ x₀ ▷ Path.Homotopic.Quotient.mk ℓ ▷ (γ x₀).symm =
      Path.Homotopic.Quotient.refl x₀ at h
    rw [h₀] at h
    simpa using h
  refine simply_connected_iff_paths_homotopic'.2 ⟨hpc, fun {y z} p q => ?_⟩
  refine Path.Homotopic.Quotient.eq.1 ?_
  set a : Arrow x₀ y := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)
  set b : Arrow x₀ z := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ z)
  have key (r : Arrow y z) : a ▷ r ▷ b.symm = Path.Homotopic.Quotient.refl x₀ := by
    obtain ⟨ℓ, hℓ⟩ := Path.Homotopic.Quotient.mk_surjective (a ▷ r ▷ b.symm)
    rw [← hℓ]
    exact hloops ℓ
  have h := (key (Path.Homotopic.Quotient.mk p)).trans (key (Path.Homotopic.Quotient.mk q)).symm
  have h' := congrArg (fun w => a.symm ▷ w ▷ b) h
  simpa only [Path.Homotopic.Quotient.trans_assoc, symm_trans_cancel,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl] using h'

theorem isParallelizable_of_fibreMap {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    (V : CompactManifold.{u} J) (F : TangentBundle J V → E) (hF : Continuous F)
    (L : V → E →ₗ[ℝ] E) (hL : ∀ (x : V) (v : E), F ⟨x, v⟩ = L x v)
    (hinj : ∀ x, Injective (L x)) : IsParallelizable V := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A : V → E ≃ₗ[ℝ] E := fun x => LinearEquiv.ofInjectiveEndo (L x) (hinj x)
  let fw : TangentBundle J V → V × E := fun v => (v.proj, F v)
  let bw : V × E → TangentBundle J V := fun p => ⟨p.1, (A p.1).symm p.2⟩
  have hleft : ∀ v, bw (fw v) = v := by
    rintro ⟨x, v⟩
    have h : (A x).symm (F ⟨x, v⟩) = (v : E) :=
      (congrArg (A x).symm (hL x v)).trans ((A x).symm_apply_apply v)
    exact congrArg (fun w : E => (⟨x, w⟩ : TangentBundle J V)) h
  have hright : ∀ p, fw (bw p) = p := by
    rintro ⟨x, d⟩
    refine Prod.ext rfl ?_
    change F ⟨x, (A x).symm d⟩ = d
    rw [hL]
    exact (A x).apply_symm_apply d
  have hfw : Continuous fw :=
    (FiberBundle.continuous_proj E (TangentSpace J)).prodMk hF
  have hbw : Continuous bw := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    set e := trivializationAt E (TangentSpace J : V → Type _) p₀.1 with he
    have hx₀ : p₀.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
    let M : V → E →L[ℝ] E := fun x =>
      if hx : x ∈ e.baseSet then
        LinearMap.toContinuousLinearMap
          ((L x).comp ((e.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv.toLinearMap))
      else 1
    have hT : ∀ x ∈ e.baseSet, ∀ c : E,
        e.toPartialEquiv.symm (x, c) = ⟨x, e.symm x c⟩ := fun x hx c =>
      (e.mk_symm hx c).symm
    have hcle : ∀ x (hx : x ∈ e.baseSet) (c : E),
        (e.continuousLinearEquivAt ℝ x hx).symm c = e.symm x c := fun x hx c => rfl
    have hsymm : ContinuousOn e.toPartialEquiv.symm (e.baseSet ×ˢ univ) := by
      rw [← e.target_eq]
      exact e.toOpenPartialHomeomorph.continuousOn_symm
    have hMx : ∀ x (hx : x ∈ e.baseSet) (c : E),
        M x c = L x ((e.continuousLinearEquivAt ℝ x hx).symm c) := fun x hx c =>
      congrArg (fun f : E →L[ℝ] E => f c) (dite_eq_left hx)
    have hM : ∀ x (hx : x ∈ e.baseSet) (c : E),
        M x c = F (e.toPartialEquiv.symm (x, c)) := fun x hx c => by
      rw [hMx x hx, hcle, hT x hx]
      exact (hL x (e.symm x c)).symm
    have hMc : ContinuousOn M e.baseSet := by
      refine continuousOn_clm_apply.2 fun c => ?_
      refine (hF.comp_continuousOn (hsymm.comp (continuous_id.prodMk
        continuous_const).continuousOn fun x hx => ⟨hx, mem_univ c⟩)).congr fun x hx => ?_
      exact hM x hx c
    have hMu : ∀ x ∈ e.baseSet, IsUnit (M x) := by
      intro x hx
      have hi : Injective (M x) := by
        intro c c' h
        rw [hMx x hx, hMx x hx] at h
        exact (e.continuousLinearEquivAt ℝ x hx).symm.injective (hinj x h)
      let B : E ≃L[ℝ] E :=
        (LinearEquiv.ofInjectiveEndo (M x).toLinearMap hi).toContinuousLinearEquiv
      have hB : (B : E →L[ℝ] E) = M x := ContinuousLinearMap.ext fun _ => rfl
      rw [← hB]
      exact ⟨ContinuousLinearEquiv.toUnit B, rfl⟩
    have hmem : ∀ᶠ p in 𝓝 p₀, p.1 ∈ e.baseSet :=
      continuousAt_fst.preimage_mem_nhds (e.open_baseSet.mem_nhds hx₀)
    have hinv : ContinuousAt (fun p : V × E => Ring.inverse (M p.1) p.2) p₀ := by
      have h₁ : ContinuousAt (fun p : V × E => M p.1) p₀ :=
        (hMc.continuousAt (e.open_baseSet.mem_nhds hx₀)).comp continuousAt_fst
      obtain ⟨u, hu⟩ := hMu p₀.1 hx₀
      have h₂ : ContinuousAt Ring.inverse (M p₀.1) := hu ▸ NormedRing.inverse_continuousAt u
      exact (ContinuousAt.comp (g := Ring.inverse) (f := fun p : V × E => M p.1) h₂ h₁).clm_apply
        continuousAt_snd
    have h₃ : ContinuousAt (fun p : V × E => e.toPartialEquiv.symm
        (p.1, Ring.inverse (M p.1) p.2)) p₀ := by
      have h₄ : ContinuousAt e.toPartialEquiv.symm (p₀.1, Ring.inverse (M p₀.1) p₀.2) :=
        hsymm.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)
      exact h₄.comp (f := fun p : V × E => (p.1, Ring.inverse (M p.1) p.2))
        (continuousAt_fst.prodMk hinv)
    refine h₃.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with p hp
    have h₅ : F (e.toPartialEquiv.symm (p.1, Ring.inverse (M p.1) p.2)) = p.2 := by
      rw [← hM p.1 hp]
      change (M p.1 * Ring.inverse (M p.1)) p.2 = p.2
      rw [Ring.mul_inverse_cancel _ (hMu p.1 hp)]
      rfl
    have h₆ : e.toPartialEquiv.symm (p.1, Ring.inverse (M p.1) p.2) =
        ⟨p.1, e.symm p.1 (Ring.inverse (M p.1) p.2)⟩ := hT p.1 hp _
    rw [h₆] at h₅ ⊢
    have h₇ := hleft ⟨p.1, e.symm p.1 (Ring.inverse (M p.1) p.2)⟩
    rw [show fw ⟨p.1, e.symm p.1 (Ring.inverse (M p.1) p.2)⟩ = p from Prod.ext rfl h₅] at h₇
    exact h₇
  refine ⟨⟨⟨fw, bw, hleft, hright⟩, hfw, hbw⟩, fun _ => rfl, fun x => ?_⟩
  have e : (fun v : E => F ⟨x, v⟩) = L x := funext (hL x)
  exact e ▸ (L x).isLinear

end Novikov.HomotopySphere
