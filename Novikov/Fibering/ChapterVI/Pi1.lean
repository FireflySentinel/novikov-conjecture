module

public import Novikov.Fibering.ChapterVI.Product
public import Novikov.Fibering.Splitting
public import OAI.Topology.VanKampen.Descent
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.LocallyContractible

@[expose] public section

noncomputable section

open Set Function Topology Filter OAI.Topology.VanKampen
open Novikov.SmoothCobordism Novikov.HomotopySphere Novikov.Fibering.ChapterII
open scoped Manifold ContDiff

namespace Novikov.Fibering.ChapterVI

universe u

theorem pathConnectedSpace_of_cover {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)
    (h : IsPathConnected (U ∩ V)) : IsPathConnected U := by
  obtain ⟨x₀, hx₀, hjoin⟩ := h
  refine ⟨x₀, hx₀.1, fun {x} hx => ?_⟩
  by_cases hxV : x ∈ V
  · exact (hjoin ⟨hx, hxV⟩).mono inter_subset_left
  let γ : Path x x₀ := (PathConnectedSpace.joined x x₀).somePath
  set T : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ γ.extend t ∈ V} with hT
  have hne : T.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by
    rw [γ.extend_one]
    exact hx₀.2⟩
  have hbdd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  set a := sInf T with ha
  have ha0 : 0 ≤ a := le_csInf hne fun t ht => ht.1.1
  have ha1 : a ≤ 1 := csInf_le_of_le hbdd (show (1 : ℝ) ∈ T from ⟨⟨zero_le_one, le_rfl⟩, by
    rw [γ.extend_one]
    exact hx₀.2⟩) le_rfl
  have hbefore (t : ℝ) (ht0 : 0 ≤ t) (hta : t < a) : γ.extend t ∈ U := by
    have h1 : γ.extend t ∉ V := fun h =>
      notMem_of_lt_csInf hta hbdd ⟨⟨ht0, hta.le.trans ha1⟩, h⟩
    have h2 : γ.extend t ∈ U ∪ V := by rw [hc]; exact mem_univ _
    exact h2.resolve_right h1
  have haV : γ.extend a ∉ V := by
    intro h
    have hopen : ∀ᶠ t in 𝓝 a, γ.extend t ∈ V :=
      γ.continuous_extend.continuousAt.preimage_mem_nhds (hV.mem_nhds h)
    rcases ha0.lt_or_eq with h0 | h0
    · have h1 : ∀ᶠ t in 𝓝[<] a, γ.extend t ∈ V ∧ 0 < t :=
        nhdsWithin_le_nhds (hopen.and (lt_mem_nhds h0))
      obtain ⟨t, ⟨htV, ht0⟩, hta⟩ := (h1.and self_mem_nhdsWithin).exists
      exact notMem_of_lt_csInf (show t < a from hta) hbdd
        ⟨⟨ht0.le, (le_of_lt hta).trans ha1⟩, htV⟩
    · rw [← h0, γ.extend_zero] at h
      exact hxV h
  have haU : γ.extend a ∈ U := by
    have h2 : γ.extend a ∈ U ∪ V := by rw [hc]; exact mem_univ _
    exact h2.resolve_right haV
  have hUo : ∀ᶠ t in 𝓝 a, γ.extend t ∈ U :=
    γ.continuous_extend.continuousAt.preimage_mem_nhds (hU.mem_nhds haU)
  obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.1 hUo
  obtain ⟨b, hbT, hbδ⟩ := exists_lt_of_csInf_lt hne (show a < a + δ by linarith)
  have hab : a ≤ b := csInf_le hbdd hbT
  have hsub : ∀ t ∈ Icc 0 b, γ.extend t ∈ U := by
    intro t ht
    rcases lt_or_ge t a with h | h
    · exact hbefore t ht.1 h
    · refine hδU ?_
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
      linarith [ht.2]
  have hbU : γ.extend b ∈ U ∩ V := ⟨hsub b ⟨hbT.1.1, le_rfl⟩, hbT.2⟩
  have h1 : JoinedIn U x (γ.extend b) := by
    refine JoinedIn.ofLine (f := fun s => γ.extend (s * b))
      (γ.continuous_extend.comp (continuous_id.mul continuous_const)).continuousOn
      (by rw [zero_mul, γ.extend_zero]) (by rw [one_mul]) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hsub _ ⟨mul_nonneg hs.1 hbT.1.1, mul_le_of_le_one_left hbT.1.1 hs.2⟩
  exact ((hjoin hbU).mono inter_subset_left).trans h1.symm

theorem simplyConnectedSpace_of_cover {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)
    [SimplyConnectedSpace (U ∩ V : Set X)] : SimplyConnectedSpace U := by
  classical
  have hUV : IsPathConnected (U ∩ V) := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hUc : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1
    (pathConnectedSpace_of_cover hU hV hc hUV)
  obtain ⟨⟨x₀, hx₀⟩⟩ : Nonempty (U ∩ V : Set X) := inferInstance
  let ι : C((U ∩ V : Set X), U) := ⟨fun y => ⟨y.1, y.2.1⟩,
    (continuous_subtype_val.subtype_mk _)⟩
  let u₀ : U := ⟨x₀, hx₀.1⟩
  let w₀ : (U ∩ V : Set X) := ⟨x₀, hx₀⟩
  have hγ (y : U) : ∃ a : Arrow u₀ y, ∀ h : y.1 ∈ V,
      a = (Path.Homotopic.Quotient.mk
        (PathConnectedSpace.joined w₀ ⟨y.1, y.2, h⟩).somePath).map ι := by
    by_cases h : y.1 ∈ V
    · exact ⟨(Path.Homotopic.Quotient.mk
        (PathConnectedSpace.joined w₀ ⟨y.1, y.2, h⟩).somePath).map ι, fun _ => rfl⟩
    · exact ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.joined u₀ y).somePath,
        fun h' => (h h').elim⟩
  choose γ hγV using hγ
  let TU : Transport U (Loops U u₀) :=
    { val := fun {a b} p => toLoop (γ a ▷ p ▷ (γ b).symm)
      val_id := fun a => by simp
      val_trans := fun p q => by
        rw [← toLoop_trans]
        simp }
  let TV : Transport V (Loops U u₀) :=
    { val := fun _ => 1
      val_id := fun _ => rfl
      val_trans := fun _ _ => (mul_one 1).symm }
  let W : Bool → Set X := fun i => bif i then U else V
  let T : ∀ i, Transport (W i) (Loops U u₀) := fun i =>
    match i with
    | true => TU
    | false => TV
  have hmixed {a b : U} {c d : V} (p : Path a b) (q : Path c d) (h : ∀ t, (p t).1 = (q t).1) :
      TU.path p = 1 := by
    have hpV (t : unitInterval) : (p t).1 ∈ V := h t ▸ (q t).2
    have haV : a.1 ∈ V := by simpa using hpV 0
    have hbV : b.1 ∈ V := by simpa using hpV 1
    let r : Path (⟨a.1, a.2, haV⟩ : (U ∩ V : Set X)) ⟨b.1, b.2, hbV⟩ :=
      { toFun := fun t => ⟨(p t).1, (p t).2, hpV t⟩
        continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
        source' := Subtype.ext (congrArg (fun z : U => (z : X)) p.source)
        target' := Subtype.ext (congrArg (fun z : U => (z : X)) p.target) }
    have hp : (Path.Homotopic.Quotient.mk p : Arrow a b) =
        (Path.Homotopic.Quotient.mk r).map ι := rfl
    change toLoop (γ a ▷ Path.Homotopic.Quotient.mk p ▷ (γ b).symm) = 1
    rw [hγV a haV, hγV b hbV, hp]
    set ra := Path.Homotopic.Quotient.mk
      (PathConnectedSpace.joined w₀ (⟨a.1, a.2, haV⟩ : (U ∩ V : Set X))).somePath with hra
    set rb := Path.Homotopic.Quotient.mk
      (PathConnectedSpace.joined w₀ (⟨b.1, b.2, hbV⟩ : (U ∩ V : Set X))).somePath with hrb
    have hloop : ra ▷ Path.Homotopic.Quotient.mk r ▷ rb.symm =
        Path.Homotopic.Quotient.refl w₀ := Subsingleton.elim _ _
    have h2 := congrArg (fun z => toLoop (Path.Homotopic.Quotient.map z ι)) hloop
    simp only [map_trans] at h2
    exact h2
  have hagree : AgreeOnOverlaps T := by
    have same (i : Bool) {a b c d : W i} (p : Path a b) (q : Path c d)
        (h : ∀ t, (p t).1 = (q t).1) : (T i).path p = (T i).path q := by
      have h0 : a = c := Subtype.ext (by simpa using h 0)
      have h1 : b = d := Subtype.ext (by simpa using h 1)
      subst h0 h1
      rw [show p = q from Path.ext (funext fun t => Subtype.ext (h t))]
    intro i j a b c d p q h
    cases i <;> cases j
    · exact same false p q h
    · exact (hmixed q p fun t => (h t).symm).symm
    · exact hmixed p q h
    · exact same true p q h
  have hd : DescentData T :=
    { isOpen := fun i => by cases i; exacts [hV, hU]
      cover := fun y => by
        have : y ∈ U ∪ V := hc ▸ mem_univ y
        rcases this with h | h
        exacts [⟨true, h⟩, ⟨false, h⟩]
      agree := hagree }
  obtain ⟨S, hS, -⟩ := hd.descent
  have hloops (ℓ : Path u₀ u₀) : (Path.Homotopic.Quotient.mk ℓ : Arrow u₀ u₀) =
      Path.Homotopic.Quotient.refl u₀ := by
    have h1 : TU.path ℓ = 1 := by
      have h2 : (S.pull (OAI.Topology.VanKampen.inclusion U)).path ℓ = TU.path ℓ :=
        congrArg (fun T : Transport U (Loops U u₀) => T.path ℓ) (hS true)
      rw [← h2, Transport.path_pull]
      change S.val (Path.Homotopic.Quotient.mk _) = 1
      rw [Subsingleton.elim (Path.Homotopic.Quotient.mk
        (ℓ.map (OAI.Topology.VanKampen.inclusion U).continuous)) (Path.Homotopic.Quotient.refl x₀)]
      exact S.val_id x₀
    have h3 : γ u₀ = Path.Homotopic.Quotient.refl u₀ := by
      rw [hγV u₀ hx₀.2]
      have : (Path.Homotopic.Quotient.mk (PathConnectedSpace.joined w₀ w₀).somePath) =
          Path.Homotopic.Quotient.refl w₀ := Subsingleton.elim _ _
      change (Path.Homotopic.Quotient.mk (PathConnectedSpace.joined w₀ w₀).somePath).map ι = _
      rw [this]
      rfl
    have h4 := congrArg ofLoop h1
    change γ u₀ ▷ Path.Homotopic.Quotient.mk ℓ ▷ (γ u₀).symm =
      Path.Homotopic.Quotient.refl u₀ at h4
    rw [h3] at h4
    simpa using h4
  refine simply_connected_iff_paths_homotopic'.2 ⟨hUc, fun {y z} p q => ?_⟩
  refine Path.Homotopic.Quotient.eq.1 ?_
  set a : Arrow u₀ y := Path.Homotopic.Quotient.mk (PathConnectedSpace.joined u₀ y).somePath
  set b : Arrow u₀ z := Path.Homotopic.Quotient.mk (PathConnectedSpace.joined u₀ z).somePath
  have key (r : Arrow y z) : a ▷ r ▷ b.symm = Path.Homotopic.Quotient.refl u₀ := by
    obtain ⟨ℓ, hℓ⟩ := Path.Homotopic.Quotient.mk_surjective (a ▷ r ▷ b.symm)
    rw [← hℓ]
    exact hloops ℓ
  have h := (key (Path.Homotopic.Quotient.mk p)).trans (key (Path.Homotopic.Quotient.mk q)).symm
  have h' := congrArg (fun w => a.symm ▷ w ▷ b) h
  simpa only [Path.Homotopic.Quotient.trans_assoc, symm_trans_cancel,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl] using h'

theorem simplyConnectedSpace_of_retraction {X : Type*} [TopologicalSpace X] {A F : Set X}
    (hFA : F ⊆ A) [SimplyConnectedSpace F] (H : C(unitInterval × A, A))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x)).1 ∈ F)
    (hF : ∀ x : A, x.1 ∈ F → H (1, x) = x) : SimplyConnectedSpace A := by
  let i : C(F, A) := ⟨fun x => ⟨x.1, hFA x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C(A, F) := ⟨fun x => ⟨(H (1, x)).1, h1 x⟩,
    (continuous_subtype_val.comp (H.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have e : ContinuousMap.HomotopyEquiv A F :=
    { toFun := r
      invFun := i
      left_inv := ContinuousMap.Homotopic.symm
        ⟨{ toContinuousMap := H
           map_zero_left := h0
           map_one_left := fun x => rfl }⟩
      right_inv := by
        have e : r.comp i = ContinuousMap.id F := ContinuousMap.ext fun x =>
          Subtype.ext (congrArg (fun z : A => (z : X)) (hF (i x) x.2))
        rw [e] }
  exact e.simplyConnectedSpace

end Novikov.Fibering.ChapterVI
