module

public import Novikov.HomotopySphere.OddSurgery.Algebra
public import Novikov.HomotopySphere.OddSurgery.Lemma56
public import Novikov.HomotopySphere.OddSurgery.Lemmas
public import Novikov.HomotopySphere.OddSurgery.Finiteness
public import Novikov.HomotopySphere.OddSurgery.Contractibility
public import Novikov.HomotopySphere.OddSurgery.Primitive
public import Novikov.HomotopySphere.OddSurgery.Representation.Surgery
public import Novikov.HomotopySphere.ContractibleFilling

@[expose] public section

noncomputable section

open Set Function Metric Topology AddSubgroup Module
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.OddSurgery

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization SurgeryTube Surgery)

variable {k : ℕ} {M : OrientedHomotopySphere.{u} (2 * k)}

theorem exists_finite_homology (hk : 2 ≤ k) (V : Filling k M.toCompactManifold)
    (hV : IsConnectedBelow k V.total) :
    ∃ W : Filling k M.toCompactManifold, IsConnectedBelow k W.total ∧ Finite W.homology ∧
      Nat.card W.homology = Nat.card (AddCommGroup.torsion V.homology) := by
  induction hr : @finrank ℤ V.homology _ _ (AddCommGroup.toIntModule _)
    using Nat.strong_induction_on generalizing V with
  | _ r ih =>
    by_cases hfin : Finite V.homology
    · exact ⟨V, hV, hfin, card_torsion_eq_card.symm⟩
    have : Nonempty M.toCompactManifold := by
      obtain ⟨e⟩ := M.homotopyEquivSphere
      exact ⟨e.invFun ⟨EuclideanSpace.single 0 1, by simp⟩⟩
    have := fg_integralHomology_of_boundary V.boundary k
    obtain ⟨x, φ, hx⟩ := exists_apply_eq_one hfin
    obtain ⟨T, W, s, hpar, hT⟩ := exists_surgery_of_homologyClass hk M V hV x
    have hbelt := beltClasses_eq_bot_of_primitive hk M V hV s x φ hx hT
    obtain ⟨e⟩ := nonempty_quotient_coreClasses_equiv (by omega) s
    let e' : V.homology ⧸ zmultiples x ≃+ (V.surgery s hpar).homology :=
      (QuotientAddGroup.quotientAddEquivOfEq hT.symm).trans <| e.trans <|
        (QuotientAddGroup.quotientAddEquivOfEq hbelt).trans QuotientAddGroup.quotientBot
    have hlt : @finrank ℤ (V.surgery s hpar).homology _ _ (AddCommGroup.toIntModule _) < r := by
      convert e'.toIntLinearEquiv.finrank_eq.symm.trans_lt
        ((finrank_quotient_zmultiples_lt φ x hx).trans_eq hr) using 3
      exact Subsingleton.elim _ _
    obtain ⟨U, hU, hUfin, hUcard⟩ := ih _ hlt (V.surgery s hpar)
      (isConnectedBelow_of_surgery hk hV s) rfl
    refine ⟨U, hU, hUfin, hUcard.trans ?_⟩
    rw [← card_torsion_quotient_zmultiples φ x hx]
    exact Nat.card_congr (Equiv.subtypeEquiv e'.symm.toEquiv fun a => by
      change IsOfFinAddOrder a ↔ IsOfFinAddOrder (e'.symm a)
      rw [← addOrderOf_pos_iff, ← addOrderOf_pos_iff]
      exact iff_of_eq (congrArg (0 < ·)
        (addOrderOf_injective e'.symm.toAddMonoidHom e'.symm.injective a).symm))

theorem exists_card_lt_of_two_nsmul_ne_zero (hk : 2 ≤ k) (hodd : Odd k)
    (V : Filling k M.toCompactManifold) (hV : IsConnectedBelow k V.total) [Finite V.homology]
    (h2 : ∃ z : V.homology, 2 • z ≠ 0) :
    ∃ W : Filling k M.toCompactManifold, IsConnectedBelow k W.total ∧
      Nat.card (AddCommGroup.torsion W.homology) < Nat.card V.homology := by
  obtain ⟨L, hsymm, hnd, hL⟩ := exists_linkingForm hk hodd M V hV
  obtain ⟨x, hxx⟩ : ∃ x, L x x ≠ 0 := by
    by_contra! h
    obtain ⟨z, hz⟩ := h2
    exact hz (two_nsmul_eq_zero_of_linking L hsymm hnd h z)
  have hx : x ≠ 0 := fun h => hxx (by simp [h])
  obtain ⟨l', hl', hj⟩ := hL x hx
  have hl : 0 < addOrderOf x := addOrderOf_pos x
  have hndvd : ¬(addOrderOf x : ℤ) ∣ l' := by
    rintro ⟨c, rfl⟩
    refine hxx (hl'.trans ?_)
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨c, by push_cast; field_simp; simp⟩
  obtain ⟨j, heven, hne, hlt⟩ := exists_even_abs_lt (by exact_mod_cast hl) hndvd
  obtain ⟨T, W, s, hpar, hT, ⟨y, hy, hord⟩, -⟩ := hj j heven
  obtain ⟨e⟩ := nonempty_quotient_coreClasses_equiv (by omega) s
  let e' : V.homology ⧸ zmultiples x ≃+ (V.surgery s hpar).homology ⧸ zmultiples y :=
    (QuotientAddGroup.quotientAddEquivOfEq hT.symm).trans <| e.trans <|
      QuotientAddGroup.quotientAddEquivOfEq hy
  have h0 : 0 < addOrderOf y := hord ▸ Int.natAbs_pos.2 hne
  have h1 : addOrderOf y < addOrderOf x := by
    rw [hord, ← Int.ofNat_lt, Int.natCast_natAbs]
    exact hlt
  obtain ⟨hfin, hcard⟩ := finite_and_card_lt_of_quotient_equiv e' h0 h1
  exact ⟨V.surgery s hpar, isConnectedBelow_of_surgery hk hV s,
    card_torsion_eq_card (H := (V.surgery s hpar).homology) ▸ hcard⟩

theorem exists_card_lt_of_odd (hk : 2 ≤ k) (hodd : Odd k) (V : Filling k M.toCompactManifold)
    (hV : IsConnectedBelow k V.total) [Finite V.homology] [Nontrivial V.homology] :
    ∃ W : Filling k M.toCompactManifold, IsConnectedBelow k W.total ∧
      Nat.card (AddCommGroup.torsion W.homology) < Nat.card V.homology := by
  by_cases h2 : ∃ z : V.homology, 2 • z ≠ 0
  · exact exists_card_lt_of_two_nsmul_ne_zero hk hodd V hV h2
  push Not at h2
  obtain ⟨x, hx⟩ := exists_ne (0 : V.homology)
  have hl : addOrderOf x = 2 := addOrderOf_eq_prime (h2 x) hx
  obtain ⟨L, hsymm, hnd, hL⟩ := exists_linkingForm hk hodd M V hV
  by_cases hxx : ∃ z, L z z ≠ 0
  · obtain ⟨z, hz⟩ := hxx
    have hz0 : z ≠ 0 := fun h => hz (by simp [h])
    have hlz : addOrderOf z = 2 := addOrderOf_eq_prime (h2 z) hz0
    obtain ⟨l', hl', hj⟩ := hL z hz0
    have hndvd : ¬(2 : ℤ) ∣ l' := by
      rintro ⟨c, rfl⟩
      refine hz (hl'.trans ?_)
      rw [AddCircle.coe_eq_zero_iff, hlz]
      exact ⟨c, by push_cast; field_simp; simp⟩
    obtain ⟨j, heven, hne, hlt⟩ := exists_even_abs_lt two_pos hndvd
    obtain ⟨T, W, s, hpar, hT, ⟨y, hy, hord⟩, -⟩ := hj j heven
    obtain ⟨e⟩ := nonempty_quotient_coreClasses_equiv (by omega) s
    let e' : V.homology ⧸ zmultiples z ≃+ (V.surgery s hpar).homology ⧸ zmultiples y :=
      (QuotientAddGroup.quotientAddEquivOfEq hT.symm).trans <| e.trans <|
        QuotientAddGroup.quotientAddEquivOfEq hy
    rw [hlz, Nat.cast_ofNat] at hord
    obtain ⟨hfin, hcard⟩ := finite_and_card_lt_of_quotient_equiv e'
      (show 0 < addOrderOf y from hord ▸ Int.natAbs_pos.2 hne)
      (show addOrderOf y < addOrderOf z by
        rw [hord, hlz, ← Int.ofNat_lt, Int.natCast_natAbs]
        exact hlt)
    exact ⟨V.surgery s hpar, isConnectedBelow_of_surgery hk hV s,
      card_torsion_eq_card (H := (V.surgery s hpar).homology) ▸ hcard⟩
  push Not at hxx
  obtain ⟨l', hl', hj⟩ := hL x hx
  have hdvd : (2 : ℤ) ∣ l' := by
    rw [hxx x, hl, eq_comm, AddCircle.coe_eq_zero_iff] at hl'
    obtain ⟨c, hc⟩ := hl'
    refine ⟨c, ?_⟩
    have h : (l' : ℚ) = 2 * c := by
      rw [zsmul_one] at hc
      rw [hc]
      push_cast
      ring
    exact_mod_cast h
  obtain ⟨j, heven, hj0⟩ := exists_even_sub_two_mul hdvd
  obtain ⟨T, W, s, hpar, hT, ⟨y, hy, hord⟩, hmod⟩ := hj j heven
  obtain ⟨e⟩ := nonempty_quotient_coreClasses_equiv (by omega) s
  let e' : V.homology ⧸ zmultiples x ≃+ (V.surgery s hpar).homology ⧸ zmultiples y :=
    (QuotientAddGroup.quotientAddEquivOfEq hT.symm).trans <| e.trans <|
      QuotientAddGroup.quotientAddEquivOfEq hy
  have hW := isConnectedBelow_of_surgery hk hV s
  rw [hl, Nat.cast_ofNat] at hord
  rcases hj0 with h0 | h0
  · rw [h0] at hord
    exact ⟨V.surgery s hpar, hW, card_torsion_lt_of_quotient_equiv hx hord e'⟩
  rw [h0] at hord
  have hord' : addOrderOf y = 2 := hord
  obtain ⟨hfin, hcard⟩ := finite_and_card_of_quotient_equiv e'
    (show 0 < addOrderOf y by omega)
  have : Finite (V.surgery s hpar).homology := hfin
  have hcard' : Nat.card (V.surgery s hpar).homology = Nat.card V.homology := by
    rw [hcard, card_eq_card_quotient_mul_addOrderOf x, hl]
    exact congrArg (Nat.card (V.homology ⧸ zmultiples x) * ·) hord'
  have h2' : ∃ z : (V.surgery s hpar).homology, 2 • z ≠ 0 := by
    by_contra! h
    have trivialDoubles : ∀ (A : Type u) [AddCommGroup A], (∀ a : A, 2 • a = 0) →
        Nat.card (A ⧸ doubles A) = Nat.card A := fun A _ hA => by
      have : doubles A = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨a, rfl⟩
        exact hA a
      exact Nat.card_congr
        ((QuotientAddGroup.quotientAddEquivOfEq this).trans QuotientAddGroup.quotientBot).toEquiv
    refine hmod ?_
    rw [trivialDoubles V.homology h2]
    exact (trivialDoubles (V.surgery s hpar).homology h).trans hcard'
  obtain ⟨U, hU, hlt⟩ :=
    exists_card_lt_of_two_nsmul_ne_zero hk hodd (V.surgery s hpar) hW h2'
  exact ⟨U, hU, hcard' ▸ hlt⟩

theorem exists_card_lt_of_even (hk : 2 ≤ k) (heven : Even k) (V : Filling k M.toCompactManifold)
    (hV : IsConnectedBelow k V.total) [Finite V.homology] [Nontrivial V.homology] :
    ∃ W : Filling k M.toCompactManifold, IsConnectedBelow k W.total ∧
      Nat.card (AddCommGroup.torsion W.homology) < Nat.card V.homology := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V.homology)
  obtain ⟨T, W, s, hpar, hT⟩ := exists_surgery_of_homologyClass hk M V hV x
  obtain ⟨y, hy⟩ := exists_sphereClasses_eq_zmultiples (by omega) (beltMap s)
  obtain ⟨e⟩ := nonempty_quotient_coreClasses_equiv (by omega) s
  let e' : V.homology ⧸ zmultiples x ≃+ (V.surgery s hpar).homology ⧸ zmultiples y :=
    (QuotientAddGroup.quotientAddEquivOfEq hT.symm).trans <| e.trans <|
      QuotientAddGroup.quotientAddEquivOfEq hy
  have h0 : addOrderOf y = 0 := by
    by_contra h
    exact not_finite_homology_of_even hk heven M V hV s
      (finite_and_card_of_quotient_equiv e' (Nat.pos_of_ne_zero h)).1
  exact ⟨V.surgery s hpar, isConnectedBelow_of_surgery hk hV s,
    card_torsion_lt_of_quotient_equiv hx h0 e'⟩

theorem exists_subsingleton_homology (hk : 2 ≤ k) (V : Filling k M.toCompactManifold)
    (hV : IsConnectedBelow k V.total) :
    ∃ W : Filling k M.toCompactManifold,
      IsConnectedBelow k W.total ∧ Subsingleton W.homology := by
  obtain ⟨V₁, hV₁, hfin, -⟩ := exists_finite_homology hk V hV
  induction hr : Nat.card V₁.homology using Nat.strong_induction_on generalizing V₁ with
  | _ r ih =>
    by_cases htriv : Subsingleton V₁.homology
    · exact ⟨V₁, hV₁, htriv⟩
    have : Nontrivial V₁.homology := not_subsingleton_iff_nontrivial.1 htriv
    obtain ⟨W, hW, hlt⟩ : ∃ W : Filling k M.toCompactManifold, IsConnectedBelow k W.total ∧
        Nat.card (AddCommGroup.torsion W.homology) < Nat.card V₁.homology := by
      rcases Nat.even_or_odd k with heven | hodd
      · exact exists_card_lt_of_even hk heven V₁ hV₁
      · exact exists_card_lt_of_odd hk hodd V₁ hV₁
    obtain ⟨U, hU, hUfin, hUcard⟩ := exists_finite_homology hk W hW
    exact ih _ (by omega) U hU hUfin rfl

theorem exists_contractible_filling (hk : 2 ≤ k) (V : Filling k M.toCompactManifold) :
    ∃ W : Filling k M.toCompactManifold, ContractibleSpace W.total := by
  obtain ⟨V₁, hV₁⟩ := exists_filling_isConnectedBelow hk M V
  obtain ⟨W, hW, _⟩ := exists_subsingleton_homology hk V₁ hV₁
  exact ⟨W, contractibleSpace_of_subsingleton_homology hk M W hW⟩

theorem theta_mk_eq_zero_of_boundsParallelizable (hn : 5 ≤ 2 * k)
    (h : BoundsParallelizable M) :
    letI := thetaAddCommGroup.{u} (2 * k) hn
    Theta.mk M = 0 := by
  obtain ⟨V, ⟨β⟩, hV⟩ := h
  obtain ⟨W, _⟩ := exists_contractible_filling (M := M) (by omega) ⟨V, β, hV⟩
  exact theta_mk_eq_zero_of_boundsContractible hn M W.total W.boundary

end Novikov.HomotopySphere.OddSurgery
