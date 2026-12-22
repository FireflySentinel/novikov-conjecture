module

public import Novikov.WallSurgery.Tori.CobordismOps
public import Novikov.WallSurgery.Tori.CobordismObstruction
public import Novikov.WallSurgery.Tori.Signature.Glued
public import Novikov.WallSurgery.Tori.Signature.Closure
public import Novikov.WallSurgery.Tori.Signature.Additivity
public import Novikov.WallSurgery.Tori.Tools
public import Novikov.NovikovTheorem
public import Novikov.WallSurgery.Tori.Signature.NullFillingVanishing

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ} {y y' y'' : StructureRep k n}

def circleClass : rationalCohomology (TopCat.of (AddCircle (1 : ℝ))) 1 :=
  Classical.epsilon fun x => x ≠ 0

def torusCoordinate (n : ℕ) (i : Fin n) : TopCat.of (Torus n) ⟶ TopCat.of (AddCircle (1 : ℝ)) :=
  TopCat.ofHom ⟨fun t => t i, continuous_apply i⟩

def torusClass {n : ℕ} : (l : List (Fin n)) → rationalCohomology (TopCat.of (Torus n)) l.length
  | [] => rationalCohomologyUnit (TopCat.of (Torus n))
  | i :: l => rationalCupProduct (TopCat.of (Torus n)) 1 l.length (i :: l).length
      (by rw [List.length_cons, Nat.add_comm])
      (rationalCohomologyMap (torusCoordinate n i) 1 circleClass) (torusClass l)

abbrev SignatureIndex (k n : ℕ) := {s : Finset (Fin n) // 4 ∣ k + 1 + s.card}

def SignatureIndex.complement (s : SignatureIndex k n) : List (Fin n) := s.1ᶜ.sort (· ≤ ·)

def SignatureIndex.degree (s : SignatureIndex k n) : ℕ := (k + 1 + s.1.card) / 4

theorem SignatureIndex.length_add (s : SignatureIndex k n) :
    s.complement.length + 4 * s.degree = k + n + 1 := by
  have h₁ := Finset.card_le_univ s.1
  rw [Fintype.card_fin] at h₁
  rw [SignatureIndex.complement, SignatureIndex.degree, Finset.length_sort, Finset.card_compl,
    Fintype.card_fin, Nat.mul_div_cancel' s.2]
  omega

variable {c c' : Cobordism y y} {m : c.Marking} {m' : c'.Marking}

def Cobordism.Closure.torusMap (C : Cobordism.Closure m) :
    C.manifold.space ⟶ TopCat.of (Torus n) :=
  TopCat.ofHom C.torus

def Cobordism.Closure.lClass (C : Cobordism.Closure m) (i : ℕ) :
    rationalCohomology C.manifold.space (4 * i) :=
  (PontryaginDef.isSmoothHirzebruchLClass_existsUnique C.manifold C.smooth i).choose

def Cobordism.Closure.number (C : Cobordism.Closure m) (s : SignatureIndex k n) : ℚ :=
  rationalCupProduct C.manifold.space s.complement.length (4 * s.degree) (k + n + 1) s.length_add
    (rationalCohomologyMap C.torusMap _ (torusClass s.complement)) (C.lClass s.degree)
    C.manifold.rationalFundamentalClass

def Cobordism.signature (c : Cobordism y y) (s : SignatureIndex k n) : ℚ :=
  open scoped Classical in
  if h : Nonempty (Σ m : c.Marking, Cobordism.Closure m) then h.some.2.number s else 0

theorem Cobordism.Closure.number_eq_zero (h : 5 ≤ k + n)
    (C : Cobordism.Closure m) (hc : c.HasObstruction 0) (s : SignatureIndex k n) :
    C.number s = 0 :=
  C.cupNumber_eq_zero_of_hasObstruction h hc s.complement.length s.degree s.length_add
    (Nat.div_pos (Nat.le_of_dvd (by omega) s.2) (by omega)) (torusClass s.complement)
    (C.lClass s.degree)
    (PontryaginDef.isSmoothHirzebruchLClass_existsUnique C.manifold C.smooth s.degree).choose_spec.1

theorem Cobordism.Closure.number_glued {d : Cobordism y y} {md : d.Marking}
    (g : Cobordism.IsGlued m m' md) (C : Cobordism.Closure m) (C' : Cobordism.Closure m')
    (D : Cobordism.Closure md) (s : SignatureIndex k n) :
    D.number s = C.number s + C'.number s :=
  Cobordism.Closure.cup_glued g C C' D s.complement.length s.degree
    (Nat.div_pos (Nat.le_of_dvd (by omega) s.2) (by omega)) s.length_add (torusClass s.complement)
    _ _ _ (PontryaginDef.isSmoothHirzebruchLClass_existsUnique D.manifold D.smooth
      s.degree).choose_spec.1
    (PontryaginDef.isSmoothHirzebruchLClass_existsUnique C.manifold C.smooth s.degree).choose_spec.1
    (PontryaginDef.isSmoothHirzebruchLClass_existsUnique C'.manifold C'.smooth
      s.degree).choose_spec.1

theorem Cobordism.Closure.number_reversed {d : Cobordism y y} {md : d.Marking}
    (r : Cobordism.IsReversed m md) (C : Cobordism.Closure m) (D : Cobordism.Closure md)
    (s : SignatureIndex k n) : D.number s = -C.number s :=
  Cobordism.Closure.cup_reversed r C D s.complement.length s.degree
    (Nat.div_pos (Nat.le_of_dvd (by omega) s.2) (by omega)) s.length_add (torusClass s.complement)
    _ _ (PontryaginDef.isSmoothHirzebruchLClass_existsUnique D.manifold D.smooth
      s.degree).choose_spec.1
    (PontryaginDef.isSmoothHirzebruchLClass_existsUnique C.manifold C.smooth s.degree).choose_spec.1

theorem Cobordism.Closure.number_eq_of_obstruction (h : 5 ≤ k + n) (he : Even (k + n))
    (C : Cobordism.Closure m) (C' : Cobordism.Closure m')
    {θ : WallL (FreeAbelian n) (k + n + 1)} (hc : c.HasObstruction θ) (hc' : c'.HasObstruction θ)
    (s : SignatureIndex k n) : C.number s = C'.number s := by
  obtain ⟨e, me, ⟨r⟩, hE⟩ := Cobordism.exists_reversed h he m' hc'
  obtain ⟨E⟩ := Cobordism.nonempty_closure h he me
  obtain ⟨d, md, ⟨g⟩, hd⟩ := Cobordism.exists_glued h m me hc hE
  obtain ⟨D⟩ := Cobordism.nonempty_closure h he md
  rw [add_neg_cancel] at hd
  have h₀ := D.number_eq_zero h hd s
  rw [C.number_glued g E D, C'.number_reversed r E] at h₀
  exact eq_of_add_neg_eq_zero h₀

theorem Cobordism.Closure.signature_eq (h : 5 ≤ k + n) (he : Even (k + n))
    (C : Cobordism.Closure m) {θ : WallL (FreeAbelian n) (k + n + 1)} (hc : c.HasObstruction θ)
    (s : SignatureIndex k n) : c.signature s = C.number s := by
  have hC : Nonempty (Σ m : c.Marking, Cobordism.Closure m) := ⟨⟨m, C⟩⟩
  rw [Cobordism.signature, dite_eq_left hC]
  exact hC.some.2.number_eq_of_obstruction h he C hc hc s

theorem Cobordism.exists_closure (h : 5 ≤ k + n) (he : Even (k + n)) (c : Cobordism y y) :
    ∃ m : c.Marking, Nonempty (Cobordism.Closure m) := by
  obtain ⟨m⟩ := c.nonempty_marking
  exact ⟨m, Cobordism.nonempty_closure h he m⟩

theorem Cobordism.signature_eq_of_obstruction (h : 5 ≤ k + n) (he : Even (k + n))
    {θ : WallL (FreeAbelian n) (k + n + 1)} (hc : c.HasObstruction θ) (hc' : c'.HasObstruction θ) :
    c.signature = c'.signature := by
  funext s
  obtain ⟨m, ⟨C⟩⟩ := c.exists_closure h he
  obtain ⟨m', ⟨C'⟩⟩ := c'.exists_closure h he
  rw [C.signature_eq h he hc, C'.signature_eq h he hc']
  exact C.number_eq_of_obstruction h he C' hc hc' s

theorem Cobordism.signature_add (h : 5 ≤ k + n) (he : Even (k + n)) {d : Cobordism y y}
    {θ θ' : WallL (FreeAbelian n) (k + n + 1)} (hc : c.HasObstruction θ)
    (hc' : c'.HasObstruction θ') (hd : d.HasObstruction (θ + θ')) :
    d.signature = c.signature + c'.signature := by
  obtain ⟨m, ⟨C⟩⟩ := c.exists_closure h he
  obtain ⟨m', ⟨C'⟩⟩ := c'.exists_closure h he
  obtain ⟨e, me, ⟨g⟩, hE⟩ := Cobordism.exists_glued h m m' hc hc'
  obtain ⟨E⟩ := Cobordism.nonempty_closure h he me
  rw [Cobordism.signature_eq_of_obstruction h he hd hE]
  funext s
  rw [Pi.add_apply, C.signature_eq h he hc, C'.signature_eq h he hc', E.signature_eq h he hE]
  exact C.number_glued g C' E s

def Cobordism.obstructionSubgroup (h : 5 ≤ k + n) (he : Even (k + n)) (y : StructureRep k n) :
    AddSubgroup (WallL (FreeAbelian n) (k + n + 1)) where
  carrier := {θ | ∃ c : Cobordism y y, c.HasObstruction θ}
  zero_mem' := Cobordism.of_sEquiv h he (sEquiv_refl y)
  add_mem' := by
    rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
    exact c.trans h c' hc hc'
  neg_mem' := by
    rintro a ⟨c, hc⟩
    exact c.symm h hc

def Cobordism.signatureHom (h : 5 ≤ k + n) (he : Even (k + n)) (y : StructureRep k n) :
    Cobordism.obstructionSubgroup h he y →+ (SignatureIndex k n → ℚ) :=
  AddMonoidHom.mk' (fun θ => (show ∃ c : Cobordism y y, c.HasObstruction θ.1 from θ.2).choose.signature)
    fun a b => Cobordism.signature_add h he
      (show ∃ c : Cobordism y y, c.HasObstruction a.1 from a.2).choose_spec
      (show ∃ c : Cobordism y y, c.HasObstruction b.1 from b.2).choose_spec
      (show ∃ c : Cobordism y y, c.HasObstruction (a + b).1 from (a + b).2).choose_spec

theorem Cobordism.signatureHom_apply (h : 5 ≤ k + n) (he : Even (k + n))
    (θ : Cobordism.obstructionSubgroup h he y) (c : Cobordism y y) (hc : c.HasObstruction θ.1) :
    Cobordism.signatureHom h he y θ = c.signature :=
  Cobordism.signature_eq_of_obstruction h he
    (show ∃ c : Cobordism y y, c.HasObstruction θ.1 from θ.2).choose_spec hc

end Novikov.WallSurgery.Tori
