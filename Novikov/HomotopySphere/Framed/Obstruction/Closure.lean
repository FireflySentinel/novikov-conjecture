module

public import Novikov.HomotopySphere.PontryaginThom
public import Novikov.HomotopySphere.ConnectedSum
public import Novikov.HomotopySphere.ContractibleFilling
public import Novikov.HomotopySphere.Framed.Parallelizable.Lemma33
public import Novikov.HomotopySphere.Framed.SumLemma.Main
public import Novikov.HomotopySphere.Framed.Obstruction.FramedParallel
public import Novikov.HomotopySphere.Framed.Cobordant.Main

@[expose] public section

noncomputable section

namespace Novikov.HomotopySphere

universe u

variable {n : ℕ}

theorem isSParallelizable_of_mem_pontryaginThomSet (hn : 1 ≤ n)
    {M : OrientedHomotopySphere.{u} n} {a : StableStem n} (h : a ∈ pontryaginThomSet M) :
    IsSParallelizable M.toCompactManifold := by
  obtain ⟨F, -⟩ := h
  exact isSParallelizable_of_framedEmbedding hn F (by omega)

theorem pontryaginThomSet_nonempty (hn : 1 ≤ n) {M : OrientedHomotopySphere.{u} n}
    (h : IsSParallelizable M.toCompactManifold) : ∃ a, a ∈ pontryaginThomSet M := by
  obtain ⟨F⟩ := nonempty_framedEmbedding hn M h (k := n+2) (by omega)
  exact ⟨_, F, rfl⟩

theorem isSParallelizable_of_hCobordant (hn : 1 ≤ n) {M₀ M₁ : OrientedHomotopySphere.{u} n}
    (h : HCobordant M₀ M₁) (h0 : IsSParallelizable M₀.toCompactManifold) :
    IsSParallelizable M₁.toCompactManifold := by
  obtain ⟨a, ha⟩ := pontryaginThomSet_nonempty hn h0
  rw [pontryaginThomSet_eq_of_hCobordant _ _ h] at ha
  exact isSParallelizable_of_mem_pontryaginThomSet hn ha

theorem isSParallelizable_connectedSum (hn : 1 ≤ n) {M₁ M₂ M : OrientedHomotopySphere.{u} n}
    (h : Nonempty (ConnectedSum M₁ M₂ M)) (h₁ : IsSParallelizable M₁.toCompactManifold)
    (h₂ : IsSParallelizable M₂.toCompactManifold) : IsSParallelizable M.toCompactManifold := by
  obtain ⟨a, ha⟩ := pontryaginThomSet_nonempty hn h₁
  obtain ⟨b, hb⟩ := pontryaginThomSet_nonempty hn h₂
  have : Nontrivial (Fin (n + (n + 2))) := Fin.nontrivial_iff_two_le.2 (by omega)
  exact isSParallelizable_of_mem_pontryaginThomSet hn (mul_mem_pontryaginThomSet hn h ha hb)

theorem isSParallelizable_theta_out (hn : 1 ≤ n) (M : OrientedHomotopySphere.{u} n) :
    IsSParallelizable (Theta.mk M).out.toCompactManifold ↔
      IsSParallelizable M.toCompactManifold := by
  have h : HCobordant (Theta.mk M).out M := Quotient.mk_out (s := hCobordismSetoid n) M
  exact ⟨isSParallelizable_of_hCobordant hn h,
    isSParallelizable_of_hCobordant hn ((hCobordismSetoid n).symm h)⟩

theorem theta_mk_connectedSum (hn : 5 ≤ n) {M₁ M₂ M : OrientedHomotopySphere.{u} n}
    (h : Nonempty (ConnectedSum M₁ M₂ M)) :
    letI := thetaAddCommGroup.{u} n hn
    Theta.mk M = Theta.mk M₁ + Theta.mk M₂ :=
  (exists_addCommGroup_theta.{u} n hn).choose_spec M₁ M₂ M h

theorem hCobordant_standardSphere_of_connectedSum_neg (hn : 5 ≤ n)
    {M P S : OrientedHomotopySphere.{u} n} (h : Nonempty (ConnectedSum M M.neg P))
    (hS : IsStandardSphere S) : HCobordant P S := by
  obtain ⟨C⟩ := h
  obtain ⟨V, β, hV⟩ := exists_contractible_bound_connectedSum_neg hn C
  exact hCobordant_standardSphere_of_contractible hn P V β hS

theorem theta_neg_mk (hn : 5 ≤ n) (M : OrientedHomotopySphere.{u} n) :
    letI := thetaAddCommGroup.{u} n hn
    (-Theta.mk M : Theta.{u} n) = Theta.mk M.neg := by
  let := thetaAddCommGroup.{u} n hn
  obtain ⟨S, hS⟩ := exists_standardSphere.{u} hn
  obtain ⟨P, hP⟩ := exists_connectedSum hn M M.neg
  have h0 : Theta.mk P = 0 :=
    (Quotient.sound (hCobordant_standardSphere_of_connectedSum_neg hn hP hS)).trans
      (theta_mk_standardSphere hn hS)
  exact neg_eq_of_add_eq_zero_right ((theta_mk_connectedSum hn hP).symm.trans h0)

theorem isSParallelizable_theta_neg (hn : 5 ≤ n) (c : Theta.{u} n)
    (hc : IsSParallelizable c.out.toCompactManifold) :
    letI := thetaAddCommGroup.{u} n hn
    IsSParallelizable (-c : Theta.{u} n).out.toCompactManifold := by
  let := thetaAddCommGroup.{u} n hn
  have e : (-c : Theta.{u} n) = Theta.mk c.out.neg :=
    (congrArg Neg.neg (show Theta.mk c.out = c from Quotient.out_eq c)).symm.trans
      (theta_neg_mk hn c.out)
  rw [e]
  exact (isSParallelizable_theta_out (by omega) c.out.neg).2 hc

def sParallelizableSubgroup (n : ℕ) (hn : 5 ≤ n) :
    letI := thetaAddCommGroup.{u} n hn
    AddSubgroup (Theta.{u} n) :=
  letI := thetaAddCommGroup.{u} n hn
  have h1 : 1 ≤ n := by omega
  { carrier := {c | IsSParallelizable c.out.toCompactManifold}
    zero_mem' := by
      obtain ⟨S, hS⟩ := exists_standardSphere.{u} hn
      change IsSParallelizable (0 : Theta.{u} n).out.toCompactManifold
      rw [← theta_mk_standardSphere hn hS]
      exact (isSParallelizable_theta_out h1 S).2 (isSParallelizable_of_isStandardSphere h1 hS)
    add_mem' := by
      intro a b ha hb
      obtain ⟨M, hM⟩ := exists_connectedSum hn a.out b.out
      have e : Theta.mk M = a + b :=
        (theta_mk_connectedSum hn hM).trans
          (congrArg₂ (· + ·) (Quotient.out_eq a) (Quotient.out_eq b))
      change IsSParallelizable (a + b).out.toCompactManifold
      rw [← e]
      exact (isSParallelizable_theta_out h1 M).2 (isSParallelizable_connectedSum h1 hM ha hb)
    neg_mem' := fun {c} hc => isSParallelizable_theta_neg hn c hc }

theorem theta_mk_mem_sParallelizableSubgroup (hn : 5 ≤ n) (M : OrientedHomotopySphere.{u} n) :
    Theta.mk M ∈ sParallelizableSubgroup.{u} n hn ↔ IsSParallelizable M.toCompactManifold :=
  isSParallelizable_theta_out (by omega) M

end Novikov.HomotopySphere
