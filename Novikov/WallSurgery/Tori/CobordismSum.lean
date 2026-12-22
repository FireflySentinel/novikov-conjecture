module

public import Novikov.WallSurgery.Tori.CobordismReverse
public import Novikov.WallSurgery.Tori.Signature.Fundamental
public import Novikov.WallSurgery.Tori.CobordismPaste
public import Novikov.WallSurgery.Tori.ReflectTarget
public import Novikov.WallSurgery.Odd.ReflectData
public import Novikov.WallSurgery.Tori.ReverseChain
public import Novikov.WallSurgery.Tori.SumObstruction
public import Novikov.WallSurgery.Tori.PastingMain

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ} {y y' : StructureRep k n}

theorem Cobordism.reverse_hasObstruction (h : 5 ≤ k + n) (c : Cobordism y y')
    {θ : WallL (FreeAbelian n) (k + n + 1)} (hc : c.HasObstruction θ) :
    c.reverse.HasObstruction (-θ) := by
  obtain ⟨j, hj, hj', a, ⟨Q, hQ, ha⟩, rfl⟩ := hc
  have key : ∀ (m : ℕ) (hm : k + 1 + n = m), ∃ L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ),
      LinearMap.det (L.toLinearEquiv : (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ) < 0 ∧
        _root_.Novikov.WallSurgery.Odd.reflectNormalMap (reflectionTarget k n) L
          (hm ▸ c.normalMap) = hm ▸ c.reverse.normalMap := by
    rintro m rfl
    exact ⟨flipAmbient k n, by rw [det_flipAmbient]; norm_num, rfl⟩
  obtain ⟨L, hL, hrefl⟩ := key _ hj
  let R := targetReflectionData (k := k) (n := n) (N := 2 * j) hj (by omega)
  refine ⟨j, hj, hj', -a, ⟨R.degreeOneNormalMap L hL Q, ?_,
    R.hasObstruction_reflect L (by omega) hL Q a ha⟩, (map_neg _ a).symm⟩
  change _root_.Novikov.WallSurgery.Odd.reflectNormalMap (reflectionTarget k n) L
    Q.toNormalMap = _
  rw [hQ]
  exact hrefl

theorem Cobordism.exists_reverse_chain (h : 5 ≤ k + n) (he : Even (k + n))
    (c : Cobordism y y') :
    ∃ (z zd : Chains ℤ c.data.2.manifold (k + n + 1)),
      c.IsFundamentalChain z ∧ c.reverse.IsFundamentalChain zd ∧
        zd + z ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ c.boundarySet (k + n + 1) :=
  c.exists_reverse_chain_of_reflection h he
    (targetReflectionData (k := k) (n := n) (N := k + n) (by omega) (by omega))
    fun x => targetReflectionData_target _ _ x

theorem Cobordism.Pasting.hasObstruction_add (h : 5 ≤ k + n)
    {y'' : StructureRep k n} {c : Cobordism y y'} {c' : Cobordism y' y''} {d : Cobordism y y''}
    {m : c.Marking} {m' : c'.Marking} {md : d.Marking} (P : Cobordism.Pasting m m' md)
    {θ θ' : WallL (FreeAbelian n) (k + n + 1)} (hc : c.HasObstruction θ)
    (hc' : c'.HasObstruction θ') : d.HasObstruction (θ + θ') :=
  P.hasObstruction_add_of_glued h hc hc'

theorem Cobordism.Pasting.exists_chain (h : 5 ≤ k + n) {y'' : StructureRep k n}
    {c : Cobordism y y'} {c' : Cobordism y' y''} {d : Cobordism y y''} {m : c.Marking}
    {m' : c'.Marking} {md : d.Marking} (P : Cobordism.Pasting m m' md) :
    ∃ z z' zd, c.IsFundamentalChain z ∧ c'.IsFundamentalChain z' ∧ d.IsFundamentalChain zd ∧
      zd - (push ℤ P.left.incl (k + n + 1) z + push ℤ P.right.incl (k + n + 1) z') ∈
        LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ (d.boundarySet ∪ P.left.incl '' c.boundarySet) (k + n + 1) :=
  P.exists_fundamentalChain_sum h

end Novikov.WallSurgery.Tori
