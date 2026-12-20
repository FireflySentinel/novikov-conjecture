module

public import NovikovDefinitions.ParityTests
public import NovikovDefinitions.NormalWord
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords
open scoped ContinuousMap

abbrev ProjectionPathTime := Set.Icc (0:ℝ) 2

def projectionConnectionTime (t : ProjectionPathTime) : Set.Icc (0:ℝ) 1 :=
  ⟨max 0 ((t:ℝ)-1),le_max_left _ _,max_le zero_le_one (by linarith [t.2.2])⟩

abbrev WeightedSeriesTerm (B : Type*) [TopologicalSpace B] :=
  ParityIndex × C(B,ℝ) × AdmissibleSeries

structure ProjectionWeightedProduct where
  terms : Fin 4 → Fin 4 → List (WeightedSeriesTerm ProjectionPathTime)
  product : ∀ i k j, Fin (terms i k).length → Fin (terms k j).length → AdmissibleSeries
  normal : ∀ i j b, b∈terms i j → ∀ m q, q∈b.2.2.1 m → NormalWord q.word
  support : ∀ i j b, b∈terms i j → ∀ s, HasSideSupport b.2.2.1 s 2
  product_normal : ∀ i k j a b m q, q∈(product i k j a b).1 m → NormalWord q.word
  product_support : ∀ i k j a b s, HasSideSupport (product i k j a b).1 s 2

end Novikov.PathCalculus
