module

public import Novikov.SmoothStructure.Basic
public import Novikov.WallSurgery.Normal.Basic
public import Novikov.WallSurgery.LGroup.Even
public import Novikov.WallSurgery.LGroup.OddGroup
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.StableSmoothing

abbrev TorusCover (k n : ℕ) := (Fin k → ℝ) × (Fin n → ℝ)

abbrev TorusCoverStructure (k n : ℕ) := DiffStructure 𝓘(ℝ, TorusCover k n) (TorusCover k n)

def standardTorusStructure (k n : ℕ) : TorusCoverStructure k n :=
  DiffStructure.ofChartedSpace _ _

def latticeTranslation {k n : ℕ} (a : Fin n → ℤ) : TorusCover k n ≃ₜ TorusCover k n :=
  (Homeomorph.refl _).prodCongr (Homeomorph.addRight fun i => (a i : ℝ))

def latticeScaling {k n : ℕ} (l : ℕ) (hl : l ≠ 0) : TorusCover k n ≃ₜ TorusCover k n :=
  (Homeomorph.refl _).prodCongr (Homeomorph.smulOfNeZero (l : ℝ) (Nat.cast_ne_zero.mpr hl))

structure IsRelTorusStructure {k n : ℕ} (σ : TorusCoverStructure k n) : Prop where
  periodic : ∀ a : Fin n → ℤ,
    σ.comap (latticeTranslation a) (latticeTranslation a).isOpenEmbedding = σ
  standard : σ.AgreeNear (standardTorusStructure k n) {z | 1 ≤ ‖z.1‖}

def RelTorusEquivalent {k n : ℕ} (σ τ : TorusCoverStructure k n) : Prop :=
  ∃ h : TorusCover k n ≃ₜ TorusCover k n,
    (∀ (a : Fin n → ℤ) z, h (latticeTranslation a z) = latticeTranslation a (h z)) ∧
    (∀ z, 1 ≤ ‖z.1‖ → h z = z) ∧
    τ.comap h h.isOpenEmbedding = σ

def IsCoveringInvariant {k n : ℕ} (σ : TorusCoverStructure k n) : Prop :=
  ∀ (l : ℕ) (hl : l ≠ 0),
    RelTorusEquivalent (σ.comap (latticeScaling l hl) (latticeScaling l hl).isOpenEmbedding) σ

end Novikov.StableSmoothing

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold cobordismModel HandleSphere openUnitBall)
open _root_.Novikov.WallSurgery.Normal
  (ProjectionBundle StableFraming IsInwardNormal appendStab)
open Wall (EvenLGroup OddLGroup)

abbrev Disc (j : ℕ) := closedBall (0 : EuclideanSpace ℝ (Fin j)) 1

abbrev Torus (n : ℕ) := Fin n → AddCircle (1 : ℝ)

abbrev Target (j n : ℕ) := Disc j × Torus n

def torusMk {n : ℕ} (t : Fin n → ℝ) : Torus n := fun i => (t i : AddCircle (1 : ℝ))

theorem continuous_torusMk (n : ℕ) : Continuous (torusMk (n := n)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)

abbrev collarModel (j n : ℕ) :=
  (𝓡 (j - 1)).prod ((𝓘(ℝ, Fin n → ℝ)).prod (𝓡∂ 1))

def collarDomain (j n : ℕ) (O : Opens (HandleSphere j)) :
    Opens (HandleSphere j × (Fin n → ℝ) × unitInterval) :=
  ⟨{a | a.1 ∈ O ∧ (a.2.2 : ℝ) < 1}, (O.isOpen.preimage continuous_fst).inter
    (isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
      continuous_const)⟩

theorem norm_collar_le {j : ℕ} (u : HandleSphere j) (s : unitInterval) :
    ‖(1 - (s : ℝ) / 2) • (u : EuclideanSpace ℝ (Fin j))‖ ≤ 1 := by
  have h₀ : (0 : ℝ) ≤ s := s.2.1
  have h₁ : (s : ℝ) ≤ 1 := s.2.2
  rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg (by linarith)]
  linarith

def collarPoint {j n : ℕ} (a : HandleSphere j × (Fin n → ℝ) × unitInterval) : Target j n :=
  (⟨(1 - (a.2.2 : ℝ) / 2) • (a.1 : EuclideanSpace ℝ (Fin j)),
    mem_closedBall_zero_iff.2 (norm_collar_le a.1 a.2.2)⟩, torusMk a.2.1)

def collarImage (j n : ℕ) (O : Opens (HandleSphere j)) : Set (Target j n) :=
  {z | ∃ u ∈ O, ∃ r ∈ Ioc (1 / 2 : ℝ) 1,
    (z.1 : EuclideanSpace ℝ (Fin j)) = r • (u : EuclideanSpace ℝ (Fin j))}

def coreImage (j n : ℕ) (O : Opens (HandleSphere j)) : Set (Target j n) :=
  {z | ∃ u ∈ O, ∃ r ∈ Icc (3 / 4 : ℝ) 1,
    (z.1 : EuclideanSpace ℝ (Fin j)) = r • (u : EuclideanSpace ℝ (Fin j))}

theorem coreImage_subset (j n : ℕ) (O : Opens (HandleSphere j)) :
    coreImage j n O ⊆ collarImage j n O := by
  rintro z ⟨u, hu, r, hr, h⟩
  exact ⟨u, hu, r, ⟨lt_of_lt_of_le (by norm_num) hr.1, hr.2⟩, h⟩

def collarCoord {j n : ℕ} {O : Opens (HandleSphere j)} (a : collarDomain j n O) :
    (Fin j → ℝ) × (Fin n → ℝ) :=
  (WithLp.ofLp ((collarPoint a.1 : Target j n).1 : EuclideanSpace ℝ (Fin j)), a.1.2.1)

structure Collar {j n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (j + n)) M] (f : C(M, Target j n))
    (O : Opens (HandleSphere j)) where
  toFun : collarDomain j n O → M
  isLocalDiffeomorph : IsLocalDiffeomorph (collarModel j n) (manifoldModel (j + n)) ∞ toFun
  eq_iff : ∀ a b, toFun a = toFun b ↔
    a.1.1 = b.1.1 ∧ torusMk a.1.2.1 = torusMk b.1.2.1 ∧ a.1.2.2 = b.1.2.2
  map_toFun : ∀ a, f (toFun a) = collarPoint a.1
  range_toFun : range toFun = f ⁻¹' collarImage j n O

structure Coefficient (j n : ℕ) (O : Opens (HandleSphere j)) where
  bundle : ProjectionBundle (Target j n)
  triv : C(Target j n, (Fin bundle.amb → ℝ) →L[ℝ] (Fin bundle.rank → ℝ))
  triv_proj : ∀ z w, triv z (bundle.proj z w) = triv z w
  bijOn_triv : ∀ z ∈ coreImage j n O, BijOn (triv z) {w | bundle.proj z w = w} univ

structure NormalRep {j n : ℕ} {O : Opens (HandleSphere j)} (ξ : Coefficient j n O) where
  manifold : CompactManifold.{0} (manifoldModel (j + n))
  map : C(manifold, Target j n)
  norm_map : ∀ x ∈ (manifoldModel (j + n)).boundary manifold,
    ‖((map x).1 : EuclideanSpace ℝ (Fin j))‖ = 1
  collar : Collar map O
  stab : ℕ
  framing : StableFraming (manifoldModel (j + n)) (ξ.bundle.pullback map) stab
  framing_collar : ∀ a : collarDomain j n O, (a.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v w u,
    framing.toFun (collar.toFun a)
        (mfderiv (collarModel j n) (manifoldModel (j + n)) collar.toFun a v, w, u) =
      (appendStab j n (mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) collarCoord a v),
        ξ.triv (map (collar.toFun a)) w, u)

abbrev NormalData (j n : ℕ) (O : Opens (HandleSphere j)) :=
  Σ ξ : Coefficient j n O, NormalRep ξ

structure Bordism {j n : ℕ} {O : Opens (HandleSphere j)} {ξ : Coefficient j n O}
    (x x' : NormalRep ξ) where
  total : CompactManifold.{0} (cobordismModel (j + n))
  lower : x.manifold → total
  upper : x'.manifold → total
  isSmoothEmbedding_lower :
    Manifold.IsSmoothEmbedding (manifoldModel (j + n)) (cobordismModel (j + n)) ∞ lower
  isSmoothEmbedding_upper :
    Manifold.IsSmoothEmbedding (manifoldModel (j + n)) (cobordismModel (j + n)) ∞ upper
  disjoint_range : Disjoint (range lower) (range upper)
  map : C(total, Target j n)
  map_lower : ∀ q, map (lower q) = x.map q
  map_upper : ∀ q, map (upper q) = x'.map q
  side : collarDomain j n O × unitInterval → total
  isLocalDiffeomorph_side : IsLocalDiffeomorph ((collarModel j n).prod (𝓡∂ 1))
    (cobordismModel (j + n)) ∞ side
  side_eq_iff : ∀ a b s t, side (a, s) = side (b, t) ↔
    x.collar.toFun a = x.collar.toFun b ∧ s = t
  side_zero : ∀ a, side (a, 0) = lower (x.collar.toFun a)
  side_one : ∀ a, side (a, 1) = upper (x'.collar.toFun a)
  map_side : ∀ a t, map (side (a, t)) = collarPoint a.1
  range_side : range side = map ⁻¹' collarImage j n O
  range_subset_boundary :
    range lower ∪ range upper ⊆ (cobordismModel (j + n)).boundary total
  boundary_subset : (cobordismModel (j + n)).boundary total ⊆
    range lower ∪ range upper ∪ {p | ‖((map p).1 : EuclideanSpace ℝ (Fin j))‖ = 1}
  stab : ℕ
  framing : StableFraming (cobordismModel (j + n)) (ξ.bundle.pullback map) stab
  framing_side : ∀ a : collarDomain j n O, (a.1.2.2 : ℝ) ≤ 1 / 2 →
      ∀ t v (ρ : EuclideanSpace ℝ (Fin 1)) w u,
    framing.toFun (side (a, t))
        (mfderiv ((collarModel j n).prod (𝓡∂ 1)) (cobordismModel (j + n)) side (a, t) (v, ρ),
          w, u) =
      ((appendStab j n (mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) collarCoord a v),
          ρ), ξ.triv (map (side (a, t))) w, u)
  stab_lower : x.stab = stab + 1
  stab_upper : x'.stab = stab + 1
  inward₀ : (q : x.manifold) → TangentSpace (cobordismModel (j + n)) (lower q)
  isInwardNormal₀ :
    IsInwardNormal (manifoldModel (j + n)) (cobordismModel (j + n)) lower inward₀
  restrict₀ : ∀ q v w (c : Fin stab → ℝ) (r : ℝ),
    let y := framing.toFun (lower q)
      (mfderiv (manifoldModel (j + n)) (cobordismModel (j + n)) lower q v + r • inward₀ q, w, c)
    x.framing.toFun q (v, w, Fin.snoc (α := fun _ => ℝ) c r ∘ Fin.cast stab_lower) =
      (y.1.1, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 (y.1.2 0) ∘ Fin.cast stab_lower)
  inward₁ : (q : x'.manifold) → TangentSpace (cobordismModel (j + n)) (upper q)
  isInwardNormal₁ :
    IsInwardNormal (manifoldModel (j + n)) (cobordismModel (j + n)) upper inward₁
  restrict₁ : ∀ q v w (c : Fin stab → ℝ) (r : ℝ),
    let y := framing.toFun (upper q)
      (mfderiv (manifoldModel (j + n)) (cobordismModel (j + n)) upper q v + r • -inward₁ q, w, c)
    x'.framing.toFun q (v, w, Fin.snoc (α := fun _ => ℝ) c r ∘ Fin.cast stab_upper) =
      (y.1.1, y.2.1, Fin.snoc (α := fun _ => ℝ) y.2.2 (y.1.2 0) ∘ Fin.cast stab_upper)

structure Iso {j n : ℕ} {O : Opens (HandleSphere j)} (d d' : NormalData j n O) where
  extra : ℕ
  rank_add : d.1.bundle.rank + d.2.stab + extra = d'.1.bundle.rank + d'.2.stab
  diffeo : d.2.manifold ≃ₘ⟮manifoldModel (j + n), manifoldModel (j + n)⟯ d'.2.manifold
  map_diffeo : ∀ q, d'.2.map (diffeo q) = d.2.map q
  diffeo_collar : ∀ a, diffeo (d.2.collar.toFun a) = d'.2.collar.toFun a
  bundleMap : C(Target j n,
    ((Fin d.1.bundle.amb → ℝ) × (Fin (d.2.stab + extra) → ℝ)) →L[ℝ]
      ((Fin d'.1.bundle.amb → ℝ) × (Fin d'.2.stab → ℝ)))
  bijOn_bundleMap : ∀ z, BijOn (bundleMap z) {p | d.1.bundle.proj z p.1 = p.1}
    {p | d'.1.bundle.proj z p.1 = p.1}
  triv_bundleMap : ∀ z ∈ coreImage j n O, ∀ w u e,
    Fin.append (d'.1.triv z (bundleMap z (w, Fin.append u e)).1)
        (bundleMap z (w, Fin.append u e)).2 =
      Fin.append (Fin.append (d.1.triv z w) u) e ∘ Fin.cast rank_add.symm
  framing_diffeo : ∀ q v w u e,
    let y := d.2.framing.toFun q (v, w, u)
    let p := bundleMap (d.2.map q) (w, Fin.append u e)
    let y' := d'.2.framing.toFun (diffeo q)
      (mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) diffeo q v, p.1, p.2)
    y'.1 = y.1 ∧
      Fin.append y'.2.1 y'.2.2 = Fin.append (Fin.append y.2.1 y.2.2) e ∘ Fin.cast rank_add.symm

inductive NormalStep {j n : ℕ} {O : Opens (HandleSphere j)} :
    NormalData j n O → NormalData j n O → Prop
  | iso {d d'} (h : Nonempty (Iso d d')) : NormalStep d d'
  | bordism {ξ} {x x' : NormalRep ξ} (h : Nonempty (Bordism x x')) : NormalStep ⟨ξ, x⟩ ⟨ξ, x'⟩

def NClass (j n : ℕ) := Quot (NormalStep (j := j) (n := n) (O := ⊤))

def NClass.mk {j n : ℕ} (d : NormalData j n ⊤) : NClass j n := Quot.mk _ d

def upperHemisphere (k : ℕ) : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  {v | ‖v‖ = 1 ∧ 0 ≤ v (Fin.last k)}

def lowerCap (k : ℕ) : Opens (HandleSphere (k + 1)) :=
  ⟨{u | (u : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) < Real.sin (Real.pi / 4)},
    isOpen_lt ((PiLp.continuous_apply 2 _ (Fin.last k)).comp continuous_subtype_val)
      continuous_const⟩

def upperTarget (k n : ℕ) : Set (Target (k + 1) n) :=
  {z | (z.1 : EuclideanSpace ℝ (Fin (k + 1))) ∈ upperHemisphere k}

def upperFace {k n : ℕ} {O : Opens (HandleSphere (k + 1))} {ξ : Coefficient (k + 1) n O}
    (x : NormalRep ξ) : Set x.manifold :=
  {p | p ∈ (manifoldModel (k + 1 + n)).boundary x.manifold ∧ x.map p ∈ upperTarget k n}

def IsUpperEquiv {k n : ℕ} {O : Opens (HandleSphere (k + 1))} {ξ : Coefficient (k + 1) n O}
    (x : NormalRep ξ) : Prop :=
  ∃ h : ContinuousMap.HomotopyEquiv (upperFace x) (upperTarget k n),
    ∀ p, (h.toFun p).1 = x.map p.1

def sideFace {j n : ℕ} {O : Opens (HandleSphere j)} {ξ : Coefficient j n O}
    {x x' : NormalRep ξ} (G : Bordism x x') : Set G.total :=
  closure ((cobordismModel (j + n)).boundary G.total \ (range G.lower ∪ range G.upper))

def IsUpperHCobordism {k n : ℕ} {O : Opens (HandleSphere (k + 1))} {ξ : Coefficient (k + 1) n O}
    {x x' : NormalRep ξ} (G : Bordism x x') : Prop :=
  ∃ h : ContinuousMap.HomotopyEquiv ↥(sideFace G ∩ G.map ⁻¹' upperTarget k n) (upperTarget k n),
    ∀ p, (h.toFun p).1 = G.map p.1

abbrev LData (k n : ℕ) :=
  {d : NormalData (k + 1) n (lowerCap k) // IsUpperEquiv d.2}

inductive LStep {k n : ℕ} : LData k n → LData k n → Prop
  | iso {d d'} (h : Nonempty (Iso d.1 d'.1)) : LStep d d'
  | bordism {ξ} {x x' : NormalRep ξ} {hx : IsUpperEquiv x} {hx' : IsUpperEquiv x'}
      (G : Bordism x x') (hG : IsUpperHCobordism G) : LStep ⟨⟨ξ, x⟩, hx⟩ ⟨⟨ξ, x'⟩, hx'⟩

def LClass (k n : ℕ) := Quot (LStep (k := k) (n := n))

def LClass.mk {k n : ℕ} (d : LData k n) : LClass k n := Quot.mk _ d

def HasFullCollar {k n : ℕ} (d : LData k n) : Prop :=
  ∃ c : Collar d.1.2.map ⊤,
    (∀ a b, a.1 = b.1 → c.toFun b = d.1.2.collar.toFun a) ∧
    (∀ z ∈ coreImage (k + 1) n ⊤,
      BijOn (d.1.1.triv z) {w | d.1.1.bundle.proj z w = w} univ) ∧
    ∀ a : collarDomain (k + 1) n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v w u, d.1.2.framing.toFun (c.toFun a)
        (mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) c.toFun a v, w, u) =
      (appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
          𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord a v),
        d.1.1.triv (d.1.2.map (c.toFun a)) w, u)

structure StructureRep (k n : ℕ) where
  manifold : CompactManifold.{0} (manifoldModel (k + n))
  map : C(manifold, Target k n)
  norm_map : ∀ x ∈ (manifoldModel (k + n)).boundary manifold,
    ‖((map x).1 : EuclideanSpace ℝ (Fin k))‖ = 1
  collar : Collar map ⊤
  isHomotopyEquiv : ∃ h : ContinuousMap.HomotopyEquiv manifold (Target k n), h.toFun = map

def SEquiv {k n : ℕ} (y y' : StructureRep k n) : Prop :=
  ∃ G : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (k + n)⟯ y'.manifold,
    (∀ a, (a.1.2.2 : ℝ) ≤ 1 / 2 → G (y.collar.toFun a) = y'.collar.toFun a) ∧
      (y'.map.comp ⟨G, G.continuous⟩).HomotopicRel y.map
        (y.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2})

def IsStandard {k n : ℕ} (y : StructureRep k n) : Prop :=
  ∃ e : openUnitBall k × (Fin n → ℝ) → y.manifold,
    IsLocalDiffeomorph ((𝓡 k).prod 𝓘(ℝ, Fin n → ℝ)) (manifoldModel (k + n)) ∞ e ∧
      ∀ z, y.map (e z) =
        (⟨z.1.1, ball_subset_closedBall z.1.2⟩, torusMk z.2)

def coverMap {j n : ℕ} (l : Fin n → ℕ) : C(Target j n, Target j n) :=
  ⟨fun z => (z.1, fun i => l i • z.2 i), continuous_fst.prodMk
    (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).nsmul _)⟩

def Coefficient.cover {j n : ℕ} {O : Opens (HandleSphere j)} (l : Fin n → ℕ)
    (ξ : Coefficient j n O) : Coefficient j n O where
  bundle := ξ.bundle.pullback (coverMap l)
  triv := ξ.triv.comp (coverMap l)
  triv_proj z w := ξ.triv_proj (coverMap l z) w
  bijOn_triv z hz := ξ.bijOn_triv (coverMap l z) hz

def IsCoverSquare {j n : ℕ} (m : ℕ) {M M' : Type} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace m) M] [TopologicalSpace M']
    [ChartedSpace (ManifoldHalfSpace m) M'] (l : Fin n → ℕ) (p : M' → M) (f' : M' → Target j n)
    (f : M → Target j n) : Prop :=
  IsLocalDiffeomorph (manifoldModel m) (manifoldModel m) ∞ p ∧
    (∀ q, f (p q) = coverMap l (f' q)) ∧
    ∀ a z, f a = coverMap l z → ∃! q, p q = a ∧ f' q = z

def scaleCoords {j n : ℕ} (l : Fin n → ℕ) (v : Fin (j + n) → ℝ) : Fin (j + n) → ℝ :=
  appendStab j n (((appendStab j n).symm v).1, fun i => (l i : ℝ) * ((appendStab j n).symm v).2 i)

inductive IsNormalCover {j n : ℕ} {O : Opens (HandleSphere j)} (l : Fin n → ℕ) :
    NormalData j n O → NormalData j n O → Prop
  | mk {ξ : Coefficient j n O} {x : NormalRep ξ} {x' : NormalRep (ξ.cover l)}
      (p : x'.manifold → x.manifold) (hp : IsCoverSquare (j + n) l p x'.map x.map)
      (h : x'.stab = x.stab)
      (hF : ∀ q v w u,
        let y' := x'.framing.toFun q (v, w, u)
        let y := x.framing.toFun (p q)
          (mfderiv (manifoldModel (j + n)) (manifoldModel (j + n)) p q v, w, u ∘ Fin.cast h.symm)
        y.1 = scaleCoords l y'.1 ∧ y.2.1 = y'.2.1 ∧ y.2.2 = y'.2.2 ∘ Fin.cast h.symm) :
      IsNormalCover l ⟨ξ.cover l, x'⟩ ⟨ξ, x⟩

def IsStructureCover {k n : ℕ} (l : Fin n → ℕ) (y' y : StructureRep k n) : Prop :=
  ∃ p : y'.manifold → y.manifold, IsCoverSquare (k + n) l p y'.map y.map

def IsCoveringInvariant {k n : ℕ} (y : StructureRep k n) : Prop :=
  ∀ l : ℕ, l ≠ 0 → ∃ y', IsStructureCover (fun _ => l) y' y ∧ SEquiv y' y

def IsNormalInvariant {k n : ℕ} (a : NormalData k n ⊤) (y : StructureRep k n) : Prop :=
  ∃ G : a.2.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (k + n)⟯ y.manifold,
    ∀ q, a.2.map q = y.map (G q)

def hemisphere {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
    (fun i => Real.sin (Real.pi / 2 * ‖v‖) / ‖v‖ * v i) (Real.cos (Real.pi / 2 * ‖v‖)))

def IsBoundary {k n : ℕ} (d : LData k n) (y : StructureRep k n) : Prop :=
  ∃ i : y.manifold → d.1.2.manifold,
    Manifold.IsSmoothEmbedding (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) ∞ i ∧
      range i = upperFace d.1.2 ∧
      ∀ q, ((d.1.2.map (i q)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
          hemisphere ((y.map q).1 : EuclideanSpace ℝ (Fin k)) ∧
        (d.1.2.map (i q)).2 = (y.map q).2

def dropLast (j n : ℕ) : C(Target j (n + 1), Target j n) :=
  ⟨fun z => (z.1, Fin.init z.2), continuous_fst.prodMk
    (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd)⟩

def Coefficient.cross {j n : ℕ} {O : Opens (HandleSphere j)} (ξ : Coefficient j n O) :
    Coefficient j (n + 1) O where
  bundle := ξ.bundle.pullback (dropLast j n)
  triv := ξ.triv.comp (dropLast j n)
  triv_proj z w := ξ.triv_proj (dropLast j n z) w
  bijOn_triv z hz := ξ.bijOn_triv (dropLast j n z) hz

inductive IsCross {j n : ℕ} {O : Opens (HandleSphere j)} :
    NormalData j (n + 1) O → NormalData j n O → Prop
  | mk {ξ : Coefficient j n O} {x : NormalRep ξ} {x' : NormalRep ξ.cross}
      (e : x.manifold × ℝ → x'.manifold)
      (he : IsLocalDiffeomorph ((manifoldModel (j + n)).prod 𝓘(ℝ, ℝ))
        (manifoldModel (j + (n + 1))) ∞ e)
      (hs : Surjective e)
      (hi : ∀ a b (s t : ℝ), e (a, s) = e (b, t) ↔
        a = b ∧ (s : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)))
      (hm : ∀ a (t : ℝ), x'.map (e (a, t)) =
        ((x.map a).1, Fin.snoc (α := fun _ => AddCircle (1 : ℝ)) (x.map a).2 (t : AddCircle (1 : ℝ))))
      (h : x'.stab = x.stab)
      (hF : ∀ a (t : ℝ) v (ρ : ℝ) w u,
        let y' := x'.framing.toFun (e (a, t))
          (mfderiv ((manifoldModel (j + n)).prod 𝓘(ℝ, ℝ)) (manifoldModel (j + (n + 1))) e (a, t)
            (v, ρ), w, u)
        let y := x.framing.toFun a (v, w, u ∘ Fin.cast h.symm)
        y'.1 = Fin.snoc (α := fun _ => ℝ) y.1 ρ ∧ y'.2.1 = y.2.1 ∧
          y'.2.2 = y.2.2 ∘ Fin.cast h) :
      IsCross ⟨ξ.cross, x'⟩ ⟨ξ, x⟩

def WallLAux (π : Type) [Group π] : ℕ → ℕ → Type
  | 0, k => EvenLGroup (1 : π →* ℤˣ) k
  | 1, k => OddLGroup (1 : π →* ℤˣ) k
  | m + 2, k => WallLAux π m (k + 1)

instance wallLAuxAddCommGroup (π : Type) [Group π] : ∀ m k, AddCommGroup (WallLAux π m k)
  | 0, k => inferInstanceAs (AddCommGroup (EvenLGroup (1 : π →* ℤˣ) k))
  | 1, k => inferInstanceAs (AddCommGroup (OddLGroup (1 : π →* ℤˣ) k))
  | m + 2, k => wallLAuxAddCommGroup π m (k + 1)

abbrev WallL (π : Type) [Group π] (m : ℕ) : Type := WallLAux π m 0

abbrev FreeAbelian (n : ℕ) := Multiplicative (Fin n → ℤ)

structure IsRealization {k n : ℕ} (Θ : LClass k n ≃ WallL (FreeAbelian n) (k + n + 1))
    (H : AddSubgroup (WallL (FreeAbelian n) (k + n + 1))) : Prop where
  mem_iff : ∀ c, Θ c ∈ H ↔ ∃ d : LData k n, LClass.mk d = c ∧ HasFullCollar d
  sEquiv_iff : ∀ d d' y y', IsBoundary d y → IsBoundary d' y' →
    (SEquiv y y' ↔ Θ (LClass.mk d) - Θ (LClass.mk d') ∈ H)

end Novikov.WallSurgery.Tori
