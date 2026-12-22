module

public import Novikov.GaussMapClasses
public import Novikov.SerreClass.PlaneStable
public import Novikov.SerreClass.Projection.Descent
public import Novikov.SerreClass.Projection.Homotopy

@[expose] public section

noncomputable section

open Matrix Set Function Novikov.PontryaginDef
open scoped ComplexOrder Matrix.Norms.L2Operator unitInterval Topology Topology.Homotopy

namespace Novikov.Serre

open VectorK

variable {q k q' k' : ℕ}

def planeProj (q k : ℕ) : C(OrientedPlane q k, Matrix (Fin q) (Fin q) ℂ) :=
  ⟨fun w => (1 - complementMatrix w).map Complex.ofRealHom,
    (continuous_const.sub continuous_complementMatrix).matrix_map Complex.continuous_ofReal⟩

theorem planeProj_mk (A : Frame q k) :
    planeProj q k (Quotient.mk _ A) = (A.1 * A.1ᵀ).map Complex.ofRealHom := by
  change (1 - (1 - A.1 * A.1ᵀ)).map Complex.ofRealHom = _
  rw [sub_sub_cancel]

theorem planeProj_idem (w : OrientedPlane q k) :
    planeProj q k w * planeProj q k w = planeProj q k w := by
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective w
  rw [planeProj_mk,← Matrix.map_mul,Matrix.mul_assoc,← Matrix.mul_assoc A.1ᵀ,A.2,Matrix.one_mul]

theorem planeProj_herm (w : OrientedPlane q k) : (planeProj q k w)ᴴ = planeProj q k w := by
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective w
  have s : (A.1 * A.1ᵀ)ᵀ = A.1 * A.1ᵀ := by rw [transpose_mul,transpose_transpose]
  rw [planeProj_mk]
  refine Matrix.ext fun i j => ?_
  change star (((A.1 * A.1ᵀ) j i : ℝ) : ℂ) = (((A.1 * A.1ᵀ) i j : ℝ) : ℂ)
  rw [← transpose_apply (A.1 * A.1ᵀ),s]
  exact Complex.conj_ofReal _

def trivialBundle (X : Type) [TopologicalSpace X] (m : ℕ) : Bundle X where
  n := m
  proj := ContinuousMap.const X 1
  idem _ := Matrix.one_mul 1
  herm _ := Matrix.conjTranspose_one

variable {X : Type} [TopologicalSpace X]

def planeBundle (f : C(X, OrientedPlane q k)) : Bundle X where
  n := q
  proj := (planeProj q k).comp f
  idem x := planeProj_idem (f x)
  herm x := planeProj_herm (f x)

theorem planeBundle_apply (f : C(X, OrientedPlane q k)) (x : X) (A : Frame q k)
    (h : f x = Quotient.mk _ A) :
    ∃ e : (planeBundle f).n = q,
      (planeBundle f).proj x = reindex (finCongr e.symm) (finCongr e.symm)
        ((A.1 * A.1ᵀ).map Complex.ofRealHom) := by
  refine ⟨rfl,?_⟩
  change planeProj q k (f x) = (A.1 * A.1ᵀ).map Complex.ofRealHom
  rw [h,planeProj_mk]

theorem bundle_equivalent_ofIndex (b : Bundle X) :
    Equivalent b (ofIndex b.proj b.idem b.herm) :=
  equivalent_of_reindex (Fintype.equivFin (Fin b.n)) fun _ => rfl

theorem planeBundle_homotopic [CompactSpace X] {f g : C(X, OrientedPlane q k)}
    (h : f.Homotopic g) : Equivalent (planeBundle f) (planeBundle g) := by
  obtain ⟨H⟩ := h
  refine (bundle_equivalent_ofIndex _).trans ((ofIndex_equivalent_of_homotopy
    ((planeProj q k).comp H.toContinuousMap) (fun z => planeProj_idem _)
    (fun z => planeProj_herm _) (fun x => ?_) fun x => ?_).trans
      (bundle_equivalent_ofIndex _).symm)
  · exact congrArg (planeProj q k) (H.apply_zero x)
  · exact congrArg (planeProj q k) (H.apply_one x)

theorem cls_add (a b : Bundle X) : cls (a.add b) = cls a + cls b :=
  map_add Algebra.GrothendieckAddGroup.of (Quotient.mk _ a : Classes X) (Quotient.mk _ b)

theorem cls_eq_of_equivalent {a b : Bundle X} (h : Equivalent a b) : cls a = cls b :=
  congrArg Algebra.GrothendieckAddGroup.of (Quotient.sound h)

theorem planeProj_sum (v : OrientedPlane q k) (w : OrientedPlane q' k') :
    planeProj (q+q') (k+k') (planeSum q k q' k' (v,w)) =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (planeProj q k v) 0 0 (planeProj q' k' w)) := by
  obtain ⟨A,rfl⟩ := Quotient.mk_surjective v
  obtain ⟨B,rfl⟩ := Quotient.mk_surjective w
  rw [planeSum_mk,planeProj_mk,planeProj_mk,planeProj_mk]
  change (realBlock A.1 B.1 * (realBlock A.1 B.1)ᵀ).map Complex.ofRealHom = _
  rw [realBlock_transpose,realBlock_mul]
  unfold realBlock
  rw [reindex_apply,reindex_apply,← submatrix_map,fromBlocks_map,
    Matrix.map_zero _ (map_zero _),Matrix.map_zero _ (map_zero _)]

theorem planeBundle_sum (f : C(X, OrientedPlane q k)) (g : C(X, OrientedPlane q' k')) :
    Equivalent ((planeBundle f).add (planeBundle g))
      (planeBundle ((planeSum q k q' k').comp (f.prodMk g))) :=
  equivalent_of_reindex (Equiv.refl _) fun x => planeProj_sum (f x) (g x)

theorem cls_planeBundle_sum (f : C(X, OrientedPlane q k)) (g : C(X, OrientedPlane q' k')) :
    cls (planeBundle ((planeSum q k q' k').comp (f.prodMk g))) =
      cls (planeBundle f) + cls (planeBundle g) := by
  rw [← cls_add]
  exact (cls_eq_of_equivalent (planeBundle_sum f g)).symm

theorem planeBundle_const (A : Frame q k) :
    Equivalent (trivialBundle X k)
      (planeBundle (ContinuousMap.const X (Quotient.mk (frameSetoid q k) A))) := by
  let v : Matrix (Fin q) (Fin k) ℂ := A.1.map Complex.ofRealHom
  have h : vᴴ = (A.1ᵀ).map Complex.ofRealHom := by
    refine Matrix.ext fun i j => ?_
    exact Complex.conj_ofReal _
  refine ⟨ContinuousMap.const X v,fun x => ?_⟩
  change vᴴ * v = (1 : Matrix (Fin k) (Fin k) ℂ) ∧
    v * vᴴ = planeProj q k (Quotient.mk (frameSetoid q k) A)
  rw [h,planeProj_mk,Matrix.map_mul]
  refine ⟨?_,rfl⟩
  rw [← Matrix.map_mul,A.2,Matrix.map_one _ (map_zero _) (map_one _)]

theorem homotopic_planeSum_mul {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {n : ℕ} (c : SphereModel n S) (V : OrientedPlane q k)
    (a b h : Ω^ (Fin (n+1)) (OrientedPlane q k) V)
    (hh : (show π_ (n+1) (OrientedPlane q k) V from ⟦h⟧) =
      (show π_ (n+1) (OrientedPlane q k) V from ⟦a⟧) *
        (show π_ (n+1) (OrientedPlane q k) V from ⟦b⟧))
    (F G H : C(S, OrientedPlane q k)) (hF : ∀ y, F (c.map y) = a y)
    (hG : ∀ y, G (c.map y) = b y) (hH : ∀ y, H (c.map y) = h y) :
    ((planeSum q k q k).comp (F.prodMk G)).Homotopic ((stabilizeRight q k V).comp H) := by
  have key : (show π_ (n+1) (OrientedPlane (q+q) (k+k)) (planeSum q k q k (V,V)) from
        Quotient.mk _ (genLoopMap (planeSum q k q k) (V,V)
          (⟨ContinuousMap.prodMk a.1 b.1,fun t ht => Prod.ext (a.2 t ht) (b.2 t ht)⟩ :
            Ω^ (Fin (n+1)) (OrientedPlane q k × OrientedPlane q k) (V,V)))) =
      homotopyGroupMap (stabilizeRight q k V) V n
        (show π_ (n+1) (OrientedPlane q k) V from ⟦h⟧) := by
    rw [hh,map_mul]
    exact class_planeSum V a b
  refine c.homotopic_of_genLoop (Quotient.exact key) _ _ (fun y => ?_) fun y => ?_
  · change planeSum q k q k (F (c.map y),G (c.map y)) = planeSum q k q k (a y,b y)
    rw [hF,hG]
  · change stabilizeRight q k V (H (c.map y)) = stabilizeRight q k V (h y)
    rw [hH]

end Novikov.Serre
