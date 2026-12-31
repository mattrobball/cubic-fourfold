module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public section
open CategoryTheory AlgebraicGeometry
universe u
namespace HodgeAtoms

/-- A morphism over an algebraically closed field `k` that is constant with value a closed
point `p`, from a reduced scheme locally of finite type, pulls every line bundle back to one of
Euler degree zero. -/
@[blueprint "constant_map_euler_degree"]
theorem eulerDegree_pullback_eq_zero_of_constant {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [IsReduced X]
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    (i : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated i] [LocallyOfFiniteType i]
    (g : X ⟶ Y) (hg : g ≫ i = f) (p : Y) (hp : IsClosed ({p} : Set Y))
    (hconst : ∀ x : X, g x = p) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree k
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj L) = 0 := by
  have hgf : g = f ≫ pointOfClosedPoint i p hp := by
    have : LocallyOfFiniteType (g ≫ i) := by rw [hg]; infer_instance
    refine ext_of_apply_eq i Set.univ isOpen_univ.isLocallyClosed dense_univ (fun x _ _ => ?_) ?_
    · rw [hconst x, Scheme.Hom.comp_apply, pointOfClosedPoint_apply]
    · rw [hg, Category.assoc, pointOfClosedPoint_comp, Category.comp_id]
  have hone : TauCeti.AlgebraicGeometry.LineBundleClass.pullback (pointOfClosedPoint i p hp)
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) = 1 := Subsingleton.elim _ _
  rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
    ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk, hgf,
    ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, hone,
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback_one,
    TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_one]

end HodgeAtoms
