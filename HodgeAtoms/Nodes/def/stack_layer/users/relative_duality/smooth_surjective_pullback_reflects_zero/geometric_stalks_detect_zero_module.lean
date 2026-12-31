module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_points_conservative
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- A module sheaf on the small étale site of a stack is zero if the fiber of its underlying
sheaf of abelian groups vanishes at every point of the small étale site whose fiber functor
is represented by a geometric point of the stack. A geometric point of an arbitrary stack in
groupoids need not induce such a site point, so this is the conservative family of
`stack_etale_geometric_points_conservative`, not all geometric points. -/
@[blueprint "geometric_stalks_detect_zero_module"]
theorem geometricStalks_detectZeroModule {X : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : ∀ (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor)),
      (∃ x : GeometricPoint X, Nonempty (p.fiber ≅ geometricPointEtaleFiber x.point)) →
        Limits.IsZero ((p.sheafFiber (A := AddCommGrpCat.{u + 1})).obj
          ((SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).obj M))) :
    Limits.IsZero M := by
  have hS : Limits.IsZero
      ((SheafOfModules.toSheaf
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).obj M) := by
    have hcons := geometricPoints_conservative (X := X)
    have hrefl := hcons.jointlyReflectIsomorphisms (AddCommGrpCat.{u + 1})
    have hiso : CategoryTheory.IsIso
        (0 : (SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).obj M ⟶
          (SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).obj M) := by
      rw [hrefl.isIso_iff]
      intro Φ
      exact (hM Φ.obj Φ.property).isIso (hM Φ.obj Φ.property) _
    exact (Limits.IsZero.iff_id_eq_zero _).mpr (Limits.isIsoZeroSelfEquiv _ hiso)
  have hmapiso : CategoryTheory.IsIso
      ((SheafOfModules.toSheaf
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).map (0 : M ⟶ M)) :=
    hS.isIso hS _
  have hiso : CategoryTheory.IsIso (0 : M ⟶ M) :=
    @Functor.ReflectsIsomorphisms.reflects _ _ _ _
      (SheafOfModules.toSheaf
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) _ M M (0 : M ⟶ M) hmapiso
  exact (Limits.IsZero.iff_id_eq_zero M).mpr (Limits.isIsoZeroSelfEquiv M hiso)

end HodgeAtoms.Stack
