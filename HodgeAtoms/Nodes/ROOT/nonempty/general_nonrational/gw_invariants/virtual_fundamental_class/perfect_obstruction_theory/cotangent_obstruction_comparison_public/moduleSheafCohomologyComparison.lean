module

public meta import HodgeAtoms.Blueprint.Attr

import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Group.Equiv.Finite
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.TStructure
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalLimits
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Data.FinEnum
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Int.Range
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Oka.Algebra.Category.ModuleCat.Sheaf.Colimits
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

/-- The map on cohomology obtained by forgetting the module structure and
precomposing with the map from the constant integer sheaf given by the unit. -/
def moduleSheafCohomologyComparison
    {C : Type v} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] (R : Sheaf J RingCat.{v})
    [HasDerivedCategory.{w} (SheafOfModules.{v} R)]
    (M : SheafOfModules.{v} R) (n : ℕ)
    (x : (DerivedCategory.singleFunctor (SheafOfModules.{v} R) 0).obj (SheafOfModules.unit R) ⟶
      (DerivedCategory.singleFunctor (SheafOfModules.{v} R) (-(n : ℤ))).obj M) :
    letI : HasExt.{v} (Sheaf J AddCommGrpCat.{v}) := hasExt_of_enoughInjectives _
    Sheaf.H ((SheafOfModules.toSheaf R).obj M) n := by
  letI : HasExt.{v} (Sheaf J AddCommGrpCat.{v}) := hasExt_of_enoughInjectives _
  let A := Sheaf J AddCommGrpCat.{v}
  let U := SheafOfModules.toSheaf.{v} R
  let ι : (constantSheaf J AddCommGrpCat.{v}).obj (.of (ULift.{v} ℤ)) ⟶
      U.obj (SheafOfModules.unit R) :=
    (sheafificationAdjunction J AddCommGrpCat.{v}).homEquiv _ _ |>.symm
      { app := fun V => (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (1 : R.obj.obj V)
        naturality := by
          intro V W f
          ext z
          change z.down • (1 : R.obj.obj W) = (R.obj.map f) (z.down • (1 : R.obj.obj V))
          rw [map_zsmul, map_one] }
  letI : HasDerivedCategory.{v + 1} A := HasDerivedCategory.standard A
  let s := DerivedCategory.singleFunctor A
  refine (Abelian.Ext.homEquiv (X := (constantSheaf J AddCommGrpCat.{v}).obj
    (.of (ULift.{v} ℤ))) (Y := U.obj M) (n := n)).symm ?_
  exact (s 0).map ι ≫ (U.mapDerivedCategorySingleFunctor 0).inv.app _ ≫
    U.mapDerivedCategory.map x ≫ (U.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app M ≫
    ((DerivedCategory.singleFunctors A).shiftIso (n : ℤ) (-(n : ℤ)) 0
      (by simp)).inv.app (U.obj M)




set_option quotPrecheck false







set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512







































end HodgeAtoms.Stack
