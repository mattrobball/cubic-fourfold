module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Comma.CardinalArrow
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Order.SuccPred.Int
public import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.Topology.UniformSpace.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Continuous

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

/-- Maps from the étale restriction of a cotangent object to the specified
two-term conormal complex. -/
abbrev normalChartConormalHom {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} (U : C) (R : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    (L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    {M G : SheafOfModules.{w} (ringCatSheaf (R.over U))} (d : M ⟶ G) : Type w :=
  let F : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf (R.over U)) :=
    SheafOfModules.overFunctor.{w} (ringCatSheaf R) U
  letI : PreservesFiniteLimits F := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
  letI : PreservesFiniteColimits F := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  letI : F.Additive := ⟨by intros; rfl⟩
  (F.mapDerivedCategory (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))).obj L ⟶
    DerivedCategory.Q.obj ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).obj (Arrow.mk d))














end HodgeAtoms.Stack
