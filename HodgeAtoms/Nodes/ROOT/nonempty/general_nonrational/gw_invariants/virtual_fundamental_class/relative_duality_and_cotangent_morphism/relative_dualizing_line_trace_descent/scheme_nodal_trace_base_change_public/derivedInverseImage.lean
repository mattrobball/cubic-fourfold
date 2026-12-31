module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derived_section_evaluates_at_class
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme.Modules (derivedAdjunction derivedPullbackStructureSheafIso
  derivedStructureSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in

/-- The inverse image of abelian sheaves along a morphism of schemes, on derived categories. -/
noncomputable def derivedInverseImage {P P' : Scheme.{u}} (h : P' ⟶ P) :
    DerivedCategory (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) ⥤
      DerivedCategory (Sheaf (Opens.grothendieckTopology P') AddCommGrpCat.{u}) :=
  ((Opens.map h.base).sheafPullback AddCommGrpCat.{u} (Opens.grothendieckTopology P)
    (Opens.grothendieckTopology P')).mapDerivedCategory

/-- The inverse image of an abelian sheaf placed in one degree. -/
noncomputable def derivedInverseImageSingle {P P' : Scheme.{u}} (h : P' ⟶ P) (j : ℤ) :
    DerivedCategory.singleFunctor _ j ⋙ derivedInverseImage h ≅
      (Opens.map h.base).sheafPullback AddCommGrpCat.{u} (Opens.grothendieckTopology P)
        (Opens.grothendieckTopology P') ⋙ DerivedCategory.singleFunctor _ j :=
  ((Opens.map h.base).sheafPullback AddCommGrpCat.{u} (Opens.grothendieckTopology P)
    (Opens.grothendieckTopology P')).mapDerivedCategorySingleFunctor j

end HodgeAtoms
