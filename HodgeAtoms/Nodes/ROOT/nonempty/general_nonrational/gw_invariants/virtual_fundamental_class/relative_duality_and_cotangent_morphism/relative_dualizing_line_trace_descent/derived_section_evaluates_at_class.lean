module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Topology.Sheaves.Abelian

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme.Modules (derivedAdjunction derivedPullbackStructureSheafIso
  derivedStructureSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

/-- The adjunct of `ξ`, evaluated at the constant unit of `O_P`, equals the
Ext image of the cohomology class `c`. -/
@[blueprint "derived_section_evaluates_at_class"]
noncomputable def derivedSectionEvaluatesAtClass
    {S P : Scheme.{u}} (p : P ⟶ S) (T : P.Modules) (n : ℕ)
    (c : Cohomology T n)
    (ξ : derivedStructureSheaf S ⟶
      R[p].obj ((DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T)) : Prop := by
  let W := (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T
  let OP := SheafOfModules.unit P.ringCatSheaf
  let F := SheafOfModules.toSheaf P.ringCatSheaf
  let unitSection : (F.obj OP).obj.obj (op ⊤) := by
    change (P.presheaf.obj (op ⊤) : Type u)
    exact 1
  let constantUnit := Abelian.Ext.homEquiv₀
    ((Sheaf.H.equiv₀ (F.obj OP) isTerminalTop).symm unitSection)
  let topClass := Abelian.Ext.hom c
  let ξP := (derivedPullbackStructureSheafIso p).inv ≫
    ((derivedAdjunction p).homEquiv (derivedStructureSheaf S) W).symm ξ
  exact (DerivedCategory.singleFunctor _ 0).map constantUnit ≫
      (F.mapDerivedCategorySingleFunctor 0).inv.app OP ≫ F.mapDerivedCategory.map ξP ≫
      (F.mapDerivedCategorySingleFunctor (-(n : ℤ))).hom.app T ≫
      ((DerivedCategory.singleFunctors _).shiftIso (n : ℤ) (-(n : ℤ)) 0
        (add_neg_cancel _)).inv.app (F.obj T) = topClass

end HodgeAtoms
