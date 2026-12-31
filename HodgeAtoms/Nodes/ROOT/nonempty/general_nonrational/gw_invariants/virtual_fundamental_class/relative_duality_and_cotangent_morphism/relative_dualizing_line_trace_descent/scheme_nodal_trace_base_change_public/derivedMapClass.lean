module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derived_section_evaluates_at_class

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme.Modules (derivedAdjunction derivedPullbackStructureSheafIso
  derivedStructureSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in

/-- The functor from the derived category of modules on a scheme to the derived category of abelian
sheaves which forgets the module structure. -/
noncomputable def derivedToSheaf (P : Scheme.{u}) : DerivedCategory P.Modules ⥤
    DerivedCategory (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) :=
  (SheafOfModules.toSheaf P.ringCatSheaf).mapDerivedCategory

/-- Forgetting the module structure of a module placed in one degree. -/
noncomputable def derivedToSheafSingle (P : Scheme.{u}) (j : ℤ) :
    DerivedCategory.singleFunctor P.Modules j ⋙ derivedToSheaf P ≅
      SheafOfModules.toSheaf P.ringCatSheaf ⋙ DerivedCategory.singleFunctor _ j :=
  (SheafOfModules.toSheaf P.ringCatSheaf).mapDerivedCategorySingleFunctor j

/-- The map from the constant sheaf of integers to the structure sheaf that sends `1` to the unit
section. -/
noncomputable def constantUnitSection (P : Scheme.{u}) :
    (constantSheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      (SheafOfModules.toSheaf P.ringCatSheaf).obj (SheafOfModules.unit P.ringCatSheaf) :=
  Abelian.Ext.homEquiv₀ ((Sheaf.H.equiv₀ ((SheafOfModules.toSheaf P.ringCatSheaf).obj
    (SheafOfModules.unit P.ringCatSheaf)) isTerminalTop).symm
      (show (P.presheaf.obj (op ⊤) : Type u) from 1))

/-- The defining formula of the constant unit section as a degree-zero Ext class. -/
theorem constantUnitSection_eq (P : Scheme.{u}) :
    constantUnitSection P =
      Abelian.Ext.homEquiv₀ ((Sheaf.H.equiv₀ ((SheafOfModules.toSheaf P.ringCatSheaf).obj
        (SheafOfModules.unit P.ringCatSheaf)) isTerminalTop).symm
          (show (P.presheaf.obj (op ⊤) : Type u) from 1)) := by
  unfold constantUnitSection
  rfl

/-- A map from the structure sheaf to `T[-n]` in the derived category has class `c` if its value at
the unit section is the image of `c` in the derived category of abelian sheaves. -/
def derivedMapHasClass {P : Scheme.{u}} (T : P.Modules) (n : ℕ) (c : Cohomology T n)
    (x : derivedStructureSheaf P ⟶ (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T) : Prop :=
  (DerivedCategory.singleFunctor _ 0).map (constantUnitSection P) ≫
      (derivedToSheafSingle P 0).inv.app (SheafOfModules.unit P.ringCatSheaf) ≫
      (derivedToSheaf P).map x ≫ (derivedToSheafSingle P (-(n : ℤ))).hom.app T ≫
      ((DerivedCategory.singleFunctors _).shiftIso (n : ℤ) (-(n : ℤ)) 0
        (add_neg_cancel _)).inv.app ((SheafOfModules.toSheaf P.ringCatSheaf).obj T) =
    Abelian.Ext.hom c

/-- The defining equation of the class of a map from the structure sheaf to `T[-n]`. -/
theorem derivedMapHasClass_iff {P : Scheme.{u}} (T : P.Modules) (n : ℕ) (c : Cohomology T n)
    (x : derivedStructureSheaf P ⟶ (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T) :
    derivedMapHasClass T n c x ↔
      (DerivedCategory.singleFunctor _ 0).map (constantUnitSection P) ≫
          (derivedToSheafSingle P 0).inv.app (SheafOfModules.unit P.ringCatSheaf) ≫
          (derivedToSheaf P).map x ≫ (derivedToSheafSingle P (-(n : ℤ))).hom.app T ≫
          ((DerivedCategory.singleFunctors _).shiftIso (n : ℤ) (-(n : ℤ)) 0
            (add_neg_cancel _)).inv.app ((SheafOfModules.toSheaf P.ringCatSheaf).obj T) =
        Abelian.Ext.hom c :=
  Iff.rfl

end HodgeAtoms
