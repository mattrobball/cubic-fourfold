module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.RiemannRoch
public import StacksFrontier.AlgebraicGeometry.TwistCohomologyFiniteness.Basic
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.ComparisonAndDegreeZero
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.DerivedSectionsVersusSiteCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.Basic

/-!
# Genus zero from vanishing native H^1 of the unit sheaf
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TopologicalSpace

set_option linter.style.haveILetI false

universe u

namespace HodgeAtoms.Stack

/-- If `H^1(X, O_X)` in the native TauCeti sense is a subsingleton, the
StacksFrontier genus of a proper structure morphism `f : X ⟶ Spec k` is zero. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.genus_zero_of_h1_subsingleton"]
theorem genus_eq_zero_of_h1_subsingleton
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (h : Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (SheafOfModules.unit X.ringCatSheaf) 1)) :
    Stacks.AlgebraicGeometry.genus f = 0 := by
  haveI : Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (SheafOfModules.unit X.ringCatSheaf) 1) := h
  have hterm : IsTerminal (⊤ : X.Opens) := Limits.isTerminalTop
  have hiso1 : ((forget₂
        (ModuleCat (X.ringCatSheaf.obj.obj (op (⊤ : X.Opens)))) AddCommGrpCat).obj
        (((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived 1).obj
          (SheafOfModules.unit X.ringCatSheaf))) ≅
      (((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat).obj
          (op (⊤ : X.Opens))).rightDerived 1).obj
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj
          (SheafOfModules.unit X.ringCatSheaf)) :=
    (Stacks.Cohomology.ModuleComparison.rightDerivedSectionsForgetIso
      X.ringCatSheaf (⊤ : X.Opens) 1).app _
  have hiso2 : (((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat).obj
          (op (⊤ : X.Opens))).rightDerived 1).obj
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj
          (SheafOfModules.unit X.ringCatSheaf)) ≅
      (Sheaf.functorH (Opens.grothendieckTopology X) 1).obj
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj
          (SheafOfModules.unit X.ringCatSheaf)) :=
    (Stacks.Cohomology.GlobalSections.rightDerivedSectionsIsoFunctorH
      (Opens.grothendieckTopology X) (⊤ : X.Opens) hterm 1).app _
  have hsubC : Subsingleton
      ↥((Sheaf.functorH (Opens.grothendieckTopology X) 1).obj
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj
          (SheafOfModules.unit X.ringCatSheaf))) := h
  haveI := hsubC
  have hsubA : Subsingleton
      ↥(((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived 1).obj
        (SheafOfModules.unit X.ringCatSheaf)) :=
    (CategoryTheory.Iso.addCommGroupIsoToAddEquiv (hiso1 ≪≫ hiso2)).toEquiv.subsingleton
  haveI hsubR : Subsingleton
      ↥((ModuleCat.restrictScalars
          (Stacks.AlgebraicGeometry.cohomologyOverFieldSectionRingHom k f)).obj
        (((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived 1).obj
          (SheafOfModules.unit X.ringCatSheaf))) := hsubA
  rw [← Stacks.AlgebraicGeometry.finrank_cohomologyOverField_one_unit_eq_genus k f,
    Stacks.AlgebraicGeometry.cohomologyOverField_eq k f (SheafOfModules.unit X.ringCatSheaf) 1]
  exact Module.finrank_zero_of_subsingleton

end HodgeAtoms.Stack
