module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
  dmModulePullback_additive
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Lf" => dmStackDerivedPullback
local notation "Lm" => dmModulePullback
local notation "Free" Z:max => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z)))

unseal dmModulePullback in
/-- The chain isomorphism presenting a comparison with two given components,
written with module pullbacks of stacks. -/
theorem IsPresentedWithComponents.exists_dmComponents {Z P X : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom P Z} {p : StackInGroupoids.Hom P X}
    {hZ : IsDeligneMumford Z} {hP : IsDeligneMumford P} {hX : IsDeligneMumford X}
    {R : CochainComplex (DifferentialStackModules Z) ℤ}
    {E : CochainComplex (DifferentialStackModules X) ℤ}
    {j : (Lf q hZ hP).obj (DerivedCategory.Q.obj R) ≅ (Lf p hX hP).obj (DerivedCategory.Q.obj E)}
    {n : (Lm q hZ hP).obj (R.X (-1)) ⟶ (Lm p hX hP).obj (E.X (-1))}
    {o : (Lm q hZ hP).obj (R.X 0) ⟶ (Lm p hX hP).obj (E.X 0)}
    (h : IsPresentedWithComponents (inducedEtaleRingedToposMorphism q hZ hP)
      (inducedEtaleRingedToposMorphism p hX hP) R E j n o) :
    ∃ c : ((Lm q hZ hP).mapHomologicalComplex (ComplexShape.up ℤ)).obj R ≅
        ((Lm p hX hP).mapHomologicalComplex (ComplexShape.up ℤ)).obj E,
      (dmCochainPullbackComparison q hZ hP).app R ≫ DerivedCategory.Q.map c.hom =
        j.hom ≫ (dmCochainPullbackComparison p hX hP).app E ∧
      c.hom.f (-1) = n ∧ c.hom.f 0 = o := by
  obtain ⟨e, he, hn, ho⟩ := h
  exact ⟨e, he, eq_of_heq hn, eq_of_heq ho⟩

end HodgeAtoms
