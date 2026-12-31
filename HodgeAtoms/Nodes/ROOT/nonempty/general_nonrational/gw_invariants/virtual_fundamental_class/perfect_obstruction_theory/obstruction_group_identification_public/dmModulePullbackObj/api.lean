module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

attribute [local instance] _root_.Child1

/-- Retain the coefficient and base-change laws on the same family when passing to
another compatibility condition, and extract a further consequence of that family. -/
@[blueprint "dm_obstruction_group_family_map_and_extract"]
theorem dmObstructionGroupIdentificationFamilyWith.mapAndExtract
    {S : Scheme.{u}} {moduli : StackOver S} {U Y : StackInGroupoids.{u}}
    {π : StackInGroupoids.Hom U moduli.X} {F : StackInGroupoids.Hom U Y}
    {hM : IsDeligneMumford moduli.X} {hU : IsDeligneMumford U} {hY : IsDeligneMumford Y}
    {E : DerivedCategory (DifferentialStackModules moduli.X)} {A : DifferentialStackModules Y}
    {P Q : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E A → Prop}
    {R : Prop}
    (h : dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU hY E A (some P))
    (f : ∀ e, P e → R ∧ Q e) :
    R ∧ dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU hY E A (some Q) := by
  obtain ⟨e, laws, hP⟩ := h
  obtain ⟨hR, hQ⟩ := f e hP
  exact ⟨hR, e, laws, hQ⟩

end HodgeAtoms.Stack
