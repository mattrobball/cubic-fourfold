module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.scheme_differential_pair_relative_differentials_spec_iso
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The relative differential sheaf of a smooth morphism to an affine scheme is finite locally
free. -/
@[blueprint "fixed_source_smooth_differentials_affine_base"]
theorem schemeDifferentialPair_isFiniteLocallyFree_affineBase {R : Type u} [CommRing R]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of R)) [Smooth q] :
    Scheme.Modules.isFiniteLocallyFree Y (HodgeAtoms.schemeDifferentialPair q).1 := by
  letI : Y.Over (Spec (CommRingCat.of R)) := ⟨q⟩
  haveI : Smooth (Y ↘ Spec (CommRingCat.of R)) := by
    change Smooth q
    infer_instance
  let e := Classical.choice (HodgeAtoms.Stack.schemeDifferentialPair_relativeDifferentials_specIso
    (R := R) (Y := Y))
  exact (Scheme.Modules.isFiniteLocallyFree Y).prop_of_iso e.symm
    (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_relativeDifferentials (R := R) (X := Y))

end HodgeAtoms.Stack
