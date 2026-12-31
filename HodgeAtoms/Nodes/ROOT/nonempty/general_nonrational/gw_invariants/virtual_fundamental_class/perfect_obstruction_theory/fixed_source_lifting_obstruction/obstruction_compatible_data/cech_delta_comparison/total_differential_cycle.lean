module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_total_augmentations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.cech_delta_comparison.cochain_cycle_class
public import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Category.Grp.Basic

public section

open CategoryTheory Limits Opposite HomologicalComplex

namespace HodgeAtoms.PseudoTorsor

attribute [local instance] HodgeAtoms.siteCechTotalComplexShape

universe w

/-- The image under a morphism into the total complex of a degree-one cycle is again a
cycle in the total complex. -/
theorem total_d_apply_eq_zero_of_cycle
    (K : HomologicalComplex₂ AddCommGrpCat.{w} (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [K.HasTotal (ComplexShape.up ℕ)]
    (S : CochainComplex AddCommGrpCat.{w} ℕ)
    (a : S ⟶ K.total (ComplexShape.up ℕ))
    (u : S.X 1) (hu : S.d 1 2 u = 0) :
    (K.total (ComplexShape.up ℕ)).d 1 2 (a.f 1 u) = 0 :=
  map_cycle_condition S (K.total (ComplexShape.up ℕ)) a 1 u hu

end HodgeAtoms.PseudoTorsor
