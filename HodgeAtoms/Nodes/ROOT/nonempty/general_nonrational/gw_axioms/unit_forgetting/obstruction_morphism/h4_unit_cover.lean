module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_derived_isIso_of_etale_surjective_scheme_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.dm_etale_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_unit_mate

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

set_option backward.isDefEq.respectTransparency false in
/-- The derived unit of a representable morphism of DM stacks can be checked
after pulling the entire square back to an étale scheme cover of its target. -/
theorem contractionUnit_isIso_of_etaleCover
    {X S : StackInGroupoids.{0}} {W : Scheme.{0}}
    (f : StackInGroupoids.Hom X S) (a : StackInGroupoids.Hom (schemeStack W) S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hW : IsDeligneMumford (schemeStack W))
    (hP : IsDeligneMumford (twoFibreProductStack f a))
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (A : DerivedCategory (DifferentialStackModules S)) :
    let p : StackInGroupoids.Hom (twoFibreProductStack f a) (schemeStack W) :=
      TauCeti.Stack.twoFiberProduct.snd f a
    let adj := (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj
    let adj' := (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism p hW hP)).derivedAdj
    IsIso (adj'.unit.app ((dmStackDerivedPullback a hS hW).obj A)) →
      IsIso (adj.unit.app A) := by
  intro p adj adj' hu
  have hb := dmEtaleBaseChange f a hX hS hW hP hf ha
    ((dmStackDerivedPullback f hS hX).obj A)
  rw [dmDerivedBaseChangeComparison_eq, dmDerivedBaseChangeComparisonOfCell_eq] at hb
  refine etaleDerived_isIso_of_etaleSurjectiveSchemeCover hS a ha hs (adj.unit.app A) ?_
  exact isIso_map_unit_of_mate adj adj' _ A hb hu

end HodgeAtoms.Stack
