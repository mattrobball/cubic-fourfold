module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- The algebraic space underlying the identity chart of `A` is `A` itself. -/
theorem identityChart_underlying (A : AlgSpace.{u}) : (identityChart A).V = A := by
  rw [identityChart]

/-- The identity chart of `A`, written out: `A` itself with the stack map of the
identity presheaf morphism. -/
theorem identityChart_eq (A : AlgSpace.{u}) :
    identityChart A =
      ⟨A, CategoryTheory.Pseudofunctor.ofPresheafMap (CategoryTheory.CategoryStruct.id A).hom,
        (isEtaleSpaceHom_iff (CategoryTheory.CategoryStruct.id A)).mp
          (iso_isEtaleSpaceHom (Iso.refl A))⟩ := by
  rw [identityChart]

end HodgeAtoms.Stack
