module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vector_bundle_translation_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.total_space_helpers
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The translation quotient of the total space of a finite locally free sheaf
`F₁` by the total space of `F₀` acting through a map `d : F₀ ⟶ F₁`, over an
arbitrary base scheme, is an algebraic stack. The group scheme is the total
space of `F₀`, affine and smooth over the base, acting on the total space of
`F₁` by translation; algebraicity is the quotient-by-group-scheme theorem. -/
@[blueprint "vector_bundle_translation_quotient_is_algebraic"]
theorem vectorBundleTranslationQuotient_isAlgebraicStack {U : Scheme.{0}}
    {F₀ F₁ : FiniteLocallyFreeSheaf U} (d : F₀ ⟶ F₁) :
    IsAlgebraicStack (vectorBundleTranslationQuotient d).X := by
  let action := vectorBundleTranslationAction d
  letI : GrpObj action.1.X := action.1.grp
  letI : ModObj action.1.X action.2.X := action.2.mod
  letI : IsAffineHom action.1.X.hom := ((totalSpaceScheme U).obj F₀).prop
  letI : Smooth action.1.X.hom := SmoothAmbientConeQuotient.smooth_totalSpaceScheme F₀
  exact quotientStackByGroupScheme_isArtin action.1.X action.2.X

end HodgeAtoms.Stack
