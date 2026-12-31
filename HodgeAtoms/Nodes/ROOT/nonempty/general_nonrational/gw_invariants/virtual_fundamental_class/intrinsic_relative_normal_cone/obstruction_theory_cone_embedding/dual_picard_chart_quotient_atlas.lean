module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vector_bundle_translation_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.total_space_helpers

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The canonical atlas `h_{V(F₁)} ⟶ [V(F₁)/V(F₀)]` of the translation quotient of the
total space of `F₁` by the total space of `F₀` acting through `d`, together with its
smooth and surjective representability, from the quotient-by-group-scheme theorem. -/
theorem vectorBundleTranslationQuotient_quotientAtlasMap_isRepresentable
    {U : Scheme.{u}} {F₀ F₁ : FiniteLocallyFreeSheaf U} (d : F₀ ⟶ F₁) :
    letI : GrpObj (vectorBundleTranslationAction d).1.X := (vectorBundleTranslationAction d).1.grp
    letI : ModObj (vectorBundleTranslationAction d).1.X (vectorBundleTranslationAction d).2.X :=
      (vectorBundleTranslationAction d).2.mod
    letI : IsAffineHom (vectorBundleTranslationAction d).1.X.hom := ((totalSpaceScheme U).obj F₀).prop
    letI : Smooth (vectorBundleTranslationAction d).1.X.hom :=
      HodgeAtoms.Stack.SmoothAmbientConeQuotient.smooth_totalSpaceScheme F₀
    IsRepresentableWith (HoldsViaSome @Smooth)
        (quotientAtlasMap (vectorBundleTranslationAction d).1.X (vectorBundleTranslationAction d).2.X) ∧
      IsRepresentableWith (HoldsViaSome @Surjective)
        (quotientAtlasMap (vectorBundleTranslationAction d).1.X (vectorBundleTranslationAction d).2.X) := by
  let action := vectorBundleTranslationAction d
  letI : GrpObj action.1.X := action.1.grp
  letI : ModObj action.1.X action.2.X := action.2.mod
  letI : IsAffineHom action.1.X.hom := ((totalSpaceScheme U).obj F₀).prop
  letI : Smooth action.1.X.hom := HodgeAtoms.Stack.SmoothAmbientConeQuotient.smooth_totalSpaceScheme F₀
  exact quotientAtlasMap_isRepresentable action.1.X action.2.X

end HodgeAtoms.Stack
