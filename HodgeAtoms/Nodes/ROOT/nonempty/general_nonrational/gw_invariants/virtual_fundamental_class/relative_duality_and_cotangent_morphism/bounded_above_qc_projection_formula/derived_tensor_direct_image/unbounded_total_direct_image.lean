module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- The unbounded total right-derived direct image of a morphism of ringed topoi.
It is Mathlib's total right-derived functor for the existing degreewise additive
module direct image, localized at quasi-isomorphisms. Its canonical comparison,
K-injective computation, replacement independence, and triangulated structure
are recorded by the corresponding child nodes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image"]
noncomputable def unboundedTotalDirectImage
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [_hAdd : (CategoryTheory.Sheaf.moduleDirectImage φ).Additive]
    :
    DerivedCategory (SheafOfModules (ringCatSheaf S)) ⥤
      DerivedCategory (SheafOfModules (ringCatSheaf R)) := by
  let hDerivedExists := hasRightDerived_of_kInjectiveReplacement φ
    (fun X => unbounded_k_injective_replacement D K (ringCatSheaf S) X)
  let hAdd' := hDerivedExists.choose
  letI := hAdd'
  let F₀ := (CategoryTheory.Sheaf.moduleDirectImage φ).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let W := HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
    (ComplexShape.up ℤ)
  let F := F₀ ⋙ DerivedCategory.Q
  have hDerived : F.HasRightDerivedFunctor W := hDerivedExists.choose_spec
  letI : F.HasRightDerivedFunctor W := hDerived
  exact F.totalRightDerived DerivedCategory.Q W

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
