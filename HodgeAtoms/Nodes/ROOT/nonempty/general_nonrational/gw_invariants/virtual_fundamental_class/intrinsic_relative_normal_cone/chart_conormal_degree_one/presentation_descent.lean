module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.descent_transport

/-!
# The descent of cotangent complexes on the small étale models

For a commutative square of Deligne--Mumford stacks the map between the relative cotangent complexes
is, on the small étale models, the cotangent map of the square of étale ringed topoi.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
/-- Modules on the small étale site of a stack. -/
local notation "EtaleModules" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

/-- For a commutative square of Deligne--Mumford stacks the descent of the cotangent complexes is, on
the small étale models, the cotangent map of the square of étale ringed topoi. -/
theorem dmCotangentPresentationIso_descent {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hX' : IsDeligneMumford X') (hS' : IsDeligneMumford S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (γ : g ≫ f ≅ f' ≫ h)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    [HasDerivedCategory.{u + 1} (EtaleModules X)] [HasDerivedCategory.{u + 1} (EtaleModules X')] :
    (dmStackDerivedPullback g hX hX').map (dmCotangentPresentationIso hX hS f A).hom ≫
      (RelativeDmCotangentDescent hX hX' hS.isAlgebraicStack hS'.isAlgebraicStack f f' g h γ A A').val ≫
      (dmCotangentPresentationIso hX' hS' f' A').inv =
    ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism f hS hX)
      (inducedEtaleRingedToposMorphism f' hS' hX') (inducedEtaleRingedToposMorphism h hS hS')
      (inducedEtaleRingedToposMorphism g hX hX')
      ((ringedToposIsoSymm (etaleRingedToposCompositionIso f g hS hX hX')).trans
        ((etaleRingedToposTwoCellIso hS hX' γ).trans
          (etaleRingedToposCompositionIso h f' hS hS' hX'))) := by
  have hnat := dmCotangentPresentationIso_naturality hX hS hX' hS' (Iso.refl g) γ A A'
  have hrefl := cotangentDescentTwoCellTransport hX hX' hS.isAlgebraicStack hS'.isAlgebraicStack
    (Iso.refl g) (Iso.refl h) γ γ (by apply Iso.ext; simp) A A'
  have hcell : (Bicategory.whiskerRightIso (Iso.refl g).symm f ≪≫ γ) = γ := by
    apply Iso.ext; simp
  dsimp only at hnat
  rw [hcell] at hnat
  exact (congrArg (fun v => (dmStackDerivedPullback g hX hX').map
    (dmCotangentPresentationIso hX hS f A).hom ≫ v)
    ((congrArg (· ≫ (dmCotangentPresentationIso hX' hS' f' A').inv) hrefl).trans
      (Category.assoc _ _ _))).trans hnat

end HodgeAtoms.Stack
