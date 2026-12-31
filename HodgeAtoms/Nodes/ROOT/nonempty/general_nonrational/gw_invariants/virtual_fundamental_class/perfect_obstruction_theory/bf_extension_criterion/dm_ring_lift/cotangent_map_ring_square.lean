module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.descent_transport

/-!
# The cotangent map of a square over a square-zero thickening, on ringed topoi

A square from a square-zero thickening `T ⟶ T'` to a morphism `X ⟶ S` of Deligne-Mumford stacks has
a cotangent map, defined through smooth presentations. It is the cotangent map of the square of
étale ringed topoi.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

set_option quotPrecheck false in
/-- The comparison of the two composites of étale ringed topoi around a square with cell `γ`. -/
local notation "SquareCell" hX:max hS:max i:max p:max g:max h':max γ:max =>
  Sheaf.RingedToposMorphism.Iso.trans
    (ringedToposIsoSymm (etaleRingedToposCompositionIso p g hS hX (SchemeDM _)))
    (Sheaf.RingedToposMorphism.Iso.trans (etaleRingedToposTwoCellIso hS (SchemeDM _) γ)
      (etaleRingedToposCompositionIso h' (schemeStackMap i) hS (SchemeDM _) (SchemeDM _)))

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent map of a square over a thickening of schemes is the cotangent map of the square of
étale ringed topoi. -/
@[blueprint "dm_square_zero_cotangent_map_ringed_topos"]
theorem dmSquareZeroCotangentMap_eq_ringedToposCotangentBaseChange
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (ModuleSheaves X)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))] :
    dmSquareZeroCotangentMap hX hS i p g h' γ A B =
      ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism p hS hX)
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T))
        (inducedEtaleRingedToposMorphism h' hS (SchemeDM T'))
        (inducedEtaleRingedToposMorphism g hX (SchemeDM T))
        (SquareCell hX hS i p g h' γ) := by
  have hnat := dmCotangentPresentationIso_naturality (X₁ := X) (S₁ := S)
    (X₂ := schemeStack T) (S₂ := schemeStack T') hX hS (SchemeDM T) (SchemeDM T')
    (Iso.refl g) γ A B
  have hrefl := cotangentDescentTwoCellTransport (X := X) (S := S)
    (X' := schemeStack T) (S' := schemeStack T') hX (SchemeDM T) hS.isAlgebraicStack
    (SchemeDM T').isAlgebraicStack (Iso.refl g) (Iso.refl h') γ γ
    (by apply Iso.ext; simp) A B
  have hcell : (Bicategory.whiskerRightIso (Iso.refl g).symm p ≪≫ γ) = γ := by
    apply Iso.ext; simp
  dsimp only at hnat
  rw [hcell] at hnat
  have h₁ := dmSquareZeroCotangentMap_def hX hS i p g h' γ A B
  have h₂ := congrArg (fun v => (dmStackDerivedPullback g hX (SchemeDM T)).map
    (dmCotangentPresentationIso hX hS p A).hom ≫ v)
    ((congrArg (· ≫ (schemeCotangentPresentationIso i B).inv) hrefl).trans (Category.assoc _ _ _))
  exact h₁.trans (Eq.trans h₂ hnat)

end HodgeAtoms.Stack
