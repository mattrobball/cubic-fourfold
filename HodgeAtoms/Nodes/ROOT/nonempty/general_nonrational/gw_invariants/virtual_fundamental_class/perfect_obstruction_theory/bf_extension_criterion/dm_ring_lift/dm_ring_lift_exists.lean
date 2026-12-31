module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.cotangent_map_ring_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.ring_lift_criterion

/-!
# The ring map given by a vanishing cotangent obstruction

For a square from a square-zero thickening of schemes to a morphism of Deligne-Mumford stacks, if the
cotangent map followed by the map to the conormal sheaf vanishes, the structure sheaf of the source
stack maps to that of the thickening, compatibly with the square.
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
/-- Let `i : T ⟶ T'` be a square-zero thickening and let a square map it to a morphism `p : X ⟶ S`
of Deligne-Mumford stacks. If the cotangent map of the square followed by the truncation to the
conormal sheaf vanishes, the map from the inverse image of the structure sheaf of `X` to that of `T`
lifts to the inverse image of the structure sheaf of `T'`, compatibly with the structure sheaf of
`S`. -/
@[blueprint "dm_ring_lift_of_cotangent_map_zero"]
theorem exists_ringLift_of_dmSquareZeroCotangentMap_eq_zero
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation (X := X) (S := S) p)
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (ModuleSheaves X)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    (h0 : dmSquareZeroCotangentMap hX hS i p g h' γ A B ≫
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
      (cotangentSquareZeroQuotientTruncation
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)).structureMap
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom = 0) :
    ∃ s : (ringedInverseImage (inducedEtaleRingedToposMorphism g hX (SchemeDM T)).geometric).obj
          (structureSheafCommRing X.toSchPseudofunctor) ⟶
        (ringedInverseImage (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
          (SchemeDM T)).geometric).obj (structureSheafCommRing (schemeStack T').toSchPseudofunctor),
      (ringedInverseImage (inducedEtaleRingedToposMorphism g hX (SchemeDM T)).geometric).map
          (inducedEtaleRingedToposMorphism p hS hX).structureMap ≫ s =
        (RingedToposMorphism.squareBaseRingMap (inducedEtaleRingedToposMorphism p hS hX)
          (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T))
          (inducedEtaleRingedToposMorphism h' hS (SchemeDM T'))
          (inducedEtaleRingedToposMorphism g hX (SchemeDM T))
          (SquareCell hX hS i p g h' γ)).1 ∧
      s ≫ (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)).structureMap =
        (inducedEtaleRingedToposMorphism g hX (SchemeDM T)).structureMap := by
  obtain ⟨surj, sq⟩ := squareZeroEtaleQuotient i hi
  obtain ⟨m, hm, -⟩ := cotangentSquareZeroKernel_existsUnique _ surj sq
  have h1 : dmSquareZeroCotangentMap hX hS i p g h' γ A B ≫
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) = 0 := by
    refine (cancel_mono (cotangentSquareZeroQuotientTruncation _ surj sq).hom).1 ?_
    exact (Category.assoc _ _ _).trans (h0.trans Limits.zero_comp.symm)
  rw [dmSquareZeroCotangentMap_eq_ringedToposCotangentBaseChange,
    ringedToposCotangentBaseChange_def] at h1
  exact exists_ringLift_of_cotangentMap_truncation_eq_zero
    (B := structureSheafCommRing X.toSchPseudofunctor)
    (B' := structureSheafCommRing (schemeStack T).toSchPseudofunctor) _ _ _ _
    (RingedToposMorphism.squareBaseRingMap _ _ _ _ _).2 _ m surj hm.2.1 hm.2.2.1 hm.2.2.2 h1

end HodgeAtoms.Stack
