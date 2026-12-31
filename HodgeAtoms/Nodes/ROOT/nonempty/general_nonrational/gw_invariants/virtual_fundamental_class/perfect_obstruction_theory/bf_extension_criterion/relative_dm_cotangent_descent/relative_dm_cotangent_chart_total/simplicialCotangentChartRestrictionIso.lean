module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_sheaf

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u
universe v w

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- The universe-lifted total structure presheaf of global functions on the
total small étale site of a diagram of algebraic spaces is a sheaf: degreewise
it is the universe lift of the degreewise structure presheaf, which is a sheaf
since each algebraic space is Deligne-Mumford, and a presheaf on the total site
whose degreewise restrictions are sheaves is a sheaf. -/
theorem simplicialSpaceEtaleSite_structurePresheaf_isSheaf
    {C : Type v} [Category.{w} C] (D : Cᵒᵖ ⥤ AlgSpace.{u}) :
    Presheaf.IsSheaf (SimplicialSpaceEtaleSite.topology D)
      (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
        commRingUniverseLift.{max v w, u + 1}) := by
  have htype : Presheaf.IsSheaf (SimplicialSpaceEtaleSite.topology D)
      ((SimplicialSpaceEtaleSite.structurePresheaf D ⋙
        commRingUniverseLift.{max v w, u + 1}) ⋙ forget CommRingCat) := by
    apply simplicialSpaceEtaleSite_isSheaf_of_degreewise
    intro m
    have hdeg : Presheaf.IsSheaf
        (etaleTopology (ofAlgSpace (D.obj m)).toSchPseudofunctor)
        (structurePresheaf (ofAlgSpace (D.obj m)).toSchPseudofunctor) :=
      EtaleDiffLF.structurePresheaf_isSheaf_commRing (ofAlgSpace (D.obj m))
        (algebraicSpace_isDeligneMumford _)
    have hdegType : Presheaf.IsSheaf
        (etaleTopology (ofAlgSpace (D.obj m)).toSchPseudofunctor)
        (structurePresheaf (ofAlgSpace (D.obj m)).toSchPseudofunctor ⋙
          forget CommRingCat) :=
      (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).1 hdeg
    have hlift : Presieve.IsSheaf
        (etaleTopology (ofAlgSpace (D.obj m)).toSchPseudofunctor)
        ((structurePresheaf (ofAlgSpace (D.obj m)).toSchPseudofunctor ⋙
          forget CommRingCat) ⋙ uliftFunctor.{max v w, u + 1}) :=
      Presieve.isSheaf_comp_uliftFunctor _
        ((isSheaf_iff_isSheaf_of_type _ _).1 hdegType)
    exact hlift
  exact (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).2 htype

/-- The natural isomorphism of commutative-ring presheaves on the degree-`n`
small étale site between the degreewise structure sheaf of `X_n` and the
restriction of the total structure sheaf of `X` along the degree inclusion:
inverse sheafification at the degreewise end, the universe-lift ring
identification of global functions, and sheafification at the total end. -/
def simplicialDegreeStructureSheafIso
    {X : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ) :
    (structureSheafCommRing (ofAlgSpace (X.obj n)).toSchPseudofunctor).obj ≅
      (SimplicialSpaceEtaleSite.degreeInclusion X n).op ⋙
        (SimplicialSpaceEtaleSite.structureSheaf X).obj := by
  have hdeg : Presheaf.IsSheaf
      (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
      (structurePresheaf (ofAlgSpace (X.obj n)).toSchPseudofunctor) :=
    EtaleDiffLF.structurePresheaf_isSheaf_commRing (ofAlgSpace (X.obj n))
      (algebraicSpace_isDeligneMumford _)
  have hβ : structurePresheaf (ofAlgSpace (X.obj n)).toSchPseudofunctor ≅
      (simplicialSpaceEtaleSite_degreeInclusion X n).op ⋙
        (SimplicialSpaceEtaleSite.structurePresheaf X ⋙
          commRingUniverseLift.{0, u + 1}) :=
    NatIso.ofComponents (fun _ => ULift.ringEquiv.symm.toCommRingCatIso) (by
      intro U V f
      ext s
      rfl)
  have htot : Presheaf.IsSheaf (SimplicialSpaceEtaleSite.topology X)
      (SimplicialSpaceEtaleSite.structurePresheaf X ⋙
        commRingUniverseLift.{0, u + 1}) :=
    simplicialSpaceEtaleSite_structurePresheaf_isSheaf X
  exact (isoSheafify _ hdeg).symm ≪≫ hβ ≪≫
    Functor.isoWhiskerLeft _ (isoSheafify _ htot)


end HodgeAtoms.Stack
