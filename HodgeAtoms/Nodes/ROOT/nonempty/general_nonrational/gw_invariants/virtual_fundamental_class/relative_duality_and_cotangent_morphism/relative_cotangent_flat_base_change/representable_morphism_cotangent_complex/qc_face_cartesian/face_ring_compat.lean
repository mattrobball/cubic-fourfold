module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sectionPairRingEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
import StacksFrontier.AlgebraicGeometry.Simplicial.ComponentRingedTopos.QuasicoherentCartesian
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" X:arg Y:arg f:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap f)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)


set_option backward.isDefEq.respectTransparency false in
/-- The structure map of the induced étale ringed morphism for a face evaluates
at a section pair by pullback of functions along the same space map as
total-site restriction (`simplicialModule_faceMap` hypothesis). -/
@[blueprint "face_cartesian_ring_compat"]
theorem faceCartesianRingCompat {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n) :
    let g := EtMap (D.obj k) (D.obj n) (D.map φ)
    (∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
      (f : (Incl D k).obj U ⟶ (Incl D n).obj W) (_ : f.hom.right = φ)
      (q : ((sectionPairFunctor (SpaceMap (D.map φ))
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
      (_ : f.hom.left = q.1),
      let p := (sectionPairsToEtaleInverseImage
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
      ∀ x : (SimplicialSpaceEtaleSite.structureSheaf D).obj.obj (op ((Incl D n).obj W)),
        cotangentPulledBackRingSections g.geometric g.structureMap p
          ((simplicialDegreeStructureSheafIso (X := D) n).inv.app (op W) x) =
          (simplicialDegreeStructureSheafIso (X := D) k).inv.app (op U)
            ((SimplicialSpaceEtaleSite.structureSheaf D).obj.map f.op x)) := by
  intro g W U f hf q hq p x
  have hdeg : Presheaf.IsSheaf (etaleTopology (Level (D.obj n)))
      (structurePresheaf (Level (D.obj n))) :=
    EtaleDiffLF.structurePresheaf_isSheaf_commRing (ofAlgSpace (D.obj n))
      (algebraicSpace_isDeligneMumford _)
  haveI : IsIso (toSheafify (etaleTopology (Level (D.obj n)))
      (structurePresheaf (Level (D.obj n)))) :=
    isIso_toSheafify _ hdeg
  obtain ⟨s, hs⟩ : ∃ s : globalFunctions W.V.obj,
      (toSheafify (etaleTopology (Level (D.obj n)))
        (structurePresheaf (Level (D.obj n)))).app (op W) s =
        (simplicialDegreeStructureSheafIso (X := D) n).inv.app (op W) x :=
    ⟨inv ((toSheafify (etaleTopology (Level (D.obj n)))
        (structurePresheaf (Level (D.obj n)))).app (op W))
        ((simplicialDegreeStructureSheafIso (X := D) n).inv.app (op W) x),
      ConcreteCategory.congr_hom (IsIso.inv_hom_id ((toSheafify (etaleTopology (Level (D.obj n)))
        (structurePresheaf (Level (D.obj n)))).app (op W)))
        ((simplicialDegreeStructureSheafIso (X := D) n).inv.app (op W) x)⟩
  have hx : x = (toSheafify (SimplicialSpaceEtaleSite.topology D)
        (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
          commRingUniverseLift.{0, u + 1})).app
        (op ((Incl D n).obj W)) (ULift.up s) := by
    have h1 : (simplicialDegreeStructureSheafIso (X := D) n).inv.app (op W) x =
        (simplicialDegreeStructureSheafIso (X := D) n).inv.app (op W)
          ((toSheafify (SimplicialSpaceEtaleSite.topology D)
            (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
              commRingUniverseLift.{0, u + 1})).app
            (op ((Incl D n).obj W)) (ULift.up s)) := by
      rw [simplicialDegreeStructureSheafIso_inv_toSheafify, ← hs]
    have h2 := congrArg ((simplicialDegreeStructureSheafIso (X := D) n).hom.app (op W)) h1
    rw [Iso.inv_hom_id_app_apply, Iso.inv_hom_id_app_apply] at h2
    exact h2
  have he := (sectionPairRingEvaluation (X := ofAlgSpace (D.obj n))
    (X' := ofAlgSpace (D.obj k)) (SpaceMap (D.map φ))
    (algebraicSpace_isDeligneMumford (D.obj n))
    (algebraicSpace_isDeligneMumford (D.obj k))).2 W U q s
  have hright : (simplicialDegreeStructureSheafIso (X := D) k).inv.app (op U)
        ((SimplicialSpaceEtaleSite.structureSheaf D).obj.map f.op
          ((toSheafify (SimplicialSpaceEtaleSite.topology D)
            (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
              commRingUniverseLift.{0, u + 1})).app
            (op ((Incl D n).obj W)) (ULift.up s))) =
      (toSheafify (etaleTopology (Level (D.obj k)))
        (structurePresheaf (Level (D.obj k)))).app (op U)
        (globalFunctionsMap f.hom.left.hom s) := by
    have hval := simplicialDegreeStructureSheafIso_inv_toSheafify D k U
      (globalFunctionsMap f.hom.left.hom s)
    have hres := congrArg ((simplicialDegreeStructureSheafIso (X := D) k).inv.app (op U))
      ((toSheafify (SimplicialSpaceEtaleSite.topology D)
        (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
          commRingUniverseLift.{0, u + 1})).naturality_apply f.op (ULift.up s))
    exact hres.symm.trans hval
  rw [hx, simplicialDegreeStructureSheafIso_inv_toSheafify]
  refine he.trans ?_
  rw [hright]
  exact congrArg (fun l => (toSheafify (etaleTopology (Level (D.obj k)))
    (structurePresheaf (Level (D.obj k)))).app (op U) (globalFunctionsMap l.hom s)) hq.symm

end HodgeAtoms.Stack
