module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The degree structure-sheaf identification takes a sheafified function to
the same function, universe-lifted, on the total site. -/
theorem simplicialDegreeStructureSheafIso_hom_toSheafify
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (j : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
    (s : globalFunctions W.V.obj) :
    (simplicialDegreeStructureSheafIso (X := D) j).hom.app (op W)
        ((toSheafify (etaleTopology (ofAlgSpace (D.obj j)).toSchPseudofunctor)
          (structurePresheaf (ofAlgSpace (D.obj j)).toSchPseudofunctor)).app (op W) s) =
      (toSheafify (SimplicialSpaceEtaleSite.topology D)
        (SimplicialSpaceEtaleSite.structurePresheaf D ⋙ commRingUniverseLift.{0, u + 1})).app
          (op ((SimplicialSpaceEtaleSite.degreeInclusion D j).obj W)) (ULift.up s) := by
  let J := SimplicialSpaceEtaleSite.topology D
  let K := etaleTopology (ofAlgSpace (D.obj j)).toSchPseudofunctor
  let F := SimplicialSpaceEtaleSite.degreeInclusion D j
  have hdeg : Presheaf.IsSheaf K (structurePresheaf (ofAlgSpace (D.obj j)).toSchPseudofunctor) :=
    EtaleDiffLF.structurePresheaf_isSheaf_commRing (ofAlgSpace (D.obj j))
      (algebraicSpace_isDeligneMumford _)
  have htot := simplicialSpaceEtaleSite_structurePresheaf_isSheaf D
  let hβ : structurePresheaf (ofAlgSpace (D.obj j)).toSchPseudofunctor ≅
      F.op ⋙ (SimplicialSpaceEtaleSite.structurePresheaf D ⋙ commRingUniverseLift.{0, u + 1}) :=
    NatIso.ofComponents (fun _ => ULift.ringEquiv.symm.toCommRingCatIso) (by
      intro U V f
      ext x
      rfl)
  have heval : (isoSheafify K hdeg).inv.app (op W)
      ((toSheafify K (structurePresheaf (ofAlgSpace (D.obj j)).toSchPseudofunctor)).app (op W) s) = s := by
    rw [← isoSheafify_hom]
    exact Iso.hom_inv_id_app_apply (isoSheafify K hdeg) (op W) s
  change (((isoSheafify K hdeg).symm ≪≫ hβ ≪≫
    Functor.isoWhiskerLeft F.op (isoSheafify J htot)).hom.app (op W))
      ((toSheafify K (structurePresheaf (ofAlgSpace (D.obj j)).toSchPseudofunctor)).app (op W) s) = _
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  rw [heval]
  change (isoSheafify J htot).hom.app (op (F.obj W)) (ULift.up s) = _
  rw [isoSheafify_hom]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse degree structure-sheaf identification removes the universe lift
of a sheafified function. -/
theorem simplicialDegreeStructureSheafIso_inv_toSheafify
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (j : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
    (s : globalFunctions W.V.obj) :
    (simplicialDegreeStructureSheafIso (X := D) j).inv.app (op W)
      ((toSheafify (SimplicialSpaceEtaleSite.topology D)
        (SimplicialSpaceEtaleSite.structurePresheaf D ⋙ commRingUniverseLift.{0, u + 1})).app
          (op ((SimplicialSpaceEtaleSite.degreeInclusion D j).obj W)) (ULift.up s)) =
      (toSheafify (etaleTopology (ofAlgSpace (D.obj j)).toSchPseudofunctor)
        (structurePresheaf (ofAlgSpace (D.obj j)).toSchPseudofunctor)).app (op W) s := by
  have h := simplicialDegreeStructureSheafIso_hom_toSheafify D j W s
  rw [← h]
  exact Iso.hom_inv_id_app_apply _ _ _

end HodgeAtoms.Stack
