module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionSetExchange
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionSetExchange

public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
universe u
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- The degreewise direct-image comparison is given on sections by the pullback-square map. -/
theorem degreeRestriction_setDirectIso_apply
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y) (n : SemiSimplexCategoryᵒᵖ)
    (H : Sheaf (SimplicialSpaceEtaleSite.topology X) (Type (u + 1)))
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    letI : (SimplicialSpaceEtaleSite.degreeInclusion X n).IsContinuous
      (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology X) :=
        ⟨fun Q => (isSheaf_iff_isSheaf_of_type _ _).1
          (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf X n Q)⟩
    letI : (SimplicialSpaceEtaleSite.degreeInclusion Y n).IsContinuous
      (etaleTopology (ofAlgSpace (Y.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology Y) :=
        ⟨fun Q => (isSheaf_iff_isSheaf_of_type _ _).1
          (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf Y n Q)⟩
    let F := SimplicialSpaceEtaleSite.degreeInclusion X n
    let FY := SimplicialSpaceEtaleSite.degreeInclusion Y n
    let J := SimplicialSpaceEtaleSite.topology X
    let K := etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor
    let g := (Ringed a).geometric
    let resX := F.sheafPushforwardContinuous (Type (u + 1)) K J
    ∀ x : (g.R.obj H).obj.obj (op (FY.obj V)),
      ((degreeRestriction_setDirectIso a n).hom.app H).hom.app (op V) x =
        (inducedEtaleR_equiv_degreePullback a n (resX.obj H) V).symm
          (H.obj.map ((degreePullbackSquareIso a n).inv.app V).op x) := by
  dsimp only
  intro x
  letI : (SimplicialSpaceEtaleSite.degreeInclusion X n).IsContinuous
      (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology X) :=
    ⟨fun Q => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf X n Q)⟩
  let Hn : Sheaf (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor) (Type (u + 1)) :=
    ((SimplicialSpaceEtaleSite.degreeInclusion X n).sheafPushforwardContinuous
      (Type (u + 1)) (etaleTopology (ofAlgSpace (X.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology X)).obj H
  change (inducedEtaleR_iso_degreePullback_app a n Hn).inv.app (op V)
    (H.obj.map ((degreePullbackSquareIso a n).inv.app V).op x) = _
  exact inducedEtaleR_iso_degreePullback_inv_apply a n Hn V _
end HodgeAtoms.Stack
