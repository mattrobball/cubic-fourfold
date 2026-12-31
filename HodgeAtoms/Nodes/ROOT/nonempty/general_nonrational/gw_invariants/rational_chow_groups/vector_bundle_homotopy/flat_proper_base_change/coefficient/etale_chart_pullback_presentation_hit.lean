module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».chow.stack_points.api
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.space_rep_presentation_hit_of_iso
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Every point of the scheme chart over the given field representative is hit by
any étale presentation of the chosen representing space. -/
@[blueprint "etale_chart_pullback_presentation_hit"]
theorem etaleChart_pullback_presentation_hit {𝒱 : StackInGroupoids.{u}}
    {U : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) 𝒱)
    (a₀ : StackFieldPoint 𝒱.toSchPseudofunctor)
    (R : SpaceRep a (pointTrans 𝒱.toSchPseudofunctor a₀.S a₀.x))
    (πet : EtalePresentation R.space) (u : U)
    (hu : StackPoints.ofScheme a u = StackPoints.mk a₀) :
    ∃ p : πet.U, yoneda.preimage (πet.a ≫ R.toSource) p = u := by
  obtain ⟨K, hK, ⟨e⟩⟩ := a₀.isSpecOfField
  letI : Field K := hK.toField
  let y : a₀.S := e.inv (IsLocalRing.closedPoint K)
  let q : StackInGroupoids.Hom (schemeStack a₀.S) 𝒱 :=
    pointTrans 𝒱.toSchPseudofunctor a₀.S a₀.x
  have hy : StackPoints.ofScheme q y = StackPoints.mk a₀ := by
    refine Quot.sound ⟨Spec (a₀.S.residueField y),
      ⟨a₀.S.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      a₀.S.fromSpecResidueField y, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (𝒱.toSchPseudofunctor.mapId
      ⟨op (Spec (a₀.S.residueField y))⟩)).app _ ≪≫
      (𝒱.toSchPseudofunctor.map (a₀.S.fromSpecResidueField y).op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso (𝒱.toSchPseudofunctor.mapId ⟨op a₀.S⟩)).app a₀.x)
  obtain ⟨L, hL, i, j, hi, _, hcomp⟩ :=
    pointedEtaleChartRefinementCommonFieldPoint a q u y (hu.trans hy.symm)
  obtain ⟨F, hF, ⟨eL⟩⟩ := hL
  letI : Field F := hF.toField
  let l : L := eL.inv (IsLocalRing.closedPoint F)
  obtain ⟨w, hw, _⟩ := spaceRep_presentation_hit_of_iso R πet i j hcomp l
  exact ⟨w, hw.trans (hi l)⟩

end HodgeAtoms.Stack
