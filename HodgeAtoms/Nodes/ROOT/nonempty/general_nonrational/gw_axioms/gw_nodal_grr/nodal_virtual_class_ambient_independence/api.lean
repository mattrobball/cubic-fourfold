module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsConormalChartCompatible
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsConormalChartCompatible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».chow.refined_gysin.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_chart_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_chart_overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_chart_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_ambient_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_equiv_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_cone_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_descent

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Ground" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- The equivalence of nodal substacks identifies the refined Gysin maps
of any two smoothing ambients in every degree. -/
theorem gwSmoothingAmbient_refinedGysin_independent
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    (hC : IsSeparatedDMFiniteType C) (hM : IsSeparatedDMFiniteType M)
    (ambient other : GWSmoothingAmbient π)
    (hZ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct ambient.toTotal ambient.inc)) :
    let Z := StackOver.twoFibreProduct ambient.toTotal ambient.inc
    let ι := StackOver.twoFibreProductFst ambient.toTotal ambient.inc
    let Z' := StackOver.twoFibreProduct other.toTotal other.inc
    let ι' := StackOver.twoFibreProductFst other.toTotal other.inc
    ∃ (hZ' : IsSeparatedDMFiniteType Z') (e : StackOver.Hom Z Z')
      (he : IsProperMorphismDMStacks hZ hZ' e),
      (∀ S : Scheme.{0}, (e.left.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.X.toSchPseudofunctor) (G := C.X.toSchPseudofunctor))
        (e.left.vcomp ι'.left) ι.left) ∧
      ∀ m a, chowProperPushforward ℂ (m - 2) hZ hZ' e he
          (refinedGysin ambient.nodesDM ambient.totalDM hC ambient.inc ambient.toTotal
            2 ambient.regular m a) =
        refinedGysin other.nodesDM other.totalDM hC other.inc other.toTotal
          2 other.regular m a := by
  intro Z ι Z' ι'
  have hZ' := twoFibreProduct_dmFiniteType other.nodesDM other.totalDM hC other.inc other.toTotal
  obtain ⟨e,he,⟨hι⟩⟩ := gwSmoothingAmbient_nodalSubstack_equiv ambient other
  have heq := (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).2 he
  have hep := (equiv_isProper_flat_pureDimensionZero hZ hZ' e heq).1
  refine ⟨hZ',e,hep,he,⟨hι⟩,?_⟩
  have sq : IsTwoCartesian e.left ι.left ι'.left (𝟙 C.toOver : StackOver.Hom C C).left := by
    let iso := hι ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) ι.left).symm
    refine isTwoCartesian_of_isFiberwiseEquiv heq
      (StackInGroupoids.Hom.isFiberwiseEquiv_id C.X) iso.hom.as ?_
    intro U
    simpa only [Pseudofunctor.StrongTrans.isoApp_hom] using
      (Pseudofunctor.StrongTrans.isoApp iso U).isIso_hom
  obtain ⟨G,hG⟩ := refinedGysin_eq_gysin ambient.nodesDM ambient.totalDM hC
    ambient.inc ambient.toTotal 2 ambient.regular
  obtain ⟨G',hG'⟩ := refinedGysin_eq_gysin other.nodesDM other.totalDM hC
    other.inc other.toTotal 2 other.regular
  obtain ⟨m,c,hm,hproj,hc,hz,transfer⟩ := exists_coneComparison_virtualPullback hC
    G.toNormalConeEmbeddingInBundle G'.toNormalConeEmbeddingInBundle e heq sq
  obtain ⟨χ⟩ := G.embedOverCentre
  obtain ⟨χ'⟩ := G'.embedOverCentre
  obtain ⟨η,hη⟩ := exists_coneProjection_comparison G.embed.left G.bundle.proj
    G'.embed.left G'.bundle.proj G.deformation.zeroProjection.left G'.deformation.zeroProjection.left
    e.left c.left χ χ' hz
  obtain ⟨T,t,ht,st,U,i,hi,j,s,_⟩ := G.chartConormalCompatibility.1
  obtain ⟨T',t',ht',st',U',i',hi',j',s',_⟩ := G'.chartConormalCompatibility.1
  have cov := coversTop_affineNodalComparisonChart hM ambient other e heq hι
    t ht st i j s t' ht' st' i' j' s'
  let u := fun A : AffineNodalComparisonChart ambient other e T t U i j T' t' U' i' j' =>
    schemePointObject A.j
  obtain ⟨b,hb,hbc⟩ := exists_bundleSquare_of_coneCharts G.bundle G'.bundle e heq
    c.left (isFiberwiseEquiv_of_isTwoCartesian_bottom hz heq) G.embed.left G'.embed.left
    η hη u cov (AffineNodalComparisonChart.exists_common_refinement hC.1)
    (exists_nodalChartTest ambient other e hC G G' sq m c hm hproj hc η hη
      t ht i j s t' ht' i' j' s')
  intro k x
  rw [hG, hG']
  exact transfer b hb hbc hep k x

end HodgeAtoms.Stack
