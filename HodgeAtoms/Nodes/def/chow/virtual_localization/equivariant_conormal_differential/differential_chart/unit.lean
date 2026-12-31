module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
universe u
namespace HodgeAtoms

unseal dmModulePullback in
set_option backward.isDefEq.respectTransparency false in
/-- On a section pair, evaluation of the adjunction unit agrees with the
section pullback used in the affine universal property. -/
theorem dmEvaluateDirectImage_unit_sectionPair {F X : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (D : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (a : ((sectionPairFunctor i hX hF).obj W).obj.obj (op V)) (m : D.val.obj (op W)) :
    dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF a)
        (((dmModulePullbackAdj i hX hF).unit.app D).val.app (op W) m) =
      etaleSectionPullbackPub i hX hF D W V a m := by
  obtain ⟨ι, hι, hi⟩ := exists_dmSectionPairPoint_iso i hX hF
  have hval : ∀ (P : SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)))
      (η : D ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism i hX hF)).obj P),
      dmEvaluateDirectImage i hX hF P (dmSectionPairPoint i hX hF a)
        (η.val.app (op W) m) = etaleEvalPub i hX hF η W V a m := by
    intro P η
    let G := (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology F.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj P
    let x : (sectionPairFunctor i hX hF).obj W ⟶ G := η.val.app (op W) m
    rw [dmEvaluateDirectImage_eq, hi]
    exact (hι W x V a).trans (etaleEvalPub_apply i hX hF η W V a m).symm
  have hAdj : dmModulePullbackAdj i hX hF =
      Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing F.toSchPseudofunctor) (inducedEtaleRingedToposMorphism i hX hF) :=
    eq_of_heq (dmModulePullbackAdj_heq i hX hF)
  let eval := fun adj : dmModulePullback i hX hF ⊣
      Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism i hX hF) =>
    etaleEvalPub i hX hF (adj.unit.app D) W V a m
  exact (hval _ ((dmModulePullbackAdj i hX hF).unit.app D)).trans
    ((congrArg eval hAdj).trans (etaleSectionPullback_apply i hX hF D W V a m).symm)

end HodgeAtoms
