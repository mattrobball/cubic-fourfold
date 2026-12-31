module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.unit_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws.api
public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Sheaf MonoidalCategory Functor.Monoidal

/-- The canonical monoidal frame evaluates to the pullback of one
along every section pair. -/
theorem bigJFixed_pull_one {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (p : (sectionPairPresheaf g V hX hY).obj (op U)) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let S := structureSheafCommRing Y.toSchPseudofunctor
    let F := inducedEtaleRingedToposMorphism g hX hY
    letI := modulePullbackMonoidal R S F
    (εIso (modulePullback R S F)).hom.val.app (op U) (1 : S.obj.obj (op U)) =
      etaleSectionPullback g hX hY (SheafOfModules.unit (ringCatSheaf R)) V U p
        (1 : R.obj.obj (op V)) := by
  intro R S F
  let := modulePullbackMonoidal R S F
  let e := εIso (modulePullback R S F)
  have he := etaleSectionPullbackPub_eq_pointValue g hX hY (SheafOfModules.unit (ringCatSheaf R))
    V U p (1 : R.obj.obj (op V))
  rw [etaleSectionPullbackPub_eq_etaleSectionPullback] at he
  refine Eq.trans ?_ he.symm
  let z := (sectionPairsToEtaleInverseImage hX hY g V).hom.app (op U) p
  have h := modulePullbackUnit_pointValue F z (1 : R.obj.obj (op V))
  rw [map_one] at h
  refine (congrArg (e.hom.val.app (op U)) h.symm).trans ?_
  exact DFunLike.congr_fun (congrArg (fun f => SheafOfModules.Hom.val f |>.app (op U) |>.hom)
    e.inv_hom_id) _
end HodgeAtoms.Stack
