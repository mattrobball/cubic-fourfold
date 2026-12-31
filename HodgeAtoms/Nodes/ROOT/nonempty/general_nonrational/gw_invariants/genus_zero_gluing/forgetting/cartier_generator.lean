module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- On a pair of scheme charts, the relative differential carries the pulled
differential of a function to the differential of its scheme pullback. -/
theorem forgettingCartier_chart_generator {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (g : StackInGroupoids.Hom Y' Y)
    (d : (dmModulePullback g hY hY').obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ⟶
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1)
    (hd : DmRelativeDifferentialOnSections hX hY hX' hY' p p' g d)
    (Q : SchemeChartEtaleObjectData Y'.toSchPseudofunctor)
    (W : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (a : ((sectionPairFunctor g hY hY').obj W.object).obj.obj (op Q.object))
    (b : Γ(W.U, ⊤)) :
    let Ω := sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap
    let Ω' := sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap
    d.val.app (op Q.object)
      (dmEvaluateDirectImage g hY hY' _ (dmSectionPairPoint g hY hY' a)
        (((dmModulePullbackAdj g hY hY').unit.app Ω.1).val.app (op W.object)
          (Ω.2.d (dmChartFunction W b)))) =
      Ω'.2.d (dmChartFunction Q ((relativeChartMap g hY' hY Q W a).appTop b)) := by
  intro Ω Ω'
  let φ := inducedEtaleRingedToposMorphism g hY hY'
  let z := dmSectionPairPoint g hY hY' a
  let u := (dmModulePullbackAdj g hY hY').unit.app Ω.1
  let m := Ω.2.d (dmChartFunction W b)
  let L := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) ⋙
    sheafCompose (etaleTopology Y'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
  have he := (dmRelativeDifferentialOnSections_iff _ _ _ _ _ _ _ _).mp hd
    W.object Q.object z (dmChartFunction W b)
  have hr := (ringedInverseImage_sections_locally_pulledBack φ.geometric
    (structureSheafCommRing Y.toSchPseudofunctor)).2 φ.structureMap z (dmChartFunction W b)
  have hf := hr.trans (dmStructureMap_chartFunction g hY hY' Q W a b)
  refine Eq.trans ?_ (he.trans (congrArg (fun x => Ω'.2.d x) hf))
  rw [dmEvaluateDirectImage_eq, Adjunction.homEquiv_unit]
  refine (evaluateDirectImageSection_map φ.geometric (L.map d) z
    (u.val.app (op W.object) m)).symm.trans ?_
  exact congrArg (fun x => evaluateDirectImageSection (F := L.obj Ω'.1) φ.geometric z x)
    (Sheaf.moduleDirectImage_map_app φ d (op W.object) (u.val.app (op W.object) m)).symm

end HodgeAtoms.Stack
