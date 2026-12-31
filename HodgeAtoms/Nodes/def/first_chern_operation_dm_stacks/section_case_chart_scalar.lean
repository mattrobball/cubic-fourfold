module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- On a chart, changing the coefficient sheaf after Zariski restriction
gives the same scalar as sheafifying the corresponding global function. -/
theorem zariskiRestrictionRingHom_to_chartRingSection
    {X : StackInGroupoids.{u}} (W : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack W) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (U : W.Opens) (r : Γ(W, U)) :
    let V := (zariskiRestrictionSiteFunctor X.toSchPseudofunctor W p hp).obj U
    (structureSheafComparison X).inv.hom.app (op V)
        (zariskiRestrictionRingHom X.toSchPseudofunctor W p hp (op U) r) =
      chartRingSection X V ((representedGlobalSectionsEvaluation U.toScheme).symm
        (W.restrictFunctorΓ.inv.app (op U) r)) := by
  intro V
  let a := (representedGlobalSectionsEvaluation U.toScheme).symm
    (W.restrictFunctorΓ.inv.app (op U) r)
  let e := structureSheafComparison_gen X.toSchPseudofunctor
  have he := (zariskiRestrictionRingHom_apply X.toSchPseudofunctor W p hp (op U) r).trans
    (structureSheafComparison_gen_toSheafify X.toSchPseudofunctor V a).symm
  rw [structureSheafComparison_eq_gen]
  refine (congrArg (fun z => e.inv.hom.app (op V) z) he).trans ?_
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun f => f.hom) e.hom_inv_id) (op V))
    ((toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)).app (op V) a)
  exact h.trans (chartRingSection_eq X V a).symm

end HodgeAtoms.Stack
