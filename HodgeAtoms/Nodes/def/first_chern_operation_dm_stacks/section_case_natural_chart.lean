module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.section_pullback_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.identity_section_pairs

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv

import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_natural_family

public section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
/-- The comparison on every open of an étale chart can be chosen naturally in
the module, so it identifies section arrows as well as the underlying modules. -/
theorem exists_natural_chartPullbackEquiv
    {X : StackInGroupoids.{v}} (hX : IsDeligneMumford X)
    {Z : Scheme.{v}} (hZ : IsDeligneMumford (schemeStack Z))
    (u : StackInGroupoids.Hom (schemeStack Z) X)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    (a : StackInGroupoids.Hom (schemeStack Z) (schemeStack Z))
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hid : a = Pseudofunctor.StrongTrans.id (schemeStack Z).toSchPseudofunctor) :
    ∃ β : ∀ (N : SheafOfModules.{v + 1} (Oet[X])) (O : Z.Opens),
        N.val.obj (op ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).obj O)) ≃+ ((Sheaf.modulePullback.{v + 1} (RingEt[X]) (RingEt[schemeStack Z])
      (inducedEtaleRingedToposMorphism u hX hZ)).obj N).val.obj (op ((zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z a ha).obj O)),
      (∀ (N : SheafOfModules.{v + 1} (Oet[X])) (O : Z.Opens)
          (g : globalFunctions (AlgSpace.ofScheme.obj ((Z.restrictFunctor ⋙ Over.forget Z).obj O)).obj)
          (y : N.val.obj (op ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).obj O))),
        β N O (chartRingSection X ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).obj O) g • y) =
          chartRingSection (schemeStack Z) ((zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z a ha).obj O) g • β N O y) ∧
      (∀ (N : SheafOfModules.{v + 1} (Oet[X])) {O' O : Z.Opens} (i : O' ⟶ O)
          (y : N.val.obj (op ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).obj O))),
        β N O' (N.val.map ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).map i).op y) = ((Sheaf.modulePullback.{v + 1} (RingEt[X]) (RingEt[schemeStack Z])
      (inducedEtaleRingedToposMorphism u hX hZ)).obj N).val.map ((zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z a ha).map i).op (β N O y)) ∧
      (∀ {M N : SheafOfModules.{v + 1} (Oet[X])} (f : M ⟶ N) (O : Z.Opens)
          (y : M.val.obj (op ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).obj O))),
        β N O (f.val.app (op ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).obj O)) y) = ((Sheaf.modulePullback.{v + 1} (RingEt[X]) (RingEt[schemeStack Z])
      (inducedEtaleRingedToposMorphism u hX hZ)).map f).val.app (op ((zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z a ha).obj O)) (β M O y)) := by

  refine (exists_zariskiRestriction_sectionPairs hX hZ u hu a ha hid).elim fun t h => ?_
  have ht : ∀ O, IsIso (t O).1 := fun O => by
    rw [h.1]
    exact IsIso.id _
  refine (exists_natural_etaleSectionPullbackEquiv_family hX hZ u hu (zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu) (zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z a ha) t ht h.2.2).elim fun β he => ?_
  refine ⟨β, ?_, he.2⟩
  intro N O g y
  exact (he.1 N O g y).trans (congrArg
    (fun k => chartRingSection (schemeStack Z) ((zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z a ha).obj O) k • β N O y) (h.2.1 O g))

end HodgeAtoms.Stack
