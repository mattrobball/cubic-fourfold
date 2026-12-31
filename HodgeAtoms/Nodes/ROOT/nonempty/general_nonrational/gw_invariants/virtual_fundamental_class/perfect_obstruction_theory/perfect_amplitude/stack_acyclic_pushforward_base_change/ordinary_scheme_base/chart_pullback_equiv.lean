module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.section_pullback_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.identity_section_pairs

public section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

set_option backward.isDefEq.respectTransparency false in
/-- For `u : Z → X` étale, the sections of a module `N` over the étale chart of `X` on an open of
`Z` are the sections of the pullback of `N` over the identity chart of `Z` on that open,
compatibly with scalars and restriction. -/
theorem exists_chartPullbackEquiv
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {Z : Scheme.{0}} (hZ : IsDeligneMumford (schemeStack Z))
    (u : StackInGroupoids.Hom (schemeStack Z) X)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u) (N : ModEt[X])
    (a : StackInGroupoids.Hom (schemeStack Z) (schemeStack Z))
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hid : a = Pseudofunctor.StrongTrans.id (schemeStack Z).toSchPseudofunctor) :
    ∃ β : ∀ O : Z.Opens,
        N.val.obj (op ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).obj O)) ≃+
          ((Sheaf.modulePullback (RingEt[X]) (RingEt[schemeStack Z])
            (inducedEtaleRingedToposMorphism u hX hZ)).obj N).val.obj
              (op ((zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z a ha).obj O)),
      (∀ (O : Z.Opens) (g : globalFunctions (AlgSpace.ofScheme.obj
            ((Z.restrictFunctor ⋙ Over.forget Z).obj O)).obj)
          (y : N.val.obj (op ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).obj O))),
        β O (chartRingSection X
              ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).obj O) g • y) =
          chartRingSection (schemeStack Z)
              ((zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z a ha).obj O) g •
            β O y) ∧
      (∀ {O' O : Z.Opens} (i : O' ⟶ O)
          (y : N.val.obj (op ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).obj O))),
        β O' (N.val.map
              ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).map i).op y) =
          ((Sheaf.modulePullback (RingEt[X]) (RingEt[schemeStack Z])
            (inducedEtaleRingedToposMorphism u hX hZ)).obj N).val.map
              ((zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z a ha).map i).op
              (β O y)) := by
  obtain ⟨t, ht1, hfun, htr⟩ := exists_zariskiRestriction_sectionPairs hX hZ u hu a ha hid
  have ht : ∀ O, IsIso (t O).1 := fun O => by
    rw [ht1]
    exact IsIso.id _
  obtain ⟨β, hβs, hβr⟩ := exists_etaleSectionPullbackEquiv_family hX hZ u hu N
    (zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu)
    (zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z a ha) t ht htr
  refine ⟨β, fun O g y => ?_, hβr⟩
  refine (hβs O g y).trans ?_
  exact congrArg (fun k => chartRingSection (schemeStack Z)
    ((zariskiRestrictionSiteFunctor (schemeStack Z).toSchPseudofunctor Z a ha).obj O) k • β O y)
    (hfun O g)

end HodgeAtoms.Stack
