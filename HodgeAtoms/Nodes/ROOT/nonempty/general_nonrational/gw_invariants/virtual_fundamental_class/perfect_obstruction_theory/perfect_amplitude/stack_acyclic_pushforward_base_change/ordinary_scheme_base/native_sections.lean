module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_case
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.scheme_native_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.chart_pullback_equiv

public section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

/-- If the étale pullback of a module `N` to a scheme chart `u : Z → X` comes from a finite locally
free module `E` on `Z`, then the sections of `E` over each open of `Z` are the sections of `N` over
the corresponding étale chart of `X`, compatibly with scalars and restriction. -/
theorem exists_nativeSections
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {Z : Scheme.{0}} (u : StackInGroupoids.Hom (schemeStack Z) X)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    (N : ModEt[X]) (E : Z.Modules) (hE : Scheme.Modules.isFiniteLocallyFree Z E)
    (e : (Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} Z).1 (RingEt[schemeStack Z])
          (etaleZariskiRingedToposMorphism Z)).obj ((nativeZariskiModuleLift Z).obj E) ≅
        (Sheaf.modulePullback (RingEt[X]) (RingEt[schemeStack Z])
          (inducedEtaleRingedToposMorphism u hX (schemeStack_isDeligneMumford Z))).obj N) :
    ∃ σ : ∀ O : Z.Opens,
        Γ(E, O) ≃+
          N.val.obj (op ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).obj O)),
      (∀ (O : Z.Opens) (r : Γ(Z, O)) (x : Γ(E, O)),
        σ O (r • x) =
          chartRingSection X ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).obj O)
            ((representedGlobalSectionsEvaluation O.toScheme).symm
              (Z.restrictFunctorΓ.inv.app (op O) r)) • σ O x) ∧
      (∀ {O' O : Z.Opens} (h : O' ≤ O) (x : Γ(E, O)),
        σ O' (E.val.map (homOfLE h).op x) =
          N.val.map ((zariskiRestrictionSiteFunctor X.toSchPseudofunctor Z u hu).map
            (homOfLE h)).op (σ O x)) := by
  obtain ⟨τ, hτs, hτr⟩ := exists_schemeNativeSections E hE _ e
  obtain ⟨β, hβs, hβr⟩ := exists_chartPullbackEquiv hX (schemeStack_isDeligneMumford Z) u hu N
    ((schemeEtaleComparisonFunctor Z).obj (Scheme.Etale.mk (𝟙 Z))).object.v
    ((schemeEtaleComparisonFunctor Z).obj (Scheme.Etale.mk (𝟙 Z))).object.isEtale
    (schemeEtaleComparisonFunctor_id_obj_v Z)
  refine ⟨fun O => (τ O).trans (β O).symm, ?_, ?_⟩
  · intro O r x
    apply (β O).injective
    refine ((β O).apply_symm_apply _).trans ?_
    refine (hτs O r x).trans ?_
    refine Eq.trans ?_ (hβs O _ _).symm
    exact congrArg _ ((β O).apply_symm_apply _).symm
  · intro O' O h x
    apply (β O').injective
    refine ((β O').apply_symm_apply _).trans ?_
    refine (hτr h x).trans ?_
    refine Eq.trans ?_ (hβr (homOfLE h) _).symm
    exact congrArg _ ((β O).apply_symm_apply _).symm

end HodgeAtoms.Stack
