module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_chow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.pot_target_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.canonical_transfer

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms

open HodgeAtoms.Stack

/-- An isomorphism `e : Y ≅ Y'` over `Spec ℂ` carries the Behrend–Fantechi virtual class of
`M_{0,n}(Y, β)` to that of `M_{0,n}(Y', e_* β)` under target postcomposition. -/
@[blueprint "stable_map_virtual_class_target_iso"]
theorem stableMapVirtualClass_targetIso
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let eO : Y.over ⟶ Y'.over := Over.homMk e.hom he
    let β' : IntegralSingularHomology 2 (ComplexPoint Y'.over) :=
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map eO) β
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y' n β'
    let pow : schemePower Y.over n ⟶ schemePower Y'.over n :=
      schemePowerLift Y'.over n (fun i =>
        (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i) :
            schemePower Y.over n ⟶ Y.over) ≫ eO)
    ∃ c : StackOver.Hom M M',
      (∀ S : Scheme.{0}, (c.left.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
      (∀ (S : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op S⟩),
        ((evaluationProductMorphism Y' n β').left.app ⟨op S⟩).toFunctor.obj
            ((c.left.app ⟨op S⟩).toFunctor.obj x) =
          ((schemeStackMap pow.left).app ⟨op S⟩).toFunctor.obj
            (((evaluationProductMorphism Y n β).left.app ⟨op S⟩).toFunctor.obj x)) ∧
      ∀ (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
        (hc : IsProperMorphismDMStacks hM hM' c) (k : ℤ),
        chowProperPushforward ℂ k hM hM' c hc (virtualFundamentalClass Y n β k) =
          virtualFundamentalClass Y' n β' k := by
  intro eO β' M M' pow
  refine ⟨stableMapPostcompMorphism Y Y' e he n β,
    stableMapPostcompMorphism_isEquivalence Y Y' e he n β,
    stableMapPostcompMorphism_eval_obj Y Y' e he n β, ?_⟩
  obtain ⟨hg, flat, pure, hchow⟩ := stableMapPostcomp_chow Y Y' e he n β
  obtain ⟨B, C, p, q, H, H', D, D', hb, hcPot⟩ :=
    stableMapRelativePOT_targetIso Y Y' e he n β hg
  intro hM hM' hc k
  rw [hchow hM hM' hc k (virtualFundamentalClass Y n β k)]
  exact virtualFundamentalClass_equiv_of_compatible Y Y' n β β' hM hM'
    (stableMapPostcompMorphismInv Y Y' e he n β) hg flat pure p q H H' D D' hb hcPot k

end HodgeAtoms
