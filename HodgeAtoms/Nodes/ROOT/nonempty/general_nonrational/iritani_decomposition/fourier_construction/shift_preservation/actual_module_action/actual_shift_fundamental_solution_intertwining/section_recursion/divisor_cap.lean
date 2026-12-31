module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_cap_chow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_cap_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_chern_fundamental
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_class_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_class_line
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "ch[" Y "]" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over Y))))

local notation "st(" X ")" =>
  (⟨schemeStack (Comma.left X), schemeStackMap (Comma.hom X)⟩ : StackOver (Spec (CommRingCat.of ℂ)))
/-- The rational homology class of a rational Chow class of the stack of a projective scheme. -/
local notation "cl(" P "," k "," z ")" => projectiveCycleClass P (k : ℤ)
  (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ (Comma.left P) (k : ℤ)).toIntLinearMap z)
local notation "part(" X "," k "," x ")" => DirectSum.component ℚ ℕ
  (fun r => ↥((TopCat.of (ComplexPoint X)).singularCohomology
    (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) k x

/-- Let `u` be the class of a smooth divisor `D` of `Q` and `r : P ⟶ Q` a morphism of smooth projective
schemes. The pairing of the cycle class of a Chow class `z` of `P` with the product of `r^* u` and `w` is the
pairing of `w` with the cycle class of the intersection of `z` with `D`. -/
@[blueprint "HodgeAtoms.projectiveCycleClass_refinedGysin_divisor"]
theorem projectiveCycleClass_refinedGysin_divisor (Q D : SmoothProjectiveComplexVariety)
    (i : D.over ⟶ Q.over) [IsClosedImmersion i.left]
    (dim : TopologicalSpace.dim Q.over.left = TopologicalSpace.dim D.over.left + 1)
    (u : (TopCat.of (ComplexPoint Q.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (hu : ∀ y : OrdinaryCohomologyRing (ComplexPoint Q.over) ℂ,
      complexDescendantCorrelator Q 3 (fun _ => 0) 0 ![ch[Q] (DirectSum.of _ 2 u), y, 1] =
        complexDescendantCorrelator D 3 (fun _ => 0) 0
          ![ordinaryCohomologyPullback ℂ (complexAnalytification.map i).hom y, 1, 1])
    (P : Over S) [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left]
    [IsProjective P.hom] [LocallyOfFiniteType (P.left ↘ S)] [Smooth P.hom] (r : P ⟶ Q.over)
    (hD : IsSeparatedDMFiniteType st(D.over)) (hQ : IsSeparatedDMFiniteType st(Q.over))
    (hP : IsSeparatedDMFiniteType st(P))
    (iS : StackOver.Hom st(D.over) st(Q.over)) (hiS : iS.left = schemeStackMap i.left)
    (rS : StackOver.Hom st(P) st(Q.over)) (hrS : rS.left = schemeStackMap r.left)
    (hreg : IsStackRegularClosedImmersionOfCodimension 1 iS.left)
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct rS iS))
    (hp : IsProperMorphismDMStacks hW hP (StackOver.twoFibreProductFst rS iS))
    (d : ℕ) (hd : ((d + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (d : ℤ))
    (z : rationalChowGroup (StackOver.X st(P)) ((d + 1 : ℕ) : ℤ))
    (w : OrdinaryCohomologyRing (ComplexPoint P) ℚ) :
    mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint P)) (2 * (d + 1))
        part(P, (2 * (d + 1)), ((show OrdinaryCohomologyRing (ComplexPoint P) ℚ from
          ordinaryCohomologyPullback ℚ (complexAnalytification.map r).hom (DirectSum.of _ 2 u)) * w)) cl(P, (d + 1 : ℕ), z) =
      mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint P)) (2 * d) part(P, (2 * d), w)
        cl(P, d, (chowProperPushforward ℂ (d : ℤ) hW hP (StackOver.twoFibreProductFst rS iS) hp
          (rationalChowReindex hd (refinedGysin hD hQ hP iS rS 1 hreg ((d + 1 : ℕ) : ℤ) z)))) := by
  obtain ⟨k, hk⟩ : ∃ k, k = TopologicalSpace.dim D.over.left := ⟨_, rfl⟩
  have sD : SmoothOfRelativeDimension k D.over.hom := by
    rw [hk]
    exact (inferInstance : SmoothOfRelativeDimension (TopologicalSpace.dim D.over.left) D.over.hom)
  have sQ : SmoothOfRelativeDimension (k + 1) Q.over.hom := by
    rw [hk, ← dim]
    exact (inferInstance : SmoothOfRelativeDimension (TopologicalSpace.dim Q.over.left) Q.over.hom)
  obtain ⟨e, sP⟩ := Smooth.exists_smoothOfRelativeDimension P.hom
  have := ComplexPoint.secondCountableTopology P
  have := ComplexPoint.secondCountableTopology Q.over
  have hpI := isProperMorphismDMStacks_of_isClosedImmersion hD hQ iS
    ((isStackRegularClosedImmersionOfCodimension_iff 1 _).mp hreg).1
  have : IsLocallyNoetherian Q.over.left := LocallyOfFiniteType.isLocallyNoetherian Q.over.hom
  have : IsLocallyNoetherian D.over.left := LocallyOfFiniteType.isLocallyNoetherian D.over.hom
  obtain ⟨L, B, hB, ⟨eB⟩, h⟩ := Stack.exists_line_firstChern_fundamental_eq_push Q.over D.over k i
  change StackFiniteLocallyFreeModule (schemeOverStack Q.over).X at B
  have iB : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (schemeOverStack Q.over).X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale B) :=
    etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank hQ.1 B 1 hB)
  have hf := h hQ hD iB iS hiS hpI
  have hu' : u = (integralCoefficientMap (TopCat.of (ComplexPoint Q.over)) 2).hom
      ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Q.over)) 2).hom.hom
        (algebraicLineBundleFirstChernClass Q.over (k + 1) L)) := by
    refine rational_divisorClass_eq Q D i k u _ hu fun x => ?_
    refine (mixedKroneckerPairing_cup_rationalCapTwo _ k _ x _).trans ?_
    exact congrArg _ (rationalCapTwo_firstChern_eq_push Q.over D.over k i hQ hD B hB L eB iS hiS hpI hf)
  subst hu'
  refine (mixedKroneckerPairing_pullback_firstChern Q.over P (k + 1) e d r L w _).trans ?_
  exact congrArg _ (projectiveCycleClass_push_refinedGysin Q.over D.over P k e r hQ hD hP L B hB eB iB iS hreg hpI
    hf rS hrS hW hp d hd z).symm

end HodgeAtoms
