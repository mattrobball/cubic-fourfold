module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.rational_cap_two
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_class_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_chern_gysin
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_chow_cap
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.Concepts.smooth_closed_substack_isIso_of_surjective_points.isIso_of_forall
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_two_fibre_product_fst_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_line_pullbacks

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory
open scoped TensorProduct Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- The rational homology class of a rational Chow class of the stack of a projective scheme. -/
local notation "cl(" P "," k "," z ")" => projectiveCycleClass P (k : ℤ)
  (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ (Comma.left P) (k : ℤ)).toIntLinearMap z)

namespace Stack

/-- The fundamental class of a stack is a fundamental class in the sense of the criterion with closed substacks. -/
theorem isFundamentalRationalClass_top (X : StackOver S₀) (hX : IsSeparatedDMFiniteType X) (n : ℤ) :
    IsFundamentalRationalClass X hX n (closedSubstackFundamentalChowClass X hX (ClosedSubstack.top X.X) n) :=
  ⟨ClosedSubstack.top X.X, ClosedSubstack.isIso_inclusionOver_left_of_forall X (ClosedSubstack.top X.X)
    (fun T w => by rw [ClosedSubstack.top_objects_prop]; trivial), (closedSubstackFundamentalCycle_existsUnique X hX _ n).exists.choose_spec, rfl⟩

/-- The stack of a smooth scheme is a smooth algebraic stack of the same dimension. -/
theorem smoothAlgebraicStackOfDimension_schemeOverStack (Q : Over S₀) (n : ℕ)
    [SmoothOfRelativeDimension n Q.hom] : SmoothAlgebraicStackOfDimension (schemeOverStack Q) (n : ℤ) :=
  ⟨(schemeStack_isDeligneMumford Q.left).isAlgebraicStack,
    schemeStack_smoothOver Q.hom (SmoothOfRelativeDimension.smooth n Q.hom),
    smoothSchemeStack_hasDimensionAt Q.hom inferInstance⟩

/-- **The divisor formula in Chow groups.** If the first Chern class of a line bundle `B` on `Q` capped with the
fundamental class of `Q` is the fundamental class of the divisor `D`, then the first Chern class of the pullback of
`B` to `P` capped with a class `z` is the image of the refined intersection of `z` with `D`. -/
theorem firstChern_pullback_eq_push_refinedGysin (Q D P : Over S₀) (k : ℕ)
    [SmoothOfRelativeDimension (k + 1) Q.hom]
    (hQ : IsSeparatedDMFiniteType (schemeOverStack Q)) (hD : IsSeparatedDMFiniteType (schemeOverStack D))
    (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (B : StackFiniteLocallyFreeModule (schemeOverStack Q).X)
    (iB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (schemeOverStack Q).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B))
    (j : StackOver.Hom (schemeOverStack D) (schemeOverStack Q))
    (hj : IsStackRegularClosedImmersionOfCodimension 1 j.left)
    (hp : IsProperMorphismDMStacks hD hQ j)
    (h : rationalChowReindex (by omega : (k : ℤ) + 1 - 1 = (k : ℤ))
        (firstChernChowOperation (schemeOverStack Q) hQ (stackFiniteLocallyFree_toEtale B) ((k : ℤ) + 1)
          (closedSubstackFundamentalChowClass (schemeOverStack Q) hQ (ClosedSubstack.top _) ((k : ℤ) + 1))) =
        chowProperPushforward ℂ (k : ℤ) hD hQ j hp
          (closedSubstackFundamentalChowClass (schemeOverStack D) hD (ClosedSubstack.top _) (k : ℤ)))
    (r : StackOver.Hom (schemeOverStack P) (schemeOverStack Q))
    (iN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (schemeOverStack P).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback r.left B)))
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct r j))
    (hq : IsProperMorphismDMStacks hW hP (StackOver.twoFibreProductFst r j))
    (a c : ℤ) (ha : a - ((1 : ℕ) : ℤ) = c) (ha' : a - 1 = c) (z : rationalChowGroup (schemeOverStack P).X a) :
    rationalChowReindex ha' (firstChernChowOperation (schemeOverStack P) hP
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback r.left B)) a z) =
      chowProperPushforward ℂ c hW hP (StackOver.twoFibreProductFst r j) hq
        (rationalChowReindex ha (refinedGysin hD hQ hP j r 1 hj a z)) := by
  have sQ : SmoothAlgebraicStackOfDimension (schemeOverStack Q) ((k : ℤ) + 1) :=
    smoothAlgebraicStackOfDimension_schemeOverStack Q (k + 1)
  have hqQ := dmStacks_twoFibreProductFst_isProper hQ hQ hD (𝟙 (schemeOverStack Q).toOver) j
    (twoFibreProduct_dmFiniteType hD hQ hQ j (𝟙 (schemeOverStack Q).toOver)) hp
  have hb : (k : ℤ) + 1 - ((1 : ℕ) : ℤ) = (k : ℤ) + 1 - 1 := rfl
  have idQ := eq_push_refinedGysin_of_eq_push_fundamental hD hQ j hj ((k : ℤ) + 1) k (by omega) sQ.2.2 hp hqQ
    (by omega) hb _ h
  have key := firstChern_eq_push_refinedGysin_divisor hQ hD hP sQ j hj (stackFiniteLocallyFree_toEtale B) iB _
    (isFundamentalRationalClass_top _ hQ _) hqQ hb idQ r _ iN
    (stackFiniteLocallyFree_toEtale_pullback_iso r.left hQ.1 hP.1 B) hq a rfl z
  rw [chowProperPushforward_reindex]
  exact (congrArg (rationalChowReindex ha') key).trans (rationalChowReindex_trans _ _ _)

end Stack

/-- **The divisor formula in homology.** Under the hypothesis on the fundamental class of the divisor `D` of `Q`, the
homology class of the refined intersection of `z` with `D` is the first Chern class of the pullback of the line bundle
capped with the homology class of `z`. -/
theorem projectiveCycleClass_push_refinedGysin (Q D P : Over S₀) (k e : ℕ)
    [SmoothOfRelativeDimension (k + 1) Q.hom]
    [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left] [IsProjective P.hom]
    [hPft : LocallyOfFiniteType (P.left ↘ S₀)] [SmoothOfRelativeDimension e P.hom]
    [T2Space (ComplexPoint P)] [SecondCountableTopology (ComplexPoint P)] (r : P ⟶ Q)
    (hQ : IsSeparatedDMFiniteType (schemeOverStack Q)) (hD : IsSeparatedDMFiniteType (schemeOverStack D))
    (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (L : InvertibleSheaf Q.left) (B : StackFiniteLocallyFreeModule (schemeOverStack Q).X)
    (hB : ∀ (x : (schemeOverStack Q).X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (B.pullback x).rank t = 1)
    (eB : (B.pullback ⟨Q.left, ⟨⟨𝟙 Q.left⟩⟩⟩).obj ≅ L.obj)
    (iB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (schemeOverStack Q).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B))
    (j : StackOver.Hom (schemeOverStack D) (schemeOverStack Q))
    (hj : IsStackRegularClosedImmersionOfCodimension 1 j.left)
    (hp : IsProperMorphismDMStacks hD hQ j)
    (h : rationalChowReindex (by omega : (k : ℤ) + 1 - 1 = (k : ℤ))
        (firstChernChowOperation (schemeOverStack Q) hQ (stackFiniteLocallyFree_toEtale B) ((k : ℤ) + 1)
          (closedSubstackFundamentalChowClass (schemeOverStack Q) hQ (ClosedSubstack.top _) ((k : ℤ) + 1))) =
        chowProperPushforward ℂ (k : ℤ) hD hQ j hp
          (closedSubstackFundamentalChowClass (schemeOverStack D) hD (ClosedSubstack.top _) (k : ℤ)))
    (rS : StackOver.Hom (schemeOverStack P) (schemeOverStack Q)) (hrS : rS.left = schemeStackMap r.left)
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct rS j))
    (hq : IsProperMorphismDMStacks hW hP (StackOver.twoFibreProductFst rS j))
    (d : ℕ) (hd : ((d + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (d : ℤ))
    (z : rationalChowGroup (schemeOverStack P).X ((d + 1 : ℕ) : ℤ)) :
    cl(P, d, (chowProperPushforward ℂ (d : ℤ) hW hP (StackOver.twoFibreProductFst rS j) hq
        (rationalChowReindex hd (refinedGysin hD hQ hP j rS 1 hj ((d + 1 : ℕ) : ℤ) z)))) =
      rationalCapTwo _ d (algebraicLineBundleFirstChernClass P e ((InvertibleSheaf.pullback r.left).obj L))
        cl(P, (d + 1 : ℕ), z) := by
  have hN : ∀ (x : (schemeOverStack P).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback rS.left B).pullback x).rank t = 1 :=
    Stack.stackFiniteLocallyFree_pullback_rank rS.left B 1 hB
  have : LocallyOfFiniteType P.hom := hPft
  have iN := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackFiniteLocallyFree_pullback rS.left B) 1 hN)
  have eN : Nonempty (((stackFiniteLocallyFree_pullback rS.left B).pullback ⟨P.left, ⟨⟨𝟙 P.left⟩⟩⟩).obj ≅
      ((InvertibleSheaf.pullback r.left).obj L).obj) := by
    rw [hrS]
    exact Stack.stackFiniteLocallyFree_pullback_schemeStackMap_id_iso r.left B L eB
  obtain ⟨eN⟩ := eN
  have key := Stack.firstChern_pullback_eq_push_refinedGysin Q D P k hQ hD hP B iB j hj hp h rS iN hW hq
    ((d + 1 : ℕ) : ℤ) (d : ℤ) hd (by omega) z
  have hcap := projectiveCycleClass_stack_firstChern P e d hP (stackFiniteLocallyFree_pullback rS.left B) hN _ eN z
  refine (congrArg (fun y : rationalChowGroup (schemeStack P.left) (d : ℤ) => cl(P, d, y)) key.symm).trans ?_
  refine (projectiveCycleClass_chosen P d _).symm.trans (hcap.trans ?_)
  exact congrArg _ (projectiveCycleClass_chosen P (d + 1) z)

end HodgeAtoms
