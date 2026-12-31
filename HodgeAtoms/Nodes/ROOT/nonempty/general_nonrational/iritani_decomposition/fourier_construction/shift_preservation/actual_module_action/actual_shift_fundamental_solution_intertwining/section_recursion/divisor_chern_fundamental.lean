module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.scheme_maps_module
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_line
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.scheme_maps_module.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow (pointsOfDimension cycleClass)
open TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Classical

namespace HodgeAtoms.Stack

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "st(" X ")" => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Comma.hom X)))

/-- A line bundle on a scheme gives a module of rank one on its stack. -/
theorem exists_stackLine (X : Scheme.{0}) (L : InvertibleSheaf X) :
    ∃ B : StackFiniteLocallyFreeModule (schemeStack X),
      (∀ (x : (schemeStack X).toSchPseudofunctor.CoGrothendieck) (t : x.base), (B.pullback x).rank t = 1) ∧
      Nonempty ((B.pullback ⟨X, ⟨⟨𝟙 X⟩⟩⟩).obj ≅ L.obj) := by
  let F : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let c : ∀ y : (schemeStack X).toSchPseudofunctor.CoGrothendieck, y.base ⟶ X := fun y => y.fiber.down.as
  have hc : ∀ {y' y : (schemeStack X).toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y), f.base ≫ c y = c y' :=
    fun f => schemeStack_arrow_base f
  refine ⟨stackFiniteLocallyFree_ofSchemeMaps F c hc, fun x t => ?_, ?_⟩
  · rw [stackFiniteLocallyFree_ofSchemeMaps_rank, FiniteLocallyFreeSheaf.rank_pullback_apply]
    exact InvertibleSheaf.rank_toFiniteLocallyFree_apply _ _
  · rw [stackFiniteLocallyFree_ofSchemeMaps_pullback_eq]
    exact ⟨(ObjectProperty.ι _).mapIso ((FiniteLocallyFreeSheaf.pullbackId X).app F)⟩

/-- The comparison of rational Chow groups of a scheme and its stack is injective. -/
theorem lTensor_chowGroupSchemeStackHom_injective (U : Scheme.{0}) [U.Over S₀]
    [LocallyOfFiniteType (U ↘ S₀)] [IsLocallyNoetherian U] (n : ℤ) :
    Function.Injective (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ U n).toIntLinearMap) := by
  rw [chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom]
  exact ((exists_addEquiv_chowGroup_schemeStack ℂ U n).choose.toIntLinearEquiv.lTensor ℚ).injective

/-- **The divisor formula for the fundamental class.** Let `Q` be a smooth projective variety of dimension `k + 1` and
`D` a smooth closed subvariety of dimension `k`. There is a line bundle on `Q` whose first Chern class, capped with the
fundamental class of `Q`, is the image of the fundamental class of `D`. -/
theorem exists_line_firstChern_fundamental_eq_push (Q D : Over S₀) (k : ℕ)
    [AlgebraicGeometry.IsIntegral Q.left] [IsLocallyNoetherian Q.left] [LocallyOfFiniteType Q.hom]
    [SmoothOfRelativeDimension (k + 1) Q.hom] [IsProjective Q.hom] [ConnectedSpace Q.left]
    [AlgebraicGeometry.IsIntegral D.left] [IsLocallyNoetherian D.left] [LocallyOfFiniteType D.hom]
    [SmoothOfRelativeDimension k D.hom] (i : D ⟶ Q) [AlgebraicGeometry.IsClosedImmersion i.left] :
    ∃ (L : InvertibleSheaf Q.left) (B : StackFiniteLocallyFreeModule (schemeStack Q.left)),
      (∀ (x : (schemeStack Q.left).toSchPseudofunctor.CoGrothendieck) (t : x.base), (B.pullback x).rank t = 1) ∧
      Nonempty ((B.pullback ⟨Q.left, ⟨⟨𝟙 Q.left⟩⟩⟩).obj ≅ L.obj) ∧
      ∀ (hQ : IsSeparatedDMFiniteType st(Q)) (hD : IsSeparatedDMFiniteType st(D))
        (_ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (StackOver.X st(Q)).toSchPseudofunctor)
          (stackFiniteLocallyFree_toEtale B))
        (j : StackOver.Hom st(D) st(Q)) (_ : j.left = schemeStackMap i.left)
        (hp : IsProperMorphismDMStacks hD hQ j),
        rationalChowReindex (by omega : (k : ℤ) + 1 - 1 = (k : ℤ))
          (firstChernChowOperation st(Q) hQ (stackFiniteLocallyFree_toEtale B) ((k : ℤ) + 1)
            (closedSubstackFundamentalChowClass st(Q) hQ (ClosedSubstack.top _) ((k : ℤ) + 1))) =
          chowProperPushforward ℂ (k : ℤ) hD hQ j hp
            (closedSubstackFundamentalChowClass st(D) hD (ClosedSubstack.top _) (k : ℤ)) := by
  let : Q.left.Over S₀ := ⟨Q.hom⟩
  let : D.left.Over S₀ := ⟨D.hom⟩
  let : LocallyOfFiniteType (Q.left ↘ S₀) := ‹LocallyOfFiniteType Q.hom›
  let : LocallyOfFiniteType (D.left ↘ S₀) := ‹LocallyOfFiniteType D.hom›
  let : i.left.IsOver S₀ := ⟨Over.w i⟩
  have dimQ : topologicalKrullDim Q.left = ((k + 1 : ℕ) : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := Q.hom) (d := k + 1)
  have dimD : topologicalKrullDim D.left = (k : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := D.hom) (d := k)
  have gQ : genericPoint Q.left ∈ pointsOfDimension Q.left ((k + 1 : ℕ) : ℤ) :=
    genericPoint_mem_pointsOfDimension_of_smooth Q (k + 1)
  have gQ' : genericPoint Q.left ∈ pointsOfDimension Q.left ((k : ℤ) + 1) := gQ
  have gD : genericPoint D.left ∈ pointsOfDimension D.left (k : ℤ) :=
    genericPoint_mem_pointsOfDimension_of_smooth D k
  obtain ⟨L, hL⟩ := exists_line_cyclesChernCap_point k Q gQ' _
    (mem_pointsOfDimension_of_isClosedImmersion i.left gD)
  obtain ⟨B, hB, ⟨e⟩⟩ := exists_stackLine Q.left L
  refine ⟨L, B, hB, ⟨e⟩, fun hQ hD iB j hj hp => ?_⟩
  have := L.property
  apply lTensor_chowGroupSchemeStackHom_injective Q.left (k : ℤ)
  have h1 := lTensor_fundamentalChowClass_schemeStack Q hQ (k + 1) dimQ gQ
  have h2 := lTensor_fundamentalChowClass_schemeStack D hD k dimD gD
  have h3 := chowGroupSchemeStackHom_properPushforward ℂ D Q i (k : ℤ) hD hQ j hj hp
    (closedSubstackFundamentalChowClass st(D) hD (ClosedSubstack.top _) (k : ℤ))
  have h4 := firstChernChowOperation_schemeStack Q hQ B hB L.obj e (k : ℤ)
    ⟨Function.locallyFinsuppWithin.single (genericPoint Q.left) (1 : ℤ),
      HodgeAtoms.Chow.single_mem_cyclesOfDimension gQ'⟩
    (closedSubstackFundamentalChowClass st(Q) hQ (ClosedSubstack.top _) ((k : ℤ) + 1))
    ((LinearMap.congr_fun (congrArg
      (fun f : ChowGroup (schemeStack Q.left) ((k : ℤ) + 1) →+
        TauCeti.AlgebraicGeometry.Chow.ChowGroup Q.left ((k : ℤ) + 1) => LinearMap.lTensor ℚ f.toIntLinearMap)
      (chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ Q.left ((k : ℤ) + 1))) _).symm.trans h1)
  refine ((LinearMap.congr_fun (congrArg
    (fun f : ChowGroup (schemeStack Q.left) (k : ℤ) →+
      TauCeti.AlgebraicGeometry.Chow.ChowGroup Q.left (k : ℤ) => LinearMap.lTensor ℚ f.toIntLinearMap)
    (chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ Q.left (k : ℤ))) _).trans h4).trans ?_
  refine Eq.trans ?_ (h3.trans ((congrArg _ h2).trans (LinearMap.lTensor_tmul _ _ _ _))).symm
  exact congrArg (fun a => (1 : ℚ) ⊗ₜ[ℤ] a) (hL.trans (chowMap_genericPoint_of_isClosedImmersion i gD).symm)

end HodgeAtoms.Stack
