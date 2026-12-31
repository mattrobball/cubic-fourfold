module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_clopen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_numerical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_transfer
import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.complex_homology_pairing.api
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base


/-- For `Y` a smooth connected projective complex variety, a fixed integral homology class
cuts out an open and closed locus (the descended degree-beta open) of the marked family; the
resulting component is an algebraic stack of finite type with quasi-compact quasi-separated
diagonal, and it inherits the properties of the numerical-degree stack. The empty cases are
represented by the empty scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component"]
theorem homologicalDegreeComponent (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n β
    let stable := stableMapObjectProperty Y.structureMap n
    let both : F.ObjectProperty := markedStableMapDegreeObjectProperty Y.structureMap n β
    letI : both.IsClosedUnderMapObj :=
      ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange Y n).1 β).choose_spec.2.2
    let K := both.fullsubcategory
    ∃ (hG : ∀ U : CSchᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
      (hs : K.IsStack (Scheme.fppfTopology.over Base)),
      let X := StackOver.ofSlice K hG hs
      IsAlgebraicStack X.X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X ∧
      dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X.X ∧
      ∀ (N : ℕ) (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left],
        let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
        letI := ComplexPoint.secondCountableTopology Y.over
        let Ttop := TopCat.of (ComplexPoint Y.over)
        let d := ((Ttop.singularKronecker ℤ 2
          ((cochainModelComparison ℤ Ttop 2).hom
            (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
          (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β))
        let numerical := stableMapPolarizationDegreeProperty Y.over H n d
        letI := (stableMapEffectiveDescent Y N j n d).2.1.choose
        let Num := numerical.fullsubcategory
        letI := stableMapObjectProperty_isClosed Y.structureMap n
        (∀ (S : CSch) (x : K.obj ⟨op S⟩), numerical.prop ⟨op S⟩ ⟨x.obj, (markedStableMapDegreeObjectProperty_prop_iff.mp x.property).2⟩) ∧
        (∃ inc : K.StrongTrans Num,
          Nonempty ((show K ⟶ F from inc.vcomp (numerical.ι.vcomp stable.ι)) ≅ both.ι) ∧
          ∀ S : CSch, Nonempty ((inc.app ⟨op S⟩).toFunctor.FullyFaithful)) ∧
        (∀ (S : CSch) (x : Num.obj ⟨op S⟩),
          let U := markedMapDescendedDegreeOpen Y.structureMap n S x.obj.obj β
          IsClosedImmersion U.ι ∧
          ∀ (T : CSch) (a : T ⟶ S),
            let y := (F.map a.op.toLoc).toFunctor.obj x.obj.obj
            markedMapDescendedDegreeOpen Y.structureMap n T y β = a.left ⁻¹ᵁ U ∧
            (degree.prop ⟨op T⟩ y ↔
              let i : Over.mk (U.ι ≫ S.hom) ⟶ S := Over.homMk U.ι
              ∃! b : T ⟶ _, b ≫ i = a)) ∧
        ((d < 0 ∨ d = 0 ∧ n ≤ 2) →
          (∀ S : CSch, Nonempty S.left → IsEmpty (K.obj ⟨op S⟩)) ∧
          (∃ a : K.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk (initial.to Base)))),
            ∀ S : CSch, (a.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
          (∀ (S : CSch) (x y : K.obj ⟨op S⟩), Nonempty (Unique (x ⟶ y))) ∧
          dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsProperStack X) ∧
        ∃ hNum : ∀ U : CSchᵒᵖ, IsGroupoid (Num.obj ⟨U⟩),
          let Z := StackOver.ofSlice Num hNum (stableMapEffectiveDescent Y N j n d).2.1.choose_spec
          (dmFiniteTypeProperStacks.IsDeligneMumfordStack Z.X →
            dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X) ∧
          (dmFiniteTypeProperStacks.IsSeparatedStack Z → dmFiniteTypeProperStacks.IsSeparatedStack X) ∧
          (dmFiniteTypeProperStacks.IsUniversallyClosedStack Z →
            dmFiniteTypeProperStacks.IsUniversallyClosedStack X) ∧
          (dmFiniteTypeProperStacks.IsProperStack Z → dmFiniteTypeProperStacks.IsProperStack X) := by
  intro F degree stable both K
  have hG : ∀ U : CSchᵒᵖ, IsGroupoid (K.obj ⟨U⟩) := homologicalDegreeComponent_isGroupoid.{u_1} Y n β
  have hs : K.IsStack (Scheme.fppfTopology.over Base) := homologicalDegreeComponent_isStack.{u_1} Y n β
  refine ⟨hG, hs, ?_⟩
  intro X
  obtain ⟨hA, hFT, hD⟩ := homologicalDegreeComponent_algebraic.{u_1} Y n β hG hs
  refine ⟨hA, hFT, hD, ?block⟩
  case block =>
    intro N j _
    refine ⟨homologicalDegreeComponent_numerical.{u_1} Y n β N j,
      homologicalDegreeComponent_inclusion.{u_1} Y n β N j,
      homologicalDegreeComponent_clopen.{u_1} Y n β N j,
      homologicalDegreeComponent_emptyCase.{u_1} Y n β hG hs N j, ?_⟩
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    let P : ℤ → Prop := fun d =>
      let numerical := stableMapPolarizationDegreeProperty Y.over H n d
      letI := (stableMapEffectiveDescent Y N j n d).2.1.choose
      let Num := numerical.fullsubcategory
      letI := stableMapObjectProperty_isClosed Y.structureMap n
      ∃ hNum : ∀ U : CSchᵒᵖ, IsGroupoid (Num.obj ⟨U⟩),
        let Z := StackOver.ofSlice Num hNum (stableMapEffectiveDescent Y N j n d).2.1.choose_spec
        (dmFiniteTypeProperStacks.IsDeligneMumfordStack Z.X →
          dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X) ∧
        (dmFiniteTypeProperStacks.IsSeparatedStack Z → dmFiniteTypeProperStacks.IsSeparatedStack X) ∧
        (dmFiniteTypeProperStacks.IsUniversallyClosedStack Z →
          dmFiniteTypeProperStacks.IsUniversallyClosedStack X) ∧
        (dmFiniteTypeProperStacks.IsProperStack Z → dmFiniteTypeProperStacks.IsProperStack X)
    exact Eq.subst (motive := P)
      (HodgeAtoms.NumericalDivisorClass.complexHomologyPairing_mk_eq_singularKronecker Y H β)
      (homologicalDegreeComponent_transfer.{u_1} Y n β hG hs N j)

end HodgeAtoms.HilbertGraph
