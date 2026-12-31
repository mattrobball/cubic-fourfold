module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.nested_full_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_numerical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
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

/-- The stable maps of class `β` include fully faithfully in those of numerical degree `⟨c₁(H), β⟩`, compatibly with the inclusions in the marked maps. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_inclusion"]
theorem homologicalDegreeComponent_inclusion (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n β
    let stable := stableMapObjectProperty Y.structureMap n
    let both : F.ObjectProperty := markedStableMapDegreeObjectProperty Y.structureMap n β
    letI : both.IsClosedUnderMapObj :=
      ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange Y n).1 β).choose_spec.2.2
    let K := both.fullsubcategory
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
        (∃ inc : K.StrongTrans Num,
          Nonempty ((show K ⟶ F from inc.vcomp (numerical.ι.vcomp stable.ι)) ≅ both.ι) ∧
          ∀ S : CSch, Nonempty ((inc.app ⟨op S⟩).toFunctor.FullyFaithful)) := by
  intro F degree stable both K N j _ H Ttop d numerical Num
  have hnum : ∀ (S : CSch) (x : K.obj ⟨op S⟩),
      numerical.prop ⟨op S⟩ ⟨x.obj, (markedStableMapDegreeObjectProperty_prop_iff.mp x.property).2⟩ :=
    homologicalDegreeComponent_numerical.{u_1} Y n β N j
  have hboth : both.IsClosedUnderMapObj :=
    ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{u_1} Y n).1 β).choose_spec.2.2
  have hstable : stable.IsClosedUnderMapObj := stableMapObjectProperty_isClosed Y.structureMap n
  have hnumerical : Pseudofunctor.ObjectProperty.IsClosedUnderMapObj
      (F := stable.fullsubcategory) numerical :=
    (stableMapEffectiveDescent Y N j n d).2.1.choose
  let R : stable.fullsubcategory.ObjectProperty := numerical
  have : R.IsClosedUnderMapObj := hnumerical
  have hQ : ∀ (T : LocallyDiscrete CSchᵒᵖ) (x : both.fullsubcategory.obj T),
      stable.prop T x.obj := fun _ x => (markedStableMapDegreeObjectProperty_prop_iff.mp x.property).2
  have hR : ∀ (T : LocallyDiscrete CSchᵒᵖ) (x : both.fullsubcategory.obj T),
      R.prop T ⟨x.obj, hQ T x⟩ := fun T x => hnum T.as.unop x
  obtain ⟨inc, h₁, h₂⟩ := exists_nestedFullInclusion both stable R hQ hR
  exact ⟨inc, h₁, fun S => h₂ ⟨op S⟩⟩

end HodgeAtoms.HilbertGraph
