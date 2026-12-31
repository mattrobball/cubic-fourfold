module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent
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

/-- On a stable map of numerical degree `⟨c₁(H), β⟩`, the class-`β` locus is open and closed, commutes with base change and represents the class-`β` condition. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_clopen"]
theorem homologicalDegreeComponent_clopen (Y : SmoothProjectiveComplexVariety) (n : ℕ)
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
        (∀ (S : CSch) (x : Num.obj ⟨op S⟩),
          let U := markedMapDescendedDegreeOpen Y.structureMap n S x.obj.obj β
          IsClosedImmersion U.ι ∧
          ∀ (T : CSch) (a : T ⟶ S),
            let y := (F.map a.op.toLoc).toFunctor.obj x.obj.obj
            markedMapDescendedDegreeOpen Y.structureMap n T y β = a.left ⁻¹ᵁ U ∧
            (degree.prop ⟨op T⟩ y ↔
              let i : Over.mk (U.ι ≫ S.hom) ⟶ S := Over.homMk U.ι
              ∃! b : T ⟶ _, b ≫ i = a)) := by
  intro F degree stable both K N j _ H Ttop d numerical Num
  intro S x
  obtain ⟨-, -, hloci⟩ := arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{u_1} Y n
  obtain ⟨hres, -, -, -, hbc, -⟩ := hloci S x.obj.obj
  refine ⟨(hres β).2.1, ?_⟩
  intro T a
  obtain ⟨h1, h2⟩ := hbc T a
  exact ⟨(h1 β).1, h2 β⟩

end HodgeAtoms.HilbertGraph
