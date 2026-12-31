module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.test_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.marked_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.of_postcomp
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every map from the stack of a scheme to the total stack of marked families
with an arbitrary extra section is representable by algebraic spaces
(the diagonal condition), given that the total pseudofunctor is an fppf stack. -/
@[blueprint "prestable_curve_section_diagonal"]
theorem markedCurveSectionData_diagonal (n : ℕ)
    (h : (markedCurveSectionData.{u} n).curve.IsStack Scheme.fppfTopology) :
    ∀ (U : Scheme.{u})
      (a : StackInGroupoids.Hom (schemeStack U)
        ⟨(markedCurveSectionData.{u} n).curve, (markedCurveSectionData.{u} n).isGroupoid, h⟩),
      IsRepresentableWith (fun _ _ _ => True) a := by
  intro U a
  let D := markedCurveSectionData.{u} n
  have hFibres : HasUniversalPrestableFibres D :=
    markedCurveSectionData_hasUniversalFibres n
  have hBase := markedCurveStack_absoluteDiagonal n U (a.vcomp D.projection)
  refine ⟨(schemeStack U).isGroupoid, D.isGroupoid, fun T t => ?_⟩
  obtain ⟨S, _⟩ := hFibres T (t.vcomp D.projection)
  obtain ⟨R, _⟩ := hBase.2.2 T (t.vcomp D.projection)
  obtain ⟨Q⟩ := spaceRep_of_postcomp a D.projection t S R
  exact ⟨Q, trivial⟩

end HodgeAtoms.Stack
