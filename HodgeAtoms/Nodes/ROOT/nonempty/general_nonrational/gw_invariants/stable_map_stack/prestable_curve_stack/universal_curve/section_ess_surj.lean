module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_descent_sections_glue
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every fppf descent datum of marked families with an arbitrary extra section
is effective, given that isomorphisms of such families glue: the functor to
descent data along any fppf covering sieve is essentially surjective. -/
@[blueprint "section_ess_surj"]
theorem markedCurveSectionData_essSurj (n : ℕ)
    (hPre : (markedCurveSectionData.{u} n).curve.IsPrestack Scheme.fppfTopology) :
    ∀ {S : Scheme.{u}} (R : Sieve S), R ∈ Scheme.fppfTopology S →
      (((markedCurveSectionData.{u} n).curve).toDescentData
        (fun (f : R.arrows.category) ↦ f.obj.hom)).EssSurj := by
  intro S R hR
  refine ⟨fun D => ?_⟩
  let E := Classical.choose (sectionDescentBase n
    (fun (f : R.arrows.category) ↦ f.obj.left)
    (fun (f : R.arrows.category) ↦ f.obj.hom) D)
  obtain ⟨X, ⟨e⟩⟩ := (markedCurveStack_isStack n).essSurj_of_sieve R hR |>.mem_essImage E
  obtain ⟨s, ⟨ψ⟩⟩ := glueDescentSections n R hR D hPre (e := e)
  exact ⟨⟨s⟩, ⟨ψ⟩⟩

end HodgeAtoms.Stack
