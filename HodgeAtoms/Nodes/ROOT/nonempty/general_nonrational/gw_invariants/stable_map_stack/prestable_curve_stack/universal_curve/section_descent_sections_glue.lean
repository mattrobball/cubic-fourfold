module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_descent_baseOf
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_descent_sections_glue.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_descent_sections_glue.compatible

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Under the prestack property of the section pseudofunctor, once the underlying marked
family of a descent datum has descended, the extra sections descend too, yielding a
section of the descended family whose descent data is the given one. -/
@[blueprint "section_descent_sections_glue"]
theorem glueDescentSections (n : ℕ) {S : Scheme.{u}} (R : Sieve S)
    (hR : R ∈ Scheme.fppfTopology S)
    (D : (markedCurveSectionData.{u} n).curve.DescentData
      (fun (f : R.arrows.category) ↦ f.obj.hom))
    (hPre : (markedCurveSectionData.{u} n).curve.IsPrestack Scheme.fppfTopology)
    {X : MarkedCurveSections.Family n S}
    {e : ((markedCurveStack.{u} n).toDescentData
        (fun (f : R.arrows.category) ↦ f.obj.hom)).obj X ≅
          Classical.choose (sectionDescentBase n
            (fun (f : R.arrows.category) ↦ f.obj.left)
            (fun (f : R.arrows.category) ↦ f.obj.hom) D)} :
    ∃ s : SplitEpi (MarkedCurveSections.familyOf X).space.hom,
      Nonempty ((((markedCurveSectionData.{u} n).curve).toDescentData
        (fun (f : R.arrows.category) ↦ f.obj.hom)).obj ⟨s⟩ ≅ D) := by
  let p := fun i : R.arrows.category => i.obj.hom
  have hBase := Classical.choose_spec (sectionDescentBase n
    (fun (i : R.arrows.category) => i.obj.left) p D)
  -- Transport the underlying family maps using the object equalities for this datum.
  obtain ⟨φ, -, hφ⟩ := descentIso_transportTransitions e.symm
    (fun i => (D.obj i).obj)
    (fun {T} q {i j} f g hf hg =>
      ((markedCurveSectionData n).projection.app ⟨op T⟩).toFunctor.map
        (D.hom q (i₁ := i) (i₂ := j) f g hf hg))
    hBase.1 hBase.2
  obtain ⟨s, ψ, -⟩ := sectionDescentSections_ofCompatible n R hR D X φ hφ
  exact ⟨s, ⟨ψ.symm⟩⟩

end HodgeAtoms.Stack
