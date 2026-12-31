module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.graded_cone_chart_identification
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.action_transport
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.subcone_transport
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.homogeneous_transport
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Transport of a graded closed subcone along equivalences of the base and of the total stack

A graded closed subcone of a stack `E` over `M` gives one of every stack `W` over `X` which is
identified with `E` over an equivalence of `M` with `X`.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `e` be an equivalence from `M` to `X` over `S`, and `w : W ⟶ E` an equivalence from a stack
over `X` to a stack over `M` with a graded closed subcone `image`, compatible with the projections
over the inverse of `e`. Then `W` has a graded closed subcone with its given projection to `X`,
which is identified with `image` in every chart whose composite with `w` satisfies the given chart
condition. -/
theorem exists_subcone_of_equivalence {S : Scheme.{u}} {X M : StackOver S}
    {W Ecal Z : StackInGroupoids.{u}} (hX : IsDeligneMumford X.X)
    (e : Bicategory.Equivalence M.X.toSchPseudofunctor X.X.toSchPseudofunctor)
    (overBase : (e.inv ≫ M.toBase : X.X.toSchPseudofunctor ⟶
      (schemeStack S).toSchPseudofunctor) ≅ X.toBase)
    (image : PresentationCompatibleClosedSubconeStack M Ecal)
    (pW : StackInGroupoids.Hom W X.X)
    (w : Bicategory.Equivalence W.toSchPseudofunctor Ecal.toSchPseudofunctor)
    (cell : w.hom ≫ image.p ≅ pW ≫ e.inv)
    (π : StackInGroupoids.Hom Z X.X) (q : StackInGroupoids.Hom Z W)
    (chart : (t : StackInGroupoids.Hom Z Ecal) →
      (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Z.toSchPseudofunctor)
        (G := M.X.toSchPseudofunctor)) (t.vcomp image.p) (π.vcomp e.inv)) → Prop)
    (hchart : ∃ hOver, chart (q.vcomp w.hom) hOver) :
    ∃ C : PresentationCompatibleClosedSubconeStack X W, C.p = pW ∧
      HasGradedConeChartIdentification e.inv overBase C image π q chart := by
  obtain ⟨B, graded, G, hfst, hG⟩ := exists_action_transport e.inv overBase
    (fun T => e.symm.isEquivalence_hom_app T) image.p image.contractionAction pW w.hom
    (fun T => w.isEquivalence_hom_app T) cell
  exact exists_subcone_transport hX e.inv overBase image pW B w graded hfst
    (HasHomogeneousConePresentation.inverseImage_of_equivalence e overBase G w hG
      ⟨image.homogeneous_ideal_pullback⟩) π q chart hchart

end HodgeAtoms.Stack
