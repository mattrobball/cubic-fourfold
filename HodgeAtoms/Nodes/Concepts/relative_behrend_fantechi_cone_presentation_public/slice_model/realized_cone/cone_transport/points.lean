module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.graded_cone_chart_identification
import HodgeAtoms.Nodes.Concepts.graded_cone_chart_identification.api
import HodgeAtoms.Nodes.Concepts.graded_cone_chart_identification.intro.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.cone_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

/-!
# Points of the transport of a graded closed subcone

The points of a transported closed subcone, read on a chart, are the points of the given closed subcone.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The transport of a graded closed subcone `image` along equivalences of the base and of the total stack, for
a map `q : Z ⟶ W` whose composite `t` with the equivalence satisfies a chart condition: a point of `Z` is sent
to the transported subcone exactly when `t` sends it to `image`. -/
theorem exists_subcone_of_equivalence_points {S : Scheme.{u}} {X M : StackOver S}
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
    (t : StackInGroupoids.Hom Z Ecal) (ht : t = q.vcomp w.hom)
    (hOver : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Z.toSchPseudofunctor)
        (G := M.X.toSchPseudofunctor)) (t.vcomp image.p) (π.vcomp e.inv)) (hchart : chart t hOver) :
    ∃ C : PresentationCompatibleClosedSubconeStack X W, C.p = pW ∧
      HasGradedConeChartIdentification e.inv overBase C image π q chart ∧
      ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
        (C.subcone.inverseImage q).objects.prop ⟨op y.base⟩ y.fiber ↔
          image.subcone.objects.prop ⟨op y.base⟩ ((Pseudofunctor.CoGrothendieck.map t).obj y).fiber := by
  subst ht
  obtain ⟨C, hp, h⟩ := exists_subcone_of_equivalence hX e overBase image pW w
    cell π q (fun t' h => chart t' h ∧ t' = q.vcomp w.hom) ⟨hOver, hchart, rfl⟩
  obtain ⟨w', graded, hOver', hinv, hfst, hch, heq⟩ := h.unpack
  refine ⟨C, hp, hasGradedConeChartIdentification_of_data e.inv overBase C image π q chart w' graded hinv hfst
    ⟨hOver', hch⟩, fun y => ?_⟩
  refine (ClosedSubstack.mem_inverseImage_iff _ q _ _).trans ?_
  rw [← hinv]
  refine (ClosedSubstack.mem_inverseImage_iff _ w'.hom _ _).trans ?_
  rw [← heq]
  exact Iff.rfl

end HodgeAtoms.Stack
