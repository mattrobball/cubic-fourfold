module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.relative_isom_inverse_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.isom_subfunctor_relocalize

public noncomputable section
open CategoryTheory CategoryTheory.Limits Stacks.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- Change from the relative site to the slice over the representable base. -/
theorem relativeIsom_relocalizeToYoneda_iso
    {B : BigFppfSite.{u}} {T S : _root_.AlgebraicGeometry.Scheme.{u}}
    {hT : B.Contains T} {hS : B.Contains S} (g : B.obj hT ⟶ B.obj hS)
    (F G : AlgebraicSpaces B T hT) :
    let Q := Over.mk (𝟙 (B.obj hT))
    let I := Space.relativeIsom B T hT F.obj G.obj (yoneda.obj Q)
      (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
      F.property G.property (isAlgebraicSpace_yoneda B T hT Q)
    let Φ := spacesOverSmallerBaseFunctor B T S hT hS g
    let X := Φ.obj F
    let Y := Φ.obj G
    let J := Space.isomSubfunctor B S hS X.obj.left Y.obj.left (yoneda.obj (Over.mk g))
      X.obj.hom Y.obj.hom X.property Y.property (isAlgebraicSpace_yoneda B S hS (Over.mk g))
    Nonempty (Over.mk (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda g I) ≅
      Over.mk (J.ι ≫ Space.relativeHomProjection B S hS X.obj.left Y.obj.left
        (yoneda.obj (Over.mk g)) X.obj.hom Y.obj.hom X.property Y.property
        (isAlgebraicSpace_yoneda B S hS (Over.mk g)))) := by
  intro Q I Φ X Y J
  let E := smallerBasePresheafEquivalence B T S hT hS g
  have e : Over.mk (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda g I) ≅
      E.functor.obj I :=
    Over.isoMk ((smallerBasePresheafForgetIso B T S hT hS g).app I).symm (by
      ext W s
      rfl)
  obtain ⟨a⟩ := relativeIsomIsoSubfunctor F G
  obtain ⟨b⟩ := isomSubfunctor_relocalize_iso g F G
  exact ⟨e ≪≫ E.functor.mapIso a ≪≫ b⟩

end HodgeAtoms.Stack
