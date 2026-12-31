module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The comparison of the total category of a slice extension takes an arrow over an identification
of objects to an arrow over an identification of objects. -/
theorem totalProj_map_comparison {S : Scheme.{u}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {a b : (sliceExtension F).CoGrothendieck} (g : a ⟶ b) (hg : ∃ h, g.base = eqToHom h) :
    ∃ h, (totalProj F).map ((sliceExtensionTotalComparison F).map g) = eqToHom h := by
  have h := sliceExtensionTotalComparison_map_base_left F g
  refine eqToHom_of_comp (g := eqToHom b.fiber.2) ⟨_, rfl⟩
    (eqToHom_of_comp_left (f := eqToHom a.fiber.2.symm) ⟨_, rfl⟩ ?_)
  obtain ⟨h', hh⟩ := hg
  exact ⟨h', h.trans hh⟩

attribute [local irreducible] sliceExtension sliceExtensionTotalComparison

/-- The comparison of the total category of the classifying stack takes an arrow over an
identification of objects to an arrow over an identification of objects. -/
theorem totalProj_map_classifying {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let D := quotientStackOver G.X (Over.mk (𝟙 S))
    let J : D.X.toSchPseudofunctor.CoGrothendieck ⥤ H.CoGrothendieck :=
      sliceExtensionTotalComparison H
    ∀ {a b : D.X.toSchPseudofunctor.CoGrothendieck} (g : a ⟶ b), (∃ h, g.base = eqToHom h) →
      ∃ h, (totalProj H).map (J.map g) = eqToHom h :=
  fun g hg => totalProj_map_comparison (quotientSlice G.X (Over.mk (𝟙 S))) g hg

/-- The functor from points of the base scheme to schemes over it keeps identifications of the
test. -/
theorem schemeStackTotalFunctor_map_left {S : Scheme.{u}}
    {a b : (schemeStack S).toSchPseudofunctor.CoGrothendieck} (g : a ⟶ b)
    (hg : ∃ h, g.base = eqToHom h) :
    ∃ h, ((schemeStackTotalFunctor S).map g).left = eqToHom h :=
  eqToHom_map_of_iso (eqToIso (schemeStackTotalFunctor_forget (S := S)))
    (fun x => ⟨congrArg (fun F => F.obj x) (schemeStackTotalFunctor_forget (S := S)), eqToHom_app (schemeStackTotalFunctor_forget (S := S)) x⟩) g hg

end HodgeAtoms.Stack
