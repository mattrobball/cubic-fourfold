module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_fiber_ambient_surface_classes
public import HodgeAtoms.Nodes.«def».countable_union_complement.very_general_nonrational_interpretation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational
import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.point_form
import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.hodge_line_of_ambient
import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.noether_lefschetz_of_line
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The pointwise rationality contradiction using the ambient surface-class
condition and the Noether–Lefschetz general nonrationality criterion. -/
@[blueprint "cubic_nonrational_of_ambient"]
theorem cubicNonrationalOfAmbient
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (ambient : cubicFiberHasOnlyAmbientSurfaceClasses b) :
    «def.countable_union_complement.very_general_nonrational_interpretation».{0}.2.1 b := by
  intro hbir
  have hbir' : Scheme.BirationalOver
      (Limits.pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left)
      (ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ))) := hbir
  obtain ⟨F, hF, hhom, hb⟩ := exists_cubicFormPoint_of_parameterPoint b
  obtain ⟨-, -, -, -, -, -, hsmoothIff, hfiber⟩ :=
    «def.cubic_fourfold.fiber_identification» F hF hhom
  have hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2 :=
    (hsmoothIff _ hb).2 ⟨b.left, rfl⟩
  obtain ⟨eX, -, -, -, -⟩ := hfiber _ hb b.left rfl hsmooth
  have hNL := noetherLefschetzGeneral_of_hodgeLine F hF hhom hsmooth
    (cubicHodgeLine_of_ambient_of_birational F hF hhom hsmooth b hb ambient hbir')
  refine generalNonrational F hF hhom hsmooth hNL ?_
  have hHX : Scheme.BirationalOver
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom
      (Limits.pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left) :=
    Scheme.Hom.birationalOver eX.inv.left _ _ (Over.w eX.inv)
  exact hHX.trans hbir'

end HodgeAtoms
