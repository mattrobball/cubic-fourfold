module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
variable (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.degree_map"]
noncomputable def gradedFrameDegreeMap :
    gradedFrameSheaf d Y E ⟶ (constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)) := by
  let ε : framePresentationPresheaf d Y E ⟶
      (Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ)) := {
    app := fun U => AddCommGrpCat.ofHom ((Proposed.framePresentationData d Y E).2.2.1 U.unop)
    naturality := by
      intro U V f
      ext x
      exact Proposed.framePresentationDegreeNaturality d Y E f x }
  exact (presheafToSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).map ε

end HodgeAtoms

end
