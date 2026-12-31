module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.unit_inclusion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.degree_map
public import Mathlib.Algebra.Homology.ShortComplex.Basic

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

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.short_complex"]
noncomputable def gradedFrameShortComplex :
    ShortComplex (Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}) := by
  refine ShortComplex.mk (gradedFrameUnitInclusion d Y E) (gradedFrameDegreeMap d Y E) ?_
  apply Sheaf.hom_ext
  let u : ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj ⟶ framePresentationPresheaf d Y E := {
    app := fun U => AddCommGrpCat.ofHom ((Proposed.framePresentationData d Y E).2.1 U.unop)
    naturality := by
      intro U V f
      ext x
      exact (Proposed.framePresentationUnitNaturality d Y E f x).symm }
  let ε : framePresentationPresheaf d Y E ⟶
      (Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ)) := {
    app := fun U => AddCommGrpCat.ofHom ((Proposed.framePresentationData d Y E).2.2.1 U.unop)
    naturality := by
      intro U V f
      ext x
      exact Proposed.framePresentationDegreeNaturality d Y E f x }
  have hp : u ≫ ε = 0 := by
    ext U x
    exact Proposed.framePresentationUnitDegreeZero d Y E U.unop x
  change (u ≫ toSheafify (Opens.grothendieckTopology (TopCat.of Y))
      (framePresentationPresheaf d Y E)) ≫
        sheafifyMap (Opens.grothendieckTopology (TopCat.of Y)) ε = 0
  rw [Category.assoc, ← toSheafify_naturality, ← Category.assoc, hp]
  simp

end HodgeAtoms

end
