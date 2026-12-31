module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.YonedaExt.Basic
public import TauCeti.CategoryTheory.Sites.Units
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame
public import Mathlib.Algebra.Category.Grp.AB

public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [manifold : IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]

section LineBundle

variable (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]

/-- An extension of the constant sheaf `Z_Y` by `O_Y^*` adapted to the line bundle `E`: a short
exact sequence of sheaves of abelian groups `0 → O_Y^* → X → Z_Y → 0` together with a section
`σ_s ∈ X(U)` for every holomorphic local frame `s` over an open set `U`, such that `σ_s` has
degree one (it maps to the constant function `1` in `Z_Y(U)`), `σ_s` is compatible with restriction
of frames to smaller opens, and rescaling a frame by a unit `u ∈ O_Y^*(U)` (`t = u • s`) changes
`σ` by the image of `u`: `σ_t = u + σ_s`. Locally `X` is generated over `O_Y^*` by these degree-one
sections, so the extension records the `O_Y^*`-torsor of frames of `E`. The short exact sequence is Tau Ceti's
`TauCeti.ExactStructure.Extension` for the canonical exact structure on the abelian category of
sheaves, whose conflations are the short exact sequences. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension"]
structure FrameExtension where
  /-- The extension `0 → O_Y^* → X → Z_Y → 0` of sheaves of abelian groups. -/
  extension : (TauCeti.ExactStructure.abelian
      (Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0})).Extension
    ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)))
    ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of Y))).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y))
  /-- The degree-one section attached to a holomorphic local frame. -/
  frameSection : ∀ U : Opens Y, LocalFrame d Y E U → extension.obj.obj.obj (op U)
  degree_one : ∀ (U : Opens Y) (s : LocalFrame d Y E U),
    extension.g.hom.app (op U) (frameSection U s) =
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
        (AddCommGrpCat.of (ULift.{0} ℤ))).obj.map (Limits.terminal.from U).op
          (((constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat
            Limits.terminalIsTerminal).unit.app (AddCommGrpCat.of (ULift.{0} ℤ)))
              (ULift.up 1))
  restrict_frame : ∀ (U V : Opens Y) (h : V ≤ U) (s : LocalFrame d Y E U)
    (t : LocalFrame d Y E V), (∀ x : V, t.toSection x = s.toSection ⟨x, h x.2⟩) →
      extension.obj.obj.map (homOfLE h).op (frameSection U s) = frameSection V t
  scale_frame : ∀ (U : Opens Y) (s t : LocalFrame d Y E U)
    (u : Additive ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U))ˣ),
      (∀ x : U, t.toSection x = (((Additive.toMul u :
          ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U))ˣ) :
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U)) x) • s.toSection x) →
      frameSection U t = extension.f.hom.app (op U) u + frameSection U s
  /-- The charts of the base have holomorphic (analytic) transition maps. -/
  manifold : IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y
  /-- The bundle charts are compatible with the fiberwise complex vector-space structures. -/
  vectorBundle : VectorBundle ℂ ℂ E
  /-- The bundle transition maps are holomorphic. -/
  holomorphicVectorBundle : ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)

variable {d Y E} in
/-- The middle sheaf of a frame extension. This and the following transparent names for the parts
of `FrameExtension.extension` keep users from resolving the exact-category instances of the
category of sheaves at every mention of the middle sheaf or the two maps. -/
abbrev FrameExtension.X (F : FrameExtension d Y E) :
    Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0} :=
  F.extension.obj

variable {d Y E} in
/-- The inclusion of `O_Y^*` in the middle sheaf of a frame extension; transparent for the reason
given at `FrameExtension.X`. -/
abbrev FrameExtension.f (F : FrameExtension d Y E) :
    (Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of Y))).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y) ⟶ F.X :=
  F.extension.f

variable {d Y E} in
/-- The degree map of a frame extension to the constant sheaf `Z_Y`; transparent for the reason
given at `FrameExtension.X`. -/
abbrev FrameExtension.g (F : FrameExtension d Y E) :
    F.X ⟶ (constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)) :=
  F.extension.g

variable {d Y E} in
/-- The inclusion followed by the degree map of a frame extension is zero. -/
theorem FrameExtension.zero (F : FrameExtension d Y E) : F.f ≫ F.g = 0 :=
  F.extension.zero

variable {d Y E} in
/-- The sequence `0 → O_Y^* → X → Z_Y → 0` of a frame extension is short exact. -/
theorem FrameExtension.shortExact (F : FrameExtension d Y E) :
    (ShortComplex.mk F.f F.g F.zero).ShortExact :=
  F.extension.shortExact


end LineBundle

end HodgeAtoms
