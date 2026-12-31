module
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.differential
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.differential
public section

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe u

/-- On sections over an open, the Dolbeault sheaf differential in degree `r` is Tau Ceti's
`delBarType` at bidegree `(p, r)` on that open. -/
theorem HodgeAtoms.dolbeaultSheafDifferential_apply
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] (p r : ℕ) (U : Opens Y)
    (ξ : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥U).typeForms (F := ℂ) p r) :
    (HodgeAtoms.dolbeaultSheafDifferential (E := E) Y p r).hom.app (op U) ξ =
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥U).delBarType (F := ℂ) p r ξ := by
  rfl
