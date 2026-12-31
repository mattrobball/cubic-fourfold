module
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1
public section
open CategoryTheory
open scoped Manifold ContDiff
/-- The de Rham class map is the complex de Rham cohomology class projection
followed by the complexified comparison to singular cohomology. -/
theorem HodgeAtoms.deRhamClassMap_eq
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] (k : ℕ) :
    HodgeAtoms.deRhamClassMap (E := E) (I := I) Y k =
      (HodgeAtoms.complexDeRhamComparison I Y k).comp
        (TauCeti.complexDeRhamCohomology.mk I k) := by
  unfold HodgeAtoms.deRhamClassMap
  rfl
