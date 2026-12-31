module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class

public section

open scoped Manifold ContDiff

/-- The singular Hodge piece is the image of the native de Rham Hodge piece
under the existing complex de Rham comparison. -/
theorem HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] (p q : ℕ) :
    (HodgeAtoms.deRhamClass (E := E) Y).2 p q =
      (TauCeti.complexDeRhamCohomology.hodgePiece
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y) (p + q) p q).map
        (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y (p + q)) := by
  rw [HodgeAtoms.deRhamClass.eq_def]
  rfl

/-- The de Rham class map component of `deRhamClass` equals `deRhamClassMap`. -/
theorem HodgeAtoms.deRhamClass_fst_eq_deRhamClassMap
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] :
    (HodgeAtoms.deRhamClass (E := E) Y).1 = HodgeAtoms.deRhamClassMap (E := E) Y := by
  rw [HodgeAtoms.deRhamClass.eq_def]
