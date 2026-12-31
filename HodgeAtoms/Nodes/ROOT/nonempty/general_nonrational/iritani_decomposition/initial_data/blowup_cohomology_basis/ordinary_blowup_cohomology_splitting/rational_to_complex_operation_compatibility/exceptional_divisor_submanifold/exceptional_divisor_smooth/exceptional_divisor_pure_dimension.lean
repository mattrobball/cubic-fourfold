module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Hironaka.Scheme.BlowUp.Defs
public import Hironaka.Scheme.Defs
public import Hironaka.Scheme.Smooth.ExceptionalDivisor
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.Topology.PureDimension

public section

open AlgebraicGeometry CategoryTheory

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_pure_dimension"]
theorem HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_pure_dimension
    (X : SmoothProjectiveComplexVariety)
    (n r : ℕ)
    [ConnectedSpace X.scheme]
    [IsSeparated X.structureMap]
    [FiniteType X.structureMap]
    [SmoothOfRelativeDimension n X.structureMap]
    (hXdim : topologicalKrullDim X.scheme = (n : WithBot ℕ∞))
    (Z : X.scheme.IdealSheafData)
    [IsIntegral Z.subscheme]
    [ConnectedSpace Z.subscheme]
    [Nonempty Z.subscheme]
    [SmoothOfRelativeDimension (n - r) (Z.subschemeι ≫ X.structureMap)]
    (hZdim : topologicalKrullDim Z.subscheme = ((n - r : ℕ) : WithBot ℕ∞))
    (hr : 2 ≤ r)
    (hrn : r ≤ n)
    (hZX : Z ≠ ⊥)
    (hD : IsIntegral Z.exceptionalDivisor.subscheme)
    (hDne : Nonempty Z.exceptionalDivisor.subscheme) :
    topologicalKrullDim Z.exceptionalDivisor.subscheme = ((n - 1 : ℕ) : WithBot ℕ∞) ∧
      TauCeti.IsPureDimensional (n - 1) Z.exceptionalDivisor.subscheme := by
  letI : Nonempty Z.exceptionalDivisor.subscheme := hDne
  have hDim : topologicalKrullDim Z.exceptionalDivisor.subscheme =
      ((n - 1 : ℕ) : WithBot ℕ∞) := by
    letI : SmoothOfRelativeDimension (n - 1)
        (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap) :=
      smoothOfRelativeDimension_exceptional X.structureMap n r Z hrn
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap)
  refine ⟨hDim, ?_⟩
  have hIrr : IrreducibleSpace Z.exceptionalDivisor.subscheme :=
    ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced
      Z.exceptionalDivisor.subscheme).mp hD).1
  letI : IrreducibleSpace Z.exceptionalDivisor.subscheme := hIrr
  exact TauCeti.isPureDimensional_iff_topologicalKrullDim_eq.mpr hDim
