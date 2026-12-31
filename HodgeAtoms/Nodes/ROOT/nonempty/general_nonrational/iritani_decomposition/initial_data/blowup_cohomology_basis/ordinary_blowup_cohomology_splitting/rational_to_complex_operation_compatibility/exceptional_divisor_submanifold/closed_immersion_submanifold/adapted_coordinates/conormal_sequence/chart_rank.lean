module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_rank_sections_finite_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_rank_sections_local_rank
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Topology.PureDimension
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Basic.Complex.Basic

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

public section

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency.types false in
/-- On each preimage chart `i⁻¹(U)` with `U` affine open in `Y`, the sections of the conormal
sheaf are finite projective and, at every prime, free of rank `c`. This is the affine input to
the constant-rank gluing. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_rank"]
theorem conormal_sequence_chart_rank
    (W Y : Scheme.{0})
    (pY : Y ⟶ Spec (CommRingCat.of ℂ))
    (pW : W ⟶ Spec (CommRingCat.of ℂ))
    (i : W ⟶ Y)
    (hcomp : i ≫ pY = pW)
    [Smooth pY] [Smooth pW]
    [QuasiCompact pY] [LocallyOfFiniteType pY]
    [QuasiCompact pW] [LocallyOfFiniteType pW]
    [IsClosedImmersion i]
    (n c : ℕ)
    (hY : TauCeti.IsPureDimensional (n + c) Y)
    (hW : TauCeti.IsPureDimensional n W) :
    ∀ (j : Y.affineOpens),
      Module.Finite Γ(W, i ⁻¹ᵁ (j : Y.Opens))
        Γ(i.conormal.obj, i ⁻¹ᵁ (j : Y.Opens)) ∧
      Module.Projective Γ(W, i ⁻¹ᵁ (j : Y.Opens))
        Γ(i.conormal.obj, i ⁻¹ᵁ (j : Y.Opens)) ∧
      ∀ (p : PrimeSpectrum Γ(W, i ⁻¹ᵁ (j : Y.Opens))),
        Nonempty (Module.Basis (Fin c) (Localization.AtPrime p.asIdeal)
          (LocalizedModule p.asIdeal.primeCompl
            Γ(i.conormal.obj, i ⁻¹ᵁ (j : Y.Opens)))) := by
  intro j
  have hfp := HodgeAtoms.chart_rank_sections_finite_projective W Y pY pW i hcomp n c hY hW j
  have hrank := HodgeAtoms.chart_rank_sections_local_rank W Y pY pW i hcomp n c hY hW j
  exact ⟨hfp.1, hfp.2, hrank⟩

end HodgeAtoms
