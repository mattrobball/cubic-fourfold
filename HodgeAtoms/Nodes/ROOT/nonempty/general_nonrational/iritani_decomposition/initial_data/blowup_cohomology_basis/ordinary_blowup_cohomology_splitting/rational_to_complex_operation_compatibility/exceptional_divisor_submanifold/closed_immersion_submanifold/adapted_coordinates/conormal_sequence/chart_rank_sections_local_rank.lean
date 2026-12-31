module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Topology.PureDimension
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_rank_sections_local_rank_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_rank_sections_local_rank_from_differential_bases

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

@[expose] public section

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "chart_rank_sections_local_rank"]
theorem chart_rank_sections_local_rank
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
    (hW : TauCeti.IsPureDimensional n W)
    (j : Y.affineOpens) :
    ∀ (p : PrimeSpectrum Γ(W, i ⁻¹ᵁ (j : Y.Opens))),
      Nonempty (Module.Basis (Fin c) (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl
      Γ(i.conormal.obj, i ⁻¹ᵁ (j : Y.Opens)))) := by
  exact HodgeAtoms.chart_rank_sections_local_rank_from_differential_bases
    W Y pY pW i hcomp n c hY hW j
    (HodgeAtoms.chart_rank_sections_local_rank_differentials
      ℂ W Y pY pW i n c hY hW j)

end HodgeAtoms
