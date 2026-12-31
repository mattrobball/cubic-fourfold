module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_pull
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
/-- Reordering the marks of a branch preserves its power symmetry. -/
theorem bigJFixed_reference_power {Y : Scheme.{0}} {f : Y ⟶ S} {T : Grp (Over S)}
    (A : TargetPresheafAction f (yonedaGrp.obj T))
    {U : Over S} {n m : ℕ} (F : MarkedMapObject f U.hom n)
    (σ : Fin m ↪ Fin n) (h : BigJFixedPowerSymmetry A F) :
    BigJFixedPowerSymmetry A (⟨⟨F.of.obj.reindex σ,F.of.property⟩⟩ : MarkedMapObject f U.hom m) := by
  constructor
  intro W _ π g G
  obtain ⟨r,hr,z,hz⟩ := h.lift W π g
  exact ⟨r,hr,(PointedPrestableFamily.reindexFunctor σ).mapIso z,hz⟩
end HodgeAtoms
