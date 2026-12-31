module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The two comparisons of the cohomology ring with Betti cohomology agree. -/
private theorem ordinaryCohomologyComparison_eq (Y : SmoothProjectiveComplexVariety)
    (a : DirectSum ℕ fun j => OrdinaryPiece (ComplexPoint Y.over) j) :
    ordinaryCohomologyComparison (ComplexPoint Y.over) a =
      (complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm a := by
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | of r x =>
    refine Eq.trans ?_ (QRR.complexBettiToTauCeti_symm_of (F := Y) r x).symm
    rw [complexBettiCompare_eq_choose, ordinaryCohomologyComparison]
    exact DirectSum.map_of _ r x

/-- The Poincaré pairing of the givental cone and that of the quantum D-module agree. -/
theorem ordinaryPoincarePairing_eq_tauCeti (Y : SmoothProjectiveComplexVariety)
    (a b : DirectSum ℕ fun j => OrdinaryPiece (ComplexPoint Y.over) j) :
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    ordinaryPoincarePairing Y a b =
      tauCetiPoincarePairing (TopologicalSpace.dim Y.over.left) Y.over a b := by
  refine Eq.trans ?_ (QRR.tauCetiPoincarePairing_eq_canonical (F := Y) a b).symm
  rw [← ordinaryCohomologyComparison_eq, ← ordinaryCohomologyComparison_eq,
    ordinaryPoincarePairing, LinearMap.BilinForm.congr_apply]
  rfl

end HodgeAtoms
