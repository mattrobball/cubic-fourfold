module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.TensorProduct.IsDomain

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.CurveEnergyAndConeFiltrations

set_option quotPrecheck false






variable {J : Type*} (R : Type*) [CommRing R] (d : J → ℕ)

/-- The canonical algebra equivalence induced by casting the degrees to integers. -/
@[no_expose] noncomputable def bulkSuperParityAlgEquiv :
    NatBulkSuperPolynomialAlgebra R d ≃ₐ[R] BulkSuperPolynomialAlgebra R (fun j => (d j : ℤ)) :=
  let ee : {j : J // Even (d j)} ≃ {j : J // Even (d j : ℤ)} :=
    Equiv.subtypeEquivRight fun j => (Int.even_natCast (n := d j)).symm
  let eo : {j : J // Odd (d j)} ≃ {j : J // Odd (d j : ℤ)} :=
    Equiv.subtypeEquivRight fun j => (Int.odd_natCast (n := d j)).symm
  let fe : ({j : J // Odd (d j)} →₀ R) ≃ₗ[R]
      ({j : J // Odd (d j : ℤ)} →₀ R) := Finsupp.domLCongr eo
  Algebra.TensorProduct.congr (MvPolynomial.renameEquiv R ee)
    (AlgEquiv.ofAlgHom (ExteriorAlgebra.map fe.toLinearMap)
      (ExteriorAlgebra.map fe.symm.toLinearMap)
      (by ext x; simp [fe]) (by ext x; simp [fe]))

/-- The projection of the canonical algebra equivalence to a linear equivalence. -/
noncomputable def bulkSuperParityEquiv :
    NatBulkSuperPolynomialAlgebra R d ≃ₗ[R] BulkSuperPolynomialAlgebra R (fun j => (d j : ℤ)) :=
  (bulkSuperParityAlgEquiv R d).toLinearEquiv

/-- Casting the degrees renames polynomial variables and maps the exterior generators. -/
theorem bulkSuperParityAlgEquiv_tmul
    (a : MvPolynomial {j : J // Even (d j)} R)
    (b : ExteriorAlgebra R ({j : J // Odd (d j)} →₀ R)) :
    bulkSuperParityAlgEquiv R d (a ⊗ₜ[R] b) =
      MvPolynomial.rename (Equiv.subtypeEquivRight fun j => (Int.even_natCast (d j)).symm) a ⊗ₜ[R]
        ExteriorAlgebra.map
          (Finsupp.domLCongr (Equiv.subtypeEquivRight
            fun j => (Int.odd_natCast (d j)).symm)).toLinearMap b := by
  rw [bulkSuperParityAlgEquiv, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  rfl

end HodgeAtoms.BlowupCoefficientRings
