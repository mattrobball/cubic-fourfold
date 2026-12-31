module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import Mathlib.RingTheory.MvPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_public.liftQuotientCompletionMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_public.algCatEqTransportLinearMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_raw_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperGrading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.GradedAlgebra.FiniteType
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Topology.Algebra.ProperAction.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open scoped TensorProduct DirectSum

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.CurveEnergyAndConeFiltrations
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false



/-- On the completed coefficient ring `R[z][[M, b]]`, constructs the coefficientwise
`z ↦ -z` endomorphism, fixing scalars, curve monomials, and bulk coordinates. -/
noncomputable def coneBulkZInvolution
    (R : Type) [CommRing R]
    (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ (w : ℤ) (p : Polynomial R),
      p ∈ GPoly w → Polynomial.aeval (-Polynomial.X : Polynomial R) p ∈ GPoly w)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (data : ConeBulkCompletionData R (Polynomial R) GPoly M degM wt d) :
    data.algebra →ₗ[R] data.algebra := by
  classical
  let GB : TauCeti.InternalGrading R (NatBulkSuperPolynomialAlgebra R d) ℤ :=
    natConeBulkSuperGrading R d
  have hGB : GB =
      ⟨fun w => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p),
        (superPolyBulkFiltration R d).2.1⟩ :=
    TauCeti.InternalGrading.ext (natConeBulkSuperGrading_piece R d)
  let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
  let grading := data.grading
  let J := data.J
  let qdata := data.quotData
  let hA_eq : data.algebra = degreewiseBulkCoordinateCompletion qdata :=
    data.algebra_eq
  let hJ_eq := data.J_eq
  -- Raw z ↦ -z on Polynomial R
  let zNegPoly : Polynomial R →ₗ[R] Polynomial R :=
    (Polynomial.aeval (-Polynomial.X : Polynomial R)).toLinearMap
  have hzNegPoly_grad : ∀ (w : ℤ) (p : Polynomial R), p ∈ GPoly w → zNegPoly p ∈ GPoly w :=
    hGPoly
  let fZ : ConeBulkRawCoefficientAlgebra R d M →ₗ[R] ConeBulkRawCoefficientAlgebra R d M :=
    (zNegPoly.rTensor (AddMonoidAlgebra R M)).rTensor (NatBulkSuperPolynomialAlgebra R d)
  have hfZ_grad : ∀ w x, x ∈ grading w → fZ x ∈ grading w := by
    intro w x hx
    obtain ⟨hS_int, hgrad_eq⟩ := data.grading_eq
    dsimp only [grading] at hx ⊢
    rw [hgrad_eq, ← hGB] at hx ⊢
    let GS_ig : TauCeti.InternalGrading R (Polynomial R) ℤ := ⟨GPoly, hS_int⟩
    let GSM := TauCeti.InternalGrading.tensorProduct GS_ig GM
    refine GSM.tensorProduct_piece_le_of_add_eq GB
      (C := ((GSM.tensorProduct GB).piece w).comap fZ)
      (fun u₁ u₂ hu sm hsm b hb => ?_) hx
    refine GS_ig.tensorProduct_piece_le_of_add_eq GM
      (C := ((GSM.tensorProduct GB).piece w).comap
        (fZ.comp ((TensorProduct.mk R (TensorProduct R (Polynomial R) (AddMonoidAlgebra R M))
          (NatBulkSuperPolynomialAlgebra R d)).flip b)))
      (fun v₁ v₂ hv s hs m hm => ?_) hsm
    change fZ ((s ⊗ₜ[R] m) ⊗ₜ[R] b) ∈ (GSM.tensorProduct GB).piece w
    simp only [fZ]
    rw [← hu]
    refine TauCeti.InternalGrading.tmul_mem_tensorProduct GSM GB ?_ hb
    rw [← hv]
    exact TauCeti.InternalGrading.tmul_mem_tensorProduct GS_ig GM (hzNegPoly_grad v₁ s hs) hm
  have hfZ_J : ∀ n x, x ∈ J n → fZ x ∈ J n := by
    intro n x hx
    change x ∈ (J n).restrictScalars R at hx
    change fZ x ∈ (J n).restrictScalars R
    rw [hJ_eq n] at hx ⊢
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨s, m, b, rfl, hmb⟩
      exact Submodule.subset_span ⟨zNegPoly s, m, b, rfl, hmb⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu
  exact algCatEqTransportLinearMap hA_eq
    (liftQuotientCompletionMap qdata (fun _ _ => rfl) fZ hfZ_grad hfZ_J)



end HodgeAtoms
