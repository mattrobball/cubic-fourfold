module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api
import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree.api

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

local notation "L" => LocalizedBorelLoopCohomology Y ℂ
local notation "P" => BorelLoopCohomologyRing Y ℂ
local notation "LGrading" =>
  (⟨localizedBorelLoopDegree Y ℂ, localizedBorelLoopDegree_isInternal Y ℂ⟩ :
    TauCeti.InternalGrading ℂ L ℤ)
/-- The denominator-one map of polynomial Borel loops into the rational loop module
commutes with complex scalars. -/
@[blueprint "borel_loop_localization_smul"]
theorem borelLoopLocalization_smul (c : ℂ) (p : P) :
    ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] (c • p) : L) =
      c • ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p : L) :=
  TensorProduct.tmul_smul c _ p

/-- Insert a polynomial Borel loop into its homogeneous parameter localization
with denominator one. -/
@[blueprint "borel_loop_to_rational"]
def borelLoopToRational : P →ₗ[ℂ] L where
  toFun p := (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p
  map_add' _ _ := by rw [TensorProduct.tmul_add]
  map_smul' := borelLoopLocalization_smul Y


/-- The polynomial-loop map into the homogeneous parameter localization preserves the
cohomological grading, since its denominator is 1. -/
@[blueprint "borel_loop_localization_preserves_degree"]
theorem borelLoopLocalization_preservesDegree :
    ∀ w, (borelLoopIntegerGrading Y).piece w ≤ ((LGrading).piece w).comap (borelLoopToRational Y) := by
  intro w p hp
  have hp' : p ∈ borelLoopIntegerDegree Y w := by
    rw [← borelLoopIntegerGrading_piece Y w]
    exact hp
  have hcoeff := (mem_borelLoopIntegerDegree_iff Y w p).mp hp'
  change borelLoopToRational Y p ∈ localizedBorelLoopDegree Y ℂ w
  by_cases hw : 0 ≤ w
  · have hnat : p ∈ borelLoopGrading Y w.toNat := by
      apply (mem_borelLoopGrading_iff Y w.toNat p).2
      intro n k hne
      apply hcoeff n k
      have hcast := Int.toNat_of_nonneg hw
      omega
    have hloc := localizedBorelLoopDegree_one Y ℂ w.toNat p hnat
    rw [Int.toNat_of_nonneg hw] at hloc
    exact hloc
  · have hpzero : p = 0 := by
      apply Polynomial.ext
      intro n
      apply DirectSum.ext
      intro k
      rw [Polynomial.coeff_zero, DirectSum.zero_apply]
      apply hcoeff n k
      omega
    rw [hpzero, map_zero]
    exact (localizedBorelLoopDegree Y ℂ w).zero_mem

variable (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (weight : M →+ ℝ)
  (degree : {a : ℕ // 0 < a} → ℕ)

/-- The inclusion of the positive polynomial-loop lattice into the rational completion,
localizing each Borel loop coefficient in the homogeneous parameters. -/
@[blueprint "rational_bulk_lattice_inclusion"]
def rationalBulkLatticeInclusion :
    gradedNovikovBulkCompletion ℂ P (borelLoopIntegerGrading Y) M degM weight degree →ₗ[ℂ]
      gradedNovikovBulkCompletion ℂ L LGrading M degM weight degree :=
  gradedNovikovBulkMap (borelLoopIntegerGrading Y) LGrading M degM weight degree
    (borelLoopToRational Y) (borelLoopLocalization_preservesDegree Y)

end HodgeAtoms
