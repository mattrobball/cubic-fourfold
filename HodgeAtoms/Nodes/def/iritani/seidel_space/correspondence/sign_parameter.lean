module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
import Mathlib.LinearAlgebra.Span.Basic

public section
namespace HodgeAtoms

/-- Polynomial parameters have even degree, so the parity operator commutes with them. -/
theorem torusBorelSign_parameter_mul (ι Y : Type) [Finite ι] [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y]
    (f : MvPolynomial ι ℂ) (a : torusBorelCohomology ι Y) :
    torusBorelSign ι Y ((torusBorelParameterHom ι Y f).val * a) =
      (torusBorelParameterHom ι Y f).val * torusBorelSign ι Y a := by
  let P := (Subalgebra.center ℂ (torusBorelCohomology ι Y)).val.comp
    (torusBorelParameterHom ι Y)
  have pure (w : ℤ) (x : torusBorelCohomology ι Y) (hx : x ∈ torusBorelDegree ι Y w) :
      torusBorelSign ι Y x = ((-1 : ℂ) ^ w) • x := by
    rw [torusBorelDegree_mem_iff] at hx
    apply Subtype.ext
    funext n
    ext j
    change ((torusBorelSign ι Y x).val n) j = (((-1 : ℂ) ^ w) • x.val n) j
    rw [torusBorelSign_apply, DirectSum.smul_apply]
    by_cases h : (j : ℤ) = w
    · rw [← h, zpow_natCast]
    · rw [hx n j h, smul_zero, smul_zero]
  have gen (i : ι) (x : torusBorelCohomology ι Y) :
      torusBorelSign ι Y (P (MvPolynomial.X i) * x) =
        P (MvPolynomial.X i) * torusBorelSign ι Y x := by
    have hi : P (MvPolynomial.X i) ∈ torusBorelDegree ι Y 2 := by
      change (torusBorelParameterHom ι Y (MvPolynomial.X i)).val ∈ _
      rw [torusBorelParameterHom_X]
      exact torusBorelCharacterClass_mem_degree ι Y _ _
    have hx : x ∈ ⨆ w, torusBorelDegree ι Y w := by
      rw [(torusBorelDegree_isInternal ι Y).submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction (torusBorelDegree ι Y)
      (motive := fun y => torusBorelSign ι Y (P (MvPolynomial.X i) * y) =
        P (MvPolynomial.X i) * torusBorelSign ι Y y) hx ?_ ?_ ?_
    · intro w y hy
      rw [pure _ _ (torusBorelDegree_mul_mem ι Y hi hy), pure w y hy,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), mul_smul_comm]
      norm_num
    · rw [mul_zero, map_zero, mul_zero]
    · intro y z hy hz
      rw [mul_add, map_add, hy, hz, map_add, mul_add]
  change torusBorelSign ι Y (P f * a) = P f * torusBorelSign ι Y a
  induction f using MvPolynomial.induction_on generalizing a with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, P.commutes, ← Algebra.smul_def, map_smul,
      ← Algebra.smul_def]
  | add f g hf hg => rw [map_add, add_mul, map_add, hf, hg, add_mul]
  | mul_X f i hf => rw [map_mul P, mul_assoc, hf, gen, mul_assoc]

end HodgeAtoms
