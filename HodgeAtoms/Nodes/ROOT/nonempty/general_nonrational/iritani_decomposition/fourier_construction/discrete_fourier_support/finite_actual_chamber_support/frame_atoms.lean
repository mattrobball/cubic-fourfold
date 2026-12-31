module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.loop_degree
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.degree_two_central
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.RingTheory.GradedAlgebra.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

variable {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]

/-- A Borel class is concentrated in cohomological degree `d` when every other
component vanishes. -/
def PureDegree (d : ℕ) (x : BorelCohomologyRing Z ℂ) : Prop :=
  ∀ q, q ≠ d → x q = 0

/-- A class written as the inclusion of one component is concentrated in that degree. -/
theorem pureDegree_of_eq_of {n : ℕ} {x : BorelCohomologyRing Z ℂ}
    {c : borelCohomology (ModuleCat.of ℂ ℂ) Z n}
    (hx : x = DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) n c) :
    PureDegree n x := by
  intro q hq
  rw [hx]
  exact DirectSum.of_eq_of_ne _ _ _ hq

/-- A power of the equivariant parameter times a class concentrated in degree `d` is
concentrated in degree `d + 2e`. -/
theorem borelLambda_pow_mul_pureDegree {d : ℕ} {x : BorelCohomologyRing Z ℂ}
    (hx : PureDegree d x) (e : ℕ) :
    PureDegree (d + 2 * e) ((borelLambda Z ℂ) ^ e * x) := by
  obtain ⟨a, ha⟩ := borelLambda_pow_mul_component Z x d hx e
  exact pureDegree_of_eq_of ha

/-- The monomial of the equivariant parameter acts on Borel cohomology as multiplication by
the corresponding power of the equivariant parameter. -/
theorem atom_smul (s : Polynomial ℂ) (h : BorelCohomologyRing Z ℂ) :
    letI : Module (Polynomial ℂ) (BorelCohomologyRing Z ℂ) :=
      Module.compHom (BorelCohomologyRing Z ℂ)
        (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)).toRingHom
    s • h = Polynomial.aeval (borelLambda Z ℂ) s * h := rfl

/-- The monomial of the equivariant parameter in degree `e` acts as multiplication by the
`e`-th power of the equivariant parameter. -/
theorem atom_pow_smul_eq_mul (e : ℕ) (h : BorelCohomologyRing Z ℂ) :
    letI : Module (Polynomial ℂ) (BorelCohomologyRing Z ℂ) :=
      Module.compHom (BorelCohomologyRing Z ℂ)
        (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)).toRingHom
    (Polynomial.X : Polynomial ℂ) ^ e • h = borelLambda Z ℂ ^ e * h := by
  rw [atom_smul, map_pow, Polynomial.aeval_X]

/-- The frame atom: the `e`-th power of the equivariant parameter times a basis element,
viewed as an element of Borel cohomology. -/
def frameAtom (basis : Fin N → BorelCohomologyRing Z ℂ) (a : Fin N) (e : ℕ) :
    BorelCohomologyRing Z ℂ :=
  borelLambda Z ℂ ^ e * basis a

/-- The frame atom has cohomological degree `degree a + 2e` when the basis elements are
homogeneous of the given degrees. -/
theorem frameAtom_pureDegree {N : ℕ} (basis : Fin N → BorelCohomologyRing Z ℂ)
    (degree : Fin N → ℕ)
    (hb : ∀ j q, q ≠ degree j → (basis j) q = 0) (a : Fin N) (e : ℕ) :
    PureDegree (degree a + 2 * e) (frameAtom basis a e) :=
  borelLambda_pow_mul_pureDegree (hb a) e

end HodgeAtoms
