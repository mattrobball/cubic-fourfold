module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api


public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

variable {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']

/-- The loop pullback is the coefficientwise extension of the Borel pullback. -/
theorem borelLoopPullback_eq_borelLoopMap (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (p : BorelLoopCohomologyRing Y' ℂ) :
    borelLoopPullback (R := ℂ) f hf p =
      borelLoopMap (borelCohomologyRingPullback (R := ℂ) f hf).toLinearMap p := by
  apply Polynomial.ext
  intro n
  rw [borelLoopPullback_apply, Polynomial.coeff_map, borelLoopMap_coeff]
  rfl

/-- The localized pullback of a denominator-one loop is the denominator-one
image of the loop pullback. -/
theorem localizedBorelPullback_borelLoopToRational (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (p : BorelLoopCohomologyRing Y' ℂ) :
    localizedBorelPullback (R := ℂ) f hf (borelLoopToRational Y' p) =
      borelLoopToRational Y (borelLoopPullback (R := ℂ) f hf p) := by
  have h1 : borelLoopToRational Y' p =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p :=
    borelLoopToRational_apply Y' p
  rw [h1]
  have h2 := congrFun (localizedBorelPullback_eq_lTensor (R := ℂ) f hf)
    ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p)
  rw [h2, borelLoopToRational_apply]
  rfl

/-- The Borel pullback along an equivariant map preserves homogeneous
components. -/
theorem borelCohomologyRingPullback_of_component (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (a : BorelCohomologyRing Y' ℂ) (k : ℕ) (hk : ∀ j ≠ k, a j = 0) :
    ∀ j ≠ k, (borelCohomologyRingPullback (R := ℂ) f hf a) j = 0 := by
  classical
  have hdecomp : a = ∑ m ∈ a.support, DirectSum.of _ m (a m) :=
    (DirectSum.sum_support_of _).symm
  intro j hj
  rw [hdecomp, map_sum, DFinsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro m hm
  have hm0 : a m ≠ 0 := DFinsupp.mem_support_iff.mp hm
  have hmk : m = k := by
    by_contra hne
    exact hm0 (hk m hne)
  subst hmk
  show ((borelCohomologyRingPullback (R := ℂ) f hf) (DirectSum.lof ℂ ℕ _ m (a m))) j = 0
  rw [borelCohomologyRingPullback_apply_of]
  simp [DirectSum.lof_eq_of, DirectSum.of_apply, show ¬ (m = j) from fun h => hj h.symm]

end HodgeAtoms
