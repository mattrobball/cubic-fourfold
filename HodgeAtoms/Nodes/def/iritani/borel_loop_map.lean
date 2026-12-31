module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelLoopCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs

public noncomputable section

namespace HodgeAtoms

/-- Coefficientwise extension of a `ℂ`-linear map `L` between Borel cohomology
rings to the loop rings `H^*_T(-; ℂ)[z]`: the `n`-th coefficient of `borelLoopMap L p`
is `L` applied to the `n`-th coefficient of `p`. It is the transport of
`Finsupp.mapRange L` along the identifications of a polynomial with its finitely
supported coefficient family. -/
@[blueprint "borel_loop_map"]
def borelLoopMap {A B : Type} [TopologicalSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    (L : BorelCohomologyRing A ℂ →ₗ[ℂ] BorelCohomologyRing B ℂ)
    (p : BorelLoopCohomologyRing A ℂ) : BorelLoopCohomologyRing B ℂ :=
  (Polynomial.toFinsuppIso _).symm
    (AddMonoidAlgebra.coeffEquiv.symm
      (Finsupp.mapRange L L.map_zero
        (AddMonoidAlgebra.coeffEquiv (Polynomial.toFinsuppIso _ p))))

/-- The `n`-th coefficient of `borelLoopMap L p` is `L` applied to the `n`-th
coefficient of `p`. -/
theorem borelLoopMap_coeff {A B : Type} [TopologicalSpace A] [MulAction ℂˣ A]
    [ContinuousSMul ℂˣ A] [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    (L : BorelCohomologyRing A ℂ →ₗ[ℂ] BorelCohomologyRing B ℂ)
    (p : BorelLoopCohomologyRing A ℂ) (n : ℕ) :
    (borelLoopMap L p).coeff n = L (p.coeff n) := by
  show (Finsupp.mapRange L L.map_zero p.coeff) n = L (p.coeff n)
  rw [Finsupp.mapRange_apply]

/-- If `L` is surjective on Borel cohomology rings, its coefficientwise extension
to loop rings is surjective. -/
theorem borelLoopMap_surjective {A B : Type} [TopologicalSpace A] [MulAction ℂˣ A]
    [ContinuousSMul ℂˣ A] [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    {L : BorelCohomologyRing A ℂ →ₗ[ℂ] BorelCohomologyRing B ℂ}
    (hL : Function.Surjective L) :
    Function.Surjective (borelLoopMap L) := by
  classical
  choose g hg using hL
  let g' : BorelCohomologyRing B ℂ → BorelCohomologyRing A ℂ :=
    fun b => if b = 0 then 0 else g b
  have hg'0 : g' 0 = 0 := if_pos rfl
  have hg' : ∀ b, L (g' b) = b := by
    intro b
    by_cases hb : b = 0
    · simp [g', hb]
    · simp [g', hb, hg b]
  intro q
  refine ⟨(Polynomial.toFinsuppIso _).symm
    (AddMonoidAlgebra.coeffEquiv.symm
      (Finsupp.mapRange g' hg'0
        (AddMonoidAlgebra.coeffEquiv (Polynomial.toFinsuppIso _ q)))), ?_⟩
  apply Polynomial.ext
  intro n
  rw [borelLoopMap_coeff]
  have hcoeff : ((Polynomial.toFinsuppIso _).symm
      (AddMonoidAlgebra.coeffEquiv.symm
        (Finsupp.mapRange g' hg'0
          (AddMonoidAlgebra.coeffEquiv (Polynomial.toFinsuppIso _ q))))).coeff n =
      g' (q.coeff n) := by
    show (Finsupp.mapRange g' hg'0 q.coeff) n = g' (q.coeff n)
    rw [Finsupp.mapRange_apply]
  rw [hcoeff, hg']

/-- Transporting a loop class to its coefficient finsupp along
`AddMonoidAlgebra.coeffEquiv ∘ Polynomial.toFinsuppIso` evaluates at `n` to the
`n`-th polynomial coefficient. -/
theorem borelLoopToFinsupp_apply {A : Type} [TopologicalSpace A] [MulAction ℂˣ A]
    [ContinuousSMul ℂˣ A] (p : BorelLoopCohomologyRing A ℂ) (n : ℕ) :
    (AddMonoidAlgebra.coeffEquiv (Polynomial.toFinsuppIso _ p)) n = p.coeff n :=
  rfl

/-- Transporting a coefficient finsupp back to a loop class along
`(Polynomial.toFinsuppIso _).symm ∘ AddMonoidAlgebra.coeffEquiv.symm` has
`n`-th polynomial coefficient equal to the `n`-th finsupp value. -/
theorem borelLoopOfFinsupp_coeff {A : Type} [TopologicalSpace A] [MulAction ℂˣ A]
    [ContinuousSMul ℂˣ A] (s : ℕ →₀ BorelCohomologyRing A ℂ) (n : ℕ) :
    ((Polynomial.toFinsuppIso _).symm (AddMonoidAlgebra.coeffEquiv.symm s)).coeff n =
      s n :=
  rfl

end HodgeAtoms
