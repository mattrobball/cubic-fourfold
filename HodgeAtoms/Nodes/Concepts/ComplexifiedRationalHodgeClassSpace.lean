module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import Mathlib.Algebra.DirectSum.Module

/-!
# Complexified rational Hodge class space

For a topological space `T` and a supplied family `Haa` of complex subspaces of
its degree-`2 * p` complex cohomology, this is the complex linear span in total
complex singular cohomology of the images of rational classes whose coefficient
images lie in the corresponding subspaces, placed in degree `2 * p`.
-/

@[expose] public section

universe u

namespace HodgeAtoms

/-- For a topological space `T` and a supplied family `Haa` of complex
subspaces of its degree-`2 * p` complex cohomology, the complexified rational
class space is the complex linear span in total complex cohomology of the
images of rational classes whose coefficient images lie in `Haa p`, graded in
degree `2 * p`.

On the native singular-cohomology carriers, `Haa p` is
the supplied `(p,p)` Hodge component, and the coefficient maps and degreewise
rational Hodge submodules are the existing `complexCoefficients` and
`Submodule.comap` of `Submodule.restrictScalars` (rational classes whose
coefficient-map image lies in `Haa p`). -/
@[blueprint "change.325d390483a1fff5c226b6a6"]
noncomputable def complexifiedRationalHodgeClassSpace
    (T : Type u) [TopologicalSpace T]
    (Haa : ∀ p : ℕ, Submodule ℂ
      ((TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℂ (ULift.{u} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{u} ℂ)) (2 * p)).obj
        (Opposite.op (TopCat.of T)))) :
    Submodule ℂ (DirectSum ℕ (fun n : ℕ =>
      (TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℂ (ULift.{u} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{u} ℂ)) n).obj
        (Opposite.op (TopCat.of T)))) := by
  let HQ : ℕ → Type u := fun n ↦
    (TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℚ (ULift.{u} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{u} ℚ)) n).obj (Opposite.op (TopCat.of T))
  let HC : ℕ → Type u := fun n ↦
    (TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ (ULift.{u} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{u} ℂ)) n).obj (Opposite.op (TopCat.of T))
  letI : ∀ n, Module ℚ (HC n) := fun n ↦
    Module.compHom (HC n) (algebraMap ℚ ℂ)
  let j : ∀ n, HQ n →ₗ[ℚ] HC n := fun n ↦
    (complexCoefficients T n).1.1
  exact Submodule.span ℂ
    {z | ∃ (p : ℕ) (x : HQ (2 * p)),
      x ∈ ((Haa p).restrictScalars ℚ).comap (j (2 * p)) ∧
      z = DirectSum.lof ℂ ℕ HC (2 * p) (j (2 * p) x)}

end HodgeAtoms
