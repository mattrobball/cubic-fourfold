module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicTopology.CechNerve
import Mathlib.Tactic.FinCases

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

/-- A pair of projections followed by a monomorphism still separates maps to the
second fibre power. -/
theorem schemePowerTwo_mono {S P : Scheme.{0}} (Y : Over S)
    (p : P ⟶ S) (i : Y.left ⟶ P) [Mono i]
    (i₂ : (schemePower Y 2).left ⟶ pullback p p)
    (h₀ : i₂ ≫ pullback.fst p p = WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ i)
    (h₁ : i₂ ≫ pullback.snd p p = WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ i) :
    Mono i₂ := by
  constructor
  intro Z a b hab
  apply Stacks.CategoryTheory.Limits.WidePullback.hom_ext_of_π
    (arrows := fun _ : Fin 2 => Y.hom) a b
  intro k
  have component (π : (schemePower Y 2).left ⟶ Y.left) (d : pullback p p ⟶ P)
      (hd : i₂ ≫ d = π ≫ i) : a ≫ π = b ≫ π := by
    apply (cancel_mono i).mp
    calc
      (a ≫ π) ≫ i = a ≫ π ≫ i := Category.assoc _ _ _
      _ = a ≫ i₂ ≫ d := congrArg (a ≫ ·) hd.symm
      _ = (a ≫ i₂) ≫ d := (Category.assoc _ _ _).symm
      _ = (b ≫ i₂) ≫ d := congrArg (· ≫ d) hab
      _ = b ≫ i₂ ≫ d := Category.assoc _ _ _
      _ = b ≫ π ≫ i := congrArg (b ≫ ·) hd
      _ = (b ≫ π) ≫ i := (Category.assoc _ _ _).symm
  fin_cases k
  · exact component _ _ h₀
  · exact component _ _ h₁

end HodgeAtoms
