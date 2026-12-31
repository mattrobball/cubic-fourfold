module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- In the ordinary cohomology ring the product of a class of degree `p` and a class of
degree `q` is their cup product, placed in any degree `n` with `p + q = n`. -/
theorem ordinaryCohomologyRing_of_mul_of (F : Type) [TopologicalSpace F] {p q n : ℕ}
    (h : p + q = n)
    (a : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p)
    (b : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) :
    ((DirectSum.of (fun d : ℕ => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) d : Type)) p a * DirectSum.of _ q b : OrdinaryCohomologyRing F ℂ)) =
      DirectSum.of (fun d : ℕ => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) d : Type)) n
        ((TopCat.of F).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          p q n h a b) := by
  subst h
  exact (singularCohomologyCupAlgebra (TopCat.of F) ℂ).1 p q a b

/-- A homogeneous class of even degree commutes with every element of the ordinary
cohomology ring. -/
theorem ordinaryCohomologyRing_commute_of_even (F : Type) [TopologicalSpace F] {q : ℕ}
    (hq : Even q)
    (b : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)
    (x : OrdinaryCohomologyRing F ℂ) :
    Commute x (DirectSum.of (fun d : ℕ => ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) d : Type)) q b) := by
  induction x using DirectSum.induction_on with
  | zero => exact Commute.zero_left _
  | add x y hx hy => exact hx.add_left hy
  | of p a =>
    have hcomm := TopCat.singularCup_gradedComm_tensorUnit (C := ModuleCat.{0} ℂ)
      (TopCat.of F) ℂ (μ := (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom)
      (by rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id,
        Category.comp_id]) (p := p) (q := q) (n := p + q) rfl a b
    rw [(hq.mul_left p).neg_one_pow, one_zsmul] at hcomm
    exact (ordinaryCohomologyRing_of_mul_of F rfl a b).trans
      ((congrArg (DirectSum.of (fun d : ℕ => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)) (p + q)) hcomm.symm).trans
        (ordinaryCohomologyRing_of_mul_of F (Nat.add_comm q p) b a).symm)

end HodgeAtoms
