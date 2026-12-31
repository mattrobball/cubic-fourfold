module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
public import Mathlib.Algebra.MvPolynomial.Eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.MvPolynomial
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped IsMulCommutative

namespace HodgeAtoms.Stack

universe u

/-- The degree-`j` operation `P(c_1(F), …, c_r(F)) : CH_m(Y)_ℚ → CH_{m - j}(Y)_ℚ` attached to a
rational polynomial `P` in `r` variables. The Chern operations of `F` commute, so `P` is evaluated
in the commutative subalgebra they generate inside the endomorphisms of `⨁_m CH_m(Y)_ℚ` (the
variable `i : Fin r` goes to `c_{i + 1}(F)`), and the component from `CH_m(Y)_ℚ` to
`CH_{m - j}(Y)_ℚ` is taken. -/
@[blueprint "chern_polynomial_operation"]
def chernPolynomialOperation
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (P : MvPolynomial (Fin r) ℚ) (j : ℕ) (m : ℤ) :
    rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (j : ℤ)) :=
  let c : Fin r → Module.End ℚ (DirectSum ℤ fun d => rationalChowGroup Y.X d) :=
    fun i => chernOperationTotal Y hY F r hF (i + 1)
  have : IsMulCommutative (Algebra.adjoin ℚ (Set.range c)) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute Y hY F F r r hF hF (a + 1) (b + 1)
  (DirectSum.component ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))).comp
    (((MvPolynomial.aeval (fun i : Fin r =>
        (⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range c))) P :
          Algebra.adjoin ℚ (Set.range c)) :
        Module.End ℚ (DirectSum ℤ fun d => rationalChowGroup Y.X d)).comp
      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m))

end HodgeAtoms.Stack
