module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized

public noncomputable section

open CategoryTheory MvPolynomial

namespace HodgeAtoms

/-- Evaluate ordinary Laurent coefficients on a fixed component using the
canonical cohomology inclusion and the unit represented by the loop variable. -/
@[blueprint "fixed_divisor_borel_laurent_evaluation"]
def fixedDivisorBorelLaurentEvaluation (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    LaurentPolynomial (OrdinaryCohomologyRing F ℂ) →+* LocalizedBorelLoopCohomology F ℂ := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := private_decl% (trivialTorusAction_continuousSMul F)
  let D := Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}
  let z : D := ⟨X false, Submonoid.subset_closure ⟨X_ne_zero false, 1, isHomogeneous_X ℂ false⟩⟩
  let K := HomogeneousParameterLocalization ℂ
  let B := LocalizedBorelLoopCohomology F ℂ
  let unit : Kˣ := (IsLocalization.map_units (S := K) z).unit
  let powers := ((algebraMap K B).toMonoidHom.comp (Units.coeHom K)).comp (zpowersHom Kˣ unit)
  exact AddMonoidAlgebra.liftNCRingHom (embedOrdinaryToLocalized F).toRingHom powers
    (fun _ n => (Algebra.commutes (R := K) (A := B) ((unit ^ n.toAdd : Kˣ) : K) _).symm)

end HodgeAtoms

end
