module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.algebraic_bundle_chern_laurent_central
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import Mathlib.Algebra.Ring.Subring.Basic
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.int_shift
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The zeroth Chern class of an algebraic vector bundle is `1`. -/
private theorem algebraicBundleChernClass_zero (Y : Over (Spec (CommRingCat.of ℂ))) (r : ℕ)
    (N : FiniteLocallyFreeSheaf.FixedRank Y.left r) : algebraicBundleChernClass Y r N ℂ 0 = 1 := by
  rw [algebraicBundleChernClass_eq Y r N (exists_topologicalVectorBundleOnPointsAtlas Y r N).some ℂ]
  exact (masterNormalChernClass_spec _ _ _ ℂ).1

/-- The shift operators over the points of a complex scheme with an algebraic vector bundle of rank
`r`. If `y` has the expansion `e` in `1 / λ`, then its shift by the cocharacter `b`, with the normal
factors of the bundle, has an expansion `e'`, and for every branch the Gaussian of `e'` with the
Chern classes of the bundle is that of `e`, moved by `b (r - 1)`. -/
@[blueprint "center_inverse_lambda_expansion.bundle_shift"]
theorem centerInverseLambdaExpansion_bundleShift (Y : Over (Spec (CommRingCat.of ℂ)))
    (r : ℕ) (hr : 2 ≤ r) (N : FiniteLocallyFreeSheaf.FixedRank Y.left r) :
    let F := ComplexPoint Y
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    ∀ (c : Fin (r + 1) → OrdinaryCohomologyRing F ℂ)
      (_ : ∀ i, c i = algebraicBundleChernClass Y r N ℂ
        (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)))
      (uNeg uPos : ℤ → (Subring.center B)ˣ)
      (_ : ∀ a, (uNeg a).1.1 = masterNormalFactorZNeg F r c a)
      (_ : (uPos 0).1.1 = localizedLambda F)
      (_ : ∀ a k, localizedBorelTranslate F (fun _ _ => rfl) a (uNeg k).1.1 = (uNeg (k + a)).1.1)
      (_ : ∀ a k, localizedBorelTranslate F (fun _ _ => rfl) a (uPos k).1.1 = (uPos (k - a)).1.1)
      (b : ℤ) (y : B) (e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (_ : CenterInverseLambdaExpansion F y e),
      let ch (i : Fin r) : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
        ⟨LaurentPolynomial.C (algebraicBundleChernClass Y r N ℂ
            (i.succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))),
          algebraicBundleChernLaurentCentral Y r N i⟩
      ∃ e' : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        CenterInverseLambdaExpansion F
          ((iritaniChernMultiplier (R := Subring.center B) uNeg b *
              iritaniChernMultiplier (R := Subring.center B) uPos (-b)).1.1 *
            localizedBorelTranslate F (fun _ _ => rfl) b y) e' ∧
        ∀ (j : Fin (r - 1)) (m : ℤ),
          (cohomologicalCenterChernGaussian F r hr j ch e').coeff (m + b * ((r : ℤ) - 1)) =
            (cohomologicalCenterChernGaussian F r hr j ch e).coeff m := by
  intro F
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B c hc uNeg uPos hNeg hPos htNeg htPos b y e he ch
  exact centerInverseLambdaExpansion_intShift F r hr c
    ((hc 0).trans (algebraicBundleChernClass_zero Y r N)) ch
    (fun i => congrArg LaurentPolynomial.C (hc i.succ).symm) uNeg uPos hNeg hPos htNeg htPos b y e he

end HodgeAtoms
