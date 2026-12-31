module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import Mathlib.Algebra.Ring.Subring.Basic
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier.two_factor_shift
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.exists
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.unit_shift
import HodgeAtoms.Nodes.«def».iritani.shift_rule_int
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique

public section

namespace HodgeAtoms

/-- The shift by any cocharacter `b` on the centre. The restriction of the shift to the centre is
the translate by `b` times the two Chern multipliers of the normal bundle; it moves the centre
Gaussians of the expansion by `b (r - 1)`. -/
@[blueprint "center_inverse_lambda_expansion.int_shift"]
theorem centerInverseLambdaExpansion_intShift (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    ∀ (r : ℕ) (hr : 2 ≤ r) (c : Fin (r + 1) → OrdinaryCohomologyRing F ℂ) (_ : c 0 = 1)
      (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (_ : ∀ i, (ch i).val = LaurentPolynomial.C (c i.succ))
      (uNeg uPos : ℤ → (Subring.center B)ˣ)
      (_ : ∀ a, (uNeg a).1.1 = masterNormalFactorZNeg F r c a)
      (_ : (uPos 0).1.1 = localizedLambda F)
      (_ : ∀ a k, localizedBorelTranslate F (fun _ _ => rfl) a (uNeg k).1.1 = (uNeg (k + a)).1.1)
      (_ : ∀ a k, localizedBorelTranslate F (fun _ _ => rfl) a (uPos k).1.1 = (uPos (k - a)).1.1)
      (b : ℤ) (y : B) (e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (_ : CenterInverseLambdaExpansion F y e),
      ∃ e' : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        CenterInverseLambdaExpansion F
          ((iritaniChernMultiplier (R := Subring.center B) uNeg b *
              iritaniChernMultiplier (R := Subring.center B) uPos (-b)).1.1 *
            localizedBorelTranslate F (fun _ _ => rfl) b y) e' ∧
        ∀ (j : Fin (r - 1)) (m : ℤ),
          (cohomologicalCenterChernGaussian F r hr j ch e').coeff (m + b * ((r : ℤ) - 1)) =
            (cohomologicalCenterChernGaussian F r hr j ch e).coeff m := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B r hr c hc ch hch uNeg uPos hNeg hPos htNeg htPos b y e he
  have hspec := trivialActionLocalizedHom_spec F (fun _ _ => rfl)
  obtain ⟨hS0, hS1, hS⟩ := iritaniChernMultiplier_twoFactor_shift (B := B)
    (fun a => (localizedBorelTranslate F (fun _ _ => rfl) a).toRingEquiv.toRingHom)
    hspec.2.2.2.1 hspec.2.2.2.2.1 uNeg uPos htNeg htPos
  obtain ⟨e', he', hG⟩ := shift_rule_int (CenterInverseLambdaExpansion F)
    (exists_centerInverseLambdaExpansion F) (centerInverseLambdaExpansion_unique F)
    (fun (b : ℤ) (y : B) => (iritaniChernMultiplier (R := Subring.center B) uNeg b *
        iritaniChernMultiplier (R := Subring.center B) uPos (-b)).1.1 *
      (localizedBorelTranslate F (fun _ _ => rfl) b).toRingEquiv.toRingHom y) hS0 hS1
    (fun e m => fun j : Fin (r - 1) => (cohomologicalCenterChernGaussian F r hr j ch e).coeff m)
    ((r : ℤ) - 1) (fun y e he => by
      obtain ⟨e', he', h⟩ := centerInverseLambdaExpansion_unitShift F r hr c hc ch hch y _
        ((congrArg (· * _) (hNeg 1).symm).trans ((hS y).trans (congrArg (· * _) hPos))) e he
      exact ⟨e', he', fun m => funext fun j => h j m⟩) b y e he
  exact ⟨e', he', fun j m => congrFun (hG m) j⟩

end HodgeAtoms
