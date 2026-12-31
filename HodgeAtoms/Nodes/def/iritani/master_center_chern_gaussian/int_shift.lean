module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import Mathlib.Algebra.Ring.Subring.Basic
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.bundle_shift
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.translate

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- The shift operators on the centre of the master blowup. If `y` has the expansion `e` in
`1 / λ`, then the restriction to `Z` of its shift by the cocharacter `b` has an expansion `e'`, and
for every branch the centre Gaussian of `e'` is that of `e`, moved by `b (r - 1)`. -/
@[blueprint "master_center_chern_gaussian_int_shift"]
theorem masterCenterChernGaussian_intShift (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over (Spec (CommRingCat.of ℂ))),
      ModObj G.X (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))))}
    (g : degenerationGeometry X.over I model) :
    let F := ComplexPoint Z[X.over,I]
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    ∀ (c : Fin (r + 1) → OrdinaryCohomologyRing F ℂ)
      (_ : ∀ i, c i = algebraicBundleChernClass (masterCenterNormalData X I r hr codimension).1.over r
        (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 ℂ
        (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)))
      (uNeg uPos : ℤ → (Subring.center B)ˣ)
      (_ : ∀ k, (uNeg k).1.1 = masterNormalFactorZNeg F r c k)
      (_ : ∀ k, (uPos k).1.1 = masterNormalFactorZPos X.over I k)
      (b : ℤ) (y : B) (e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (_ : CenterInverseLambdaExpansion F y e),
      ∃ e' : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        CenterInverseLambdaExpansion F
          ((iritaniChernMultiplier (R := Subring.center B) uNeg b *
              iritaniChernMultiplier (R := Subring.center B) uPos (-b)).1.1 *
            localizedBorelTranslate F (fun _ _ => rfl) b y) e' ∧
        ∀ (j : Fin (r - 1)) (m : ℤ),
          (masterCenterChernGaussian X I r hr codimension j e').coeff (m + b * ((r : ℤ) - 1)) =
            (masterCenterChernGaussian X I r hr codimension j e).coeff m := by
  intro F
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B c hc uNeg uPos hNeg hPos b y e he
  have ht (a k : ℤ) := masterNormalFactors_translate X.over I g a k
  have h0 : (uPos 0).1.1 = localizedLambda F :=
    (hPos 0).trans (by rw [masterNormalFactorZPos_def, Int.cast_zero, zero_smul, add_zero])
  have htNeg (a k : ℤ) : localizedBorelTranslate F (fun _ _ => rfl) a (uNeg k).1.1 =
      (uNeg (k + a)).1.1 := by
    rw [hNeg, hNeg]
    exact (ht a k).2.2.1 r c
  have htPos (a k : ℤ) : localizedBorelTranslate F (fun _ _ => rfl) a (uPos k).1.1 =
      (uPos (k - a)).1.1 := by
    rw [hPos, hPos]
    exact (ht a k).2.1
  obtain ⟨e', he', hG⟩ := centerInverseLambdaExpansion_bundleShift
    (masterCenterNormalData X I r hr codimension).1.over r hr
    (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 c hc uNeg uPos hNeg h0 htNeg htPos
    b y e he
  refine ⟨e', he', fun j m => ?_⟩
  have h1 := congrFun (congrArg HahnSeries.coeff
    (masterCenterChernGaussian_def X I r hr codimension j e')) (m + b * ((r : ℤ) - 1))
  have h2 := congrFun (congrArg HahnSeries.coeff
    (masterCenterChernGaussian_def X I r hr codimension j e)) m
  exact h1.trans ((hG j m).trans h2.symm)

end HodgeAtoms
