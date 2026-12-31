module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_lambda_translate
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterNormalChernClasses_exists_unique
import HodgeAtoms.Nodes.«def».iritani.master_fixed_divisor_euler_classes.clause6_infinity
import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback.center_restriction
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_z.loop_algebra
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_z.normal_factor
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.infinity_component
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.push
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.translate_rational

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Euler restriction for the special component: restricting the first
component of `masterBorelSupportGysin` (Gysin pushforward from `X̃`) back to
`X̃` is multiplication by `λ − [D]`. -/
theorem masterBorelSupportGysin_special_restriction
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (masterBlowup X.over I)
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    let push := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
    let ρ := masterBorelRestriction (R := ℂ) X.over I g
    ∀ q : BorelCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ,
      (ρ (push.1 q)).2.2 =
        (borelLambda _ ℂ - ordinaryToBorelCohomology _ (fun t x => rfl)
          (DirectSum.lof ℂ ℕ _ 2 (masterExceptionalDivisorClass X.over I g))) * q := by
  have : IsIntegral X.over.left := X.isIntegral
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  exact (masterBorelSupportRestrictions X.over I r hr hcodim g).1

/-- Euler restriction for the infinity component: restricting the second
component of `masterBorelSupportGysin` (Gysin pushforward from `X`) back to
`X` is multiplication by `−λ`. -/
theorem masterBorelSupportGysin_infinity_restriction
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (masterBlowup X.over I)
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    let push := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
    let ρ := masterBorelRestriction (R := ℂ) X.over I g
    ∀ q : BorelCohomologyRing (ComplexPoint X.over) ℂ,
      (ρ (push.2.1 q)).1 = (-(borelLambda _ ℂ)) * q := by
  have : IsIntegral X.over.left := X.isIntegral
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  exact masterBorelSupportGysin_snd_fst_restriction_eq_neg_lambda_mul X.over I r hr hcodim g

/-- The `Z`-multiplier identity for the exceptional leading term: with
`multZ(−1) = factorZNeg 0 · (factorZPos 1)⁻¹` the multiplier of the inverse
shift on the centre component, stated multiplied out as
`(factorZPos 1) · (push22(τγ))|_Z = factorZNeg 0 · τ((exc γ))|_Z` in the
localized Borel loop ring of `Z`, where `τ = e^{z∂λ}` (polynomial form on
the right of the first factor, localized translation in the second), `exc`
is `masterBorelExceptionalGysinPullback`, and restrictions are the
components of `masterBorelRestrictionHom` applied after `borelLoopToRational`. -/
theorem exceptionalZRestriction_multiplier
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (masterBlowup X.over I)
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    let W := masterBlowup X.over I
    let F := ComplexPoint W
    let push := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
    let exc := masterBorelExceptionalGysinPullback X.over
      ⟨inferInstance, inferInstance⟩ I r hr hcodim g h
    let restrictionHom := masterBorelRestrictionHom X.over I g
    let factorZNeg0 : Subring.center
        (LocalizedBorelLoopCohomology (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) :=
      (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g 0).2.1.choose_spec.unit
    let factorZPos1 : Subring.center
        (LocalizedBorelLoopCohomology (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) :=
      (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g 1).2.2.1.choose_spec.unit
    ∀ gam : BorelLoopCohomologyRing
        (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ,
      (factorZPos1 : LocalizedBorelLoopCohomology
          (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) *
        (restrictionHom (borelLoopToRational F
          (borelLoopMap push.2.2 (borelLoopLambdaTranslate _ (fun t x => rfl) gam)))).2.1 =
      (factorZNeg0 : LocalizedBorelLoopCohomology
          (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) *
        localizedBorelTranslate _ (fun t x => rfl) (-1)
          ((restrictionHom (borelLoopToRational F
            (borelLoopMap exc gam)))).2.1 := by
  have : IsIntegral X.over.left := X.isIntegral
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  intro W F push exc restrictionHom factorZNeg0 factorZPos1 gam
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X.over I)
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  let ρZ := ((AlgHom.fst ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp
    (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap
  have hR : ∀ p : BorelLoopCohomologyRing (ComplexPoint (masterBlowup X.over I)) ℂ,
      (masterBorelRestrictionHom X.over I g
        (borelLoopToRational (ComplexPoint (masterBlowup X.over I)) p)).2.1 =
        borelLoopToRational (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (borelLoopMap ρZ p) :=
    fun p => congrArg (fun t => t.2.1) (masterBorelRestrictionHom_borelLoopToRational X I g p)
  have h5 : ∀ a : BorelCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ, ρZ (push.2.2 a) =
      (∑ a : Fin (r + 1), ordinaryToBorelCohomology (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun _ _ => rfl)
        ((masterNormalChernClasses_exists_unique X.over I r hr hcodim g).exists.choose a) *
          (-borelLambda (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) ^ (r - a.val)) * a :=
    (masterBorelSupportRestrictions X.over I r hr hcodim g).2.2.2.2.1
  have hexc : ∀ a : BorelCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ, ρZ (exc a) = borelLambda (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ * a :=
    masterBorelExceptionalGysinPullback_center_restriction X I r hr hcodim g h
  have hL := (hR (borelLoopMap push.2.2
      (borelLoopLambdaTranslate (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun t x => rfl) gam))).trans
    (congrArg (borelLoopToRational (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) (borelLoopMap_push_eq_mul ρZ push.2.2 _ h5
      (borelLoopLambdaTranslate (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun t x => rfl) gam)))
  have hE := (hR (borelLoopMap exc gam)).trans
    (congrArg (borelLoopToRational (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) (borelLoopMap_push_eq_mul ρZ exc _ hexc gam))
  have hpos := masterNormalFactors_zPos_one X.over I r hr hcodim g
  have hneg := masterNormalFactors_zNeg_zero X.over I r hr hcodim g
  refine (congrArg₂ (fun x y => x * y) hpos hL).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun x y => x * y) hneg
    ((congrArg (localizedBorelTranslate (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun t x => rfl) (-1)) hE).trans
      (borelLoopToRational_localizedBorelTranslate_neg_one _ (fun t x => rfl) _))).symm
  exact borelLoopToRational_euler_translate _ (fun t x => rfl) r _ gam

end HodgeAtoms
