module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.«def».iritani.master_center_normalized_transform
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
public import HodgeAtoms.Nodes.«def».iritani.iritani_fixed_divisor_pullback
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.mul
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

theorem laurent_T_one_mul_coeff {R : Type*} [Semiring R] (L : LaurentPolynomial R) (p : ℤ) :
    (LaurentPolynomial.T 1 * L).coeff p = L.coeff (p - 1) := by
  classical
  rw [show LaurentPolynomial.T (1 : ℤ) = AddMonoidAlgebra.single (1 : ℤ) (1 : R) from rfl,
    AddMonoidAlgebra.coeff_mul]
  change (Finsupp.single (1 : ℤ) (1 : R)).sum _ = _
  rw [Finsupp.sum_single_index (by simp)]
  have hc : ∀ m₂ : ℤ, ((1 : ℤ) + m₂ = p) ↔ (m₂ = p - 1) := by omega
  simp only [hc]
  rw [Finsupp.sum_ite_eq']
  split_ifs with h
  · rw [one_mul]
  · have hc0 : L.coeff (p - 1) = 0 := by simpa using h
    rw [hc0]

/-- The expansion of `z f` restricted along the inclusion of the center, as a smooth projective
variety, is the expansion of the restriction of `f` to the center, shifted by one power of `z`. -/
theorem centerInverseLambdaExpansion_localizedZ_mul_coeff
    [IsClosedImmersion ((masterCenterNormalData X I r hr codimension).2.1.hom ≫
      g.centerComponent).left] :
    letI : IsProjective (masterBlowup X.over I).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X (masterBlowup X.over I) := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      complexPoint_continuousSMul (masterBlowup X.over I)
    let Z : SmoothProjectiveComplexVariety := (masterCenterNormalData X I r hr codimension).1
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
    letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
    letI : MulAction ℂˣ (ComplexPoint Z.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z.over)
    let iZ : Z.over ⟶ masterBlowup X.over I :=
      (masterCenterNormalData X I r hr codimension).2.1.hom ≫ g.centerComponent
    ∀ (hi : ∀ (t : ℂˣ) (q : ComplexPoint Z.over),
        Point.continuousMap iZ (t • q) = t • Point.continuousMap iZ q)
      (f : LocalizedBorelLoopCohomology (ComplexPoint (masterBlowup X.over I)) ℂ)
      (e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ)))
      (s : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ))),
      CenterInverseLambdaExpansion (ComplexPoint Z.over)
        (localizedBorelPullback (Point.continuousMap iZ) hi
          (localizedZ (ComplexPoint (masterBlowup X.over I)) * f)) e →
      CenterInverseLambdaExpansion FZ (masterBorelRestrictionHom X.over I g f).2.1 s →
      ∀ k p : ℤ, ((e.coeff k).coeff p : OrdinaryCohomologyRing FZ ℂ) =
        (s.coeff k).coeff (p - 1) := by
  intro cZ cFZ ciZ hi f e s he hs k p
  -- the `letI`s of the statement's telescope, reproduced so typeclass search finds them here too
  letI : IsProjective (masterBlowup X.over I).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X (masterBlowup X.over I) := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    complexPoint_continuousSMul (masterBlowup X.over I)
  letI : MulAction ℂˣ cFZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ cFZ)
  letI : ContinuousSMul ℂˣ cFZ := trivialTorusAction_continuousSMul cFZ
  letI : MulAction ℂˣ (ComplexPoint cZ.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint cZ.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint cZ.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint cZ.over)
  -- pulling back the product `z * f`: `z` goes to `z`, pullback is a ring homomorphism
  have hpull : localizedBorelPullback (Point.continuousMap ciZ) hi
        (localizedZ (ComplexPoint (masterBlowup X.over I)) * f) =
      localizedZ (ComplexPoint cZ.over) *
        localizedBorelPullback (Point.continuousMap ciZ) hi f := by
    rw [map_mul, localizedBorelPullback_localizedZ (Point.continuousMap ciZ) hi]
  -- the second component of `masterBorelRestrictionHom` is the pullback along the center component
  have hcenter : localizedBorelPullback (Point.continuousMap ciZ) hi f =
      (masterBorelRestrictionHom X.over I g f).2.1 := by
    have happ := masterBorelRestrictionHom_apply X.over I g f
    rw [happ]
    exact congrArg (fun h =>
      localizedBorelPullback (R := ℂ) (Point.continuousMap g.centerComponent) h f)
      (Subsingleton.elim _ _)
  rw [hpull] at he
  rw [hcenter] at he
  -- transport `he` from the center variety to the `FZ` notation for the same complex point space
  have heF : CenterInverseLambdaExpansion cFZ
      (localizedZ cFZ * (masterBorelRestrictionHom X.over I g f).2.1) e := he
  -- the fixed-divisor evaluation of `z` is the localized loop parameter
  have hz : fixedDivisorBorelLaurentEvaluation cFZ (LaurentPolynomial.T 1) = localizedZ cFZ := by
    have h := (fixedDivisorBorelLaurentEvaluation_spec cFZ).2.2 1
    rw [Nat.cast_one, pow_one] at h
    exact h.trans (localizedZ_def cFZ).symm
  -- `z * s` is the expansion of `z * (restriction of f)`
  have hExp' : CenterInverseLambdaExpansion cFZ
      (localizedZ cFZ * (masterBorelRestrictionHom X.over I g f).2.1)
      (HahnSeries.single 0 (LaurentPolynomial.T 1) * s) := by
    have h := centerInverseLambdaExpansion_laurent_mul cFZ (LaurentPolynomial.T 1)
      (masterBorelRestrictionHom X.over I g f).2.1 s
      (HahnSeries.single 0 (LaurentPolynomial.T 1) * s)
      (fun n => HahnSeries.coeff_single_zero_mul) hs
    rw [hz] at h
    exact h
  -- the expansion is unique
  have hue : e = HahnSeries.single 0 (LaurentPolynomial.T 1) * s :=
    centerInverseLambdaExpansion_unique cFZ (localizedZ cFZ * (masterBorelRestrictionHom X.over I g f).2.1)
      e (HahnSeries.single 0 (LaurentPolynomial.T 1) * s) heF hExp'
  rw [hue]
  exact (congrArg (fun M => M.coeff p)
    (HahnSeries.coeff_single_zero_mul (r := LaurentPolynomial.T 1) (x := s) (a := k))).trans
    (laurent_T_one_mul_coeff (s.coeff k) p)

end HodgeAtoms
