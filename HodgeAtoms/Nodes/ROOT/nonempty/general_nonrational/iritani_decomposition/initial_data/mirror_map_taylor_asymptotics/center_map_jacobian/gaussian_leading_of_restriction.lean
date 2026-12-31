module

public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.linear_term
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.parameters
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.leading_term
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.monomial
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.mul
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.constant_loop

/-!
# The center Gaussian of the linear class-zero term of the dressed series
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- A complex linear map commutes with the finite sums of polynomial coordinates. -/
private theorem map_finsupp_polynomial_sum {ν V V' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (ρ : V →+ V') (hρ : ∀ (a : ℂ) x, ρ (a • x) = a • ρ x)
    (w : ν →₀ Polynomial ℂ) (f : ν → ℕ → V) :
    (w.sum fun i p => p.sum fun n a => a • ρ (f i n)) =
      ρ (w.sum fun i p => p.sum fun n a => a • f i n) := by
  simp only [Finsupp.sum, Polynomial.sum, map_sum, hρ]

/-- If `z x = φ λ ^ n` on a fixed component, with `φ` an ordinary class, then `x` has at
`1 / λ = 0` the expansion with the single term `φ z⁻¹` at the power `-n`. -/
theorem centerInverseLambdaExpansion_of_z_mul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (x : LocalizedBorelLoopCohomology F ℂ) (φ : OrdinaryCohomologyRing F ℂ) (n : ℕ),
      localizedZ F * x = embedOrdinaryToLocalized F φ * localizedLambda F ^ n →
      CenterInverseLambdaExpansion F x
        (HahnSeries.single (-(n : ℤ)) (LaurentPolynomial.T (-1) * LaurentPolynomial.C φ)) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro x φ n hx
  have hz : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T (-1)) * localizedZ F = 1 := by
    have h1 := (fixedDivisorBorelLaurentEvaluation_spec F).2.2 1
    rw [pow_one, Nat.cast_one] at h1
    rw [localizedZ_def, ← h1, ← map_mul, ← LaurentPolynomial.T_add]
    simp
  have h := centerInverseLambdaExpansion_laurent_mul F (LaurentPolynomial.T (-1)) _ _
    (HahnSeries.single (-(n : ℤ)) (LaurentPolynomial.T (-1) * LaurentPolynomial.C φ))
    (fun k => by
      by_cases hk : k = -(n : ℤ)
      · subst hk
        rw [HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
      · rw [HahnSeries.coeff_single_of_ne hk, HahnSeries.coeff_single_of_ne hk, mul_zero])
    (centerInverseLambdaExpansion_monomial F φ n)
  rwa [← hx, ← mul_assoc, hz, one_mul] at h

/-- The coefficient of `z⁻¹ φ` at loop exponent `-1` is `φ`. -/
private theorem smul_T_mul_C_coeff {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) (a : A) :
    (c • (LaurentPolynomial.T (-1) * LaurentPolynomial.C a : LaurentPolynomial A)).coeff (-1) =
      c • a := by
  rw [(LaurentPolynomial.commute_T (-1) _).eq, ← LaurentPolynomial.single_eq_C_mul_T]
  change c • (AddMonoidAlgebra.single (-1 : ℤ) a : LaurentPolynomial A).coeff (-1) = c • a
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

open scoped Classical in
/-- Let `c` be an equivariant class whose restriction to the center is `φ λ ^ n` with `φ` an
ordinary class. The combination of the center restrictions of the linear class-zero coefficients of
the dressed series of the unit with the frame coordinates of `c` has an expansion at `1 / λ = 0`
whose center Chern Gaussian on branch `j` vanishes below the exponent `-n` and has at `-n`, at loop
exponent `-1`, the coefficient `lambdaPhase r j ^ n • φ`. -/
theorem centerGaussianLeading_of_restriction
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
    letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ f, MasterFourierDressedSeries X I g N b degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f →
        ∀ (c : H) (φ : OrdinaryCohomologyRing FZ ℂ) (n : ℕ),
          (masterBorelRestriction (R := ℂ) X.over I g c).2.1 =
            ordinaryToBorelCohomology FZ (fun _ _ => rfl) φ * borelLambda FZ ℂ ^ n →
          ∀ j : Fin (r - 1),
            ∃ s : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ)),
              CenterInverseLambdaExpansion FZ
                ((b.repr c).sum fun i p => p.sum fun n a =>
                  a • (masterBorelRestrictionHom X.over I g
                    (f 0 (Finsupp.single (i, n) (1 : ℕ) : J →₀ ℕ))).2.1) s ∧
              (∀ k : ℤ, k < -(n : ℤ) →
                (masterCenterChernGaussian X I r hr codimension j s).coeff k = 0) ∧
              ((masterCenterChernGaussian X I r hr codimension j s).coeff (-(n : ℤ))).coeff (-1) =
                lambdaPhase r j.val ^ n • φ := by
  dsimp only
  intro b one degree hb1 hdeg f hf c φ n hc j
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ _)
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul _
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  have hone : degree one % 2 = 0 := by
    rw [borelFrame_unit_degree_eq_zero (ComplexPoint W[X.over,I]) b one degree hb1 hdeg]
  let R := masterBorelRestrictionHom X.over I g
  let ρ : LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ →+
      LocalizedBorelLoopCohomology (ComplexPoint Z[X.over,I]) ℂ :=
    ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _)).comp R.toRingHom.toAddMonoidHom
  have hρ : ∀ (a : ℂ) x, ρ (a • x) = a • ρ x := fun a x =>
    congrArg (fun y => y.2.1) (LinearMap.map_smul_of_tower R.toLinearMap a x)
  have hρz : ∀ x, ρ (localizedZ (ComplexPoint W[X.over,I]) * x) =
      localizedZ (ComplexPoint Z[X.over,I]) * ρ x := fun x => by
    have h := congrArg (fun y => y.2.1) ((masterBorelRestrictionHom_affine_mul X I g).2 1 0 x)
    simp only [one_smul, add_zero, map_zero, Prod.snd_zero, Prod.fst_zero] at h
    exact h
  have hsum := masterFourierDressedSeries_z_mul_linear_combination X I g N b one degree hb1 hone f hf c
  have hcomb := map_finsupp_polynomial_sum ρ hρ (b.repr c)
    fun i n => f 0 (Finsupp.single (toLex (i, n)) (1 : ℕ))
  have hz : localizedZ (ComplexPoint Z[X.over,I]) *
      ((b.repr c).sum fun i p => p.sum fun n a =>
        a • ρ (f 0 (Finsupp.single (toLex (i, n)) (1 : ℕ)))) =
      embedOrdinaryToLocalized (ComplexPoint Z[X.over,I]) φ *
        localizedLambda (ComplexPoint Z[X.over,I]) ^ n := by
    rw [hcomb, ← hρz, localizedZ_def, hsum,
      ← borelLoopToRational_apply (ComplexPoint W[X.over,I]) (Polynomial.C c)]
    exact masterBorelRestrictionHom_constant_center X I g c φ n hc
  refine ⟨_, centerInverseLambdaExpansion_of_z_mul (ComplexPoint Z[X.over,I]) _ φ n hz, ?_⟩
  generalize hs : (HahnSeries.single (-(n : ℤ)) (LaurentPolynomial.T (-1) * LaurentPolynomial.C φ) :
    LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ))) = s
  have hlow : ∀ k < -(n : ℤ), s.coeff k = 0 := fun k hk => by
    rw [← hs, HahnSeries.coeff_single_of_ne hk.ne]
  refine ⟨fun k hk => (congrArg (fun s => s.coeff k)
    (masterCenterChernGaussian_def X I r hr codimension j s)).trans
    ((cohomologicalCenterChernGaussian_leading_term
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)
      r hr j _ n s hlow).1 k hk), ?_⟩
  refine (congrArg (fun p => p.coeff (-1)) ((congrArg (fun s => s.coeff (-(n : ℤ)))
    (masterCenterChernGaussian_def X I r hr codimension j s)).trans
    (cohomologicalCenterChernGaussian_leading_term
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)
      r hr j _ n s hlow).2)).trans ?_
  rw [← hs, HahnSeries.coeff_single_same]
  exact smul_T_mul_C_coeff _ φ

end HodgeAtoms
