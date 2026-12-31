module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_big_j_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.negative_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixedEulerJTerm_finite_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_moments
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.stage_zero_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_coordinates
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_lower_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_moments
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output.moments.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shift_restrict

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

/-- Only the invertible last-mark caps enter the continuation.
No ambient geometric correlator or duality identity is needed. -/
theorem bigJFixed_moving_moments :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (A : InvertibleSheaf Y.over.left), IsAmple Y.over.left A →
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
      ∀ {J : Type} [LinearOrder J] (degx : J → ℤ) (pos : J → ℕ),
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        let ω := energyOnEffectiveNumericalClasses Y.over.hom A
        let H := CohomologyRing F
        ∀ (heq : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q)
          {N : ℕ},
        let M := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        letI : Module (Polynomial ℂ) M := Module.compHom M (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
        ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) M) (δ : Fin N → ℕ) (bd : Fin N → M),
        let Γ := effectiveNumericalCurveClasses Y.over.hom
        ∀ (t : ∀ n, EulerLoopStage ω degx pos (Fin N →₀ ℂ) n),
        (∀ n, eulerLoopTransition ω degx pos (Fin N →₀ ℂ) n (t (n + 1)) = t n) →
        t 0 = 0 →
        ∀ (n : ℕ), t n ∈ Submodule.span ℂ
          {u | ∃ (k : ℕ) (s : EulerStage ω degx pos n) (v : Fin N →₀ ℂ),
            u = (HahnSeries.single (k : ℤ) s : LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] v} →
        ∀ (restrict : EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ) →ₗ[ℂ]
            EulerStage ω degx pos n ⊗[ℂ] H),
        let E := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
        (∀ s x, restrict (stageBasisCoordinates ω degx pos b n s x) =
          ∑ᶠ l : ℤ, (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
            (Polynomial.toLaurent (E.symm (borelCohomologyRingPullback (R := ℂ)
              (Point.continuousMap i) heq x))).coeff l) →
        let B := EulerStage ω degx pos n ⊗[ℂ] H
        let shift (k : ℤ) := (LinearMap.mulRight ℂ
          (laurentToEulerStage ω degx pos n (LaurentPolynomial.T k))).rTensor H
        ∀ (C : Bool → ∀ m : ℕ, Γ → (Fin m → Fin N) → (Fin m → ℕ) → LaurentPolynomial ℂ), IsBigJFixedPartition Y b C →
        let R := Localization (equivariantChowDenominators.{0} 1)
        -- Evaluate the normalized class on each moving component, retaining
        -- the numerical weight for the change back to the original torus.
        let moment (a : ℤ → B) :=
          ∃ (X : AffineEquivariantDMStack ℂ 1)
            (line : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X)
            (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
            (w : ℂˣ) (cycle : LocalizedEquivariantChow X)
            (push : LocalizedEquivariantChow X →+ B),
            let tχ : Rˣ := (isUnit_algebraMap_characterGenerator hχ).unit
            let charLine := stackFiniteLocallyFree_pullback
              (stackActionQuotientForget T' X.stack X.action).left
              (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm χ)
            let C := Module.End R (LocalizedEquivariantChow X)
            (∀ x, ∀ t : x.base, (line.pullback x).rank t = 1) ∧
            IsNilpotent (localizedEquivariantChernCap X line 1) ∧
            ∀ ψ : Cˣ, ↑ψ = localizedEquivariantChernCap X
                (stackFiniteLocallyFree_tensor line charLine) 1 →
              let u := Units.map (algebraMap R C).toMonoidHom tχ⁻¹ * ψ
              ∀ k : ℤ, shift k (a k) =
                (↑(w ^ (-k - 1)) : ℂ) • push ((↑(u ^ (-k - 1)) : C) cycle)
        ∃ (r : ℕ) (moving : Fin r → ℤ → B),
          (∀ j, moment (moving j)) ∧
          (∀ k : ℤ, k < 0 → bigJFixed_stageOutput (novikovDegree Y) ω degx pos b δ bd n (t n) restrict (C false) (-k-1).toNat =
            ∑ j, moving j k) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  refine fun A ha F i _ {J} _ degx pos => ?_
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro ω H heq N M b δ bd Γ t ht h0 n hp restrict E hr B shift C hpart
  let : Module (Polynomial ℂ) M := Module.compHom M (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  have hs (k : ℤ) (x : B) : shift k (shift (-k) x) = x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s v =>
      simp only [shift, LinearMap.rTensor_tmul, LinearMap.mulRight_apply, mul_assoc,
        ← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
        map_one, mul_one]
  refine bigJFixed_moment_extend shift hs
    (bigJFixed_stageOutput (novikovDegree Y) ω degx pos b δ bd n (t n) restrict (C false)) ?_
  refine bigJFixed_stage_moments (novikovDegree Y) ω degx pos b δ bd
    (map_add (energyOnEffectiveNumericalClasses Y.over.hom A)) t ht h0 n
    ((ampleEnergy_nonneg_and_finite Y.over.hom A ha).2 _) hp restrict ?_ (C false)
    (bigJFixed_scalar_moments Y b C hpart)
  intro s x k
  rw [hr, hr]
  exact bigJFixed_shift_restrict ω degx pos n s k _

end HodgeAtoms
