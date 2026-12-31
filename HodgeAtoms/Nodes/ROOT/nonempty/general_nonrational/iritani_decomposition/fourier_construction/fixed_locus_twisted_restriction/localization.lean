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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_continuation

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

/-- Virtual localization at the level of marked scalars, with a two-sided
continuation of the contribution from invertible output cotangent operators. -/
theorem bigJFixed_localization :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (A : InvertibleSheaf Y.over.left), IsAmple Y.over.left A →
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {J : Type} [LinearOrder J] (degx : J → ℤ) (pos : J → ℕ),
        (∀ n, {j | pos j ≤ n}.Finite) →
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
        (∀ i k, k ≠ δ i → (b i) k = 0) →
        (∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
          (if i = j then 1 else 0)) →
        ∀ corr : ∀ m : ℕ, effectiveNumericalCurveClasses Y.over.hom →
            (Fin m → Fin N) → (Fin m → ℕ) → Polynomial ℂ,
        (∀ m d, (d ≠ 0 ∨ 3 ≤ m) → ∀ i k,
          IsGeometricBorelDescendantValue Y m d (fun l => b (i l)) k (corr m d i k)) →
        let Γ := effectiveNumericalCurveClasses Y.over.hom
        ∀ (t : ∀ n, EulerLoopStage ω degx pos (Fin N →₀ ℂ) n),
        (∀ n, eulerLoopTransition ω degx pos (Fin N →₀ ℂ) n (t (n + 1)) = t n) →
        (∀ n, t n ∈ Submodule.span ℂ
          {u | ∃ (d : Γ) (m : J →₀ ℕ) (l k : ℕ) (v : Fin N →₀ ℂ),
            (∀ i ∈ v.support, Even (novikovDegree Y d + m.sum (fun j r => (r : ℤ) * degx j) + (δ i : ℤ))) ∧
            u = (HahnSeries.single (k : ℤ) (eulerStageMonomial ω degx pos n d m *
              laurentToEulerStage ω degx pos n (LaurentPolynomial.T (l : ℤ))) :
                LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] v}) →
        t 0 = 0 →
        ∀ (n : ℕ) (restrict : EulerStage ω degx pos n ⊗[ℂ] (Fin N →₀ ℂ) →ₗ[ℂ]
            EulerStage ω degx pos n ⊗[ℂ] H),
        let E := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
        (∀ s x, restrict (stageBasisCoordinates ω degx pos b n s x) =
          ∑ᶠ l : ℤ, (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
            (Polynomial.toLaurent (E.symm (borelCohomologyRingPullback (R := ℂ)
              (Point.continuousMap i) heq x))).coeff l) →
        let B := EulerStage ω degx pos n ⊗[ℂ] H
        let shift (k : ℤ) := (LinearMap.mulRight ℂ
          (laurentToEulerStage ω degx pos n (LaurentPolynomial.T k))).rTensor H
        let output (k : ℤ) := ∑ j, restrict (stageBasisCoordinates ω degx pos b n
          (equivariantBigJStageCoefficient (novikovDegree Y) ω degx pos δ corr n (t n)
            (-k - 1).toNat j) (bd j))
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
        ∃ (C : Bool → ∀ m : ℕ, Γ → (Fin m → Fin N) → (Fin m → ℕ) → LaurentPolynomial ℂ) (r : ℕ) (moving : Fin r → ℤ → B),
          IsBigJFixedPartition Y b C ∧
          (∀ idx : Fin 3 → Fin N, Polynomial.toLaurent (corr 3 0 idx (fun _ => 0)) =
            C false 3 0 idx (fun _ => 0) + C true 3 0 idx (fun _ => 0)) ∧
          (∀ j, moment (moving j)) ∧
          (∀ k : ℤ, k < 0 → bigJFixed_stageOutput (novikovDegree Y) ω degx pos b δ bd n (t n) restrict (C false) (-k-1).toNat =
            ∑ j, moving j k) ∧
          ∀ k : ℤ, k < 0 → output k =
            bigJFixed_stageOutput (novikovDegree Y) ω degx pos b δ bd n (t n) restrict (C false) (-k-1).toNat +
            bigJFixed_stageOutput (novikovDegree Y) ω degx pos b δ bd n (t n) restrict (C true) (-k-1).toNat := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  refine fun A ha F i _ _ {J} _ degx pos _ => ?_
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro ω H heq N M b δ bd hb _ corr hcorr Γ t ht heven h0 n restrict E hr
  obtain ⟨C,hpart,hsplit⟩ := bigJFixed_scalar_partition Y b δ hb corr hcorr
  have hp : t n ∈ Submodule.span ℂ
      {u | ∃ (k : ℕ) (s : EulerStage ω degx pos n) (v : Fin N →₀ ℂ),
        u = (HahnSeries.single (k : ℤ) s : LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] v} := by
    refine Submodule.span_mono ?_ (heven n)
    rintro u ⟨d,m,l,k,v,_,hu⟩
    exact ⟨k,_,v,hu⟩
  obtain ⟨r,moving,hm,hneg⟩ := bigJFixed_moving_moments Y A ha F i degx pos heq b δ bd
    t ht h0 n hp restrict hr C hpart
  refine ⟨C,r,moving,hpart,fun idx => hsplit 2 0 (Or.inr le_rfl) idx (fun _ => 0),
    hm,hneg,fun k _ => ?_⟩
  let : Module (Polynomial ℂ) M := Module.compHom M (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  exact bigJFixed_stage_add (novikovDegree Y) ω degx pos b δ bd (map_add (energyOnEffectiveNumericalClasses Y.over.hom A)) t ht h0 n
    ((ampleEnergy_nonneg_and_finite Y.over.hom A ha).2 _) hp restrict corr C hsplit (-k-1).toNat

end HodgeAtoms
