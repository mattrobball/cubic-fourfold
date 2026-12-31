module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.actual_equivariant_descendant_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3»
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.master_ordinary_curve_coord_surjective
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms.positive.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.mixed_swap

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.EquivariantLoop HodgeAtoms.FormalLoop HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj DirectSum

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Let `f = M_W(θ)v` for the actual equivariant descendant fundamental solution of
the master space `W` and a class `v`; each coefficient of `f` is the expansion at
`z = ∞` of an element of the localized Givental space. Each degree and mode is evaluated by restricting to `X̃`,
applying the finite normal multiplier and translation for `𝒮^{-k}`, and
taking the regular Kirwan value at the exceptional divisor class. For
`k ≥ 0` every nonzero mode has exponent `β + kS` in the actual `X̃` chamber;
for `k < 0` it vanishes unless `β = γ + j·y` with `γ ∈ M_W`, and then has
exponent `γ + j·yS⁻¹`. The chamber-energy identities for the two generators
hold for a chamber energy agreeing on `M_W` with the ample-curve energy
`E_W`, both generator energies and `E_W` on nonzero effective classes are
positive, a chamber-energy bound bounds `|k|` and the ample energies of `β`
and `γ`, and only finitely many pairs `(β, k)` contribute below such a
bound. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.blowup_chamber_support"]
theorem blowupChamberSupport (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterTarget X I).left) :
    let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
      masterTargetModObj g
    letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    let D := effectiveNumericalCurveClasses W.structureMap
    let Wpt := ComplexPoint W.over
    let HT := BorelCohomologyRing Wpt ℂ
    let A := Polynomial ℂ
    letI : Module A HT :=
      Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Wpt ℂ)).toRingHom
    ∀ (B : HT ≃ₗ[A] Module.Dual A HT) (cor : D → ℕ → List HT → Module.Dual A HT),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ {J : Type} [LinearOrder J] (bulk : J → HT) (odd : J → Bool) (v : HT) (vOdd : Bool),
      let coeff (d : D) (m : J →₀ ℕ) : ℤ → HT := fun i =>
        if i = 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd d m 0
        else if i < 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd d m (-i).toNat
        else 0
    let FXt := ComplexPoint Bl[X.over,I]
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW : AddSubmonoid Λ := lat.2.1.1
    let CXt : AddSubmonoid Λ := lat.2.1.2.2
    let sGen : Λ := (0, ![0, 0, 1])
    let qGen : Λ := (0, ![0, 1, -1])
    let yGen : Λ := (0, ![0, 1, 0])
    let EW : QW →+ ℝ := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g)
      (masterBlowup_left X.over I ▸ ω)
    let exponent (d : D) (k : ℤ) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) + k • sGen
    ∀ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology FXt ℂ))ˣ),
      (∀ c, (units c).val.val = masterNormalFactorXt X.over I g c) →
      ∀ (exceptional : Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ))),
        exceptional.val = LaurentPolynomial.C
          (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g) :
            OrdinaryCohomologyRing FXt ℂ) →
        let ModeValue := LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ)
        let isMode (d : D) (m : J →₀ ℕ) (k : ℤ) (value : ModeValue) : Prop :=
          ∃ w : LocalizedBorelLoopCohomology Wpt ℂ,
            BorelLoopExpansionAtInfinity Wpt ℂ w (coeff d m) ∧
            RegularFixedDivisorKirwanValue FXt exceptional
              ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FXt ℂ))
                units k).1.1 * localizedBorelTranslate FXt (fun _ _ => rfl) (-k)
                  ((masterBorelRestrictionHom X.over I g w).2.2)) value
        let contributes (d : D) (k : ℤ) : Prop :=
          ∃ (m : J →₀ ℕ) (value : ModeValue), isMode d m k value ∧ ∃ n, value.coeff n ≠ 0
        (∀ d m k, Nonempty {value : ModeValue // isMode d m k value}) ∧
        (∀ d k, contributes d k → exponent d k ∈ CXt) ∧
        (∀ (d : D) (k : ℤ), k < 0 → contributes d k →
          lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) - (-k).toNat • yGen ∈ QW ∧
          ∃ gam : QW, lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) = gam.val + (-k).toNat • yGen ∧
            exponent d k = gam.val + (-k).toNat • qGen) ∧
        (∀ (ℓ : Λ →+ ℝ), (∀ l ∈ CXt, l ≠ 0 → 0 < ℓ l) →
          ℓ ∈ @interior _
            (TopologicalSpace.induced (fun e : Λ →+ ℝ => (e : Λ → ℝ)) inferInstance)
            {e | ∀ c : CXt, 0 ≤ e c.val} → ∀ E : ℝ,
          {q : D × ℤ | ℓ (exponent q.1 q.2) ≤ E ∧ contributes q.1 q.2}.Finite) ∧
        (∀ (ℓ : Λ →+ ℝ), (∀ l ∈ CXt, l ≠ 0 → 0 < ℓ l) →
          (∀ q : QW, ℓ q.val = EW q) →
          ℓ ∈ @interior _
            (TopologicalSpace.induced (fun e : Λ →+ ℝ => (e : Λ → ℝ)) inferInstance)
            {e | ∀ c : CXt, 0 ≤ e c.val} →
          0 < ℓ sGen ∧ 0 < ℓ qGen ∧ (∀ q : QW, q ≠ 0 → 0 < EW q) ∧
          (∀ (q : QW) (n : ℕ), ℓ (q.val + n • sGen) = EW q + (n : ℝ) * ℓ sGen) ∧
          (∀ (q : QW) (n : ℕ), ℓ (q.val + n • qGen) = EW q + (n : ℝ) * ℓ qGen) ∧
          ∀ E : ℝ, ∃ B : ℝ, ∀ (d : D) (k : ℤ), contributes d k →
            ℓ (exponent d k) ≤ E → (|k| : ℝ) ≤ B ∧
            (∀ gam : QW, lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) = gam.val + (-k).toNat • yGen → EW gam ≤ B) ∧
            ∀ q : QW, lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) = q.val → EW q ≤ B) := by
  intro W D Wpt HT A B cor hB J _ bulk odd v vOdd
  let : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over := masterTargetModObj g
  let : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
  let : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
  have hsym : ∀ (e : D), e ≠ 0 → ∀ (k : ℕ) (pre post : List HT) (x y : HT) (p q : ℕ),
      PureDegree p x → PureDegree q y →
      cor e k (pre ++ x :: y :: post) =
        ((-1 : A) ^ (p * q)) • cor e k (pre ++ y :: x :: post) := fun e _ k pre post x y p q =>
    correlator_adjacent_of_mixed_swap W (exists_mixed_stage_marking_swap W)
      B cor hB e k pre post x y p q
  exact blowupChamberSupportOfNonzeroSwaps X I r hr codimension g ω B cor hB hsym bulk odd v vOdd

end HodgeAtoms
