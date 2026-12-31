module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.blowup_chamber_assembly_of_partial_fractions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.blowup_partial_fractions_of_frame_and_hsym
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.bulk_symmetry.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame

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

/-- The class-zero symmetry theorem and a homogeneous frame from equivariant
formality reduce all five chamber assertions to adjacent swaps in nonzero degrees. -/
theorem blowupChamberSupportOfNonzeroSwaps (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
      (∀ (d : D), d ≠ 0 → ∀ (k : ℕ) (pre post : List HT) (x y : HT) (p q : ℕ),
        PureDegree p x → PureDegree q y →
        cor d k (pre ++ x :: y :: post) =
          ((-1 : A) ^ (p * q)) • cor d k (pre ++ y :: x :: post)) →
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
  intro W D Wpt HT A B cor hB hpos J _ bulk odd v vOdd coeff FXt Λ lat QW CXt
    sGen qGen yGen EW exponent units hu exceptional he
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
    masterTargetModObj g
  letI : MulAction ℂˣ Wpt := masterTargetMulAction g
  letI : ContinuousSMul ℂˣ Wpt := masterTarget_continuousSMul g
  letI : Module A HT :=
    Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Wpt ℂ)).toRingHom
  obtain ⟨N, b, deg, ⟨u, hu'⟩, hb⟩ :=
    (geometricBorelFundamentalSolutionRealization W (masterTarget_action_coordinates g)).1
  let frame : MasterEquivariantFrame X I g N := ⟨b, deg, hb⟩
  have hs : ∀ (d : D) (k : ℕ) (pre post : List HT) (x y : HT) (p q : ℕ),
      PureDegree p x → PureDegree q y →
      cor d k (pre ++ x :: y :: post) =
        ((-1 : A) ^ (p * q)) • cor d k (pre ++ y :: x :: post) := by
    intro d k pre post x y p q hx hy
    by_cases hd : d = 0
    · subst d
      exact geometricBorelBulkSymmetry_zero_of_inputs W borelLambda_aeval_punit_injective
        B cor hB k pre x y post p q hx hy
    exact hpos d hd k pre post x y p q hx hy
  exact blowupChamberAssemblyOfPartialFractions X I r hr codimension g ω B cor hB
    bulk odd v vOdd units hu exceptional he
    (blowupPartialFractionsOfFrameAndHsym X I r hr codimension g ω frame u hu'
      B cor hB bulk odd v vOdd hs)

end HodgeAtoms
