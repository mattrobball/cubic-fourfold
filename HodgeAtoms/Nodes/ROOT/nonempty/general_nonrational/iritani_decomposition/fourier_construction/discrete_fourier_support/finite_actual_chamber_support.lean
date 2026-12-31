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
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.cohomology_koszul

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.base_chamber_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.blowup_chamber_support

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

/-- Finite actual chamber support of both discrete Fourier sums: for
`f = M_W(θ)v`, `M_W(θ)` the actual equivariant descendant fundamental solution, each mode `(d, k)` is evaluated
separately on the `X` side (normal product with index `-k`, Kirwan value at
`λ = 0`, step `![-1, 0, 1]`) and on the `X̃` side (normal product with index
`k`, Kirwan value at the exceptional divisor class, step `![0, 0, 1]`).
Every contributing mode has exponent in the actual chamber monoid of its
side, and below every interior dual-cone energy bound only finitely many
pairs `(d, k)` contribute, separately on each side. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support"]
theorem finiteActualChamberSupport (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    let FX := ComplexPoint X.over
    let Ft := ComplexPoint Bl[X.over, I]
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let CX : AddSubmonoid Λ := lat.2.1.2.1
    let CXt : AddSubmonoid Λ := lat.2.1.2.2
    let exponent (d : D) (k : ℤ) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) + k • (0, ![-1, 0, 1])
    let exponentXt (d : D) (k : ℤ) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) + k • (0, ![0, 0, 1])
    let Dt : OrdinaryCohomologyRing Ft ℂ :=
      DirectSum.of (fun k : ℕ => ((TopCat.of Ft).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
        (masterExceptionalDivisorClass X.over I g)
    let ptXt : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing Ft ℂ)) :=
      ⟨LaurentPolynomial.C Dt, by
        have hDt : ∀ a : OrdinaryCohomologyRing Ft ℂ, a * Dt = Dt * a := by
          intro a
          induction a using DirectSum.induction_on with
          | zero => simp
          | of q b =>
              show DirectSum.of
                  (fun r : ℕ => ↥((TopCat.of Ft).singularCohomology
                    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) q b *
                DirectSum.of
                  (fun r : ℕ => ↥((TopCat.of Ft).singularCohomology
                    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2
                  (masterExceptionalDivisorClass X.over I g) =
                DirectSum.of
                  (fun r : ℕ => ↥((TopCat.of Ft).singularCohomology
                    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2
                  (masterExceptionalDivisorClass X.over I g) *
                DirectSum.of
                  (fun r : ℕ => ↥((TopCat.of Ft).singularCohomology
                    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) q b
              have h := singularCohomology_of_mul_of_koszul (TopCat.of Ft) ℂ
                (masterExceptionalDivisorClass X.over I g) b
              have hsign : (if Odd ((2 : ℕ) : ℤ) ∧ Odd (q : ℤ) then (-1 : ℤ) else 1) = 1 := by
                rw [if_neg]
                intro hodd
                have h2odd : Odd (2 : ℤ) := by simpa using hodd.1
                norm_num at h2odd
              rw [h, hsign, one_smul]
          | add x y hx hy => rw [add_mul, hx, hy, mul_add]
        rw [Subalgebra.mem_center_iff]
        intro b
        induction b using LaurentPolynomial.induction_on' with
        | add x y hx hy => rw [add_mul, hx, hy, mul_add]
        | C_mul_T n a =>
            have hCa : LaurentPolynomial.C a * LaurentPolynomial.C Dt =
                LaurentPolynomial.C Dt * LaurentPolynomial.C a := by
              rw [← map_mul, ← map_mul, hDt a]
            calc (LaurentPolynomial.C a * LaurentPolynomial.T n) * LaurentPolynomial.C Dt
                = (LaurentPolynomial.C a * LaurentPolynomial.C Dt) *
                    LaurentPolynomial.T n := by
                  rw [mul_assoc, LaurentPolynomial.T_mul, ← mul_assoc]
              _ = (LaurentPolynomial.C Dt * LaurentPolynomial.C a) *
                    LaurentPolynomial.T n := by rw [hCa]
              _ = LaurentPolynomial.C Dt *
                    (LaurentPolynomial.C a * LaurentPolynomial.T n) := by
                  rw [mul_assoc]⟩
    ∀ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ),
      (∀ c, (units c).val.val = masterNormalFactorX X.over c) →
      ∀ (unitsXt : ℤ → (Subring.center (LocalizedBorelLoopCohomology Ft ℂ))ˣ),
        (∀ c, (unitsXt c).val.val = masterNormalFactorXt X.over I g c) →
        let ModeValueX := LaurentPolynomial (OrdinaryCohomologyRing FX ℂ)
        let isModeX (d : D) (m : J →₀ ℕ) (k : ℤ) (value : ModeValueX) : Prop :=
          ∃ w : LocalizedBorelLoopCohomology Wpt ℂ,
            BorelLoopExpansionAtInfinity Wpt ℂ w (coeff d m) ∧
            RegularFixedDivisorKirwanValue FX 0
              ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ))
                units (-k)).1.1 * localizedBorelTranslate FX (fun _ _ => rfl) (-k)
                  ((masterBorelRestrictionHom X.over I g w).1)) value
        let contributesX (d : D) (k : ℤ) : Prop :=
          ∃ (m : J →₀ ℕ) (value : ModeValueX), isModeX d m k value ∧ ∃ n, value.coeff n ≠ 0
        let ModeValueT := LaurentPolynomial (OrdinaryCohomologyRing Ft ℂ)
        let isModeT (d : D) (m : J →₀ ℕ) (k : ℤ) (value : ModeValueT) : Prop :=
          ∃ w : LocalizedBorelLoopCohomology Wpt ℂ,
            BorelLoopExpansionAtInfinity Wpt ℂ w (coeff d m) ∧
            RegularFixedDivisorKirwanValue Ft ptXt
              ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Ft ℂ))
                unitsXt k).1.1 * localizedBorelTranslate Ft (fun _ _ => rfl) (-k)
                  ((masterBorelRestrictionHom X.over I g w).2.2)) value
        let contributesT (d : D) (k : ℤ) : Prop :=
          ∃ (m : J →₀ ℕ) (value : ModeValueT), isModeT d m k value ∧ ∃ n, value.coeff n ≠ 0
        (∀ d m k, Nonempty {value : ModeValueX // isModeX d m k value}) ∧
        (∀ d m k, Nonempty {value : ModeValueT // isModeT d m k value}) ∧
        (∀ d k, contributesX d k → exponent d k ∈ CX) ∧
        (∀ d k, contributesT d k → exponentXt d k ∈ CXt) ∧
        (∀ (ℓ : Λ →+ ℝ), (∀ l ∈ CX, l ≠ 0 → 0 < ℓ l) →
          ℓ ∈ @interior _
            (TopologicalSpace.induced (fun e : Λ →+ ℝ => (e : Λ → ℝ)) inferInstance)
            {e | ∀ c : CX, 0 ≤ e c.val} → ∀ E : ℝ,
          {q : D × ℤ | ℓ (exponent q.1 q.2) ≤ E ∧ contributesX q.1 q.2}.Finite) ∧
        ∀ (ℓ : Λ →+ ℝ), (∀ l ∈ CXt, l ≠ 0 → 0 < ℓ l) →
          ℓ ∈ @interior _
            (TopologicalSpace.induced (fun e : Λ →+ ℝ => (e : Λ → ℝ)) inferInstance)
            {e | ∀ c : CXt, 0 ≤ e c.val} → ∀ E : ℝ,
          {q : D × ℤ | ℓ (exponentXt q.1 q.2) ≤ E ∧ contributesT q.1 q.2}.Finite := by
  intro W D Wpt HT A B cor hcor J _ bulk odd v vOdd coeff FX Ft Λ lat CX CXt exponent exponentXt Dt
    ptXt units hunits unitsXt hunitsXt
  have hX := baseChamberSupport X I r hr codimension g B cor hcor bulk odd v vOdd units hunits
  have hT := blowupChamberSupport X I r hr codimension g ω B cor hcor bulk odd v vOdd unitsXt hunitsXt ptXt rfl
  exact ⟨hX.1, hT.1, hX.2.1, hT.2.1, hX.2.2, hT.2.2.2.1⟩

end HodgeAtoms
