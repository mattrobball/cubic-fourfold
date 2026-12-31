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
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support

import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit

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

/-- For every actual `X, Z, r, W` of the master data with `r ≥ 2` and every
`f = M_W(θ)v`, `M_W(θ)` the actual equivariant descendant fundamental solution of
`W` and `v` an equivariant class, the discrete
Fourier modes in `F_Y(f) = ∑_{k ∈ ℤ} S^k κ_Y(𝒮^{-k} f)` for each
`Y ∈ {X, X̃}` are specified individually: each
mode `(d, k)` is evaluated by restricting `f` to `Y`, applying the finite
normal multiplier and translation for `𝒮^{-k}`, and taking the regular
Kirwan value at `0` on `X` and at the exceptional divisor class on `X̃`.
Each summand so obtained is regular. Every
contributing mode has its chamber exponent in the actual chamber monoid
`C_Y,Ν^∨`, and only finitely many pairs `(d, k)` contribute below each
interior dual-cone (ample chamber-energy) bound, so the sum is locally
finite in the completed extended space. No free-factor assumption on the
effective monoid occurs. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support"]
theorem discreteFourierSupport (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
    let FXt := ComplexPoint Bl[X.over,I]
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let CX : AddSubmonoid Λ := lat.2.1.2.1
    let Ct : AddSubmonoid Λ := lat.2.1.2.2
    let exponentX (d : D) (k : ℤ) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) + k • (0, ![-1, 0, 1])
    let exponentXt (d : D) (k : ℤ) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) + k • (0, ![0, 0, 1])
    ((∀ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ),
      (∀ c, (units c).val.val = masterNormalFactorX X.over c) →
      let ModeValue := LaurentPolynomial (OrdinaryCohomologyRing FX ℂ)
      let isMode (d : D) (m : J →₀ ℕ) (k : ℤ) (value : ModeValue) : Prop :=
        ∃ w : LocalizedBorelLoopCohomology Wpt ℂ,
          BorelLoopExpansionAtInfinity Wpt ℂ w (coeff d m) ∧
          RegularFixedDivisorKirwanValue FX 0
            ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ))
              units (-k)).1.1 * localizedBorelTranslate FX (fun _ _ => rfl) (-k)
                ((masterBorelRestrictionHom X.over I g w).1)) value
      let contributes (d : D) (k : ℤ) : Prop :=
        ∃ (m : J →₀ ℕ) (value : ModeValue), isMode d m k value ∧ ∃ n, value.coeff n ≠ 0
      (∀ d m k, Nonempty {value : ModeValue // isMode d m k value}) ∧
      (∀ d k, contributes d k → exponentX d k ∈ CX) ∧
      ∀ (ℓ : Λ →+ ℝ), (∀ l ∈ CX, l ≠ 0 → 0 < ℓ l) →
        ℓ ∈ @interior _
          (TopologicalSpace.induced (fun e : Λ →+ ℝ => (e : Λ → ℝ)) inferInstance)
          {e | ∀ c : CX, 0 ≤ e c.val} → ∀ E : ℝ,
        {q : D × ℤ | ℓ (exponentX q.1 q.2) ≤ E ∧ contributes q.1 q.2}.Finite) ∧
    (∀ (exceptional : Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing FXt ℂ))),
      exceptional.val = LaurentPolynomial.C
        (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)) →
      ∀ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology FXt ℂ))ˣ),
      (∀ c, (units c).val.val = masterNormalFactorXt X.over I g c) →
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
      (∀ d k, contributes d k → exponentXt d k ∈ Ct) ∧
      ∀ (ℓ : Λ →+ ℝ), (∀ l ∈ Ct, l ≠ 0 → 0 < ℓ l) →
        ℓ ∈ @interior _
          (TopologicalSpace.induced (fun e : Λ →+ ℝ => (e : Λ → ℝ)) inferInstance)
          {e | ∀ c : Ct, 0 ≤ e c.val} → ∀ E : ℝ,
        {q : D × ℤ | ℓ (exponentXt q.1 q.2) ≤ E ∧ contributes q.1 q.2}.Finite)) := by
  intro W D Wpt HT A B cor hcor J _ bulk odd v vOdd
  have hs := finiteActualChamberSupport X I r hr codimension g ω B cor hcor bulk odd v vOdd
  have normal := masterNormalFactors_central_and_isUnit X.over I r hr codimension g
  constructor
  · intro u hu
    have h := hs u hu (fun c => (normal c).2.2.2.choose_spec.unit)
      (fun c => congrArg Subtype.val (normal c).2.2.2.choose_spec.unit_spec)
    exact ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩
  · intro e he v hv
    have h := hs (fun c => (normal c).1.choose_spec.unit)
      (fun c => congrArg Subtype.val (normal c).1.choose_spec.unit_spec) v hv
    obtain ⟨e, he'⟩ := e
    dsimp only at he
    subst e
    exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

end HodgeAtoms
