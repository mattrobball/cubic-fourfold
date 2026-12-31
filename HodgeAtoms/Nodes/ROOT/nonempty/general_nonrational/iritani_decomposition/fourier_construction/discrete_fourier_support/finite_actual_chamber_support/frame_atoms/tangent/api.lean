module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.actual_equivariant_descendant_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3»
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj

public import HodgeAtoms.Nodes.«def».iritani.master_borel_tangent_coefficient

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_atoms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.atom_tangent_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.tangent_polynomial
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.class_zero_symmetry
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.def.iritani.master_equivariant_target_public.masterTarget_action_coordinates
import HodgeAtoms.Nodes.def.iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.def.iritani.master_blowup.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.EquivariantLoop HodgeAtoms.FormalLoop HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj DirectSum

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Nonzero-degree marking symmetry suffices to decompose every master loop
coefficient into an unweighted finite sum of tangent coefficients. -/
theorem baseTangentSum_of_positive_symmetry (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
      masterTargetModObj g
    letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
    let D := effectiveNumericalCurveClasses W.structureMap
    let Wpt := ComplexPoint W.over
    let HT := BorelCohomologyRing Wpt ℂ
    let A := Polynomial ℂ
    letI : Module A HT :=
      Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Wpt ℂ)).toRingHom
    ∀ (B : HT ≃ₗ[A] Module.Dual A HT) (cor : D → ℕ → List HT → Module.Dual A HT),
      GeometricBorelFundamentalSolutionInputs W B cor →
      (∀ (e : D), e ≠ 0 → ∀ (k : ℕ) (pre post : List HT) (x y : HT) (p q : ℕ),
        PureDegree p x → PureDegree q y →
        cor e k (pre ++ x :: y :: post) =
          ((-1 : A) ^ (p * q)) • cor e k (pre ++ y :: x :: post)) →
      ∀ {J : Type} [LinearOrder J] (bulk : J → HT) (odd : J → Bool) (v : HT) (vOdd : Bool),
      let coeff (d : D) (m : J →₀ ℕ) : ℤ → HT := fun i =>
        if i = 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd d m 0
        else if i < 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd d m (-i).toNat
        else 0
      ∀ (d : D) (m : J →₀ ℕ) (w : LocalizedBorelLoopCohomology Wpt ℂ),
        BorelLoopExpansionAtInfinity Wpt ℂ w (coeff d m) →
        ∃ (n : ℕ) (f : Fin n → LocalizedBorelLoopCohomology Wpt ℂ),
          (∀ i, MasterBorelTangentCoefficient X I g d (f i)) ∧ w = ∑ i, f i := by
  intro W D Wpt HT A B cor hB hpos J _ bulk odd v vOdd coeff d m w hw
  classical
  let : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
    masterTargetModObj g
  let : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
  let : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
  let : Module (Polynomial ℂ) HT :=
    Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Wpt ℂ)).toRingHom
  obtain ⟨N, b, deg, ⟨one, hu⟩, hdeg⟩ :=
    (geometricBorelFundamentalSolutionRealization W (masterTarget_action_coordinates g)).1
  let frame : MasterEquivariantFrame X I g N := ⟨b, deg, hdeg⟩
  obtain ⟨ω⟩ : Nonempty (AmpleRealDivisorClass (masterBlowup X.over I).left) := by
    rw [masterBlowup_left]
    exact (masterBlowup_exists_ample X.over I).2
  have hinj := lambdaInjective Wpt ⟨N, b, one, hu⟩
  have hsym : ∀ (e : D) (k : ℕ) (pre post : List HT) (x y : HT) (p q : ℕ),
      PureDegree p x → PureDegree q y →
      cor e k (pre ++ x :: y :: post) =
        ((-1 : A) ^ (p * q)) • cor e k (pre ++ y :: x :: post) := by
    intro e k pre post x y p q hx hy
    by_cases he : e = 0
    · subst e
      rw [geometricBorelCorrelator_symmetry_class_zero W hinj B cor hB k pre x y post p q hx hy]
      by_cases h : Odd (p * q)
      · rw [ite_eq_left (Nat.odd_mul.mp h), pow_one, h.neg_one_pow]
      · rw [ite_eq_right (mt Nat.odd_mul.mpr h), pow_zero, (Nat.not_odd_iff_even.mp h).neg_one_pow]
    exact hpos e he k pre post x y p q hx hy
  obtain ⟨Idx, s, P, f, hf, heq⟩ :=
    masterLoop_eq_sum_aeval_tangentCoefficients X I r hr codimension g ω frame one hu
      B cor hB bulk odd v vOdd hsym d m w hw
  let F : Idx → LocalizedBorelLoopCohomology Wpt ℂ :=
    fun i => Polynomial.aeval (localizedLambda Wpt) (P i) * f i
  refine ⟨s.card, fun j => F (s.equivFin.symm j).val, ?_, ?_⟩
  · intro j
    let i := s.equivFin.symm j
    have ht := (masterBorelTangentCoefficient_iff_geometricBorelTangentCoefficient
      X I g d (f i.val)).mp (hf i.val i.property)
    exact (masterBorelTangentCoefficient_iff_geometricBorelTangentCoefficient
      X I g d (F i.val)).mpr (geometricBorelTangentCoefficient_aeval_mul W d (P i.val) (f i.val) ht)
  · exact heq.trans ((Finset.sum_coe_sort s F).symm.trans
      (Equiv.sum_comp s.equivFin.symm (fun i : s => F i.val)).symm)

end HodgeAtoms
