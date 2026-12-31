module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.fundamental_solution_novikov_qde
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_global_sections
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.antidiagonal_zero
import HodgeAtoms.Nodes.change.geometric_borel_correlator_slot_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.empty_poles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.direction_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.nilpotent_direction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.separate_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.infinity_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.novikov_operator_equation

public section

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- At empty bulk, restriction of every master fundamental solution column
admits an expansion with the positive base poles. -/
theorem master_empty_bulk_poles
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := masterEquivariantTarget X I
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    let F := ComplexPoint X.over
    let D := fun j : ℕ+ => localizedLambda F - ((j : ℕ) : ℂ) • localizedZ F
    (∀ a : ℤ → BorelCohomologyRing F ℂ, (Function.support a).Finite →
      ∃ v p c, FixedDivisorBorelPartialFractionPresentation F D v p c ∧
        (∀ j ∈ c.support, (j : ℕ) ≤ 0) ∧ BorelLoopExpansionAtInfinity F ℂ v a) →
    ∀ (ω : AmpleRealDivisorClass W.scheme),
      letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses W.structureMap) :=
        effectiveCurveAntidiagonal W.structureMap ω
      ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
          Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs W pairing cor →
        ∀ (L : ℕ) (degree : Fin (L + 1) → ℕ)
          (b : Module.Basis (Fin (L + 1)) (Polynomial ℂ) H),
          b 0 = 1 → (∀ j k, k ≠ degree j → (b j) k = 0) →
          ∀ d y parity, ∃ v, FixedDivisorBorelPartialFractions F D v ∧
            BorelLoopExpansionAtInfinity F ℂ v (fun i =>
              (masterBorelRestriction (R := ℂ) X.over I g (show H from if i ≤ 0 then
                genusZeroFundamentalSolution pairing (equivariantBulkClass W b)
                  (equivariantBulkOdd degree) cor y parity d 0 (-i).toNat else 0)).1) := by
  intro W
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) := masterTargetMulAction g
  let : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X.over I)) := masterTarget_continuousSMul g
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  let := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  let := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  intro F D hfin ω
  let : Finset.HasAntidiagonal (effectiveNumericalCurveClasses W.structureMap) :=
    effectiveCurveAntidiagonal W.structureMap ω
  intro pairing cor hin
  let lam := borelLambda (ComplexPoint W.over) ℂ
  let res := masterBorelRestriction (R := ℂ) X.over I g
  let ρ : H →ₐ[ℂ] BorelCohomologyRing F ℂ := (AlgHom.fst ℂ _ _).comp res
  have hl : ρ lam = borelLambda F ℂ := by
    change (res lam).1 = _
    unfold res lam
    refine (congrArg Prod.fst
      (masterBorelRestriction_apply (R := ℂ) X.over I g (borelLambda (ComplexPoint W.over) ℂ))).trans ?_
    exact borelCohomologyRingPullback_lambda (R := ℂ) (Point.continuousMap g.infinityComponent)
      (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
        (iF := g.infinityComponent) (by simp))
  intro L degree b hu hh
  obtain ⟨u, hx, hzt, hsq, hk⟩ := exists_master_quadratic_direction X.over I r hr hcodim g
  obtain ⟨n, hn⟩ := master_infinity_character_nat X I r hr hcodim g ω u hx hzt
  obtain ⟨ha, hs⟩ := geometricBorelCorrelator_slot_linear W pairing cor hin
  let incl := DirectSum.of (fun k : ℕ =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) k : Type)) 2
  refine empty_bulk_poles_of_separating_characters
    (fun a b h => (effectiveNumericalCurveClasses_eq_zero_of_add_eq_zero W ω h).1)
    lam (fun _ _ => rfl) pairing (equivariantBulkClass W b) (equivariantBulkOdd degree)
    cor (fun d k => ha d k []) (fun d k => hs d k []) incl (equivariantDegreeTwoCharacter W)
    u n hn (master_equivariant_character_separates X I r hr hcodim g) hsq F ρ hl hx ?_ hk
    ?_ hfin
  rotate_left
  · intro x d t y
    convert masterNovikovOperatorEquation X I g ω degree b hu hh pairing cor hin x d t y using 2
    congr 1
  intro x
  have : PathConnectedSpace F := BettiWeil.pathConnectedSpace_complexPoint_of_isIntegral X.over
  let hi := masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
    (iF := g.infinityComponent) (by simp)
  change ∃ c : ℂ, IsNilpotent ((res (incl x)).1 - c • borelLambda F ℂ)
  have hrx : (res (incl x)).1 = DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent) hi 2).hom x) :=
    (congrArg Prod.fst (masterBorelRestriction_apply (R := ℂ) X.over I g (incl x))).trans
      (borelCohomologyRingPullback_apply_of (R := ℂ) (Point.continuousMap g.infinityComponent) hi 2 x)
  obtain ⟨c, hc⟩ := base_degree_two_sub_lambda_nilpotent X.over (fun _ _ => rfl)
    ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent) hi 2).hom x)
  refine ⟨c, ?_⟩
  rw [hrx]
  exact hc

end HodgeAtoms
