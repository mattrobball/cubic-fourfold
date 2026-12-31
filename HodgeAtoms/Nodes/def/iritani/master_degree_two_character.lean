module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.«def».iritani.borel_section_degree_two_pairing
import HodgeAtoms.Nodes.«def».iritani.master_section_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicTopology
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj TensorProduct
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The character of the curve lattice given by an equivariant degree-two class of the master blowup
takes on the three lattice vectors of the fixed components the coefficients of `λ` in the restrictions
of the class to these components. -/
@[blueprint "master_degree_two_character_values"]
theorem masterCharacter_fixed_directions
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    [PathConnectedSpace (ComplexPoint X)] [PathConnectedSpace (ComplexPoint Z[X,I])]
    [PathConnectedSpace (ComplexPoint Bl[X,I])]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    ∀ (hX : ∀ (t : ℂˣ) (x : ComplexPoint X),
        Point.continuousMap g.infinityComponent (t • x) =
          t • Point.continuousMap g.infinityComponent x)
      (hZ : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
        Point.continuousMap g.centerComponent (t • z) =
          t • Point.continuousMap g.centerComponent z)
      (hXt : ∀ (t : ℂˣ) (xt : ComplexPoint Bl[X,I]),
        Point.continuousMap g.special (t • xt) = t • Point.continuousMap g.special xt)
      (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2),
      ∀ (xX : (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (cX : ℂ)
        (xZ : (TopCat.of (ComplexPoint Z[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (cZ : ℂ)
        (xT : (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (cT : ℂ),
        DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2
            ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.infinityComponent) hX 2).hom ξ) =
          ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl) (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 xX) +
            cX • borelLambda (ComplexPoint X) ℂ →
        DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type)) 2
            ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent) hZ 2).hom ξ) =
          ordinaryToBorelCohomology (ComplexPoint Z[X,I]) (fun _ _ => rfl) (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 xZ) +
            cZ • borelLambda (ComplexPoint Z[X,I]) ℂ →
        DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
            ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hXt 2).hom ξ) =
          ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl) (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 xT) +
            cT • borelLambda (ComplexPoint Bl[X,I]) ℂ →
        ∃ χ : N₁[X] × (Fin 3 → ℤ) →+ ℂ,
          (∀ β : borelGeneratedCurveSubgroup W[X,I],
            χ (MasterCurveCoordinate.finAddEquiv _ (masterCurveCoordinates X I r hr hcodim g
              (QuotientAddGroup.mk' (equivariantDivisorPairingKernel (ComplexPoint W[X,I])
                (borelGeneratedCurveSubgroup W[X,I])) β))) =
            (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
              (borelApproximation (ComplexPoint W[X,I]) 2) ℂ 2 ξ).hom
              (integralToComplexHomology (borelApproximation (ComplexPoint W[X,I]) 2) 2 β.val)) ∧
          χ (0, ![-1, 0, 1]) = cX ∧ χ (0, ![0, -1, 1]) = cZ ∧ χ (0, ![0, 0, 1]) = cT := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  refine fun hX hZ hXt ξ xX cX xZ cZ xT cT hxX hxZ hxT => ?_
  obtain ⟨σ, hσ1, hσ2⟩ := exists_borelPoint_lambda_generator
  let coords := masterCurveCoordinates X I r hr hcodim g
  let ψ := masterNumericalCharacter W[X,I] ξ (masterNumericalPairingKernel X I r hr hcodim g ξ)
  let χ : N₁[X] × (Fin 3 → ℤ) →+ ℂ := ψ.comp
    (coords.symm.toAddMonoidHom.comp (MasterCurveCoordinate.finAddEquiv N₁[X]).symm.toAddMonoidHom)
  have hχ : ∀ v : EquivariantNumericalCurveGroup W[X,I],
      χ (MasterCurveCoordinate.finAddEquiv _ (coords v)) = ψ v := fun v =>
    congrArg ψ ((congrArg coords.symm (AddEquiv.symm_apply_apply _ _)).trans
      (AddEquiv.symm_apply_apply _ _))
  have hsec := masterCurveCoordinates_section X I r hr hcodim g σ hσ2
  have hval : ∀ (v : EquivariantNumericalCurveGroup W[X,I]) (a b : ℤ),
      coords v = .mk 0 a b 1 → χ (0, ![a, b, 1]) = ψ v := fun v a b hv =>
    (congrArg χ ((MasterCurveCoordinate.finAddEquiv_apply (.mk 0 a b 1 : MasterCurveCoordinate N₁[X])).symm.trans
      (congrArg (MasterCurveCoordinate.finAddEquiv _) hv.symm))).trans (hχ v)
  refine ⟨χ, fun β => (hχ _).trans (masterNumericalCharacter_mk W[X,I] ξ _ β), ?_, ?_, ?_⟩
  · obtain ⟨x⟩ : Nonempty (ComplexPoint X) := inferInstance
    obtain ⟨hβ, h1, -, -⟩ := hsec (Point.continuousMap g.infinityComponent x)
      (fun t => (hX t x).symm)
    refine (hval _ _ _ (h1 ⟨x, rfl⟩)).trans ((masterNumericalCharacter_mk W[X,I] ξ _ _).trans ?_)
    exact (borelSection_pairing_of_restriction (fun _ _ => rfl)
      (Point.continuousMap g.infinityComponent) hX x _ ξ xX cX hxX σ).trans
        ((congrArg (cX * ·) hσ1).trans (mul_one cX))
  · obtain ⟨z⟩ : Nonempty (ComplexPoint Z[X,I]) := inferInstance
    obtain ⟨hβ, -, h1, -⟩ := hsec (Point.continuousMap g.centerComponent z)
      (fun t => (hZ t z).symm)
    refine (hval _ _ _ (h1 ⟨z, rfl⟩)).trans ((masterNumericalCharacter_mk W[X,I] ξ _ _).trans ?_)
    exact (borelSection_pairing_of_restriction (fun _ _ => rfl)
      (Point.continuousMap g.centerComponent) hZ z _ ξ xZ cZ hxZ σ).trans
        ((congrArg (cZ * ·) hσ1).trans (mul_one cZ))
  · obtain ⟨b, hb⟩ := exists_special_point_off_components X I r hr hcodim g
    obtain ⟨hβ, -, -, h1⟩ := hsec (Point.continuousMap g.special b) (fun t => (hXt t b).symm)
    refine (hval _ _ _ (h1 hb)).trans ((masterNumericalCharacter_mk W[X,I] ξ _ _).trans ?_)
    exact (borelSection_pairing_of_restriction (fun _ _ => rfl)
      (Point.continuousMap g.special) hXt b _ ξ xT cT hxT σ).trans
        ((congrArg (cT * ·) hσ1).trans (mul_one cT))

end HodgeAtoms
