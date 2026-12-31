module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.complexified_tangent_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import all HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open scoped TensorProduct
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- `MasterFourierFlatEquations` holds exactly when the bulk derivatives, every equivariant
divisor derivative and the grading operator are carried to the stated operators on the images. -/
theorem masterFourierFlatEquations_iff (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (h : DegenerationHyperplaneClasses g)
    {J : Type} [LinearOrder J] (bulk : J → ℤ) (w : ℤ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let data := masterCenterNormalData X I r hr codimension
    let rho := data.2.2.2.2.2.2.2.2.2.2.2.2
    let cn (Y : SmoothProjectiveComplexVariety) : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
      DirectSum.of _ 2 ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) 2).hom.hom
        (complexifiedTangentChernClass Y))
    let dim (Y : SmoothProjectiveComplexVariety) : ℂ := TopologicalSpace.dim Y.scheme
    letI : AlgebraicGeometry.IsIntegral (W[X.over,I]).left := (masterBlowupStableMapTarget X I).1
    let dimW : ℂ := TopologicalSpace.dim (W[X.over,I]).left
    let FX := ComplexPoint X.over
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    let Ft := ComplexPoint Bl[X.over,I]
    letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
    letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
    letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
    letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
    letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
    letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
    let res := masterBorelRestrictionEquiv X.over I r hr codimension g
    let Dexc : OrdinaryCohomologyRing Ft ℂ := DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)
    let tangentXt : OrdinaryCohomologyRing Ft ℂ := cn Xt
    let tangentZ : OrdinaryCohomologyRing FZ ℂ := cn Z
    -- c1T(TW) = φ̂*pr₁*c₁(TX) + 2[X] - r[D̂] + λ (source Lemma lem:c_1(W)),
    -- given through its three localized restrictions: c₁(TX) - λ on X,
    -- c₁(TZ) + ρ - (r-1)λ on Z, c₁(TX̃) - [D] + λ on X̃.
    let c1TW := res.symm (embedOrdinaryToLocalized FX (cn X) - localizedLambda FX,
      embedOrdinaryToLocalized FZ (tangentZ + DirectSum.of _ 2 rho) + (1 - (r : ℂ)) • localizedLambda FZ,
      embedOrdinaryToLocalized Ft (tangentXt - Dexc) + localizedLambda Ft)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : D) := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let wt (l : Λ) (m : J →₀ ℕ) : ℂ := (lat.1.2.2.2 l + m.sum (fun a e => (e : ℤ) * bulk a) : ℤ)
    let kir := equivariantRestrictionMaps g h rho r hr
    let curves := borelGeneratedCurveSubgroup W[X.over,I]
    let K := equivariantDivisorPairingKernel F curves
    let pack (v : MasterCurveCoordinate N₁[X.over]) : Λ := MasterCurveCoordinate.finAddEquiv _ v
    -- Lattice exponent of 𝔮 = y S⁻¹; χ q is the D_ξ eigenvalue on 𝔮.
    let q : Λ := (0, ![0,1,-1])
    let images := MasterFourierImages X I r hr codimension g (J →₀ ℕ)
    ∀ (f : D → (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
      (bx : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz : Fin (r-1) → (Λ × ℤ) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
      MasterFourierFlatEquations X I r hr codimension g h bulk w f bx bt cz ↔
        ((∀ a, images (fun d m => fourierLeftBulkCoefficient bulk a m •
                (localizedZ F * f d (m + Finsupp.single a 1)))
          (fun l m z => fourierLeftBulkCoefficient bulk a m • bx l (m + Finsupp.single a 1) (z-1))
          (fun l m z => fourierLeftBulkCoefficient bulk a m • bt l (m + Finsupp.single a 1) (z-1))
          (fun j l m z => fourierLeftBulkCoefficient bulk a m • cz j l (m + Finsupp.single a 1) (z-1))) ∧
        (∀ ξ : borelCohomology (ModuleCat.of ℂ ℂ) F 2, ∃ χ : Λ →+ ℂ,
          (∀ β : curves, χ (pack (masterCurveCoordinates X.over I r hr codimension g (QuotientAddGroup.mk' K β))) =
            (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
              (borelApproximation F 2) ℂ 2 ξ).hom (integralToComplexHomology (borelApproximation F 2) 2 β.val)) ∧
          let ξW : LocalizedBorelLoopCohomology F ℂ := (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            (Polynomial.C (DirectSum.of _ 2 ξ) : BorelLoopCohomologyRing F ℂ)
          images (fun d m => (χ (coord d) • localizedZ F + ξW) * f d m)
            (fun l m z => χ l • bx l m (z-1) + (DirectSum.of _ 2 (ConcreteCategory.hom (kir.1 2) ξ) :
                OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) * bx l m z)
            (fun l m z => χ l • bt l m (z-1) + (DirectSum.of _ 2 (ConcreteCategory.hom (kir.2.1 2) ξ) :
                OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ) * bt l m z)
            (fun j l m z =>
              -- Loop-shifted coefficient, split: χ(l.1) Novikov eigenvalue,
              -- `-χ q * l.2/(r-1)` ramification eigenvalue, and
              -- `-χ q * (r/2)/(r-1)` the amplitude derivative z(D_ξ q_j)/q_j.
              (χ l.1 - χ q * (l.2 : ℂ) / ((r : ℂ)-1) - χ q * ((r : ℂ)/2) / ((r : ℂ)-1)) • cz j l m (z-1) +
              (DirectSum.of _ 2 (ConcreteCategory.hom kir.2.2 ξ) :
                OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ) * cz j l m z -
              -- Pullback correction -D_ξ((r-1)λ_j) = -(χ q)·λ_j at ramification +1;
              -- no amplitude derivative enters this term.
              (χ q * lambdaPhase r j.val) • cz j (l.1,l.2+1) m z)) ∧
        -- Grading: ((w - wt - dimW + 1)/2) is μ_W + 1/2 (half twist, master only);
        -- center correction below is +(r-1)λ_j with no z factor (cf. pullback term).
        images (fun d m => ((((w : ℂ) - wt (coord d) m - dimW + 1)/2) • localizedZ F - c1TW) * f d m)
          (fun l m z => (((w : ℂ) - wt l m - dim X)/2) • bx l m (z-1) - cn X * bx l m z)
          (fun l m z => (((w : ℂ) - wt l m - dim Xt)/2) • bt l m (z-1) - cn Xt * bt l m z)
          (fun j l m z => (((w : ℂ) - wt l.1 m + 2 * (l.2 : ℂ) - dim Z)/2) • cz j l m (z-1) -
            cn Z * cz j l m z + (((r : ℂ)-1) * lambdaPhase r j.val) • cz j (l.1,l.2+1) m z)) := by
  intros
  exact Iff.rfl

end HodgeAtoms
