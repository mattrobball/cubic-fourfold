module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.character_components
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child1_xi_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child1_lam_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum TensorProduct BigOperators Classical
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

/-- The weight of a degree-two Borel class of the master blowup takes the three values of
`cX`, `cZ`, `cT` on the three fixed directions determined by the restrictions. -/
theorem masterWeight_of_restrictions
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    [PathConnectedSpace (ComplexPoint X)] [PathConnectedSpace (ComplexPoint Z[X,I])]
    [PathConnectedSpace (ComplexPoint Bl[X,I])]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    let NX := N₁[X]
    let unpack : (NX × (Fin 3 → ℤ)) →+ MasterCurveCoordinate NX :=
      (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
    let weight (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2) :
        (NX × (Fin 3 → ℤ)) →+ ℂ :=
      (masterNumericalCharacter W[X,I] ξ
        (masterNumericalPairingKernel X I r hr hcodim g ξ)).comp
        ((masterCurveCoordinates X I r hr hcodim g).symm.toAddMonoidHom.comp unpack)
    ∀ (hX : ∀ (t : ℂˣ) (x : ComplexPoint X),
        Point.continuousMap g.infinityComponent (t • x) =
          t • Point.continuousMap g.infinityComponent x)
      (hZ : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
        Point.continuousMap g.centerComponent (t • z) =
          t • Point.continuousMap g.centerComponent z)
      (hXt : ∀ (t : ℂˣ) (xt : ComplexPoint Bl[X,I]),
        Point.continuousMap g.special (t • xt) =
          t • Point.continuousMap g.special xt)
      (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2)
      (xX : (TopCat.of (ComplexPoint X)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (cX : ℂ)
      (xZ : (TopCat.of (ComplexPoint Z[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (cZ : ℂ)
      (xT : (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (cT : ℂ),
      (DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.infinityComponent) hX 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint X)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 xX) +
          cX • borelLambda (ComplexPoint X) ℂ) →
      (DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.centerComponent) hZ 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint Z[X,I]) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 xZ) +
          cZ • borelLambda (ComplexPoint Z[X,I]) ℂ) →
      (DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.special) hXt 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 xT) +
          cT • borelLambda (ComplexPoint Bl[X,I]) ℂ) →
      weight ξ (0, ![-1, 0, 1]) = cX ∧
        weight ξ (0, ![0, -1, 1]) = cZ ∧ weight ξ (0, ![0, 0, 1]) = cT := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  intro NX unpack weight hX hZ hXt ξ xX cX xZ cZ xT cT hxX hxZ hxT
  obtain ⟨χ0, hχ0, hXc, hZc, hTc⟩ :=
    masterCharacter_fixed_directions X I r hr hcodim g hX hZ hXt ξ xX cX xZ cZ xT cT
      hxX hxZ hxT
  have hχeq : χ0 = weight ξ := by
    refine AddMonoidHom.ext fun d => ?_
    obtain ⟨β, hβ⟩ := QuotientAddGroup.mk'_surjective
      (equivariantDivisorPairingKernel (ComplexPoint W[X,I])
        (borelGeneratedCurveSubgroup W[X,I]))
      ((masterCurveCoordinates X I r hr hcodim g).symm
        ((MasterCurveCoordinate.finAddEquiv NX).symm d))
    have hd : (MasterCurveCoordinate.finAddEquiv NX)
        ((masterCurveCoordinates X I r hr hcodim g)
          ((masterCurveCoordinates X I r hr hcodim g).symm
            ((MasterCurveCoordinate.finAddEquiv NX).symm d))) = d := by
      rw [(masterCurveCoordinates X I r hr hcodim g).apply_symm_apply]
      exact (MasterCurveCoordinate.finAddEquiv NX).apply_symm_apply d
    have hd' : (MasterCurveCoordinate.finAddEquiv NX)
        ((masterCurveCoordinates X I r hr hcodim g)
          (QuotientAddGroup.mk' _ β)) = d := by
      rw [hβ]
      exact hd
    have hleft : χ0 d = χ0 ((MasterCurveCoordinate.finAddEquiv NX)
        ((masterCurveCoordinates X I r hr hcodim g)
          (QuotientAddGroup.mk' _ β))) :=
      congrArg χ0 hd'.symm
    have hw : weight ξ d = (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelApproximation (ComplexPoint W[X,I]) 2) ℂ 2 ξ).hom
        (integralToComplexHomology (borelApproximation (ComplexPoint W[X,I]) 2) 2 β.1) := by
      have hγ : weight ξ d = masterNumericalCharacter W[X,I] ξ
          (masterNumericalPairingKernel X I r hr hcodim g ξ)
          ((masterCurveCoordinates X I r hr hcodim g).symm
            ((MasterCurveCoordinate.finAddEquiv NX).symm d)) := rfl
      refine hγ.trans ?_
      rw [← hβ]
      exact masterNumericalCharacter_mk W[X,I] ξ
        (masterNumericalPairingKernel X I r hr hcodim g ξ) β
    exact hleft.trans ((hχ0 β).trans hw.symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hχeq]; exact hXc
  · rw [← hχeq]; exact hZc
  · rw [← hχeq]; exact hTc

/-- The weight on the vertical lattice coordinates is the linear combination of the three
restriction coefficients. -/
theorem masterWeight_vertical
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    [PathConnectedSpace (ComplexPoint X)] [PathConnectedSpace (ComplexPoint Z[X,I])]
    [PathConnectedSpace (ComplexPoint Bl[X,I])]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    let NX := N₁[X]
    let unpack : (NX × (Fin 3 → ℤ)) →+ MasterCurveCoordinate NX :=
      (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
    let weight (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2) :
        (NX × (Fin 3 → ℤ)) →+ ℂ :=
      (masterNumericalCharacter W[X,I] ξ
        (masterNumericalPairingKernel X I r hr hcodim g ξ)).comp
        ((masterCurveCoordinates X I r hr hcodim g).symm.toAddMonoidHom.comp unpack)
    ∀ (hX : ∀ (t : ℂˣ) (x : ComplexPoint X),
        Point.continuousMap g.infinityComponent (t • x) =
          t • Point.continuousMap g.infinityComponent x)
      (hZ : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
        Point.continuousMap g.centerComponent (t • z) =
          t • Point.continuousMap g.centerComponent z)
      (hXt : ∀ (t : ℂˣ) (xt : ComplexPoint Bl[X,I]),
        Point.continuousMap g.special (t • xt) =
          t • Point.continuousMap g.special xt)
      (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2)
      (xX : (TopCat.of (ComplexPoint X)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (cX : ℂ)
      (xZ : (TopCat.of (ComplexPoint Z[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (cZ : ℂ)
      (xT : (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (cT : ℂ),
      (DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.infinityComponent) hX 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint X)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 xX) +
          cX • borelLambda (ComplexPoint X) ℂ) →
      (DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.centerComponent) hZ 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint Z[X,I]) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 xZ) +
          cZ • borelLambda (ComplexPoint Z[X,I]) ℂ) →
      (DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap g.special) hXt 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 xT) +
          cT • borelLambda (ComplexPoint Bl[X,I]) ℂ) →
      ∀ v : Fin 3 → ℤ,
        weight ξ (0, v) =
          (cT - cX) * (v 0 : ℂ) + (cT - cZ) * (v 1 : ℂ) + cT * (v 2 : ℂ) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  intro NX unpack weight hX hZ hXt ξ xX cX xZ cZ xT cT hxX hxZ hxT v
  obtain ⟨hX0, hZ0, hT0⟩ :=
    masterWeight_of_restrictions X I r hr hcodim g h hX hZ hXt ξ xX cX xZ cZ xT cT
      hxX hxZ hxT
  have hsplit : ((0 : NX), v) = -(v 0) • ((0 : NX), (![-1, 0, 1] : Fin 3 → ℤ)) -
      (v 1) • ((0 : NX), (![0, -1, 1] : Fin 3 → ℤ)) +
      (v 0 + v 1 + v 2) • ((0 : NX), (![0, 0, 1] : Fin 3 → ℤ)) := by
    apply Prod.ext
    · simp
    · ext i
      fin_cases i <;> simp [Pi.neg_apply] <;> ring
  calc
    weight ξ (0, v)
        = weight ξ (-(v 0) • ((0 : NX), (![-1, 0, 1] : Fin 3 → ℤ)) -
            (v 1) • ((0 : NX), (![0, -1, 1] : Fin 3 → ℤ)) +
            (v 0 + v 1 + v 2) • ((0 : NX), (![0, 0, 1] : Fin 3 → ℤ))) := by rw [hsplit]
    _ = (-(v 0)) • weight ξ (0, (![-1, 0, 1] : Fin 3 → ℤ)) -
          (v 1) • weight ξ (0, (![0, -1, 1] : Fin 3 → ℤ)) +
          (v 0 + v 1 + v 2) • weight ξ (0, (![0, 0, 1] : Fin 3 → ℤ)) := by
        simp only [map_add, map_sub, map_zsmul, map_neg]
    _ = (-(v 0)) • cX - (v 1) • cZ + (v 0 + v 1 + v 2) • cT := by
        rw [hX0, hZ0, hT0]
    _ = (cT - cX) * (v 0 : ℂ) + (cT - cZ) * (v 1 : ℂ) + cT * (v 2 : ℂ) := by
        simp only [zsmul_eq_mul]
        push_cast
        ring

/-- The weight is additive in the Borel cohomology class. -/
theorem masterWeight_add
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    [PathConnectedSpace (ComplexPoint X)] [PathConnectedSpace (ComplexPoint Z[X,I])]
    [PathConnectedSpace (ComplexPoint Bl[X,I])]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    let NX := N₁[X]
    let unpack : (NX × (Fin 3 → ℤ)) →+ MasterCurveCoordinate NX :=
      (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
    let weight (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2) :
        (NX × (Fin 3 → ℤ)) →+ ℂ :=
      (masterNumericalCharacter W[X,I] ξ
        (masterNumericalPairingKernel X I r hr hcodim g ξ)).comp
        ((masterCurveCoordinates X I r hr hcodim g).symm.toAddMonoidHom.comp unpack)
    ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2)
      (eta : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2)
      (d : NX × (Fin 3 → ℤ)),
      weight (ξ + eta) d = weight ξ d + weight eta d := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  intro NX unpack weight ξ eta d
  obtain ⟨β, hβ⟩ := QuotientAddGroup.mk'_surjective
    (equivariantDivisorPairingKernel (ComplexPoint W[X,I])
      (borelGeneratedCurveSubgroup W[X,I]))
    ((masterCurveCoordinates X I r hr hcodim g).symm
      ((MasterCurveCoordinate.finAddEquiv NX).symm d))
  have hval : ∀ x : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2,
      weight x d = (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelApproximation (ComplexPoint W[X,I]) 2) ℂ 2 x).hom
        (integralToComplexHomology (borelApproximation (ComplexPoint W[X,I]) 2) 2 β.1) := by
    intro x
    have hγ : weight x d = masterNumericalCharacter W[X,I] x
        (masterNumericalPairingKernel X I r hr hcodim g x)
        ((masterCurveCoordinates X I r hr hcodim g).symm
          ((MasterCurveCoordinate.finAddEquiv NX).symm d)) := rfl
    refine hγ.trans ?_
    rw [← hβ]
    exact masterNumericalCharacter_mk W[X,I] x
      (masterNumericalPairingKernel X I r hr hcodim g x) β
  rw [hval (ξ + eta), hval ξ, hval eta]
  have hkr : (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelApproximation (ComplexPoint W[X,I]) 2) ℂ 2)
      (ξ + eta) = (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelApproximation (ComplexPoint W[X,I]) 2) ℂ 2) ξ +
      (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelApproximation (ComplexPoint W[X,I]) 2) ℂ 2) eta :=
    map_add (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelApproximation (ComplexPoint W[X,I]) 2) ℂ 2) ξ eta
  rw [hkr, ModuleCat.hom_add, LinearMap.add_apply]

/-- The weight is complex-linear in the Borel cohomology class. -/
theorem masterWeight_smul
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    [PathConnectedSpace (ComplexPoint X)] [PathConnectedSpace (ComplexPoint Z[X,I])]
    [PathConnectedSpace (ComplexPoint Bl[X,I])]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    let NX := N₁[X]
    let unpack : (NX × (Fin 3 → ℤ)) →+ MasterCurveCoordinate NX :=
      (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
    let weight (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2) :
        (NX × (Fin 3 → ℤ)) →+ ℂ :=
      (masterNumericalCharacter W[X,I] ξ
        (masterNumericalPairingKernel X I r hr hcodim g ξ)).comp
        ((masterCurveCoordinates X I r hr hcodim g).symm.toAddMonoidHom.comp unpack)
    ∀ (c : ℂ) (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2)
      (d : NX × (Fin 3 → ℤ)),
      weight (c • ξ) d = c * weight ξ d := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  intro NX unpack weight c ξ d
  obtain ⟨β, hβ⟩ := QuotientAddGroup.mk'_surjective
    (equivariantDivisorPairingKernel (ComplexPoint W[X,I])
      (borelGeneratedCurveSubgroup W[X,I]))
    ((masterCurveCoordinates X I r hr hcodim g).symm
      ((MasterCurveCoordinate.finAddEquiv NX).symm d))
  have hval : ∀ x : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2,
      weight x d = (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelApproximation (ComplexPoint W[X,I]) 2) ℂ 2 x).hom
        (integralToComplexHomology (borelApproximation (ComplexPoint W[X,I]) 2) 2 β.1) := by
    intro x
    have hγ : weight x d = masterNumericalCharacter W[X,I] x
        (masterNumericalPairingKernel X I r hr hcodim g x)
        ((masterCurveCoordinates X I r hr hcodim g).symm
          ((MasterCurveCoordinate.finAddEquiv NX).symm d)) := rfl
    refine hγ.trans ?_
    rw [← hβ]
    exact masterNumericalCharacter_mk W[X,I] x
      (masterNumericalPairingKernel X I r hr hcodim g x) β
  rw [hval (c • ξ), hval ξ]
  have hkr : (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelApproximation (ComplexPoint W[X,I]) 2) ℂ 2)
      (c • ξ) = c • (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelApproximation (ComplexPoint W[X,I]) 2) ℂ 2) ξ :=
    map_smul (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelApproximation (ComplexPoint W[X,I]) 2) ℂ 2) c ξ
  rw [hkr, ModuleCat.hom_smul, LinearMap.smul_apply]
  rfl

/-- The vertical weight map is surjective onto the three vertical directions. -/
theorem vert_surjective
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    [PathConnectedSpace (ComplexPoint X)] [PathConnectedSpace (ComplexPoint Z[X,I])]
    [PathConnectedSpace (ComplexPoint Bl[X,I])]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    let NX := N₁[X]
    let unpack : (NX × (Fin 3 → ℤ)) →+ MasterCurveCoordinate NX :=
      (MasterCurveCoordinate.finAddEquiv NX).symm.toAddMonoidHom
    let weight (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2) :
        (NX × (Fin 3 → ℤ)) →+ ℂ :=
      (masterNumericalCharacter W[X,I] ξ
        (masterNumericalPairingKernel X I r hr hcodim g ξ)).comp
        ((masterCurveCoordinates X I r hr hcodim g).symm.toAddMonoidHom.comp unpack)
    Function.Surjective (fun ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2 =>
      fun i : Fin 3 => weight ξ (0, Pi.single i 1)) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  intro NX unpack weight y
  classical
  let V : SmoothProjectiveComplexVariety :=
    { scheme := X.left, isIntegral := inferInstance, structureMap := X.hom,
      smooth := inferInstance, projective := inferInstance }
  haveI : AlgebraicGeometry.IsIntegral V.over.left := V.isIntegral
  haveI : Smooth V.over.hom := V.smooth
  haveI : IsProjective V.over.hom := V.projective
  haveI : Smooth (I.subschemeι ≫ V.over.hom) := by
    change Smooth (I.subschemeι ≫ X.hom)
    infer_instance
  have h1 := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.divisorDirections_child1_xi_weight
      V I r hr hcodim g h
  have h2 := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.divisorDirections_child1_lam_weight
    V I r hr hcodim g h
  dsimp only at h1 h2
  obtain ⟨ξX, h1X, h1Z, h1Xt, h1w⟩ := h1
  let ξ1 : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2 := ξX
  have h1w' : ∀ d : NX × (Fin 3 → ℤ), weight ξ1 d = (((d.2 0 : ℤ)) : ℂ) := by
    intro d
    exact h1w d
  have hex2 : ∃ ξ2 : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2,
      ∀ d, weight ξ2 d = (((d.2 1 + d.2 2 : ℤ)) : ℂ) := by
    exact ⟨_, h2⟩
  obtain ⟨ξ2, h2w⟩ := hex2
  let ξ3 : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2 :=
    (borelLambda (ComplexPoint W[X,I]) ℂ) 2
  have hXinf : ∀ (t : ℂˣ) (x : ComplexPoint X),
      Point.continuousMap g.infinityComponent (t • x) =
        t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hZcen : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
      Point.continuousMap g.centerComponent (t • z) =
        t • Point.continuousMap g.centerComponent z :=
    masterFixedInclusion_equivariant g coprod.inr
      (iF := g.centerComponent) (by simp)
  have hXtspe : ∀ (t : ℂˣ) (xt : ComplexPoint Bl[X,I]),
      Point.continuousMap g.special (t • xt) =
        t • Point.continuousMap g.special xt :=
    masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
      (iF := g.special) (by simp)
  have hXr : DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap g.infinityComponent) hXinf 2).hom ξ3) =
      ordinaryToBorelCohomology (ComplexPoint X) (fun _ _ => rfl)
        (DirectSum.of (fun k : ℕ =>
          ((TopCat.of (ComplexPoint X)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 0) +
        (1 : ℂ) • borelLambda (ComplexPoint X) ℂ := by
    simp only [ξ3, borelRestriction_borelLambda_two, of_borelLambda_two]
    simp
  have hZr : DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap g.centerComponent) hZcen 2).hom ξ3) =
      ordinaryToBorelCohomology (ComplexPoint Z[X,I]) (fun _ _ => rfl)
        (DirectSum.of (fun k : ℕ =>
          ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 0) +
        (1 : ℂ) • borelLambda (ComplexPoint Z[X,I]) ℂ := by
    simp only [ξ3, borelRestriction_borelLambda_two, of_borelLambda_two]
    simp
  have hXtr : DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap g.special) hXtspe 2).hom ξ3) =
      ordinaryToBorelCohomology (ComplexPoint Bl[X,I]) (fun _ _ => rfl)
        (DirectSum.of (fun k : ℕ =>
          ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 0) +
        (1 : ℂ) • borelLambda (ComplexPoint Bl[X,I]) ℂ := by
    simp only [ξ3, borelRestriction_borelLambda_two, of_borelLambda_two]
    simp
  have h3w : ∀ v : Fin 3 → ℤ, weight ξ3 (0, v) = (v 2 : ℂ) := by
    intro v
    have h3v := masterWeight_vertical X I r hr hcodim g h hXinf hZcen hXtspe ξ3
      0 1 0 1 0 1 hXr hZr hXtr v
    dsimp only [weight, unpack]
    simpa using h3v
  let ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2 :=
    y 0 • ξ1 + y 1 • ξ2 + (y 2 - y 1) • ξ3
  have hlin : ∀ d : NX × (Fin 3 → ℤ),
      weight ξ d = y 0 * weight ξ1 d + y 1 * weight ξ2 d +
        (y 2 - y 1) * weight ξ3 d := by
    intro d
    dsimp only [ξ]
    rw [masterWeight_add X I r hr hcodim g h (y 0 • ξ1 + y 1 • ξ2)
        ((y 2 - y 1) • ξ3) d,
      masterWeight_add X I r hr hcodim g h (y 0 • ξ1) (y 1 • ξ2) d,
      masterWeight_smul X I r hr hcodim g h (y 0) ξ1 d,
      masterWeight_smul X I r hr hcodim g h (y 1) ξ2 d,
      masterWeight_smul X I r hr hcodim g h (y 2 - y 1) ξ3 d]
  refine ⟨ξ, ?_⟩
  funext i
  change weight ξ (0, Pi.single i 1) = y i
  rw [hlin, h1w', h2w, h3w]
  fin_cases i <;> simp [Pi.single_apply] <;> ring

end HodgeAtoms
