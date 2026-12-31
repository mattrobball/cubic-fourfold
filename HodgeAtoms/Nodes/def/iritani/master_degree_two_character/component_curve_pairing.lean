module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.borel_fibre_restriction
public import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.num_pairing_curve
public import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.fibre_curve_coords
public import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.fixed_point_pushforward.kronecker_pushforward
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.point_continuous_map_comp
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child1_lam_weight_fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.numerical_curve_map_generators
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_comp

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.Singular
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj Manifold ContDiff
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Evaluating the character from the curve-pairing hypothesis on the fibre curve class of a
curve in a fixed component `j : Y → W`, using the restriction data of the class `ξ` to `Y`,
gives the numerical pairing of the ordinary part of `ξ|_Y` with the curve class in `Y`. -/
theorem masterCharacter_fibreCurve_eq_numPair
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    [IsProper (masterBlowup X I).hom]
    (Y : SmoothProjectiveComplexVariety) (j : Y.over ⟶ W[X,I])
    (C : Over S) [SmoothOfRelativeDimension 1 C.hom] [IsProjective C.hom]
    [ConnectedSpace C.left] [AlgebraicGeometry.IsNoetherian C.left]
    (h : C ⟶ Y.over) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Y.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint Y.over)
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2)
      (χ : N₁[X] × (Fin 3 → ℤ) →+ ℂ)
      (_ : ∀ β : borelGeneratedCurveSubgroup W[X,I],
        χ (MasterCurveCoordinate.finAddEquiv N₁[X]
          (masterCurveCoordinates X I r hr hcodim g
            (QuotientAddGroup.mk' (equivariantDivisorPairingKernel (ComplexPoint W[X,I])
              (borelGeneratedCurveSubgroup W[X,I])) β))) =
          (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
            (borelApproximation (ComplexPoint W[X,I]) 2) ℂ 2 ξ).hom
            (integralToComplexHomology (borelApproximation (ComplexPoint W[X,I]) 2) 2 β.val))
      (hj : ∀ (t : ℂˣ) (y : ComplexPoint Y.over),
        Point.continuousMap j (t • y) = t • Point.continuousMap j y)
      (x : (TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (c : ℂ)
      (_ : DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap j) hj 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint Y.over) (fun _ _ => rfl) (DirectSum.of (fun k : ℕ =>
          ((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          c • borelLambda (ComplexPoint Y.over) ℂ),
      χ (MasterCurveCoordinate.finAddEquiv N₁[X]
        (masterCurveCoordinates X I r hr hcodim g
          (masterFibreCurveClass W[X,I] C (h ≫ j)))) =
        Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2 x
          (numericalCurveClassOfMap Y.structureMap h.left) := by
  classical
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint Y.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Y.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint Y.over)
  letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
  letI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  intro ξ χ hχ hj x c hres
  -- The Borel homology class representing the fibre curve of `f = h ≫ j`.
  let f : C ⟶ W[X,I] := h ≫ j
  let fundC := Classical.choose (integral_complex_fundamental_class 1 C)
  let hc : ∀ (z : ComplexPoint C) (φ₀ : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ)),
      φ₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) →
      ∀ hz : z ∈ φ₀.source,
        (relativeHomologyProjection ℤ (pointComplementPair z) 2).hom fundC =
          chartLocalClass 1 φ₀ z hz :=
    (Classical.choose_spec (integral_complex_fundamental_class 1 C)).1
  let mapC : TopCat.of (ComplexPoint C) ⟶ borelApproximation (ComplexPoint W[X,I]) 2 :=
    TopCat.ofHom (Point.continuousMap f) ≫ borelFibreInclusion (ComplexPoint W[X,I]) 2
  let βval := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).map mapC).hom fundC
  have hmem : βval ∈ borelGeneratedCurveSubgroup W[X,I] := by
    apply AddSubgroup.subset_closure
    left
    exact ⟨C, inferInstance, inferInstance, inferInstance, f, rfl⟩
  let β : borelGeneratedCurveSubgroup W[X,I] := ⟨βval, hmem⟩
  have hmk : masterFibreCurveClass W[X,I] C f =
      QuotientAddGroup.mk' (equivariantDivisorPairingKernel (ComplexPoint W[X,I])
        (borelGeneratedCurveSubgroup W[X,I])) β := rfl
  -- Apply the character hypothesis to this curve class.
  have hchar := hχ β
  rw [← hmk] at hchar
  refine hchar.trans ?_
  -- Identify the Borel Kronecker pairing with the ordinary pairing on `Y`.
  rw [← singularKronecker_integralToComplexHomology_naturality mapC ξ fundC]
  change (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
    (TopCat.of (ComplexPoint C)) ℂ 2
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        mapC 2).hom ξ)).hom (integralToComplexHomology (ComplexPoint C) 2 fundC) = _
  -- Rewrite the pullback along `mapC` as pullback along `h` of pullback along `j`.
  have hcomp : mapC = TopCat.ofHom (Point.continuousMap h) ≫
      (TopCat.ofHom (Point.continuousMap j) ≫ borelFibreInclusion (ComplexPoint W[X,I]) 2) := by
    dsimp only [mapC, f]
    rw [Point_continuousMap_comp h j]
    ext z
    rfl
  have hj_eq := masterBorelFibre_restriction_eq (F := ComplexPoint Y.over)
    (Y := ComplexPoint W[X,I]) (fun _ _ => rfl) (Point.continuousMap j) hj ξ x c hres
  have he : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        mapC 2).hom ξ =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap h)) 2).hom x := by
    rw [hcomp, TopCat.singularCohomologyMap_comp, ← hj_eq]
    rfl
  rw [he]
  -- Pushforward naturality along `h`, then the numerical pairing on `Y`.
  exact (singularKronecker_integralToComplexHomology_naturality
    (TopCat.ofHom (Point.continuousMap h)) x fundC).trans
      (masterNumPair_curve Y C h fundC hc x).symm

/-- The lattice coordinates of the fibre class of a curve in a fixed component `j : Y → W` are the
coordinates of the numerical class pushed forward along `j`. -/
theorem masterFibreCurveClass_component
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    [IsProper (masterBlowup X I).hom] [IsProper (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom)]
    (Y : Over S) [IsProper Y.hom] (j : Y ⟶ W[X,I])
    [IsProper (j.left ≫ eqToHom (masterBlowup_left X I))]
    (hj : (j.left ≫ eqToHom (masterBlowup_left X I)) ≫ C[X,I].blowUpπ ≫ (X ⊗ Pline).hom = Y.hom)
    (Φ : N₁[Y] →+ N₁[X] × (Fin 3 → ℤ))
    (hΦ : ∀ y, (equivariantCurveLattice ℂ X I r hr hcodim
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1.2.1
        (properNumericalCurvePushforward (j.left ≫ eqToHom (masterBlowup_left X I)) hj y) = Φ y)
    (hΦ' : ∀ y, (Φ y).2 2 = 0)
    (C : Over S) [SmoothOfRelativeDimension 1 C.hom] [IsProjective C.hom]
    [ConnectedSpace C.left] [AlgebraicGeometry.IsNoetherian C.left] (h : C ⟶ Y) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    MasterCurveCoordinate.finAddEquiv N₁[X]
      (masterCurveCoordinates X I r hr hcodim g
        (masterFibreCurveClass W[X,I] C (h ≫ j))) =
      Φ (numericalCurveClassOfMap Y.hom h.left) := by
  letI : C.left.Over S := ⟨C.hom⟩
  have : SmoothOfRelativeDimension 1 (C.left ↘ S) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 C.hom)
  have : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
  have : AlgebraicGeometry.IsReduced C.left := isReduced_of_smooth C.hom
  have : IrreducibleSpace C.left := irreducibleSpace_of_smooth_connectedSpace C.hom
  have : AlgebraicGeometry.IsIntegral C.left :=
    isIntegral_of_irreducibleSpace_of_isReduced C.left
  have : IsProper (C.left ↘ Spec (CommRingCat.of ℂ)) := inferInstanceAs (IsProper C.hom)
  have : C.left.IsCurveOver ℂ := Scheme.IsCurveOver.of_smooth ℂ C.left
  have hpush := properNumericalCurvePushforward_numericalCurveClassOfMap_comp (K := ℂ)
    (j.left ≫ eqToHom (masterBlowup_left X I)) hj h.left (Over.w h)
  have hleft : (h ≫ j).left ≫ eqToHom (masterBlowup_left X I) =
      h.left ≫ j.left ≫ eqToHom (masterBlowup_left X I) := by
    rw [Over.comp_left, Category.assoc]
  have hv := hΦ (numericalCurveClassOfMap Y.hom h.left)
  rw [hpush, ← hleft] at hv
  refine (masterFibreCurveClass_pack X I r hr hcodim g C (h ≫ j)).trans ?_
  rw [hv]
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i
  · rfl
  · rfl
  · exact (hΦ' _).symm

/-- The character of `ξ` on the lattice coordinates `Φ y` of the classes pushed in from a fixed
component `j : Y → W` is the numerical pairing of the ordinary part of `ξ|_Y` with `y`: both sides
are additive in `y`, and the classes of smooth curves generate. -/
theorem masterCharacter_component_eq_numPair
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    [IsProper (masterBlowup X I).hom]
    (Y : SmoothProjectiveComplexVariety) (j : Y.over ⟶ W[X,I])
    [IsProper Y.over.hom] [IsProper (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom)]
    [IsProper (j.left ≫ eqToHom (masterBlowup_left X I))]
    (hj' : (j.left ≫ eqToHom (masterBlowup_left X I)) ≫ C[X,I].blowUpπ ≫ (X ⊗ Pline).hom =
      Y.over.hom)
    (Φ : N₁[Y.over] →+ N₁[X] × (Fin 3 → ℤ))
    (hΦ : ∀ y, (equivariantCurveLattice ℂ X I r hr hcodim
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1.2.1
        (properNumericalCurvePushforward (j.left ≫ eqToHom (masterBlowup_left X I)) hj' y) = Φ y)
    (hΦ' : ∀ y, (Φ y).2 2 = 0) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Y.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint Y.over)
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) 2)
      (χ : N₁[X] × (Fin 3 → ℤ) →+ ℂ)
      (_ : ∀ β : borelGeneratedCurveSubgroup W[X,I],
        χ (MasterCurveCoordinate.finAddEquiv N₁[X]
          (masterCurveCoordinates X I r hr hcodim g
            (QuotientAddGroup.mk' (equivariantDivisorPairingKernel (ComplexPoint W[X,I])
              (borelGeneratedCurveSubgroup W[X,I])) β))) =
          (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
            (borelApproximation (ComplexPoint W[X,I]) 2) ℂ 2 ξ).hom
            (integralToComplexHomology (borelApproximation (ComplexPoint W[X,I]) 2) 2 β.val))
      (hj : ∀ (t : ℂˣ) (y : ComplexPoint Y.over),
        Point.continuousMap j (t • y) = t • Point.continuousMap j y)
      (x : (TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (c : ℂ)
      (_ : DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap j) hj 2).hom ξ) =
        ordinaryToBorelCohomology (ComplexPoint Y.over) (fun _ _ => rfl) (DirectSum.of (fun k : ℕ =>
          ((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          c • borelLambda (ComplexPoint Y.over) ℂ),
      ∀ y : N₁[Y.over], χ (Φ y) =
        Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2 x y := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint Y.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Y.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint Y.over)
  letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
  letI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  intro ξ χ hχ hj x c hres y
  let p : N₁[Y.over] →+ ℂ :=
    Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2 x
  have htop : (χ.comp Φ).eqLocus p = ⊤ := by
    refine numericalCurveMapGenerators Y.over _ ?_
    intro C _ _ _ _ h
    change χ (Φ (numericalCurveClassOfMap Y.structureMap h.left)) = p _
    refine (congrArg χ
      (masterFibreCurveClass_component X I r hr hcodim g Y.over j hj' Φ hΦ hΦ' C h).symm).trans ?_
    exact masterCharacter_fibreCurve_eq_numPair X I r hr hcodim g Y j C h ξ χ hχ hj x c hres
  have hy : y ∈ (χ.comp Φ).eqLocus p := htop ▸ AddSubgroup.mem_top y
  exact hy

end HodgeAtoms
