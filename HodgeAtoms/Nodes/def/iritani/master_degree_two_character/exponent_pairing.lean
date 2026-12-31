module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading

import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.component_curve_pairing
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.centre_curve_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.line_bundle_chern_pairing
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_components
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.divisor_derivative.character_ext
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.fixed_center_degree_two_specialization.center_path_connected

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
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

/-- Splitting the third lattice direction off a lattice point `(a, 0, -e, e)`. -/
private theorem character_split_third {N : Type*} [AddCommGroup N] (χ : N × (Fin 3 → ℤ) →+ ℂ)
    (a : N) (e : ℤ) :
    χ (a, ![0, -e, e]) = χ (a, ![0, -e, 0]) + (e : ℂ) * χ (0, ![0, 0, 1]) := by
  rw [← zsmul_eq_mul, ← map_zsmul, ← map_add]
  refine congrArg χ (Prod.ext (by simp) (funext fun i => ?_))
  fin_cases i <;> simp

/-- The value of a character at `(0, (0, 1, -1))` is minus its value at `(0, (0, -1, 1))`. -/
private theorem character_neg_direction {N : Type*} [AddCommGroup N] (χ : N × (Fin 3 → ℤ) →+ ℂ) :
    χ (0, ![0, 1, -1]) = -χ (0, ![0, -1, 1]) := by
  rw [← map_neg]
  refine congrArg χ (Prod.ext neg_zero.symm (funext fun i => ?_))
  fin_cases i <;> rfl

/-- Proper pushforward of numerical curve classes depends only on the map. -/
private theorem properPush_congr {V Y : Scheme.{0}} {v : V ⟶ S} {w : Y ⟶ S} [IsProper v] [IsProper w]
    {f f' : V ⟶ Y} (e : f = f') [IsProper f] [IsProper f'] (hf : f ≫ w = v) (hf' : f' ≫ w = v) (y) :
    properNumericalCurvePushforward f hf y = properNumericalCurvePushforward f' hf' y := by
  subst e
  rfl

open scoped Classical in
/-- The character of an equivariant degree-two class on the curve lattice, at the Novikov exponents of the
curve classes of the base, of the blowup and of the centre, is the pairing of the curve class with the
restriction of the class to the base, the blowup and the centre. On the centre the exponent has a Laurent
part, on which the character is `-χ(q)/(r-1)`. -/
theorem masterCharacter_exponent_pairing (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let data := masterCenterNormalData X I r hr codimension
    let Z := data.1
    let rho := data.2.2.2.2.2.2.2.2.2.2.2.2
    let kir := equivariantRestrictionMaps g h rho r hr
    let curves := borelGeneratedCurveSubgroup W[X.over,I]
    let K := equivariantDivisorPairingKernel F curves
    let pack (v : MasterCurveCoordinate N₁[X.over]) : N₁[X.over] × (Fin 3 → ℤ) :=
      MasterCurveCoordinate.finAddEquiv _ v
    let q : N₁[X.over] × (Fin 3 → ℤ) := (0, ![0,1,-1])
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let numPair (Y : SmoothProjectiveComplexVariety) :=
      letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
      letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType Y.structureMap)
      letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
      letI : SecondCountableTopology (ComplexPoint Y.over) :=
        ComplexPoint.secondCountableTopology Y.over
      Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2
    ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F 2) (χ : N₁[X.over] × (Fin 3 → ℤ) →+ ℂ),
      (∀ β : curves, χ (pack (masterCurveCoordinates X.over I r hr codimension g
          (QuotientAddGroup.mk' K β))) =
        (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
          (borelApproximation F 2) ℂ 2 ξ).hom
            (integralToComplexHomology (borelApproximation F 2) 2 β.val)) →
      (∀ d : effectiveNumericalCurveClasses X.structureMap, χ (ex.1 d) =
        numPair X
          (ConcreteCategory.hom (kir.1 2) ξ) d.val) ∧
      (∀ d : effectiveNumericalCurveClasses Xt.structureMap, χ (ex.2.1 d) =
        numPair Xt
          (ConcreteCategory.hom (kir.2.1 2) ξ) d.val) ∧
      ∀ d : effectiveNumericalCurveClasses Z.structureMap,
        χ (ex.2.2 d).1 - χ q * ((ex.2.2 d).2 : ℂ) / ((r : ℂ) - 1) =
          numPair Z
            (ConcreteCategory.hom kir.2.2 ξ) d.val := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let FX := ComplexPoint X.over
  let Ft := ComplexPoint Bl[X.over,I]
  let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
  letI : MulAction ℂˣ FX := Action.instMulAction (Action.trivial (V := Type) ℂˣ FX)
  letI : ContinuousSMul ℂˣ FX := trivialTorusAction_continuousSMul FX
  letI : MulAction ℂˣ Ft := Action.instMulAction (Action.trivial (V := Type) ℂˣ Ft)
  letI : ContinuousSMul ℂˣ Ft := trivialTorusAction_continuousSMul Ft
  letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
  letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
  letI : PathConnectedSpace FX := smoothConnectedProjectiveComplexPointsPathConnected X.over
  letI : PathConnectedSpace Ft := smoothConnectedProjectiveComplexPointsPathConnected
    (smoothCenterBlowupVariety X I r hr codimension).over
  letI : PathConnectedSpace FZ := smoothConnectedProjectiveComplexPointsPathConnected
    (masterCenterNormalData X I r hr codimension).1.over
  intro F Xt data Z rho kir curves K pack q ex numPair ξ χ hχ
  have hX := fun (t : ℂˣ) (x : FX) => masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
    (iF := g.infinityComponent) (by simp) t x
  have hZ := fun (t : ℂˣ) (z : FZ) => masterFixedInclusion_equivariant g coprod.inr
    (iF := g.centerComponent) (by simp) t z
  have hXt := fun (t : ℂˣ) (x : Ft) => masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
    (iF := g.special) (by simp) t x
  obtain ⟨xX, cX, xZ, cZ, xT, cT, hxX, hxZ, hxT, -, hkX, hkT, hkZ⟩ :=
    masterBorel_degree_two_components X.over I r hr codimension g h rho hX hZ hXt ξ
  obtain ⟨χ', hχ', hcX, hcZ, hcT⟩ := masterCharacter_fixed_directions X.over I r hr codimension g
    hX hZ hXt ξ xX cX xZ cZ xT cT hxX hxZ hxT
  -- The character is determined by its values on the Borel curve classes.
  obtain rfl : χ' = χ := masterCharacter_ext X I r hr codimension g _ _ fun β =>
    (hχ' β).trans (hχ β).symm
  -- Properness of the maps between the fixed components and the blowup.
  letI hWp : IsProper (C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  letI hblow : IsProper I.blowUpπ := by
    letI := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  letI : IsProper (Bl[X.over,I]).hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  have hW : eqToHom (masterBlowup_left X.over I) ≫ C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom =
      (W[X.over,I]).hom := by
    rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc]
  have hcomp {Y : Over S} (j : Y ⟶ W[X.over,I]) :
      (j.left ≫ eqToHom (masterBlowup_left X.over I)) ≫ C[X.over,I].blowUpπ ≫
        (X.over ⊗ Pline).hom = Y.hom := by
    rw [Category.assoc, hW]
    exact Over.w j
  have hprop {Y : Over S} [IsProper Y.hom] (j : Y ⟶ W[X.over,I]) :
      IsProper (j.left ≫ eqToHom (masterBlowup_left X.over I)) := by
    have : IsProper ((j.left ≫ eqToHom (masterBlowup_left X.over I)) ≫ C[X.over,I].blowUpπ ≫
        (X.over ⊗ Pline).hom) := by
      rw [hcomp j]
      infer_instance
    exact IsProper.of_comp _ (C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom)
  have coords := kirwanFixedComponentCoordinates X.over I r hr codimension
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  let exc := degreeOnNumericalQuotient (Bl[X.over,I]).hom g.ordinaryCartier.toInvertibleSheaf.dual
  let push := properNumericalCurvePushforward I.blowUpπ
    (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom)
  let inclPush := properNumericalCurvePushforward I.subschemeι
    (rfl : I.subschemeι ≫ X.over.hom = Z.over.hom)
  letI hsub : IsProper I.subschemeι := inferInstance
  -- Linearity of a pairing in the cohomology class.
  have hlin {H N : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup N] (φ : H →ₗ[ℂ] N →+ ℂ)
      (x y : H) (c : ℂ) (d : N) : φ (x + c • y) d = φ x d + c * φ y d := by
    rw [map_add, map_smul, AddMonoidHom.add_apply]
    rfl
  have hsmul {H N : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup N] (φ : H →ₗ[ℂ] N →+ ℂ)
      (y : H) (c : ℂ) (d : N) : φ (c • y) d = c * φ y d := by
    rw [map_smul]
    rfl
  -- The three component formulas.
  have kX : ∀ y : N₁[X.over], χ' (y, 0) = numPair X xX y := by
    letI := hprop g.infinityComponent
    exact masterCharacter_component_eq_numPair X.over I r hr codimension g X g.infinityComponent
      (hcomp g.infinityComponent) (AddMonoidHom.inl N₁[X.over] (Fin 3 → ℤ))
      (fun y => coords.1 y) (fun _ => rfl) ξ χ' hχ hX xX cX hxX
  have kT : ∀ y : N₁[Xt.over], χ' (push y, ![0, -exc y, 0]) = numPair Xt xT y := by
    let j : Xt.over ⟶ W[X.over,I] := g.special
    letI : IsProper (j.left ≫ eqToHom (masterBlowup_left X.over I)) := hprop (Y := Xt.over) j
    let Φ : N₁[Xt.over] →+ N₁[X.over] × (Fin 3 → ℤ) :=
      AddMonoidHom.mk' (fun y => (push y, ![0, -exc y, 0])) (fun a b => by
        refine Prod.ext (map_add push a b) (funext fun i => ?_)
        fin_cases i
        · rfl
        · change -exc (a + b) = -exc a + -exc b
          exact (congrArg Neg.neg (exc.map_add a b)).trans (neg_add _ _)
        · rfl)
    exact masterCharacter_component_eq_numPair X.over I r hr codimension g Xt j
      (hcomp (Y := Xt.over) j) Φ (fun y => coords.2 y) (fun _ => rfl) ξ χ' hχ hXt xT cT hxT
  have kZ : ∀ y : N₁[Z.over], χ' (inclPush y, 0) = numPair Z xZ y := by
    let j : Z.over ⟶ W[X.over,I] := g.centerComponent
    letI : IsProper (j.left ≫ eqToHom (masterBlowup_left X.over I)) := hprop (Y := Z.over) j
    exact masterCharacter_component_eq_numPair X.over I r hr codimension g Z j
      (hcomp (Y := Z.over) j) ((AddMonoidHom.inl N₁[X.over] (Fin 3 → ℤ)).comp inclPush)
      (fun y => masterCentreComponentCoordinates X.over I r hr codimension g y)
      (fun _ => rfl) ξ χ' hχ hZ xZ cZ hxZ
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_⟩
  · refine (congrArg χ' (masterFourierNovikovExponents_fst_apply X I r hr codimension g d)).trans ?_
    refine (kX d.val).trans ?_
    exact congrArg (fun x => numPair X x d.val) hkX.symm
  · have hD : numPair Xt (masterExceptionalDivisorClass X.over I g) d.val = (exc d.val : ℂ) := by
      letI : IsLocallyNoetherian Xt.over.left := inferInstanceAs (IsLocallyNoetherian Xt.scheme)
      letI : LocallyOfFiniteType (Xt.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType Xt.structureMap)
      letI : SecondCountableTopology (ComplexPoint Xt.over) :=
        ComplexPoint.secondCountableTopology Xt.over
      letI : CompactSpace (ComplexPoint Xt.over) := IsProjective.complexPoint_compactSpace
      refine (congrArg (fun x => numPair Xt x d.val)
        (masterExceptionalDivisorClass_eq X.over I g)).trans ?_
      exact numericalPairing_complexFirstChern Xt.over (TopologicalSpace.dim Xt.over.left)
        g.ordinaryCartier.toInvertibleSheaf.dual d.val
    refine (congrArg χ'
      (masterFourierNovikovExponents_blowup_apply X I r hr codimension g d)).trans ?_
    refine (character_split_third χ' (push d.val) (exc d.val)).trans ?_
    refine Eq.trans ?_ (congrArg (fun x => numPair Xt x d.val) hkT.symm)
    refine Eq.trans ?_ (hlin (numPair Xt) xT (masterExceptionalDivisorClass X.over I g) cT
      d.val).symm
    exact congrArg₂ (· + ·) (kT d.val)
      ((mul_comm _ _).trans (congrArg₂ (· * ·) hcT hD.symm))
  · have hR : numPair Z rho d.val = ((ex.2.2 d).2 : ℂ) := by
      letI : IsLocallyNoetherian Z.over.left := inferInstanceAs (IsLocallyNoetherian Z.scheme)
      letI : LocallyOfFiniteType (Z.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (LocallyOfFiniteType Z.structureMap)
      letI : SecondCountableTopology (ComplexPoint Z.over) :=
        ComplexPoint.secondCountableTopology Z.over
      letI : SmoothOfRelativeDimension data.2.2.1 Z.over.hom := data.2.2.2.1
      have e : rho = complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2
          (algebraicLineBundleFirstChernClass Z.over data.2.2.1
            ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant Z.scheme r).obj
              data.2.2.2.2.2.2.1)) :=
        congrArg (complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2)
          (algebraicVectorBundleFirstChernClass_eq_determinant Z.over data.2.2.1 r
            data.2.2.2.2.2.2.1)
      rw [masterFourierNovikovExponents_center_snd X I r hr codimension g d]
      refine (congrArg (fun x => numPair Z x d.val) e).trans ?_
      exact numericalPairing_complexIntegral_chern Z.over (TopologicalSpace.dim Z.over.left)
        data.2.2.1 _ d.val
    have h1 : χ' (ex.2.2 d).1 = numPair Z xZ d.val := by
      refine Eq.trans (congrArg χ' ?_) (kZ d.val)
      refine (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d).trans ?_
      refine Prod.ext ?_ rfl
      let incl : Z.scheme ⟶ X.scheme := data.2.1.hom.left ≫ I.subschemeι
      have hincl : incl = I.subschemeι := Category.id_comp I.subschemeι
      letI hp' : @IsProper Z.scheme X.scheme I.subschemeι := hsub
      letI hp : IsProper incl := by
        rw [hincl]
        exact hp'
      have hbase : incl ≫ X.structureMap = Z.structureMap := by
        rw [Category.assoc]
        exact Over.w data.2.1.hom
      exact properPush_congr (V := Z.scheme) (Y := X.scheme) (v := Z.over.hom) (w := X.over.hom)
        (f := incl) (f' := I.subschemeι) hincl hbase rfl d.val
    have hq : χ' q = -cZ := (character_neg_direction χ').trans (congrArg Neg.neg hcZ)
    refine Eq.trans ?_ (congrArg (fun x => numPair Z x d.val) hkZ.symm)
    refine Eq.trans ?_ (hlin (numPair Z) xZ (((r : ℂ) - 1)⁻¹ • rho) cZ d.val).symm
    refine Eq.trans ?_ (congrArg (fun t => numPair Z xZ d.val + cZ * t)
      (hsmul (numPair Z) rho ((r : ℂ) - 1)⁻¹ d.val)).symm
    refine Eq.trans ?_ (congrArg (fun t => numPair Z xZ d.val + cZ * (((r : ℂ) - 1)⁻¹ * t))
      hR).symm
    refine (congrArg₂ (fun a b => a - b * ((ex.2.2 d).2 : ℂ) / ((r : ℂ) - 1)) h1 hq).trans ?_
    ring

end HodgeAtoms
