module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantDegreeTwoCharacter
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.fibre_curve_coords
import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_character.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_two_character.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.fibre_character

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- On ordinary effective classes the character of an equivariant class of degree two is its pairing
with the class. -/
@[blueprint "HodgeAtoms.masterCurveDegreeTwoCharacter_effective"]
theorem masterCurveDegreeTwoCharacter_effective :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (ξ : borelCohomology (ModuleCat.of ℂ ℂ) F[X, I] 2) (e : D[X, I]),
      masterCurveDegreeTwoCharacter X I r hr hcodim g ξ κ[e] =
        equivariantDegreeTwoCharacter W[X, I] ξ e := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro ξ e
  letI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (W[X, I]).structureMap from inferInstance
  let χ : (oneCycleGroup (W[X, I]).over.left ⧸
      (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf (W[X, I]).over.left,
        (oneCyclePairing (W[X, I]).over.hom L).ker)) →+ ℂ :=
    (masterCurveDegreeTwoCharacter X I r hr hcodim g ξ).comp
      ((MasterCurveCoordinate.finAddEquiv _).symm.toAddMonoidHom.comp
        (((equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1).comp
          (masterBlowupCurveEquiv X.over I).toAddMonoidHom))
  have hξ := masterNumericalPairingKernel X.over I r hr hcodim g ξ
  have hχe : χ e.val =
      masterCurveDegreeTwoCharacter X I r hr hcodim g ξ κ[e] := by
    show masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
        ((MasterCurveCoordinate.finAddEquiv _).symm
          ((equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
            (masterBlowupCurveEquiv X.over I e.val))) = _
    rw [← masterEffectiveOrdinaryCoordinate_val X I r hr hcodim g e]
  have hχ : ∀ (C : Over S) [ConnectedSpace C.left] [SmoothOfRelativeDimension 1 C.hom]
      [IsProjective C.hom] [AlgebraicGeometry.IsNoetherian C.left]
      (f : C ⟶ (W[X, I]).over),
      χ (numericalCurveClassOfMap (W[X, I]).over.hom f.left) =
        masterNumericalCharacter (W[X, I]).over ξ hξ
          (masterFibreCurveClass (W[X, I]).over C f) := by
    intro C _ _ _ _ f
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    have hc2 : ∀ δ, ((equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1 δ).2 2 = 0 := by
      intro δ
      have hcoord_ : (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1 =
          (blowupCurveCoordinateHomomorphism ℂ X.over I r hr hcodim _ g).1 :=
        (equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim _ g).1
      rw [hcoord_]
      have happ := blowupCurveCoordinateHomomorphism_apply ℂ X.over I r hr hcodim _ g δ
      rw [happ]
      simp
    have hblow' : masterBlowupCurveEquiv X.over I
          (numericalCurveClassOfMap (W[X, I]).over.hom f.left) =
        numericalCurveClassOfMap
          ((masterBlowupCentre X.over I).blowUpπ ≫
            (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
          (f.left ≫ eqToHom (masterBlowup_left X.over I)) :=
      masterBlowupCurveEquiv_numericalCurveClassOfMap X.over I C.left f.left
    have hpack' : (MasterCurveCoordinate.finAddEquiv _)
          (masterCurveCoordinates X.over I r hr hcodim g
            (masterFibreCurveClass (W[X, I]).over C f)) =
        (((equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
            (numericalCurveClassOfMap
              ((masterBlowupCentre X.over I).blowUpπ ≫
                (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
              (f.left ≫ eqToHom (masterBlowup_left X.over I)))).1,
          ![((equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
              (numericalCurveClassOfMap
                ((masterBlowupCentre X.over I).blowUpπ ≫
                  (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
                (f.left ≫ eqToHom (masterBlowup_left X.over I)))).2 0,
            ((equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
              (numericalCurveClassOfMap
                ((masterBlowupCentre X.over I).blowUpπ ≫
                  (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)
                (f.left ≫ eqToHom (masterBlowup_left X.over I)))).2 1, 0]) :=
      masterFibreCurveClass_pack X.over I r hr hcodim g C f
    have hcoord : (MasterCurveCoordinate.finAddEquiv _)
          (masterCurveCoordinates X.over I r hr hcodim g
            (masterFibreCurveClass (W[X, I]).over C f)) =
        (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
          (masterBlowupCurveEquiv X.over I
            (numericalCurveClassOfMap (W[X, I]).over.hom f.left)) := by
      rw [hpack', hblow']
      refine Prod.ext rfl (funext fun i => ?_)
      fin_cases i
      · rfl
      · rfl
      · exact (hc2 _).symm
    have hfib : masterCurveCoordinates X.over I r hr hcodim g
          (masterFibreCurveClass (W[X, I]).over C f) =
        (MasterCurveCoordinate.finAddEquiv _).symm
          ((equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
            (masterBlowupCurveEquiv X.over I
              (numericalCurveClassOfMap (W[X, I]).over.hom f.left))) := by
      rw [← hcoord, AddEquiv.symm_apply_apply]
    obtain ⟨β, hβ⟩ := QuotientAddGroup.mk_surjective
      (masterFibreCurveClass (W[X, I]).over C f)
    have step1 : χ (numericalCurveClassOfMap (W[X, I]).over.hom f.left) =
        masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
          (masterCurveCoordinates X.over I r hr hcodim g
            (masterFibreCurveClass (W[X, I]).over C f)) := by
      show masterCurveDegreeTwoCharacter X I r hr hcodim g ξ
          ((MasterCurveCoordinate.finAddEquiv _).symm
            ((equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
              (masterBlowupCurveEquiv X.over I
                (numericalCurveClassOfMap (W[X, I]).over.hom f.left)))) = _
      rw [hfib]
    rw [step1, ← hβ, masterCurveDegreeTwoCharacter_mk X I r hr hcodim g ξ β]
    exact (masterNumericalCharacter_mk _ ξ hξ β).symm
  have hmain := equivariantDegreeTwoCharacter_eq_of_fibre_curves (W[X, I]) ξ hξ χ hχ e
  rw [hmain, hχe]

end HodgeAtoms
