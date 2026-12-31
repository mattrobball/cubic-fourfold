module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.api
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_difference_torsion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.integral_multiple.compact_integral_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import TauCeti.GroupTheory.Finiteness
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.Singular
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The coordinates of the master ordinary curve class in terms of the blowup lattice
coordinate of its numerical class. -/
theorem masterOrdinaryCurveClass_coords
    (q : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    masterCurveCoordinates X.over I r hr hcodim g (masterOrdinaryCurveClass X I g q) =
      (MasterCurveCoordinate.finAddEquiv _).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
          ⟨integralToNumericalCurveClass (masterEquivariantTarget X I).over q,
            integralToNumericalCurveClass_mem_effective (masterEquivariantTarget X I).over q⟩).val := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  let W := masterEquivariantTarget X I
  haveI hWproper : IsProper (masterBlowup X.over I).hom := by
    change IsProper (masterEquivariantTarget X I).structureMap
    infer_instance
  let e := Classical.choose (master_curve_coordinate_equiv X.over I r hr hcodim g)
  have hspec := Classical.choose_spec (master_curve_coordinate_equiv X.over I r hr hcodim g)
  have hkey : ∀ (x : IntegralSingularHomology 2 (ComplexPoint W.over))
      (hx : x ∈ AddSubmonoid.closure {β | IsOrientedProjectiveCurveImage W.over β}),
      masterCurveCoordinates X.over I r hr hcodim g
          (masterOrdinaryCurveClass X I g
            ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩) =
        (MasterCurveCoordinate.finAddEquiv _).symm
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
            ⟨integralToNumericalCurveClass W.over
                ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩,
              integralToNumericalCurveClass_mem_effective W.over
                ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩⟩).val := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨C, hConnected, hSmooth, hProjective, f, c, hc, rfl⟩ :=
        isOrientedProjectiveCurveImage_iff.mp hx
      letI : ConnectedSpace C.left := hConnected
      letI : SmoothOfRelativeDimension 1 C.hom := hSmooth
      letI : IsProjective C.hom := hProjective
      letI : AlgebraicGeometry.IsNoetherian C.left :=
        TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
      haveI := masterBlowup_blowUpπ_comp_hom_isProper X.over I
      let q : ↥(projectiveEffectiveCurveHomology W.over) :=
        ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
            ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
          isOrientedProjectiveCurveImage_mem
            (isOrientedProjectiveCurveImage_mk W.over C hConnected hSmooth hProjective f c hc)⟩
      change masterCurveCoordinates X.over I r hr hcodim g (masterOrdinaryCurveClass X I g q) =
        (MasterCurveCoordinate.finAddEquiv _).symm
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
            ⟨integralToNumericalCurveClass W.over q,
              integralToNumericalCurveClass_mem_effective W.over q⟩).val
      apply (MasterCurveCoordinate.prodAddEquiv _).injective
      have hL : MasterCurveCoordinate.prodAddEquiv _
          (masterCurveCoordinates X.over I r hr hcodim g (masterOrdinaryCurveClass X I g q)) =
          e (masterOrdinaryCurveClass X I g q) :=
        congrFun (masterCurveCoordinates_prod X.over I r hr hcodim g)
          (masterOrdinaryCurveClass X I g q)
      have hR : MasterCurveCoordinate.prodAddEquiv _
          ((MasterCurveCoordinate.finAddEquiv _).symm
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
              ⟨integralToNumericalCurveClass W.over q,
                integralToNumericalCurveClass_mem_effective W.over q⟩).val) =
          ((masterEffectiveOrdinaryCoordinate X I r hr hcodim g
              ⟨integralToNumericalCurveClass W.over q,
                integralToNumericalCurveClass_mem_effective W.over q⟩).val.1,
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
              ⟨integralToNumericalCurveClass W.over q,
                integralToNumericalCurveClass_mem_effective W.over q⟩).val.2 0,
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
              ⟨integralToNumericalCurveClass W.over q,
                integralToNumericalCurveClass_mem_effective W.over q⟩).val.2 1,
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
              ⟨integralToNumericalCurveClass W.over q,
                integralToNumericalCurveClass_mem_effective W.over q⟩).val.2 2) := by
        rw [MasterCurveCoordinate.finAddEquiv_symm_apply, MasterCurveCoordinate.prodAddEquiv_apply]
      rw [hL, hR]
      have hord : masterOrdinaryCurveClass X I g q = ordinaryEquivariantCurveClass W.over q :=
        congrArg (fun F => F q)
          (masterOrdinaryCurveClass_eq_ordinaryEquivariantCurveClass X I g)
      have hqgen : ordinaryEquivariantCurveClass W.over q = masterFibreCurveClass W.over C f :=
        ordinaryEquivariantCurveClass_apply_generator W.over C f c hc q rfl
      have hgen : integralToNumericalCurveClass W.over q =
          numericalCurveClassOfMap (masterBlowup X.over I).hom f.left :=
        integralToNumericalCurveClass_apply_generator W.over C f c hc
      let qeff : effectiveNumericalCurveClasses W.structureMap :=
        ⟨integralToNumericalCurveClass W.over q,
          integralToNumericalCurveClass_mem_effective W.over q⟩
      have hv : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g qeff).val =
          (blowupCurveCoordinateHomomorphism (K := ℂ) ℤ X.over I r hr hcodim
            ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1
            (numericalCurveClassOfMap
              ((masterBlowupCentre X.over I).blowUpπ ≫
                (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2)
                  (Spec (CommRingCat.of ℂ)))).hom)
              (f.left ≫ eqToHom (masterBlowup_left X.over I))) := by
        have hval := masterEffectiveOrdinaryCoordinate_val (X := X) (I := I) (r := r)
          (hr := hr) (hcodim := hcodim) (g := g) (q := qeff)
        rw [hval]
        have hcoord := (equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim
          ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1
        rw [hcoord]
        have hqval : qeff.val = integralToNumericalCurveClass W.over q := rfl
        rw [hqval, hgen]
        rw [masterBlowupCurveEquiv_numericalCurveClassOfMap X.over I C.left f.left]
        have hRc : (blowupCurveCoordinateHomomorphism (K := ℂ) ℂ X.over I r hr hcodim
              ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1
              (numericalCurveClassOfMap
                ((masterBlowupCentre X.over I).blowUpπ ≫
                  (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2)
                    (Spec (CommRingCat.of ℂ)))).hom)
                (f.left ≫ eqToHom (masterBlowup_left X.over I))) =
            (blowupCurveCoordinateHomomorphism (K := ℂ) ℤ X.over I r hr hcodim
              ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1
              (numericalCurveClassOfMap
                ((masterBlowupCentre X.over I).blowUpπ ≫
                  (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2)
                    (Spec (CommRingCat.of ℂ)))).hom)
                (f.left ≫ eqToHom (masterBlowup_left X.over I))) := by
          rw [blowupCurveCoordinateHomomorphism_apply (K := ℂ) ℂ X.over I r hr hcodim
                ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g,
              blowupCurveCoordinateHomomorphism_apply (K := ℂ) ℤ X.over I r hr hcodim
                ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g]
        exact hRc
      have hv2 : ((blowupCurveCoordinateHomomorphism (K := ℂ) ℤ X.over I r hr hcodim
            ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1
            (numericalCurveClassOfMap
              ((masterBlowupCentre X.over I).blowUpπ ≫
                (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2)
                  (Spec (CommRingCat.of ℂ)))).hom)
              (f.left ≫ eqToHom (masterBlowup_left X.over I)))).2 2 = 0 := by
        rw [blowupCurveCoordinateHomomorphism_apply (K := ℂ) ℤ X.over I r hr hcodim
          ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g]
        simp
      rw [hord, hqgen, hv, hv2]
      exact hspec.2.1 C f
    | zero =>
      have harg : ∀ p : 0 ∈ projectiveEffectiveCurveHomology W.over,
          (⟨0, p⟩ : ↥(projectiveEffectiveCurveHomology W.over)) = 0 :=
        fun p => Subtype.ext rfl
      rw [harg]
      have h0 : masterCurveCoordinates X.over I r hr hcodim g
          (masterOrdinaryCurveClass X I g (0 : ↥(projectiveEffectiveCurveHomology W.over))) = 0 := by
        have h0' : masterOrdinaryCurveClass X I g (0 : ↥(projectiveEffectiveCurveHomology W.over)) = 0 :=
          map_zero _
        rw [h0']
        exact map_zero _
      rw [h0]
      have hel : (⟨integralToNumericalCurveClass W.over (0 : ↥(projectiveEffectiveCurveHomology W.over)),
          integralToNumericalCurveClass_mem_effective W.over 0⟩ :
          ↥(effectiveNumericalCurveClasses W.structureMap)) = 0 :=
        Subtype.ext (map_zero _)
      have hmec0 : masterEffectiveOrdinaryCoordinate X I r hr hcodim g 0 = 0 :=
        add_left_cancel (a := masterEffectiveOrdinaryCoordinate X I r hr hcodim g 0) (by
          rw [← masterEffectiveOrdinaryCoordinate_add, add_zero, add_zero])
      rw [hel, hmec0]
      have hval0 : ((0 : ↥(masterOrdinaryCoordinateSubgroup
          (↥(oneCycleGroup X.over.left) ⧸ ⨅ L, (oneCyclePairing X.over.hom L).ker))).val) = 0 := rfl
      rw [hval0, show (MasterCurveCoordinate.finAddEquiv _).symm 0 = 0 from map_zero _]
    | add x y hx hy ihx ihy =>
      have hadd : ∀ p : x + y ∈ projectiveEffectiveCurveHomology W.over,
          (⟨x + y, p⟩ : ↥(projectiveEffectiveCurveHomology W.over)) =
            ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩ +
            ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩ :=
        fun p => Subtype.ext rfl
      rw [hadd]
      rw [map_add (masterOrdinaryCurveClass X I g)]
      have hRsplit : ∀ p : integralToNumericalCurveClass W.over
            (⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩ +
             ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩) ∈
            effectiveNumericalCurveClasses W.structureMap,
          (⟨integralToNumericalCurveClass W.over
              (⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩ +
               ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩), p⟩ :
            ↥(effectiveNumericalCurveClasses W.structureMap)) =
          ⟨integralToNumericalCurveClass W.over
              ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩,
            integralToNumericalCurveClass_mem_effective W.over
              ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩⟩ +
          ⟨integralToNumericalCurveClass W.over
              ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩,
            integralToNumericalCurveClass_mem_effective W.over
              ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩⟩ :=
        fun _ => Subtype.ext (map_add _ _ _)
      rw [hRsplit, masterEffectiveOrdinaryCoordinate_add]
      have hcoeSub : ∀ (N1 : Type _) [AddCommGroup N1] (a b : ↥(masterOrdinaryCoordinateSubgroup N1)),
          (a + b).val = a.val + b.val := fun _ _ a b => rfl
      rw [hcoeSub]
      have hadd3 : masterCurveCoordinates X.over I r hr hcodim g
            ((masterOrdinaryCurveClass X I g)
              ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩ +
             masterOrdinaryCurveClass X I g
              ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩)
          = masterCurveCoordinates X.over I r hr hcodim g
              (masterOrdinaryCurveClass X I g
                ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩) +
            masterCurveCoordinates X.over I r hr hcodim g
              (masterOrdinaryCurveClass X I g
                ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩) :=
        map_add _ _ _
      rw [hadd3]
      have hadd4 : (MasterCurveCoordinate.finAddEquiv _).symm
            ((masterEffectiveOrdinaryCoordinate X I r hr hcodim g
                ⟨integralToNumericalCurveClass W.over
                    ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩,
                  integralToNumericalCurveClass_mem_effective W.over
                    ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩⟩).val
              + (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
                ⟨integralToNumericalCurveClass W.over
                    ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩,
                  integralToNumericalCurveClass_mem_effective W.over
                    ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩⟩).val)
          = (MasterCurveCoordinate.finAddEquiv _).symm
              (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
                ⟨integralToNumericalCurveClass W.over
                    ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩,
                  integralToNumericalCurveClass_mem_effective W.over
                    ⟨x, by rw [projectiveEffectiveCurveHomology_def]; exact hx⟩⟩).val
            + (MasterCurveCoordinate.finAddEquiv _).symm
              (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
                ⟨integralToNumericalCurveClass W.over
                    ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩,
                  integralToNumericalCurveClass_mem_effective W.over
                    ⟨y, by rw [projectiveEffectiveCurveHomology_def]; exact hy⟩⟩).val :=
        map_add _ _ _
      rw [hadd4]
      rw [ihx, ihy]
  exact hkey q.1 (by rw [← projectiveEffectiveCurveHomology_def]; exact q.2)

include r hr hcodim in
/-- Two effective integral homology curve classes have the same master ordinary curve
class exactly when they have the same numerical curve class. -/
theorem masterOrdinaryCurveClass_eq_iff_integralToNumerical
    (q₁ q₂ : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    masterOrdinaryCurveClass X I g q₁ = masterOrdinaryCurveClass X I g q₂ ↔
      integralToNumericalCurveClass (masterEquivariantTarget X I).over q₁ =
        integralToNumericalCurveClass (masterEquivariantTarget X I).over q₂ := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  let W := masterEquivariantTarget X I
  haveI hWproper : IsProper (masterBlowup X.over I).hom := by
    change IsProper (masterEquivariantTarget X I).structureMap
    infer_instance
  constructor
  · intro h
    have hc : masterCurveCoordinates X.over I r hr hcodim g
        (masterOrdinaryCurveClass X I g q₁) =
        masterCurveCoordinates X.over I r hr hcodim g
          (masterOrdinaryCurveClass X I g q₂) := by
      rw [h]
    rw [masterOrdinaryCurveClass_coords X I r hr hcodim g q₁,
      masterOrdinaryCurveClass_coords X I r hr hcodim g q₂] at hc
    have hfin : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
          ⟨integralToNumericalCurveClass W.over q₁,
            integralToNumericalCurveClass_mem_effective W.over q₁⟩).val =
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g
          ⟨integralToNumericalCurveClass W.over q₂,
            integralToNumericalCurveClass_mem_effective W.over q₂⟩).val :=
      (MasterCurveCoordinate.finAddEquiv _).symm.injective hc
    have hMEC : masterEffectiveOrdinaryCoordinate X I r hr hcodim g
          ⟨integralToNumericalCurveClass W.over q₁,
            integralToNumericalCurveClass_mem_effective W.over q₁⟩ =
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g
          ⟨integralToNumericalCurveClass W.over q₂,
            integralToNumericalCurveClass_mem_effective W.over q₂⟩ :=
      Subtype.ext hfin
    have hinj := masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g hMEC
    exact congrArg Subtype.val hinj
  · intro h
    have hq : (⟨integralToNumericalCurveClass W.over q₁,
          integralToNumericalCurveClass_mem_effective W.over q₁⟩ :
        effectiveNumericalCurveClasses W.structureMap) =
        ⟨integralToNumericalCurveClass W.over q₂,
          integralToNumericalCurveClass_mem_effective W.over q₂⟩ :=
      Subtype.ext h
    have hmec : masterEffectiveOrdinaryCoordinate X I r hr hcodim g
          ⟨integralToNumericalCurveClass W.over q₁,
            integralToNumericalCurveClass_mem_effective W.over q₁⟩ =
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g
          ⟨integralToNumericalCurveClass W.over q₂,
            integralToNumericalCurveClass_mem_effective W.over q₂⟩ := by
      rw [hq]
    have hcoords : masterCurveCoordinates X.over I r hr hcodim g
        (masterOrdinaryCurveClass X I g q₁) =
        masterCurveCoordinates X.over I r hr hcodim g
          (masterOrdinaryCurveClass X I g q₂) := by
      rw [masterOrdinaryCurveClass_coords X I r hr hcodim g q₁,
        masterOrdinaryCurveClass_coords X I r hr hcodim g q₂, hmec]
    exact (masterCurveCoordinates X.over I r hr hcodim g).injective hcoords

include r hr hcodim in
/-- There is a single effective integral homology curve class whose sum with every
torsion difference of effective classes with equal ordinary image is again effective. -/
theorem masterOrdinaryCurveClass_torsion_absorber :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃ A : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over),
      ∀ q₁ q₂ : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over),
        masterOrdinaryCurveClass X I g q₁ = masterOrdinaryCurveClass X I g q₂ →
          A.1 + (q₁.1 - q₂.1) ∈
            projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  let W := masterEquivariantTarget X I
  haveI hWproper : IsProper (masterBlowup X.over I).hom := by
    change IsProper (masterEquivariantTarget X I).structureMap
    infer_instance
  let M := ↥(projectiveEffectiveCurveHomology W.over)
  let S : Set (IntegralSingularHomology 2 (ComplexPoint W.over)) :=
    {τ | ∃ q₁ q₂ : M,
      masterOrdinaryCurveClass X I g q₁ = masterOrdinaryCurveClass X I g q₂ ∧
        τ = q₁.1 - q₂.1}
  have hSfin : S.Finite := by
    obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension W.structureMap
    haveI : SmoothOfRelativeDimension d W.over.hom := hd
    haveI : T2Space (ComplexPoint W.over) :=
      ComplexPoint.t2Space_of_pair_mem_affineOpen W.over (fun z w =>
        ProjectiveSpace.Presentation.pair_mem_affineOpen
          (Classical.choice
            (AlgebraicGeometry.IsProjective.nonempty_presentation
              (f := W.over.hom))) z w)
    haveI : CompactSpace (ComplexPoint W.over) := proper_analytic_points_compact W.over
    have hfin : Module.Finite ℤ
        (AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint W.over)) 2) :=
      compact_integral_homology_finite (d := d) (ComplexPoint W.over) 2
    haveI : AddGroup.FG
        (AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint W.over)) 2) := by
      have h2 : @Module.Finite ℤ
          (AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint W.over)) 2)
          _ _ (@AddCommGroup.toIntModule _ _) := by
        convert hfin using 1
        exact Subsingleton.allEq _ _
      exact Module.Finite.iff_addGroup_fg.mp h2
    have htors : Finite ↥(AddCommGroup.torsion
        (AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint W.over)) 2)) :=
      TauCeti.AddCommGroup.finite_torsion_of_fg _
    have hT : {y : AlgebraicTopology.Singular.Homology ℤ
          (TopCat.of (ComplexPoint W.over)) 2 |
        ∃ n : ℕ, n ≠ 0 ∧ n • y = 0}.Finite := by
      have hset : {y : AlgebraicTopology.Singular.Homology ℤ
            (TopCat.of (ComplexPoint W.over)) 2 |
          ∃ n : ℕ, n ≠ 0 ∧ n • y = 0} =
          ↑(AddCommGroup.torsion
            (AlgebraicTopology.Singular.Homology ℤ
              (TopCat.of (ComplexPoint W.over)) 2)) := by
        ext y
        rw [Set.mem_ofPred_eq, SetLike.mem_coe, AddCommGroup.mem_torsion]
        constructor
        · rintro ⟨n, hn, hny⟩
          exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, hny⟩
        · intro hy
          obtain ⟨n, hn, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
          exact ⟨n, hn.ne', hny⟩
      rw [hset]
      exact Set.finite_coe_iff.mpr htors
    refine Set.Finite.of_injOn
      (f := IntegralKronecker.homologyComparison
        (TopCat.of (ComplexPoint W.over)) 2)
      (t := {y : AlgebraicTopology.Singular.Homology ℤ
          (TopCat.of (ComplexPoint W.over)) 2 |
        ∃ n : ℕ, n ≠ 0 ∧ n • y = 0}) ?_ ?_ hT
    · intro τ hτ
      obtain ⟨q₁, q₂, hq, rfl⟩ := hτ
      obtain ⟨n, hn, hnt⟩ :=
        integralToNumericalCurveClass_difference_torsion W q₁ q₂
          ((masterOrdinaryCurveClass_eq_iff_integralToNumerical X I r hr hcodim g
            q₁ q₂).mp hq)
      refine ⟨n, hn, ?_⟩
      show n • IntegralKronecker.homologyComparison
          (TopCat.of (ComplexPoint W.over)) 2 (q₁.1 - q₂.1) = 0
      rw [← map_nsmul, hnt, map_zero]
    · intro τ₁ _ τ₂ _ h
      exact (IntegralKronecker.homologyComparison
        (TopCat.of (ComplexPoint W.over)) 2).injective h
  have hchoose : ∀ τ : S, ∃ q₁ q₂ : M,
      masterOrdinaryCurveClass X I g q₁ = masterOrdinaryCurveClass X I g q₂ ∧
        (τ : IntegralSingularHomology 2 (ComplexPoint W.over)) = q₁.1 - q₂.1 :=
    fun τ => τ.2
  let q₁f : S → M := fun τ => Classical.choose (hchoose τ)
  let q₂f : S → M := fun τ => Classical.choose (Classical.choose_spec (hchoose τ))
  have hqeq : ∀ τ : S, masterOrdinaryCurveClass X I g (q₁f τ) =
      masterOrdinaryCurveClass X I g (q₂f τ) :=
    fun τ => (Classical.choose_spec (Classical.choose_spec (hchoose τ))).1
  have hτeq : ∀ τ : S, (τ : IntegralSingularHomology 2 (ComplexPoint W.over)) =
      (q₁f τ).1 - (q₂f τ).1 :=
    fun τ => (Classical.choose_spec (Classical.choose_spec (hchoose τ))).2
  let A : M := ∑ τ ∈ hSfin.toFinset.attach,
    q₂f ⟨τ.1, hSfin.mem_toFinset.mp τ.2⟩
  refine ⟨A, ?_⟩
  intro q₁ q₂ hq
  let τ₀ : S := ⟨q₁.1 - q₂.1, ⟨q₁, q₂, hq, rfl⟩⟩
  let t₀ : {τ // τ ∈ hSfin.toFinset} :=
    ⟨τ₀, hSfin.mem_toFinset.mpr τ₀.2⟩
  let Mrest : M := ∑ τ ∈ hSfin.toFinset.attach.erase t₀,
    q₂f ⟨τ.1, hSfin.mem_toFinset.mp τ.2⟩
  have ht₀mem : t₀ ∈ hSfin.toFinset.attach := by
    simp [t₀]
  have hAeq : A = Mrest + q₂f τ₀ := by
    have hsum := Finset.sum_erase_add hSfin.toFinset.attach
      (fun τ : {τ // τ ∈ hSfin.toFinset} =>
        q₂f ⟨τ.1, hSfin.mem_toFinset.mp τ.2⟩) ht₀mem
    exact hsum.symm
  have hval : A.1 + (q₁.1 - q₂.1) = (Mrest + q₁f τ₀).1 := by
    have hτ₀eq : (τ₀ : IntegralSingularHomology 2 (ComplexPoint W.over)) =
        (q₁f τ₀).1 - (q₂f τ₀).1 := hτeq τ₀
    have hτ₀val : τ₀.1 = q₁.1 - q₂.1 := rfl
    have hcoe : ∀ a b : M, (a + b : M).1 = a.1 + b.1 := fun a b => rfl
    rw [← hτ₀val, hAeq, hcoe, hcoe, hτ₀eq]
    abel
  rw [hval]
  exact (Mrest + q₁f τ₀).2

/-- Any equivariant numerical curve class with zero cocharacter coordinate is a
difference of ordinary equivariant curve classes of effective integral homology classes. -/
theorem masterOrdinaryCurveClass_diff_of_cocharacter_zero
    (gam : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (hgam : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      masterCocharacter (masterCurveCoordinates X.over I r hr hcodim g gam) = 0) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃ a b : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over),
      gam = masterOrdinaryCurveClass X I g a - masterOrdinaryCurveClass X I g b := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  classical
  let W := masterEquivariantTarget X I
  have hmem : gam ∈ masterOrdinarySubgroup g := by
    have hker := (Classical.choose_spec
      (master_curve_coordinate_equiv X.over I r hr hcodim g)).2.2.2
    apply (hker gam).mp
    have hcoch : (MasterCurveCoordinate.prodAddEquiv _
        (masterCurveCoordinates X.over I r hr hcodim g gam)).2.2.2 = 0 := by
      rw [MasterCurveCoordinate.prodAddEquiv_apply]
      exact hgam
    have hprod' : MasterCurveCoordinate.prodAddEquiv _
        (masterCurveCoordinates X.over I r hr hcodim g gam)
        = Classical.choose (master_curve_coordinate_equiv X.over I r hr hcodim g) gam :=
      congrFun (masterCurveCoordinates_prod X.over I r hr hcodim g) gam
    rwa [hprod'] at hcoch
  have hcl : gam ∈ AddSubgroup.closure
      { q | ∃ (C : Over (Spec (CommRingCat.of ℂ)))
          (_ : SmoothOfRelativeDimension 1 C.hom)
          (_ : IsProjective C.hom) (_ : ConnectedSpace C.left) (f : C ⟶ W.over),
          q = masterFibreCurveClass W.over C f } := by
    rw [masterOrdinarySubgroup_eq_closure g] at hmem
    exact hmem
  clear hgam hmem
  induction hcl using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨C, hSmooth, hProj, hConn, f, rfl⟩ := hx
    letI : SmoothOfRelativeDimension 1 C.hom := hSmooth
    letI : IsProjective C.hom := hProj
    letI : ConnectedSpace C.left := hConn
    let c := Classical.choose (integral_complex_fundamental_class 1 C)
    have hc := (Classical.choose_spec (integral_complex_fundamental_class 1 C)).1
    let a : ↥(projectiveEffectiveCurveHomology W.over) :=
      ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
          ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
        isOrientedProjectiveCurveImage_mem
          (isOrientedProjectiveCurveImage_mk W.over C hConn hSmooth hProj f c hc)⟩
    refine ⟨a, 0, ?_⟩
    rw [map_zero, sub_zero]
    exact (ordinaryEquivariantCurveClass_apply_generator W.over C f c hc a rfl).symm.trans
      (congrArg (fun F => F a)
        (masterOrdinaryCurveClass_eq_ordinaryEquivariantCurveClass X I g)).symm
  | zero =>
    exact ⟨0, 0, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨a₁, b₁, h₁⟩ := ihx
    obtain ⟨a₂, b₂, h₂⟩ := ihy
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    rw [h₁, h₂, map_add, map_add]
    abel
  | neg x hx ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨b, a, ?_⟩
    rw [h]
    abel

end HodgeAtoms
