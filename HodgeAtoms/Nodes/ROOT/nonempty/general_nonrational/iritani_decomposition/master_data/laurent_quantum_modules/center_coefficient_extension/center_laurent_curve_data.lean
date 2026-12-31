module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_infinity_lift_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_degree_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

set_option cleanup.letToHave false in
/-- The ambient numerical pushforward lifts to the curve cone of the deformation.
The Laurent correction from the determinant of the center normal bundle makes the
lift degree preserving. Fibers of the lift are finite. -/
@[blueprint "center_laurent_curve_data"]
theorem centerLaurentCurveData
    (X Z : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline)
    (g : degenerationGeometry X.over I model)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj)) :
    let i : Z.scheme ⟶ X.scheme := eZ.hom.left ≫ I.subschemeι
    letI : IsClosedImmersion i := by dsimp only [i]; infer_instance
    let hi : i ≫ X.structureMap = Z.structureMap := by
      rw [Category.assoc]
      exact Over.w eZ.hom
    let MZ := effectiveNumericalCurveClasses Z.over.hom
    let ρ := (degreeOnNumericalQuotient Z.over.hom
      ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)).comp MZ.subtype
    let ν := (if Even (r : ℤ) then (1 : ℤ) else 2) • ρ
    let degA : ℤ := if Even (r : ℤ) then -2 else -1
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim model g
    let QW := lat.2.1.1
    ∃ π : MZ →+ QW,
      (∀ c, (π c).1 = ((numericalInclusionPushforward i hi c).1, 0)) ∧
      (∀ y : QW, {c | π c = y}.Finite) ∧
      ∀ c, lat.1.2.2.2 (π c).1 + ν c * degA =
        novikov_ring.actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) c := by
  intro i hi MZ ρ ν degA lat QW
  have hmem : ∀ c : MZ, ((numericalInclusionPushforward i hi c).1, 0) ∈ QW :=
    centerInfinityLiftMem X Z I eZ r hr hcodim model g
  have hdeg : ∀ c : MZ, lat.1.2.2.2 (((numericalInclusionPushforward i hi c).1, 0)) + ν c * degA =
      novikov_ring.actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) c :=
    centerDegreeCorrection X Z I eZ r hr hcodim model g N hN
  let π : MZ →+ QW := ⟨⟨fun c => ⟨((numericalInclusionPushforward i hi c).1, 0), hmem c⟩, by
    apply Subtype.ext
    simp [map_zero]⟩, by
    intro a b
    apply Subtype.ext
    simp [map_add]⟩
  refine ⟨π, ?_, ?_, ?_⟩
  · intro c
    rfl
  · intro y
    by_cases h : ∃ c0 : MZ, π c0 = y
    · obtain ⟨c0, hc0⟩ := h
      apply Set.Finite.subset (finitePushforwardFibers i hi (numericalInclusionPushforward i hi c0))
      intro c hc
      have hval : (π c).1 = (π c0).1 := by rw [hc, hc0]
      have hfst : (numericalInclusionPushforward i hi c).1 =
          (numericalInclusionPushforward i hi c0).1 := congrArg Prod.fst hval
      exact Subtype.ext hfst
    · have hempty : {c : MZ | π c = y} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro c hc
        exact h ⟨c, hc⟩
      rw [hempty]
      exact Set.finite_empty
  · intro c
    exact hdeg c

end HodgeAtoms
