module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_comp
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Over ℂ, every lattice element `(d, x, y, 0)` with zero cocharacter coordinate lies in the image of
the ordinary curve coordinate map `N₁(W) → N₁(X) × ℤ³`. -/
@[blueprint "master_ordinary_curve_coord_surjective"]
theorem masterOrdinaryCurveCoord_surjective
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline)
    (g : degenerationGeometry X I model)
    (v : N₁[X] × (Fin 3 → ℤ)) (hv : v.2 2 = 0) :
    let lat := equivariantCurveLattice (K := ℂ) ℝ X I r hr hcodim model g
    ∃ δ, lat.1.2.1 δ = v := by
  intro lat
  let Y := X ⊗ Pline
  let p := (fst X Pline).left
  have hp : IsProper p := by
    change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  have hY : IsProper Y.hom := by
    rw [← Over.w (fst X Pline)]
    infer_instance
  let π := (masterBlowupCentre X I).blowUpπ
  have hπ : IsProper π := by
    let := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := π ≫ Y.hom
  have hw : IsProper w := inferInstance
  -- The infinity component splits the projection to X.
  let s : X ⟶ Over.mk w := g.infinityComponent ≫ (masterBlowupIso X I).hom
  have hs : s.left ≫ π ≫ p = 𝟙 X.left := by
    have h : (g.infinityComponent ≫ (masterBlowupIso X I).hom) ≫
        (Over.homMk π rfl : Over.mk w ⟶ Y) ≫ fst X Pline = 𝟙 X := by
      rw [← Category.assoc, Category.assoc g.infinityComponent,
        masterBlowupIso_hom_comp_blowdown, g.infinity_over, CartesianMonoidalCategory.lift_fst]
    exact congrArg CommaMorphism.left h
  have hsClosed : IsClosedImmersion s.left :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id s.left hs
  have hsBase : s.left ≫ w = X.hom := Over.w s
  let δ := properNumericalCurvePushforward s.left hsBase v.1
  have hId (f : X.left ⟶ X.left) [IsProper f] (hf : f ≫ X.hom = X.hom)
      (he : f = 𝟙 X.left) (d : N₁[X]) : properNumericalCurvePushforward f hf d = d := by
    subst f
    refine QuotientAddGroup.induction_on d ?_
    intro z
    rw [properNumericalCurvePushforward_mk]
    apply congrArg QuotientAddGroup.mk
    apply Subtype.ext
    exact AlgebraicCycle.map_id (fun x : X.left => Order.height x) z.1
  obtain ⟨hcoord, hQ⟩ := equivariantCurveLattice_coordinates ℝ X I r hr hcodim model g
  have hδ := coordinatesAndCurveMonomials_apply ℝ X I r hr hcodim model g δ
  have hd : (lat.1.2.1 δ).1 = v.1 := by
    rw [hcoord, hδ]
    dsimp only [AddMonoidHom.comp_apply, δ]
    rw [properNumericalCurvePushforward_comp_apply π (show π ≫ Y.hom = w from rfl)
      p (Over.w (fst X Pline)), properNumericalCurvePushforward_comp_apply s.left hsBase]
    exact hId _ _ hs v.1
  have hz : (lat.1.2.1 δ).2 2 = 0 := by
    rw [hcoord]
    exact congrArg (fun u : N₁[X] × (Fin 3 → ℤ) => u.2 2) hδ
  -- The strict fibre contributes (1,-1) and an exceptional line contributes (0,1).
  obtain ⟨hF, hE⟩ := blowupFiberClasses_mem_qW ℝ X I r hr hcodim model g
  rw [hQ] at hF hE
  obtain ⟨F, _, hF⟩ := AddSubmonoid.mem_map.mp hF
  obtain ⟨E, _, hE⟩ := AddSubmonoid.mem_map.mp hE
  let a := v.2 0 - (lat.1.2.1 δ).2 0
  let b := v.2 1 - ((lat.1.2.1 δ).2 1 - a)
  refine ⟨δ + a • F + b • E, ?_⟩
  rw [map_add, map_add, map_zsmul, map_zsmul, hF, hE]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, zsmul_zero, add_zero, hd]
  · funext i
    fin_cases i
    · change (lat.1.2.1 δ).2 0 + a • (1 : ℤ) + b • (0 : ℤ) = v.2 0
      rw [zsmul_eq_mul, mul_one, zsmul_zero, add_zero]
      exact add_sub_cancel ((lat.1.2.1 δ).2 0) (v.2 0)
    · change (lat.1.2.1 δ).2 1 + a • (-1 : ℤ) + b • (1 : ℤ) = v.2 1
      rw [zsmul_eq_mul, zsmul_eq_mul, mul_neg, mul_one, mul_one, ← sub_eq_add_neg]
      exact add_sub_cancel ((lat.1.2.1 δ).2 1 - a) (v.2 1)
    · change (lat.1.2.1 δ).2 2 + a • (0 : ℤ) + b • (0 : ℤ) = v.2 2
      rw [zsmul_zero, zsmul_zero, add_zero, add_zero, hz, hv]

end HodgeAtoms
