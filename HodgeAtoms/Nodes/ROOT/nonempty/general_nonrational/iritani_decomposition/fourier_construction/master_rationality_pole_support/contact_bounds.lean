module

import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.vertical_component
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I


/-- A component admits both contact shifts even if it is not vertical.
Its horizontal projection lifts to the infinity component with zero fibre
coordinates. The remainder is a sum of the two effective fibre classes. -/
theorem master_contact_effective_of_degree_bounds
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline)
    (g : degenerationGeometry X I model) :
    let QW := (equivariantCurveLattice ℂ X I r hr hcodim model g).2.1.1
    ∀ q ∈ QW, ∀ a b : ℕ, (a : ℤ) ≤ q.2 0 → (b : ℤ) ≤ q.2 0 + q.2 1 →
      ∃ e : QW, q = (0, ![(a : ℤ), (b : ℤ) - a, 0]) + e.val := by
  classical
  intro QW q hq a b ha hb
  have hprP : IsProper (Pline).hom := inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S))
  have hXproper : IsProper X.hom := IsProjective.isProper
  have hfst : IsProper (fst X Pline).left := by
    change IsProper (Limits.pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  have hXP1 : IsProper (X ⊗ Pline).hom := by
    rw [← Over.w (fst X Pline)]
    infer_instance
  have hπ : IsProper C[X,I].blowUpπ := by
    have := LocallyOfFiniteType.isLocallyNoetherian (X ⊗ Pline).hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := C[X,I].blowUpπ ≫ (X ⊗ Pline).hom
  have hw : IsProper w := inferInstance
  let lat := equivariantCurveLattice ℂ X I r hr hcodim model g
  have hmap : QW = (effectiveNumericalCurveClasses w).map lat.1.2.1 :=
    (equivariantCurveLattice_coordinates ℂ X I r hr hcodim model g).2
  obtain ⟨δ, hδ, hqδ⟩ := AddSubmonoid.mem_map.mp (hmap.le hq)
  have hc := coordinates_and_curve_monomials.coordinatesAndCurveMonomials_apply
    ℂ X I r hr hcodim model g δ
  rw [← (equivariantCurveLattice_coordinates ℂ X I r hr hcodim model g).1] at hc
  have hcoord := hqδ.symm.trans hc
  have hbase : q.1 ∈ effectiveNumericalCurveClasses X.hom := by
    rw [hcoord]
    exact SourceMapInjective.properPushforward_mem_effective (v := (X ⊗ Pline).hom) (w := X.hom)
      (fst X Pline).left (Over.w (fst X Pline))
      (SourceMapInjective.properPushforward_mem_effective (v := w) (w := (X ⊗ Pline).hom)
        C[X,I].blowUpπ rfl hδ)
  let inf := g.infinityComponent.left ≫ eqToHom (masterBlowup_left X I)
  have hi : inf ≫ w = X.hom := by
    dsimp only [inf, w]
    rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left,
      ← masterBlowup_hom]
    exact Over.w g.infinityComponent
  have : IsProper inf := by
    have : IsProper (inf ≫ w) := by rw [hi]; infer_instance
    exact IsProper.of_comp inf w
  have hhor : (q.1, 0) ∈ QW := hmap.ge (AddSubmonoid.mem_map.mpr
    ⟨_, SourceMapInjective.properPushforward_mem_effective inf hi hbase,
      (kirwanFixedComponentCoordinates X I r hr hcodim model g).1 q.1⟩)
  have hf := blowupFiberClasses_mem_qW (K := ℂ) ℂ X I r hr hcodim model g
  refine master_contact_effective_of_vertical_component QW hf.1 hf.2 q (q.2 0) (q.2 1)
    ⟨_, hhor⟩ ?_ a b ha hb
  change q = (0, ![q.2 0, q.2 1, 0]) + (q.1, 0)
  refine Prod.ext (zero_add _).symm ?_
  change q.2 = ![q.2 0, q.2 1, 0] + 0
  rw [add_zero, hcoord]
  rfl

end HodgeAtoms.BlowupCoefficientRings
