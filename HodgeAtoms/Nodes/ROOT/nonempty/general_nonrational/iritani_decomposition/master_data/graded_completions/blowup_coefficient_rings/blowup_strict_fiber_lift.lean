module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_lift_from_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Topology.ContinuousMap.Ordered
import TauCeti.CategoryTheory.EquivalenceRelation

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

universe v

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- A projective-line fiber over a center point lifts to the blowup. -/
@[blueprint "blowup_strict_fiber_lift"]
theorem blowupStrictFiberLift
    {K : Type} [Field K] [IsAlgClosed K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model) :
    ∃ (z : S[K] ⟶ I.subscheme) (f : (Pline[S[K]]).left ⟶ C[X,I].blowUp),
      f ≫ C[X,I].blowUpπ ≫ (fst X Pline[S[K]]).left =
        ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ I.subschemeι ∧
      f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left = 𝟙 _ := by
  obtain ⟨z, hz, -⟩ := isOpen_univ.isLocallyClosed.exists_rationalPoint_mem
    (I.subschemeι ≫ X.hom) Set.univ_nonempty
  let zOver : Over.mk (𝟙 (S[K])) ⟶ Z[X,I] :=
    Over.homMk z (by simpa [Category.assoc] using hz)
  refine ⟨z, ?_⟩
  simpa [zOver] using blowupStrictFiberLiftFromPoint (S := S[K]) X I zOver

end HodgeAtoms.BlowupCoefficientRings
