module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff.smooth_locus_comparison
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A prestable family has a smooth point in every fibre: through every point `v` of the
base `V` there is a point of the total space lying over `v` and in the smooth locus of
the structure morphism. The fibre over `v` is a nodal curve of relative dimension one
over the residue field at `v`; its singular points are ordinary nodes, so its smooth
locus is nonempty. -/
@[blueprint "marked_curve_family_fppf_recognition.etale_locally.prestable_smooth_point"]
theorem prestable_exists_mem_smoothLocus {V : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily V n) (v : V) :
    ∃ x : P.total, x ∈ P.toBase.smoothLocus ∧ P.toBase x = v := by
  haveI : PrestableFamily P.toBase := P.prestableFamily
  haveI : PrestableFamily (P.toBase.fiberToSpecResidueField v) := inferInstance
  haveI : AtWorstNodalOfRelativeDimensionOne (P.toBase.fiberToSpecResidueField v) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have hgr : GeometricallyReduced (P.toBase.fiberToSpecResidueField v) :=
    AtWorstNodalOfRelativeDimensionOne.geometricallyReduced
      PrestableFamily.atWorstNodalOfRelativeDimensionOne
  haveI : SyntomicOfRelativeDimension 1 (P.toBase.fiberToSpecResidueField v) :=
    PrestableFamily.syntomic _
  have hlfp : LocallyOfFinitePresentation (P.toBase.fiberToSpecResidueField v) :=
    SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 _
  have hdense : Dense ((P.toBase.fiberToSpecResidueField v).smoothLocus :
      Set (P.toBase.fiber v)) :=
    @Scheme.Hom.dense_smoothLocus_of_geometricallyReduced
      (IsLocalRing.ResidueField (V.presheaf.stalk v)) _ _
      (P.toBase.fiberToSpecResidueField v) hlfp hgr
  haveI : Nonempty (P.toBase.fiber v) := inferInstance
  obtain ⟨z, hz⟩ := hdense.nonempty
  have hcomp : (P.toBase.fiberToSpecResidueField v).smoothLocus =
      (P.toBase.fiberι v) ⁻¹ᵁ P.toBase.smoothLocus :=
    «def.parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff.smooth_locus_comparison»
      P.toBase v
  refine ⟨P.toBase.fiberι v z, ?_, ?_⟩
  · have hz' : z ∈ (P.toBase.fiberι v) ⁻¹ᵁ P.toBase.smoothLocus := by
      rw [← hcomp]
      exact hz
    exact hz'
  · show (P.toBase.fiberι v ≫ P.toBase) z = v
    rw [P.toBase.fiber_fac v]
    exact V.fromSpecResidueField_apply v _

end HodgeAtoms.Stack
