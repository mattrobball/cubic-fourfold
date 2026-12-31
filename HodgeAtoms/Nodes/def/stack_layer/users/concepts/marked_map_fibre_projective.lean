module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.native_proj_geometry_facts
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Projectivity of the source curve of a genus-zero marked map over an algebraically closed field

The source curve `C` of a genus-zero `n`-marked map over `Spec K`, `K` an algebraically closed
field, is projective over `Spec K`: it admits a closed immersion into some projective space
`P^d` over `Spec K` compatible with the structure morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

namespace Stack

universe u

/-- The source curve of a genus-zero `n`-marked map over `Spec K` (`K` an algebraically closed
field) is projective over `Spec K`. -/
@[blueprint "def.stack_layer.users.concepts.marked_map_fibre_projective"]
lemma markedMapFibreProjective
    (K : Type u) [Field K] [IsAlgClosed K]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of K)) (n : ℕ)
    (ξ : MarkedMapObject sY (𝟙 (Spec (.of K))) n) :
    IsProjective ξ.of.obj.curve.toBase := by
  let C := ξ.of.obj.curve.total
  let f := ξ.of.obj.curve.toBase
  have hdim : topologicalKrullDim C ≤ 1 :=
    (TauCeti.AlgebraicGeometry.familyOfCurves_iff_of_field f).mp inferInstance |>.2
  obtain ⟨d, i, hi, hcomp⟩ := HodgeAtoms.proper_curve_h_projective K C f hdim
  have hP := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.native_proj_projective K d
  obtain ⟨P⟩ := hP.nonempty_presentation
  have hmap : Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) K) ≫
        (Scheme.Spec.mapIso
          (ProjectiveSpace.degreeZeroEquiv (Fin (d + 1)) K).toCommRingCatIso.op).symm.hom =
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) K) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) K 0))) := by
    congr 1
  have := P.isClosedImmersion
  refine ⟨⟨@ProjectiveSpace.Presentation.mk _ _ _ P.ambientDimension (i ≫ P.immersion)
    inferInstance ?_⟩⟩
  have h2 := P.immersion_toBase.trans hmap
  rw [Category.assoc]
  erw [h2]
  exact hcomp

end Stack

end HodgeAtoms
