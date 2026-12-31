module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
import HodgeAtoms.Nodes.def.stack_layer.users.degree_substack.syntomic_relative_dimension_bridge
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.SyntomicIntoSmooth
import HodgeAtoms.Nodes.def.equivariant_normal_bundle.regular_immersion_local_sequence
import HodgeAtoms.Nodes.def.equivariant_normal_bundle.regular_immersion_conormal_locally_free

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A closed immersion of a prestable family into a smooth scheme over an affine base is a
regular closed immersion, and its conormal sheaf is finite locally free. -/
theorem projectiveChart_isRegularClosedImmersion_conormal_finiteLocallyFree
    {R : Type u} [CommRing R] {C P : Scheme.{u}}
    (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (p : P ⟶ Spec (CommRingCat.of R)) (d : ℕ)
    (hp : SmoothOfRelativeDimension d p)
    (i : C ⟶ P) [IsClosedImmersion i]
    (hi : i ≫ p = f) :
    HodgeAtoms.IsRegularClosedImmersion i ∧
      Scheme.Modules.isFiniteLocallyFree C (Scheme.Hom.conormal i).obj := by
  have : Smooth p := SmoothOfRelativeDimension.smooth d p
  have hsynT : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 f := inferInstance
  have hsynSt : Stacks.AlgebraicGeometry.SyntomicOfRelativeDimension 1 f :=
    (HodgeAtoms.Stack.syntomic_relative_dimension_bridge f 1).mp hsynT
  have hsyn : Stacks.AlgebraicGeometry.Syntomic (i ≫ p) := by
    rw [hi]
    exact hsynSt.1
  have hregStacks : Stacks.AlgebraicGeometry.RegularIdealSheaf.IsRegularImmersion i :=
    Stacks.AlgebraicGeometry.isRegularImmersion_of_syntomic_of_smooth i p hsyn
  have hreg : HodgeAtoms.IsRegularClosedImmersion i :=
    HodgeAtoms.isRegularClosedImmersion_of_isRegularImmersion i hregStacks
  exact ⟨hreg,
    HodgeAtoms.isFiniteLocallyFree_conormal_of_isRegularClosedImmersion i hreg⟩

end HodgeAtoms
