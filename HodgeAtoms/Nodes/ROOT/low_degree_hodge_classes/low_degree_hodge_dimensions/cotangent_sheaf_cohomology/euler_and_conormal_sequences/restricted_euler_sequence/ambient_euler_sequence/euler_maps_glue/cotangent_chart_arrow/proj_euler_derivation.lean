module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.localization_dual_partial_fst
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.euler_partial_locally_fraction
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.euler_partial_base_eq_zero

/-!
# The Euler partial derivation into O(-1)
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum (Proj.structureSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- The `k`-th Euler partial derivative `∂/∂x_k : 𝒪_{Proj ℂ[x₀,…,x₅]} ⟶ O(-1)`, a relative `ℂ`-derivation
into the local-fraction sheaf `O(-1)`. On a section `r`, it sends `y ↦ r(y) = a/s ∈ A_(y)` to
`y ↦ ∂(a/s)/∂x_k = (s ∂a/∂x_k - a ∂s/∂x_k)/s² ∈ A_y`, a local fraction of degree `-1`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.proj_euler_derivation"]
def projEulerDerivation (k : Fin 6) :
    PresheafOfModulesOfCommRing.Derivation (Proj.twistingSheaf A (-1 : ℤ)).val
      (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
            (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)).c where
  d {U} :=
    { toFun := fun r => ⟨fun y => (localizationDualPartial y.1 k
            ((show (Proj.structureSheaf A).1.obj U from r).1 y).val).snd, private_decl% (eulerPartial_isLocallyFraction k U r)⟩
      map_zero' := Subtype.ext (funext fun y => by
        change (localizationDualPartial y.1 k (HomogeneousLocalization.val 0)).snd = 0
        simp)
      map_add' := fun r r' => Subtype.ext (funext fun y => by
        change (localizationDualPartial y.1 k
          (((show (Proj.structureSheaf A).1.obj U from r).1 y +
            (show (Proj.structureSheaf A).1.obj U from r').1 y)).val).snd = _ + _
        simp) }
  d_mul := fun {U} r r' => Subtype.ext (funext fun y => by
    change (localizationDualPartial y.1 k
          (((show (Proj.structureSheaf A).1.obj U from r).1 y *
            (show (Proj.structureSheaf A).1.obj U from r').1 y)).val).snd =
      ((show (Proj.structureSheaf A).1.obj U from r).1 y).val *
          (localizationDualPartial y.1 k
            ((show (Proj.structureSheaf A).1.obj U from r').1 y).val).snd +
      ((show (Proj.structureSheaf A).1.obj U from r').1 y).val *
          (localizationDualPartial y.1 k
            ((show (Proj.structureSheaf A).1.obj U from r).1 y).val).snd
    rw [HomogeneousLocalization.val_mul, map_mul, TrivSqZeroExt.snd_mul]
    rw [localizationDualPartial_fst y.1 k, localizationDualPartial_fst y.1 k]
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring)
  d_map := fun f x => rfl
  d_app := fun {X} a => Subtype.ext (funext fun y => eulerPartial_base_eq_zero k X a y)

end
