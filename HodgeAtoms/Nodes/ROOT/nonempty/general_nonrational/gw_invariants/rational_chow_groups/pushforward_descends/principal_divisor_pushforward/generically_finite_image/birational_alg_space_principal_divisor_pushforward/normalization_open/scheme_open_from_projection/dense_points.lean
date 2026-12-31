module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.points_surjective

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a nonempty open subscheme `ι : U ⟶ S` of an integral scheme and a fibrewise equivalence
`e : h_S ⟶ X`, the points of `U` have dense image in `|X|` under `h_U ⟶ h_S ⟶ X`. -/
@[blueprint "birational_alg_space.scheme_open_from_projection.dense_points"]
theorem denseRange_stackPoints_schemeOpen_vcomp_equiv {U S : Scheme.{u}} [IsIntegral S]
    [Nonempty U] {X : StackInGroupoids.{u}} (ι : U ⟶ S) [IsOpenImmersion ι]
    (e : StackInGroupoids.Hom (schemeStack S) X) (he : e.IsFiberwiseEquiv) :
    DenseRange (StackPoints.ofScheme
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map ι)).vcomp e)) := by
  have h_denseι : DenseRange ι := by
    change Dense (Set.range ι)
    exact (IsOpenImmersion.isOpen_range ι).dense (Set.range_nonempty ι)
  have h_cont : Continuous (StackPoints.ofScheme e) := by
    apply continuous_iff_coinduced_le.2
    exact le_iSup_of_le S (le_iSup_of_le e le_rfl)
  have h_surj : Function.Surjective (StackPoints.ofScheme e) :=
    stackPoints_ofScheme_surjective_of_isFiberwiseEquiv e he
  have h_comp : StackPoints.ofScheme
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map ι)).vcomp e) =
        (StackPoints.ofScheme e) ∘ ι := by
    funext x
    exact StackPoints.ofScheme_precomp e ι x
  rw [h_comp]
  exact DenseRange.comp h_surj.denseRange h_denseι h_cont

end HodgeAtoms.Stack
