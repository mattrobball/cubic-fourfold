module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

set_option synthInstance.maxHeartbeats 1000000

/-- The class `β_f = Σ_{v ∈ V} (f ∘ ν_v)_*(η_ℙ¹)` of a genus-zero stable map, stated for an
arbitrary complex scheme in place of the target: for a scheme `Y` over `Spec ℂ`, a finite index
type `V` standing for the finite set of irreducible components of the marked nodal curve `C`, and
continuous maps `u : V → C(ℙ¹(ℂ), Y(ℂ))` standing for the maps `f ∘ ν_v` induced by the
normalization parametrizations `ν_v` of the components, this is the finite sum, in the actual
integral singular homology `AlgebraicTopology.Singular.IntegralSingularHomology 2 (TopCat.of
Y(ℂ))`, of the pushforwards of the complex-oriented integral fundamental class `η_ℙ¹` of `ℙ¹(ℂ)`
along the `u v`.

Concretely, `η_ℙ¹` is the image in `IntegralSingularHomology 2 (TopCat.of ℙ¹(ℂ))` of the unique
class in the `ModuleCat ℤ` homology model `AlgebraicTopology.Singular.Homology ℤ` characterized
by the complex-oriented local chart classes of `integral_complex_fundamental_class` at `N = 1`,
transported through `HodgeAtoms.IntegralKronecker.homologyComparison`, and each pushforward is
the morphism `((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
(AddCommGrpCat.of ℤ)).map (TopCat.ofHom (u v))` of the actual singular homology functor.

This general finite-family definition says exactly what the declaration says: an arbitrary
complex scheme, an arbitrary finite index type, and an arbitrary family of continuous maps.
The stable-map class `β_f` is the special case where `Y` is the smooth connected projective
target variety, `V` is the set of normalization components and `u v = f ∘ ν_v`; the fundamental
class `[C]` is the special case `Y = C` and `u v = ν_v`. Further stable-map properties
(independence of ordering and parametrizations, `f_*[C] = β_f`, vanishing for contracted
components) are not part of this definition and are stated as separate lemma nodes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class"]
noncomputable def stableMapHomologyClass
    (Y : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (V : Type) [Fintype V]
    (u : V → ContinuousMap
      (TopCat.of (AlgebraicGeometry.ComplexPoint
        (CategoryTheory.Over.mk
          (ProjectiveSpace.toBase (Fin 2) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))))))
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y))) :
    AlgebraicTopology.Singular.IntegralSingularHomology 2
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) := by
  let S := AlgebraicGeometry.Spec (CommRingCat.of ℂ)
  let P : CategoryTheory.Over S :=
    CategoryTheory.Over.mk (ProjectiveSpace.toBase (Fin 2) S)
  letI : SmoothOfRelativeDimension 1 P.hom :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  letI : IsProjective P.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 P.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  letI : ConnectedSpace P.left := HodgeAtoms.projective_line_connected
  let ηₘ : AlgebraicTopology.Singular.Homology ℤ
      (TopCat.of (AlgebraicGeometry.ComplexPoint P)) 2 :=
    Classical.choose (HodgeAtoms.integral_complex_fundamental_class 1 P)
  let η : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (TopCat.of (AlgebraicGeometry.ComplexPoint P)) :=
    (HodgeAtoms.IntegralKronecker.homologyComparison
      (TopCat.of (AlgebraicGeometry.ComplexPoint P)) 2).symm ηₘ
  exact ∑ v : V,
    (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (u v))).hom η

end HodgeAtoms
