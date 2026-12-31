module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms
local notation "B" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

theorem stableMapHomologyClass_eq_of_homotopic
    (Y : Over B) (V : Type) [Fintype V]
    (u v : V → ContinuousMap (ComplexPoint P) (ComplexPoint Y))
    (H : ∀ i, (u i).Homotopic (v i)) :
    stableMapHomologyClass Y V u = stableMapHomologyClass Y V v := by
  unfold stableMapHomologyClass
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact congrArg AddCommGrpCat.Hom.hom
    (ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic
      (AddCommGrpCat.of ℤ) 2 (H i))

open AlgebraicTopology.Singular
open scoped Manifold ContDiff

/-- The component sum uses a projective-line class satisfying the complex chart
normalization at every point. -/
theorem stableMapHomologyClass_exists_fundamental
    (Y : Over B) (V : Type) [Fintype V]
    (u : V → ContinuousMap (ComplexPoint P) (ComplexPoint Y)) :
    letI : SmoothOfRelativeDimension 1 (P).hom := projective_space_smooth_relative_dimension 1
    letI : IsProjective (P).hom :=
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 (P).left
          immersion_toBase := Category.id_comp _ }⟩⟩
    ∃ c : Homology ℤ (TopCat.of (ComplexPoint P)) 2,
      (∀ (x : ComplexPoint P) (φ : OpenPartialHomeomorph (ComplexPoint P) (Fin 1 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint P) →
        ∀ hx : x ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
            chartLocalClass 1 φ x hx) ∧
      stableMapHomologyClass Y V u =
        ∑ i : V, (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
          (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (u i))).hom
            ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint P)) 2).symm c) := by
  let : SmoothOfRelativeDimension 1 (P).hom := projective_space_smooth_relative_dimension 1
  let : IsProjective (P).hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 (P).left
        immersion_toBase := Category.id_comp _ }⟩⟩
  let : ConnectedSpace (P).left := projective_line_connected
  refine ⟨_, (Classical.choose_spec (integral_complex_fundamental_class 1 P)).1, ?_⟩
  rfl

end HodgeAtoms
