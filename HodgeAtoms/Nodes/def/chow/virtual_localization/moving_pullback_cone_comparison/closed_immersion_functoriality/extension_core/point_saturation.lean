module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.field_pair

import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- If marked points on the closed charts admit lifts over every isomorphic chart point after field extension, their ranges are saturated over the point space of the stack. -/
theorem coneSpecialization_chartSaturation {N : StackInGroupoids.{0}}
    {M : Type} {U V T : M → Scheme.{0}}
    (τ : ∀ m, StackInGroupoids.Hom (schemeStack (U m)) N)
    (q : ∀ m, V m ⟶ U m) (t : ∀ m, T m ⟶ V m) :
    let obj := fun m {S : Scheme.{0}} (a : S ⟶ U m) =>
      ((τ m).app (.mk (op S))).toFunctor.obj (show ULift.{1} (Discrete (S ⟶ U m)) from ⟨⟨a⟩⟩)
    (∀ (L : Type) [Field L] (m n : M) (a : Spec (.of L) ⟶ T m) (b : Spec (.of L) ⟶ V n),
      Nonempty (obj m (a ≫ t m ≫ q m) ≅ obj n (b ≫ q n)) →
      ∃ (L' : Type) (_ : Field L') (r : Spec (.of L') ⟶ Spec (.of L))
        (z : Spec (.of L') ⟶ T n), z ≫ t n = r ≫ b) →
    ∃ Z : StackPoints N → Prop, ∀ m (x : V m), x ∈ Set.range (t m) ↔
      Z (StackPoints.ofScheme (τ m) (q m x)) := by
  intro obj lift
  refine ⟨fun w => ∃ (m : M) (y : T m), StackPoints.ofScheme (τ m) (q m (t m y)) = w,
    fun n x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact ⟨n, y, rfl⟩
  · rintro ⟨m, y, hy⟩
    have eq : StackPoints.ofScheme ((schemeStackMap (t m ≫ q m)).vcomp (τ m)) y =
        StackPoints.ofScheme ((schemeStackMap (q n)).vcomp (τ n)) x := by
      rw [schemeStackMap_def, schemeStackMap_def]
      exact (StackPoints.ofScheme_precomp (τ m) (t m ≫ q m) y).trans
        (hy.trans (StackPoints.ofScheme_precomp (τ n) (q n) x).symm)
    obtain ⟨K, hK, a, b, -, hb, he⟩ := coneSpecialization_fieldPair _ _ eq
    rw [schemeStackMap_def, schemeStackMap_def] at he
    obtain ⟨L, hL, r, z, hz⟩ := lift K m n a b he
    let pt : Spec (.of L) := default
    exact ⟨z pt, (congrArg (fun f : Spec (.of L) ⟶ V n => f pt) hz).trans (hb (r pt))⟩

end HodgeAtoms.Stack
