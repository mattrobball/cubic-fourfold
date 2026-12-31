module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.ample_power_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.closed_immersion_to_standard_projective_holomorphic_immersion
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Hironaka.Manifold.DisjointUnion.Defs
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.Order.SuccPred.Fin

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A positive power of `A` gives a projective embedding whose map on complex points
is a holomorphic immersion and whose pullback of `O(1)` has that tensor-power class. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.projective_immersion"]
theorem ampleClassProjectiveImmersion
    (Y : Over (Spec (CommRingCat.of ℂ)))
    (N : ℕ) (hN : 2 ≤ N)
    (hY : «def.projective_variety» Y.left Y.hom)
    [ConnectedSpace Y.left]
    [SmoothOfRelativeDimension N Y.hom]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hA : HodgeAtoms.IsAmple Y.left A) :
    ∃ (n : ℕ) (f : ComplexPoint Y → TauCeti.ComplexProjectiveSpace n)
      (r : ℕ) (_ : 0 < r) (i : Y ⟶ (standardProjectiveO1 n).1),
      IsClosedImmersion i.left ∧
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
            (standardProjectiveO1 n).2) =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk A) ^ r ∧
      (∀ x, standardProjectiveComplexPointMap n (f x) = Point.map i x) ∧
      MDifferentiable 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) f ∧
      Manifold.IsImmersion 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) ω f := by
  have : IsProjective Y.hom := hY.2
  obtain ⟨r, n, hr, j, hi, hjBase, Lpow, hpow, ⟨e⟩⟩ :=
    HodgeAtoms.binaryFormAmplePowerEmbedding Y.hom A hA
  let i : Y ⟶ (standardProjectiveO1 n).1 := Over.homMk j hjBase
  have hClass :
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
            (standardProjectiveO1 n).2) =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk A) ^ r :=
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr ⟨e.symm⟩).trans hpow
  have hAnalytic :
      ∃ f : ComplexPoint Y → TauCeti.ComplexProjectiveSpace n,
        (∀ x, standardProjectiveComplexPointMap n (f x) = Point.map i x) ∧
        MDifferentiable 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) ω f := by
    rcases HodgeAtoms.closedImmersionToStandardProjectiveHolomorphicImmersion Y N n i hi with
      ⟨f, hPoint, hSmooth⟩
    exact ⟨f, hPoint, hSmooth.contMDiff.mdifferentiable (by simp), hSmooth.isImmersion⟩
  rcases hAnalytic with ⟨f, hPoint, hDiff, hImm⟩
  exact ⟨n, f, r, hr, i, hi, hClass, hPoint, hDiff, hImm⟩

end HodgeAtoms
