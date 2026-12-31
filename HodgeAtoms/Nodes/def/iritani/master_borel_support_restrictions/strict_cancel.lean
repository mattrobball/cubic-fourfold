module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.strict_zero
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.fibre
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.pullback_basis
import StacksFrontier.RingTheory.IntegrallyClosed.FlatEqualizerNormal
import Mathlib.AlgebraicGeometry.Morphisms.Flat

public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- On an affine open of a smooth complex scheme let s be a regular non-zero-divisor
and x another regular section. If the product s x evaluated at a point equals s at
that point times c times x at its image under an endomorphism whenever both points
lie in the open, then x there equals c times x at its image. -/
theorem weight_of_regular_product {Y : Over S} [Smooth Y.hom]
    (V : Y.left.affineOpens) (s x : Γ(Y.left, V.1)) (hs : s ∈ nonZeroDivisors _)
    (f : Y ⟶ Y) (c : ℂ)
    (he : ∀ w : ComplexPoint Y, w.underlying ∈ V.1 → (Point.map f w).underlying ∈ V.1 →
      Point.evaluate V.1 s w * (c * Point.evaluate V.1 x (Point.map f w)) =
        Point.evaluate V.1 s w * Point.evaluate V.1 x w) :
    ∀ w : ComplexPoint Y, w.underlying ∈ V.1 → (Point.map f w).underlying ∈ V.1 →
      c * Point.evaluate V.1 x (Point.map f w) = Point.evaluate V.1 x w := by
  intro w hw hw'
  have hwO : w.underlying ∈ V.1 ⊓ f.left ⁻¹ᵁ V.1 := ⟨hw, hw'⟩
  obtain ⟨O, hO, hwO, hsub⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens Y.left)) hwO
  have hV : O ≤ (𝟙 Y.left) ⁻¹ᵁ V.1 := hsub.trans inf_le_left
  have hf : O ≤ f.left ⁻¹ᵁ V.1 := hsub.trans inf_le_right
  let ρ := Scheme.Hom.appLE (𝟙 Y.left) V.1 O hV
  let C := @algebraMap ℂ Γ(Y.left, O) _ _ (overSpecAlgebra Y O) c
  let u := C * f.left.appLE V.1 O hf x
  have hρ (a : Γ(Y.left, V.1)) (y : ComplexPoint Y) (hy : y.underlying ∈ O) :
      Point.evaluate O (ρ a) y = Point.evaluate V.1 a y := by
    refine (complexPoint_evaluate_appLE (𝟙 Y) hV a y hy).trans ?_
    exact congrArg (Point.evaluate V.1 a) (Point.map_id y)
  have hu (y : ComplexPoint Y) (hy : y.underlying ∈ O) :
      Point.evaluate O u y = c * Point.evaluate V.1 x (Point.map f y) := by
    dsimp only [u]
    rw [evaluate_mul_of_mem _ _ _ _ hy]
    exact congrArg₂ (· * ·) (evaluate_overSpecAlgebraMap O c y hy)
      (complexPoint_evaluate_appLE f hf x y hy)
  have hzero : ρ s * (u - ρ x) = 0 := by
    refine regularSection_zero_of_evaluate (Y := Y) O _ ?_
    intro y hy
    have hsub' : Point.evaluate O (u - ρ x) y =
        Point.evaluate O u y - Point.evaluate O (ρ x) y := by
      simp only [evaluate_of_mem _ _ _ hy, map_sub]
    rw [evaluate_mul_of_mem _ _ _ _ hy, hsub', hρ s y hy, hu y hy, hρ x y hy, mul_sub,
      he y (hV hy) (hf hy), sub_self]
  have hreg : ρ s ∈ nonZeroDivisors _ :=
    Stacks.RingHom.mem_nonZeroDivisors_of_flat
      (Flat.flat_appLE (𝟙 Y.left) V.2 hO hV) hs
  have heq : u = ρ x := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hreg).1 _ hzero)
  rw [← hu w hwO, heq, hρ x w hwO]

end HodgeAtoms
