module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Mathlib.Basic.Complex.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.InvertibleSheaf
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.DenseRationalPoints

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- There is a complex point of the blowup `Bl[X,I]` lying over a complex point
of `X` outside the centre subscheme: the support of `I` is not all of `X`
(by the codimension hypothesis at the generic point), so some closed point of
`X` lies outside it, and the blowup lift of that point gives the point of
`Bl[X,I]`. -/
@[blueprint "master_outside_special_point"]
theorem masterOutsideSpecialPoint
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    ∃ (x : ComplexPoint X) (x' : ComplexPoint Bl[X,I]),
      Point.continuousMap (Over.homMk (I).blowUpπ rfl : Bl[X,I] ⟶ X) x' = x ∧
      x.underlying ∉ Set.range I.subschemeι := by
  -- The generic point of `X` lies outside the centre: centre points have
  -- coheight at least `r ≥ 2` in `X`, the generic point has coheight `0`.
  have hgen : Order.coheight (genericPoint X.left) = ((0 : ℕ) : ℕ∞) := by
    rw [Nat.cast_zero]
    exact Order.IsMax.coheight_eq_zero isMax_top
  have hex : ∃ x : X.left, x ∉ Set.range I.subschemeι := by
    refine ⟨genericPoint X.left, ?_⟩
    rintro ⟨z, hz⟩
    obtain ⟨m, -, hm⟩ := hcodim z
    rw [hz, hgen] at hm
    have hm0 : m + r = 0 := by exact_mod_cast hm
    omega
  have hclosed : IsClosed (Set.range I.subschemeι) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact I.support.isClosed
  have : Nonempty X.left := ⟨genericPoint X.left⟩
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨ξ, hξcl, hξout⟩ := (Stacks.AlgebraicGeometry.dense_closedPoints_diff hclosed hex).nonempty
  have hξc : IsClosed {ξ} := mem_closedPoints_iff.mp hξcl
  -- The comap of `I` along the complex point at `ξ` is the unit ideal, since
  -- `ξ` is outside the support of `I`; hence it is invertible and the point
  -- lifts to the blowup.
  have hinv : (I.comap (pointOfClosedPoint X.hom ξ hξc)).IsInvertible := by
    have hcomap : I.comap (pointOfClosedPoint X.hom ξ hξc) = ⊤ := by
      rw [← Scheme.IdealSheafData.support_eq_bot_iff,
        Scheme.IdealSheafData.support_comap]
      ext y
      constructor
      · intro hy
        exfalso
        apply hξout
        have hy' : (pointOfClosedPoint X.hom ξ hξc) y ∈ (I.support : Set X.left) := hy
        rw [pointOfClosedPoint_apply, ← Scheme.IdealSheafData.range_subschemeι] at hy'
        exact hy'
      · intro hy
        simp at hy
    rw [hcomap]
    exact Scheme.IdealSheafData.isInvertible_top
  obtain ⟨g, hg⟩ := Scheme.IdealSheafData.blowUp.exists_lift I
    (pointOfClosedPoint X.hom ξ hξc) hinv
  refine ⟨Over.homMk (pointOfClosedPoint X.hom ξ hξc)
      (pointOfClosedPoint_comp X.hom ξ hξc), Over.homMk g ?_, ?_, ?_⟩
  · show g ≫ (I.blowUpπ ≫ X.hom) = 𝟙 Base
    rw [← Category.assoc, hg]
    exact pointOfClosedPoint_comp X.hom ξ hξc
  · apply Over.OverMorphism.ext
    simp only [Over.homMk_left]
    exact hg
  · have hunder : AlgebraicGeometry.Point.underlying (R := ℂ) (X := X)
        (Over.homMk (pointOfClosedPoint X.hom ξ hξc)
          (pointOfClosedPoint_comp X.hom ξ hξc)) = ξ :=
      (SpecToEquivOfLocalRing_apply_fst X.left (CommRingCat.of ℂ)
        (pointOfClosedPoint X.hom ξ hξc)).trans
        (pointOfClosedPoint_apply X.hom ξ hξc _)
    show AlgebraicGeometry.Point.underlying (R := ℂ) (X := X)
        (Over.homMk (pointOfClosedPoint X.hom ξ hξc)
          (pointOfClosedPoint_comp X.hom ξ hξc)) ∉ Set.range I.subschemeι
    rw [hunder]
    exact hξout

end HodgeAtoms
