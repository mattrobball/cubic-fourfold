module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import Mathlib.Algebra.Category.Grp.Abelian
import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.Geometry.Manifold.StructureGroupoid
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.RingTheory.Ideal.AssociatedGraded
@[expose] public section
open CategoryTheory MonoidalCategory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear
/-- For any topological space `X`, even-degree cup products with complex coefficients associate
and commute: `(h ∪ v) ∪ h = v ∪ (h ∪ h)` for `h` in `H²` and `v` in `H⁴`. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane.child4"]
theorem orthogonalKills_tripleCup (X : TopCat) :
    let H2_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2
    let H4_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4
    let H6_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 6
    let H8_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 8
    let CC := ModuleCat.of ℂ ℂ
    let cupC22 : H2_C → H4_C → H6_C := fun a b ↦
      X.singularCup ℂ (MonoidalCategory.leftUnitor CC).inv (MonoidalCategory.leftUnitor CC).hom
        2 4 6 rfl a b
    let cupC22sq : H2_C → H2_C → H4_C := fun a b ↦
      X.singularCup ℂ (MonoidalCategory.leftUnitor CC).inv (MonoidalCategory.leftUnitor CC).hom
        2 2 4 rfl a b
    let cupC62 : H6_C → H2_C → H8_C := fun w a ↦
      X.singularCup ℂ (MonoidalCategory.leftUnitor CC).inv (MonoidalCategory.leftUnitor CC).hom
        6 2 8 rfl w a
    let cupC44 : H4_C → H4_C → H8_C := fun a b ↦
      X.singularCup ℂ (MonoidalCategory.leftUnitor CC).inv (MonoidalCategory.leftUnitor CC).hom
        4 4 8 rfl a b
    ∀ (hc : H2_C) (vc : H4_C),
      cupC62 (cupC22 hc vc) hc = cupC44 vc (cupC22sq hc hc) := by
  intro H2_C H4_C H6_C H8_C CC cupC22 cupC22sq cupC62 cupC44 hc vc
  have hμ : (β_ (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ (ModuleCat.{0} ℂ))).hom ≫
      (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom = (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom := by
    rw [braiding_tensorUnit_left, Category.assoc, ← unitors_inv_equal, Iso.inv_hom_id,
      Category.comp_id]
  show X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
      (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
      (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 6 2 8 rfl
      (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 4 6 rfl hc vc) hc =
    X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
      (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
      (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 4 4 8 rfl vc
      (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 2 4 rfl hc hc)
  have hAssoc1 : X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 6 2 8 rfl
        (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 4 6 rfl hc vc) hc =
      X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 6 8 rfl hc
        (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 4 2 6 rfl vc hc) :=
    TopCat.singularCup_assoc_unit X ℂ rfl rfl rfl rfl hc vc hc
  have hComm1 : X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 4 2 6 rfl vc hc =
      X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 4 6 rfl hc vc := by
    have h := TopCat.singularCup_gradedComm_tensorUnit X ℂ (M := 𝟙_ (ModuleCat.{0} ℂ)) hμ
      (show 2 + 4 = 6 from rfl) hc vc
    have h2 : X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 4 2 6 rfl vc hc =
        ((-1 : ℤ) ^ (2 * 4)) • (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 4 6 rfl hc vc) := h
    rw [h2]
    norm_num
  have hAssoc2 : X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 4 4 8 rfl
        (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 2 4 rfl hc hc) vc =
      X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 6 8 rfl hc
        (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 4 6 rfl hc vc) :=
    TopCat.singularCup_assoc_unit X ℂ rfl rfl rfl rfl hc hc vc
  have hComm2 : X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 4 4 8 rfl vc
        (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 2 4 rfl hc hc) =
      X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 4 4 8 rfl
        (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 2 4 rfl hc hc) vc := by
    have h := TopCat.singularCup_gradedComm_tensorUnit X ℂ (M := 𝟙_ (ModuleCat.{0} ℂ)) hμ
      (show 4 + 4 = 8 from rfl)
      (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 2 4 rfl hc hc) vc
    have h2 : X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 4 4 8 rfl vc
          (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
            (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
            (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 2 4 rfl hc hc) =
        ((-1 : ℤ) ^ (4 * 4)) • (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
          (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
          (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 4 4 8 rfl
          (X.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
            (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
            (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom 2 2 4 rfl hc hc) vc) := h
    rw [h2]
    norm_num
  rw [hAssoc1, hComm1, ← hAssoc2, ← hComm2]

end
