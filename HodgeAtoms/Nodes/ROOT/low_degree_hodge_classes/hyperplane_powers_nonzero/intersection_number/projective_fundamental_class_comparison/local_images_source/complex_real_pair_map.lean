module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.ComplexClass
public import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClass
public import HodgeConjecture.Mathlib.Topology.Category.TopPair
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.CategoryTheory.Iso
public section

open AlgebraicTopology.Singular TauCeti CategoryTheory

namespace HodgeAtoms

@[blueprint "projective_fundamental_class_comparison_complex_real_pair_map"]
theorem projectiveFundamentalClassComparisonComplexRealPairMap (p : ℕ) :
    let E := EuclideanSpace ℂ (Fin p)
    let F := EuclideanSpace ℝ (Fin (p * 2))
    let I : EuclideanSpace ℂ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (p * 2)) :=
      (Nat.mul_comm 2 p) ▸ complexEuclideanRealLinearIsometryEquiv p
    let e := EuclideanSpace.equiv (Fin p) ℂ
    let er := EuclideanSpace.equiv (Fin (p * 2)) ℝ
    let pairC : pointComplementPair (0 : E) ≅ puncturedPair ℂ p :=
      TopPair.isoOfSubset e.toHomeomorph (fun _ => not_congr e.map_eq_zero_iff)
    let pairCtoR := standardComplexRealPairIso p
    let pairI : pointComplementPair (0 : E) ≅ pointComplementPair (0 : F) :=
      TopPair.isoOfSubset I.toHomeomorph (fun _ => not_congr I.map_eq_zero_iff)
    let pairR : pointComplementPair (0 : F) ≅ puncturedPair ℝ (p * 2) :=
      TopPair.isoOfSubset er.toHomeomorph (fun _ => not_congr er.map_eq_zero_iff)
    pairC.hom ≫ pairCtoR.hom = pairI.hom ≫ pairR.hom := by
  dsimp only
  have key : ∀ (m : ℕ) (h : 2 * p = m) (v : EuclideanSpace ℂ (Fin p)) (k : Fin m),
      (EuclideanSpace.equiv (Fin m) ℝ) ((h ▸ complexEuclideanRealLinearIsometryEquiv p) v) k
        = (EuclideanSpace.equiv (Fin (2 * p)) ℝ)
          ((complexEuclideanRealLinearIsometryEquiv p) v) (h ▸ k) := by
    intro m h v k
    induction h
    rfl
  have hcast : ∀ (n m : ℕ) (h : n = m) (k : Fin m),
      Fin.cast h (h ▸ k) = k := by
    intro n m h k
    induction h
    rfl
  have core : ∀ (v : EuclideanSpace ℂ (Fin p)) (k : Fin (p * 2)),
      (EuclideanSpace.equiv (Fin (p * 2)) ℝ
          (((Nat.mul_comm 2 p) ▸ complexEuclideanRealLinearIsometryEquiv p) v)) k
        = (Complex.piCoordCLE p ((EuclideanSpace.equiv (Fin p) ℂ) v)) k := by
    intro v k
    rw [key (p * 2) (Nat.mul_comm 2 p) v k]
    simp [TauCeti.complexEuclideanRealLinearIsometryEquiv_apply, hcast, Complex.piCoordCLE,
      Complex.piBasisOneI, Module.Basis.equivFunL_apply, Module.Basis.smulTower'_repr,
      Complex.coe_basisOneI_repr, finProdFinEquiv, Fin.modNat]
  apply MorphismProperty.Arrow.Hom.ext
  · ext x
    apply Subtype.ext
    show (Complex.piCoordCLE p) ((EuclideanSpace.equiv (Fin p) ℂ) x.1) =
      (EuclideanSpace.equiv (Fin (p * 2)) ℝ)
        (((Nat.mul_comm 2 p) ▸ complexEuclideanRealLinearIsometryEquiv p) x.1)
    funext k
    exact (core x.1 k).symm
  · ext x
    show (Complex.piCoordCLE p) ((EuclideanSpace.equiv (Fin p) ℂ) x) =
      (EuclideanSpace.equiv (Fin (p * 2)) ℝ)
        (((Nat.mul_comm 2 p) ▸ complexEuclideanRealLinearIsometryEquiv p) x)
    funext k
    exact (core x k).symm

end HodgeAtoms
