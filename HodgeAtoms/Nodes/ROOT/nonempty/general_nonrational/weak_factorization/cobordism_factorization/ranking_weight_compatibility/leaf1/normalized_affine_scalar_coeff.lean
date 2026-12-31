module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.normalized_affine_point_appTop_ofConv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.normalized_affine_scalar_mul

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Opposite
open scoped MonObj

namespace HodgeAtoms

/-- Pullback of `single(χ, c)` along the product of two points of a diagonalizable
group scheme, restricted to any open, is the product of the pullback of
`single(χ, c)` along the first point and the pullback of `single(χ, 1)` along
the second. -/
@[blueprint "normalized_affine_scalar_coeff"]
theorem normalizedAffineScalarCoeff {R : Type} [CommRing R]
    (𝒢 : TauCeti.FGCommGrpCat)
    {T : Over (Spec (CommRingCat.of R))}
    (a b : T ⟶ (TauCeti.DiagonalizableGroup.groupScheme R 𝒢).X)
    (χ : 𝒢) (c : R) {W : T.left.Opens} :
    T.left.presheaf.map W.leTop.op
        ((a * b).left.appTop
          ((TauCeti.DiagonalizableGroup.groupScheme_X_left R 𝒢).symm ▸
            (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R 𝒢))).inv
              (MonoidAlgebra.single χ c))) =
      T.left.presheaf.map W.leTop.op
          (a.left.appTop
            ((TauCeti.DiagonalizableGroup.groupScheme_X_left R 𝒢).symm ▸
              (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R 𝒢))).inv
                (MonoidAlgebra.single χ c))) *
        T.left.presheaf.map W.leTop.op
          (b.left.appTop
            ((TauCeti.DiagonalizableGroup.groupScheme_X_left R 𝒢).symm ▸
              (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R 𝒢))).inv
                (MonoidAlgebra.single χ 1))) := by
  have hsingle : MonoidAlgebra.single χ c =
      algebraMap R (MonoidAlgebra R 𝒢) c * MonoidAlgebra.single χ 1 := by
    rw [← Algebra.smul_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  -- Base scalars are independent of the chosen point (AlgHom.commutes).
  have hbase : ∀ (p p' : T ⟶ (TauCeti.DiagonalizableGroup.groupScheme R 𝒢).X),
      (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T p).ofConv
          (algebraMap R (MonoidAlgebra R 𝒢) c) =
        (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T p').ofConv
          (algebraMap R (MonoidAlgebra R 𝒢) c) := by
    intro p p'
    simp only [AlgHom.commutes]
  -- Landed unit formula, rewritten in ofConv form via appTop = ofConv.
  have hunit :
      T.left.presheaf.map W.leTop.op
          ((TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T (a * b)).ofConv
            (MonoidAlgebra.single χ 1)) =
        T.left.presheaf.map W.leTop.op
            ((TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T a).ofConv
              (MonoidAlgebra.single χ 1)) *
          T.left.presheaf.map W.leTop.op
            ((TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T b).ofConv
              (MonoidAlgebra.single χ 1)) := by
    have h := normalizedAffineScalarMul (R := R) 𝒢 a b χ (W := W)
    rw [normalizedAffinePointAppTopOfConv 𝒢 (a * b) (MonoidAlgebra.single χ 1),
      normalizedAffinePointAppTopOfConv 𝒢 a (MonoidAlgebra.single χ 1),
      normalizedAffinePointAppTopOfConv 𝒢 b (MonoidAlgebra.single χ 1)] at h
    exact h
  -- Rewrite the statement targets by appTop = ofConv.
  rw [normalizedAffinePointAppTopOfConv 𝒢 (a * b) (MonoidAlgebra.single χ c),
    normalizedAffinePointAppTopOfConv 𝒢 a (MonoidAlgebra.single χ c),
    normalizedAffinePointAppTopOfConv 𝒢 b (MonoidAlgebra.single χ 1)]
  -- Factor the coefficient: ofConv (single χ c) = ofConv (algMap c) * ofConv (single χ 1).
  have hmulp : ∀ (p : T ⟶ (TauCeti.DiagonalizableGroup.groupScheme R 𝒢).X),
      (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T p).ofConv
          (MonoidAlgebra.single χ c) =
        (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T p).ofConv
            (algebraMap R (MonoidAlgebra R 𝒢) c) *
          (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T p).ofConv
            (MonoidAlgebra.single χ 1) := by
    intro p
    rw [hsingle, map_mul]
  rw [hmulp (a * b), hmulp a, hbase (a * b) a]
  -- Goal: map (s * u_{a*b}) = map (s * u_a) * map u_b.
  set ρ := CommRingCat.Hom.hom (T.left.presheaf.map W.leTop.op)
  set s := (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T a).ofConv
      (algebraMap R (MonoidAlgebra R 𝒢) c)
  set ua := (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T a).ofConv
      (MonoidAlgebra.single χ 1)
  set ub := (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T b).ofConv
      (MonoidAlgebra.single χ 1)
  set uab := (TauCeti.DiagonalizableGroup.groupSchemePointsAlgΓMulEquiv 𝒢 T (a * b)).ofConv
      (MonoidAlgebra.single χ 1)
  -- map (s * uab) = map s * map uab = map s * (map ua * map ub) = map (s * ua) * map ub.
  have hL : ρ (s * uab) = ρ s * ρ uab := map_mul ρ s uab
  have hR : ρ (s * ua) = ρ s * ρ ua := map_mul ρ s ua
  calc
    ρ (s * uab) = ρ s * ρ uab := hL
    _ = ρ s * (ρ ua * ρ ub) := by rw [hunit]
    _ = (ρ s * ρ ua) * ρ ub := by rw [mul_assoc]
    _ = ρ (s * ua) * ρ ub := by rw [hR]

end HodgeAtoms
