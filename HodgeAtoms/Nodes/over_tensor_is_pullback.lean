module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

universe u

namespace HodgeAtoms

/-- For schemes `A` and `B` over a scheme `S`, the underlying morphisms of the projections of the
product `A ⊗ B` in `Over S`, with the structure morphisms of `A` and `B`, form a pullback square
in `Scheme`. -/
@[blueprint "over_tensor_is_pullback"]
theorem isPullback_overTensor {S : Scheme.{u}} (A B : Over S) :
    IsPullback (fst A B).left (snd A B).left A.hom B.hom :=
  Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk (fst A B) (snd A B))
    (BinaryFan.IsLimit.mk _ (fun f g => lift f g) (fun _ _ => lift_fst _ _)
      (fun _ _ => lift_snd _ _) (fun _ _ m h1 h2 =>
        CartesianMonoidalCategory.hom_ext m (lift _ _)
          (by simpa [lift_fst] using h1) (by simpa [lift_snd] using h2)))

end HodgeAtoms
