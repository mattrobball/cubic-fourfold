module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.PositiveRankSurjectivity
import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.AmbientChart

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.AffineSpace
namespace HodgeAtoms.Stack

universe u

/-- Splitting the affine coordinates into two blocks identifies the ambient
representation with a binary product, with the indicated coordinate projections. -/
theorem affineSpaceBlockIso (S : Scheme.{u}) {I J K : Type u} (e : I ⊕ J ≃ K) :
    let X := Over.mk (AffineSpace I S ↘ S)
    let Y := Over.mk (AffineSpace J S ↘ S)
    let Z := Over.mk (AffineSpace K S ↘ S)
    ∃ b : Z ≅ X ⊗ Y,
      (b.hom ≫ fst X Y).left = reindex (fun i => e (.inl i)) S ∧
      (b.hom ≫ snd X Y).left = reindex (fun j => e (.inr j)) S := by
  intro X Y Z
  let q := Stacks.Chow.isPullback_affineSpace_sum I J S
  let r := Stacks.Chow.affineSpaceReindexIso e.symm S
  let a := r ≪≫ q.isoPullback
  have hr : r.hom = reindex e S := rfl
  have h₁ : a.hom ≫ pullback.fst _ _ = reindex (fun i => e (.inl i)) S := by
    rw [show a.hom = r.hom ≫ q.isoPullback.hom from rfl, Category.assoc,
      q.isoPullback_hom_fst, hr, Stacks.Chow.affineSpace_reindex_comp]
    rfl
  have h₂ : a.hom ≫ pullback.snd _ _ = reindex (fun j => e (.inr j)) S := by
    rw [show a.hom = r.hom ≫ q.isoPullback.hom from rfl, Category.assoc,
      q.isoPullback_hom_snd, hr, Stacks.Chow.affineSpace_reindex_comp]
    rfl
  have h : a.hom ≫ (X ⊗ Y).hom = Z.hom := by
    change a.hom ≫ pullback.fst _ _ ≫ (AffineSpace I S ↘ S) = (AffineSpace K S ↘ S)
    rw [← Category.assoc, h₁, reindex_over]
  exact ⟨Over.isoMk a h, h₁, h₂⟩

end HodgeAtoms.Stack
