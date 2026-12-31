module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_structure
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_chow
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.proj_model_tower
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.PositiveRankSurjectivity
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Composition
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Equidimensional

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The projective tower has the expected dimension, including the empty product. -/
theorem productProj_topologicalKrullDim (K : Type u) [Field K] (n r : ℕ) :
    topologicalKrullDim (X_r K n r) = ((r * n : ℕ) : WithBot ℕ∞) := by
  have hrel : Stacks.AlgebraicGeometry.RelativeDimension (sX_r K n r) (r * n) := by
    induction r with
    | zero =>
      have := isIso_sX_r_zero K n
      rw [Nat.zero_mul]
      exact Stacks.Chow.relativeDimension_of_isIso _
    | succ r ih =>
      have h := (isProjectiveTower_projMvPolynomial K n).of_isPullback
        (productProjPr_isPullback K n r) (Iso.refl _)
      obtain ⟨hl, hf, hd⟩ :=
        Stacks.WeilDeRham.locallyOfFiniteType_flat_relativeDimension_of_isProjectiveTower h
      have : Flat (productProjPr₁ K n r) := hf
      have he := Stacks.AlgebraicGeometry.RelativeDimension.comp_of_flat
        (productProjPr₁ K n r) (sX_r K n r) hd ih
      rw [Nat.succ_mul, Nat.add_comm (r*n) n]
      have tr {A B : Scheme.{u}} {f g : A ⟶ B} [LocallyOfFiniteType f] [LocallyOfFiniteType g]
          (e : f = g) {m : ℕ} : Stacks.AlgebraicGeometry.RelativeDimension f m →
            Stacks.AlgebraicGeometry.RelativeDimension g m := by
        subst g
        exact id
      exact tr (productProjPr₁_comp_sX K n r) he
  have := productProj_isIntegral K n r
  exact Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_relativeDimension (sX_r K n r) hrel

end HodgeAtoms.Stack
