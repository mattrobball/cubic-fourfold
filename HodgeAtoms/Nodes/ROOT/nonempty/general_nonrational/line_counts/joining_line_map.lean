module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import TauCeti.AlgebraicGeometry.Grassmannian.Points

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Let `M` be an `R`-module with basis `b` indexed by `ι`, and let `e : U ⟶ ℙ × ℙ` be a morphism
to the square of projective space over `Spec R`. A morphism `j` from `U` to the Grassmannian of
rank-`k` quotients of `M` is the joining-line map when, for every `R`-algebra `A` and every
`A`-point `g` of `U` whose two image points in `ℙ` have homogeneous coordinates `x` and `y`, the
submodule of `A ⊗ M` spanned by `∑ x_i ⊗ b_i` and `∑ y_i ⊗ b_i` has projective quotient of rank
`k`, and `g ≫ j` is the `A`-point of the Grassmannian classifying this submodule. -/
@[blueprint "joining_line_map"]
def IsJoiningLineMap
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {ι : Type} [Fintype ι] (b : Module.Basis ι R M) (k : ℕ)
    {U : Scheme.{u}}
    (e : U ⟶ pullback (ProjectiveSpace.toBase.{u, 0} ι (Spec (CommRingCat.of R)))
      (ProjectiveSpace.toBase.{u, 0} ι (Spec (CommRingCat.of R))))
    (j : U ⟶ Module.Grassmannian.scheme R M k) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (x y : ι → A)
    (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
    (g : Spec (CommRingCat.of A) ⟶ U),
    g ≫ e ≫ pullback.fst _ _ = projectiveCoordinatePoint (R := R) x hx →
    g ≫ e ≫ pullback.snd _ _ = projectiveCoordinatePoint (R := R) y hy →
    ∃ N : Module.Grassmannian A (A ⊗[R] M) k,
      N.toSubmodule = Submodule.span A
        {∑ i, x i ⊗ₜ[R] b i, ∑ i, y i ⊗ₜ[R] b i} ∧
      g ≫ j = Module.Grassmannian.toSchemeHom N

end HodgeAtoms
