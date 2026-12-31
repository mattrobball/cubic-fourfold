module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.joining_line_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.joining_line_map
public section

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Pointwise elimination for a joining-line map: at an `A`-point of the source whose two
projective components are the coordinate points `[x_i]` and `[y_i]`, there is a Grassmannian
point over `A` whose kernel is spanned by the two coordinate vectors and which classifies
the composite with the joining-line map. -/
theorem IsJoiningLineMap.elim
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {ι : Type} [Fintype ι] {b : Module.Basis ι R M} {k : ℕ}
    {U : Scheme.{u}}
    {e : U ⟶ pullback (ProjectiveSpace.toBase.{u, 0} ι (Spec (CommRingCat.of R)))
      (ProjectiveSpace.toBase.{u, 0} ι (Spec (CommRingCat.of R)))}
    {j : U ⟶ Module.Grassmannian.scheme R M k}
    (hj : IsJoiningLineMap b k e j)
    (A : Type u) [CommRing A] [Algebra R A] (x y : ι → A)
    (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
    (g : Spec (CommRingCat.of A) ⟶ U)
    (hg1 : g ≫ e ≫ pullback.fst _ _ = projectiveCoordinatePoint (R := R) x hx)
    (hg2 : g ≫ e ≫ pullback.snd _ _ = projectiveCoordinatePoint (R := R) y hy) :
    ∃ N : Module.Grassmannian A (A ⊗[R] M) k,
      N.toSubmodule = Submodule.span A
        {∑ i, x i ⊗ₜ[R] b i, ∑ i, y i ⊗ₜ[R] b i} ∧
      g ≫ j = Module.Grassmannian.toSchemeHom N :=
  hj A x y hx hy g hg1 hg2

end HodgeAtoms
