module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_square_paste_exact
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false in
/-- Paste two Cartesian equality squares, retaining chosen representatives
of the composites and the equality cell on the rectangle. -/
theorem withCell_paste_eq {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom Y T}
    {r : StackInGroupoids.Hom Z W}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {v : StackInGroupoids.Hom Z X} {w : StackInGroupoids.Hom W S}
    (c : k.vcomp f = q.vcomp g) (d : v.vcomp f = r.vcomp w)
    (e : i.vcomp q = r.vcomp j)
    (a : i.vcomp k = v) (b : j.vcomp g = w)
    (P : IsTwoCartesianWithCell f g k q (eqToIso c))
    (D : IsTwoCartesianWithCell q j i r (eqToIso e)) :
    IsTwoCartesianWithCell f w v r (eqToIso d) := by
  subst v w
  obtain ⟨sp, ap, fp, gp, cp⟩ := P.exists_square
  obtain ⟨sd, ad, fd, gd, cd⟩ := D.exists_square
  obtain ⟨so, ao, fo, go, co⟩ := twoCartesianSquare_paste_exact
    (A := Y) (A' := Z) (B := X) (C := T) (C' := W) (D := S)
    (top := k) (left := q) (mA := i) (left' := r) (mC := j)
    sp ap fp gp sd ad fd gd (eqToIso c) cp (eqToIso e) cd
  exact IsTwoCartesianWithCell.of_square so ao fo go
    (co.trans (heq_of_eq (pastedCell_eqToIso c e d)))

end HodgeAtoms.Stack
