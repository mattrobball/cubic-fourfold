module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false in
/-- Cancel a Cartesian projection square from a Cartesian rectangle with
the specified representatives for the horizontal composites. -/
theorem withCell_cancel_eq {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom Y T}
    {r : StackInGroupoids.Hom Z W}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {v : StackInGroupoids.Hom Z X} {w : StackInGroupoids.Hom W S}
    (c : k.vcomp f = q.vcomp g) (d : v.vcomp f = r.vcomp w)
    (e : i.vcomp q = r.vcomp j)
    (a : i.vcomp k = v) (b : j.vcomp g = w)
    (P : IsTwoCartesianWithCell f g k q (eqToIso c))
    (V : IsTwoCartesianWithCell f w v r (eqToIso d)) :
    IsTwoCartesianWithCell q j i r (eqToIso e) := by
  have atEq : ∀ {A B : SchPseudofunctor.{u}} {l m : A ⟶ B} (t : l = m)
      (U : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : A.obj U),
      cellAt (eqToHom t) U x =
        eqToHom (congrArg (fun y : A ⟶ B => (y.app U).toFunctor.obj x) t) := by
    intro A B l m t U x
    subst m
    rfl
  refine withCell_symm (withCell_cancel (withCell_symm P) (withCell_symm V)
    (e := j) (e₁ := i) (eqToHom b) (eqToHom a) (eqToIso e.symm) ?_)
  intro U x
  simp only [Iso.symm_hom, eqToIso.hom, eqToIso.inv, atEq, eqToHom_map, eqToHom_trans]

end HodgeAtoms.Stack
