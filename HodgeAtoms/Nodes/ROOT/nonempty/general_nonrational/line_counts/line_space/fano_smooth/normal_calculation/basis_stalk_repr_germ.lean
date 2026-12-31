module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Tactic

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

/-- If a basis of sections of a module sheaf over an open `U` has germs forming the basis
`frame` of the stalk at `x`, then the `i`-th coordinate in `frame` of the germ of a
section is the germ of its `i`-th coordinate in the basis of sections. -/
@[blueprint "basis_stalk_repr_germ"]
theorem basis_stalk_repr_germ
    {X : Scheme.{u}} {F : X.Modules} {U : X.Opens} {x : X} (hx : x ∈ U)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι Γ(X, U) Γ(F, U))
    (frame : Module.Basis ι (X.presheaf.stalk x) (F.presheaf.stalk x))
    (hframe : ∀ i, frame i = F.presheaf.germ U x hx (b i))
    (s : Γ(F, U)) (i : ι) :
    frame.repr (F.presheaf.germ U x hx s) i =
      (X.presheaf.germ U x hx).hom (b.repr s i) := by
  classical
  have hs : s = ∑ j : ι, b.repr s j • b j := (b.sum_repr s).symm
  have hgerm : F.presheaf.germ U x hx s =
      ∑ j : ι, (X.presheaf.germ U x hx).hom (b.repr s j) • frame j := by
    conv_lhs => rw [hs]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Scheme.Modules.germ_smul, hframe]
  rw [hgerm]
  rw [Module.Basis.repr_sum_self]

end HodgeAtoms
