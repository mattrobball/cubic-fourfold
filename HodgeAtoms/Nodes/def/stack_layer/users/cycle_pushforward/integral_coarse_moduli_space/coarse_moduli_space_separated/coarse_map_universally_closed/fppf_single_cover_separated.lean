module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

/-! # A single fppf cover separates points of a sheaf

A flat, locally of finite presentation, surjective morphism `p : Z ⟶ T` generates a covering
sieve for the fppf topology, so an fppf sheaf is separated for the singleton presieve
`.singleton p`; by `Presieve.isSeparatedFor_singleton` this is exactly that the restriction map
on global sections along `p` is injective.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A single flat, locally of finite presentation, surjective cover separates points of an
fppf sheaf. -/
@[blueprint "fppf_single_cover_separated"]
theorem fppf_single_cover_separated {T Z : Scheme.{u}} {p : Z ⟶ T}
    (hflat : Flat p) (hlfp : LocallyOfFinitePresentation p) (hsurj : Surjective p)
    {Y : SchemePresheaf.{u}} (hY : Presieve.IsSheaf Scheme.fppfTopology Y) :
    Function.Injective (fun a : Y.obj (Opposite.op T) => Y.map (Opposite.op p) a) := by
  letI : Flat p := hflat
  letI : LocallyOfFinitePresentation p := hlfp
  letI : Surjective p := hsurj
  have hr : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology T :=
    Precoverage.generate_mem_toGrothendieck p.singleton_mem_fppfPrecoverage
  have hsep : Presieve.IsSeparatedFor Y (Sieve.generate (Presieve.singleton p)).arrows :=
    hY.isSeparated _ hr
  have hsep' : Presieve.IsSeparatedFor Y (Presieve.singleton p) :=
    Presieve.isSeparatedFor_iff_generate.mpr hsep
  exact Presieve.isSeparatedFor_singleton.mp hsep'

end HodgeAtoms.Stack
