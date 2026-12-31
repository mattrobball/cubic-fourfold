module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The canonical sheaf
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- For a scheme `Y` smooth of relative dimension `d` over `Spec R`, with `R` any
commutative ring, the canonical sheaf `ω_Y = Λ^d Ω¹_{Y/R}`: the determinant (sheafified
`d`-th exterior power) of the sheaf of relative Kähler differentials. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild3"]
noncomputable def canonicalSheaf {R : Type u} [CommRing R]
    (Y : Over (Spec (CommRingCat.of R))) (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] : Y.left.Modules :=
  ((SheafOfModules.exteriorPower Y.left.sheaf d).obj (letI : (Y.left).Over (Spec (CommRingCat.of R)) := ⟨Y.hom⟩; (Y.left).relativeDifferentials R))

end HodgeAtoms
