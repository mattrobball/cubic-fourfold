module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeTautological

variable {T : Scheme.{u}}

/-! ### Part 3: Scheme-level base change for `𝒪(1)`, `𝒪(-1)`, and the tautological inclusion -/

/-- For `g : T' ⟶ T` and `e : g^* E ≅ E'`, the induced dual pullback isomorphism
`g^* E^∨ ≅ E'^∨`. -/
def dualPullbackIsoOfIso {T' T : Scheme.{u}} (g : T' ⟶ T)
    (E : FiniteLocallyFreeSheaf T) (E' : FiniteLocallyFreeSheaf T')
    (e : (FiniteLocallyFreeSheaf.pullback g).obj E ≅ E') :
    (Scheme.Modules.pullback g).obj E.dual.obj ≅ E'.dual.obj :=
  (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E.dual)).symm ≪≫
    (Scheme.Modules.isFiniteLocallyFree T').ι.mapIso
      (FiniteLocallyFreeSheaf.pullbackDualIso g E ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso e.op).symm)

end SchemeTautological

end HodgeAtoms.Stack
