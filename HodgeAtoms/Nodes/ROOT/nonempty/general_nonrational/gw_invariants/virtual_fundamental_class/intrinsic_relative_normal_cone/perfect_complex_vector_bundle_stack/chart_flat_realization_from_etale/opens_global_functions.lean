module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms

/-- Two ways to regard a function on an open as a global function on the open subscheme agree. -/
theorem restrictFunctorΓ_inv_app_apply {W : Scheme.{0}} (U : W.Opens) (h : ⊤ ≤ U.ι ⁻¹ᵁ U)
    (r : Γ(W, U)) :
    (W.restrictFunctorΓ.inv.app (op U)).hom r = (U.ι.appLE U ⊤ h).hom r := by
  refine congrArg (fun t : Γ(W, U) ⟶ Γ(U, ⊤) => t.hom r) ?_
  have h1 : U.ι.appLE U ⊤ h = W.presheaf.map (homOfLE (by simp) : U.ι ''ᵁ ⊤ ⟶ U).op :=
    (Scheme.Opens.ι_appLE U U ⊤ h).trans (congrArg (fun t => W.presheaf.map t)
      (Subsingleton.elim _ _))
  refine Eq.trans ?_ h1.symm
  exact (Scheme.restrictFunctorΓ_inv_app (op U)).trans
    (congrArg (fun t => W.presheaf.map t) (Subsingleton.elim _ _))

end HodgeAtoms
