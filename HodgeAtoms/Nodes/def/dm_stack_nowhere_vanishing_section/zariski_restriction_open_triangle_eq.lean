module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.DMStackDerived

/-- For any scheme `U` and any functor from its opens to schemes with compatible
maps to `U`, every morphism `x : T ⟶ C.obj W` has the same composite to `U`
along `incl W` as along the restriction map `C.map i` followed by `incl V`. -/
@[blueprint "def.dm_stack_nowhere_vanishing_section.zariski_restriction_open_triangle_eq"]
theorem zariskiOpenTriangle_eq (U : Scheme)
    (C : U.Opens ⥤ Scheme) (incl : ∀ W, C.obj W ⟶ U)
    (hinc : ∀ {W V} (i : W ⟶ V), C.map i ≫ incl V = incl W)
    {W V : U.Opens} (i : W ⟶ V) (T : Scheme)
    (x : T ⟶ C.obj W) : x ≫ incl W = (x ≫ C.map i) ≫ incl V := by
  rw [Category.assoc, hinc i]

end HodgeAtoms.DMStackDerived
