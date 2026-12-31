module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- An isomorphism of invertible sheaves on a scheme yields an isomorphism of their
underlying sheaves of modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.invertibleSheaf_iso_obj"]
theorem invertibleSheaf_iso_obj {X : Scheme.{u}}
    (L K : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (e : L ≅ K) :
    Nonempty (L.obj ≅ K.obj) := by
  exact ⟨(ObjectProperty.ι _).mapIso e⟩

end HodgeAtoms

end
