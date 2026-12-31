module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Dual

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

/-- Tensoring with an invertible sheaf is cancellative: if `L` is invertible and
`L ⊗ E ≅ L ⊗ F`, then `E ≅ F`. The proof tensors with the internal-Hom dual of `L` and
uses that the evaluation `L∨ ⊗ L → O_Y` is an isomorphism. -/
@[blueprint "invertible_tensor_cancel"]
theorem invertible_tensor_cancel
    {X : Scheme} (L E F : X.Modules)
    (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L)
    (h : Nonempty (TauCeti.SheafOfModules.tensorProduct X.sheaf L E ≅
      TauCeti.SheafOfModules.tensorProduct X.sheaf L F)) :
    Nonempty (E ≅ F) := by
  obtain ⟨h⟩ := h
  -- The invertible sheaf `L`, and evaluation `L∨ ⊗ L ≅ O` via `tensorDualIsoSheaf`.
  let L' : TauCeti.AlgebraicGeometry.InvertibleSheaf X := ⟨L, hL⟩
  let eLdual : TauCeti.SheafOfModules.tensorProduct X.sheaf L.dual L ≅
      _root_.SheafOfModules.unit X.ringCatSheaf :=
    TauCeti.SheafOfModules.tensorProductComm X.sheaf L.dual L ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf
        (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj L')).symm ≪≫
      (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj L'
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L'))).symm ≪≫
      TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorDualIsoSheaf L' ≪≫
      TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit X
  exact ⟨(TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf E).symm ≪≫
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf eLdual.symm ≪≫
    TauCeti.SheafOfModules.tensorProductAssoc X.sheaf L.dual L E ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf h ≪≫
    (TauCeti.SheafOfModules.tensorProductAssoc X.sheaf L.dual L F).symm ≪≫
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf eLdual ≪≫
    TauCeti.SheafOfModules.tensorProductUnitIsoLeft X.sheaf F⟩

end HodgeAtoms
