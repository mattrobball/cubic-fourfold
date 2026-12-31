module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Associator

public section

open CategoryTheory TauCeti.AlgebraicGeometry MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack

universe u

/-- For a Deligne--Mumford stack `X` and invertible sheaves of modules `P` and `N` on the
étale site of `X`, the sheaf `N` is isomorphic to `P ⊗ (P ⊗ N∨)∨`. -/
theorem invertible_tensor_dual_cancel
    {X : StackInGroupoids.{u}} (_hX : IsDeligneMumford X)
    (P N : SheafOfModules.{u + 1, u + 1, u + 1, u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    [TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) P]
    [TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) N] :
    Nonempty (N ≅ TauCeti.SheafOfModules.tensorProduct
      (structureSheafCommRing X.toSchPseudofunctor) P
      (TauCeti.SheafOfModules.tensorProduct
        (structureSheafCommRing X.toSchPseudofunctor) P N.dual).dual) := by
  let R := structureSheafCommRing X.toSchPseudofunctor
  let S := TauCeti.SheafOfModules.ringCatSheaf R
  let unitC : SheafOfModules.{u + 1, u + 1, u + 1, u + 1} S :=
    SheafOfModules.unit S
  let bridge (M N : SheafOfModules.{u + 1, u + 1, u + 1, u + 1} S) :
      TauCeti.SheafOfModules.tensorProduct R M N ≅ M ⊗ N :=
    TauCeti.SheafOfModules.tensorProductIso R M N ≪≫
      (SheafOfModules.tensorUnderlyingIso M N).symm
  have hItp : TauCeti.SheafOfModules.IsInvertible (R := S)
      (TauCeti.SheafOfModules.tensorProduct R P N.dual) :=
    TauCeti.SheafOfModules.IsInvertible.tensorProduct.{u + 1, u + 1, u + 1}
      (R := R) (M := P) (N := N.dual)
  let I : SheafOfModules.{u + 1, u + 1, u + 1, u + 1} S := P ⊗ N.dual
  have hI : TauCeti.SheafOfModules.IsInvertible (R := S) I :=
    TauCeti.SheafOfModules.IsInvertible.of_iso.{u + 1, u + 1, u + 1}
      (R := S) (bridge P N.dual) (h := hItp)
  have hEvalN : IsIso ((ihom.ev N).app (SheafOfModules.unit S)) :=
    SheafOfModules.isIso_evaluation_dual_of_isInvertible.{u + 1} (R := R) N
  let eEvalN : N ⊗ N.dual ≅ unitC :=
    asIso ((ihom.ev N).app unitC)
  let eIN : I ⊗ N ≅ P :=
    α_ P N.dual N ≪≫
      whiskerLeftIso P (β_ N.dual N ≪≫ eEvalN) ≪≫
      ρ_ P
  have hEvalI : IsIso ((ihom.ev I).app (SheafOfModules.unit S)) :=
    SheafOfModules.isIso_evaluation_dual_of_isInvertible.{u + 1} (R := R) I
  let eEvalI : I ⊗ I.dual ≅ unitC :=
    asIso ((ihom.ev I).app unitC)
  let eIdual : I.dual ⊗ I ≅ unitC :=
    β_ I.dual I ≪≫ eEvalI
  let eMono : N ≅ P ⊗ I.dual :=
    (λ_ N).symm ≪≫
      whiskerRightIso eIdual.symm N ≪≫
      α_ I.dual I N ≪≫
      whiskerLeftIso I.dual eIN ≪≫
      β_ I.dual P
  exact ⟨eMono ≪≫
    whiskerLeftIso P
      ((SheafOfModules.dualIso.{u + 1} (R := R) (bridge P N.dual)).symm) ≪≫
    (bridge P (TauCeti.SheafOfModules.tensorProduct R P N.dual).dual).symm⟩

end HodgeAtoms.Stack
