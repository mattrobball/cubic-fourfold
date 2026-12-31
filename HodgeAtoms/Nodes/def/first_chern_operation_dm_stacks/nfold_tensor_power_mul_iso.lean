module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_n_fold_tensor_power
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor

import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.nfold_congr_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The transported `k`-fold tensor power of the transported `N`-fold tensor power of an
invertible sheaf `E` is isomorphic to the transported `N * k`-fold tensor power of `E`. -/
@[blueprint "nfold_tensor_power_mul_iso"]
theorem nFoldSheafTensorPower_mul_iso_restrict
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (E : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor)))
    (hEInv : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing W.W.toStack.toSchPseudofunctor)) E)
    (N k M : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) (hM : M = N * k) :
    let LN_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor) E N).1
    let LN : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj LN_pow
    let LM_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor) E M).1
    let LM : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj LM_pow
    Nonempty
      (((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison W.W.toStack).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison W.W.toStack).hom).obj LN) k).1) ≅ LM) := by
  subst M
  intro LN_pow LN LM_pow LM
  let R := structureSheafCommRing W.W.toStack.toSchPseudofunctor
  let e := structureSheafComparison W.W.toStack
  let cancel : (SheafOfModules.restrictScalars.{u + 1} e.hom).obj LN ≅ LN_pow :=
    Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId e.hom e.inv e.hom_inv_id LN_pow
  obtain ⟨iN⟩ := nonempty_nFoldSheafTensorPower_iso_tensorPow R E N
  obtain ⟨i⟩ := nFoldSheafTensorPower_congr R _ _ (cancel ≪≫ iN) k
  obtain ⟨ik⟩ := nonempty_nFoldSheafTensorPower_iso_tensorPow R (TauCeti.tensorPow E N) k
  obtain ⟨iM⟩ := nonempty_nFoldSheafTensorPower_iso_tensorPow R E (N * k)
  exact ⟨(SheafOfModules.restrictScalars.{u + 1} e.inv).mapIso
    (i ≪≫ ik ≪≫ TauCeti.tensorPowMulIso E N k ≪≫ iM.symm)⟩

end HodgeAtoms.Stack
