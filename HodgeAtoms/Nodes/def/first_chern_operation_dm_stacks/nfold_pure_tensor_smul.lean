module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v

/-- Scaling every entry of a tuple of sections by the same scalar `c` scales its pure
tensor in the `n`-fold sheaf tensor power by `c ^ n`. -/
@[blueprint "nfold_pure_tensor_smul"]
theorem nFoldSheafTensorPower_pureTensor_smul
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (E : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) (n : ℕ)
    {U : Cᵒᵖ} (c : ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U))
    (tuple : Fin n → E.val.obj U) :
    (TauCeti.SheafOfModules.nFoldSheafTensorPower R E n).2 U (fun i => c • tuple i) =
      c ^ n • (TauCeti.SheafOfModules.nFoldSheafTensorPower R E n).2 U tuple := by
  induction n using Nat.twoStepInduction with
  | zero =>
      have hconst : ∀ s : Fin 0 → E.val.obj U,
          (TauCeti.SheafOfModules.nFoldSheafTensorPower R E 0).2 U s =
            (TauCeti.SheafOfModules.nFoldSheafTensorPower R E 0).2 U tuple := fun s => rfl
      rw [hconst, pow_zero]
      exact (one_smul _ _).symm
  | one =>
      simp only [TauCeti.SheafOfModules.nFoldSheafTensorPower, pow_one]
      rfl
  | more n ih_n ih_succ =>
      simp only [TauCeti.SheafOfModules.nFoldSheafTensorPower]
      rw [ih_succ (fun i => tuple i.succ)]
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
      rw [← pow_succ]
      exact map_smul _ _ _

end HodgeAtoms.Stack
