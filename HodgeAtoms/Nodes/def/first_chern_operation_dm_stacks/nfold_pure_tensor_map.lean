module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v

/-- Naturality of the pure-tensor section map of an iterated sheaf tensor power:
restricting a pure tensor along a morphism is the pure tensor of the restricted
sections. -/
@[blueprint "nfold_pure_tensor_map"]
theorem nFoldSheafTensorPower_pureTensor_map
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (E : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) (n : ℕ)
    {U V : Cᵒᵖ} (f : U ⟶ V) (tuple : Fin n → E.val.obj U) :
    ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E n).1.val.map f).hom
        ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E n).2 U tuple) =
      (TauCeti.SheafOfModules.nFoldSheafTensorPower R E n).2 V
        (fun i => (E.val.map f).hom (tuple i)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
      simp only [TauCeti.SheafOfModules.nFoldSheafTensorPower]
      exact map_one ((TauCeti.SheafOfModules.ringCatSheaf R).obj.map f).hom
  | one =>
      rfl
  | more n ih_n ih_succ =>
      simp only [TauCeti.SheafOfModules.nFoldSheafTensorPower]
      rw [← ih_succ (fun i => tuple i.succ)]
      exact (PresheafOfModules.naturality_apply _ f _).symm

end HodgeAtoms.Stack
