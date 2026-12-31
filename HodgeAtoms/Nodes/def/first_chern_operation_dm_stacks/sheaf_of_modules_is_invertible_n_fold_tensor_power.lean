module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v

/-- Every positive tensor power (`n ≥ 1`) of an invertible sheaf of modules on a ringed site
with the stated sheafification and local-bijectivity hypotheses is invertible. The powers and
their local pure-tensor maps are those defined for ringed sites by `nFoldSheafTensorPower`. -/
@[blueprint "sheaf_of_modules_is_invertible_n_fold_tensor_power"]
theorem isInvertible_nFoldSheafTensorPower
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ Y : C, (J.over Y).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
    [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (E : SheafOfModules.{u} (ringCatSheaf R))
    [hE : TauCeti.SheafOfModules.IsInvertible E]
    (n : ℕ) (hn : 1 ≤ n) :
    TauCeti.SheafOfModules.IsInvertible
      (TauCeti.SheafOfModules.nFoldSheafTensorPower R E n).1 := by
  induction n with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => exact hE
      | succ m =>
          have := ih (by omega)
          exact TauCeti.SheafOfModules.IsInvertible.tensorProduct

end HodgeAtoms.Stack
