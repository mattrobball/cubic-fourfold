module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Associator

@[expose] public section

open CategoryTheory

universe u v

namespace TauCeti.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The recursively iterated sheaf tensor power, with the unit in degree zero and the
original module sheaf in degree one. -/
@[blueprint "def.ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power"]
noncomputable def nFoldSheafTensorPower (R : Sheaf J CommRingCat.{u})
    (E : SheafOfModules (ringCatSheaf R)) :
    (n : ℕ) → Σ P : SheafOfModules (ringCatSheaf R),
      ∀ U : Cᵒᵖ, (Fin n → E.val.obj U) → P.val.obj U
  | 0 => ⟨_root_.SheafOfModules.unit (ringCatSheaf R), fun U _ => by
      change ↑((PresheafOfModules.unit (ringCatSheaf R).obj).obj U)
      exact (1 : (ringCatSheaf R).obj.obj U)⟩
  | 1 => ⟨E, fun U s => s 0⟩
  | n + 2 => by
      let prev := nFoldSheafTensorPower R E (n + 1)
      let P : PresheafOfModules.{u} (ringCatSheaf R).obj :=
        MonoidalCategory.tensorObj E.val prev.1.val
      refine ⟨tensorProduct R E prev.1, ?_⟩
      intro U s
      letI : CommSemiring ↑((ringCatSheaf R).obj.obj U) :=
        inferInstanceAs (CommSemiring ↑(R.obj.obj U))
      let η := (PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringCatSheaf R).obj)).unit.app P
      let κ := ((PresheafOfModules.restrictScalars
        (𝟙 (ringCatSheaf R).obj)).map
          ((SheafOfModules.forget (ringCatSheaf R)).map
            (tensorProductIso R E prev.1).inv))
      exact (η ≫ κ).app' U
        (TensorProduct.tmul ((ringCatSheaf R).obj.obj U) (s 0)
          (prev.2 U fun i => s i.succ))

end TauCeti.SheafOfModules

end
