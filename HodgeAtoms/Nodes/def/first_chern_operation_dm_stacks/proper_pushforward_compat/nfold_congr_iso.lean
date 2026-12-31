module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v

/-- Congruence of iterated sheaf tensor powers: isomorphic module sheaves have isomorphic
`N`-fold tensor powers. -/
@[blueprint "nfold_congr_iso"]
theorem nFoldSheafTensorPower_congr
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (E E' : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))
    (e : E ≅ E') (N : ℕ) :
    Nonempty ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E N).1 ≅
      (TauCeti.SheafOfModules.nFoldSheafTensorPower R E' N).1) := by
  induction N with
  | zero =>
      exact ⟨Iso.refl _⟩
  | succ N ih =>
      cases N with
      | zero =>
          exact ⟨e⟩
      | succ n =>
          rcases ih with ⟨i⟩
          exact ⟨(TauCeti.SheafOfModules.tensorProductCongrLeft R e).trans
            (TauCeti.SheafOfModules.tensorProductCongrRight R i)⟩

end HodgeAtoms.Stack
