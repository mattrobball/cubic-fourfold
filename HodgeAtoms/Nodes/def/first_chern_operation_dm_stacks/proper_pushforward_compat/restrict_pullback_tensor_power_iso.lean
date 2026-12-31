module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.module_pullback_nfold_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.nfold_congr_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.module_pullback_square_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.restrictLineBundleToSubstack
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a 2-commutative square `f ≫ iV ≅ iW ≫ p` of Deligne–Mumford stacks, a module sheaf `L`
on `Y`, and any `N : ℕ`, pulling back `(iV^* L)^{⊗N}` along `f` is isomorphic to
`(iW^* (p^* L))^{⊗N}` as a sheaf of modules on the structure sheaf of `W`. -/
@[blueprint "first_chern_restrict_pullback_tensor_power_iso"]
theorem restrictLineBundleToSubstack_pullback_tensorPower_iso
    {X Y W V : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hW : IsDeligneMumford W) (hV : IsDeligneMumford V)
    (p : StackInGroupoids.Hom X Y)
    (iW : StackInGroupoids.Hom W X)
    (iV : StackInGroupoids.Hom V Y)
    (f : StackInGroupoids.Hom W V)
    (hcomm : Nonempty ((show W.toSchPseudofunctor ⟶ V.toSchPseudofunctor from f) ≫
        (show V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from iV) ≅
      (show W.toSchPseudofunctor ⟶ X.toSchPseudofunctor from iW) ≫
        (show X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from p)))
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (N : ℕ) :
    let LV := restrictLineBundleToSubstack iV hY hV L
    let LN_V := (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison V).inv).obj
      (TauCeti.SheafOfModules.nFoldSheafTensorPower
        (structureSheafCommRing V.toSchPseudofunctor) LV N).1
    let pL := rationalSectionPullbackTarget p hX hY L
    let LW := restrictLineBundleToSubstack iW hX hW pL
    let LN_W := (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison W).inv).obj
      (TauCeti.SheafOfModules.nFoldSheafTensorPower
        (structureSheafCommRing W.toSchPseudofunctor) LW N).1
    Nonempty (rationalSectionPullbackTarget f hW hV LN_V ≅ LN_W) := by
  obtain ⟨α⟩ := hcomm
  obtain ⟨hsq⟩ := modulePullback_square_iso hX hY hW hV p iW iV f α
  obtain ⟨cancelV, _⟩ := sheafOfModules_restrictScalars_cancel_iso
    (structureSheafComparison V)
    ((TauCeti.SheafOfModules.nFoldSheafTensorPower
      (structureSheafCommRing V.toSchPseudofunctor)
      ((CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing V.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism iV hY hV)).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj L)) N).1)
  obtain ⟨cancelX, _⟩ := sheafOfModules_restrictScalars_cancel_iso
    (structureSheafComparison X)
    ((CategoryTheory.Sheaf.modulePullback
      (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hY hX)).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj L))
  obtain ⟨monoidalF⟩ := modulePullback_nFoldSheafTensorPower_iso
    (structureSheafCommRing V.toSchPseudofunctor)
    (structureSheafCommRing W.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism f hV hW)
    ((CategoryTheory.Sheaf.modulePullback
      (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing V.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism iV hY hV)).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj L)) N
  obtain ⟨congr1⟩ := nFoldSheafTensorPower_congr
    (structureSheafCommRing W.toSchPseudofunctor) _ _
    (hsq.app ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj L)) N
  obtain ⟨congr2⟩ := nFoldSheafTensorPower_congr
    (structureSheafCommRing W.toSchPseudofunctor) _ _
    ((CategoryTheory.Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing W.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism iW hX hW)).mapIso cancelX) N
  refine ⟨?_⟩
  show (SheafOfModules.restrictScalars (structureSheafComparison W).inv).obj
      ((CategoryTheory.Sheaf.modulePullback
        (structureSheafCommRing V.toSchPseudofunctor)
        (structureSheafCommRing W.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism f hV hW)).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison V).hom).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison V).inv).obj
            ((TauCeti.SheafOfModules.nFoldSheafTensorPower
              (structureSheafCommRing V.toSchPseudofunctor)
              (restrictLineBundleToSubstack iV hY hV L) N).1)))) ≅
    (SheafOfModules.restrictScalars (structureSheafComparison W).inv).obj
      ((TauCeti.SheafOfModules.nFoldSheafTensorPower
        (structureSheafCommRing W.toSchPseudofunctor)
        (restrictLineBundleToSubstack iW hX hW (rationalSectionPullbackTarget p hX hY L)) N).1)
  unfold restrictLineBundleToSubstack HodgeAtoms.dmModulePullback rationalSectionPullbackTarget
  exact (SheafOfModules.restrictScalars (structureSheafComparison W).inv).mapIso
    (((CategoryTheory.Sheaf.modulePullback
      (structureSheafCommRing V.toSchPseudofunctor)
      (structureSheafCommRing W.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism f hV hW)).mapIso cancelV).trans
      (monoidalF.trans (congr1.trans congr2.symm)))

end HodgeAtoms.Stack
