module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Equivalence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Tensoring a short exact sequence of étale restrictions by a line bundle, and transporting
along isomorphisms to twisted realizations, gives a short exact sequence. -/
@[blueprint "qchern3_part3_f_twist_exact"]
theorem twistTopChernExact
    {K : Type u} [Field K]
    (P : StackOver (Spec (CommRingCat.of K)))
    {A M Q A' M' Q' : StackFiniteLocallyFreeModule P.X}
    (f : stackFiniteLocallyFree_toEtale A ⟶ stackFiniteLocallyFree_toEtale M)
    (g : stackFiniteLocallyFree_toEtale M ⟶ stackFiniteLocallyFree_toEtale Q)
    (w : f ≫ g = 0)
    (hseq : (ShortComplex.mk f g w).ShortExact)
    (L' : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) L']
    (α : stackFiniteLocallyFree_toEtale A' ≅
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).inv).obj
        (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing P.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison P.X).hom).obj (stackFiniteLocallyFree_toEtale A))
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison P.X).hom).obj L')))
    (β : stackFiniteLocallyFree_toEtale M' ≅
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).inv).obj
        (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing P.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison P.X).hom).obj (stackFiniteLocallyFree_toEtale M))
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison P.X).hom).obj L')))
    (γ : stackFiniteLocallyFree_toEtale Q' ≅
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison P.X).inv).obj
        (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing P.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison P.X).hom).obj (stackFiniteLocallyFree_toEtale Q))
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison P.X).hom).obj L'))) :
    ∃ (f' : stackFiniteLocallyFree_toEtale A' ⟶ stackFiniteLocallyFree_toEtale M')
      (g' : stackFiniteLocallyFree_toEtale M' ⟶ stackFiniteLocallyFree_toEtale Q')
      (w' : f' ≫ g' = 0), (ShortComplex.mk f' g' w').ShortExact := by
  let R := structureSheafCommRing P.X.toSchPseudofunctor
  let eComp := structureSheafComparison P.X
  let toComm := SheafOfModules.restrictScalars.{u + 1} eComp.hom
  let fromComm := SheafOfModules.restrictScalars.{u + 1} eComp.inv
  let _ : Limits.HasPullbacks (AlgebraicSpaceEtaleObject P.X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks P.X.toSchPseudofunctor
  let _ : MonoidalCategory (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R)) :=
    TauCeti.SheafOfModules.monoidalCategory R
  let _ : SymmetricCategory (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R)) :=
    TauCeti.SheafOfModules.symmetricCategory R
  let _ : MonoidalClosed (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R)) :=
    TauCeti.SheafOfModules.monoidalClosed R
  let LR : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R) := toComm.obj L'
  have hLR : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1} LR :=
    isInvertible_restrictScalars_of_isIso eComp.hom L'
  have hev : IsIso ((ihom.ev LR).app (SheafOfModules.unit _)) :=
    SheafOfModules.isIso_evaluation_dual_of_isInvertible LR
  let evIso : MonoidalCategory.tensorObj LR LR.dual ≅ MonoidalCategory.tensorUnit _ :=
    asIso ((ihom.ev LR).app (SheafOfModules.unit _))
  let evIso' : MonoidalCategory.tensorObj LR.dual LR ≅ MonoidalCategory.tensorUnit _ :=
    BraidedCategory.braiding LR.dual LR ≪≫ evIso
  let T : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R) ⥤
      SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R) :=
    MonoidalCategory.tensorRight LR
  let Tinv : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R) ⥤
      SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R) :=
    MonoidalCategory.tensorRight LR.dual
  have hEquivT : T.IsEquivalence :=
    (CategoryTheory.Equivalence.mk T Tinv
      (NatIso.ofComponents
        (fun X => (MonoidalCategory.rightUnitor X).symm ≪≫
          MonoidalCategory.whiskerLeftIso X evIso.symm ≪≫
          (MonoidalCategory.associator X LR LR.dual).symm)
        (by
          intro X Y h
          change h ≫ (MonoidalCategory.rightUnitor Y).inv ≫
              MonoidalCategory.whiskerLeft Y evIso.inv ≫
              (MonoidalCategory.associator Y LR LR.dual).inv =
            (MonoidalCategory.rightUnitor X).inv ≫
              MonoidalCategory.whiskerLeft X evIso.inv ≫
              (MonoidalCategory.associator X LR LR.dual).inv ≫
              MonoidalCategory.whiskerRight (MonoidalCategory.whiskerRight h LR) LR.dual
          rw [MonoidalCategory.rightUnitor_inv_naturality_assoc,
            ← MonoidalCategory.whisker_exchange_assoc,
            MonoidalCategory.associator_inv_naturality_left]))
      (NatIso.ofComponents
        (fun X => MonoidalCategory.associator X LR.dual LR ≪≫
          MonoidalCategory.whiskerLeftIso X evIso' ≪≫
          MonoidalCategory.rightUnitor X)
        (by
          intro X Y h
          change MonoidalCategory.whiskerRight (MonoidalCategory.whiskerRight h LR.dual) LR ≫
              (MonoidalCategory.associator Y LR.dual LR).hom ≫
              MonoidalCategory.whiskerLeft Y evIso'.hom ≫
              (MonoidalCategory.rightUnitor Y).hom =
            (MonoidalCategory.associator X LR.dual LR).hom ≫
              MonoidalCategory.whiskerLeft X evIso'.hom ≫
              (MonoidalCategory.rightUnitor X).hom ≫ h
          rw [MonoidalCategory.associator_naturality_left_assoc,
            ← MonoidalCategory.whisker_exchange_assoc,
            MonoidalCategory.rightUnitor_naturality]))).isEquivalence_functor
  have eToComm : toComm.IsEquivalence :=
    (Stacks.SheafOfModules.RestrictScalars.equivalence.{u + 1, u + 1, u + 1, u + 1}
      eComp.hom).isEquivalence_functor
  have eFromComm : fromComm.IsEquivalence :=
    (Stacks.SheafOfModules.RestrictScalars.equivalence.{u + 1, u + 1, u + 1, u + 1}
      eComp.inv).isEquivalence_functor
  let F : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor) ⥤
      SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor) :=
    toComm ⋙ T ⋙ fromComm
  have : F.IsEquivalence := inferInstance
  let S : ShortComplex (SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor)) :=
    ShortComplex.mk f g w
  have hSF : (S.map F).ShortExact := hseq.map_of_exact F
  let tIso (N : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor)) :
      fromComm.obj (TauCeti.SheafOfModules.tensorProduct R (toComm.obj N) LR) ≅ F.obj N :=
    fromComm.mapIso
      (TauCeti.SheafOfModules.tensorProductIso R (toComm.obj N) LR ≪≫
        (SheafOfModules.tensorUnderlyingIso (toComm.obj N) LR).symm)
  let α' : stackFiniteLocallyFree_toEtale A' ≅ F.obj (stackFiniteLocallyFree_toEtale A) :=
    α ≪≫ tIso (stackFiniteLocallyFree_toEtale A)
  let β' : stackFiniteLocallyFree_toEtale M' ≅ F.obj (stackFiniteLocallyFree_toEtale M) :=
    β ≪≫ tIso (stackFiniteLocallyFree_toEtale M)
  let γ' : stackFiniteLocallyFree_toEtale Q' ≅ F.obj (stackFiniteLocallyFree_toEtale Q) :=
    γ ≪≫ tIso (stackFiniteLocallyFree_toEtale Q)
  let f' : stackFiniteLocallyFree_toEtale A' ⟶ stackFiniteLocallyFree_toEtale M' :=
    α'.hom ≫ F.map f ≫ β'.inv
  let g' : stackFiniteLocallyFree_toEtale M' ⟶ stackFiniteLocallyFree_toEtale Q' :=
    β'.hom ≫ F.map g ≫ γ'.inv
  have w' : f' ≫ g' = 0 := by
    simp [f', g', Category.assoc]
    rw [← Category.assoc, ← F.map_comp, w, F.map_zero]
    simp
  refine ⟨f', g', w', ?_⟩
  have isoS : S.map F ≅ ShortComplex.mk f' g' w' :=
    ShortComplex.isoMk α'.symm β'.symm γ'.symm
      (by simp [f']; rfl)
      (by simp [g']; rfl)
  exact ShortComplex.shortExact_of_iso isoS hSF

end HodgeAtoms.Stack
