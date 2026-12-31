module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_hom_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.api.R_map_app
import StacksFrontier.CategoryTheory.Sites.AbelianSectionsTransport
import TauCeti.CategoryTheory.Sites.GlobalSections
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Evaluation at a cartesian section pair gives a natural isomorphism of
abelian sections: sections of the module direct image at `V` are sections
of the module at `U`. -/
@[blueprint "stack_proper_direct_image_sections_iso"]
theorem stackProperDirectImageSectionsIso {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (hcart : ∀ W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      Function.Bijective
        (fun a : W ⟶ U => (sectionPairPresheaf f V hX hY).map a.op s)) :
    Nonempty (
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY) ⋙
        (SheafOfModules.toSheaf _ ⋙
          (sheafSections _ AddCommGrpCat.{u + 1}).obj (op V))) ≅
      (SheafOfModules.toSheaf _ ⋙
        (sheafSections _ AddCommGrpCat.{u + 1}).obj (op U))) := by
  classical
  have hmap : ∀ {M N : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Y.toSchPseudofunctor))} (c : M ⟶ N)
      (t : ((Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism f hX hY)).obj M).val.obj (op V)),
      (show (sectionPairFunctor f hX hY).obj V ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj N from
        (((Sheaf.moduleDirectImage
          (inducedEtaleRingedToposMorphism f hX hY)).map c).val.app
            (op V)).hom t) =
        (show (sectionPairFunctor f hX hY).obj V ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj M from t) ≫
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).map c := by
    intro M N c t
    refine (Sheaf.moduleDirectImage_map_app
      (inducedEtaleRingedToposMorphism f hX hY) c (op V) t).trans ?_
    delta inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism f_u
    dsimp only
    exact rfl
  let η : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY) ⋙
        (SheafOfModules.toSheaf _ ⋙
          (sheafSections _ AddCommGrpCat.{u + 1}).obj (op V))) ⋙
        forget AddCommGrpCat.{u + 1} ⟶
      (SheafOfModules.toSheaf _ ⋙
        (sheafSections _ AddCommGrpCat.{u + 1}).obj (op U)) ⋙
        forget AddCommGrpCat.{u + 1} :=
    { app := fun M => TypeCat.ofHom
        (fun (t : ((Sheaf.moduleDirectImage
            (inducedEtaleRingedToposMorphism f hX hY) ⋙
            (SheafOfModules.toSheaf _ ⋙
              (sheafSections _ AddCommGrpCat.{u + 1}).obj (op V))) ⋙
          forget AddCommGrpCat.{u + 1}).obj M) =>
          (show (sectionPairFunctor f hX hY).obj V ⟶
            (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj M from t).hom.app (op U) s)
      naturality := by
        intro M N c
        ext t
        have h := congrArg (fun α : (sectionPairFunctor f hX hY).obj V ⟶
            (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj N =>
          α.hom.app (op U) s) (hmap c t)
        exact h }
  have hbij : ∀ M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing Y.toSchPseudofunctor)),
      Function.Bijective (η.app M) := by
    intro M
    obtain ⟨e, he⟩ := sectionPair_cartesian_homEquiv f hX hY V U s hcart
      ((SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj M)
    have hfun : ⇑(η.app M) = ⇑e := by
      funext t
      exact (he (show (sectionPairFunctor f hX hY).obj V ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj M from t)).symm
    rw [hfun]
    exact e.bijective
  haveI : ∀ M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing Y.toSchPseudofunctor)), IsIso (η.app M) :=
    fun M => (CategoryTheory.isIso_iff_bijective _).mpr (hbij M)
  haveI : IsIso η := NatIso.isIso_of_isIso_app η
  haveI : (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism f hX hY)).Additive := Child1 _
  exact ⟨Stacks.CategoryTheory.liftNatIsoAb (asIso η)⟩

end HodgeAtoms.Stack
