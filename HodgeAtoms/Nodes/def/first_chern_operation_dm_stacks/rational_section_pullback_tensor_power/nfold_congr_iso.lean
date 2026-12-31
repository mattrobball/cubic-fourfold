module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
import TauCeti.CategoryTheory.ConcreteCategory.Basic

public section

open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Explicit isomorphism on `k`-fold sheaf tensor powers induced by an isomorphism of module
sheaves, constructed recursively matching `nFoldSheafTensorPower`. -/
noncomputable def nFoldCongrIso
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    {E E' : SheafOfModules.{w} (ringCatSheaf R)} (e : E ≅ E') :
    (k : ℕ) →
      (TauCeti.SheafOfModules.nFoldSheafTensorPower R E k).1 ≅
        (TauCeti.SheafOfModules.nFoldSheafTensorPower R E' k).1
  | 0 => Iso.refl _
  | 1 => e
  | n + 2 =>
      (TauCeti.SheafOfModules.tensorProductCongrLeft R e).trans
        (TauCeti.SheafOfModules.tensorProductCongrRight R (nFoldCongrIso R e (n + 1)))

/-- `nFoldCongrIso` carries pure tensor sections to pure tensor sections. -/
theorem nFoldCongrIso_pureTensor
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    {E E' : SheafOfModules.{w} (ringCatSheaf R)} (e : E ≅ E') (k : ℕ)
    (U : Cᵒᵖ) (tuple : Fin k → E.val.obj U) :
    ((nFoldCongrIso R e k).hom.val.app U).hom
        ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E k).2 U tuple) =
      (TauCeti.SheafOfModules.nFoldSheafTensorPower R E' k).2 U
        (fun i => (e.hom.val.app U).hom (tuple i)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
      rfl
  | one =>
      rfl
  | more n _ ih =>
      simp only [nFoldCongrIso, Iso.trans_hom, TauCeti.SheafOfModules.nFoldSheafTensorPower]
      let prev := TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 1)
      let prev' := TauCeti.SheafOfModules.nFoldSheafTensorPower R E' (n + 1)
      let iPrev := nFoldCongrIso R e (n + 1)
      let : CommSemiring ↑((ringCatSheaf R).obj.obj U) :=
        inferInstanceAs (CommSemiring ↑(R.obj.obj U))
      have hhom :
          (TauCeti.SheafOfModules.tensorProductCongrLeft R (N := prev.1) e).hom ≫
            (TauCeti.SheafOfModules.tensorProductCongrRight R (M := E') iPrev).hom =
          (TauCeti.SheafOfModules.tensorProductIso R E prev.1).hom ≫
            (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
              (e.hom.val ⊗ₘ iPrev.hom.val) ≫
            (TauCeti.SheafOfModules.tensorProductIso R E' prev'.1).inv := by
        rw [TauCeti.SheafOfModules.tensorProductCongrLeft_hom,
          TauCeti.SheafOfModules.tensorProductCongrRight_hom]
        dsimp only [prev, prev', iPrev]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map _),
          ← Functor.map_comp, ← MonoidalCategory.tensorHom_def]
      have hmor :
          (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
            (E.val ⊗ prev.1.val) ≫
          (PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
            ((SheafOfModules.forget (ringCatSheaf R)).map
              ((TauCeti.SheafOfModules.tensorProductIso R E prev.1).inv ≫
                (TauCeti.SheafOfModules.tensorProductCongrLeft R (N := prev.1) e).hom ≫
                (TauCeti.SheafOfModules.tensorProductCongrRight R (M := E') iPrev).hom)) =
          (e.hom.val ⊗ₘ iPrev.hom.val) ≫
            (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
              (E'.val ⊗ prev'.1.val) ≫
            (PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
              ((SheafOfModules.forget (ringCatSheaf R)).map
                (TauCeti.SheafOfModules.tensorProductIso R E' prev'.1).inv) := by
        rw [hhom, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Functor.map_comp,
          Functor.map_comp, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ (PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
          ((SheafOfModules.forget (ringCatSheaf R)).map
            (TauCeti.SheafOfModules.tensorProductIso R E' prev'.1).inv))
          ((PresheafOfModules.sheafificationAdjunction
            (𝟙 (ringCatSheaf R).obj)).unit.naturality (e.hom.val ⊗ₘ iPrev.hom.val)).symm
      have hcompU := ConcreteCategory.congr_hom
        (congrArg (fun f : (E.val ⊗ prev.1.val) ⟶ _ => f.app' U) hmor)
        (TensorProduct.tmul ((ringCatSheaf R).obj.obj U) (tuple 0)
          (prev.2 U fun i => tuple i.succ))
      have htmul :
          ((e.hom.val ⊗ₘ iPrev.hom.val).app' U).hom
            (TensorProduct.tmul ((ringCatSheaf R).obj.obj U) (tuple 0)
              (prev.2 U fun i => tuple i.succ)) =
          TensorProduct.tmul ((ringCatSheaf R).obj.obj U)
            ((e.hom.val.app U).hom (tuple 0))
            ((iPrev.hom.val.app U).hom (prev.2 U fun i => tuple i.succ)) := by
        rw [PresheafOfModulesOfCommRing.tensorHom_app]
        rfl
      change (((TauCeti.SheafOfModules.tensorProductCongrLeft R (N := prev.1) e).hom ≫
          (TauCeti.SheafOfModules.tensorProductCongrRight R (M := E') iPrev).hom).val.app U).hom
            (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
              (E.val ⊗ prev.1.val) ≫
              (PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
                ((SheafOfModules.forget (ringCatSheaf R)).map
                  (TauCeti.SheafOfModules.tensorProductIso R E prev.1).inv)).app' U
              (TensorProduct.tmul ((ringCatSheaf R).obj.obj U) (tuple 0)
                (prev.2 U fun i => tuple i.succ))) = _
      refine hcompU.trans ?_
      change (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          (E'.val ⊗ prev'.1.val) ≫
          (PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
            ((SheafOfModules.forget (ringCatSheaf R)).map
              (TauCeti.SheafOfModules.tensorProductIso R E' prev'.1).inv)).app' U).hom
        (((e.hom.val ⊗ₘ iPrev.hom.val).app' U).hom
          (TensorProduct.tmul ((ringCatSheaf R).obj.obj U) (tuple 0)
            (prev.2 U fun i => tuple i.succ))) = _
      rw [htmul, ih (fun i => tuple i.succ)]

/-- Sectionwise evaluation of `(restrictScalars α).mapIso (i₁ ≪≫ i₂ ≪≫ i₃)`. -/
theorem restrictScalars_mapIso_comp3_hom_apply
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    {R₁ R₂ : Sheaf J RingCat.{w}} (α : R₁ ⟶ R₂)
    {A B D E : SheafOfModules.{w} R₂}
    (i₁ : A ≅ B) (i₂ : B ≅ D) (i₃ : D ≅ E)
    (U : Cᵒᵖ) (x : A.val.obj U) :
    (((SheafOfModules.restrictScalars.{w} α).mapIso (i₁ ≪≫ i₂ ≪≫ i₃)).hom.val.app U).hom x =
      (i₃.hom.val.app U).hom ((i₂.hom.val.app U).hom ((i₁.hom.val.app U).hom x)) := rfl

/-- Sectionwise evaluation of `g₀ ≫ g₁ ≫ g₂ ≫ underS.map (m₁ ≫ m₂)`. -/
theorem sheaf_comp4_under_apply
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (S : Sheaf J CommRingCat.{w})
    {T₀ T₁ : Sheaf J (Type w)} {A B D E : SheafOfModules.{w} (ringCatSheaf S)}
    (g₀ : T₀ ⟶ T₁)
    (g₁ : T₁ ⟶ (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj A)
    (g₂ : (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj A ⟶
      (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj B)
    (m₁ : B ⟶ D) (m₂ : D ⟶ E)
    (U : Cᵒᵖ) (z : T₀.obj.obj U) :
    ((g₀ ≫ g₁ ≫ g₂ ≫ (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).map (m₁ ≫ m₂)).hom.app U) z =
    (m₂.val.app U).hom ((m₁.val.app U).hom (g₂.hom.app U (g₁.hom.app U (g₀.hom.app U z)))) := rfl

end HodgeAtoms.Stack
