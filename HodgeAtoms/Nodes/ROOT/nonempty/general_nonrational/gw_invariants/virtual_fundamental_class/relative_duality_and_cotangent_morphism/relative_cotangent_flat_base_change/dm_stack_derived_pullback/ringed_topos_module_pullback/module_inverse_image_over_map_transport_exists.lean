module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Abelian
import StacksFrontier.CategoryTheory.Sites.SheafComposeColimits
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import StacksFrontier.CategoryTheory.Sites.Modules.InverseImage.AbelianSheaf
import StacksFrontier.CategoryTheory.Sites.Localization.SheavesOverRepresentable
import StacksFrontier.CategoryTheory.Sites.Glueing.LowerShriek
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import Mathlib.CategoryTheory.WithTerminal.FinCategory
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import TauCeti.CategoryTheory.Sites.EpiMono
import StacksFrontier.CategoryTheory.Sites.Localization.ToposComparison
import StacksFrontier.CategoryTheory.Sites.SliceTopos.RelocalizationSheafTopoi
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.derived_picard_scalar_extension.addCommGrp_forget_preservesSheafification
import HodgeAtoms.Nodes.def.sheaf_tensor_yoneda
import TauCeti.CategoryTheory.Sites.Limits
import Oka.Algebra.Category.ModuleCat.Sheaf.Colimits
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EpiLocallySurjective

public section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms (sheafTensorYonedaIso sheafTensorYonedaIso_hom_unit sheafTensorYonedaIso_snd
  liftTensorYoneda liftTensorYoneda_apply ext_tensor_yoneda)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ X, HasWeakSheafify (K.over X) AddCommGrpCat.{w}]
  [∀ X, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

private noncomputable def overTransportPresheafMap {R : Sheaf J CommRingCat.{w}} {X : C}
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M₁).obj ⊗ yoneda.obj X ⟶
    ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M₂).obj :=
  { app := fun U => ↾(fun x => (α.val.app (op (Over.mk x.2))) x.1 :
        M₁.val.obj U × (U.unop ⟶ X) → M₂.val.obj U)
    naturality := fun {U₁ U₂} g => by
      ext ⟨x, h⟩
      exact PresheafOfModules.naturality_apply α.val
        (Over.homMk g.unop rfl : Over.mk (g.unop ≫ h) ⟶ Over.mk h).op x }

private noncomputable def overTransportSheafMap {R : Sheaf J CommRingCat.{w}} {X : C}
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M₁) ⊗
      (presheafToSheaf J (Type w)).obj (yoneda.obj X) ⟶
    ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M₂) :=
  liftTensorYoneda X (overTransportPresheafMap α)

private noncomputable def overTransportSheafMapL (f : GeometricMorphism J K)
    {R : Sheaf J CommRingCat.{w}} {X : C}
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).obj M₁) ⊗
      f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ⟶
    f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).obj M₂) := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  exact Functor.LaxMonoidal.μ f.L _ _ ≫ f.L.map (overTransportSheafMap α)

private lemma overTransportSheafMap_add {R : Sheaf J CommRingCat.{w}} {X : C}
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    ((moduleSheafAdditiveObject R M₁).add ▷
        (presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ overTransportSheafMap α =
      CartesianMonoidalCategory.lift
        ((CartesianMonoidalCategory.fst _ _ ▷ _) ≫ overTransportSheafMap α)
        ((CartesianMonoidalCategory.snd _ _ ▷ _) ≫ overTransportSheafMap α) ≫
        (moduleSheafAdditiveObject R M₂).add := by
  apply ext_tensor_yoneda (J := J) X
  intro U ⟨x₁, x₂⟩ h
  let x₁' : M₁.val.obj U := x₁
  let x₂' : M₁.val.obj U := x₂
  have h0 := liftTensorYoneda_apply (J := J) X (overTransportPresheafMap α)
    U (x₁' + x₂') h
  have h1 := liftTensorYoneda_apply (J := J) X (overTransportPresheafMap α)
    U x₁' h
  have h2 := liftTensorYoneda_apply (J := J) X (overTransportPresheafMap α)
    U x₂' h
  change (overTransportSheafMap α).hom.app U (x₁' + x₂',
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U h) =
    (show M₂.val.obj U from (overTransportSheafMap α).hom.app U (x₁',
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U h)) +
    (show M₂.val.obj U from (overTransportSheafMap α).hom.app U (x₂',
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U h))
  unfold overTransportSheafMap at h0 h1 h2 ⊢
  rw [h0, h1, h2]
  exact (α.val.app (op (Over.mk h))).hom.map_add x₁' x₂'

private lemma overTransportSheafMap_smul {R : Sheaf J CommRingCat.{w}} {X : C}
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    (moduleSheafScalarAction R M₁ ▷
        (presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ overTransportSheafMap α =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst
            (((sheafCompose J (forget CommRingCat.{w})).obj R) ⊗
              ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
                sheafCompose J (forget AddCommGrpCat.{w})).obj M₁))
            ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫
          CartesianMonoidalCategory.fst ((sheafCompose J (forget CommRingCat.{w})).obj R)
            ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
              sheafCompose J (forget AddCommGrpCat.{w})).obj M₁))
        ((CartesianMonoidalCategory.snd ((sheafCompose J (forget CommRingCat.{w})).obj R)
            ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
              sheafCompose J (forget AddCommGrpCat.{w})).obj M₁) ▷
            (presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ overTransportSheafMap α) ≫
        moduleSheafScalarAction R M₂ := by
  apply ext_tensor_yoneda (J := J) X
  intro U ⟨r, x⟩ h
  let r' : (ringCatSheaf R).obj.obj U := r
  let x' : M₁.val.obj U := x
  have h0 := liftTensorYoneda_apply (J := J) X (overTransportPresheafMap α)
    U (r' • x') h
  have h1 := liftTensorYoneda_apply (J := J) X (overTransportPresheafMap α)
    U x' h
  change (overTransportSheafMap α).hom.app U (r' • x',
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U h) =
    r' • (show M₂.val.obj U from (overTransportSheafMap α).hom.app U (x',
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U h))
  unfold overTransportSheafMap at h0 h1 ⊢
  rw [h0, h1]
  exact (α.val.app (op (Over.mk h))).hom.map_smul r' x'

private lemma overTransportSheafMapL_add (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C}
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    ((moduleInverseImageOperations f R M₁).1 ▷
        f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
        overTransportSheafMapL f α =
      CartesianMonoidalCategory.lift
        ((CartesianMonoidalCategory.fst _ _ ▷ _) ≫ overTransportSheafMapL f α)
        ((CartesianMonoidalCategory.snd _ _ ▷ _) ≫ overTransportSheafMapL f α) ≫
        (moduleInverseImageOperations f R M₂).1 := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let X₁ := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₁
  let X₂ := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₂
  let H := (presheafToSheaf J (Type w)).obj (yoneda.obj X)
  let φ := overTransportSheafMap α
  let : AddGrpObj X₁ := moduleSheafAdditiveObject R M₁
  let : AddGrpObj X₂ := moduleSheafAdditiveObject R M₂
  have hAdd : ((AddMonObj.add (X := X₁) ▷ H) ≫ φ) =
      CartesianMonoidalCategory.lift ((CartesianMonoidalCategory.fst X₁ X₁ ▷ H) ≫ φ)
        ((CartesianMonoidalCategory.snd X₁ X₁ ▷ H) ≫ φ) ≫ (AddMonObj.add (X := X₂)) :=
    overTransportSheafMap_add α
  have hL : ((Functor.LaxMonoidal.μ f.L X₁ X₁ ≫ f.L.map (AddMonObj.add (X := X₁))) ▷ f.L.obj H) ≫
        Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ =
      (Functor.LaxMonoidal.μ f.L X₁ X₁ ▷ f.L.obj H) ≫ Functor.LaxMonoidal.μ f.L (X₁ ⊗ X₁) H ≫
        f.L.map ((AddMonObj.add (X := X₁) ▷ H) ≫ φ) := by
    erw [MonoidalCategory.comp_whiskerRight, Category.assoc,
      Functor.LaxMonoidal.μ_natural_left_assoc, ← f.L.map_comp]
    rfl
  have hR : CartesianMonoidalCategory.lift
        ((CartesianMonoidalCategory.fst (f.L.obj X₁) (f.L.obj X₁) ▷ f.L.obj H) ≫
          (Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ))
        ((CartesianMonoidalCategory.snd (f.L.obj X₁) (f.L.obj X₁) ▷ f.L.obj H) ≫
          (Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ)) ≫
        Functor.LaxMonoidal.μ f.L X₂ X₂ =
      (Functor.LaxMonoidal.μ f.L X₁ X₁ ▷ f.L.obj H) ≫ Functor.LaxMonoidal.μ f.L (X₁ ⊗ X₁) H ≫
        f.L.map (CartesianMonoidalCategory.lift ((CartesianMonoidalCategory.fst X₁ X₁ ▷ H) ≫ φ)
          ((CartesianMonoidalCategory.snd X₁ X₁ ▷ H) ≫ φ)) := by
    apply (cancel_mono (Functor.OplaxMonoidal.δ f.L X₂ X₂)).mp
    rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc]
      have hδ : Functor.OplaxMonoidal.δ f.L X₂ X₂ ≫
          CartesianMonoidalCategory.fst (f.L.obj X₂) (f.L.obj X₂) =
          f.L.map (CartesianMonoidalCategory.fst X₂ X₂) := by simp
      rw [hδ, ← f.L.map_comp, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
        f.L.map_comp]
      erw [← Functor.LaxMonoidal.μ_natural_left_assoc,
        ← MonoidalCategory.comp_whiskerRight_assoc]
      have hμ : Functor.LaxMonoidal.μ f.L X₁ X₁ ≫ f.L.map (CartesianMonoidalCategory.fst X₁ X₁) =
          CartesianMonoidalCategory.fst (f.L.obj X₁) (f.L.obj X₁) := by simp
      erw [hμ]; rfl
    · rw [Category.assoc, Category.assoc, Category.assoc]
      have hδ : Functor.OplaxMonoidal.δ f.L X₂ X₂ ≫
          CartesianMonoidalCategory.snd (f.L.obj X₂) (f.L.obj X₂) =
          f.L.map (CartesianMonoidalCategory.snd X₂ X₂) := by simp
      rw [hδ, ← f.L.map_comp, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
        f.L.map_comp]
      erw [← Functor.LaxMonoidal.μ_natural_left_assoc,
        ← MonoidalCategory.comp_whiskerRight_assoc]
      have hμ : Functor.LaxMonoidal.μ f.L X₁ X₁ ≫ f.L.map (CartesianMonoidalCategory.snd X₁ X₁) =
          CartesianMonoidalCategory.snd (f.L.obj X₁) (f.L.obj X₁) := by simp
      erw [hμ]; rfl
  change ((Functor.LaxMonoidal.μ f.L X₁ X₁ ≫ f.L.map (AddMonObj.add (X := X₁))) ▷ f.L.obj H) ≫
        (Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ) =
      CartesianMonoidalCategory.lift
        ((CartesianMonoidalCategory.fst (f.L.obj X₁) (f.L.obj X₁) ▷ f.L.obj H) ≫
          (Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ))
        ((CartesianMonoidalCategory.snd (f.L.obj X₁) (f.L.obj X₁) ▷ f.L.obj H) ≫
          (Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ)) ≫
        (Functor.LaxMonoidal.μ f.L X₂ X₂ ≫ f.L.map (AddMonObj.add (X := X₂)))
  rw [hL, hAdd, f.L.map_comp, ← Category.assoc, ← Category.assoc,
    Category.assoc _ (Functor.LaxMonoidal.μ f.L (X₁ ⊗ X₁) H), ← hR, Category.assoc]

private lemma overTransportSheafMapL_smul (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C}
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    ((moduleInverseImageOperations f R M₁).2.2.2 ▷
        f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
        overTransportSheafMapL f α =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _)
        ((CartesianMonoidalCategory.snd _ _ ▷ _) ≫ overTransportSheafMapL f α) ≫
        (moduleInverseImageOperations f R M₂).2.2.2 := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let X₁ := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₁
  let X₂ := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₂
  let H := (presheafToSheaf J (Type w)).obj (yoneda.obj X)
  let φ := overTransportSheafMap α
  let TR := (sheafCompose J (forget CommRingCat.{w})).obj R
  let SR := (sheafCompose K (forget CommRingCat.{w})).obj ((ringedInverseImage f).obj R)
  let eR : f.L.obj TR ≅ SR :=
    (RingedToposMorphism.underlyingInverseImageIdentification f).app R
  have hSmul : (moduleSheafScalarAction R M₁ ▷ H) ≫ φ =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (TR ⊗ X₁) H ≫ CartesianMonoidalCategory.fst TR X₁)
        ((CartesianMonoidalCategory.snd TR X₁ ▷ H) ≫ φ) ≫
        moduleSheafScalarAction R M₂ :=
    overTransportSheafMap_smul α
  have hL : (((eR.inv ▷ f.L.obj X₁) ≫ Functor.LaxMonoidal.μ f.L TR X₁ ≫
        f.L.map (moduleSheafScalarAction R M₁)) ▷ f.L.obj H) ≫
        Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ =
      ((eR.inv ▷ f.L.obj X₁) ▷ f.L.obj H) ≫ (Functor.LaxMonoidal.μ f.L TR X₁ ▷ f.L.obj H) ≫
        Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H ≫
        f.L.map ((moduleSheafScalarAction R M₁ ▷ H) ≫ φ) := by
    have hW3 : ∀ {A B C D E : Sheaf K (Type w)} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D),
        (a ≫ b ≫ c) ▷ E = (a ▷ E) ≫ (b ▷ E) ≫ (c ▷ E) := fun _ _ _ => by
      apply InducedCategory.hom_ext; simp
    rw [hW3, Category.assoc, Category.assoc]
    congr 1; congr 1
    erw [Functor.LaxMonoidal.μ_natural_left_assoc, ← f.L.map_comp]
    rfl
  have hR : CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (SR ⊗ f.L.obj X₁) (f.L.obj H) ≫
          CartesianMonoidalCategory.fst SR (f.L.obj X₁))
        ((CartesianMonoidalCategory.snd SR (f.L.obj X₁) ▷ f.L.obj H) ≫
          (Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ)) ≫
        (eR.inv ▷ f.L.obj X₂) ≫ Functor.LaxMonoidal.μ f.L TR X₂ =
      ((eR.inv ▷ f.L.obj X₁) ▷ f.L.obj H) ≫ (Functor.LaxMonoidal.μ f.L TR X₁ ▷ f.L.obj H) ≫
        Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H ≫
        f.L.map (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst (TR ⊗ X₁) H ≫ CartesianMonoidalCategory.fst TR X₁)
          ((CartesianMonoidalCategory.snd TR X₁ ▷ H) ≫ φ)) := by
    apply (cancel_mono (Functor.OplaxMonoidal.δ f.L TR X₂)).mp
    have hid : (eR.inv ▷ f.L.obj X₂) ≫ Functor.LaxMonoidal.μ f.L TR X₂ ≫
        Functor.OplaxMonoidal.δ f.L TR X₂ = eR.inv ▷ f.L.obj X₂ := by
      rw [Functor.Monoidal.μ_δ]; exact Category.comp_id _
    rw [Category.assoc, Category.assoc, hid]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
      erw [CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc]
      have hδ : Functor.OplaxMonoidal.δ f.L TR X₂ ≫
          CartesianMonoidalCategory.fst (f.L.obj TR) (f.L.obj X₂) =
          f.L.map (CartesianMonoidalCategory.fst TR X₂) := by simp
      rw [hδ, Category.assoc (Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H),
        ← f.L.map_comp, CartesianMonoidalCategory.lift_fst, f.L.map_comp]
      have hμ1 : Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H ≫
            f.L.map (CartesianMonoidalCategory.fst (TR ⊗ X₁) H) =
          CartesianMonoidalCategory.fst (f.L.obj (TR ⊗ X₁)) (f.L.obj H) := by simp
      have hμ2 : Functor.LaxMonoidal.μ f.L TR X₁ ≫ f.L.map (CartesianMonoidalCategory.fst TR X₁) =
          CartesianMonoidalCategory.fst (f.L.obj TR) (f.L.obj X₁) := by simp
      have h1 : (Functor.LaxMonoidal.μ f.L TR X₁ ▷ f.L.obj H) ≫
            CartesianMonoidalCategory.fst (f.L.obj (TR ⊗ X₁)) (f.L.obj H) =
          CartesianMonoidalCategory.fst (f.L.obj TR ⊗ f.L.obj X₁) (f.L.obj H) ≫
            Functor.LaxMonoidal.μ f.L TR X₁ :=
        CartesianMonoidalCategory.whiskerRight_fst _ _
      have h2 : ((eR.inv ▷ f.L.obj X₁) ▷ f.L.obj H) ≫
            CartesianMonoidalCategory.fst (f.L.obj TR ⊗ f.L.obj X₁) (f.L.obj H) =
          CartesianMonoidalCategory.fst (SR ⊗ f.L.obj X₁) (f.L.obj H) ≫ (eR.inv ▷ f.L.obj X₁) :=
        CartesianMonoidalCategory.whiskerRight_fst _ _
      have h3 : (eR.inv ▷ f.L.obj X₁) ≫ CartesianMonoidalCategory.fst (f.L.obj TR) (f.L.obj X₁) =
          CartesianMonoidalCategory.fst SR (f.L.obj X₁) ≫ eR.inv :=
        CartesianMonoidalCategory.whiskerRight_fst _ _
      rw [reassoc_of% hμ1, reassoc_of% h1, reassoc_of% h2, hμ2, h3, Category.assoc]
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
      erw [CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.lift_snd]
      have hδ : Functor.OplaxMonoidal.δ f.L TR X₂ ≫
          CartesianMonoidalCategory.snd (f.L.obj TR) (f.L.obj X₂) =
          f.L.map (CartesianMonoidalCategory.snd TR X₂) := by simp
      rw [hδ, Category.assoc (Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H),
        ← f.L.map_comp, CartesianMonoidalCategory.lift_snd, f.L.map_comp]
      have hμ2 : Functor.LaxMonoidal.μ f.L TR X₁ ≫ f.L.map (CartesianMonoidalCategory.snd TR X₁) =
          CartesianMonoidalCategory.snd (f.L.obj TR) (f.L.obj X₁) := by simp
      have hStep : (eR.inv ▷ f.L.obj X₁) ≫ Functor.LaxMonoidal.μ f.L TR X₁ ≫
            f.L.map (CartesianMonoidalCategory.snd TR X₁) =
          CartesianMonoidalCategory.snd SR (f.L.obj X₁) := by
        rw [hμ2]
        erw [CartesianMonoidalCategory.whiskerRight_snd]
      erw [← Functor.LaxMonoidal.μ_natural_left_assoc]
      have hW : ((eR.inv ▷ f.L.obj X₁) ▷ f.L.obj H) ≫
            (Functor.LaxMonoidal.μ f.L TR X₁ ▷ f.L.obj H) ≫
            (f.L.map (CartesianMonoidalCategory.snd TR X₁) ▷ f.L.obj H) =
          CartesianMonoidalCategory.snd SR (f.L.obj X₁) ▷ f.L.obj H := by
        have hW3' : ∀ {A B C D E : Sheaf K (Type w)} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D),
            (a ≫ b ≫ c) ▷ E = (a ▷ E) ≫ (b ▷ E) ≫ (c ▷ E) := fun _ _ _ => by
          apply InducedCategory.hom_ext; simp
        rw [← hW3', hStep]
      rw [← reassoc_of% hW]; rfl
  change (((eR.inv ▷ f.L.obj X₁) ≫ Functor.LaxMonoidal.μ f.L TR X₁ ≫
        f.L.map (moduleSheafScalarAction R M₁)) ▷ f.L.obj H) ≫
        (Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ) =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (SR ⊗ f.L.obj X₁) (f.L.obj H) ≫
          CartesianMonoidalCategory.fst SR (f.L.obj X₁))
        ((CartesianMonoidalCategory.snd SR (f.L.obj X₁) ▷ f.L.obj H) ≫
          (Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ)) ≫
        (eR.inv ▷ f.L.obj X₂) ≫ Functor.LaxMonoidal.μ f.L TR X₂ ≫
        f.L.map (moduleSheafScalarAction R M₂)
  rw [hL, hSmul, f.L.map_comp]
  rw [← Category.assoc ((eR.inv ▷ f.L.obj X₁) ▷ f.L.obj H),
    ← Category.assoc _ (Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H),
    ← Category.assoc _ (f.L.map _)]
  have hR' : ((eR.inv ▷ f.L.obj X₁) ▷ f.L.obj H ≫ Functor.LaxMonoidal.μ f.L TR X₁ ▷ f.L.obj H) ≫
        Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H ≫
        f.L.map (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst (TR ⊗ X₁) H ≫ CartesianMonoidalCategory.fst TR X₁)
          ((CartesianMonoidalCategory.snd TR X₁ ▷ H) ≫ φ)) =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (SR ⊗ f.L.obj X₁) (f.L.obj H) ≫
          CartesianMonoidalCategory.fst SR (f.L.obj X₁))
        ((CartesianMonoidalCategory.snd SR (f.L.obj X₁) ▷ f.L.obj H) ≫
          (Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ)) ≫
        (eR.inv ▷ f.L.obj X₂) ≫ Functor.LaxMonoidal.μ f.L TR X₂ := by
    rw [Category.assoc]; exact hR.symm
  rw [Category.assoc _ (Functor.LaxMonoidal.μ f.L (TR ⊗ X₁) H), hR', Category.assoc, Category.assoc]

noncomputable def overTransportMap (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    (((moduleInverseImage f R).obj M₁).over Y ⟶
      ((moduleInverseImage f R).obj M₂).over Y) :=
  { val :=
      { app := fun W =>
          ModuleCat.ofHom
            (R := ((ringCatSheaf ((ringedInverseImage f).obj R)).over Y).obj.obj W)
            (X := (((moduleInverseImage f R).obj M₁).over Y).val.obj W)
            (Y := (((moduleInverseImage f R).obj M₂).over Y).val.obj W)
            { toFun := fun x => (overTransportSheafMapL f α).hom.app (op W.unop.left)
                (x, (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map
                  W.unop.hom.op p)
              map_add' := fun x₁ x₂ =>
                congrArg (fun η => η.hom.app (op W.unop.left)
                  ((x₁, x₂), (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map
                    W.unop.hom.op p)) (overTransportSheafMapL_add f R α)
              map_smul' := fun r x =>
                congrArg (fun η => η.hom.app (op W.unop.left)
                  ((r, x), (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map
                    W.unop.hom.op p)) (overTransportSheafMapL_smul f R α) }
        naturality := fun {W₁ W₂} k => by
          ext x
          let x' : (f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
              sheafCompose J (forget AddCommGrpCat.{w})).obj M₁)).obj.obj
              (op W₁.unop.left) := x
          have hpAt_nat : ∀ {W₁ W₂ : (Over Y)ᵒᵖ} (k : W₁ ⟶ W₂),
              (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map
                  k.unop.left.op
                  ((f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map
                    W₁.unop.hom.op p) =
                (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map
                  W₂.unop.hom.op p := by
            intro W₁ W₂ k
            rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Over.w]
          have hprod_map : ∀ {A B : Sheaf K (Type w)} {U₁ U₂ : Dᵒᵖ} (g : U₁ ⟶ U₂)
              (a : A.obj.obj U₁) (b : B.obj.obj U₁),
              (A ⊗ B).obj.map g (a, b) = (A.obj.map g a, B.obj.map g b) := by
            intro A B U₁ U₂ g a b
            apply Prod.ext
            · exact congrArg (fun η => η (a, b)) ((CartesianMonoidalCategory.fst A B).hom.naturality g)
            · exact congrArg (fun η => η (a, b)) ((CartesianMonoidalCategory.snd A B).hom.naturality g)
          have hnat := congrArg (fun ξ => ξ (x',
              (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map
                W₁.unop.hom.op p))
            ((overTransportSheafMapL f α).hom.naturality k.unop.left.op)
          change (overTransportSheafMapL f α).hom.app (op W₂.unop.left)
              ((f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
                  sheafCompose J (forget AddCommGrpCat.{w})).obj M₁)).obj.map
                k.unop.left.op x',
                (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map
                  W₂.unop.hom.op p) =
            (f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
                sheafCompose J (forget AddCommGrpCat.{w})).obj M₂)).obj.map
              k.unop.left.op
              ((overTransportSheafMapL f α).hom.app (op W₁.unop.left) (x',
                (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map
                  W₁.unop.hom.op p))
          rw [← hpAt_nat k, ← hprod_map]
          simpa only [ConcreteCategory.comp_apply] using hnat } }

private lemma overTransportMap_apply (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X)
    (W : (Over Y)ᵒᵖ) (x : (((moduleInverseImage f R).obj M₁).over Y).val.obj W) :
    (overTransportMap f R p α).val.app W x =
      (overTransportSheafMapL f α).hom.app (op W.unop.left)
        (x, (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map
          W.unop.hom.op p) :=
  rfl

private lemma overTransportSheafMap_comp {R : Sheaf J CommRingCat.{w}} {X : C}
    {M₁ M₂ M₃ : SheafOfModules.{w} (ringCatSheaf R)}
    (α : M₁.over X ⟶ M₂.over X) (β : M₂.over X ⟶ M₃.over X) :
    CartesianMonoidalCategory.lift (overTransportSheafMap α)
        (CartesianMonoidalCategory.snd _ _) ≫ overTransportSheafMap β =
      overTransportSheafMap (α ≫ β) := by
  apply ext_tensor_yoneda (J := J) X
  intro U z h
  have hα := liftTensorYoneda_apply (J := J) X (overTransportPresheafMap α) U z h
  have hβ := liftTensorYoneda_apply (J := J) X (overTransportPresheafMap β) U
    ((overTransportPresheafMap α).app U (z, h)) h
  have hαβ := liftTensorYoneda_apply (J := J) X (overTransportPresheafMap (α ≫ β))
    U z h
  change (overTransportSheafMap β).hom.app U
      ((overTransportSheafMap α).hom.app U (z,
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U h),
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U h) =
    (overTransportSheafMap (α ≫ β)).hom.app U (z,
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U h)
  unfold overTransportSheafMap at hα hβ hαβ ⊢
  rw [hα, hβ, hαβ]
  rfl

private lemma overTransportSheafMapL_comp (f : GeometricMorphism J K)
    {R : Sheaf J CommRingCat.{w}} {X : C}
    {M₁ M₂ M₃ : SheafOfModules.{w} (ringCatSheaf R)}
    (α : M₁.over X ⟶ M₂.over X) (β : M₂.over X ⟶ M₃.over X) :
    CartesianMonoidalCategory.lift (overTransportSheafMapL f α)
        (CartesianMonoidalCategory.snd _ _) ≫ overTransportSheafMapL f β =
      overTransportSheafMapL f (α ≫ β) := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let X₁ := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₁
  let X₂ := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₂
  let H := (presheafToSheaf J (Type w)).obj (yoneda.obj X)
  let φ := overTransportSheafMap α
  let ψ := overTransportSheafMap β
  let θ := overTransportSheafMap (α ≫ β)
  have hcomp : CartesianMonoidalCategory.lift φ (CartesianMonoidalCategory.snd X₁ H) ≫ ψ = θ :=
    overTransportSheafMap_comp α β
  have h1 : CartesianMonoidalCategory.lift
        (Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ)
        (CartesianMonoidalCategory.snd (f.L.obj X₁) (f.L.obj H)) ≫
        Functor.LaxMonoidal.μ f.L X₂ H =
      Functor.LaxMonoidal.μ f.L X₁ H ≫
        f.L.map (CartesianMonoidalCategory.lift φ (CartesianMonoidalCategory.snd X₁ H)) := by
    apply (cancel_mono (Functor.OplaxMonoidal.δ f.L X₂ H)).mp
    rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc]
      have hδ : Functor.OplaxMonoidal.δ f.L X₂ H ≫
          CartesianMonoidalCategory.fst (f.L.obj X₂) (f.L.obj H) =
          f.L.map (CartesianMonoidalCategory.fst X₂ H) := by simp
      rw [hδ, ← f.L.map_comp, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
    · rw [Category.assoc, Category.assoc]
      have hδ : Functor.OplaxMonoidal.δ f.L X₂ H ≫
          CartesianMonoidalCategory.snd (f.L.obj X₂) (f.L.obj H) =
          f.L.map (CartesianMonoidalCategory.snd X₂ H) := by simp
      rw [hδ, ← f.L.map_comp, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
      have hμ : Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map (CartesianMonoidalCategory.snd X₁ H) =
          CartesianMonoidalCategory.snd (f.L.obj X₁) (f.L.obj H) := by simp
      exact hμ.symm
  change CartesianMonoidalCategory.lift
        (Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map φ)
        (CartesianMonoidalCategory.snd (f.L.obj X₁) (f.L.obj H)) ≫
        (Functor.LaxMonoidal.μ f.L X₂ H ≫ f.L.map ψ) =
      Functor.LaxMonoidal.μ f.L X₁ H ≫ f.L.map θ
  rw [reassoc_of% h1, ← f.L.map_comp, hcomp]

private lemma overTransportSheafMap_id {R : Sheaf J CommRingCat.{w}} {X : C}
    {M : SheafOfModules.{w} (ringCatSheaf R)} :
    overTransportSheafMap (𝟙 (M.over X)) =
      CartesianMonoidalCategory.fst _ _ := by
  apply ext_tensor_yoneda (J := J) X
  intro U z h
  have hid := liftTensorYoneda_apply (J := J) X
    (overTransportPresheafMap (𝟙 (M.over X))) U z h
  change (overTransportSheafMap (𝟙 (M.over X))).hom.app U (z,
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U h) = z
  unfold overTransportSheafMap at hid ⊢
  rw [hid]
  rfl

lemma overTransportMap_id (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    {M : SheafOfModules.{w} (ringCatSheaf R)} :
    overTransportMap f R p (𝟙 (M.over X)) = 𝟙 _ := by
  ext W x
  rw [overTransportMap_apply]
  have hφL : overTransportSheafMapL f (𝟙 (M.over X)) =
      CartesianMonoidalCategory.fst _ _ := by
    let : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    change Functor.LaxMonoidal.μ f.L _ _ ≫
        f.L.map (overTransportSheafMap (𝟙 (M.over X))) =
      CartesianMonoidalCategory.fst _ _
    rw [overTransportSheafMap_id]
    simp
  rw [hφL]
  rfl

lemma overTransportMap_comp (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    {M₁ M₂ M₃ : SheafOfModules.{w} (ringCatSheaf R)}
    (α : M₁.over X ⟶ M₂.over X) (β : M₂.over X ⟶ M₃.over X) :
    overTransportMap f R p (α ≫ β) = overTransportMap f R p α ≫ overTransportMap f R p β := by
  ext W x
  change (overTransportSheafMapL f (α ≫ β)).hom.app (op W.unop.left)
      (x, (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map W.unop.hom.op p) =
    (overTransportSheafMapL f β).hom.app (op W.unop.left)
      ((overTransportSheafMapL f α).hom.app (op W.unop.left)
        (x, (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map
          W.unop.hom.op p),
        (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map W.unop.hom.op p)
  have h := congrArg (fun η => η.hom.app (op W.unop.left)
      (x, (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map
        W.unop.hom.op p)) (overTransportSheafMapL_comp f α β)
  exact h.symm

private lemma overTransportSheafMap_zero {R : Sheaf J CommRingCat.{w}} {X : C}
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} :
    overTransportSheafMap (0 : M₁.over X ⟶ M₂.over X) =
      SemiCartesianMonoidalCategory.isTerminalTensorUnit.from _ ≫
        (moduleSheafAdditiveObject R M₂).zero := by
  apply ext_tensor_yoneda (J := J) X
  intro U z h
  have h0 := liftTensorYoneda_apply (J := J) X
    (overTransportPresheafMap (0 : M₁.over X ⟶ M₂.over X)) U z h
  change (overTransportSheafMap (0 : M₁.over X ⟶ M₂.over X)).hom.app U (z,
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U h) =
    (0 : M₂.val.obj U)
  unfold overTransportSheafMap at h0 ⊢
  rw [h0]
  rfl

lemma overTransportMap_zero (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} :
    overTransportMap f R p (0 : M₁.over X ⟶ M₂.over X) = 0 := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let X₂ := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₂
  let : AddGrpObj X₂ := moduleSheafAdditiveObject R M₂
  let : AddGrpObj (f.L.obj X₂) := CategoryTheory.Functor.addGrpObjObj (F := f.L)
  have hφL0 : overTransportSheafMapL f (0 : M₁.over X ⟶ M₂.over X) =
      SemiCartesianMonoidalCategory.isTerminalTensorUnit.from _ ≫
        (AddMonObj.zero (X := f.L.obj X₂)) := by
    have hzero : (AddMonObj.zero (X := f.L.obj X₂)) =
        Functor.LaxMonoidal.ε f.L ≫ f.L.map (AddMonObj.zero (X := X₂)) := rfl
    change Functor.LaxMonoidal.μ f.L _ _ ≫
        f.L.map (overTransportSheafMap (0 : M₁.over X ⟶ M₂.over X)) =
      SemiCartesianMonoidalCategory.isTerminalTensorUnit.from _ ≫
        (AddMonObj.zero (X := f.L.obj X₂))
    rw [overTransportSheafMap_zero, f.L.map_comp, hzero, ← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_mono (asIso (Functor.LaxMonoidal.ε f.L)).inv).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply SemiCartesianMonoidalCategory.isTerminalTensorUnit.hom_ext
  ext W x
  rw [overTransportMap_apply, hφL0]
  rfl

private noncomputable abbrev overTransportForgetType {E : Type w} [Category.{w} E]
    {L : GrothendieckTopology E} (S : Sheaf L RingCat.{w})
    [HasWeakSheafify L AddCommGrpCat.{w}] [L.WEqualsLocallyBijective AddCommGrpCat.{w}] :
    SheafOfModules.{w} S ⥤ Sheaf L (Type w) :=
  SheafOfModules.toSheaf S ⋙ sheafCompose L (forget AddCommGrpCat.{w})



private lemma overTransportForgetType_over_obj {E : Type w} [Category.{w} E]
    {L : GrothendieckTopology E} (S : Sheaf L RingCat.{w}) (U : E)
    [HasWeakSheafify L AddCommGrpCat.{w}] [L.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (L.over U) AddCommGrpCat.{w}]
    [(L.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} S) :
    (overTransportForgetType (S.over U)).obj (M.over U) =
      (L.overPullback (Type w) U).obj ((overTransportForgetType S).obj M) :=
  rfl

private noncomputable def overTransportQ (f : GeometricMorphism J K) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y)) :
    (presheafToSheaf K (Type w)).obj (yoneda.obj Y) ⟶
      f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) :=
  ((sheafificationAdjunction K (Type w)).homEquiv (yoneda.obj Y)
    (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))).symm (yonedaEquiv.symm p)

private lemma overTransportQ_apply_unit (f : GeometricMorphism J K) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    {V : D} (h : V ⟶ Y) :
    (overTransportQ f p).hom.app (op V)
        (((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj Y)).app (op V) h) =
      (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map h.op p := by
  have h2 := congrArg (fun η => η.app (op V) h)
    (Adjunction.homEquiv_apply (sheafificationAdjunction K (Type w)) (yoneda.obj Y)
      (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) (overTransportQ f p))
  simp only [NatTrans.comp_app_apply] at h2
  rw [show ((sheafificationAdjunction K (Type w)).homEquiv (yoneda.obj Y)
        (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) (overTransportQ f p) =
      yonedaEquiv.symm p from
      (Equiv.apply_symm_apply _ _)] at h2
  simpa [yonedaEquiv] using h2.symm

private noncomputable def overTransportObjIso {R : Sheaf J CommRingCat.{w}} {X : C}
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).obj
        ((overTransportForgetType ((ringCatSheaf R).over X)).obj (M.over X)) ≅
      (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj
        ((overTransportForgetType (ringCatSheaf R)).obj M) :=
  (Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso (U := X) J).app
    ((overTransportForgetType (ringCatSheaf R)).obj M)

private lemma presheafAdjunction_counit_app_apply {X : C} {F : Cᵒᵖ ⥤ Type w}
    (U : Cᵒᵖ) (hh : U.unop ⟶ X) (z : F.obj U) :
    ((Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := X)).counit.app F).app U ⟨hh, z⟩ = z := by
  have hc : (Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := X)).counit.app F =
      Stacks.CategoryTheory.OverShriek.ofRestricted (Stacks.CategoryTheory.OverShriek.restrict.obj F)
        (𝟙 (Stacks.CategoryTheory.OverShriek.restrict.obj F)) := by
    rw [← Adjunction.homEquiv_symm_id (Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := X)) F]
    exact Stacks.CategoryTheory.OverShriek.presheafAdjunction_homEquiv_symm_apply
      (G := Stacks.CategoryTheory.OverShriek.restrict.obj F) (F := F) (𝟙 (Stacks.CategoryTheory.OverShriek.restrict.obj F))
  rw [hc]
  rfl

private lemma sheafFunctorToOverForgetIso_counit_apply {X : C}
    (A : Sheaf J (Type w)) (U : Cᵒᵖ) (hh : U.unop ⟶ X) (z : A.obj.obj U) :
    (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := X) J).hom.app
        ((J.overPullback (Type w) X).obj A)) ≫
      ((Over.forget X).sheafAdjunctionContinuous (Type w) (J.over X) J).counit.app A).hom.app U
      (((sheafificationAdjunction J (Type w)).unit.app
        (Stacks.CategoryTheory.OverShriek.presheaf (((J.overPullback (Type w) X).obj A).obj))).app U
          ⟨hh, z⟩) = z := by
  let B : Sheaf (J.over X) (Type w) := (J.overPullback (Type w) X).obj A
  let G : Cᵒᵖ ⥤ Type w := Stacks.CategoryTheory.OverShriek.presheaf B.obj
  let S : (Cᵒᵖ ⥤ Type w) ⥤ Sheaf J (Type w) := presheafToSheaf J (Type w)
  let L : Sheaf (J.over X) (Type w) ⥤ Sheaf J (Type w) :=
    (Over.forget X).sheafPullback (Type w) (J.over X) J
  let adjS := sheafificationAdjunction J (Type w)
  let adjSlice := sheafificationAdjunction (J.over X) (Type w)
  let adjOver := (Over.forget X).sheafAdjunctionContinuous (Type w) (J.over X) J
  let adj1 := adjSlice.comp adjOver
  let adj2 := (Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := X)).comp adjS
  let c : Stacks.CategoryTheory.OverShriek.presheaf (Stacks.CategoryTheory.OverShriek.restrict.obj A.obj) ⟶ A.obj :=
    (Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := X)).counit.app A.obj
  have hΦ : (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := X) J).hom.app B =
      (Stacks.CategoryTheory.OverShriek.sheafifyNatIso (U := X) J).symm.hom.app B.obj ≫
        L.map (adjSlice.counit.app B) := by
    rfl
  have hcomp : (Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := X) J).hom.app B ≫
      adjOver.counit.app A =
      (Stacks.CategoryTheory.OverShriek.sheafifyNatIso (U := X) J).symm.hom.app B.obj ≫
        adj1.counit.app A := by
    rw [hΦ]
    calc ((Stacks.CategoryTheory.OverShriek.sheafifyNatIso (U := X) J).symm.hom.app B.obj ≫
          L.map (adjSlice.counit.app B)) ≫ adjOver.counit.app A
        = (Stacks.CategoryTheory.OverShriek.sheafifyNatIso (U := X) J).symm.hom.app B.obj ≫
            (L.map (adjSlice.counit.app B) ≫ adjOver.counit.app A) :=
          Category.assoc _ _ _
      _ = (Stacks.CategoryTheory.OverShriek.sheafifyNatIso (U := X) J).symm.hom.app B.obj ≫
            adj1.counit.app A := rfl
  have hSN : Stacks.CategoryTheory.OverShriek.sheafifyNatIso (U := X) J =
      Adjunction.leftAdjointUniq adj1 adj2 := rfl
  have hrev : (Stacks.CategoryTheory.OverShriek.sheafifyNatIso (U := X) J).symm.hom.app B.obj ≫
      adj1.counit.app A = adj2.counit.app A := by
    rw [hSN]
    change (Adjunction.leftAdjointUniq adj1 adj2).inv.app B.obj ≫
      adj1.counit.app A = adj2.counit.app A
    have hinv : (Adjunction.leftAdjointUniq adj1 adj2).inv.app B.obj =
        (Adjunction.leftAdjointUniq adj2 adj1).hom.app B.obj :=
      Adjunction.leftAdjointUniq_inv_app adj1 adj2 B.obj
    rw [hinv]
    exact Adjunction.leftAdjointUniq_hom_app_counit adj2 adj1 A
  have htotal : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOverForgetIso (U := X) J).hom.app B ≫
      adjOver.counit.app A) = adj2.counit.app A :=
    hcomp.trans hrev
  have hc2 : adj2.counit.app A =
      S.map c ≫ adjS.counit.app A :=
    Adjunction.comp_counit_app (Stacks.CategoryTheory.OverShriek.presheafAdjunction (U := X)) adjS A
  have htotal_eval := congrArg (fun η => η.hom.app U
      (((sheafificationAdjunction J (Type w)).unit.app G).app U ⟨hh, z⟩)) htotal
  have hadj_eval : (adj2.counit.app A).hom.app U
      (((sheafificationAdjunction J (Type w)).unit.app G).app U ⟨hh, z⟩) = z := by
    rw [hc2]
    let f : S.obj G ⟶ A := S.map c ≫ adjS.counit.app A
    have hsymm : (adjS.homEquiv G A).symm c = f := by
      dsimp [f]
      exact Adjunction.homEquiv_symm_apply adjS G A c
    have htri : adjS.unit.app G ≫ (sheafToPresheaf J (Type w)).map f = c := by
      have happly : (adjS.homEquiv G A) f = c := by
        rw [← hsymm]
        exact (adjS.homEquiv G A).apply_symm_apply c
      rw [← Adjunction.homEquiv_apply adjS G A f]
      exact happly
    have htri_eval := congrArg (fun η : G ⟶ A.obj => η.app U ⟨hh, z⟩) htri
    have hc_val : c.app U ⟨hh, z⟩ = z :=
      presheafAdjunction_counit_app_apply (X := X) (F := A.obj) U hh z
    have htri_eval' : f.hom.app U
        (((sheafificationAdjunction J (Type w)).unit.app G).app U ⟨hh, z⟩) =
        c.app U ⟨hh, z⟩ := by
      have hte := htri_eval
      simp only [NatTrans.comp_app_apply] at hte
      exact hte
    rw [hc_val] at htri_eval'
    exact htri_eval'
  rw [hc2] at htotal_eval
  exact htotal_eval.trans hadj_eval

private lemma sheafFunctorToOver_hom_apply {X : C}
    (B : Sheaf (J.over X) (Type w)) (U : Cᵒᵖ) (hh : U.unop ⟶ X)
    (s : B.obj.obj (op (Over.mk hh))) :
    (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).obj B).hom).hom.app U
        (((sheafificationAdjunction J (Type w)).unit.app
          (Stacks.CategoryTheory.OverShriek.presheaf B.obj)).app U ⟨hh, s⟩) =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U hh := by
  let α : Stacks.CategoryTheory.OverShriek.presheaf B.obj ⟶ yoneda.obj X :=
    Stacks.CategoryTheory.OverShriek.presheafToYoneda B.obj
  have hhom : (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).obj B).hom) =
      (presheafToSheaf J (Type w)).map α := by
    rfl
  rw [hhom]
  have hnat := congrArg (fun η => η.app U ⟨hh, s⟩)
    (toSheafify_naturality (J := J) (D := Type w) α)
  have hnt : ((presheafToSheaf J (Type w)).map α).hom =
      sheafifyMap J α := rfl
  rw [hnt]
  change (toSheafify J (yoneda.obj X)).app U (α.app U ⟨hh, s⟩) =
      ((sheafifyMap J α).app U) ((toSheafify J (Stacks.CategoryTheory.OverShriek.presheaf B.obj)).app U ⟨hh, s⟩) at hnat
  have hα : α.app U ⟨hh, s⟩ = hh := rfl
  rw [hα] at hnat
  exact hnat.symm

private lemma overTransportObjIso_hom_apply {R : Sheaf J CommRingCat.{w}} {X : C}
    (M : SheafOfModules.{w} (ringCatSheaf R)) (U : Cᵒᵖ)
    (z : ((overTransportForgetType (ringCatSheaf R)).obj M).obj.obj U)
    (hh : U.unop ⟶ X) :
    (overTransportObjIso M).hom.left.hom.app U
        (((sheafificationAdjunction J (Type w)).unit.app
          (Stacks.CategoryTheory.OverShriek.presheaf
            (((overTransportForgetType ((ringCatSheaf R).over X)).obj (M.over X)).obj))).app
          U ⟨hh, z⟩) =
      (z, ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U hh) := by
  let A := (overTransportForgetType (ringCatSheaf R)).obj M
  let B := (overTransportForgetType ((ringCatSheaf R).over X)).obj (M.over X)
  let G := Stacks.CategoryTheory.OverShriek.presheaf B.obj
  let hX := (presheafToSheaf J (Type w)).obj (yoneda.obj X)
  let y := ((sheafificationAdjunction J (Type w)).unit.app G).app U ⟨hh, z⟩
  let I := Stacks.CategoryTheory.OverShriek.overPullbackCompSheafFunctorToOverIso (U := X) J
  change (I.hom.app A).left.hom.app U y = (z, _)
  apply Prod.ext
  · have hfst := congrArg (fun η => η.hom.app U y)
      (Stacks.CategoryTheory.OverShriek.left_overPullbackCompSheafFunctorToOverIso_hom_app_comp_fst
        (U := X) J A)
    have hfst_simp : (((I.hom.app A).left ≫
        CartesianMonoidalCategory.fst A hX).hom.app U y) =
        ((fst A hX).hom.app U) ((I.hom.app A).left.hom.app U y) := rfl
    rw [hfst_simp] at hfst
    have hval := sheafFunctorToOverForgetIso_counit_apply (X := X) A U hh z
    have hfst2 : ((fst A hX).hom.app U) ((I.hom.app A).left.hom.app U y) = z := by
      exact hfst.trans hval
    -- turn the projection equation into the first coordinate
    change (CartesianMonoidalCategory.fst A hX).hom.app U
      ((I.hom.app A).left.hom.app U y) = z
    exact hfst2
  · have hw : (I.hom.app A).left ≫ CartesianMonoidalCategory.snd A hX =
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).obj B).hom := by
      rw [← toOver_obj_hom]
      exact Over.w (I.hom.app A)
    have hw_eval := congrArg (fun η => η.hom.app U y) hw
    have hw_simp : (((I.hom.app A).left ≫
        CartesianMonoidalCategory.snd A hX).hom.app U y) =
        ((snd A hX).hom.app U) ((I.hom.app A).left.hom.app U y) := rfl
    rw [hw_simp] at hw_eval
    have hstruct := sheafFunctorToOver_hom_apply (X := X) B U hh z
    have hval2 : ((snd A hX).hom.app U) ((I.hom.app A).left.hom.app U y) =
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U hh := by
      exact hw_eval.trans hstruct
    change (CartesianMonoidalCategory.snd A hX).hom.app U
      ((I.hom.app A).left.hom.app U y) = _
    exact hval2

private lemma overTransportObjIso_map {R : Sheaf J CommRingCat.{w}} {X : C}
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    (overTransportObjIso M₁).inv ≫
        (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).map
          ((overTransportForgetType ((ringCatSheaf R).over X)).map α) ≫
        (overTransportObjIso M₂).hom =
      Over.homMk (CartesianMonoidalCategory.lift (overTransportSheafMap α)
        (CartesianMonoidalCategory.snd _ _))
        (CartesianMonoidalCategory.lift_snd _ _) := by
  have hhom : ∀ (M : SheafOfModules.{w} (ringCatSheaf R)) (U : Cᵒᵖ)
      (z : ((overTransportForgetType (ringCatSheaf R)).obj M).obj.obj U) (hh : U.unop ⟶ X),
      (overTransportObjIso M).hom.left.hom.app U
          (((sheafificationAdjunction J (Type w)).unit.app
            (Stacks.CategoryTheory.OverShriek.presheaf
              (((overTransportForgetType ((ringCatSheaf R).over X)).obj (M.over X)).obj))).app
            U ⟨hh, z⟩) =
        (z, ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U hh) :=
    fun M U z hh => overTransportObjIso_hom_apply M U z hh
  apply Over.OverMorphism.ext
  apply ext_tensor_yoneda (J := J) X
  intro U z hh
  have h1 : (overTransportObjIso M₁).inv.left.hom.app U
        (z, ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U hh) =
      (((sheafificationAdjunction J (Type w)).unit.app
        (Stacks.CategoryTheory.OverShriek.presheaf
          (((overTransportForgetType ((ringCatSheaf R).over X)).obj (M₁.over X)).obj))).app
        U ⟨hh, z⟩) := by
    have hinv : (overTransportObjIso (X := X) M₁).hom.left ≫
          (overTransportObjIso (X := X) M₁).inv.left =
        𝟙 (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).obj
          ((overTransportForgetType ((ringCatSheaf R).over X)).obj (M₁.over X))).left) :=
      congrArg Over.Hom.left (overTransportObjIso (X := X) M₁).hom_inv_id
    rw [← hhom M₁ U z hh]
    have h2 := congrArg (fun η => η.hom.app U
      ((((sheafificationAdjunction J (Type w)).unit.app
        (Stacks.CategoryTheory.OverShriek.presheaf
          (((overTransportForgetType ((ringCatSheaf R).over X)).obj (M₁.over X)).obj))).app
        U ⟨hh, z⟩))) hinv
    simp only [NatTrans.comp_app_apply] at h2
    exact h2
  have h2 : ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).map
        ((overTransportForgetType ((ringCatSheaf R).over X)).map α)).left.hom.app U
        ((((sheafificationAdjunction J (Type w)).unit.app
          (Stacks.CategoryTheory.OverShriek.presheaf
            (((overTransportForgetType ((ringCatSheaf R).over X)).obj (M₁.over X)).obj))).app
          U ⟨hh, z⟩)) =
      (((sheafificationAdjunction J (Type w)).unit.app
        (Stacks.CategoryTheory.OverShriek.presheaf
          (((overTransportForgetType ((ringCatSheaf R).over X)).obj (M₂.over X)).obj))).app
        U ⟨hh, (α.val.app (op (Over.mk hh))) z⟩) := by
    have hnat := congrArg (fun η => η.app U ⟨hh, z⟩)
      ((sheafificationAdjunction J (Type w)).unit.naturality
        (Stacks.CategoryTheory.OverShriek.presheafFunctor.map
          (((overTransportForgetType ((ringCatSheaf R).over X)).map α).hom)))
    simp only [NatTrans.comp_app_apply] at hnat
    erw [← hnat]
    rfl
  have hR : (CartesianMonoidalCategory.lift (overTransportSheafMap α)
        (CartesianMonoidalCategory.snd _ _)).hom.app U
        (z, ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U hh) =
      ((α.val.app (op (Over.mk hh))) z,
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U hh) := by
    have hlift := liftTensorYoneda_apply (J := J) X
      (overTransportPresheafMap α) U z hh
    unfold overTransportSheafMap at hlift
    show ((overTransportSheafMap α).hom.app U
        (z, ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U hh),
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U hh) = _
    unfold overTransportSheafMap
    rw [hlift]
    rfl
  show (overTransportObjIso M₂).hom.left.hom.app U
      (((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).map
          ((overTransportForgetType ((ringCatSheaf R).over X)).map α)).left.hom.app U
        ((overTransportObjIso M₁).inv.left.hom.app U
          (z, ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U hh))) =
    (CartesianMonoidalCategory.lift (overTransportSheafMap α)
      (CartesianMonoidalCategory.snd _ _)).hom.app U
        (z, ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app U hh)
  rw [h1, h2, hhom M₂ U ((α.val.app (op (Over.mk hh))) z) hh, hR]
  rfl

private noncomputable def overTransportPhiType (f : GeometricMorphism J K)
    {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y)) :
    Sheaf (J.over X) (Type w) ⥤ Sheaf (K.over Y) (Type w) :=
  (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J) ⋙ Over.post f.L ⋙
    Over.pullback (overTransportQ f p) ⋙ (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).inverse

private lemma overTransportPhiType_preservesFiniteColimits (f : GeometricMorphism J K)
    {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y)) :
    PreservesFiniteColimits (overTransportPhiType f p) := by
  haveI : (Over.post f.L).IsLeftAdjoint :=
    (Over.postAdjunctionLeft (X := (presheafToSheaf J (Type w)).obj (yoneda.obj X)) f.adj).isLeftAdjoint
  haveI : (Over.pullback (overTransportQ f p)).IsLeftAdjoint :=
    Stacks.CategoryTheory.Sheaf.isLeftAdjoint_overPullback K _
  unfold overTransportPhiType
  infer_instance

private noncomputable def overTransportSheafMapLq (f : GeometricMorphism J K)
    {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    {R : Sheaf J CommRingCat.{w}}
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    ((f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).obj M₁)) ⊗
      (presheafToSheaf K (Type w)).obj (yoneda.obj Y)) ⟶
    f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).obj M₂) :=
  (𝟙 (f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M₁)) ⊗ₘ overTransportQ f p) ≫
    overTransportSheafMapL f α

private lemma overTransportSheafMapLq_eq (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    overTransportSheafMapLq f p α =
      overTransportSheafMap (overTransportMap f R p α) := by
  apply ext_tensor_yoneda (J := K) Y
  intro U x k
  have hRHS : (overTransportSheafMap (overTransportMap f R p α)).hom.app U
        (x, ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj Y)).app U k) =
      (overTransportSheafMapL f α).hom.app U
        (x, (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map k.op p) := by
    have hT := liftTensorYoneda_apply (J := K) Y
      (overTransportPresheafMap (overTransportMap f R p α)) U x k
    unfold overTransportSheafMap at hT ⊢
    rw [hT]
    exact overTransportMap_apply f R p α (op (Over.mk k)) x
  have hw : (𝟙 (f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).obj M₁)) ⊗ₘ overTransportQ f p).hom.app U
        (x, ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj Y)).app U k) =
      (x, (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map k.op p) := by
    rw [← overTransportQ_apply_unit f p k]
    rfl
  have hstep1 : (overTransportSheafMapLq f p α).hom.app U
        (x, ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj Y)).app U k) =
      (overTransportSheafMapL f α).hom.app U
        (x, (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map k.op p) := by
    change (overTransportSheafMapL f α).hom.app U
        ((𝟙 (f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).obj M₁)) ⊗ₘ
          overTransportQ f p).hom.app U
          (x, ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj Y)).app U k)) = _
    rw [hw]
  exact hstep1.trans hRHS.symm

private noncomputable def overTransportForgetModuleInverseImageIso (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (overTransportForgetType (ringCatSheaf ((ringedInverseImage f).obj R))).obj
        ((moduleInverseImage f R).obj M) ≅
      f.L.obj ((overTransportForgetType (ringCatSheaf R)).obj M) :=
  { hom := ⟨{ app := fun _ => 𝟙 _, naturality := fun _ _ _ => rfl }⟩
    inv := ⟨{ app := fun _ => 𝟙 _, naturality := fun _ _ _ => rfl }⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }

private noncomputable def overTransportSheafMapLq' (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    ((overTransportForgetType (ringCatSheaf ((ringedInverseImage f).obj R))).obj
        ((moduleInverseImage f R).obj M₁) ⊗
      (presheafToSheaf K (Type w)).obj (yoneda.obj Y)) ⟶
    (overTransportForgetType (ringCatSheaf ((ringedInverseImage f).obj R))).obj
      ((moduleInverseImage f R).obj M₂) :=
  ((overTransportForgetModuleInverseImageIso f R M₁).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
    overTransportSheafMapLq f p α ≫
    (overTransportForgetModuleInverseImageIso f R M₂).inv

private lemma overTransportSheafMapLq'_eq (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    overTransportSheafMapLq' f R p α =
      overTransportSheafMap (overTransportMap f R p α) := by
  have h1 : overTransportSheafMapLq' f R p α =
      ((overTransportForgetModuleInverseImageIso f R M₁).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
        overTransportSheafMapLq f p α ≫
        (overTransportForgetModuleInverseImageIso f R M₂).inv := rfl
  rw [h1]
  apply ext_tensor_yoneda (J := K) Y
  intro U x k
  have hRHS : (overTransportSheafMap (overTransportMap f R p α)).hom.app U
        (x, ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj Y)).app U k) =
      (overTransportSheafMapL f α).hom.app U
        (x, (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map k.op p) := by
    have hT := liftTensorYoneda_apply (J := K) Y
      (overTransportPresheafMap (overTransportMap f R p α)) U x k
    unfold overTransportSheafMap at hT ⊢
    rw [hT]
    exact overTransportMap_apply f R p α (op (Over.mk k)) x
  have hw : (𝟙 (f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{w})).obj M₁)) ⊗ₘ overTransportQ f p).hom.app U
        (x, ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj Y)).app U k) =
      (x, (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map k.op p) := by
    rw [← overTransportQ_apply_unit f p k]
    rfl
  have hstep1 : (overTransportSheafMapLq f p α).hom.app U
        (x, ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj Y)).app U k) =
      (overTransportSheafMapL f α).hom.app U
        (x, (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.map k.op p) := by
    change (overTransportSheafMapL f α).hom.app U
        ((𝟙 (f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).obj M₁)) ⊗ₘ
          overTransportQ f p).hom.app U
          (x, ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj Y)).app U k)) = _
    exact congrArg (fun t => (overTransportSheafMapL f α).hom.app U t) hw
  have hstep : (((overTransportForgetModuleInverseImageIso f R M₁).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
          overTransportSheafMapLq f p α ≫
          (overTransportForgetModuleInverseImageIso f R M₂).inv).hom.app U
        (x, ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj Y)).app U k) =
      (overTransportSheafMapLq f p α).hom.app U
        (x, ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj Y)).app U k) := rfl
  exact hstep.trans (hstep1.trans hRHS.symm)

private noncomputable def overTransportPullbackProductIso (f : GeometricMorphism J K)
    {R : Sheaf J CommRingCat.{w}} {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (Over.pullback (overTransportQ f p)).obj
        ((Over.post f.L).obj ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj
          ((overTransportForgetType (ringCatSheaf R)).obj M))) ≅
      (toOver ((presheafToSheaf K (Type w)).obj (yoneda.obj Y))).obj
        ((overTransportForgetType (ringCatSheaf ((ringedInverseImage f).obj R))).obj
          ((moduleInverseImage f R).obj M)) := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let q := overTransportQ f p
  have hδsnd : Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫
        CartesianMonoidalCategory.snd (f.L.obj ((overTransportForgetType (ringCatSheaf R)).obj M)) (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) =
      f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) := by simp
  have hδfst : Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫
        CartesianMonoidalCategory.fst (f.L.obj ((overTransportForgetType (ringCatSheaf R)).obj M)) (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) =
      f.L.map (CartesianMonoidalCategory.fst ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) := by simp
  have hμsnd : Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫
        f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) =
      CartesianMonoidalCategory.snd (f.L.obj ((overTransportForgetType (ringCatSheaf R)).obj M)) (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) := by simp
  have key2 : CartesianMonoidalCategory.lift
        (pullback.fst (f.L.map (CartesianMonoidalCategory.snd _ _)) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M).inv)
        (pullback.snd (f.L.map (CartesianMonoidalCategory.snd _ _)) q) ≫
        ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
          (CartesianMonoidalCategory.snd _ _ ≫ q) =
      pullback.fst (f.L.map (CartesianMonoidalCategory.snd _ _)) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.tensorHom_fst_assoc, CartesianMonoidalCategory.tensorHom_fst,
        Iso.inv_hom_id, Iso.inv_hom_id_assoc,
        Category.comp_id, CartesianMonoidalCategory.lift_fst]
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd_assoc,
        CartesianMonoidalCategory.tensorHom_snd_assoc, CartesianMonoidalCategory.tensorHom_snd,
        Category.id_comp, Category.comp_id,
        CartesianMonoidalCategory.lift_snd, hδsnd]
      exact pullback.condition.symm
  refine Over.isoMk
    { hom := CartesianMonoidalCategory.lift
        (pullback.fst (f.L.map (CartesianMonoidalCategory.snd _ _)) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M).inv)
        (pullback.snd (f.L.map (CartesianMonoidalCategory.snd _ _)) q)
      inv := pullback.lift
        (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
          CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
            (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))
        (CartesianMonoidalCategory.snd _ _)
        (by
          change (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
              CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
            f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) = _
          calc (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                  (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
              f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))
              = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ (Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫
                      f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))))) := by
                rw [Category.assoc, Category.assoc]
            _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ CartesianMonoidalCategory.snd _ _) := by
                rw [hμsnd]
            _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.snd _ _ ≫ q) := by
                rw [CartesianMonoidalCategory.lift_snd]
            _ = CartesianMonoidalCategory.snd _ _ ≫ q := by
                exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) (CartesianMonoidalCategory.tensorHom_snd _ _)).trans (congrArg (· ≫ q) (Category.comp_id _))))
      hom_inv_id := by
        apply pullback.hom_ext
        · calc (CartesianMonoidalCategory.lift
                (pullback.fst (f.L.map (CartesianMonoidalCategory.snd _ _)) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M).inv)
                (pullback.snd (f.L.map (CartesianMonoidalCategory.snd _ _)) q) ≫
                pullback.lift
                  (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                      (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))
                  (CartesianMonoidalCategory.snd _ _)
                  (by
          change (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
              CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
            f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) = _
          calc (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                  (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
              f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))
              = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ (Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫
                      f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))))) := by
                rw [Category.assoc, Category.assoc]
            _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ CartesianMonoidalCategory.snd _ _) := by
                rw [hμsnd]
            _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.snd _ _ ≫ q) := by
                rw [CartesianMonoidalCategory.lift_snd]
            _ = CartesianMonoidalCategory.snd _ _ ≫ q := by
                exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) (CartesianMonoidalCategory.tensorHom_snd _ _)).trans (congrArg (· ≫ q) (Category.comp_id _))))) ≫ pullback.fst (f.L.map (CartesianMonoidalCategory.snd _ _)) q
            = CartesianMonoidalCategory.lift
                (pullback.fst (f.L.map (CartesianMonoidalCategory.snd _ _)) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M).inv)
                (pullback.snd (f.L.map (CartesianMonoidalCategory.snd _ _)) q) ≫
                (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) := by
                simp only [Category.assoc, pullback.lift_fst]
          _ = ((CartesianMonoidalCategory.lift
                (pullback.fst (f.L.map (CartesianMonoidalCategory.snd _ _)) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M).inv)
                (pullback.snd (f.L.map (CartesianMonoidalCategory.snd _ _)) q) ≫
                ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                  (CartesianMonoidalCategory.snd _ _ ≫ q)) ≫
                Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ) := by
              simp only [Category.assoc]
          _ = (pullback.fst (f.L.map (CartesianMonoidalCategory.snd _ _)) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
                Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) :=
              congrArg (· ≫ _) key2
          _ = 𝟙 _ ≫ pullback.fst (f.L.map (CartesianMonoidalCategory.snd _ _)) q := by
              rw [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id, Category.id_comp]
        · calc (CartesianMonoidalCategory.lift
                (pullback.fst (f.L.map (CartesianMonoidalCategory.snd _ _)) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M).inv)
                (pullback.snd (f.L.map (CartesianMonoidalCategory.snd _ _)) q) ≫
                pullback.lift
                  (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                      (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))
                  (CartesianMonoidalCategory.snd _ _)
                  (by
          change (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
              CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
            f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) = _
          calc (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                  (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
              f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))
              = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ (Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫
                      f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))))) := by
                rw [Category.assoc, Category.assoc]
            _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ CartesianMonoidalCategory.snd _ _) := by
                rw [hμsnd]
            _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.snd _ _ ≫ q) := by
                rw [CartesianMonoidalCategory.lift_snd]
            _ = CartesianMonoidalCategory.snd _ _ ≫ q := by
                exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) (CartesianMonoidalCategory.tensorHom_snd _ _)).trans (congrArg (· ≫ q) (Category.comp_id _))))) ≫ pullback.snd (f.L.map (CartesianMonoidalCategory.snd _ _)) q
            = pullback.snd (f.L.map (CartesianMonoidalCategory.snd _ _)) q := by
                simp only [Category.assoc, pullback.lift_snd, CartesianMonoidalCategory.lift_snd, Category.id_comp]
          _ = 𝟙 _ ≫ pullback.snd (f.L.map (CartesianMonoidalCategory.snd _ _)) q := by
              rw [Category.id_comp]
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · calc (pullback.lift
                (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))
                (CartesianMonoidalCategory.snd _ _)
                (by
          change (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
              CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
            f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) = _
          calc (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                  (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
              f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))
              = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ (Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫
                      f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))))) := by
                rw [Category.assoc, Category.assoc]
            _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ CartesianMonoidalCategory.snd _ _) := by
                rw [hμsnd]
            _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.snd _ _ ≫ q) := by
                rw [CartesianMonoidalCategory.lift_snd]
            _ = CartesianMonoidalCategory.snd _ _ ≫ q := by
                exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) (CartesianMonoidalCategory.tensorHom_snd _ _)).trans (congrArg (· ≫ q) (Category.comp_id _)))) ≫
                CartesianMonoidalCategory.lift
                  (pullback.fst (f.L.map (CartesianMonoidalCategory.snd _ _)) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M).inv)
                  (pullback.snd (f.L.map (CartesianMonoidalCategory.snd _ _)) q)) ≫
                CartesianMonoidalCategory.fst _ _
            = pullback.lift
                (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))
                (CartesianMonoidalCategory.snd _ _)
                (by
          change (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
              CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
            f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) = _
          calc (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                  (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
              f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))
              = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ (Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫
                      f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))))) := by
                rw [Category.assoc, Category.assoc]
            _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ CartesianMonoidalCategory.snd _ _) := by
                rw [hμsnd]
            _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.snd _ _ ≫ q) := by
                rw [CartesianMonoidalCategory.lift_snd]
            _ = CartesianMonoidalCategory.snd _ _ ≫ q := by
                exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) (CartesianMonoidalCategory.tensorHom_snd _ _)).trans (congrArg (· ≫ q) (Category.comp_id _)))) ≫
                (pullback.fst (f.L.map (CartesianMonoidalCategory.snd _ _)) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M).inv) := by
                simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
          _ = (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                  (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
                Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M).inv := by
                simp only [← Category.assoc, pullback.lift_fst]
          _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                  (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M).inv := by
                simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Category.id_comp]
          _ = 𝟙 _ ≫ CartesianMonoidalCategory.fst _ _ := by
                simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
                CartesianMonoidalCategory.lift_fst_assoc,
                CartesianMonoidalCategory.tensorHom_fst_assoc,
                Iso.hom_inv_id, Iso.hom_inv_id_assoc,
                Category.comp_id, Category.id_comp]
                erw [CartesianMonoidalCategory.tensorHom_fst_assoc, Iso.hom_inv_id, Category.comp_id]
        · calc (pullback.lift
                (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))
                (CartesianMonoidalCategory.snd _ _)
                (by
          change (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
              CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
            f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) = _
          calc (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                  (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
              f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))
              = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ (Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫
                      f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))))) := by
                rw [Category.assoc, Category.assoc]
            _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ CartesianMonoidalCategory.snd _ _) := by
                rw [hμsnd]
            _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.snd _ _ ≫ q) := by
                rw [CartesianMonoidalCategory.lift_snd]
            _ = CartesianMonoidalCategory.snd _ _ ≫ q := by
                exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) (CartesianMonoidalCategory.tensorHom_snd _ _)).trans (congrArg (· ≫ q) (Category.comp_id _)))) ≫
                CartesianMonoidalCategory.lift
                  (pullback.fst (f.L.map (CartesianMonoidalCategory.snd _ _)) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M).inv)
                  (pullback.snd (f.L.map (CartesianMonoidalCategory.snd _ _)) q)) ≫
                CartesianMonoidalCategory.snd _ _
            = pullback.lift
                (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))
                (CartesianMonoidalCategory.snd _ _)
                (by
          change (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
              CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
            f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) = _
          calc (((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                  (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) ≫
              f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))
              = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ (Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫
                      f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M) ((presheafToSheaf J (Type w)).obj (yoneda.obj X))))) := by
                rw [Category.assoc, Category.assoc]
            _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
                    (CartesianMonoidalCategory.snd _ _ ≫ q) ≫ CartesianMonoidalCategory.snd _ _) := by
                rw [hμsnd]
            _ = ((overTransportForgetModuleInverseImageIso f R M).hom ⊗ₘ 𝟙 (((presheafToSheaf K (Type w)).obj (yoneda.obj Y)))) ≫
                  (CartesianMonoidalCategory.snd _ _ ≫ q) := by
                rw [CartesianMonoidalCategory.lift_snd]
            _ = CartesianMonoidalCategory.snd _ _ ≫ q := by
                exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) (CartesianMonoidalCategory.tensorHom_snd _ _)).trans (congrArg (· ≫ q) (Category.comp_id _)))) ≫
                (pullback.snd (f.L.map (CartesianMonoidalCategory.snd _ _)) q) := by
                simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
          _ = 𝟙 _ ≫ CartesianMonoidalCategory.snd _ _ := by
                simp only [pullback.lift_snd, Category.id_comp] }
    (CartesianMonoidalCategory.lift_snd _ _)


private lemma overTransportPullbackProductIso_natural (f : GeometricMorphism J K)
    {R : Sheaf J CommRingCat.{w}} {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    (Over.pullback (overTransportQ f p)).map ((Over.post f.L).map
        (@Over.homMk _ _ _ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj
            ((overTransportForgetType (ringCatSheaf R)).obj M₁))
          ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj
            ((overTransportForgetType (ringCatSheaf R)).obj M₂))
          (CartesianMonoidalCategory.lift (overTransportSheafMap α)
            (CartesianMonoidalCategory.snd _ _)) (CartesianMonoidalCategory.lift_snd _ _))) ≫
        (overTransportPullbackProductIso f p M₂).hom =
      (overTransportPullbackProductIso f p M₁).hom ≫
        @Over.homMk _ _ _ ((toOver ((presheafToSheaf K (Type w)).obj (yoneda.obj Y))).obj
            ((overTransportForgetType (ringCatSheaf ((ringedInverseImage f).obj R))).obj
              ((moduleInverseImage f R).obj M₁)))
          ((toOver ((presheafToSheaf K (Type w)).obj (yoneda.obj Y))).obj
            ((overTransportForgetType (ringCatSheaf ((ringedInverseImage f).obj R))).obj
              ((moduleInverseImage f R).obj M₂)))
          (CartesianMonoidalCategory.lift (overTransportSheafMapLq' f R p α)
            (CartesianMonoidalCategory.snd _ _)) (CartesianMonoidalCategory.lift_snd _ _) := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let q := overTransportQ f p
  have hδfst : ∀ {A B : Sheaf J (Type w)},
      Functor.OplaxMonoidal.δ f.L A B ≫ CartesianMonoidalCategory.fst (f.L.obj A) (f.L.obj B) =
        f.L.map (CartesianMonoidalCategory.fst A B) := by
    intro A B; simp
  have hδsnd : ∀ {A B : Sheaf J (Type w)},
      Functor.OplaxMonoidal.δ f.L A B ≫ CartesianMonoidalCategory.snd (f.L.obj A) (f.L.obj B) =
        f.L.map (CartesianMonoidalCategory.snd A B) := by
    intro A B; simp
  have key4 : CartesianMonoidalCategory.lift
        (pullback.fst (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M₁).inv)
        (pullback.snd (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q) ≫
        ((overTransportForgetModuleInverseImageIso f R M₁).hom ⊗ₘ overTransportQ f p) ≫
        Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) =
      pullback.fst (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q := by
    apply (cancel_mono (Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))).mp
    simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, hδfst,
        CartesianMonoidalCategory.tensorHom_fst_assoc, CartesianMonoidalCategory.tensorHom_fst,
        Iso.inv_hom_id, Iso.inv_hom_id_assoc,
        Category.comp_id, CartesianMonoidalCategory.lift_fst]
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd_assoc, hδsnd,
        CartesianMonoidalCategory.tensorHom_snd_assoc, CartesianMonoidalCategory.tensorHom_snd,
        Category.id_comp, Category.comp_id, CartesianMonoidalCategory.lift_snd]
      exact pullback.condition.symm
  apply Over.OverMorphism.ext
  show pullback.lift (pullback.fst (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q ≫ f.L.map
        (CartesianMonoidalCategory.lift (overTransportSheafMap α)
          (CartesianMonoidalCategory.snd _ _))) (pullback.snd (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q)
      (by simp only [Category.assoc, ← f.L.map_comp, CartesianMonoidalCategory.lift_snd]
          exact pullback.condition) ≫
      CartesianMonoidalCategory.lift
        (pullback.fst (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₂) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M₂) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M₂).inv)
        (pullback.snd (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₂) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q) =
    CartesianMonoidalCategory.lift
        (pullback.fst (f.L.map (CartesianMonoidalCategory.snd _ _)) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M₁).inv)
        (pullback.snd (f.L.map (CartesianMonoidalCategory.snd _ _)) q) ≫
      CartesianMonoidalCategory.lift (overTransportSheafMapLq' f R p α)
        (CartesianMonoidalCategory.snd _ _)
  apply CartesianMonoidalCategory.hom_ext
  · calc (pullback.lift (pullback.fst (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q ≫ f.L.map
          (CartesianMonoidalCategory.lift (overTransportSheafMap α)
            (CartesianMonoidalCategory.snd _ _))) (pullback.snd (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q)
        (by simp only [Category.assoc, ← f.L.map_comp, CartesianMonoidalCategory.lift_snd]
            exact pullback.condition) ≫
        CartesianMonoidalCategory.lift
          (pullback.fst (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₂) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M₂) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M₂).inv)
          (pullback.snd (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₂) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q)) ≫
        CartesianMonoidalCategory.fst _ _
      = pullback.fst (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q ≫
          f.L.map (overTransportSheafMap α) ≫
          (overTransportForgetModuleInverseImageIso f R M₂).inv := by
          simp only [Category.assoc, pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_fst_assoc, ← f.L.map_comp, CartesianMonoidalCategory.lift_fst, reassoc_of% hδfst]
          rw [← Category.assoc (f.L.map _) (f.L.map _) _, ← f.L.map_comp, CartesianMonoidalCategory.lift_fst]
      _ = (CartesianMonoidalCategory.lift
          (pullback.fst (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M₁).inv)
          (pullback.snd (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q) ≫
          CartesianMonoidalCategory.lift (overTransportSheafMapLq' f R p α)
            (CartesianMonoidalCategory.snd _ _)) ≫ CartesianMonoidalCategory.fst _ _ := by
        simp only [Category.assoc, CartesianMonoidalCategory.lift_fst_assoc,
          CartesianMonoidalCategory.lift_fst, overTransportSheafMapLq', overTransportSheafMapLq,
          MonoidalCategory.tensorHom_comp_tensorHom]
        change pullback.fst (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q ≫
            f.L.map (overTransportSheafMap α) ≫
            (overTransportForgetModuleInverseImageIso f R M₂).inv =
          CartesianMonoidalCategory.lift
              (pullback.fst (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q ≫ Functor.OplaxMonoidal.δ f.L ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫ CartesianMonoidalCategory.fst _ _ ≫ (overTransportForgetModuleInverseImageIso f R M₁).inv)
              (pullback.snd (f.L.map (CartesianMonoidalCategory.snd ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) q) ≫
            ((overTransportForgetModuleInverseImageIso f R M₁).hom ⊗ₘ overTransportQ f p) ≫
            (Functor.LaxMonoidal.μ f.L ((overTransportForgetType (ringCatSheaf R)).obj M₁) ((presheafToSheaf J (Type w)).obj (yoneda.obj X)) ≫
              f.L.map (overTransportSheafMap α)) ≫
            (overTransportForgetModuleInverseImageIso f R M₂).inv
        simp only [Category.assoc]
        erw [reassoc_of% key4] <;> rfl
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd_assoc,
      CartesianMonoidalCategory.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd,
      Category.id_comp]


private noncomputable def overTransportOverIso (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (Over.pullback (overTransportQ f p)).obj
        ((Over.post f.L).obj
          ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).obj
            ((overTransportForgetType ((ringCatSheaf R).over X)).obj (M.over X)))) ≅
      (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := Y) K).obj
        ((overTransportForgetType ((ringCatSheaf ((ringedInverseImage f).obj R)).over Y)).obj
          (((moduleInverseImage f R).obj M).over Y)) :=
  ((Over.pullback (overTransportQ f p)).mapIso ((Over.post f.L).mapIso
      (overTransportObjIso M))) ≪≫
    (overTransportPullbackProductIso f p M) ≪≫
      (overTransportObjIso ((moduleInverseImage f R).obj M)).symm

private noncomputable def overTransportPhiObjIso (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (overTransportPhiType f p).obj
        ((overTransportForgetType ((ringCatSheaf R).over X)).obj (M.over X)) ≅
      (overTransportForgetType ((ringCatSheaf ((ringedInverseImage f).obj R)).over Y)).obj
        (((moduleInverseImage f R).obj M).over Y) :=
  (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).inverse.mapIso (overTransportOverIso f R p M) ≪≫
    (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).unitIso.symm.app _

private lemma overTransportPhiObjIso_functorHom (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).functor.map
        (overTransportPhiObjIso f R p M).hom =
      (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).counitIso.hom.app
          ((Over.pullback (overTransportQ f p)).obj ((Over.post f.L).obj
            ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).obj
              ((overTransportForgetType ((ringCatSheaf R).over X)).obj (M.over X))))) ≫
        (overTransportOverIso f R p M).hom := by
  have hΦinv : ∀ A : Sheaf (K.over Y) (Type w),
      (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).functor.map
          ((Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).unitIso.inv.app A) =
        (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).counitIso.hom.app
          ((Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).functor.obj A) := by
    intro A
    apply (cancel_epi ((Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).functor.map
      ((Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).unitIso.hom.app A))).mp
    rw [← Functor.map_comp]
    have h1 : (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).unitIso.hom.app A ≫
        (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).unitIso.inv.app A = 𝟙 _ := by simp
    rw [h1, Functor.map_id]
    exact ((Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).functor_unitIso_comp A).symm
  have hhom : (overTransportPhiObjIso f R p M).hom =
      (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).inverse.map (overTransportOverIso f R p M).hom ≫
        (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).unitIso.inv.app _ := rfl
  rw [hhom]
  erw [Functor.map_comp, hΦinv]
  exact (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).counitIso.hom.naturality (overTransportOverIso f R p M).hom

private lemma overTransportPhiObjIso_map (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X) :
    (overTransportPhiType f p).map
        ((overTransportForgetType ((ringCatSheaf R).over X)).map α) ≫
        (overTransportPhiObjIso f R p M₂).hom =
      (overTransportPhiObjIso f R p M₁).hom ≫
        (overTransportForgetType ((ringCatSheaf ((ringedInverseImage f).obj R)).over Y)).map
          (overTransportMap f R p α) := by
  have hnat : (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).functor.map
        ((overTransportPhiType f p).map
          ((overTransportForgetType ((ringCatSheaf R).over X)).map α)) ≫
        (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).counitIso.hom.app
          ((Over.pullback (overTransportQ f p)).obj ((Over.post f.L).obj
            ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).obj
              ((overTransportForgetType ((ringCatSheaf R).over X)).obj (M₂.over X))))) =
      (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).counitIso.hom.app
          ((Over.pullback (overTransportQ f p)).obj ((Over.post f.L).obj
            ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).obj
              ((overTransportForgetType ((ringCatSheaf R).over X)).obj (M₁.over X))))) ≫
        (Over.pullback (overTransportQ f p)).map ((Over.post f.L).map
          ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).map
            ((overTransportForgetType ((ringCatSheaf R).over X)).map α))) :=
    (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).counitIso.hom.naturality ((Over.pullback (overTransportQ f p)).map ((Over.post f.L).map ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).map ((overTransportForgetType ((ringCatSheaf R).over X)).map α))))
  have hX : (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).map
        ((overTransportForgetType ((ringCatSheaf R).over X)).map α) ≫
        (overTransportObjIso (X := X) M₂).hom =
      (overTransportObjIso (X := X) M₁).hom ≫
        @Over.homMk _ _ _ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj (((SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₁))) ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj (((SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₂))) (CartesianMonoidalCategory.lift (overTransportSheafMap α)
          (CartesianMonoidalCategory.snd _ _)) (CartesianMonoidalCategory.lift_snd _ _) := by
    apply (cancel_epi (overTransportObjIso M₁).inv).mp
    conv_rhs => rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    exact overTransportObjIso_map α
  have hY : (overTransportObjIso (X := Y) ((moduleInverseImage f R).obj M₁)).inv ≫
        (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := Y) K).map
          ((overTransportForgetType ((ringCatSheaf ((ringedInverseImage f).obj R)).over Y)).map
            (overTransportMap f R p α)) =
      Over.homMk (CartesianMonoidalCategory.lift
          (overTransportSheafMap (overTransportMap f R p α))
          (CartesianMonoidalCategory.snd _ _)) (CartesianMonoidalCategory.lift_snd _ _) ≫
        (overTransportObjIso (X := Y) ((moduleInverseImage f R).obj M₂)).inv := by
    apply (cancel_mono (overTransportObjIso (X := Y) ((moduleInverseImage f R).obj M₂)).hom).mp
    conv_rhs => rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    conv_lhs => rw [Category.assoc]
    exact overTransportObjIso_map (overTransportMap f R p α)
  have hover : (Over.pullback (overTransportQ f p)).map ((Over.post f.L).map
        ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).map
          ((overTransportForgetType ((ringCatSheaf R).over X)).map α))) ≫
      (overTransportOverIso f R p M₂).hom =
    (overTransportOverIso f R p M₁).hom ≫
      (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).functor.map
        ((overTransportForgetType ((ringCatSheaf ((ringedInverseImage f).obj R)).over Y)).map
          (overTransportMap f R p α)) := by
    simp only [Stacks.CategoryTheory.OverShriek.sheafEquivalence_functor]
    calc (Over.pullback (overTransportQ f p)).map ((Over.post f.L).map
              ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).map
                ((overTransportForgetType ((ringCatSheaf R).over X)).map α))) ≫
            (overTransportOverIso f R p M₂).hom
          = (Over.pullback (overTransportQ f p)).map ((Over.post f.L).map
                (overTransportObjIso M₁).hom) ≫
              (Over.pullback (overTransportQ f p)).map ((Over.post f.L).map
                (@Over.homMk _ _ _ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj (((SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₁))) ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj (((SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₂))) (CartesianMonoidalCategory.lift (overTransportSheafMap α)
                  (CartesianMonoidalCategory.snd _ _)) (CartesianMonoidalCategory.lift_snd _ _))) ≫
              (overTransportPullbackProductIso f p M₂).hom ≫
              (overTransportObjIso (X := Y) ((moduleInverseImage f R).obj M₂)).inv := by
            have hstep : (Over.pullback (overTransportQ f p)).map ((Over.post f.L).map
                  ((Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := X) J).map
                    ((overTransportForgetType ((ringCatSheaf R).over X)).map α))) ≫
                (Over.pullback (overTransportQ f p)).map ((Over.post f.L).map
                  (overTransportObjIso M₂).hom) =
              (Over.pullback (overTransportQ f p)).map ((Over.post f.L).map
                  (overTransportObjIso M₁).hom) ≫
                (Over.pullback (overTransportQ f p)).map ((Over.post f.L).map
                  (@Over.homMk _ _ _ ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj (((SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₁))) ((toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj (((SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M₂))) (CartesianMonoidalCategory.lift (overTransportSheafMap α)
                    (CartesianMonoidalCategory.snd _ _)) (CartesianMonoidalCategory.lift_snd _ _))) := by
              rw [← Functor.map_comp, ← Functor.map_comp, hX, Functor.map_comp, Functor.map_comp]
            exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hstep).trans (Category.assoc _ _ _))
      _ = (Over.pullback (overTransportQ f p)).map ((Over.post f.L).map
                (overTransportObjIso M₁).hom) ≫
              (overTransportPullbackProductIso f p M₁).hom ≫
              @Over.homMk _ _ _ ((toOver ((presheafToSheaf K (Type w)).obj (yoneda.obj Y))).obj ((overTransportForgetType (ringCatSheaf ((ringedInverseImage f).obj R))).obj ((moduleInverseImage f R).obj M₁))) ((toOver ((presheafToSheaf K (Type w)).obj (yoneda.obj Y))).obj ((overTransportForgetType (ringCatSheaf ((ringedInverseImage f).obj R))).obj ((moduleInverseImage f R).obj M₂))) (CartesianMonoidalCategory.lift (overTransportSheafMapLq' f R p α)
                (CartesianMonoidalCategory.snd _ _)) (CartesianMonoidalCategory.lift_snd _ _) ≫
              (overTransportObjIso (X := Y) ((moduleInverseImage f R).obj M₂)).inv := by
            have hn := overTransportPullbackProductIso_natural f p α
            erw [reassoc_of% hn] <;> rfl
      _ = (overTransportOverIso f R p M₁).hom ≫
              (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := Y) K).map
                ((overTransportForgetType ((ringCatSheaf ((ringedInverseImage f).obj R)).over Y)).map
                  (overTransportMap f R p α)) := by
            rw [overTransportSheafMapLq'_eq]
            simp only [overTransportOverIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
              Category.assoc]
            erw [← hY]

  apply (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).functor.map_injective
  exact (Functor.map_comp _ _ _).trans
    ((congrArg (fun t => _ ≫ t) (overTransportPhiObjIso_functorHom f R p M₂)).trans
    ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hnat).trans
    ((Category.assoc _ _ _).trans
    ((congrArg (fun t => _ ≫ t) hover).trans
    ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (overTransportPhiObjIso_functorHom f R p M₁).symm).trans
    (Functor.map_comp _ _ _).symm)))))))

private noncomputable def overTransportPhiAdd (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y)) :
    Sheaf (J.over X) AddCommGrpCat.{w} ⥤ Sheaf (K.over Y) AddCommGrpCat.{w} := by
  letI : CartesianMonoidalCategory (Sheaf (J.over X) (Type w)) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory (Sheaf (J.over X) (Type w)) :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : CartesianMonoidalCategory (Sheaf (K.over Y) (Type w)) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory (Sheaf (K.over Y) (Type w)) :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : CartesianMonoidalCategory
      (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) :=
    Over.cartesianMonoidalCategory _
  letI : @BraidedCategory (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : CartesianMonoidalCategory (Sheaf (J.over X) (Type w)) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory (Sheaf (J.over X) (Type w)) :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : CartesianMonoidalCategory (Sheaf (K.over Y) (Type w)) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory (Sheaf (K.over Y) (Type w)) :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : CartesianMonoidalCategory
      (Over (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) :=
    Over.cartesianMonoidalCategory _
  letI : @BraidedCategory (Over (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : CartesianMonoidalCategory (Sheaf (J.over X) (Type w)) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory (Sheaf (J.over X) (Type w)) :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : CartesianMonoidalCategory (Sheaf (K.over Y) (Type w)) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory (Sheaf (K.over Y) (Type w)) :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : CartesianMonoidalCategory
      (Over ((presheafToSheaf K (Type w)).obj (yoneda.obj Y))) :=
    Over.cartesianMonoidalCategory _
  letI : @BraidedCategory (Over ((presheafToSheaf K (Type w)).obj (yoneda.obj Y))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  letI : (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := X) J).functor.Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := X) J).inverse.Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).functor.Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).inverse.Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (Over.pullback (overTransportQ f p)).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (Over.post (X := (presheafToSheaf J (Type w)).obj (yoneda.obj X)) f.L).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  exact (Stacks.CategoryTheory.Sites.AbelianSheaf.equivalence (J.over X)).functor ⋙
    (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := X) J).functor.mapCommGrp ⋙
    (Over.post f.L).mapCommGrp ⋙
    (Over.pullback (overTransportQ f p)).mapCommGrp ⋙
    (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).inverse.mapCommGrp ⋙
    (Stacks.CategoryTheory.Sites.AbelianSheaf.equivalence (K.over Y)).inverse


private lemma overTransportPhiAdd_preservesFiniteColimits (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y)) :
    PreservesFiniteColimits (overTransportPhiAdd f R p) := by
  letI : CartesianMonoidalCategory (Sheaf (J.over X) (Type w)) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory (Sheaf (J.over X) (Type w)) :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : CartesianMonoidalCategory (Sheaf (K.over Y) (Type w)) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory (Sheaf (K.over Y) (Type w)) :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : CartesianMonoidalCategory
      (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) :=
    Over.cartesianMonoidalCategory _
  letI : @BraidedCategory (Over ((presheafToSheaf J (Type w)).obj (yoneda.obj X))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : CartesianMonoidalCategory
      (Over (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) :=
    Over.cartesianMonoidalCategory _
  letI : @BraidedCategory (Over (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X)))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : CartesianMonoidalCategory
      (Over ((presheafToSheaf K (Type w)).obj (yoneda.obj Y))) :=
    Over.cartesianMonoidalCategory _
  letI : @BraidedCategory (Over ((presheafToSheaf K (Type w)).obj (yoneda.obj Y))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  letI : (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := X) J).functor.Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := X) J).inverse.Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).functor.Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).inverse.Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (Over.pullback (overTransportQ f p)).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (Over.post (X := (presheafToSheaf J (Type w)).obj (yoneda.obj X)) f.L).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  haveI : ((Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := X) J).functor.mapCommGrp).IsLeftAdjoint :=
    (Adjunction.mapCommGrp (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := X) J).toAdjunction).isLeftAdjoint
  haveI : ((Over.post (X := (presheafToSheaf J (Type w)).obj (yoneda.obj X)) f.L).mapCommGrp).IsLeftAdjoint := by
    haveI : (Over.post (X := (presheafToSheaf J (Type w)).obj (yoneda.obj X)) f.L).IsLeftAdjoint :=
      (Over.postAdjunctionLeft (X := (presheafToSheaf J (Type w)).obj (yoneda.obj X)) f.adj).isLeftAdjoint
    letI : (Over.post (X := (presheafToSheaf J (Type w)).obj (yoneda.obj X)) f.L).rightAdjoint.Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    exact (Adjunction.mapCommGrp
      (Adjunction.ofIsLeftAdjoint (Over.post (X := (presheafToSheaf J (Type w)).obj (yoneda.obj X)) f.L))).isLeftAdjoint
  haveI : ((Over.pullback (overTransportQ f p)).mapCommGrp).IsLeftAdjoint := by
    letI : (Over.pullback (overTransportQ f p)).rightAdjoint.Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    exact (Adjunction.mapCommGrp
      (Adjunction.ofIsLeftAdjoint (Over.pullback (overTransportQ f p)))).isLeftAdjoint
  letI : (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).symm.functor.Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).symm.inverse.Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  haveI : ((Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).inverse.mapCommGrp).IsLeftAdjoint :=
    (Adjunction.mapCommGrp (Stacks.CategoryTheory.OverShriek.sheafEquivalence (U := Y) K).symm.toAdjunction).isLeftAdjoint
  unfold overTransportPhiAdd
  infer_instance

@[blueprint "module_inverse_image_over_map_transport_exists"]
theorem moduleInverseImage_over_mapTransport_exists
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y)) :
    (∀ {M : SheafOfModules.{w} (ringCatSheaf R)},
      overTransportMap f R p (𝟙 (M.over X)) = 𝟙 _) ∧
    (∀ {M₁ M₂ M₃ : SheafOfModules.{w} (ringCatSheaf R)}
      (α : M₁.over X ⟶ M₂.over X) (β : M₂.over X ⟶ M₃.over X),
      overTransportMap f R p (α ≫ β) =
        overTransportMap f R p α ≫ overTransportMap f R p β) ∧
    (∀ {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)},
      overTransportMap f R p (0 : M₁.over X ⟶ M₂.over X) = 0) :=
  ⟨fun {M} => overTransportMap_id f R p, fun α β => overTransportMap_comp f R p α β,
    fun {M₁ M₂} => overTransportMap_zero f R p⟩

@[blueprint "CategoryTheory.Sheaf.overTransportMap_equalizerComparison"]
theorem overTransportMap_equalizerComparison
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w}) {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y)) :
    ∃ (U : SheafOfModules.{w} ((ringCatSheaf R).over X) ⥤ Sheaf (K.over Y) (Type w))
      (V : SheafOfModules.{w} ((ringCatSheaf ((ringedInverseImage f).obj R)).over Y) ⥤
        Sheaf (K.over Y) (Type w))
      (e : ∀ M : SheafOfModules.{w} (ringCatSheaf R),
        U.obj (M.over X) ≅ V.obj (((moduleInverseImage f R).obj M).over Y)),
      PreservesLimitsOfShape WalkingParallelPair U ∧
      PreservesLimitsOfShape WalkingParallelPair V ∧
      U.PreservesEpimorphisms ∧ V.ReflectsEpimorphisms ∧
      ∀ {M₁ M₂ : SheafOfModules.{w} (ringCatSheaf R)} (α : M₁.over X ⟶ M₂.over X),
        U.map α ≫ (e M₂).hom =
          (e M₁).hom ≫ V.map (overTransportMap f R p α) := by
  haveI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  haveI : PreservesLimitsOfShape WalkingParallelPair
      (Over.post (X := (presheafToSheaf J (Type w)).obj (yoneda.obj X)) f.L) :=
    inferInstance
  haveI : (sheafCompose (J.over X) (forget AddCommGrpCat.{w})).PreservesEpimorphisms :=
    Sheaf.preservesEpimorphisms_sheafCompose_forget (J.over X)
  refine ⟨overTransportForgetType ((ringCatSheaf R).over X) ⋙ overTransportPhiType f p,
    overTransportForgetType ((ringCatSheaf ((ringedInverseImage f).obj R)).over Y),
    fun M => overTransportPhiObjIso f R p M, ?_, ?_, ?_, ?_, ?_⟩
  · haveI : PreservesLimitsOfShape WalkingParallelPair (overTransportPhiType f p) := by
      unfold overTransportPhiType
      infer_instance
    infer_instance
  · infer_instance
  · haveI := overTransportPhiType_preservesFiniteColimits f p
    infer_instance
  · infer_instance
  · intro M₁ M₂ α
    exact overTransportPhiObjIso_map f R p α

end CategoryTheory.Sheaf
