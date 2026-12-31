module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_presheaf_of_tensor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.sheafification_transport_of_pointwise_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.restrict_scalars_tensor_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import Mathlib.CategoryTheory.Triangulated.Adjunction

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

section Helpers

variable {Y : StackInGroupoids.{u}}

/-- The small étale restriction of `F` identifies with the sheafification of its étale
restriction presheaf along the canonical morphism from the ring-valued structure presheaf to
the underlying presheaf of the structure sheaf. -/
private theorem toEtale_iso_sheafification (F : StackFiniteLocallyFreeModule Y) :
    Nonempty (stackFiniteLocallyFree_toEtale F ≅
      (PresheafOfModules.sheafification
        (CategoryTheory.toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u + 1}))).obj
        (stackFiniteLocallyFree_etalePresheaf F.carrier)) := by
  let R := structureSheaf Y.toSchPseudofunctor
  let R₀ := structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u + 1}
  let J := etaleTopology Y.toSchPseudofunctor
  let α : R₀ ⟶ R.obj := CategoryTheory.toSheafify J R₀
  haveI hInj : Presheaf.IsLocallyInjective J α :=
    Presheaf.isLocallyInjective_toSheafify' (J := J) (D := RingCat.{u + 1}) R₀
  haveI hSurj : Presheaf.IsLocallySurjective J α :=
    Presheaf.isLocallySurjective_toSheafify' (J := J) (D := RingCat.{u + 1}) R₀
  have hInjI : Presheaf.IsLocallyInjective J (𝟙 R.obj) :=
    ⟨fun x y h => by
      have hxy : x = y := h
      subst hxy
      have htop : Presheaf.equalizerSieve (F := R.obj) x x = ⊤ := by
        ext W g; simp [Presheaf.equalizerSieve]
      rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
  have hSurjI : Presheaf.IsLocallySurjective J (𝟙 R.obj) :=
    ⟨fun s => by
      have htop : Presheaf.imageSieve (𝟙 R.obj) s = ⊤ := by
        ext W g; simp [Presheaf.imageSieve]
      rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
  let adj₁ := PresheafOfModules.sheafificationAdjunction α
  let adj₂ := (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 _) α).comp
    (@PresheafOfModules.sheafificationAdjunction _ _ J R.obj R (𝟙 R.obj)
      hInjI hSurjI _ _)
  exact ⟨((adj₁.leftAdjointUniq (adj₂.ofNatIsoRight (Iso.refl _))).app
    (stackFiniteLocallyFree_etalePresheaf F.carrier)).symm⟩

end Helpers

/-- Small étale restriction preserves tensor products of Cartesian finite locally free modules on
a Deligne–Mumford stack, after transporting scalars across `structureSheafComparison`. -/
@[blueprint "stack_finite_locally_free_to_etale_tensor"]
theorem stackFiniteLocallyFree_toEtale_tensor
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (M N : StackFiniteLocallyFreeModule Y) :
    let toComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom
    let fromComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv
    Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_tensor M N) ≅
      fromComm.obj (TauCeti.SheafOfModules.tensorProduct
        (structureSheafCommRing Y.toSchPseudofunctor)
        (toComm.obj (stackFiniteLocallyFree_toEtale M))
        (toComm.obj (stackFiniteLocallyFree_toEtale N)))) := by
  intro toComm fromComm
  obtain ⟨hSheafTensor⟩ :=
    toEtale_iso_sheafification (Y := Y) (stackFiniteLocallyFree_tensor M N)
  obtain ⟨hSheafM⟩ := toEtale_iso_sheafification (Y := Y) M
  obtain ⟨hSheafN⟩ := toEtale_iso_sheafification (Y := Y) N
  let J := etaleTopology Y.toSchPseudofunctor
  let C₀ := structurePresheaf Y.toSchPseudofunctor
  let C := structureSheafCommRing Y.toSchPseudofunctor
  let R₀ := C₀ ⋙ forget₂ CommRingCat RingCat.{u + 1}
  let e := structureSheafComparison Y
  have hR₀Sheaf : Presheaf.IsSheaf J R₀ := structurePresheaf_isSheaf Y
  let ψ : R₀ ≅ (structureSheaf Y.toSchPseudofunctor).obj :=
    CategoryTheory.isoSheafify J hR₀Sheaf
  let ePres := (sheafToPresheaf J RingCat.{u + 1}).mapIso e
  let γ := ePres.hom ≫ ψ.inv
  let γIso : (C.obj ⋙ forget₂ CommRingCat RingCat.{u + 1}) ≅ R₀ := ePres ≪≫ ψ.symm
  have hγIso : γ = γIso.hom := rfl
  have hγ : ∀ V : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ, IsIso (γ.app V) := by
    intro V
    rw [hγIso]
    infer_instance
  obtain ⟨hSTensor⟩ :=
    stackFiniteLocallyFree_etalePresheaf_tensor (Y := Y) M N
      (S := TauCeti.SheafOfModules.ringCatSheaf C) γIso
  have hD : ∀ F : StackFiniteLocallyFreeModule Y,
      Nonempty (((PresheafOfModules.sheafification ψ.hom).obj
        (stackFiniteLocallyFree_etalePresheaf F.carrier)).val ≅
        (PresheafOfModules.restrictScalars ψ.inv).obj
          (stackFiniteLocallyFree_etalePresheaf F.carrier)) := by
    intro F
    haveI : Presheaf.IsLocallyInjective J ψ.hom :=
      Presheaf.isLocallyInjective_toSheafify' (J := J) (D := RingCat.{u + 1}) R₀
    haveI : Presheaf.IsLocallySurjective J ψ.hom :=
      Presheaf.isLocallySurjective_toSheafify' (J := J) (D := RingCat.{u + 1}) R₀
    obtain ⟨hDval, _⟩ := sheafificationVal_iso_restrictScalars_of_pointwiseIso ψ
      (stackFiniteLocallyFree_etalePresheaf F.carrier)
      (stackFiniteLocallyFree_etalePresheaf_isSheaf F.carrier)
    exact ⟨hDval⟩
  have hComp : ∀ (Q : PresheafOfModules.{u + 1} R₀),
      ((PresheafOfModules.restrictScalars ePres.hom).obj
        ((PresheafOfModules.restrictScalars ψ.inv).obj Q) ≅
      (PresheafOfModules.restrictScalars γ).obj Q) := by
    intro Q
    exact PresheafOfModules.isoMk
      (fun X => (ModuleCat.restrictScalarsComp'App
        (ePres.hom.app X).hom (ψ.inv.app X).hom (γ.app X).hom rfl (Q.obj X)).symm)
      (by cat_disch)
  have hTrans : ∀ F : StackFiniteLocallyFreeModule Y,
      Nonempty (((toComm.obj ((PresheafOfModules.sheafification ψ.hom).obj
        (stackFiniteLocallyFree_etalePresheaf F.carrier))).val ≅
      (PresheafOfModules.restrictScalars γ).obj
        (stackFiniteLocallyFree_etalePresheaf F.carrier))) := by
    intro F
    obtain ⟨hDval⟩ := hD F
    refine ⟨?_⟩
    show (((PresheafOfModules.restrictScalars ePres.hom).obj
        (((PresheafOfModules.sheafification ψ.hom).obj
          (stackFiniteLocallyFree_etalePresheaf F.carrier)).val)) ≅
      (PresheafOfModules.restrictScalars γ).obj
        (stackFiniteLocallyFree_etalePresheaf F.carrier))
    exact ((PresheafOfModules.restrictScalars ePres.hom).mapIso hDval) ≪≫ (hComp _)
  have hVal : ∀ F : StackFiniteLocallyFreeModule Y,
      Nonempty (((toComm.obj (stackFiniteLocallyFree_toEtale F)).val ≅
      (PresheafOfModules.restrictScalars γ).obj
        (stackFiniteLocallyFree_etalePresheaf F.carrier))) := by
    intro F
    obtain ⟨hSF⟩ := toEtale_iso_sheafification (Y := Y) F
    obtain ⟨hTF⟩ := hTrans F
    refine ⟨?_⟩
    show (((toComm.obj (stackFiniteLocallyFree_toEtale F)).val ≅
      (PresheafOfModules.restrictScalars γ).obj
        (stackFiniteLocallyFree_etalePresheaf F.carrier)))
    exact ((SheafOfModules.forget _).mapIso (toComm.mapIso hSF)) ≪≫ hTF
  obtain ⟨hC⟩ := restrictScalars_pointwiseIso_tensorPresheaf
    (RC := C₀) (SC := C.obj) γ hγ
    (stackFiniteLocallyFree_etalePresheaf M.carrier)
    (stackFiniteLocallyFree_etalePresheaf N.carrier)
  have hSheafFix : Nonempty (((PresheafOfModules.sheafification
      (CategoryTheory.CategoryStruct.id
        (TauCeti.SheafOfModules.ringCatSheaf C).obj)).obj
      ((PresheafOfModules.restrictScalars γ).obj
        (stackFiniteLocallyFree_etalePresheaf
          (stackFiniteLocallyFree_tensor M N).carrier))).val ≅
    (PresheafOfModules.restrictScalars γ).obj
      (stackFiniteLocallyFree_etalePresheaf
        (stackFiniteLocallyFree_tensor M N).carrier)) := by
    haveI hInj : Presheaf.IsLocallyInjective J
        (CategoryTheory.CategoryStruct.id
          (TauCeti.SheafOfModules.ringCatSheaf C).obj) :=
      ⟨fun x y h => by
        have hxy : x = y := h
        subst hxy
        have htop : Presheaf.equalizerSieve
            (F := (TauCeti.SheafOfModules.ringCatSheaf C).obj) x x = ⊤ := by
          ext W g; simp [Presheaf.equalizerSieve]
        rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
    haveI hSurj : Presheaf.IsLocallySurjective J
        (CategoryTheory.CategoryStruct.id
          (TauCeti.SheafOfModules.ringCatSheaf C).obj) :=
      ⟨fun s => by
        have htop : Presheaf.imageSieve
            (CategoryTheory.CategoryStruct.id
              (TauCeti.SheafOfModules.ringCatSheaf C).obj) s = ⊤ := by
          ext W g; simp [Presheaf.imageSieve]
        rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
    obtain ⟨hD⟩ :=
      sheafificationVal_iso_restrictScalars_of_pointwiseIso
        (S := TauCeti.SheafOfModules.ringCatSheaf C) (Iso.refl _)
        ((PresheafOfModules.restrictScalars γ).obj
          (stackFiniteLocallyFree_etalePresheaf
            (stackFiniteLocallyFree_tensor M N).carrier))
        (stackFiniteLocallyFree_etalePresheaf_isSheaf
          (stackFiniteLocallyFree_tensor M N).carrier)
    exact ⟨hD ≪≫ (Iso.refl _)⟩
  have hPsh : ((PresheafOfModules.sheafification
        (CategoryTheory.CategoryStruct.id
          (TauCeti.SheafOfModules.ringCatSheaf C).obj)).obj
        ((toComm.obj (stackFiniteLocallyFree_toEtale M)).val ⊗
          (toComm.obj (stackFiniteLocallyFree_toEtale N)).val) ≅
      (PresheafOfModules.sheafification
        (CategoryTheory.CategoryStruct.id
          (TauCeti.SheafOfModules.ringCatSheaf C).obj)).obj
        ((PresheafOfModules.restrictScalars γ).obj
          (stackFiniteLocallyFree_etalePresheaf
            (stackFiniteLocallyFree_tensor M N).carrier))) :=
    ((PresheafOfModules.sheafification _).mapIso
      (MonoidalCategory.tensorIso (Classical.choice (hVal M))
        (Classical.choice (hVal N)))) ≪≫
      ((PresheafOfModules.sheafification _).mapIso hC.symm) ≪≫
      hSTensor.symm
  have hTensorVal : (TauCeti.SheafOfModules.tensorProduct C
        (toComm.obj (stackFiniteLocallyFree_toEtale M))
        (toComm.obj (stackFiniteLocallyFree_toEtale N))).val ≅
      (PresheafOfModules.restrictScalars γ).obj
        (stackFiniteLocallyFree_etalePresheaf
          (stackFiniteLocallyFree_tensor M N).carrier) := by
    simp only [TauCeti.SheafOfModules.tensorProduct_val]
    exact ((SheafOfModules.forget _).mapIso hPsh) ≪≫
        (Classical.choice hSheafFix)
  have hComm : toComm.obj (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_tensor M N)) ≅
      TauCeti.SheafOfModules.tensorProduct C
        (toComm.obj (stackFiniteLocallyFree_toEtale M))
        (toComm.obj (stackFiniteLocallyFree_toEtale N)) :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso
      ((Classical.choice
        (hVal (stackFiniteLocallyFree_tensor M N))) ≪≫ hTensorVal.symm)
  exact ⟨(sheafRestrictEquiv e).unitIso.app _ ≪≫ (fromComm.mapIso hComm)⟩

end HodgeAtoms.Stack
