module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

universe u₁ u₂ v

variable {C : Type u₁} [Category.{u₂} C] {J : GrothendieckTopology C}

/-- If `ψ` is an isomorphism from a presheaf of rings `R₀` to the underlying presheaf of rings
of a sheaf `S`, then the sheafification of a sheaf of abelian-group presheaves of `R₀`-modules,
viewed as an `S`-module presheaf, is isomorphic to the module presheaf with scalars transported
along `ψ.inv`; the inverse comparison transports back to the sheafification unit. -/
@[blueprint "sheafification_val_iso_restrictScalars_of_pointwise_iso"]
theorem sheafificationVal_iso_restrictScalars_of_pointwiseIso
    {R₀ : Cᵒᵖ ⥤ RingCat.{v}} {S : Sheaf J RingCat.{v}} (ψ : R₀ ≅ S.obj)
    [J.WEqualsLocallyBijective AddCommGrpCat.{v}] [HasWeakSheafify J AddCommGrpCat.{v}]
    (P : PresheafOfModules.{v} R₀) (hP : Presheaf.IsSheaf J P.presheaf) :
    ∃ e : ((PresheafOfModules.sheafification ψ.hom).obj P).val ≅
        (PresheafOfModules.restrictScalars ψ.inv).obj P,
      (PresheafOfModules.toPresheaf R₀).map
        ((PresheafOfModules.restrictScalars ψ.hom).map e.inv) =
        CategoryTheory.toSheafify J P.presheaf := by
  let η := (PresheafOfModules.sheafificationAdjunction ψ.hom).unit.app P
  let B := (PresheafOfModules.restrictScalars ψ.inv).obj P
  let A := ((PresheafOfModules.sheafification ψ.hom).obj P).val
  let eInvApp := fun X =>
    let eX := CategoryTheory.Iso.ringCatIsoToRingEquiv (ψ.app X)
    let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv eX
    E.inverse.map (η.app X) ≫ (E.unitIso.app (A.obj X)).inv
  have heInvApp_apply (X) (x : B.obj X) : eInvApp X x = η.app X x := by
    rfl
  let eInv : B ⟶ A :=
    { app := eInvApp
      naturality := by
        intro X Y f
        ext x
        change η.app Y (P.map f x) = A.map f (η.app X x)
        exact PresheafOfModules.naturality_apply η f x }
  have hmap : (PresheafOfModules.toPresheaf S.obj).map eInv =
      CategoryTheory.toSheafify J P.presheaf := by
    rw [← PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app ψ.hom P]
    ext X x
    change eInvApp X x = η.app X x
    exact heInvApp_apply X x
  haveI : IsIso (CategoryTheory.toSheafify J P.presheaf) :=
    CategoryTheory.isIso_toSheafify J hP
  have hmonoTo : Mono (CategoryTheory.toSheafify J P.presheaf) := by
    let t := CategoryTheory.toSheafify J P.presheaf
    refine ⟨fun {Z} g h hgh ↦ ?_⟩
    calc
      g = g ≫ (t ≫ inv t) := by rw [IsIso.hom_inv_id]; simp
      _ = (g ≫ t) ≫ inv t := by rw [Category.assoc]
      _ = (h ≫ t) ≫ inv t := by rw [hgh]
      _ = h ≫ (t ≫ inv t) := by rw [Category.assoc]
      _ = h := by rw [IsIso.hom_inv_id]; simp
  have hepiTo : Epi (CategoryTheory.toSheafify J P.presheaf) := by
    let t := CategoryTheory.toSheafify J P.presheaf
    refine ⟨fun {Z} g h hgh ↦ ?_⟩
    calc
      g = (inv t ≫ t) ≫ g := by rw [IsIso.inv_hom_id]; simp
      _ = inv t ≫ (t ≫ g) := by rw [Category.assoc]
      _ = inv t ≫ (t ≫ h) := by rw [hgh]
      _ = (inv t ≫ t) ≫ h := by rw [Category.assoc]
      _ = h := by rw [IsIso.inv_hom_id]; simp
  let F := PresheafOfModules.toPresheaf S.obj
  haveI : F.ReflectsEpimorphisms := ⟨fun {X Y} f hf ↦ by
    constructor
    intro Z g h hgh
    apply F.map_injective
    apply (cancel_epi (F.map f)).1
    rw [← F.map_comp, hgh, F.map_comp]⟩
  have hmono : Mono eInv := by
    apply F.mono_of_mono_map
    rw [hmap]
    exact hmonoTo
  have hepi : Epi eInv := by
    apply F.epi_of_epi_map
    rw [hmap]
    exact hepiTo
  have hIso : IsIso eInv := by
    letI := hmono
    letI := hepi
    exact isIso_of_mono_of_epi eInv
  let e : A ≅ B := (asIso eInv).symm
  refine ⟨e, ?_⟩
  change (PresheafOfModules.toPresheaf S.obj).map eInv = _
  exact hmap

end HodgeAtoms
