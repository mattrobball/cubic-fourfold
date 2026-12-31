module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

@[expose] public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v₁ u₁

/-- Restriction of scalars along an isomorphism of sheaves of rings on a site preserves
invertibility of a sheaf of modules. -/
@[blueprint "sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso"]
theorem isInvertible_restrictScalars_of_isIso
    {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {R₁ R₂ : Sheaf J RingCat.{u}}
    [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
    [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (f : R₁ ⟶ R₂) [IsIso f]
    (M : SheafOfModules.{u} R₂) [hM : TauCeti.SheafOfModules.IsInvertible M] :
    TauCeti.SheafOfModules.IsInvertible ((SheafOfModules.restrictScalars.{u} f).obj M) := by
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M
  have hunits : ∀ Y : C, SheafOfModules.unit (R₁.over Y) ≅
      (SheafOfModules.restrictScalars.{u} ((J.overPullback RingCat.{u} Y).map f)).obj
        (SheafOfModules.unit (R₂.over Y)) := by
    intro Y
    let eY := (J.overPullback RingCat.{u} Y).map f
    haveI : IsIso eY := inferInstance
    haveI : IsIso eY.hom := inferInstance
    have hpresheaf : PresheafOfModules.unit (R₁.over Y).obj ≅
        (PresheafOfModules.restrictScalars eY.hom).obj
          (PresheafOfModules.unit (R₂.over Y).obj) := by
      let E : ∀ X : (Over Y)ᵒᵖ, (((R₁.over Y).obj).obj X) ≃+* (((R₂.over Y).obj).obj X) :=
        fun X => (asIso (eY.hom.app X)).ringCatIsoToRingEquiv
      exact PresheafOfModules.isoMk
        (fun X => by
          let eLin : (((R₁.over Y).obj).obj X) ≃ₗ[ (((R₁.over Y).obj).obj X) ]
              ↥((ModuleCat.restrictScalars (E X).toRingHom).obj ↧(((R₂.over Y).obj).obj X)) := {
            toAddEquiv := (E X).toAddEquiv,
            map_smul' := fun r m => by
              simp only [smul_eq_mul, ModuleCat.restrictScalars.smul_def, smul_eq_mul]
              exact (E X).map_mul r m
          }
          exact eLin.toModuleIso)
        (fun {X Z} g => by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          have h := eY.hom.naturality g
          show (eY.hom.app Z).hom (((R₁.over Y).obj.map g).hom x) =
            (((R₂.over Y).obj.map g).hom ((eY.hom.app X).hom x))
          have h2 := congrArg
            (fun φ : (((R₁.over Y).obj).obj X) ⟶ (((R₂.over Y).obj).obj Z) => φ.hom x) h
          simp only [RingCat.hom_comp] at h2
          exact h2)
    exact (SheafOfModules.fullyFaithfulForget (R₁.over Y)).preimageIso hpresheaf
  let t' : TauCeti.SheafOfModules.LocalTrivializations
      ((SheafOfModules.restrictScalars.{u} f).obj M) :=
    { I := t.I
      X := t.X
      coversTop := t.coversTop
      iso i :=
        (TauCeti.SheafOfModules.freePUnitIsoUnit (R₁.over (t.X i))) ≪≫
          hunits (t.X i) ≪≫
          ((SheafOfModules.restrictScalars.{u} ((J.overPullback RingCat.{u} (t.X i)).map f)).mapIso
            (TauCeti.SheafOfModules.freePUnitIsoUnit (R₂.over (t.X i)))).symm ≪≫
          (SheafOfModules.restrictScalars.{u} ((J.overPullback RingCat.{u} (t.X i)).map f)).mapIso
            (t.iso i) }
  exact t'.isInvertible

end HodgeAtoms.Stack
