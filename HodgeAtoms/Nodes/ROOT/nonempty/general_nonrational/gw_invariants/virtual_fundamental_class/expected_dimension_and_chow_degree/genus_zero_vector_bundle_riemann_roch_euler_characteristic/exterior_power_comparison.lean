module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.DeRham.Complex.DifferentialForms
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AlgebraBundleStalk
import StacksFrontier.CategoryTheory.Sites.SemiRepresentable.Family.Flat

public section

open CategoryTheory AlgebraicGeometry

universe u v w

namespace HodgeAtoms

section Presheaf
variable {C : Type v} [Category.{w} C] {O : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- Restriction in the StacksFrontier presheaf of exterior powers sends a wedge of sections to
the wedge of the restricted sections. -/
private theorem extPow_map_ιMulti (n : ℕ) (F : PresheafOfModules.{u} (O ⋙ forget₂ CommRingCat RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (s : Fin n → F.obj X) :
    (Stacks.PresheafOfModules.extPow n F).map f
        (exteriorPower.ιMulti (O.obj X) n s : ⋀[O.obj X]^n (F.obj X)) =
      (exteriorPower.ιMulti (O.obj Y) n fun i => F.map f (s i) : ⋀[O.obj Y]^n (F.obj Y)) := by
  apply Subtype.ext
  exact Stacks.ExteriorAlgebra.mapₛₗ_ιMulti _ _ n s

/-- The two presheaves of sectionwise exterior powers of a presheaf of modules are isomorphic. -/
private theorem nonempty_extPow_iso (n : ℕ) (F : PresheafOfModulesOfCommRing.{u} O) :
    Nonempty (Stacks.PresheafOfModules.extPow n F ≅
      (PresheafOfModulesOfCommRing.exteriorPower n).obj F) := by
  refine ⟨PresheafOfModules.isoMk (fun X => LinearEquiv.toModuleIso
    (Stacks.PresheafOfModules.extPowSections n F X)) fun X Y f => ?_⟩
  refine ModuleCat.exteriorPower.hom_ext (M := F.obj X) ?_
  ext s
  exact (extPow_map_ιMulti n F f s).trans
    (PresheafOfModulesOfCommRing.exteriorPowerObjMap_mk F n f s).symm

/-- Restriction of scalars along equal maps of presheaves of rings gives isomorphic modules. -/
private theorem nonempty_restrictScalars_iso {R₀ R₁ : Cᵒᵖ ⥤ RingCat.{u}} (α β : R₀ ⟶ R₁) (h : α = β)
    (N : PresheafOfModules.{u} R₁) :
    Nonempty ((PresheafOfModules.restrictScalars α).obj N ≅
      (PresheafOfModules.restrictScalars β).obj N) := by
  subst h; exact ⟨Iso.refl _⟩

end Presheaf

section Site
variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- Sheafification along equal maps of presheaves of rings gives isomorphic sheaves of modules. -/
private theorem nonempty_sheafification_iso {R₀ : Cᵒᵖ ⥤ RingCat.{u}} {R : Sheaf J RingCat.{u}}
    (α β : R₀ ⟶ R.obj) (h : α = β)
    [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
    [Presheaf.IsLocallyInjective J β] [Presheaf.IsLocallySurjective J β]
    (N : PresheafOfModules.{u} R₀) :
    Nonempty ((PresheafOfModules.sheafification α).obj N ≅
      (PresheafOfModules.sheafification β).obj N) := by
  subst h; exact ⟨Iso.refl _⟩

/-- On a site, the exterior power taken in any StacksFrontier package of algebras is isomorphic to
the sheafified sectionwise exterior power. -/
@[blueprint "HodgeAtoms.nonempty_exteriorPower_iso"]
theorem nonempty_exteriorPower_iso {R : Sheaf J CommRingCat.{u}}
    (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))
    (A : Stacks.SheafOfModules.TensorExteriorSymmetricAlgebras J (Osharp := R) M) (n : ℕ) :
    Nonempty (A.exteriorPower n ≅ (SheafOfModules.exteriorPower R n).obj M) := by
  have hone : Stacks.CategoryTheory.Sheaf.toRingCatMap J (𝟙 R.obj) =
      𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj := Functor.whiskerRight_id' _
  obtain ⟨e₁⟩ := nonempty_extPow_iso n (Stacks.SheafOfModules.valPresheaf J M)
  obtain ⟨e₂⟩ := nonempty_restrictScalars_iso _ _ hone M.val
  have e₃ := (Stacks.AlgebraicGeometry.SheafOfModules.presheafRestrictScalarsIdIso
    (TauCeti.SheafOfModules.ringCatSheaf R).obj).app M.val
  have hinj : Presheaf.IsLocallyInjective J
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj) := hone ▸ inferInstance
  have hsurj : Presheaf.IsLocallySurjective J
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj) := hone ▸ inferInstance
  obtain ⟨e₄⟩ := nonempty_sheafification_iso _ _ hone
    ((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val)
  exact ⟨Stacks.SheafOfModules.exteriorPowerSheafifyIso J A n ≪≫
    (Stacks.PresheafOfModules.moduleSheafification J (𝟙 R.obj)).mapIso
      (e₁ ≪≫ (PresheafOfModulesOfCommRing.exteriorPower n).mapIso (e₂ ≪≫ e₃)) ≪≫ e₄ ≪≫
    (SheafOfModules.exteriorPowerIso n M).symm⟩
end Site


end HodgeAtoms
