module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.subcategory_localization

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C : Type w} [Category.{w} C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The inclusion of K-flat complexes with flat terms is a left derivability structure
for the quasi-isomorphisms of the homotopy category. -/
@[blueprint "kflat_flat_terms_left_derivability"]
theorem kflatFlatTerms_isLeftDerivabilityStructure
    (R : Sheaf J CommRingCat.{w}) :
    (LocalizerMorphism.ofEq
      (W₁ := (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ)).inverseImage
        (ObjectProperty.ι (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R))
          (ComplexShape.up ℤ) => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k))))
      (W₂ := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ))
      (F := ObjectProperty.ι (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ) => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k)))
      rfl).IsLeftDerivabilityStructure := by
  let Mod := SheafOfModules.{w} (ringCatSheaf R)
  let Ho := HomotopyCategory Mod (ComplexShape.up ℤ)
  let P : ObjectProperty Ho := fun X => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k)
  let W₂ : MorphismProperty Ho := HomotopyCategory.quasiIso Mod (ComplexShape.up ℤ)
  let W₁ : MorphismProperty P.FullSubcategory := W₂.inverseImage P.ι
  let Φ : LocalizerMorphism W₁ W₂ := LocalizerMorphism.ofEq (W₁ := W₁) (W₂ := W₂) (F := P.ι) rfl
  change Φ.IsLeftDerivabilityStructure
  have hW₂ : W₂ = (HomotopyCategory.subcategoryAcyclic Mod).trW :=
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic Mod
  have : W₂.HasRightCalculusOfFractions := by
    rw [hW₂]
    infer_instance
  have : W₂.IsMultiplicative := by
    rw [hW₂]
    infer_instance
  have hres : Φ.HasLeftResolutions := fun X => by
    obtain ⟨S⟩ := (FlatKResolution.exists R).1 X.as
    exact ⟨{
      X₁ := ⟨(HomotopyCategory.quotient Mod (ComplexShape.up ℤ)).obj S.P,
        ⟨S.kFlat, S.flat_terms⟩⟩
      w := (HomotopyCategory.quotient Mod (ComplexShape.up ℤ)).map S.toK
      hw := (HomotopyCategory.quotient_map_mem_quasiIso_iff S.toK).2 S.quasi_iso }⟩
  have : Φ.arrow.HasLeftResolutions := fun f => by
    obtain ⟨R₂⟩ := hres f.right
    let r₂w : R₂.X₁.obj ⟶ f.right := R₂.w
    let φ : W₂.LeftFraction f.left R₂.X₁.obj :=
      { Y' := f.right
        f := f.hom
        s := r₂w
        hs := R₂.hw }
    obtain ⟨ψ, hψ⟩ := φ.exists_rightFraction
    obtain ⟨R₁⟩ := hres ψ.X'
    let r₁w : R₁.X₁.obj ⟶ ψ.X' := R₁.w
    refine ⟨{
      X₁ := Arrow.mk (P.homMk (r₁w ≫ ψ.f) : R₁.X₁ ⟶ R₂.X₁)
      w := Arrow.homMk (r₁w ≫ ψ.s) r₂w ?_
      hw := ⟨W₂.comp_mem _ _ R₁.hw ψ.hs, R₂.hw⟩ }⟩
    change (r₁w ≫ ψ.s) ≫ φ.f = (r₁w ≫ ψ.f) ≫ φ.s
    rw [Category.assoc, hψ, Category.assoc]
  have : ∀ X₂, IsConnected (Φ.LeftResolution X₂) := fun X₂ => by
    have : Nonempty (Φ.LeftResolution X₂) := hres X₂
    refine zigzag_isConnected (fun L L' => ?_)
    let lw : L.X₁.obj ⟶ X₂ := L.w
    let l'w : L'.X₁.obj ⟶ X₂ := L'.w
    let φ : W₂.LeftFraction L.X₁.obj L'.X₁.obj :=
      { Y' := X₂
        f := lw
        s := l'w
        hs := L'.hw }
    obtain ⟨ψ, hψ⟩ := φ.exists_rightFraction
    obtain ⟨R⟩ := hres ψ.X'
    let rw_ : R.X₁.obj ⟶ ψ.X' := R.w
    let M : Φ.LeftResolution X₂ :=
      { X₁ := R.X₁
        w := rw_ ≫ ψ.s ≫ lw
        hw := W₂.comp_mem _ _ R.hw (W₂.comp_mem _ _ ψ.hs L.hw) }
    let mL : M ⟶ L :=
      { f := P.homMk (rw_ ≫ ψ.s)
        comm := by
          change (rw_ ≫ ψ.s) ≫ lw = rw_ ≫ ψ.s ≫ lw
          rw [Category.assoc] }
    let mL' : M ⟶ L' :=
      { f := P.homMk (rw_ ≫ ψ.f)
        comm := by
          change (rw_ ≫ ψ.f) ≫ φ.s = rw_ ≫ ψ.s ≫ φ.f
          rw [Category.assoc, ← hψ] }
    exact (Zigzag.of_inv mL).trans (Zigzag.of_hom mL')
  have : Φ.IsLocalizedEquivalence := by
    let : HasDerivedCategory Mod := HasDerivedCategory.standard Mod
    have : (Φ.functor ⋙ DerivedCategory.Qh).IsLocalization W₁ :=
      (FlatKResolution.subcategory_localization R).2.2
    exact LocalizerMorphism.IsLocalizedEquivalence.of_isLocalization_of_isLocalization
      Φ DerivedCategory.Qh
  exact LocalizerMorphism.IsLeftDerivabilityStructure.mk' Φ

end CategoryTheory.Sheaf
