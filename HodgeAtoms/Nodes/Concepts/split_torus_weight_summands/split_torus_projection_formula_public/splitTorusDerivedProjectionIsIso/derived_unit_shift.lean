module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationMonoidal
import Mathlib.Algebra.Homology.BifunctorShift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists

/-!
# Shifts of the derived tensor unit

The derived tensor product of module sheaves commutes with shifts in its second variable. So the
shifts of the tensor unit are invertible, and a module placed in degree `n` is the same module
placed in degree zero, tensored with a shift of the unit.
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u w

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] derived_monoidal_structure flatCochainLocalization

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})
  [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]

/-- An isomorphism of a flat K-flat complex with the shift of another one gives an isomorphism in
the derived category. -/
private theorem nonempty_localization_shift_iso
    (Z Z' : (SchemeFlatCochain.sourceData R).flatKFlat.FullSubcategory) (n : ℤ)
    (e : Z'.obj ≅ Z.obj⟦n⟧) :
    Nonempty ((SchemeFlatCochain.localizationData R).functor.obj Z' ≅
      ((SchemeFlatCochain.localizationData R).functor.obj Z)⟦n⟧) :=
  ⟨(DerivedCategory.quotientCompQhIso _).app Z'.obj ≪≫ DerivedCategory.Q.mapIso e ≪≫
    (DerivedCategory.Q.commShiftIso n).app Z.obj ≪≫
      (shiftFunctor _ n).mapIso ((DerivedCategory.quotientCompQhIso _).app Z.obj).symm⟩

/-- The derived tensor product of module sheaves commutes with shifts in its second variable. -/
theorem nonempty_derivedTensor_shift_iso
    (X Y : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) (n : ℤ) :
    Nonempty (X ⊗ Y⟦n⟧ ≅ (X ⊗ Y)⟦n⟧) := by
  letI := (SchemeFlatCochain.sourceData R).monoidal
  haveI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal := flat_kflat_monoidal_closure R
  letI : (SchemeFlatCochain.localizationData R).functor.Monoidal :=
    SchemeFlatCochain.localizationMonoidal R
  let F := (SchemeFlatCochain.localizationData R).functor
  haveI : F.EssSurj := Localization.essSurj F (SchemeFlatCochain.localizationData R).weakEquivalences
  let P := F.objPreimage X
  let Q := F.objPreimage Y
  let Qn : (SchemeFlatCochain.sourceData R).flatKFlat.FullSubcategory :=
    ⟨Q.obj⟦n⟧, by
      have : CochainComplex.IsKFlat Q.obj := Q.property.1
      exact CochainComplex.isKFlat_shift Q.obj n, fun i => Q.property.2 (i + n)⟩
  obtain ⟨i₁⟩ := nonempty_localization_shift_iso R Q Qn n (Iso.refl _)
  obtain ⟨i₂⟩ := nonempty_localization_shift_iso R (P ⊗ Q) (P ⊗ Qn) n
    (CochainComplex.mapBifunctorShift₂Iso P.obj Q.obj
      (curriedTensor (SheafOfModules.{u} (ringCatSheaf R))) n)
  exact ⟨((F.objObjPreimageIso X).symm ⊗ᵢ
      ((shiftFunctor _ n).mapIso (F.objObjPreimageIso Y).symm ≪≫ i₁.symm)) ≪≫
    Functor.Monoidal.μIso F P Qn ≪≫ i₂ ≪≫ (shiftFunctor _ n).mapIso
      ((Functor.Monoidal.μIso F P Q).symm ≪≫ (F.objObjPreimageIso X ⊗ᵢ F.objObjPreimageIso Y))⟩

/-- Shifts of the derived tensor unit in opposite degrees are inverse to each other. -/
private theorem nonempty_unit_shift_tensor_iso (n m : ℤ) (h : n + m = 0) :
    Nonempty (((𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))))⟦n⟧ ⊗
        (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))))⟦m⟧) ≅
      𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))) := by
  obtain ⟨e⟩ := nonempty_derivedTensor_shift_iso R
    ((𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))))⟦n⟧) (𝟙_ _) m
  exact ⟨e ≪≫ (shiftFunctor _ m).mapIso (ρ_ _) ≪≫
    (shiftFunctorCompIsoId (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) n m h).app _⟩

/-- A module sheaf placed in degree `n` of the derived category is the module placed in degree zero
tensored with an invertible object (a shift of the tensor unit). -/
@[blueprint "derived_single_degree_tensor_invertible"]
theorem exists_invertible_single_iso (M : SheafOfModules.{u} (ringCatSheaf R)) (n : ℤ) :
    ∃ U U' : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)),
      Nonempty (U ⊗ U' ≅ 𝟙_ _) ∧ Nonempty (U' ⊗ U ≅ 𝟙_ _) ∧
        Nonempty ((DerivedCategory.singleFunctor _ 0).obj M ⊗ U ≅
          (DerivedCategory.singleFunctor _ n).obj M) := by
  refine ⟨(𝟙_ _)⟦-n⟧, (𝟙_ _)⟦n⟧, nonempty_unit_shift_tensor_iso R (-n) n (by omega),
    nonempty_unit_shift_tensor_iso R n (-n) (by omega), ?_⟩
  obtain ⟨e⟩ := nonempty_derivedTensor_shift_iso R
    ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj M) (𝟙_ _) (-n)
  exact ⟨e ≪≫ (shiftFunctor _ (-n)).mapIso (ρ_ _) ≪≫
    ((DerivedCategory.singleFunctors _).shiftIso (-n) n 0 (by omega)).app M⟩

end HodgeAtoms
