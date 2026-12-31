module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_kflat_public.modulePullback_preserves_kflat

@[expose] public section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- For every morphism of small ringed topoi φ : (Sh(D,K),S) → (Sh(C,J),R), the degreewise module pullback functor restricted to the full monoidal subcategories of flat-term K-flat cochain complexes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_functor"]
noncomputable def flatKFlatCochainPullback
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    (ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ))).FullSubcategory ⥤
    (ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S))
        (ComplexShape.up ℤ))).FullSubcategory :=
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  letI : (SheafOfModules.pushforward α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  letI : (modulePullback R S φ).Additive := by
    have hInv : (moduleInverseImage φ.geometric R).Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _
        (moduleInverseImage_exact φ.geometric R).2
    have hPull : (SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
    have hInv := hInv
    have hPull := hPull
    change ((moduleInverseImage φ.geometric R) ⋙
      SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).Additive
    infer_instance
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ))
    (fun X =>
      ⟨modulePullback_preserves_kflat R S φ X.obj (fun i => X.property.2 i) X.property.1,
        fun n => (modulePullback_preserves_flat R S φ).1 (X.obj.X n) (X.property.2 n)⟩)

end CategoryTheory.Sheaf
