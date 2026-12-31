module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.adj_map_laws

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

namespace CategoryTheory.Sheaf

section DirectImageCoherence

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- Canonical natural isomorphism between `moduleDirectImage (RingedToposMorphism.id R)` and the
identity functor on `SheafOfModules (ringCatSheaf R)`, acting as the identity on sections. -/
noncomputable def moduleDirectImageIdIso {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) :
    moduleDirectImage (RingedToposMorphism.id R) ≅ 𝟭 _ := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} (GeometricMorphism.id J).R :=
    (GeometricMorphism.id J).adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts (GeometricMorphism.id J).R := inferInstance
  let instId := Functor.Braided.ofChosenFiniteProducts (GeometricMorphism.id J).R
  have hMuId : ∀ (X Y : Sheaf J (Type w)),
      @μ _ _ _ _ _ _ (GeometricMorphism.id J).R instId.toLaxBraided.toLaxMonoidal X Y =
        𝟙 (X ⊗ Y) := by
    intro X Y
    apply (cancel_epi (@δ _ _ _ _ _ _ (GeometricMorphism.id J).R instId.toOplaxMonoidal X Y)).1
    rw [@Functor.Monoidal.δ_μ _ _ _ _ _ _ (GeometricMorphism.id J).R instId.toMonoidal]
    symm
    change @δ _ _ _ _ _ _ (GeometricMorphism.id J).R instId.toOplaxMonoidal X Y ≫ 𝟙 (X ⊗ Y) =
      𝟙 (X ⊗ Y)
    refine (Category.comp_id _).trans ?_
    apply CartesianMonoidalCategory.hom_ext
    · erw [@δ_fst _ _ _ _ _ _ (GeometricMorphism.id J).R instId.toOplaxMonoidal]
    · erw [@δ_snd _ _ _ _ _ _ (GeometricMorphism.id J).R instId.toOplaxMonoidal]
  have hAdj := ringedDirectImage_adjMap_laws.1 R
  refine NatIso.ofComponents (fun M => ?_) (fun {M N} h => ?_)
  · let X := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M
    let SR := (sheafCompose J (forget CommRingCat.{w})).obj R
    letI : AddGrpObj X := moduleSheafAdditiveObject R M
    let DM := (moduleDirectImage (RingedToposMorphism.id R)).obj M
    have hAdd : ∀ V (x y : DM.val.obj V),
        @Add.add (M.val.obj V) inferInstance x y =
          @Add.add (DM.val.obj V) inferInstance x y := by
      intro V x y
      change (AddMonObj.add (X := X)).hom.app V (x, y) =
        (@μ _ _ _ _ _ _ (GeometricMorphism.id J).R instId.toLaxBraided.toLaxMonoidal X X ≫
          (GeometricMorphism.id J).R.map (AddMonObj.add (X := X))).hom.app V (x, y)
      erw [hMuId X X, Category.id_comp]; rfl
    have hSmul : ∀ V (r : (ringCatSheaf R).obj.obj V) (x : DM.val.obj V),
        @SMul.smul _ (M.val.obj V) inferInstance r x =
          @SMul.smul _ (DM.val.obj V) inferInstance r x := by
      intro V r x
      have hds : @SMul.smul _ (DM.val.obj V) inferInstance r x =
          (((sheafCompose J (forget CommRingCat.{w})).map
              ((RingedToposMorphism.ringedInverseDirectAdjunction
                (GeometricMorphism.id J)).homEquiv R R
                (RingedToposMorphism.id R).structureMap) ▷
              (GeometricMorphism.id J).R.obj X) ≫
            @μ _ _ _ _ _ _ (GeometricMorphism.id J).R instId.toLaxBraided.toLaxMonoidal SR X ≫
              (GeometricMorphism.id J).R.map (moduleSheafScalarAction R M)).hom.app V (r, x) :=
        ModuleCat.restrictScalars.smul_def
          (RingCat.Hom.hom (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
            ((RingedToposMorphism.ringedInverseDirectAdjunction
              (GeometricMorphism.id J)).homEquiv R R
              (RingedToposMorphism.id R).structureMap)).hom.app V)) r x
      rw [hds, hAdj]
      erw [MonoidalCategory.id_whiskerRight, hMuId SR X, Category.id_comp, Category.id_comp]; rfl
    exact
      { hom :=
          { val :=
              { app V := ModuleCat.ofHom (X := DM.val.obj V) (Y := M.val.obj V)
                  { toFun := fun x => x
                    map_add' := fun x y => (hAdd V x y).symm
                    map_smul' := fun r x => (hSmul V r x).symm }
                naturality := fun {V W} g => by
                  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl } }
        inv :=
          { val :=
              { app V := ModuleCat.ofHom (X := M.val.obj V) (Y := DM.val.obj V)
                  { toFun := fun x => x
                    map_add' := fun x y => hAdd V x y
                    map_smul' := fun r x => hSmul V r x }
                naturality := fun {V W} g => by
                  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl } }
        hom_inv_id := by
          apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
        inv_hom_id := by
          apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl }
  · apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl

end DirectImageCoherence

end CategoryTheory.Sheaf

end
