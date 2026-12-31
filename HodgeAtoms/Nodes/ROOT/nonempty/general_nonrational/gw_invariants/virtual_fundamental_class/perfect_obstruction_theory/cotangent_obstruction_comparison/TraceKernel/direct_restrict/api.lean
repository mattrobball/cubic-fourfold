module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.adj_map_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison

public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- On an unchanged site the pushforward for a change of structure ring
identifies with restriction of scalars by the identity on sections. -/
theorem traceKernel_direct_restrict
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {B R : Sheaf J CommRingCat.{w}} (g : B ⟶ R)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    ∃ e : (SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat RingCat)).map g)).obj M ≅
        (moduleDirectImage (ringedToposMorphismOfRingMap g)).obj M,
      ∀ (V : Cᵒᵖ) (x : M.val.obj V), (e.hom.val.app V).hom x = x := by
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
  let U := sheafCompose J (forget CommRingCat.{w})
  let adj := RingedToposMorphism.ringedInverseDirectAdjunction (GeometricMorphism.id J)
  have hAdj : U.map (adj.homEquiv B R (ringedToposMorphismOfRingMap g).structureMap) =
      U.map g := by
    change U.map (adj.homEquiv B R ((RingedToposMorphism.id B).structureMap ≫ g)) = _
    rw [adj.homEquiv_naturality_right, U.map_comp, ringedDirectImage_adjMap_laws.1 B]
    erw [Category.id_comp]
    rfl
  let N := (SheafOfModules.restrictScalars
    ((sheafCompose J (forget₂ CommRingCat RingCat)).map g)).obj M
  let e : (moduleDirectImage (ringedToposMorphismOfRingMap g)).obj M ≅ N := by
    let X := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
      sheafCompose J (forget AddCommGrpCat.{w})).obj M
    let SR := (sheafCompose J (forget CommRingCat.{w})).obj R
    letI : AddGrpObj X := moduleSheafAdditiveObject R M
    let DM := (moduleDirectImage (ringedToposMorphismOfRingMap g)).obj M
    have hAdd : ∀ V (x y : DM.val.obj V),
        @Add.add (N.val.obj V) inferInstance x y =
          @Add.add (DM.val.obj V) inferInstance x y := by
      intro V x y
      change (AddMonObj.add (X := X)).hom.app V (x, y) =
        (@μ _ _ _ _ _ _ (GeometricMorphism.id J).R instId.toLaxBraided.toLaxMonoidal X X ≫
          (GeometricMorphism.id J).R.map (AddMonObj.add (X := X))).hom.app V (x, y)
      erw [hMuId X X, Category.id_comp]; rfl
    have hSmul : ∀ V (r : (ringCatSheaf B).obj.obj V) (x : DM.val.obj V),
        @SMul.smul _ (N.val.obj V) inferInstance r x =
          @SMul.smul _ (DM.val.obj V) inferInstance r x := by
      intro V r x
      have hds : @SMul.smul _ (DM.val.obj V) inferInstance r x =
          (((sheafCompose J (forget CommRingCat.{w})).map
              ((RingedToposMorphism.ringedInverseDirectAdjunction
                (GeometricMorphism.id J)).homEquiv B R
                (ringedToposMorphismOfRingMap g).structureMap) ▷
              (GeometricMorphism.id J).R.obj X) ≫
            @μ _ _ _ _ _ _ (GeometricMorphism.id J).R instId.toLaxBraided.toLaxMonoidal SR X ≫
              (GeometricMorphism.id J).R.map (moduleSheafScalarAction R M)).hom.app V (r, x) :=
        ModuleCat.restrictScalars.smul_def
          (RingCat.Hom.hom (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
            ((RingedToposMorphism.ringedInverseDirectAdjunction
              (GeometricMorphism.id J)).homEquiv B R
              (ringedToposMorphismOfRingMap g).structureMap)).hom.app V)) r x
      rw [hds, hAdj]
      erw [hMuId SR X, Category.id_comp]
      rfl
    exact
      { hom :=
          { val :=
              { app V := ModuleCat.ofHom (X := DM.val.obj V) (Y := N.val.obj V)
                  { toFun := fun x => x
                    map_add' := fun x y => (hAdd V x y).symm
                    map_smul' := fun r x => (hSmul V r x).symm }
                naturality := fun {V W} g => by
                  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl } }
        inv :=
          { val :=
              { app V := ModuleCat.ofHom (X := N.val.obj V) (Y := DM.val.obj V)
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
  exact ⟨e.symm, fun _ _ => rfl⟩

end HodgeAtoms.Stack
