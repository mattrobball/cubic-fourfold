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

/-- Canonical natural isomorphism between `moduleDirectImage g ⋙ moduleDirectImage f` and
`moduleDirectImage (RingedToposMorphism.comp f g)`, acting as the identity on sections. -/
noncomputable def moduleDirectImageCompIso
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) :
    moduleDirectImage g ⋙ moduleDirectImage f ≅
      moduleDirectImage (RingedToposMorphism.comp f g) := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf H (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
    f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} (GeometricMorphism.comp f.geometric g.geometric).R :=
    (GeometricMorphism.comp f.geometric g.geometric).adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : PreservesFiniteProducts (GeometricMorphism.comp f.geometric g.geometric).R :=
    inferInstance
  let instF := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  let instG := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  let instFG :=
    Functor.Braided.ofChosenFiniteProducts (GeometricMorphism.comp f.geometric g.geometric).R
  have hMuComp : ∀ (X Y : Sheaf H (Type w)),
      @μ _ _ _ _ _ _ (GeometricMorphism.comp f.geometric g.geometric).R
          instFG.toLaxBraided.toLaxMonoidal X Y =
        @μ _ _ _ _ _ _ f.geometric.R instF.toLaxBraided.toLaxMonoidal
            (g.geometric.R.obj X) (g.geometric.R.obj Y) ≫
          f.geometric.R.map (@μ _ _ _ _ _ _ g.geometric.R instG.toLaxBraided.toLaxMonoidal X Y) := by
    intro X Y
    have hδ : @δ _ _ _ _ _ _ (GeometricMorphism.comp f.geometric g.geometric).R
          instFG.toOplaxMonoidal X Y =
        f.geometric.R.map (@δ _ _ _ _ _ _ g.geometric.R instG.toOplaxMonoidal X Y) ≫
          @δ _ _ _ _ _ _ f.geometric.R instF.toOplaxMonoidal
            (g.geometric.R.obj X) (g.geometric.R.obj Y) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [@δ_fst _ _ _ _ _ _ (GeometricMorphism.comp f.geometric g.geometric).R
          instFG.toOplaxMonoidal]
        change f.geometric.R.map (g.geometric.R.map (fst X Y)) =
          (f.geometric.R.map (@δ _ _ _ _ _ _ g.geometric.R instG.toOplaxMonoidal X Y) ≫
            @δ _ _ _ _ _ _ f.geometric.R instF.toOplaxMonoidal _ _) ≫ fst _ _
        rw [Category.assoc, @δ_fst _ _ _ _ _ _ f.geometric.R instF.toOplaxMonoidal,
          ← f.geometric.R.map_comp, @δ_fst _ _ _ _ _ _ g.geometric.R instG.toOplaxMonoidal]
      · rw [@δ_snd _ _ _ _ _ _ (GeometricMorphism.comp f.geometric g.geometric).R
          instFG.toOplaxMonoidal]
        change f.geometric.R.map (g.geometric.R.map (snd X Y)) =
          (f.geometric.R.map (@δ _ _ _ _ _ _ g.geometric.R instG.toOplaxMonoidal X Y) ≫
            @δ _ _ _ _ _ _ f.geometric.R instF.toOplaxMonoidal _ _) ≫ snd _ _
        rw [Category.assoc, @δ_snd _ _ _ _ _ _ f.geometric.R instF.toOplaxMonoidal,
          ← f.geometric.R.map_comp, @δ_snd _ _ _ _ _ _ g.geometric.R instG.toOplaxMonoidal]
    rw [← cancel_epi (@δ _ _ _ _ _ _ (GeometricMorphism.comp f.geometric g.geometric).R
      instFG.toOplaxMonoidal X Y)]
    rw [@Functor.Monoidal.δ_μ _ _ _ _ _ _ (GeometricMorphism.comp f.geometric g.geometric).R
      instFG.toMonoidal]
    rw [hδ, Category.assoc,
      @Functor.Monoidal.δ_μ_assoc _ _ _ _ _ _ f.geometric.R instF.toMonoidal,
      ← f.geometric.R.map_comp,
      @Functor.Monoidal.δ_μ _ _ _ _ _ _ g.geometric.R instG.toMonoidal, f.geometric.R.map_id]
    rfl
  let aF := (RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
    f.structureMap
  let aG := (RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv S T
    g.structureMap
  let aC := (RingedToposMorphism.ringedInverseDirectAdjunction
    (RingedToposMorphism.comp f g).geometric).homEquiv R T
    (RingedToposMorphism.comp f g).structureMap
  have hAdjComp := ringedDirectImage_adjMap_laws.2.1 f g
  refine NatIso.ofComponents (fun M => ?_) (fun {M N} h => ?_)
  · let XM := (SheafOfModules.toSheaf (ringCatSheaf T) ⋙
      sheafCompose H (forget AddCommGrpCat.{w})).obj M
    let SR := (sheafCompose K (forget CommRingCat.{w})).obj S
    let TR := (sheafCompose H (forget CommRingCat.{w})).obj T
    let N := (moduleDirectImage g).obj M
    let DF := (moduleDirectImage f).obj N
    let DC := (moduleDirectImage (RingedToposMorphism.comp f g)).obj M
    letI : AddGrpObj XM := moduleSheafAdditiveObject T M
    have hAddN : (moduleSheafAdditiveObject S N).add =
        @μ _ _ _ _ _ _ g.geometric.R instG.toLaxBraided.toLaxMonoidal XM XM ≫
          g.geometric.R.map (AddMonObj.add (X := XM)) := by
      apply InducedCategory.hom_ext; ext W z; rfl
    have hActN : moduleSheafScalarAction S N =
        ((sheafCompose K (forget CommRingCat.{w})).map aG ▷ g.geometric.R.obj XM) ≫
          @μ _ _ _ _ _ _ g.geometric.R instG.toLaxBraided.toLaxMonoidal TR XM ≫
            g.geometric.R.map (moduleSheafScalarAction T M) := by
      apply InducedCategory.hom_ext; ext W z
      exact ModuleCat.restrictScalars.smul_def
        (RingCat.Hom.hom (((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map aG).hom.app W))
        z.1 z.2
    have hAddEq : @μ _ _ _ _ _ _ f.geometric.R instF.toLaxBraided.toLaxMonoidal
            (g.geometric.R.obj XM) (g.geometric.R.obj XM) ≫
          f.geometric.R.map (moduleSheafAdditiveObject S N).add =
        @μ _ _ _ _ _ _ (GeometricMorphism.comp f.geometric g.geometric).R
            instFG.toLaxBraided.toLaxMonoidal XM XM ≫
          (GeometricMorphism.comp f.geometric g.geometric).R.map (AddMonObj.add (X := XM)) := by
      rw [hAddN]
      erw [f.geometric.R.map_comp]
      rw [← Category.assoc, ← hMuComp XM XM]; rfl
    have hActEq : ((sheafCompose J (forget CommRingCat.{w})).map aF ▷
            f.geometric.R.obj (g.geometric.R.obj XM)) ≫
          @μ _ _ _ _ _ _ f.geometric.R instF.toLaxBraided.toLaxMonoidal SR (g.geometric.R.obj XM) ≫
            f.geometric.R.map (moduleSheafScalarAction S N) =
        ((sheafCompose J (forget CommRingCat.{w})).map aC ▷
            f.geometric.R.obj (g.geometric.R.obj XM)) ≫
          @μ _ _ _ _ _ _ (GeometricMorphism.comp f.geometric g.geometric).R
              instFG.toLaxBraided.toLaxMonoidal TR XM ≫
            (GeometricMorphism.comp f.geometric g.geometric).R.map
              (moduleSheafScalarAction T M) := by
      rw [hActN]
      erw [f.geometric.R.map_comp, f.geometric.R.map_comp]
      dsimp only [SR, TR]
      erw [← @μ_natural_left_assoc _ _ _ _ _ _ f.geometric.R instF.toLaxBraided.toLaxMonoidal]
      simp only [← Category.assoc]
      erw [← MonoidalCategory.comp_whiskerRight, ← hAdjComp]
      simp only [Category.assoc]
      rw [← Category.assoc (@μ _ _ _ _ _ _ f.geometric.R instF.toLaxBraided.toLaxMonoidal _ _)]
      erw [← hMuComp ((sheafCompose H (forget CommRingCat.{w})).obj T) XM]; rfl
    have hAdd : ∀ V (x y : DF.val.obj V),
        @Add.add (DC.val.obj V) inferInstance x y =
          @Add.add (DF.val.obj V) inferInstance x y := by
      intro V x y
      exact (ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hAddEq) V) (x, y)).symm
    have hSmul : ∀ V (r : (ringCatSheaf R).obj.obj V) (x : DF.val.obj V),
        @SMul.smul _ (DC.val.obj V) inferInstance r x =
          @SMul.smul _ (DF.val.obj V) inferInstance r x := by
      intro V r x
      have h1 : @SMul.smul _ (DF.val.obj V) inferInstance r x =
          (((sheafCompose J (forget CommRingCat.{w})).map aF ▷
              f.geometric.R.obj (g.geometric.R.obj XM)) ≫
            @μ _ _ _ _ _ _ f.geometric.R instF.toLaxBraided.toLaxMonoidal SR
                (g.geometric.R.obj XM) ≫
              f.geometric.R.map (moduleSheafScalarAction S N)).hom.app V (r, x) :=
        ModuleCat.restrictScalars.smul_def
          (RingCat.Hom.hom (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map aF).hom.app V))
          r x
      have h2 : @SMul.smul _ (DC.val.obj V) inferInstance r x =
          (((sheafCompose J (forget CommRingCat.{w})).map aC ▷
              f.geometric.R.obj (g.geometric.R.obj XM)) ≫
            @μ _ _ _ _ _ _ (GeometricMorphism.comp f.geometric g.geometric).R
                instFG.toLaxBraided.toLaxMonoidal TR XM ≫
              (GeometricMorphism.comp f.geometric g.geometric).R.map
                (moduleSheafScalarAction T M)).hom.app V (r, x) := by
        let x' : DC.val.obj V := x
        exact ModuleCat.restrictScalars.smul_def
          (RingCat.Hom.hom (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map aC).hom.app V))
          r x'
      rw [h1, h2]
      exact (ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hActEq) V) (r, x)).symm
    exact
      { hom :=
          { val :=
              { app V := ModuleCat.ofHom (X := DF.val.obj V) (Y := DC.val.obj V)
                  { toFun := fun x => x
                    map_add' := fun x y => (hAdd V x y).symm
                    map_smul' := fun r x => (hSmul V r x).symm }
                naturality := fun {V W} q => by
                  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl } }
        inv :=
          { val :=
              { app V := ModuleCat.ofHom (X := DC.val.obj V) (Y := DF.val.obj V)
                  { toFun := fun x => x
                    map_add' := fun x y => hAdd V x y
                    map_smul' := fun r x => hSmul V r x }
                naturality := fun {V W} q => by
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
