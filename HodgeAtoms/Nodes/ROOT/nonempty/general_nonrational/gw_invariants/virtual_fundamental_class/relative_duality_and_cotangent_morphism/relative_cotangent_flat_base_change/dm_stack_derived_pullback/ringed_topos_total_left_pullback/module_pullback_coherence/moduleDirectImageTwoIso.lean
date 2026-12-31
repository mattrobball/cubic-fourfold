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

/-- Canonical contravariant natural isomorphism `moduleDirectImage f' ≅ moduleDirectImage f`
induced by an invertible 2-morphism `t : RingedToposMorphism.Iso f f'`, acting on underlying
sections by `t.toGeometricIso.beta.inv`. -/
noncomputable def moduleDirectImageTwoIso
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (t : RingedToposMorphism.Iso f f') :
    moduleDirectImage f' ≅ moduleDirectImage f := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
    f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} f'.geometric.R :=
    f'.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts f'.geometric.R := inferInstance
  let instF := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  let instF' := Functor.Braided.ofChosenFiniteProducts f'.geometric.R
  have hMuNat : ∀ (F G : Sheaf K (Type w) ⥤ Sheaf J (Type w))
      (iF : F.Braided) (iG : G.Braided) (τ : F ⟶ G) (X Y : Sheaf K (Type w)),
      @μ _ _ _ _ _ _ F iF.toLaxBraided.toLaxMonoidal X Y ≫ τ.app (X ⊗ Y) =
        (τ.app X ⊗ₘ τ.app Y) ≫ @μ _ _ _ _ _ _ G iG.toLaxBraided.toLaxMonoidal X Y := by
    intro F G iF iG τ X Y
    have hδ : τ.app (X ⊗ Y) ≫ @δ _ _ _ _ _ _ G iG.toOplaxMonoidal X Y =
        @δ _ _ _ _ _ _ F iF.toOplaxMonoidal X Y ≫ (τ.app X ⊗ₘ τ.app Y) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, @δ_fst _ _ _ _ _ _ G iG.toOplaxMonoidal, Category.assoc,
          CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc,
          @δ_fst _ _ _ _ _ _ F iF.toOplaxMonoidal, τ.naturality]
      · rw [Category.assoc, @δ_snd _ _ _ _ _ _ G iG.toOplaxMonoidal, Category.assoc,
          CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc,
          @δ_snd _ _ _ _ _ _ F iF.toOplaxMonoidal, τ.naturality]
    rw [← cancel_mono (@δ _ _ _ _ _ _ G iG.toOplaxMonoidal X Y)]
    rw [Category.assoc, hδ, @Functor.Monoidal.μ_δ_assoc _ _ _ _ _ _ F iF.toMonoidal,
      Category.assoc, @Functor.Monoidal.μ_δ _ _ _ _ _ _ G iG.toMonoidal]
    erw [Category.comp_id]
  have hExchange : ∀ {A B E P Q : Sheaf J (Type w)} (u : A ⟶ B) (v : B ⟶ E) (u' : A ⟶ E)
      (k : P ⟶ Q), u ≫ v = u' → u ▷ P ≫ (v ⊗ₘ k) = A ◁ k ≫ u' ▷ Q := by
    intro A B E P Q u v u' k huv
    subst huv
    rw [MonoidalCategory.tensorHom_def, ← Category.assoc,
      ← MonoidalCategory.comp_whiskerRight]
    exact (MonoidalCategory.whisker_exchange _ _).symm
  let aF := (RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
    f.structureMap
  let aF' := (RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R S
    f'.structureMap
  let SR := (sheafCompose K (forget CommRingCat.{w})).obj S
  let RR := (sheafCompose J (forget CommRingCat.{w})).obj R
  have hAdjTwo : (sheafCompose J (forget CommRingCat.{w})).map aF ≫
        t.toGeometricIso.beta.hom.app SR =
      (sheafCompose J (forget CommRingCat.{w})).map aF' :=
    ringedDirectImage_adjMap_laws.2.2 t
  have hAdjTwoInv : (sheafCompose J (forget CommRingCat.{w})).map aF' ≫
        t.toGeometricIso.beta.inv.app SR =
      (sheafCompose J (forget CommRingCat.{w})).map aF := by
    rw [← hAdjTwo]
    erw [Category.assoc, t.toGeometricIso.beta.hom_inv_id_app, Category.comp_id]
  refine NatIso.ofComponents (fun M => ?_) (fun {M N} h => ?_)
  · let XM := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let DF := (moduleDirectImage f).obj M
    let DF' := (moduleDirectImage f').obj M
    letI : AddGrpObj XM := moduleSheafAdditiveObject S M
    let μF := @μ _ _ _ _ _ _ f.geometric.R instF.toLaxBraided.toLaxMonoidal
    let μF' := @μ _ _ _ _ _ _ f'.geometric.R instF'.toLaxBraided.toLaxMonoidal
    have hAddHom : (μF' XM XM ≫ f'.geometric.R.map (AddMonObj.add (X := XM))) ≫
          t.toGeometricIso.beta.inv.app XM =
        (t.toGeometricIso.beta.inv.app XM ⊗ₘ t.toGeometricIso.beta.inv.app XM) ≫
          (μF XM XM ≫ f.geometric.R.map (AddMonObj.add (X := XM))) := by
      calc (μF' XM XM ≫ f'.geometric.R.map (AddMonObj.add (X := XM))) ≫ t.toGeometricIso.beta.inv.app XM
          = μF' XM XM ≫ (f'.geometric.R.map (AddMonObj.add (X := XM)) ≫ t.toGeometricIso.beta.inv.app XM) :=
            Category.assoc _ _ _
        _ = μF' XM XM ≫
              (t.toGeometricIso.beta.inv.app (XM ⊗ XM) ≫ f.geometric.R.map (AddMonObj.add (X := XM))) := by
            rw [t.toGeometricIso.beta.inv.naturality (AddMonObj.add (X := XM))]
        _ = (μF' XM XM ≫ t.toGeometricIso.beta.inv.app (XM ⊗ XM)) ≫
              f.geometric.R.map (AddMonObj.add (X := XM)) :=
            (Category.assoc _ _ _).symm
        _ = ((t.toGeometricIso.beta.inv.app XM ⊗ₘ t.toGeometricIso.beta.inv.app XM) ≫ μF XM XM) ≫
              f.geometric.R.map (AddMonObj.add (X := XM)) := by
            exact congrArg (· ≫ _) (hMuNat f'.geometric.R f.geometric.R instF' instF t.toGeometricIso.beta.inv
              XM XM)
        _ = (t.toGeometricIso.beta.inv.app XM ⊗ₘ t.toGeometricIso.beta.inv.app XM) ≫
              (μF XM XM ≫ f.geometric.R.map (AddMonObj.add (X := XM))) :=
            Category.assoc _ _ _
    have hAddInv : (μF XM XM ≫ f.geometric.R.map (AddMonObj.add (X := XM))) ≫
          t.toGeometricIso.beta.hom.app XM =
        (t.toGeometricIso.beta.hom.app XM ⊗ₘ t.toGeometricIso.beta.hom.app XM) ≫
          (μF' XM XM ≫ f'.geometric.R.map (AddMonObj.add (X := XM))) := by
      calc (μF XM XM ≫ f.geometric.R.map (AddMonObj.add (X := XM))) ≫ t.toGeometricIso.beta.hom.app XM
          = μF XM XM ≫ (f.geometric.R.map (AddMonObj.add (X := XM)) ≫ t.toGeometricIso.beta.hom.app XM) :=
            Category.assoc _ _ _
        _ = μF XM XM ≫
              (t.toGeometricIso.beta.hom.app (XM ⊗ XM) ≫ f'.geometric.R.map (AddMonObj.add (X := XM))) := by
            rw [t.toGeometricIso.beta.hom.naturality (AddMonObj.add (X := XM))]
        _ = (μF XM XM ≫ t.toGeometricIso.beta.hom.app (XM ⊗ XM)) ≫
              f'.geometric.R.map (AddMonObj.add (X := XM)) :=
            (Category.assoc _ _ _).symm
        _ = ((t.toGeometricIso.beta.hom.app XM ⊗ₘ t.toGeometricIso.beta.hom.app XM) ≫ μF' XM XM) ≫
              f'.geometric.R.map (AddMonObj.add (X := XM)) := by
            exact congrArg (· ≫ _) (hMuNat f.geometric.R f'.geometric.R instF instF' t.toGeometricIso.beta.hom
              XM XM)
        _ = (t.toGeometricIso.beta.hom.app XM ⊗ₘ t.toGeometricIso.beta.hom.app XM) ≫
              (μF' XM XM ≫ f'.geometric.R.map (AddMonObj.add (X := XM))) :=
            Category.assoc _ _ _
    have hSmulHom : (((sheafCompose J (forget CommRingCat.{w})).map aF' ▷
            f'.geometric.R.obj XM) ≫ μF' SR XM ≫
            f'.geometric.R.map (moduleSheafScalarAction S M)) ≫ t.toGeometricIso.beta.inv.app XM =
        (RR ◁ t.toGeometricIso.beta.inv.app XM) ≫ (((sheafCompose J (forget CommRingCat.{w})).map aF ▷
            f.geometric.R.obj XM) ≫ μF SR XM ≫
            f.geometric.R.map (moduleSheafScalarAction S M)) := by
      calc (((sheafCompose J (forget CommRingCat.{w})).map aF' ▷ f'.geometric.R.obj XM) ≫
              μF' SR XM ≫ f'.geometric.R.map (moduleSheafScalarAction S M)) ≫
            t.toGeometricIso.beta.inv.app XM
          = ((sheafCompose J (forget CommRingCat.{w})).map aF' ▷ f'.geometric.R.obj XM) ≫
              μF' SR XM ≫
              (f'.geometric.R.map (moduleSheafScalarAction S M) ≫ t.toGeometricIso.beta.inv.app XM) := by
            simp only [Category.assoc]
        _ = ((sheafCompose J (forget CommRingCat.{w})).map aF' ▷ f'.geometric.R.obj XM) ≫
              (μF' SR XM ≫ t.toGeometricIso.beta.inv.app (SR ⊗ XM)) ≫
              f.geometric.R.map (moduleSheafScalarAction S M) := by
            rw [t.toGeometricIso.beta.inv.naturality (moduleSheafScalarAction S M)]
            simp only [Category.assoc]
            rfl
        _ = (((sheafCompose J (forget CommRingCat.{w})).map aF' ▷ f'.geometric.R.obj XM) ≫
              (t.toGeometricIso.beta.inv.app SR ⊗ₘ t.toGeometricIso.beta.inv.app XM)) ≫
              μF SR XM ≫ f.geometric.R.map (moduleSheafScalarAction S M) := by
            rw [show μF' SR XM ≫ t.toGeometricIso.beta.inv.app (SR ⊗ XM) =
                (t.toGeometricIso.beta.inv.app SR ⊗ₘ t.toGeometricIso.beta.inv.app XM) ≫ μF SR XM from
              hMuNat f'.geometric.R f.geometric.R instF' instF t.toGeometricIso.beta.inv SR XM]
            simp only [Category.assoc]
        _ = ((RR ◁ t.toGeometricIso.beta.inv.app XM) ≫
              ((sheafCompose J (forget CommRingCat.{w})).map aF ▷ f.geometric.R.obj XM)) ≫
              μF SR XM ≫ f.geometric.R.map (moduleSheafScalarAction S M) := by
            exact congrArg (· ≫ _) (hExchange _ _ _ _ hAdjTwoInv)
        _ = (RR ◁ t.toGeometricIso.beta.inv.app XM) ≫ (((sheafCompose J (forget CommRingCat.{w})).map aF ▷
              f.geometric.R.obj XM) ≫ μF SR XM ≫
              f.geometric.R.map (moduleSheafScalarAction S M)) := by
            simp only [Category.assoc]
    have hSmulInv : (((sheafCompose J (forget CommRingCat.{w})).map aF ▷
            f.geometric.R.obj XM) ≫ μF SR XM ≫
            f.geometric.R.map (moduleSheafScalarAction S M)) ≫ t.toGeometricIso.beta.hom.app XM =
        (RR ◁ t.toGeometricIso.beta.hom.app XM) ≫ (((sheafCompose J (forget CommRingCat.{w})).map aF' ▷
            f'.geometric.R.obj XM) ≫ μF' SR XM ≫
            f'.geometric.R.map (moduleSheafScalarAction S M)) := by
      calc (((sheafCompose J (forget CommRingCat.{w})).map aF ▷ f.geometric.R.obj XM) ≫
              μF SR XM ≫ f.geometric.R.map (moduleSheafScalarAction S M)) ≫
            t.toGeometricIso.beta.hom.app XM
          = ((sheafCompose J (forget CommRingCat.{w})).map aF ▷ f.geometric.R.obj XM) ≫
              μF SR XM ≫
              (f.geometric.R.map (moduleSheafScalarAction S M) ≫ t.toGeometricIso.beta.hom.app XM) := by
            simp only [Category.assoc]
        _ = ((sheafCompose J (forget CommRingCat.{w})).map aF ▷ f.geometric.R.obj XM) ≫
              (μF SR XM ≫ t.toGeometricIso.beta.hom.app (SR ⊗ XM)) ≫
              f'.geometric.R.map (moduleSheafScalarAction S M) := by
            rw [t.toGeometricIso.beta.hom.naturality (moduleSheafScalarAction S M)]
            simp only [Category.assoc]
            rfl
        _ = (((sheafCompose J (forget CommRingCat.{w})).map aF ▷ f.geometric.R.obj XM) ≫
              (t.toGeometricIso.beta.hom.app SR ⊗ₘ t.toGeometricIso.beta.hom.app XM)) ≫
              μF' SR XM ≫ f'.geometric.R.map (moduleSheafScalarAction S M) := by
            rw [show μF SR XM ≫ t.toGeometricIso.beta.hom.app (SR ⊗ XM) =
                (t.toGeometricIso.beta.hom.app SR ⊗ₘ t.toGeometricIso.beta.hom.app XM) ≫ μF' SR XM from
              hMuNat f.geometric.R f'.geometric.R instF instF' t.toGeometricIso.beta.hom SR XM]
            simp only [Category.assoc]
        _ = ((RR ◁ t.toGeometricIso.beta.hom.app XM) ≫
              ((sheafCompose J (forget CommRingCat.{w})).map aF' ▷ f'.geometric.R.obj XM)) ≫
              μF' SR XM ≫ f'.geometric.R.map (moduleSheafScalarAction S M) := by
            exact congrArg (· ≫ _) (hExchange _ _ _ _ hAdjTwo)
        _ = (RR ◁ t.toGeometricIso.beta.hom.app XM) ≫ (((sheafCompose J (forget CommRingCat.{w})).map aF' ▷
              f'.geometric.R.obj XM) ≫ μF' SR XM ≫
              f'.geometric.R.map (moduleSheafScalarAction S M)) := by
            simp only [Category.assoc]
    have hSmulF : ∀ V (r : (ringCatSheaf R).obj.obj V) (x : DF.val.obj V),
        @SMul.smul _ (DF.val.obj V) inferInstance r x =
          (((sheafCompose J (forget CommRingCat.{w})).map aF ▷ f.geometric.R.obj XM) ≫
            μF SR XM ≫ f.geometric.R.map (moduleSheafScalarAction S M)).hom.app V (r, x) :=
      fun V r x => ModuleCat.restrictScalars.smul_def
        (RingCat.Hom.hom (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map aF).hom.app V))
        r x
    have hSmulF' : ∀ V (r : (ringCatSheaf R).obj.obj V) (x : DF'.val.obj V),
        @SMul.smul _ (DF'.val.obj V) inferInstance r x =
          (((sheafCompose J (forget CommRingCat.{w})).map aF' ▷ f'.geometric.R.obj XM) ≫
            μF' SR XM ≫ f'.geometric.R.map (moduleSheafScalarAction S M)).hom.app V (r, x) :=
      fun V r x => ModuleCat.restrictScalars.smul_def
        (RingCat.Hom.hom (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map aF').hom.app V))
        r x
    exact
      { hom :=
          { val :=
              { app V := ModuleCat.ofHom (X := DF'.val.obj V) (Y := DF.val.obj V)
                  { toFun := (t.toGeometricIso.beta.inv.app XM).hom.app V
                    map_add' := fun x y =>
                      ConcreteCategory.congr_hom (CC := fun X => X)
                        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hAddHom) V) (x, y)
                    map_smul' := fun r x => by
                      refine (congrArg _ (hSmulF' V r x)).trans ?_
                      refine Eq.trans ?_ (hSmulF V r _).symm
                      exact ConcreteCategory.congr_hom (CC := fun X => X)
                        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hSmulHom) V)
                        (r, x) }
                naturality := fun {V W} q => by
                  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
                  exact ConcreteCategory.congr_hom (CC := fun X => X)
                    ((t.toGeometricIso.beta.inv.app XM).hom.naturality q) x } }
        inv :=
          { val :=
              { app V := ModuleCat.ofHom (X := DF.val.obj V) (Y := DF'.val.obj V)
                  { toFun := (t.toGeometricIso.beta.hom.app XM).hom.app V
                    map_add' := fun x y =>
                      ConcreteCategory.congr_hom (CC := fun X => X)
                        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hAddInv) V) (x, y)
                    map_smul' := fun r x => by
                      refine (congrArg _ (hSmulF V r x)).trans ?_
                      refine Eq.trans ?_ (hSmulF' V r _).symm
                      exact ConcreteCategory.congr_hom (CC := fun X => X)
                        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hSmulInv) V)
                        (r, x) }
                naturality := fun {V W} q => by
                  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
                  exact ConcreteCategory.congr_hom (CC := fun X => X)
                    ((t.toGeometricIso.beta.hom.app XM).hom.naturality q) x } }
        hom_inv_id := by
          apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          exact ConcreteCategory.congr_hom (CC := fun X => X)
            (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
              (t.toGeometricIso.beta.inv_hom_id_app XM)) V) x
        inv_hom_id := by
          apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          exact ConcreteCategory.congr_hom (CC := fun X => X)
            (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
              (t.toGeometricIso.beta.hom_inv_id_app XM)) V) x }
  · apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (t.toGeometricIso.beta.inv.naturality ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).map h))) V) x

end DirectImageCoherence

end CategoryTheory.Sheaf

end
