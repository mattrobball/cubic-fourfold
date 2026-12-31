module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.adj_map_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Direct image along a map of inverse images

For ringed-topos morphisms `f f' : R ⟶ S` and a natural transformation
`η : f.L ⟶ f'.L` of inverse images compatible with the ring structure maps, the
conjugate `τ : f'.R ⟶ f.R` induces a map `moduleDirectImage f' ⟶ moduleDirectImage f`
of module direct-image functors, acting on underlying sections by `τ`. This is the
non-invertible analogue of `moduleDirectImageTwoIso`. -/

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

namespace CategoryTheory.Sheaf

section DirectImageMapOfEta

open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- The map of module direct images induced by a ring-compatible map `η` of inverse
images, acting on underlying sections by the conjugate of `η`. -/
noncomputable def moduleDirectImageMapOfEta
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (η : f.geometric.L ⟶ f'.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R S
          f'.structureMap) ≫
      (conjugateEquiv f'.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap)) :
    moduleDirectImage f' ⟶ moduleDirectImage f := by
  let τ : f'.geometric.R ⟶ f.geometric.R :=
    conjugateEquiv f'.geometric.adj f.geometric.adj η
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
  have hAdjTwoInv : (sheafCompose J (forget CommRingCat.{w})).map aF' ≫
        τ.app SR =
      (sheafCompose J (forget CommRingCat.{w})).map aF := hη
  refine { app := fun M => ?_, naturality := ?_ }
  · let XM := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M
    let DF := (moduleDirectImage f).obj M
    let DF' := (moduleDirectImage f').obj M
    letI : AddGrpObj XM := moduleSheafAdditiveObject S M
    let μF := @μ _ _ _ _ _ _ f.geometric.R instF.toLaxBraided.toLaxMonoidal
    let μF' := @μ _ _ _ _ _ _ f'.geometric.R instF'.toLaxBraided.toLaxMonoidal
    have hAddHom : (μF' XM XM ≫ f'.geometric.R.map (AddMonObj.add (X := XM))) ≫
          τ.app XM =
        (τ.app XM ⊗ₘ τ.app XM) ≫
          (μF XM XM ≫ f.geometric.R.map (AddMonObj.add (X := XM))) := by
      calc (μF' XM XM ≫ f'.geometric.R.map (AddMonObj.add (X := XM))) ≫ τ.app XM
          = μF' XM XM ≫ (f'.geometric.R.map (AddMonObj.add (X := XM)) ≫ τ.app XM) :=
            Category.assoc _ _ _
        _ = μF' XM XM ≫
              (τ.app (XM ⊗ XM) ≫ f.geometric.R.map (AddMonObj.add (X := XM))) := by
            rw [τ.naturality (AddMonObj.add (X := XM))]
        _ = (μF' XM XM ≫ τ.app (XM ⊗ XM)) ≫
              f.geometric.R.map (AddMonObj.add (X := XM)) :=
            (Category.assoc _ _ _).symm
        _ = ((τ.app XM ⊗ₘ τ.app XM) ≫ μF XM XM) ≫
              f.geometric.R.map (AddMonObj.add (X := XM)) := by
            exact congrArg (· ≫ _) (hMuNat f'.geometric.R f.geometric.R instF' instF τ
              XM XM)
        _ = (τ.app XM ⊗ₘ τ.app XM) ≫
              (μF XM XM ≫ f.geometric.R.map (AddMonObj.add (X := XM))) :=
            Category.assoc _ _ _
    have hSmulHom : (((sheafCompose J (forget CommRingCat.{w})).map aF' ▷
            f'.geometric.R.obj XM) ≫ μF' SR XM ≫
            f'.geometric.R.map (moduleSheafScalarAction S M)) ≫ τ.app XM =
        (RR ◁ τ.app XM) ≫ (((sheafCompose J (forget CommRingCat.{w})).map aF ▷
            f.geometric.R.obj XM) ≫ μF SR XM ≫
            f.geometric.R.map (moduleSheafScalarAction S M)) := by
      calc (((sheafCompose J (forget CommRingCat.{w})).map aF' ▷
              f'.geometric.R.obj XM) ≫
              μF' SR XM ≫ f'.geometric.R.map (moduleSheafScalarAction S M)) ≫
            τ.app XM
          = ((sheafCompose J (forget CommRingCat.{w})).map aF' ▷
              f'.geometric.R.obj XM) ≫
              μF' SR XM ≫
              (f'.geometric.R.map (moduleSheafScalarAction S M) ≫ τ.app XM) := by
            simp only [Category.assoc]
        _ = ((sheafCompose J (forget CommRingCat.{w})).map aF' ▷
              f'.geometric.R.obj XM) ≫
              μF' SR XM ≫ τ.app (SR ⊗ XM) ≫
              f.geometric.R.map (moduleSheafScalarAction S M) := by
            rw [τ.naturality (moduleSheafScalarAction S M)]
        _ = (((sheafCompose J (forget CommRingCat.{w})).map aF' ▷
              f'.geometric.R.obj XM) ≫
              (τ.app SR ⊗ₘ τ.app XM)) ≫
              μF SR XM ≫ f.geometric.R.map (moduleSheafScalarAction S M) := by
            have hμ := hMuNat f'.geometric.R f.geometric.R instF' instF τ SR XM
            calc (((sheafCompose J (forget CommRingCat.{w})).map aF' ▷
                    f'.geometric.R.obj XM) ≫ μF' SR XM ≫ τ.app (SR ⊗ XM)) ≫
                  f.geometric.R.map (moduleSheafScalarAction S M)
                = (((sheafCompose J (forget CommRingCat.{w})).map aF' ▷
                    f'.geometric.R.obj XM) ≫ (μF' SR XM ≫ τ.app (SR ⊗ XM))) ≫
                  f.geometric.R.map (moduleSheafScalarAction S M) :=
                congrArg (· ≫ _) (Category.assoc
                  ((sheafCompose J (forget CommRingCat.{w})).map aF' ▷
                    f'.geometric.R.obj XM) (μF' SR XM) (τ.app (SR ⊗ XM)))
              _ = (((sheafCompose J (forget CommRingCat.{w})).map aF' ▷
                    f'.geometric.R.obj XM) ≫
                    ((τ.app SR ⊗ₘ τ.app XM) ≫ μF SR XM)) ≫
                  f.geometric.R.map (moduleSheafScalarAction S M) :=
                congrArg (· ≫ _) (congrArg (_ ≫ ·) hμ)
              _ = (((sheafCompose J (forget CommRingCat.{w})).map aF' ▷
                    f'.geometric.R.obj XM) ≫
                    (τ.app SR ⊗ₘ τ.app XM)) ≫
                  μF SR XM ≫ f.geometric.R.map (moduleSheafScalarAction S M) := by
                simp only [Category.assoc]
        _ = ((RR ◁ τ.app XM) ≫
              ((sheafCompose J (forget CommRingCat.{w})).map aF ▷
                f.geometric.R.obj XM)) ≫
              μF SR XM ≫ f.geometric.R.map (moduleSheafScalarAction S M) := by
            exact congrArg (· ≫ _) (hExchange _ _ _ _ hAdjTwoInv)
        _ = (RR ◁ τ.app XM) ≫ (((sheafCompose J (forget CommRingCat.{w})).map aF ▷
              f.geometric.R.obj XM) ≫ μF SR XM ≫
              f.geometric.R.map (moduleSheafScalarAction S M)) := by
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
      { val :=
          { app V := ModuleCat.ofHom (X := DF'.val.obj V) (Y := DF.val.obj V)
              { toFun := (τ.app XM).hom.app V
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
                ((τ.app XM).hom.naturality q) x } }
  · intro X Y h
    apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (τ.naturality ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).map h))) V) x

/-- The conjugate map of module pullbacks induced by a ring-compatible map `η` of
inverse images. -/
noncomputable def modulePullbackMapOfEta
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (η : f.geometric.L ⟶ f'.geometric.L)
    (hη : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R S
          f'.structureMap) ≫
      (conjugateEquiv f'.geometric.adj f.geometric.adj η).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
          f.structureMap)) :
    modulePullback R S f ⟶ modulePullback R S f' :=
  (conjugateEquiv (modulePullbackDirectImageAdjunction R S f')
    (modulePullbackDirectImageAdjunction R S f)).symm (moduleDirectImageMapOfEta η hη)

end DirectImageMapOfEta

end CategoryTheory.Sheaf
