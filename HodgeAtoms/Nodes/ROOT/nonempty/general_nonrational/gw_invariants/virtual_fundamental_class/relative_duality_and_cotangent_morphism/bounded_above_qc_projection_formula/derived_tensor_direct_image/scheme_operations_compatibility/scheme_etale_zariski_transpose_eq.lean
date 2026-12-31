module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_open_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedComp_underlying_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.ring_naturality
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Structure-sheaf transpose compatibility of the scheme change-of-topology square,
given the direct-image isomorphism characterized on Zariski sections. -/
@[blueprint "scheme_etale_zariski_transpose_eq"]
theorem schemeEtaleZariskiTransposeEq {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let εX := etaleZariskiRingedToposMorphism X
    let εS := etaleZariskiRingedToposMorphism S
    let c := Classical.choose (schemeEtaleZariskiOpenPullback f)
    let e : S.Opens ≌ AsSmall.{u + 1} S.Opens := AsSmall.equiv
    let chartX := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let Gₓ := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X
      chartX.v chartX.isEtale
    let O := Opens.map f.base ⋙ Gₓ
    let K := etaleTopology (schemeStack X).toSchPseudofunctor
    ∀ (b : (RingedToposMorphism.comp fZ εX).geometric.R ≅
          (RingedToposMorphism.comp εS fE).geometric.R),
      (∀ (F : Sheaf K (Type (u + 1))) (U : AsSmall.{u + 1} S.Opens)
        (x : F.obj.obj (op (O.obj (e.inverse.obj U)))),
        (b.hom.app F).hom.app (op U) x =
          ObjectProperty.homMk ((c.hom.app (e.inverse.obj U)) ≫
            yonedaEquiv.symm x)) →
      let J := AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology S)
      let R := (zariskiLiftedCommRingSheaf.{u,u + 1} S).1
      let S' := structureSheafCommRing (schemeStack X).toSchPseudofunctor
      let : @BraidedCategory (Sheaf J (Type (u + 1))) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      let : @BraidedCategory (Sheaf K (Type (u + 1))) _
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
      let UJ := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} J).functor ⋙
        CommRingObjCat.forget _
      let UK := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} K).functor ⋙
        CommRingObjCat.forget _
      (RingedToposMorphism.comp εS fE).geometric.adj.homEquiv (UJ.obj R) (UK.obj S')
        ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
            (RingedToposMorphism.comp εS fE).geometric).hom.app R ≫
          UK.map (RingedToposMorphism.comp εS fE).structureMap) ≫ b.inv.app (UK.obj S') =
        (RingedToposMorphism.comp fZ εX).geometric.adj.homEquiv (UJ.obj R) (UK.obj S')
        ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
            (RingedToposMorphism.comp fZ εX).geometric).hom.app R ≫
          UK.map (RingedToposMorphism.comp fZ εX).structureMap) := by
  intro hX hS fZ fE εX εS c e chartX Gₓ O K b hb J R S' BcJ BcK UJ UK
  -- Step 1: cancel b.inv via b.hom and split composite transposes
  apply (cancel_mono (b.hom.app (UK.obj S'))).mp
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [ringedComp_underlying_transpose εS fE, ringedComp_underlying_transpose fZ εX]
  -- Step 2: evaluate at an open U and a section s
  ext U s
  let U₀ : S.Opens := e.inverse.obj U.unop
  let a : S.ringCatSheaf.obj.obj (op U₀) := s.down
  -- Helper: transpose of a RingedToposMorphism built from homEquiv.symm β
  have htranspose_symm :
      ∀ {C₁ C₂ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
        {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
        {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
        (g : GeometricMorphism J₁ J₂)
        (β : R₁ ⟶ (ringedDirectImage g).obj R₂),
        letI : @BraidedCategory (Sheaf J₁ (Type (u + 1))) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        letI : @BraidedCategory (Sheaf J₂ (Type (u + 1))) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        let U₁ := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} J₁).functor ⋙
          CommRingObjCat.forget _
        let U₂ := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} J₂).functor ⋙
          CommRingObjCat.forget _
        g.adj.homEquiv (U₁.obj R₁) (U₂.obj R₂)
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g).hom.app R₁ ≫
            U₂.map (((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv R₁ R₂).symm β)) =
          U₁.map β ≫ (RingedToposMorphism.underlyingDirectImageIdentification g).inv.app R₂ := by
    intro C₁ C₂ _ _ J₁ J₂ R₁ R₂ g β U₁ U₂
    have hagr := (RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement g R₁ R₂).2 β
    exact (congrArg (g.adj.homEquiv (U₁.obj R₁) (U₂.obj R₂)) hagr).trans
      (Equiv.apply_symm_apply _ _)
  -- Helper: when direct image is precomposition by F, δ cancels underlyingDirectImageIdentification.inv
  have htranspose_precomp :
      ∀ {C₁ C₂ : Type (u + 1)} [SmallCategory C₁] [SmallCategory C₂]
        {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
        {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
        (F : C₁ ⥤ C₂) [F.IsContinuous J₁ J₂]
        (g : GeometricMorphism J₁ J₂) (hg : g.R = F.sheafPushforwardContinuous (Type (u + 1)) J₁ J₂)
        (h : R₁ ⟶ (F.sheafPushforwardContinuous CommRingCat.{u + 1} J₁ J₂).obj R₂),
        letI : @BraidedCategory (Sheaf J₁ (Type (u + 1))) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        letI : @BraidedCategory (Sheaf J₂ (Type (u + 1))) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        let U₁ := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} J₁).functor ⋙
          CommRingObjCat.forget _
        let U₂ := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} J₂).functor ⋙
          CommRingObjCat.forget _
        let δ := Classical.choose (ringedDirectImage_precomposition F g hg)
        g.adj.homEquiv (U₁.obj R₁) (U₂.obj R₂)
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification g).hom.app R₁ ≫
            U₂.map (((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv R₁ R₂).symm
              (h ≫ δ.hom.app R₂))) =
          U₁.map h ≫ eqToHom (congrArg (fun R => R.obj
            ((sheafCommRingEquivCommRingObj J₂).functor.obj R₂).X) hg.symm) := by
    intro C₁ C₂ _ _ J₁ J₂ R₁ R₂ F _ g hg h U₁ U₂ δ
    rw [htranspose_symm g (h ≫ δ.hom.app R₂), Functor.map_comp, Category.assoc]
    have hδ := Classical.choose_spec (ringedDirectImage_precomposition F g hg) R₂
    dsimp only [U₁] at hδ ⊢
    rw [hδ]
    exact congrArg (U₁.map h ≫ ·)
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Iso.hom_inv_id_app
          (RingedToposMorphism.underlyingDirectImageIdentification g) R₂)).trans
          (Category.comp_id _)))
  -- Step 3: evaluate the four factor transposes on sections
  let chartS := ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object
  let Gₛ := zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    chartS.v chartS.isEtale
  let KS := etaleTopology (schemeStack S).toSchPseudofunctor
  let eX : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let JX := eX.inverse.inducedTopology (Opens.grothendieckTopology X)
  let RX := (zariskiLiftedCommRingSheaf.{u,u + 1} X).1
  let RS := structureSheafCommRing (schemeStack S).toSchPseudofunctor
  let : @BraidedCategory (Sheaf JX (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf KS (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let UJX := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} JX).functor ⋙
    CommRingObjCat.forget _
  let UKS := (Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} KS).functor ⋙
    CommRingObjCat.forget _
  let : Gₛ.IsContinuous (Opens.grothendieckTopology S) KS :=
    openRestriction_isContinuous (schemeStack S).toSchPseudofunctor S Gₛ
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
  let : (e.inverse ⋙ Gₛ).IsContinuous J KS :=
    Functor.isContinuous_comp e.inverse Gₛ J (Opens.grothendieckTopology S) KS
  let : Gₓ.IsContinuous (Opens.grothendieckTopology X) K :=
    openRestriction_isContinuous (schemeStack X).toSchPseudofunctor X Gₓ
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
  let : (eX.inverse ⋙ Gₓ).IsContinuous JX K :=
    Functor.isContinuous_comp eX.inverse Gₓ JX (Opens.grothendieckTopology X) K
  let : (Opens.map f.base ⋙ eX.functor).IsContinuous (Opens.grothendieckTopology S) JX :=
    Functor.isContinuous_comp _ _ (Opens.grothendieckTopology S) (Opens.grothendieckTopology X) JX
  let : (e.inverse ⋙ Opens.map f.base ⋙ eX.functor).IsContinuous J JX :=
    Functor.isContinuous_comp _ _ J (Opens.grothendieckTopology S) JX
  let γS : ∀ W : S.Opens, S.ringCatSheaf.obj.obj (op W) →+*
      globalFunctions (yoneda.obj ((S.restrictFunctor ⋙ Over.forget S).obj W)) := fun W =>
    (representedGlobalSectionsEvaluation ((S.restrictFunctor ⋙ Over.forget S).obj W)).symm.toRingHom.comp
      (S.restrictFunctorΓ.inv.app (op W)).hom
  let γX : ∀ W : X.Opens, X.ringCatSheaf.obj.obj (op W) →+*
      globalFunctions (yoneda.obj ((X.restrictFunctor ⋙ Over.forget X).obj W)) := fun W =>
    (representedGlobalSectionsEvaluation ((X.restrictFunctor ⋙ Over.forget X).obj W)).symm.toRingHom.comp
      (X.restrictFunctorΓ.inv.app (op W)).hom
  have hεS :
      ((εS.geometric.adj.homEquiv (UJ.obj R) (UKS.obj RS)
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification εS.geometric).hom.app R ≫
            UKS.map εS.structureMap)).hom.app U) s =
        ((toSheafify KS (structurePresheaf (schemeStack S).toSchPseudofunctor)).app
          (op (Gₛ.obj U₀)) (γS U₀ a) : (UKS.obj RS).obj.obj (op (Gₛ.obj U₀))) := by
    erw [htranspose_precomp (R₁ := R) (R₂ := RS) (e.inverse ⋙ Gₛ) εS.geometric rfl]
    rfl
  have hfZ :
      ((fZ.geometric.adj.homEquiv (UJ.obj R) (UJX.obj RX)
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification fZ.geometric).hom.app R ≫
            UJX.map fZ.structureMap)).hom.app U) s =
        (ULift.up ((f.toLRSHom.c.app (op U₀)) a) : (UJX.obj RX).obj.obj (op (eX.functor.obj (f ⁻¹ᵁ U₀)))) := by
    erw [htranspose_precomp (R₁ := R) (R₂ := RX) (e.inverse ⋙ Opens.map f.base ⋙ eX.functor) fZ.geometric rfl]
    rfl
  have hεX :
      ((εX.geometric.adj.homEquiv (UJX.obj RX) (UK.obj S')
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification εX.geometric).hom.app RX ≫
            UK.map εX.structureMap)).hom.app (op (eX.functor.obj (f ⁻¹ᵁ U₀))))
          (ULift.up ((f.toLRSHom.c.app (op U₀)) a)) =
        ((toSheafify K (structurePresheaf (schemeStack X).toSchPseudofunctor)).app
          (op (O.obj U₀)) (γX (f ⁻¹ᵁ U₀) ((f.toLRSHom.c.app (op U₀)) a)) :
            (UK.obj S').obj.obj (op (O.obj U₀))) := by
    erw [htranspose_precomp (R₁ := RX) (R₂ := S') (eX.inverse ⋙ Gₓ) εX.geometric rfl]
    rfl
  have hfE :
      ((fE.geometric.adj.homEquiv (UKS.obj RS) (UK.obj S')
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification fE.geometric).hom.app RS ≫
            UK.map fE.structureMap)).hom.app (op (Gₛ.obj U₀)))
          ((toSheafify KS (structurePresheaf (schemeStack S).toSchPseudofunctor)).app
            (op (Gₛ.obj U₀)) (γS U₀ a)) =
        sectionwiseValue (schemeStackMap f) hS hX (Gₛ.obj U₀) (γS U₀ a) := by
    have hsheaf_eval :
        ∀ {C₁ : Type (u + 1)} [Category.{u + 1} C₁] {J₁ : GrothendieckTopology C₁}
          [HasWeakSheafify J₁ CommRingCat.{u + 1}]
          (P : C₁ᵒᵖ ⥤ CommRingCat.{u + 1}) (T : Sheaf J₁ CommRingCat.{u + 1})
          (η : P ⟶ T.obj) (V : C₁ᵒᵖ) (x : P.obj V),
          ((((sheafificationAdjunction J₁ CommRingCat.{u + 1}).homEquiv P T).symm η).hom.app V)
            ((toSheafify J₁ P).app V x) = (η.app V) x := by
      intro C₁ _ J₁ _ P T η V x
      have h1 : (sheafificationAdjunction J₁ CommRingCat.{u + 1}).unit.app P ≫
          (sheafToPresheaf J₁ CommRingCat.{u + 1}).map
            (((sheafificationAdjunction J₁ CommRingCat.{u + 1}).homEquiv P T).symm η) = η :=
        ((sheafificationAdjunction J₁ CommRingCat.{u + 1}).homEquiv_unit P T
          (((sheafificationAdjunction J₁ CommRingCat.{u + 1}).homEquiv P T).symm η)).symm.trans
          (((sheafificationAdjunction J₁ CommRingCat.{u + 1}).homEquiv P T).apply_symm_apply η)
      rw [sheafificationAdjunction_unit_app] at h1
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 V) x
    have hdirect_inv_id :
        ∀ {C₁ C₂ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
          {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
          (g : GeometricMorphism J₁ J₂) (R₂ : Sheaf J₂ CommRingCat.{u + 1})
          (V : C₁ᵒᵖ) (x : ((ringedDirectImage g).obj R₂).obj.obj V),
          (((RingedToposMorphism.underlyingDirectImageIdentification g).inv.app R₂).hom.app V) x =
            x := by
      intro _ _ _ _ _ _ _ _ _ _
      rfl
    have ht := htranspose_symm (inducedEtaleGeometricMorphism (schemeStackMap f) hS hX)
      (structureSheafRingMap (schemeStackMap f) hS hX)
    have hval := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ht) (op (Gₛ.obj U₀)))
      ((toSheafify KS (structurePresheaf (schemeStack S).toSchPseudofunctor)).app
        (op (Gₛ.obj U₀)) (γS U₀ a))
    refine hval.trans ?_
    refine (hdirect_inv_id (inducedEtaleGeometricMorphism (schemeStackMap f) hS hX) S'
      (op (Gₛ.obj U₀)) _).trans ?_
    exact hsheaf_eval (structurePresheaf (schemeStack S).toSchPseudofunctor)
      ((ringedDirectImage (inducedEtaleGeometricMorphism (schemeStackMap f) hS hX)).obj S')
      _ (op (Gₛ.obj U₀)) (γS U₀ a)
  -- Step 4: rewrite LHS and RHS using hεS, hfE, hfZ, hεX, hb
  have hlhs :
      ((εS.geometric.adj.homEquiv (UJ.obj R) (UKS.obj RS)
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification εS.geometric).hom.app R ≫
            UKS.map εS.structureMap) ≫
        εS.geometric.R.map (fE.geometric.adj.homEquiv (UKS.obj RS) (UK.obj S')
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification fE.geometric).hom.app RS ≫
            UK.map fE.structureMap))).hom.app U) s =
        sectionwiseValue (schemeStackMap f) hS hX (Gₛ.obj U₀) (γS U₀ a) := by
    change ((fE.geometric.adj.homEquiv (UKS.obj RS) (UK.obj S')
        ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification fE.geometric).hom.app RS ≫
          UK.map fE.structureMap)).hom.app (op (Gₛ.obj U₀)))
        (((εS.geometric.adj.homEquiv (UJ.obj R) (UKS.obj RS)
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification εS.geometric).hom.app R ≫
            UKS.map εS.structureMap)).hom.app U) s) = _
    rw [hεS, hfE]
  have hrhs :
      (((fZ.geometric.adj.homEquiv (UJ.obj R) (UJX.obj RX)
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification fZ.geometric).hom.app R ≫
            UJX.map fZ.structureMap) ≫
        fZ.geometric.R.map (εX.geometric.adj.homEquiv (UJX.obj RX) (UK.obj S')
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification εX.geometric).hom.app RX ≫
            UK.map εX.structureMap))) ≫ b.hom.app (UK.obj S')).hom.app U) s =
        ObjectProperty.homMk ((c.hom.app U₀) ≫
          yonedaEquiv.symm ((toSheafify K (structurePresheaf (schemeStack X).toSchPseudofunctor)).app
            (op (O.obj U₀)) (γX (f ⁻¹ᵁ U₀) ((f.toLRSHom.c.app (op U₀)) a)) :
              (UK.obj S').obj.obj (op (O.obj U₀)))) := by
    change ((b.hom.app (UK.obj S')).hom.app U)
        (((εX.geometric.adj.homEquiv (UJX.obj RX) (UK.obj S')
          ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification εX.geometric).hom.app RX ≫
            UK.map εX.structureMap)).hom.app (op (eX.functor.obj (f ⁻¹ᵁ U₀))))
          (((fZ.geometric.adj.homEquiv (UJ.obj R) (UJX.obj RX)
            ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification fZ.geometric).hom.app R ≫
              UJX.map fZ.structureMap)).hom.app U) s)) = _
    rw [hfZ, hεX]
    exact hb (UK.obj S') U.unop _
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  -- Step 5: compare sheaf morphisms by precomposing with the isomorphism c.inv.app U₀
  apply ObjectProperty.hom_ext
  apply (cancel_epi (c.inv.app U₀)).mp
  change c.inv.app U₀ ≫ (sectionwiseValue (schemeStackMap f) hS hX (Gₛ.obj U₀) (γS U₀ a)).hom =
    c.inv.app U₀ ≫ c.hom.app U₀ ≫
      yonedaEquiv.symm ((toSheafify K (structurePresheaf (schemeStack X).toSchPseudofunctor)).app
        (op (O.obj U₀)) (γX (f ⁻¹ᵁ U₀) ((f.toLRSHom.c.app (op U₀)) a)) :
          (UK.obj S').obj.obj (op (O.obj U₀)))
  rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  ext V v
  have hc := Classical.choose_spec (schemeEtaleZariskiOpenPullback f) U₀ V v
  -- Step 6: scheme-level identity for globalFunctionsMap along morphismRestrict f U₀
  have hscheme :
      globalFunctionsMap (AlgSpace.ofScheme.map (morphismRestrict f U₀)).hom (γS U₀ a) =
        γX (f ⁻¹ᵁ U₀) ((f.toLRSHom.c.app (op U₀)) a) := by
    apply Subtype.ext
    funext j
    erw [globalFunctionsMap_apply_val]
    change Scheme.Γ.map (j.val ≫ morphismRestrict f U₀).op
        ((S.restrictFunctorΓ.inv.app (op U₀)) a) =
      Scheme.Γ.map j.val.op
        ((X.restrictFunctorΓ.inv.app (op (f ⁻¹ᵁ U₀))) ((f.toLRSHom.c.app (op U₀)) a))
    have hop : (j.val ≫ morphismRestrict f U₀).op = (morphismRestrict f U₀).op ≫ j.val.op := rfl
    rw [hop, Functor.map_comp]
    apply congrArg (Scheme.Γ.map j.val.op)
    have hmapEq : S.restrictFunctorΓ.inv.app (op U₀) ≫ (morphismRestrict f U₀).appTop =
        f.app U₀ ≫ X.restrictFunctorΓ.inv.app (op (f ⁻¹ᵁ U₀)) := by
      have hnatf := f.toLRSHom.c.naturality (eqToHom U₀.isOpenEmbedding_obj_top).op
      change S.presheaf.map (eqToHom U₀.isOpenEmbedding_obj_top).op ≫ (morphismRestrict f U₀).appTop =
        f.app U₀ ≫ X.presheaf.map (eqToHom (f ⁻¹ᵁ U₀).isOpenEmbedding_obj_top).op
      rw [morphismRestrict_appTop]
      have hmapc :
          ((TopCat.Presheaf.pushforward CommRingCat f.toLRSHom.base).obj X.presheaf).map
              (eqToHom U₀.isOpenEmbedding_obj_top).op ≫
            X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U₀ ⊤)).op =
            X.presheaf.map (eqToHom (f ⁻¹ᵁ U₀).isOpenEmbedding_obj_top).op := by
        refine (X.presheaf.map_comp
          ((Opens.map f.base).map (eqToHom U₀.isOpenEmbedding_obj_top)).op
          (eqToHom (image_morphismRestrict_preimage f U₀ ⊤)).op).symm.trans ?_
        rfl
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hnatf).trans
          ((Category.assoc _ _ _).trans (congrArg (f.app U₀ ≫ ·) hmapc)))
    exact ConcreteCategory.congr_hom hmapEq a
  -- Combine hc, naturality of toSheafify, and hscheme
  have hnat := ConcreteCategory.congr_hom
    ((toSheafify K (structurePresheaf (schemeStack X).toSchPseudofunctor)).naturality v.op)
    (γX (f ⁻¹ᵁ U₀) ((f.toLRSHom.c.app (op U₀)) a))
  have hmap : (structurePresheaf (schemeStack X).toSchPseudofunctor).map v.op
      (γX (f ⁻¹ᵁ U₀) ((f.toLRSHom.c.app (op U₀)) a)) =
      globalFunctionsMap (((c.inv.app U₀).app V) v).1.hom (γS U₀ a) := by
    rw [hc]
    change globalFunctionsMap v.φ.hom (γX (f ⁻¹ᵁ U₀) ((f.toLRSHom.c.app (op U₀)) a)) =
      globalFunctionsMap (v.φ.hom ≫ (AlgSpace.ofScheme.map (morphismRestrict f U₀)).hom) (γS U₀ a)
    rw [← hscheme]
    exact globalFunctionsMap_comp_apply _ _ _
  change ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
      (structurePresheaf (schemeStack X).toSchPseudofunctor)).app V
      (globalFunctionsMap (((c.inv.app U₀).app V) v).1.hom (γS U₀ a)) =
    ((UK.obj S').obj.map v.op)
      ((toSheafify K (structurePresheaf (schemeStack X).toSchPseudofunctor)).app
        (op (O.obj U₀)) (γX (f ⁻¹ᵁ U₀) ((f.toLRSHom.c.app (op U₀)) a)))
  rw [sheafificationAdjunction_unit_app, ← hmap]
  exact hnat

end HodgeAtoms.SchemeEtaleZariski
