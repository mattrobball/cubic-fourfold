module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

/-- The module pullback along the slice-transport ringed-topos morphism of a
representable étale chart, whose structure map is transported from the
sectionwise-identity ringed inverse image isomorphism by the canonical
structure-sheaf identification of the chart, is the canonical slice-module
transport of the chart. -/
@[blueprint "stack_projective_bundle_etale_chart_slice_transport_module"]
theorem chartEtaleSliceTransportModule {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    let J := etaleTopology Y.toSchPseudofunctor
    let K := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let S := structureSheafCommRing (schemeStack T).toSchPseudofunctor
    ∀ (hDense : (sliceChartFunctor hY Z).IsDenseSubsite K (J.over Z)),
    letI := hDense
    let F := (sliceChartFunctor hY Z).sheafPushforwardContinuous (Type (u + 1)) K (J.over Z)
    let gA : GeometricMorphism (J.over Z) K :=
      { L := F.asEquivalence.functor, R := F.asEquivalence.inverse,
        adj := F.asEquivalence.toAdjunction }
    ∀ (sA : (Sheaf.ringedInverseImage gA).obj (R.over Z) ≅
        ((sliceChartFunctor hY Z).sheafPushforwardContinuous
          CommRingCat.{u + 1} K (J.over Z)).obj (R.over Z))
      (hsAring : ∀ (V : (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)ᵒᵖ)
        (y : ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).obj
          ((Sheaf.ringedInverseImage gA).obj (R.over Z))).obj.obj V),
        ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map sA.hom).hom.app V y = y)
      (hsAinvRing : ∀ (V : (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)ᵒᵖ)
        (y : ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).obj
          (((sliceChartFunctor hY Z).sheafPushforwardContinuous
            CommRingCat.{u + 1} K (J.over Z)).obj (R.over Z))).obj.obj V),
        ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map sA.inv).hom.app V y = y),
    let vA : Sheaf.RingedToposMorphism (R.over Z) S :=
      ⟨gA, sA.hom ≫ (normalChartSliceStructureIso hY Z).hom⟩
    Nonempty (Sheaf.modulePullback (R.over Z) S vA ≅
      normalChartSliceModules hY Z) := by
  intro Z J K R S hDense F gA sA hsAring hsAinvRing
  letI : @BraidedCategory (Sheaf (J.over Z) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits gA.L := gA.preservesFiniteLimits
  letI : gA.L.Braided := Functor.Braided.ofChosenFiniteProducts gA.L
  have hμ (X Z' : Sheaf (J.over Z) (Type (u + 1))) :
      Functor.LaxMonoidal.μ gA.L X Z' = 𝟙 (gA.L.obj X ⊗ gA.L.obj Z') := by
    refine CartesianMonoidalCategory.hom_ext (X := gA.L.obj X) (Y := gA.L.obj Z')
      (Functor.LaxMonoidal.μ gA.L X Z') (𝟙 _) ?_ ?_
    · exact (Functor.Monoidal.μ_fst gA.L X Z').trans (Category.id_comp _).symm
    · exact (Functor.Monoidal.μ_snd gA.L X Z').trans (Category.id_comp _).symm
  let A := (Sheaf.sheafCommRingEquivCommRingObj (J.over Z)).functor.obj (R.over Z)
  letI : CommRingObj A.X := A.commRingObj
  let B := (Sheaf.ringedInverseImage gA).obj (R.over Z)
  let P := ringCatSheaf B
  let Q := ringCatSheaf (R.over Z)
  let Sring := ringCatSheaf
    (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor)
  let σ : P ≅ Sring := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).mapIso
    (sA ≪≫ normalChartSliceStructureIso hY Z)
  let αmd : P ⟶ ((𝟭 (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)).sheafPushforwardContinuous
      RingCat.{u + 1} K K).obj Sring :=
    σ.hom ≫ (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app Sring
  let β : Sring ⟶ ((𝟭 (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)).sheafPushforwardContinuous
      RingCat.{u + 1} K K).obj P := σ.inv
  have hαβ : αmd ≫ β = 𝟙 P := by
    change (σ.hom ≫ 𝟙 _) ≫ σ.inv = 𝟙 P
    simp
  have hβα : β ≫ αmd = 𝟙 Sring := by
    change σ.inv ≫ (σ.hom ≫ 𝟙 _) = 𝟙 Sring
    simp
  let d : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor ≌
      AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor :=
    CategoryTheory.Equivalence.refl
  letI : d.functor.IsContinuous K K := by
    change (𝟭 (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)).IsContinuous K K
    infer_instance
  letI : d.inverse.IsContinuous K K := by
    change (𝟭 (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)).IsContinuous K K
    infer_instance
  let E := SheafOfModules.pushforwardPushforwardEquivalence (S := Sring) (R := P) d β αmd
    (by
      apply NatTrans.ext
      funext V
      change P.obj.map (𝟙 V) = αmd.hom.app V ≫ β.hom.app V
      rw [P.obj.map_id V]
      exact (congrArg (fun f : P ⟶ P => f.hom.app V) hαβ).symm)
    (by
      apply NatTrans.ext
      funext V
      let a : P.obj.obj V ⟶ Sring.obj.obj V := αmd.hom.app V
      let b : Sring.obj.obj V ⟶ P.obj.obj V := β.hom.app V
      change b ≫ a ≫ Sring.obj.map (𝟙 V) = 𝟙 (Sring.obj.obj V)
      have h : b ≫ a = 𝟙 (Sring.obj.obj V) :=
        congrArg (fun f : Sring ⟶ Sring => f.hom.app V) hβα
      rw [Sring.obj.map_id V, Category.comp_id, h])
  let ψ : P ⟶ ((sliceChartFunctor hY Z).sheafPushforwardContinuous
      RingCat.{u + 1} K (J.over Z)).obj Q :=
    (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map sA.hom
  let φ : Sring ⟶ ((sliceChartFunctor hY Z).sheafPushforwardContinuous
      RingCat.{u + 1} K (J.over Z)).obj Q :=
    (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map
      (normalChartSliceStructureIso hY Z).inv
  have hs : (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification gA).inv.app
      (R.over Z) = 𝟙 (gA.L.obj A.X) := by
    ext V x
    rfl
  have comparison : Sheaf.moduleInverseImage gA (R.over Z) ≅
      SheafOfModules.pushforward (F := sliceChartFunctor hY Z) ψ := by
    refine NatIso.ofComponents (fun M => ?_) ?_
    · let I := (Sheaf.moduleInverseImage gA (R.over Z)).obj M
      let N := (SheafOfModules.pushforward (F := sliceChartFunctor hY Z) ψ).obj M
      let X := (SheafOfModules.toSheaf (ringCatSheaf (R.over Z)) ⋙
        sheafCompose (J.over Z) (forget AddCommGrpCat.{u + 1})).obj M
      let : AddGrpObj X := Sheaf.moduleSheafAdditiveObject (R.over Z) M
      refine (SheafOfModules.fullyFaithfulForget P).preimageIso
        (PresheafOfModules.isoMk (M₁ := I.val) (M₂ := N.val) (fun V => ?_) ?_)
      · exact (show I.val.obj V ≃ₗ[P.obj.obj V] N.val.obj V from
          { toFun := fun x => x
            invFun := fun x => x
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := by
              intro a b
              change (Functor.LaxMonoidal.μ gA.L X X ≫
                gA.L.map (AddMonObj.add (X := X))).hom.app V (a, b) = _
              rw [hμ]
              rfl
            map_smul' := by
              intro c x
              change (((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
                  gA).inv.app (R.over Z) ▷ gA.L.obj X) ≫
                Functor.LaxMonoidal.μ gA.L A.X X ≫
                gA.L.map (Sheaf.moduleSheafScalarAction (R.over Z) M)).hom.app V (c, x) = _
              have hmorph : (𝟙 (gA.L.obj A.X) ▷ gA.L.obj X) ≫
                  𝟙 (gA.L.obj A.X ⊗ gA.L.obj X) ≫
                  gA.L.map (Sheaf.moduleSheafScalarAction (R.over Z) M) =
                  gA.L.map (Sheaf.moduleSheafScalarAction (R.over Z) M) := by
                erw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp]
              rw [hs, hμ]
              erw [hmorph]
              change (Sheaf.moduleSheafScalarAction (R.over Z) M).hom.app
                  (op ((sliceChartFunctor hY Z).obj V.unop)) (c, x) =
                (Sheaf.moduleSheafScalarAction (R.over Z) M).hom.app
                  (op ((sliceChartFunctor hY Z).obj V.unop))
                  (((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map
                    sA.hom).hom.app V c, x)
              rw [hsAring] }).toModuleIso
      · intro V W f
        ext x
        rfl
    · intro M N f
      ext V x
      rfl
  letI : (SheafOfModules.pushforward (F := 𝟭
      (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)) αmd).IsRightAdjoint :=
    E.toAdjunction.isRightAdjoint
  let pull := SheafOfModules.pullback (F := 𝟭
    (AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)) (J := K) (K := K) αmd
  let pullIso : pull ≅ E.functor :=
    Adjunction.leftAdjointUniq (SheafOfModules.pullbackPushforwardAdjunction αmd)
      E.toAdjunction
  have hβψ : β ≫ ψ = φ := by
    ext V x
    change ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map sA.hom).hom.app V
        (((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map sA.inv).hom.app V
          (((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map
            (normalChartSliceStructureIso hY Z).inv).hom.app V x)) =
      ((sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map
        (normalChartSliceStructureIso hY Z).inv).hom.app V x
    rw [hsAring, hsAinvRing]
  exact ⟨Functor.isoWhiskerRight comparison pull ≪≫
    Functor.isoWhiskerLeft (SheafOfModules.pushforward (F := sliceChartFunctor hY Z) ψ)
      pullIso ≪≫
    SheafOfModules.pushforwardComp β ψ ≪≫
    SheafOfModules.pushforwardCongr hβψ⟩

end HodgeAtoms.Stack
