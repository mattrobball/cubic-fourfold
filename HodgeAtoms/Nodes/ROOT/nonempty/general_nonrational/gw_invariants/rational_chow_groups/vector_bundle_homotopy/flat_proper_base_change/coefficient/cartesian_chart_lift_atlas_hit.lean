module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.cartesian_chart_lift_whisker
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_fibre_product_atlas_comparison_rep
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.bicategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.space_rep_presentation_hit_of_iso
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_fibre_product_atlas_comparison_map_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_fibre_product_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.pointTrans_schemeStackMap_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_modification_of_hom
import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.def.stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import TauCeti.AlgebraicGeometry.Morphisms.ResidueFieldFactorization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Atlas step of `cartesianChartLift_package` with the point-hit clause:
for charts `aW`, `aT` as in `cartesianChartLift_atlas`, the scheme `C`
there, every point of `W ×_Y T` whose two projections come from points
`uW` of `UW` and `uT` of `UT` under the charts is hit by `rWT` at a point
of `C`. Step of `cartesian_chart_lift_package`. -/
@[blueprint "cartesian_chart_lift_atlas_hit"]
theorem cartesianChartLift_atlas_hit {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (W : IntegralClosedSubstack X) (T : IntegralClosedSubstack Y')
    (UW : Scheme.{u})
    (aW : StackInGroupoids.Hom (schemeStack UW) W.W.toStack)
    (haW : IsRepresentableWith (HoldsViaSome @Etale) aW)
    (UT : Scheme.{u})
    (aT : StackInGroupoids.Hom (schemeStack UT) T.W.toStack)
    (haT : IsRepresentableWith (HoldsViaSome @Etale) aT) :
    ∃ (C : Scheme.{u})
      (rWT : StackInGroupoids.Hom (schemeStack C)
        (twoFibreProductStack
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left)))
      (fW : C ⟶ UW) (fT : C ⟶ UT)
      (pT : UT ⟶ Spec (CommRingCat.of K)) (pC : C ⟶ Spec (CommRingCat.of K)),
      IsRepresentableWith (HoldsViaSome @Etale) rWT ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (rWT.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left)))
        ((HodgeAtoms.schemeStackMap fW).vcomp aW)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (rWT.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left)))
        ((HodgeAtoms.schemeStackMap fT).vcomp aT)) ∧
      pC = fT ≫ pT ∧
      LocallyOfFiniteType pC ∧
      ∀ (wz : StackPoints
          (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left)))
        (uW : UW) (uT : UT),
        StackPoints.ofScheme aW uW =
            stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              ((W.W.inclusionOver X).left.vcomp p.left)
              ((T.W.inclusionOver Y').left.vcomp g.left)) wz →
        StackPoints.ofScheme aT uT =
            stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              ((W.W.inclusionOver X).left.vcomp p.left)
              ((T.W.inclusionOver Y').left.vcomp g.left)) wz →
        ∃ c : C, StackPoints.ofScheme rWT c = wz := by
  classical
  set fR : StackInGroupoids.Hom W.W.toStack Y.X :=
    (W.W.inclusionOver X).left.vcomp p.left with hfR
  set gR : StackInGroupoids.Hom T.W.toStack Y.X :=
    (T.W.inclusionOver Y').left.vcomp g.left with hgR
  obtain ⟨R, -⟩ := (hY.1.isAlgebraicStack.diagonal UW (aW.vcomp fR)).2.2 UT
    (aT.vcomp gR)
  obtain ⟨cc, e1, e2, hcoh⟩ :=
    twoFibreProduct_atlasComparison_mapData fR gR aW aT R
  have hrep := fun (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} fR gR)
      (R₁ : SpaceRep aW (t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fR gR))
      (R₂ : SpaceRep aT (t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fR gR)) =>
    twoFibreProduct_atlasComparison_fibreProductRepresentation
      fR gR aW aT R cc e1 e2 hcoh t R₁ R₂
  have hcE : IsRepresentableWith (HoldsViaSome @Etale) cc := by
    haveI : MorphismProperty.IsStableUnderComposition @Etale :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    refine ⟨fun T => inferInstance, (twoFibreProductStack fR gR).isGroupoid,
      fun T t => ?_⟩
    obtain ⟨R₁, h₁⟩ := haW.2.2 T
      (t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fR gR)
    obtain ⟨R₂, h₂⟩ := haT.2.2 T
      (t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fR gR)
    obtain ⟨S, p₁, p₂, hpb, hS⟩ := hrep T t R₁ R₂
    exact ⟨S, hS ▸ holdsViaSome_of_isPullback hpb h₁ h₂⟩
  obtain ⟨C0, aπ, hπ⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let πet : EtalePresentation R.space := ⟨C0, aπ, hπ⟩
  let wπ : (schemeStack C0).toSchPseudofunctor.StrongTrans
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
    HodgeAtoms.Stack.ofPresheafHom aπ
  set rWT := wπ.vcomp cc with hrWTdef
  have hrWT : IsRepresentableWith (HoldsViaSome @Etale) rWT :=
    compositionRepresentableEtale _ _
      (etalePresentation_representable πet).1 hcE
  let fW : C0 ⟶ UW := yoneda.preimage (aπ ≫ R.toSource)
  let fT : C0 ⟶ UT := yoneda.preimage (aπ ≫ R.toBase)
  have hToSrc : R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (aW.vcomp fR) (aT.vcomp gR) ≅
      HodgeAtoms.Stack.ofPresheafHom R.toSource := by
    have thin (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x y : (schemeStack UW).toSchPseudofunctor.obj b) (k l : x ⟶ y) : k = l := by
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj UW).obj b.as)) := x
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj UW).obj b.as)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    let v := R.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (aW.vcomp fR) (aT.vcomp gR)
    let w := HodgeAtoms.Stack.ofPresheafHom R.toSource
    have component (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj b) :
        (v.app b).toFunctor.obj x = (w.app b).toFunctor.obj x := rfl
    exact Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (component b x))
        (by intros; exact thin b _ _ _ _)))
      (by intros; ext x; exact thin _ _ _ _ _)
  let E : (schemeStack C0).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (aW.vcomp fR) (aT.vcomp gR)) :=
    (HodgeAtoms.Stack.ofPresheafHom aπ).vcomp R.bicategoricalEquivalence.hom
  have Hsrc : @CategoryTheory.Iso _ (CategoryTheory.Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C0).toSchPseudofunctor)
        (G := (schemeStack UW).toSchPseudofunctor))
        (E.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (aW.vcomp fR) (aT.vcomp gR)))
        (HodgeAtoms.schemeStackMap (yoneda.preimage (aπ ≫ R.toSource))) :=
      (α_ (HodgeAtoms.Stack.ofPresheafHom aπ) R.bicategoricalEquivalence.hom _) ≪≫
        Bicategory.whiskerLeftIso _ hToSrc ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp aπ R.toSource).symm ≪≫
        eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap
          (yoneda.map_preimage _).symm) ≪≫
        eqToIso (HodgeAtoms.schemeStackMap_def _).symm
  have Hbase : @CategoryTheory.Iso _ (CategoryTheory.Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C0).toSchPseudofunctor)
        (G := (schemeStack UT).toSchPseudofunctor))
        (E.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (aW.vcomp fR) (aT.vcomp gR)))
        (HodgeAtoms.schemeStackMap (yoneda.preimage (aπ ≫ R.toBase))) :=
      (α_ (HodgeAtoms.Stack.ofPresheafHom aπ) R.bicategoricalEquivalence.hom _) ≪≫
        Bicategory.whiskerLeftIso _ R.bicategoricalEquivalenceToBase ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp aπ R.toBase).symm ≪≫
        eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap
          (yoneda.map_preimage _).symm) ≪≫
        eqToIso (HodgeAtoms.schemeStackMap_def _).symm
  obtain ⟨HRW⟩ := cartesianChartLift_whiskerComp wπ cc R.bicategoricalEquivalence.hom
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fR gR)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (aW.vcomp fR) (aT.vcomp gR)) aW
    (HodgeAtoms.schemeStackMap fW) e1 Hsrc
  obtain ⟨HRT⟩ := cartesianChartLift_whiskerComp wπ cc R.bicategoricalEquivalence.hom
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fR gR)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (aW.vcomp fR) (aT.vcomp gR)) aT
    (HodgeAtoms.schemeStackMap fT) e2 Hbase
  let S_T := T.W.toStackOver Y'
  have hstr_nat : ∀ {S' : Scheme.{u}}
      (t : StackInGroupoids.Hom (schemeStack S') T.W.toStack) (v : C0 ⟶ S'),
      S_T.str ((t.app (.mk (op C0))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (C0 ⟶ S')) from ⟨⟨v⟩⟩)) =
      v ≫ S_T.str ((t.app (.mk (op S'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S' ⟶ S')) from ⟨⟨𝟙 S'⟩⟩)) := by
    intro S' t v
    let xT := (t.app (.mk (op S'))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (S' ⟶ S')) from ⟨⟨𝟙 S'⟩⟩)
    let i₁ := (Cat.Hom.toNatIso (t.naturality v.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (S' ⟶ S')) from ⟨⟨𝟙 S'⟩⟩)
    let i₂ := (Cat.Hom.toNatIso (S_T.toBase.naturality v.op.toLoc)).app xT
    let i₀ : ((schemeStack S').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S' ⟶ S')) from ⟨⟨𝟙 S'⟩⟩) ≅
        (show ULift.{u + 1} (Discrete (C0 ⟶ S')) from ⟨⟨v⟩⟩) :=
      eqToIso (by
        change (⟨⟨v ≫ 𝟙 S'⟩⟩ : ULift.{u + 1} (Discrete (C0 ⟶ S'))) = ⟨⟨v⟩⟩
        rw [Category.comp_id])
    let iso := i₂.symm ≪≫ (S_T.toBase.app (.mk (op C0))).toFunctor.mapIso
      (i₁.symm ≪≫ (t.app (.mk (op C0))).toFunctor.mapIso i₀)
    exact (hom_eq (yoneda.obj (Spec (CommRingCat.of K))) iso.hom).symm
  let pT : UT ⟶ Spec (CommRingCat.of K) :=
    S_T.str ((aT.app (.mk (op UT))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (UT ⟶ UT)) from ⟨⟨𝟙 UT⟩⟩))
  let compW : StackOver.Hom (W.W.toStackOver X) Y :=
    (show StackOver.toOver (W.W.toStackOver X) ⟶ StackOver.toOver X from
      (W.W.inclusionOver X)) ≫
    (show StackOver.toOver X ⟶ StackOver.toOver Y from p)
  let compT : StackOver.Hom (T.W.toStackOver Y') Y :=
    (show StackOver.toOver (T.W.toStackOver Y') ⟶ StackOver.toOver Y' from
      (T.W.inclusionOver Y')) ≫
    (show StackOver.toOver Y' ⟶ StackOver.toOver Y from g)
  set WTOver := StackOver.twoFibreProduct compW compT with hWTOver
  let pC : C0 ⟶ Spec (CommRingCat.of K) :=
    WTOver.str ((rWT.app (.mk (op C0))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (C0 ⟶ C0)) from ⟨⟨𝟙 C0⟩⟩))
  have hWTft : dmFiniteTypeProperStacks.IsFiniteTypeStack WTOver :=
    twoFibreProduct_finiteType _ _
      (closedSubstack_inherits_stack_properties X W).1 hY.1
      (closedSubstack_inherits_stack_properties Y' T).1
      (closedSubstack_inherits_stack_properties X W).2.1 hY.2.1
      (closedSubstack_inherits_stack_properties Y' T).2.1
      (closedSubstack_inherits_stack_properties X W).2.2 hY.2.2
      (closedSubstack_inherits_stack_properties Y' T).2.2
  have hLFT : LocallyOfFiniteType pC :=
    chart_locallyOfFiniteType WTOver hWTft C0 rWT hrWT
  let xC : T.W.toStack.toSchPseudofunctor.obj (.mk (op C0)) :=
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fR gR).app (.mk (op C0))).toFunctor.obj
      ((rWT.app (.mk (op C0))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (C0 ⟶ C0)) from ⟨⟨𝟙 C0⟩⟩))
  have step1 : pC = S_T.str xC :=
    (StackOver.twoFibreProductSnd compW compT).str_app C0 _ |>.symm
  let yC : T.W.toStack.toSchPseudofunctor.obj (.mk (op C0)) :=
    (((HodgeAtoms.schemeStackMap fT).vcomp aT).app (.mk (op C0))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (C0 ⟶ C0)) from ⟨⟨𝟙 C0⟩⟩)
  have step2 : S_T.str xC = S_T.str yC :=
    hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
      ((S_T.toBase.app (.mk (op C0))).toFunctor.map
        ((HRT.hom.as.app (.mk (op C0))).toNatTrans.app
          (show ULift.{u + 1} (Discrete (C0 ⟶ C0)) from ⟨⟨𝟙 C0⟩⟩)))
  have hobj1 : ((HodgeAtoms.schemeStackMap fT).app (.mk (op C0))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (C0 ⟶ C0)) from ⟨⟨𝟙 C0⟩⟩) =
      (show ULift.{u + 1} (Discrete (C0 ⟶ UT)) from ⟨⟨fT⟩⟩) := by
    have h := schemeStackMap_app_obj_point fT (ψ := 𝟙 C0) (b := op C0)
    rw [Category.id_comp] at h
    exact h
  have hobj : (((HodgeAtoms.schemeStackMap fT).vcomp aT).app (.mk (op C0))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (C0 ⟶ C0)) from ⟨⟨𝟙 C0⟩⟩) =
      (aT.app (.mk (op C0))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (C0 ⟶ UT)) from ⟨⟨fT⟩⟩) :=
    congrArg ((aT.app (.mk (op C0))).toFunctor.obj) hobj1
  have step3 : S_T.str yC = fT ≫ pT := by
    have hyC : yC = (aT.app (.mk (op C0))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (C0 ⟶ UT)) from ⟨⟨fT⟩⟩) := hobj
    rw [hyC]
    exact hstr_nat aT fT
  have hpCeq : pC = fT ≫ pT := step1.trans (step2.trans step3)
  have HRW' : Pseudofunctor.StrongTrans.Modification
      (rWT.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fR gR))
      ((HodgeAtoms.schemeStackMap fW).vcomp aW) := HRW.hom.as
  have HRT' : Pseudofunctor.StrongTrans.Modification
      (rWT.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fR gR))
      ((HodgeAtoms.schemeStackMap fT).vcomp aT) := HRT.hom.as
  have hhit : ∀ (wz : StackPoints (twoFibreProductStack fR gR))
        (uW : UW) (uT : UT),
        StackPoints.ofScheme aW uW =
            stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fR gR) wz →
        StackPoints.ofScheme aT uT =
            stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fR gR) wz →
        ∃ c : C0, StackPoints.ofScheme rWT c = wz := by
    intro wz uW uT hW0 hT0
    obtain ⟨az, haz⟩ := StackPoints.exists_rep wz
    obtain ⟨S, hS, x⟩ := az
    have hpt : ∀ {G : StackInGroupoids.{u}} {Z : Scheme.{u}}
        (β : G.toSchPseudofunctor.obj (.mk (op Z))) (hZ : IsSpecOfField Z) (s : Z),
        StackPoints.ofScheme (pointTrans G.toSchPseudofunctor Z β) s =
          StackPoints.mk ⟨Z, hZ, β⟩ := by
      intro G Z β hZ s
      refine Quot.sound ⟨Spec (Z.residueField s),
        ⟨Z.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
        Z.fromSpecResidueField s, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso
          (G.toSchPseudofunctor.mapId (.mk (op (Spec (Z.residueField s)))))).app _ ≪≫
        (G.toSchPseudofunctor.map (Z.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso
            (G.toSchPseudofunctor.mapId (.mk (op Z)))).app β)
    have hpull : ∀ {G : StackInGroupoids.{u}} {Z L : Scheme.{u}}
        (β : G.toSchPseudofunctor.obj (.mk (op Z))) (hZ : IsSpecOfField Z)
        (hL : IsSpecOfField L) (i : L ⟶ Z),
        StackPoints.mk ⟨L, hL, (G.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj β⟩ =
          StackPoints.mk ⟨Z, hZ, β⟩ := by
      intro G Z L β hZ hL i
      refine Quot.sound ⟨L, hL, 𝟙 L, i, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (G.toSchPseudofunctor.mapId (.mk (op L)))).app _
    have hfst : stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fR gR) wz =
        StackPoints.mk ⟨S, hS, x.fst⟩ := by
      rw [← haz]
      simp only [StackPoints.mk_eq_quot_mk]
      exact stackPointsMap_mk _ S hS x
    have hsnd : stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fR gR) wz =
        StackPoints.mk ⟨S, hS, x.snd⟩ := by
      rw [← haz]
      simp only [StackPoints.mk_eq_quot_mk]
      exact stackPointsMap_mk _ S hS x
    have hS0 := hS
    obtain ⟨K0, hK0, ⟨eS⟩⟩ := hS0
    letI : Field K0 := hK0.toField
    let s0 : S := eS.inv (IsLocalRing.closedPoint K0)
    let qW := pointTrans W.W.toStack.toSchPseudofunctor S x.fst
    have hW : StackPoints.ofScheme aW uW = StackPoints.ofScheme qW s0 :=
      hW0.trans (hfst.trans (hpt x.fst hS s0).symm)
    obtain ⟨L1, hL1, iW1, j1, hiW1, hj1, ⟨isoW1⟩⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint aW qW uW s0 hW
    have αW1 : (aW.app ⟨op L1⟩).toFunctor.obj (ULift.up (Discrete.mk iW1)) ≅
        (W.W.toStack.toSchPseudofunctor.map j1.op.toLoc).toFunctor.obj x.fst := isoW1
    have hL10 := hL1
    obtain ⟨K1, hK1, ⟨eS1⟩⟩ := hL10
    letI : Field K1 := hK1.toField
    let l1 : L1 := eS1.inv (IsLocalRing.closedPoint K1)
    set x1 := ((twoFibreProductStack fR gR).toSchPseudofunctor.map
      j1.op.toLoc).toFunctor.obj x with hx1def
    let qT1 := pointTrans T.W.toStack.toSchPseudofunctor L1 x1.snd
    have hT : StackPoints.ofScheme aT uT = StackPoints.ofScheme qT1 l1 := by
      have h1 : StackPoints.ofScheme qT1 l1 =
          StackPoints.mk ⟨L1, hL1, x1.snd⟩ := hpt x1.snd hL1 l1
      have h2 : StackPoints.mk ⟨L1, hL1, x1.snd⟩ =
          stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fR gR) wz := by
        have h3 : StackPoints.mk ⟨L1, hL1, x1⟩ = StackPoints.mk ⟨S, hS, x⟩ := by
          rw [hx1def]
          exact hpull x hS hL1 j1
        have step1 : StackPoints.mk ⟨L1, hL1, x1.snd⟩ =
            stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fR gR)
              (StackPoints.mk ⟨L1, hL1, x1⟩) := by
          simp only [StackPoints.mk_eq_quot_mk]
          exact (stackPointsMap_mk
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fR gR) L1 hL1 x1).symm
        rw [step1, h3, haz]
      exact hT0.trans (h2.symm.trans h1.symm)
    obtain ⟨L, hL, iT, jT, hiT, hjT, ⟨isoT⟩⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint aT qT1 uT l1 hT
    let αT : (aT.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iT)) ≅
        (T.W.toStack.toSchPseudofunctor.map (jT ≫ j1).op.toLoc).toFunctor.obj x.snd :=
      isoT ≪≫
        ((qT1.app ⟨op L⟩).toFunctor.mapIso (eqToIso (by
          change (show ULift.{u + 1} (Discrete (L ⟶ L1)) from ⟨⟨jT⟩⟩) =
            (show ULift.{u + 1} (Discrete (L ⟶ L1)) from ⟨⟨jT ≫ 𝟙 L1⟩⟩)
          rw [Category.comp_id]))) ≪≫
        ((Cat.Hom.toNatIso (qT1.naturality jT.op.toLoc)).app
          (ULift.up (Discrete.mk (𝟙 L1)))) ≪≫
        (T.W.toStack.toSchPseudofunctor.map jT.op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (T.W.toStack.toSchPseudofunctor.mapId
            (.mk (op L1)))).app x1.snd) ≪≫
        ((Cat.Hom.toNatIso (T.W.toStack.toSchPseudofunctor.mapComp j1.op.toLoc
          jT.op.toLoc)).app x.snd).symm
    let αW : (aW.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (jT ≫ iW1))) ≅
        (W.W.toStack.toSchPseudofunctor.map (jT ≫ j1).op.toLoc).toFunctor.obj x.fst :=
      ((Cat.Hom.toNatIso (aW.naturality jT.op.toLoc)).app
          (ULift.up (Discrete.mk iW1))) ≪≫
        (W.W.toStack.toSchPseudofunctor.map jT.op.toLoc).toFunctor.mapIso αW1 ≪≫
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp j1.op.toLoc
          jT.op.toLoc)).app x.fst).symm
    let eY : ((aW.vcomp fR).app ⟨op L⟩).toFunctor.obj
          (ULift.up (Discrete.mk (jT ≫ iW1))) ≅
        ((aT.vcomp gR).app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iT)) :=
      (fR.app ⟨op L⟩).toFunctor.mapIso αW ≪≫
        ((Cat.Hom.toNatIso (fR.naturality (jT ≫ j1).op.toLoc)).app x.fst) ≪≫
        (Y.X.toSchPseudofunctor.map (jT ≫ j1).op.toLoc).toFunctor.mapIso x.iso ≪≫
        ((Cat.Hom.toNatIso (gR.naturality (jT ≫ j1).op.toLoc)).app x.snd).symm ≪≫
        ((gR.app ⟨op L⟩).toFunctor.mapIso αT).symm
    obtain ⟨l0⟩ : Nonempty L := by
      have hL0 := hL
      obtain ⟨KL, hKL, ⟨eL⟩⟩ := hL0
      letI : Field KL := hKL.toField
      exact ⟨eL.inv (IsLocalRing.closedPoint KL)⟩
    let cL : CategoricalPullback ((aW.vcomp fR).app ⟨op L⟩).toFunctor
        ((aT.vcomp gR).app ⟨op L⟩).toFunctor :=
      ⟨ULift.up (Discrete.mk (jT ≫ iW1)), ULift.up (Discrete.mk iT), eY⟩
    let yL : R.space.obj (op L) := R.pointOf cL
    have e2iso : Nonempty (cL ≅ R.objOf yL) :=
      R.pointOf_eq_iff.mp (by rw [R.pointOf_objOf])
    obtain ⟨e2iso⟩ := e2iso
    have hfstL : (R.objOf yL).fst = ULift.up (Discrete.mk (jT ≫ iW1)) := by
      have h := (CategoricalPullback.π₁ _ _).mapIso e2iso
      apply ULift.ext
      apply Discrete.ext
      exact Discrete.eq_of_hom h.inv
    have hsndL : (R.objOf yL).snd = ULift.up (Discrete.mk iT) := by
      have h := (CategoricalPullback.π₂ _ _).mapIso e2iso
      apply ULift.ext
      apply Discrete.ext
      exact Discrete.eq_of_hom h.inv
    have hsrcL : R.toSource.app (op L) yL = (jT ≫ iW1) := by
      rw [SpaceRep.toSource_app, ← SpaceRep.objOf_eq, hfstL]
      rfl
    have hbaseL : R.toBase.app (op L) yL = iT := by
      rw [SpaceRep.toBase_app, hsndL]
      rfl
    let hr := πet.isEtaleAtlas.relativelyRepresentable
    let Wπ := hr.pullback (yonedaEquiv.symm yL)
    let fst' : Wπ ⟶ πet.U := hr.fst' _
    let sndπ : Wπ ⟶ L := hr.snd _
    have hPB : IsPullback (yoneda.map fst') (yoneda.map sndπ) πet.a
        (yonedaEquiv.symm yL) :=
      hr.isPullback' _
    have hsπ : Surjective sndπ := πet.isEtaleAtlas.surjective_snd _
    obtain ⟨w, hw⟩ := @Scheme.Hom.surjective _ _ sndπ hsπ l0
    have hmapW : fst' ≫ yoneda.preimage (πet.a ≫ R.toSource) =
        sndπ ≫ (jT ≫ iW1) := by
      have key : yoneda.map (fst' ≫ yoneda.preimage (πet.a ≫ R.toSource)) =
          yoneda.map (sndπ ≫ (jT ≫ iW1)) := by
        rw [Functor.map_comp, Functor.map_preimage yoneda (πet.a ≫ R.toSource),
          Functor.map_comp,
          ← CategoryTheory.Category.assoc, hPB.w, CategoryTheory.Category.assoc]
        congr 1
        have h2 : yonedaEquiv (yonedaEquiv.symm yL ≫ R.toSource) =
            yonedaEquiv (yoneda.map (jT ≫ iW1)) := by
          rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply, hsrcL]
        exact yonedaEquiv.injective h2
      have h3 := congrArg yonedaEquiv key
      rwa [yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map] at h3
    have hmapT : fst' ≫ yoneda.preimage (πet.a ≫ R.toBase) =
        sndπ ≫ iT := by
      have key : yoneda.map (fst' ≫ yoneda.preimage (πet.a ≫ R.toBase)) =
          yoneda.map (sndπ ≫ iT) := by
        rw [Functor.map_comp, Functor.map_preimage yoneda (πet.a ≫ R.toBase),
          Functor.map_comp,
          ← CategoryTheory.Category.assoc, hPB.w, CategoryTheory.Category.assoc]
        congr 1
        have h2 : yonedaEquiv (yonedaEquiv.symm yL ≫ R.toBase) =
            yonedaEquiv (yoneda.map iT) := by
          rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply, hbaseL]
        exact yonedaEquiv.injective h2
      have h3 := congrArg yonedaEquiv key
      rwa [yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map] at h3
    have hpW : fW (fst' w) = uW := by
      have hpt := congrArg (fun φ : Wπ ⟶ UW => φ w) hmapW
      simp only [Scheme.Hom.comp_apply, hw] at hpt
      exact hpt.trans (hiW1 _)
    have hpT : fT (fst' w) = uT := by
      have hpt := congrArg (fun φ : Wπ ⟶ UT => φ w) hmapT
      simp only [Scheme.Hom.comp_apply, hw] at hpt
      exact hpt.trans (hiT l0)
    let p0 : C0 := fst' w
    refine ⟨p0, ?_⟩
    have hMfield : IsSpecOfField (Spec (Wπ.residueField w)) :=
      ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩
    have hMsub : Subsingleton (Spec (Wπ.residueField w)) :=
      (isSpecOfField_subsingleton hMfield).1
    let φWπ : Spec (Wπ.residueField w) ⟶ Wπ := Wπ.fromSpecResidueField w
    let m0 : Spec (Wπ.residueField w) := ⟨⊥, Ideal.isPrime_bot⟩
    have hφm0 : φWπ m0 = w := Scheme.fromSpecResidueField_apply w m0
    let mC : Spec (Wπ.residueField w) ⟶ C0 := φWπ ≫ fst'
    let mL : Spec (Wπ.residueField w) ⟶ L := φWπ ≫ sndπ
    have hmC : ∀ y : Spec (Wπ.residueField w), mC y = p0 := by
      intro y
      have hy : y = m0 := Subsingleton.elim y m0
      subst hy
      show fst' (φWπ m0) = fst' w
      rw [hφm0]
    let iM : Spec (Wπ.residueField w) ⟶ Spec (C0.residueField p0) :=
      mC.toSpecResidueField hmC
    have hiM : iM ≫ C0.fromSpecResidueField p0 = mC :=
      Scheme.Hom.toSpecResidueField_fromSpecResidueField mC hmC
    let mS : Spec (Wπ.residueField w) ⟶ S := mL ≫ (jT ≫ j1)
    have hmUW : mC ≫ fW = mL ≫ (jT ≫ iW1) := by
      have e1 : mC ≫ fW = φWπ ≫ (fst' ≫ yoneda.preimage (πet.a ≫ R.toSource)) := by
        rw [Category.assoc]
      rw [e1, hmapW, ← Category.assoc]
    have hmUT : mC ≫ fT = mL ≫ iT := by
      have e1 : mC ≫ fT = φWπ ≫ (fst' ≫ yoneda.preimage (πet.a ≫ R.toBase)) := by
        rw [Category.assoc]
      rw [e1, hmapT, ← Category.assoc]
    have hrepA : StackPoints.ofScheme rWT p0 =
        Quot.mk _ ⟨Spec (C0.residueField p0),
          ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          ((twoFibreProductStack fR gR).toSchPseudofunctor.map
            (C0.fromSpecResidueField p0).op.toLoc).toFunctor.obj
            ((rWT.app ⟨op C0⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (C0 ⟶ C0)) from ⟨⟨𝟙 C0⟩⟩))⟩ := by
      erw [StackPoints.ofScheme_eq_ofObj]
      exact StackPoints.ofObj_eq_quot_mk _ _
    rw [hrepA, ← haz]
    simp only [StackPoints.mk_eq_quot_mk]
    refine Quot.sound ⟨Spec (Wπ.residueField w), hMfield, iM, mS, ⟨?_⟩⟩
    let rObjM := ((twoFibreProductStack fR gR).toSchPseudofunctor.map
      mC.op.toLoc).toFunctor.obj
      ((rWT.app ⟨op C0⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (C0 ⟶ C0)) from ⟨⟨𝟙 C0⟩⟩))
    let xM := ((twoFibreProductStack fR gR).toSchPseudofunctor.map
      mS.op.toLoc).toFunctor.obj x
    have hisoL : ((twoFibreProductStack fR gR).toSchPseudofunctor.map
          iM.op.toLoc).toFunctor.obj
          (((twoFibreProductStack fR gR).toSchPseudofunctor.map
            (C0.fromSpecResidueField p0).op.toLoc).toFunctor.obj
            ((rWT.app ⟨op C0⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (C0 ⟶ C0)) from ⟨⟨𝟙 C0⟩⟩))) ≅ rObjM :=
      ((Cat.Hom.toNatIso ((twoFibreProductStack fR gR).toSchPseudofunctor.mapComp
        (C0.fromSpecResidueField p0).op.toLoc iM.op.toLoc)).app _).symm ≪≫
        eqToIso (congrArg (fun φ : Spec (Wπ.residueField w) ⟶ C0 =>
          ((twoFibreProductStack fR gR).toSchPseudofunctor.map
            φ.op.toLoc).toFunctor.obj
            ((rWT.app ⟨op C0⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (C0 ⟶ C0)) from ⟨⟨𝟙 C0⟩⟩))) hiM)
    -- The point of the representing space over `Spec κ(w)` seen from `C0` and from `L`.
    have hpt : R.space.map mC.op (yonedaEquiv aπ) = R.space.map mL.op yL := by
      have h1 : yoneda.map mC ≫ aπ = yoneda.map mL ≫ yonedaEquiv.symm yL := by
        show yoneda.map (φWπ ≫ fst') ≫ aπ = yoneda.map (φWπ ≫ sndπ) ≫ yonedaEquiv.symm yL
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
        exact congrArg (fun t => yoneda.map φWπ ≫ t) hPB.w
      rw [yonedaEquiv_naturality, h1, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
    -- `cc` at the point `yL` is the image under the charts of the representation object.
    have i1 : (cc.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk yL)) ≅
        (show (TauCeti.Stack.twoFiberProduct.{u + 1, u} fR gR).obj ⟨op L⟩ from
          ⟨(aW.app ⟨op L⟩).toFunctor.obj (R.objOf yL).fst,
            (aT.app ⟨op L⟩).toFunctor.obj (R.objOf yL).snd, (R.objOf yL).iso⟩) := by
      let o : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj
          (CategoryTheory.LocallyDiscrete.mk (op L)) := ULift.up (Discrete.mk yL)
      refine CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e1
          (CategoryTheory.LocallyDiscrete.mk (op L)))).app o)
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e2
          (CategoryTheory.LocallyDiscrete.mk (op L)))).app o) ?_
      have h := congrArg
        (fun m => (m.as.app (CategoryTheory.LocallyDiscrete.mk (op L))).toNatTrans.app o) hcoh
      simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      have key : (fR.app ⟨op L⟩).toFunctor.map
            ((e1.hom.as.app ⟨op L⟩).toNatTrans.app o) ≫ 𝟙 _ ≫
              (𝟙 _ ≫ (R.objOf yL).iso.hom ≫ 𝟙 _) ≫ 𝟙 _ =
          𝟙 _ ≫ ((cc.app ⟨op L⟩).toFunctor.obj o).iso.hom ≫ 𝟙 _ ≫
            (gR.app ⟨op L⟩).toFunctor.map ((e2.hom.as.app ⟨op L⟩).toNatTrans.app o) := h
      simp only [Category.id_comp] at key
      erw [Category.comp_id, Category.comp_id] at key
      exact key
    -- The images under the charts of `cL` and of the representation object of `yL` agree.
    have i2 : (show (TauCeti.Stack.twoFiberProduct.{u + 1, u} fR gR).obj ⟨op L⟩ from
          ⟨(aW.app ⟨op L⟩).toFunctor.obj cL.fst, (aT.app ⟨op L⟩).toFunctor.obj cL.snd,
            cL.iso⟩) ≅
        (show (TauCeti.Stack.twoFiberProduct.{u + 1, u} fR gR).obj ⟨op L⟩ from
          ⟨(aW.app ⟨op L⟩).toFunctor.obj (R.objOf yL).fst,
            (aT.app ⟨op L⟩).toFunctor.obj (R.objOf yL).snd, (R.objOf yL).iso⟩) :=
      CategoricalPullback.mkIso
        ((aW.app ⟨op L⟩).toFunctor.mapIso ((CategoricalPullback.π₁ _ _).mapIso e2iso))
        ((aT.app ⟨op L⟩).toFunctor.mapIso ((CategoricalPullback.π₂ _ _).mapIso e2iso))
        e2iso.hom.w
    -- The pullback of `x` to `L` is the image under the charts of `cL`.
    have i3 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} fR gR).map
          (jT ≫ j1).op.toLoc).toFunctor.obj x ≅
        (show (TauCeti.Stack.twoFiberProduct.{u + 1, u} fR gR).obj ⟨op L⟩ from
          ⟨(aW.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (jT ≫ iW1))),
            (aT.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iT)),
            (fR.app ⟨op L⟩).toFunctor.mapIso αW ≪≫
              ((Cat.Hom.toNatIso (fR.naturality (jT ≫ j1).op.toLoc)).app x.fst) ≪≫
              (Y.X.toSchPseudofunctor.map (jT ≫ j1).op.toLoc).toFunctor.mapIso x.iso ≪≫
              ((Cat.Hom.toNatIso (gR.naturality (jT ≫ j1).op.toLoc)).app x.snd).symm ≪≫
              ((gR.app ⟨op L⟩).toFunctor.mapIso αT).symm⟩) := by
      refine CategoricalPullback.mkIso αW.symm αT.symm ?_
      change _ = ((fR.naturality (jT ≫ j1).op.toLoc).hom.toNatTrans.app x.fst ≫
          (Y.X.toSchPseudofunctor.map (jT ≫ j1).op.toLoc).toFunctor.map x.iso.hom ≫
          (gR.naturality (jT ≫ j1).op.toLoc).inv.toNatTrans.app x.snd) ≫ _
      dsimp only
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom,
        Iso.app_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv]
      refine (Iso.map_inv_hom_id_assoc αW (fR.app ⟨op L⟩).toFunctor _).trans ?_
      exact ((Category.assoc _ _ _).trans
        (congrArg (fun t => _ ≫ t) (Category.assoc _ _ _))).symm
    -- Restriction along `Spec κ(w)` commutes with `cc`.
    let i7 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} fR gR).map mL.op.toLoc).toFunctor.obj
          ((cc.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk yL))) ≅
        (cc.app ⟨op (Spec (Wπ.residueField w))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (R.space.map mL.op yL))) :=
      ((Cat.Hom.toNatIso (cc.naturality mL.op.toLoc)).app (ULift.up (Discrete.mk yL))).symm
    let i8 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} fR gR).map mC.op.toLoc).toFunctor.obj
          ((cc.app ⟨op C0⟩).toFunctor.obj (ULift.up (Discrete.mk (yonedaEquiv aπ)))) ≅
        (cc.app ⟨op (Spec (Wπ.residueField w))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (R.space.map mC.op (yonedaEquiv aπ)))) :=
      ((Cat.Hom.toNatIso (cc.naturality mC.op.toLoc)).app
        (ULift.up (Discrete.mk (yonedaEquiv aπ)))).symm
    let i4 := i3 ≪≫ i2 ≪≫ i1.symm
    let i5 : xM ≅ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} fR gR).map mL.op.toLoc).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} fR gR).map
          (jT ≫ j1).op.toLoc).toFunctor.obj x) :=
      (Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.{u + 1, u} fR gR).mapComp
        (jT ≫ j1).op.toLoc mL.op.toLoc)).app x
    exact hisoL ≪≫ i8 ≪≫
      eqToIso (congrArg (fun t => (cc.app ⟨op (Spec (Wπ.residueField w))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t))) hpt) ≪≫ i7.symm ≪≫
      (((TauCeti.Stack.twoFiberProduct.{u + 1, u} fR gR).map mL.op.toLoc).toFunctor.mapIso
        i4).symm ≪≫ i5.symm
  exact ⟨C0, rWT, fW, fT, pT, pC, hrWT, ⟨HRW'⟩, ⟨HRT'⟩, hpCeq, hLFT, hhit⟩

end HodgeAtoms.Stack
