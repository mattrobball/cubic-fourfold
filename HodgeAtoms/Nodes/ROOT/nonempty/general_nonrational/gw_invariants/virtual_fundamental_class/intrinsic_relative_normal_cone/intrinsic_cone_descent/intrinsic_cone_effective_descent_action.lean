module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_poset
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_projections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_unit_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_pointwise_unit_public.pullbackPointwiseUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
open HodgeAtoms.IntrinsicConeDescent

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The zero section of the normal action lands in a descended closed substack
whose chart pieces are the saturated images of the local inclusions: étale
locally on the atlas charts the zero section factors through the local zero
sections, which the local inclusions preserve. -/
theorem intrinsicConeEffectiveDescentZeroRestrict {Base : Scheme.{0}} {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (chartModel : CotangentNormalSheafCharts p pX)
    (localInclusions : RelativeConeLocalInclusions chartModel)
    {U0 : Scheme.{0}} (cOf : U0 → RelativeConeEmbeddingChart p)
    (Eglob : ClosedSubstack chartModel.normal)
    (Dl : ∀ ξ, ClosedSubstack (twoFibreProductStack chartModel.projection (cOf ξ).toSource))
    (hDl : ∀ ξ, (Dl ξ).objects = saturatedImage (localInclusions.j (cOf ξ)).φ)
    [∀ ξ, (Dl ξ).objects.IsClosedUnderMapObj]
    (hvSurj : ∀ (T : Scheme.{0}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ R : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T, ∀ a : R.I₀,
        ∃ ξ : U0, (saturatedImage (cOf ξ).toSource).prop ⟨op (R.X a)⟩
          (((X.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj x)))
    (hFixedCover : ∀ (T : Scheme.{0}) (z : chartModel.normal.toSchPseudofunctor.obj ⟨op T⟩)
      (R : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T),
      (∀ a : R.I₀, ∃ ξ : U0, (saturatedImage (cOf ξ).toSource).prop ⟨op (R.X a)⟩
        (((chartModel.projection.app ⟨op (R.X a)⟩).toFunctor.obj
          ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z)))) →
      (Eglob.objects.prop ⟨op T⟩ z ↔ ∀ a : R.I₀, ∃ ξ : U0,
        (saturatedImage ((Dl ξ).objects.ι ≫
          TauCeti.Stack.twoFiberProduct.fst chartModel.projection (cOf ξ).toSource)).prop
          ⟨op (R.X a)⟩
          ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z))) :
    ∀ (T : Scheme.{0}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
      Eglob.objects.prop ⟨op T⟩
        ((chartModel.action.zeroSection.app ⟨op T⟩).toFunctor.obj x) := by
  have haux : ∀ (ξ : U0) (T' : Scheme.{0}) (z' : chartModel.normal.toSchPseudofunctor.obj ⟨op T'⟩),
      (saturatedImage ((Dl ξ).objects.ι ≫
        TauCeti.Stack.twoFiberProduct.fst chartModel.projection (cOf ξ).toSource)).prop ⟨op T'⟩ z' ↔
      ∃ (w : (twoFibreProductStack chartModel.projection (cOf ξ).toSource).toSchPseudofunctor.obj ⟨op T'⟩)
        (e : (((TauCeti.Stack.twoFiberProduct.fst chartModel.projection
          (cOf ξ).toSource).app ⟨op T'⟩).toFunctor.obj w ≅ z')),
        (saturatedImage (localInclusions.j (cOf ξ)).φ).prop ⟨op T'⟩ w := by
    intro ξ T' z'
    constructor
    · intro hz
      obtain ⟨d, ⟨ed⟩⟩ := (saturatedImage_prop_iff _ _ _).mp hz
      refine ⟨((Dl ξ).objects.ι.app ⟨op T'⟩).toFunctor.obj d, ed, ?_⟩
      have hd2 : (Dl ξ).objects.prop ⟨op T'⟩
          (((Dl ξ).objects.ι.app ⟨op T'⟩).toFunctor.obj d) := d.property
      nth_rewrite 1 [hDl ξ] at hd2
      exact hd2
    · rintro ⟨w, ed, hw⟩
      rw [saturatedImage_prop_iff]
      refine ⟨⟨w, ?_⟩, ⟨ed⟩⟩
      rw [hDl ξ]
      exact hw
  intro T x
  obtain ⟨R, hR⟩ := hvSurj T x
  set hziso : (chartModel.projection.app ⟨op T⟩).toFunctor.obj
        ((chartModel.action.zeroSection.app ⟨op T⟩).toFunctor.obj x) ≅ x :=
    { hom := (chartModel.action.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app x
      inv := (chartModel.action.zeroSection_over.inv.as.app ⟨op T⟩).toNatTrans.app x
      hom_inv_id := by
        have h := congrArg (fun θ => (θ.as.app ⟨op T⟩).toNatTrans.app x)
          (Iso.hom_inv_id chartModel.action.zeroSection_over)
        simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Cat.Hom₂.id_app] at h
        exact h
      inv_hom_id := by
        have h := congrArg (fun θ => (θ.as.app ⟨op T⟩).toNatTrans.app x)
          (Iso.inv_hom_id chartModel.action.zeroSection_over)
        simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Cat.Hom₂.id_app] at h
        exact h } with hhziso
  refine (hFixedCover T
    ((chartModel.action.zeroSection.app ⟨op T⟩).toFunctor.obj x) R ?_).2 ?_
  · intro a
    obtain ⟨ξ, hξ⟩ := hR a
    obtain ⟨y, ⟨ey⟩⟩ := (saturatedImage_prop_iff _ _ _).mp hξ
    refine ⟨ξ, (saturatedImage_prop_iff _ _ _).mpr ⟨y, ⟨?_⟩⟩⟩
    exact ey ≪≫
      ((X.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.mapIso hziso.symm) ≪≫
      (chartModel.projection.naturalityObjIso (R.f a).op.toLoc
        ((chartModel.action.zeroSection.app ⟨op T⟩).toFunctor.obj x)).symm
  · intro a
    obtain ⟨ξ, hξ⟩ := hR a
    obtain ⟨y, ⟨ey⟩⟩ := (saturatedImage_prop_iff _ _ _).mp hξ
    refine ⟨ξ, (haux ξ _ _).mpr ?_⟩
    set zr := (chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj
      ((chartModel.action.zeroSection.app ⟨op T⟩).toFunctor.obj x) with hzr
    refine ⟨⟨zr, y, ?_⟩, Iso.refl zr, ?_⟩
    · exact chartModel.projection.naturalityObjIso (R.f a).op.toLoc
          ((chartModel.action.zeroSection.app ⟨op T⟩).toFunctor.obj x) ≪≫
        ((X.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.mapIso hziso) ≪≫
        ey.symm
    · refine (saturatedImage_prop_iff _ _ _).mpr
        ⟨((localInclusions.action (cOf ξ)).zeroSection.app ⟨op (R.X a)⟩).toFunctor.obj y, ⟨?_⟩⟩
      have hzero : ((localInclusions.j (cOf ξ)).φ.app ⟨op (R.X a)⟩).toFunctor.obj
            (((localInclusions.action (cOf ξ)).zeroSection.app ⟨op (R.X a)⟩).toFunctor.obj y) ≅
          (((chartModel.action.pullback (cOf ξ).toSource
            (HodgeAtoms.schemeStackMap (chartModel.ground (cOf ξ)))
            (chartModel.baseOver (cOf ξ))).zeroSection.app ⟨op (R.X a)⟩).toFunctor.obj y) :=
        { hom := ((localInclusions.j (cOf ξ)).zeroMod.hom.as.app
            ⟨op (R.X a)⟩).toNatTrans.app y
          inv := ((localInclusions.j (cOf ξ)).zeroMod.inv.as.app
            ⟨op (R.X a)⟩).toNatTrans.app y
          hom_inv_id := by
            have h := congrArg (fun θ => (θ.as.app ⟨op (R.X a)⟩).toNatTrans.app y)
              (Iso.hom_inv_id (localInclusions.j (cOf ξ)).zeroMod)
            simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
              Cat.Hom₂.id_app] at h
            exact h
          inv_hom_id := by
            have h := congrArg (fun θ => (θ.as.app ⟨op (R.X a)⟩).toNatTrans.app y)
              (Iso.inv_hom_id (localInclusions.j (cOf ξ)).zeroMod)
            simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
              Cat.Hom₂.id_app] at h
            exact h }
      refine hzero.trans (CategoricalPullback.mkIso ?_ (Iso.refl y) ?_)
      · exact (chartModel.action.zeroSection.app ⟨op (R.X a)⟩).toFunctor.mapIso ey ≪≫
          chartModel.action.zeroSection.naturalityObjIso (R.f a).op.toLoc x
      · obtain ⟨eProj, mProj, hP1, hP2⟩ :=
          HodgeAtoms.Cones.PointedContractingA1Action.pullbackProjections chartModel.action
            (cOf ξ).toSource (HodgeAtoms.schemeStackMap (chartModel.ground (cOf ξ)))
            (chartModel.baseOver (cOf ξ))
        have hB := Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom_assoc
          chartModel.action.zeroSection_over.hom (R.f a).op.toLoc x ey.inv
        have hC := (chartModel.action.zeroSection_over.hom.as.app
          ⟨op (R.X a)⟩).toNatTrans.naturality_assoc ey.hom ey.inv
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
          Category.assoc, Pseudofunctor.StrongTrans.naturalityObjIso_hom, hhziso,
          twoFibreProductLift_app_obj_iso_hom, Bicategory.whiskerLeftIso_hom,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
          Cat.whiskerRight_app, Cat.associator_hom_app, Cat.associator_inv_app, NatTrans.comp_app,
          Pseudofunctor.StrongTrans.comp_naturality_hom_app,
          Pseudofunctor.StrongTrans.id_naturality_hom_app,
          twoFibreProductLift_sndIso_hom_app,
          HodgeAtoms.Cones.PointedContractingA1Action.pullbackMaps,
          HodgeAtoms.Cones.PointedContractingA1Action.pullback] at hB hP1 ⊢
        simp [← hB]
        refine hC.trans ?_
        rw [show (CategoryTheory.Pseudofunctor.StrongTrans.app (𝟙 X.toSchPseudofunctor) ⟨op (R.X a)⟩).toFunctor.map ey.hom = ey.hom from rfl,
          (Iso.hom_inv_id ey)]
        erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Category.comp_id]

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The descended closed substack is stable under the normal action: étale
locally on the atlas charts the action restricts along the local inclusions,
which are equivariant, and the fixed-cover criterion descends the result. -/
theorem intrinsicConeEffectiveDescentActRestrict {Base : Scheme.{0}} {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (chartModel : CotangentNormalSheafCharts p pX)
    (localInclusions : RelativeConeLocalInclusions chartModel)
    {U0 : Scheme.{0}} (cOf : U0 → RelativeConeEmbeddingChart p)
    (Eglob : ClosedSubstack chartModel.normal)
    (Dl : ∀ ξ, ClosedSubstack (twoFibreProductStack chartModel.projection (cOf ξ).toSource))
    (hDl : ∀ ξ, (Dl ξ).objects = saturatedImage (localInclusions.j (cOf ξ)).φ)
    [∀ ξ, (Dl ξ).objects.IsClosedUnderMapObj]
    (hvSurj : ∀ (T : Scheme.{0}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ R : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T, ∀ a : R.I₀,
        ∃ ξ : U0, (saturatedImage (cOf ξ).toSource).prop ⟨op (R.X a)⟩
          (((X.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj x)))
    (hFixedCover : ∀ (T : Scheme.{0}) (z : chartModel.normal.toSchPseudofunctor.obj ⟨op T⟩)
      (R : Scheme.Cover.{0, 0} Scheme.etalePrecoverage T),
      (∀ a : R.I₀, ∃ ξ : U0, (saturatedImage (cOf ξ).toSource).prop ⟨op (R.X a)⟩
        (((chartModel.projection.app ⟨op (R.X a)⟩).toFunctor.obj
          ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z)))) →
      (Eglob.objects.prop ⟨op T⟩ z ↔ ∀ a : R.I₀, ∃ ξ : U0,
        (saturatedImage ((Dl ξ).objects.ι ≫
          TauCeti.Stack.twoFiberProduct.fst chartModel.projection (cOf ξ).toSource)).prop
          ⟨op (R.X a)⟩
          ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z))) :
    ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : chartModel.normal.toSchPseudofunctor.obj ⟨op T⟩),
      Eglob.objects.prop ⟨op T⟩ z →
      Eglob.objects.prop ⟨op T⟩ ((chartModel.action.m T s).obj z) := by
  have haux : ∀ (ξ : U0) (T' : Scheme.{0}) (z' : chartModel.normal.toSchPseudofunctor.obj ⟨op T'⟩),
      (saturatedImage ((Dl ξ).objects.ι ≫
        TauCeti.Stack.twoFiberProduct.fst chartModel.projection (cOf ξ).toSource)).prop ⟨op T'⟩ z' ↔
      ∃ (w : (twoFibreProductStack chartModel.projection (cOf ξ).toSource).toSchPseudofunctor.obj ⟨op T'⟩)
        (e : (((TauCeti.Stack.twoFiberProduct.fst chartModel.projection
          (cOf ξ).toSource).app ⟨op T'⟩).toFunctor.obj w ≅ z')),
        (saturatedImage (localInclusions.j (cOf ξ)).φ).prop ⟨op T'⟩ w := by
    intro ξ T' z'
    constructor
    · intro hz
      obtain ⟨d, ⟨ed⟩⟩ := (saturatedImage_prop_iff _ _ _).mp hz
      refine ⟨((Dl ξ).objects.ι.app ⟨op T'⟩).toFunctor.obj d, ed, ?_⟩
      have hd2 : (Dl ξ).objects.prop ⟨op T'⟩
          (((Dl ξ).objects.ι.app ⟨op T'⟩).toFunctor.obj d) := d.property
      nth_rewrite 1 [hDl ξ] at hd2
      exact hd2
    · rintro ⟨w, ed, hw⟩
      rw [saturatedImage_prop_iff]
      refine ⟨⟨w, ?_⟩, ⟨ed⟩⟩
      rw [hDl ξ]
      exact hw
  intro T s z hz
  obtain ⟨R, hR⟩ := hvSurj T ((chartModel.projection.app ⟨op T⟩).toFunctor.obj z)
  have hR' : ∀ a : R.I₀, ∃ ξ : U0, (saturatedImage (cOf ξ).toSource).prop ⟨op (R.X a)⟩
      (((chartModel.projection.app ⟨op (R.X a)⟩).toFunctor.obj
        ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z))) := by
    intro a
    obtain ⟨ξ, hξ⟩ := hR a
    obtain ⟨y, ⟨ey⟩⟩ := (saturatedImage_prop_iff _ _ _).mp hξ
    exact ⟨ξ, (saturatedImage_prop_iff _ _ _).mpr ⟨y, ⟨ey ≪≫
      (chartModel.projection.naturalityObjIso (R.f a).op.toLoc z).symm⟩⟩⟩
  have hlocz := (hFixedCover T z R hR').1 hz
  have hmrest : ∀ (a : R.I₀),
      (chartModel.action.m (R.X a) ((R.f a).appTop s)).obj
          ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z) ≅
        ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj
          ((chartModel.action.m T s).obj z)) := fun a =>
    { hom := HodgeAtoms.Cones.scalarActionPullbackAt chartModel.projection pX
        chartModel.action.action (R.f a) s (chartModel.action.restrictSection (R.f a) s) z
      inv := (chartModel.action.action.naturality (R.f a).op.toLoc).inv.toNatTrans.app
          ((HodgeAtoms.Cones.scalarSectionOnTest chartModel.projection pX T s).obj z) ≫
        (chartModel.action.action.app ⟨op (R.X a)⟩).toFunctor.map
          ((chartModel.action.restrictSection (R.f a) s).inv.app z)
      hom_inv_id := by
        have h2 := congrArg (fun α => α.toNatTrans.app
            ((HodgeAtoms.Cones.scalarSectionOnTest chartModel.projection pX T s).obj z))
          (Iso.hom_inv_id (chartModel.action.action.naturality (R.f a).op.toLoc))
        simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.Hom₂.id_app] at h2
        simp [HodgeAtoms.Cones.scalarActionPullbackAt, h2, ← Functor.map_comp] <;> rfl
      inv_hom_id := by
        have h2 := congrArg (fun α => α.toNatTrans.app
            ((HodgeAtoms.Cones.scalarSectionOnTest chartModel.projection pX T s).obj z))
          (Iso.inv_hom_id (chartModel.action.action.naturality (R.f a).op.toLoc))
        simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, Cat.Hom₂.id_app] at h2
        simp [HodgeAtoms.Cones.scalarActionPullbackAt, h2, ← Functor.map_comp] <;> rfl }
  refine (hFixedCover T ((chartModel.action.m T s).obj z) R ?_).2 ?_
  · intro a
    obtain ⟨ξ, hξ⟩ := hR' a
    obtain ⟨y, ⟨ey⟩⟩ := (saturatedImage_prop_iff _ _ _).mp hξ
    refine ⟨ξ, (saturatedImage_prop_iff _ _ _).mpr ⟨y, ⟨?_⟩⟩⟩
    have hoiso1 : (chartModel.projection.app ⟨op (R.X a)⟩).toFunctor.obj
          ((chartModel.action.m (R.X a) ((R.f a).appTop s)).obj
            ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z)) ≅
        (chartModel.projection.app ⟨op (R.X a)⟩).toFunctor.obj
          ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z) :=
      { hom := HodgeAtoms.Cones.scalarOverAt chartModel.projection pX chartModel.action.action
          chartModel.action.action_over (R.X a) ((R.f a).appTop s)
          ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z)
        inv := (chartModel.action.action_over.inv.as.app ⟨op (R.X a)⟩).toNatTrans.app
          ((HodgeAtoms.Cones.scalarSectionOnTest chartModel.projection pX (R.X a)
            ((R.f a).appTop s)).obj
            ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z))
        hom_inv_id := by
          have h := congrArg (fun θ => (θ.as.app ⟨op (R.X a)⟩).toNatTrans.app
            ((HodgeAtoms.Cones.scalarSectionOnTest chartModel.projection pX (R.X a)
              ((R.f a).appTop s)).obj
              ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z)))
            (Iso.hom_inv_id chartModel.action.action_over)
          simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
            Cat.Hom₂.id_app] at h
          exact h
        inv_hom_id := by
          have h := congrArg (fun θ => (θ.as.app ⟨op (R.X a)⟩).toNatTrans.app
            ((HodgeAtoms.Cones.scalarSectionOnTest chartModel.projection pX (R.X a)
              ((R.f a).appTop s)).obj
              ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z)))
            (Iso.inv_hom_id chartModel.action.action_over)
          simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
            Cat.Hom₂.id_app] at h
          exact h }
    exact ey ≪≫ hoiso1.symm ≪≫
      (chartModel.projection.app ⟨op (R.X a)⟩).toFunctor.mapIso (hmrest a)
  · intro a
    obtain ⟨ξ, hξ⟩ := hlocz a
    obtain ⟨w, ew, hw⟩ := (haux ξ _ _).mp hξ
    obtain ⟨zr, y, er⟩ := w
    obtain ⟨q, ⟨eq⟩⟩ := (saturatedImage_prop_iff _ _ _).mp hw
    refine ⟨ξ, (haux ξ _ _).mpr ?_⟩
    set sr := (R.f a).appTop s with hsr
    set zr' := ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj z) with hzr'
    set mzr := ((chartModel.action.m T s).obj z) with hmzr
    have hξ1 : ((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj mzr) ≅
        (chartModel.action.m (R.X a) sr).obj zr :=
      (hmrest a).symm ≪≫ (chartModel.action.m (R.X a) sr).mapIso ew.symm
    refine ⟨⟨((chartModel.normal.toSchPseudofunctor.map (R.f a).op.toLoc).toFunctor.obj mzr), y, ?_⟩,
      Iso.refl _, ?_⟩
    · have hoiso2 : (chartModel.projection.app ⟨op (R.X a)⟩).toFunctor.obj
            ((chartModel.action.m (R.X a) sr).obj zr) ≅
          (chartModel.projection.app ⟨op (R.X a)⟩).toFunctor.obj zr :=
        { hom := HodgeAtoms.Cones.scalarOverAt chartModel.projection pX
            chartModel.action.action chartModel.action.action_over (R.X a) sr zr
          inv := (chartModel.action.action_over.inv.as.app ⟨op (R.X a)⟩).toNatTrans.app
            ((HodgeAtoms.Cones.scalarSectionOnTest chartModel.projection pX (R.X a) sr).obj zr)
          hom_inv_id := by
            have h := congrArg (fun θ => (θ.as.app ⟨op (R.X a)⟩).toNatTrans.app
              ((HodgeAtoms.Cones.scalarSectionOnTest chartModel.projection pX
                (R.X a) sr).obj zr))
              (Iso.hom_inv_id chartModel.action.action_over)
            simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
              Cat.Hom₂.id_app] at h
            exact h
          inv_hom_id := by
            have h := congrArg (fun θ => (θ.as.app ⟨op (R.X a)⟩).toNatTrans.app
              ((HodgeAtoms.Cones.scalarSectionOnTest chartModel.projection pX
                (R.X a) sr).obj zr))
              (Iso.inv_hom_id chartModel.action.action_over)
            simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
              Cat.Hom₂.id_app] at h
            exact h }
      exact (chartModel.projection.app ⟨op (R.X a)⟩).toFunctor.mapIso hξ1 ≪≫
        hoiso2 ≪≫ er
    · obtain ⟨eProj, mProj, hP1, hP2⟩ :=
        HodgeAtoms.Cones.PointedContractingA1Action.pullbackProjections chartModel.action
          (cOf ξ).toSource (HodgeAtoms.schemeStackMap (chartModel.ground (cOf ξ)))
          (chartModel.baseOver (cOf ξ))
      set hsndiso : (((chartModel.action.pullback (cOf ξ).toSource
            (HodgeAtoms.schemeStackMap (chartModel.ground (cOf ξ)))
            (chartModel.baseOver (cOf ξ))).m (R.X a) sr).obj ((⟨zr, y, er⟩ : (twoFibreProductStack chartModel.projection (cOf ξ).toSource).toSchPseudofunctor.obj ⟨op (R.X a)⟩))).snd ≅ y :=
        { hom := ((chartModel.action.pullbackMaps (cOf ξ).toSource
            (HodgeAtoms.schemeStackMap (chartModel.ground (cOf ξ)))
            (chartModel.baseOver (cOf ξ))).2.2.hom.as.app ⟨op (R.X a)⟩).toNatTrans.app
            ((HodgeAtoms.Cones.scalarSectionOnTest (S := Base) (X := schemeStack (cOf ξ).U) (Z := twoFibreProductStack chartModel.projection (cOf ξ).toSource) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} chartModel.projection (cOf ξ).toSource)
              (HodgeAtoms.schemeStackMap (chartModel.ground (cOf ξ))) (R.X a) sr).obj ((⟨zr, y, er⟩ : (twoFibreProductStack chartModel.projection (cOf ξ).toSource).toSchPseudofunctor.obj ⟨op (R.X a)⟩)))
          inv := ((chartModel.action.pullbackMaps (cOf ξ).toSource
            (HodgeAtoms.schemeStackMap (chartModel.ground (cOf ξ)))
            (chartModel.baseOver (cOf ξ))).2.2.inv.as.app ⟨op (R.X a)⟩).toNatTrans.app
            ((HodgeAtoms.Cones.scalarSectionOnTest (S := Base) (X := schemeStack (cOf ξ).U) (Z := twoFibreProductStack chartModel.projection (cOf ξ).toSource) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} chartModel.projection (cOf ξ).toSource)
              (HodgeAtoms.schemeStackMap (chartModel.ground (cOf ξ))) (R.X a) sr).obj ((⟨zr, y, er⟩ : (twoFibreProductStack chartModel.projection (cOf ξ).toSource).toSchPseudofunctor.obj ⟨op (R.X a)⟩)))
          hom_inv_id := by
            have h := congrArg (fun θ => (θ.as.app ⟨op (R.X a)⟩).toNatTrans.app
              ((HodgeAtoms.Cones.scalarSectionOnTest (S := Base) (X := schemeStack (cOf ξ).U) (Z := twoFibreProductStack chartModel.projection (cOf ξ).toSource) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} chartModel.projection (cOf ξ).toSource)
                (HodgeAtoms.schemeStackMap (chartModel.ground (cOf ξ))) (R.X a) sr).obj ((⟨zr, y, er⟩ : (twoFibreProductStack chartModel.projection (cOf ξ).toSource).toSchPseudofunctor.obj ⟨op (R.X a)⟩))))
              (Iso.hom_inv_id (chartModel.action.pullbackMaps (cOf ξ).toSource
                (HodgeAtoms.schemeStackMap (chartModel.ground (cOf ξ)))
                (chartModel.baseOver (cOf ξ))).2.2)
            simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
              Cat.Hom₂.id_app] at h
            exact h
          inv_hom_id := by
            have h := congrArg (fun θ => (θ.as.app ⟨op (R.X a)⟩).toNatTrans.app
              ((HodgeAtoms.Cones.scalarSectionOnTest (S := Base) (X := schemeStack (cOf ξ).U) (Z := twoFibreProductStack chartModel.projection (cOf ξ).toSource) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} chartModel.projection (cOf ξ).toSource)
                (HodgeAtoms.schemeStackMap (chartModel.ground (cOf ξ))) (R.X a) sr).obj ((⟨zr, y, er⟩ : (twoFibreProductStack chartModel.projection (cOf ξ).toSource).toSchPseudofunctor.obj ⟨op (R.X a)⟩))))
              (Iso.inv_hom_id (chartModel.action.pullbackMaps (cOf ξ).toSource
                (HodgeAtoms.schemeStackMap (chartModel.ground (cOf ξ)))
                (chartModel.baseOver (cOf ξ))).2.2)
            simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
              Cat.Hom₂.id_app] at h
            exact h } with hhsndiso
      refine (saturatedImage_prop_iff _ _ _).mpr
        ⟨((localInclusions.action (cOf ξ)).m (R.X a) sr).obj q, ⟨?_⟩⟩
      have hact := ((localInclusions.j (cOf ξ)).actMod (R.X a) sr).hom.app q
      refine (asIso hact).trans ?_
      refine (((chartModel.action.pullback (cOf ξ).toSource
        (HodgeAtoms.schemeStackMap (chartModel.ground (cOf ξ)))
        (chartModel.baseOver (cOf ξ))).m (R.X a) sr).mapIso eq).trans ?_
      refine CategoricalPullback.mkIso ((mProj (R.X a) sr).app ⟨zr, y, er⟩ ≪≫ hξ1.symm)
        hsndiso ?_
      have h2 := hP2 (R.X a) sr ⟨zr, y, er⟩
      simp only [HodgeAtoms.Cones.scalarOverAt] at h2
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
        Category.assoc, hhsndiso, HodgeAtoms.Cones.PointedContractingA1Action.pullback,
        HodgeAtoms.Cones.PointedContractingA1Action.m] at ⊢
      erw [← h2]
      simp [HodgeAtoms.Cones.scalarOverAt]

end HodgeAtoms.Stack
