module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_equiv
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local instance localStrongTransHomCategory {X Y : SchPseudofunctor.{u}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y


lemma saturatedImage_snd_iff {F G H : SchPseudofunctor.{u}}
    (f : F ⟶ H) (g : G ⟶ H)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (r : G.obj T) :
    (saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)).prop T r ↔
      (saturatedImage f).prop T ((g.app T).toFunctor.obj r) := by
  rw [saturatedImage_prop_iff, saturatedImage_prop_iff]
  constructor
  · rintro ⟨w, ⟨ψ⟩⟩
    exact ⟨w.fst, ⟨w.iso ≪≫ (g.app T).toFunctor.mapIso ψ⟩⟩
  · rintro ⟨p, ⟨φ⟩⟩
    exact ⟨⟨p, r, φ⟩, ⟨Iso.refl r⟩⟩

lemma inverseImage_eq_saturatedImage_snd {F G H : SchPseudofunctor.{u}}
    (f : F ⟶ H) (g : G ⟶ H) :
    inverseImage g (saturatedImage f) =
      saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) := by
  have hprop : (inverseImage g (saturatedImage f)).prop =
      (saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)).prop := by
    funext T r
    apply propext
    rw [inverseImage_prop_iff, saturatedImage_snd_iff]
  exact congrArg Pseudofunctor.ObjectProperty.mk hprop

noncomputable def normalFibreRestriction_obj_iso
    {X N : StackInGroupoids.{0}} {U W : Scheme.{0}}
    (π : StackInGroupoids.Hom N X)
    (u : StackInGroupoids.Hom (schemeStack U) X)
    (w : StackInGroupoids.Hom (schemeStack W) X) (f : W ⟶ U)
    (cell : (HodgeAtoms.schemeStackMap f).vcomp u ≅ w)
    (z : N.toSchPseudofunctor.obj ⟨op W⟩)
    (ew : (π.app ⟨op W⟩).toFunctor.obj z ≅
      (w.app ⟨op W⟩).toFunctor.obj (show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk (𝟙 W)))) :
    let cellInv : (w.app ⟨op W⟩).toFunctor.obj
          (show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk (𝟙 W))) ≅
        (u.app ⟨op W⟩).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk f)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell.symm ⟨op W⟩)).app
        (show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk (𝟙 W)))
    ((normalFibreRestriction π u w f cell).app ⟨op W⟩).toFunctor.obj
      ⟨z, show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk (𝟙 W)), ew⟩ ≅
      ⟨z, show (schemeStack U).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk f), ew ≪≫ cellInv⟩ := by
  intro cellInv
  have hcompat : (π.app ⟨op W⟩).toFunctor.map (𝟙 _) ≫
        (⟨z, show (schemeStack U).toSchPseudofunctor.obj ⟨op W⟩ from
          ULift.up (Discrete.mk f), ew ≪≫ cellInv⟩ :
          CategoricalPullback (π.app ⟨op W⟩).toFunctor (u.app ⟨op W⟩).toFunctor).iso.hom =
      (((normalFibreRestriction π u w f cell).app ⟨op W⟩).toFunctor.obj
        ⟨z, show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from
          ULift.up (Discrete.mk (𝟙 W)), ew⟩).iso.hom ≫
        (u.app ⟨op W⟩).toFunctor.map (𝟙 _) := by
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
      Iso.trans_hom]
    show ew.hom ≫ cellInv.hom =
      (((twoFibreProductLift π u (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π w)
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π w ≫ HodgeAtoms.schemeStackMap f)
        (twoFibreProductComm π w ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π w) cell.symm ≪≫
          (Bicategory.associator _ _ _).symm)).app ⟨op W⟩).toFunctor.obj
        (⟨z, show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from
          ULift.up (Discrete.mk (𝟙 W)), ew⟩ :
          (twoFibreProductStack π w).toSchPseudofunctor.obj ⟨op W⟩)).iso.hom
    erw [twoFibreProductLift_app_obj_iso_hom]
    show ew.hom ≫ cellInv.hom = 𝟙 _ ≫ (((twoFibreProductComm π w ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π w) cell.symm ≪≫
          (Bicategory.associator _ _ _).symm).hom.as.app ⟨op W⟩).toNatTrans.app
        (⟨z, show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from
          ULift.up (Discrete.mk (𝟙 W)), ew⟩ :
          (twoFibreProductStack π w).toSchPseudofunctor.obj ⟨op W⟩)) ≫ 𝟙 _
    try erw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    try erw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    try erw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    try erw [Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    try erw [Pseudofunctor.StrongTrans.associator_inv_as_app]
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      HodgeAtoms.Stack.twoFibreProductComm, Bicategory.whiskerLeftIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, Cat.Hom.toNatIso_hom, Iso.trans_hom,
      Category.assoc, Category.id_comp, Category.comp_id]
    try erw [Cat.Hom.toNatTrans_comp]
    try erw [Cat.Hom.toNatTrans_comp]
    simp only [CategoryTheory.Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.associator_inv,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      Category.id_comp, Category.comp_id, Category.assoc]
    try erw [NatTrans.comp_app]
    try erw [NatTrans.comp_app]
    try erw [NatTrans.comp_app]
    try simp only [NatTrans.comp_app, Cat.whiskerLeft_app, Cat.Hom₂.id_app, NatTrans.id_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      Category.id_comp, Category.comp_id, Category.assoc]
    try erw [NatTrans.comp_app]
    try erw [NatTrans.comp_app]
    try erw [NatTrans.comp_app]
    try simp only [NatTrans.comp_app, Cat.whiskerLeft_app, Cat.Hom₂.id_app, NatTrans.id_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      Category.id_comp, Category.comp_id, Category.assoc]
    try erw [Category.id_comp]
    try erw [Category.id_comp]
    try erw [Category.comp_id]
    try erw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    try erw [Cat.whiskerLeft_app]
    dsimp only [cellInv]
    change ew.hom ≫ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell.symm ⟨op W⟩)).hom).app
        { down := { as := 𝟙 W } } =
      ew.hom ≫ (cell.symm.hom.as.app ⟨op W⟩).toNatTrans.app
        (((TauCeti.Stack.twoFiberProduct.snd π w).app ⟨op W⟩).toFunctor.obj
          ⟨z, show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from
            ULift.up (Discrete.mk (𝟙 W)), ew⟩)
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    try exact rfl
  exact CategoricalPullback.mkIso (eqToIso rfl) (eqToIso rfl) hcompat

lemma saturatedImage_chart_eq_of_coneOverlapData
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX)
    (chartQ : (c : RelativeConeEmbeddingChart p) → LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (Q : (c : RelativeConeEmbeddingChart p) → StackOver c.U)
    (eQ : ∀ c, (Q c).X.toSchPseudofunctor.CoGrothendieck ≌ (chartQ c).CoGrothendieck)
    (coneAction : ∀ c : RelativeConeEmbeddingChart p,
      HodgeAtoms.Cones.PointedContractingA1Action (schemeStack c.U) (Q c).X (Q c).toBase
        (schemeStackMap (model.ground c)))
    (j : ∀ c : RelativeConeEmbeddingChart p, HodgeAtoms.Cones.EquivariantMorphism (coneAction c)
      (model.action.pullback c.toSource (schemeStackMap (model.ground c)) (model.baseOver c)))
    {W : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b₁ b₂ : RelativeConeChartLift (p := p) w)
    (comparison : coneQuotientOn chartQ b₁ ⟶ coneQuotientOn chartQ b₂)
    (hComp : coneOverlapData model chartQ Q eQ coneAction j b₁ b₂ comparison)
    (z : model.normal.toSchPseudofunctor.obj ⟨op W⟩)
    (ew : (model.projection.app ⟨op W⟩).toFunctor.obj z ≅
      (w.app ⟨op W⟩).toFunctor.obj
        (show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk (𝟙 W)))) :
    let cellInv : ∀ b : RelativeConeChartLift (p := p) w,
        (w.app ⟨op W⟩).toFunctor.obj
            (show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk (𝟙 W))) ≅
          (b.chart.toSource.app ⟨op W⟩).toFunctor.obj
            (show (schemeStack b.chart.U).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk b.map)) :=
      fun b => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp b.overSource.symm ⟨op W⟩)).app
        (show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk (𝟙 W)))
    (saturatedImage (j b₁.chart).φ).prop ⟨op W⟩
        ⟨z, show (schemeStack b₁.chart.U).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk b₁.map),
          ew ≪≫ cellInv b₁⟩ ↔
      (saturatedImage (j b₂.chart).φ).prop ⟨op W⟩
        ⟨z, show (schemeStack b₂.chart.U).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk b₂.map),
          ew ≪≫ cellInv b₂⟩ := by
  intro cellInv
  have hsat : saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j b₁.chart).φ
        (coneNormalOver model.projection b₁)) =
      saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j b₂.chart).φ
        (coneNormalOver model.projection b₂)) := by
    obtain ⟨g, wOver, A₀, A₁, equiv₀, equiv₁, βW, square, e₀, e₁, h₀, h₁, e, he, hrest⟩ :=
      (coneOverlapData_iff model chartQ Q eQ coneAction j b₁ b₂ comparison).mp hComp
    have hD : ∃ D₀ D₁ : ClosedSubstack (twoFibreProductStack model.projection w),
        D₀.objects.prop = (saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j b₁.chart).φ
            (coneNormalOver model.projection b₁))).prop ∧
          D₁.objects.prop = (saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j b₂.chart).φ
            (coneNormalOver model.projection b₂))).prop ∧
          D₀ = D₁ := hrest.2.2.2.2.2.2.2.2.2
    obtain ⟨D₀, D₁, hD₀, hD₁, hEq⟩ := hD
    have hprop : (saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j b₁.chart).φ
          (coneNormalOver model.projection b₁))).prop =
        (saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j b₂.chart).φ
          (coneNormalOver model.projection b₂))).prop :=
      hD₀.symm.trans ((congrArg (fun P : ClosedSubstack
        (twoFibreProductStack model.projection w) => P.objects.prop) hEq).trans hD₁)
    exact congrArg Pseudofunctor.ObjectProperty.mk hprop
  have key : ∀ b : RelativeConeChartLift (p := p) w,
      (saturatedImage (j b.chart).φ).prop ⟨op W⟩
        ⟨z, show (schemeStack b.chart.U).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk b.map),
          ew ≪≫ cellInv b⟩ ↔
      (saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (j b.chart).φ
        (coneNormalOver model.projection b))).prop ⟨op W⟩
        ⟨z, show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk (𝟙 W)), ew⟩ := by
    intro b
    have hiso := normalFibreRestriction_obj_iso model.projection b.chart.toSource w b.map
      b.overSource z ew
    have hmem : (saturatedImage (j b.chart).φ).prop ⟨op W⟩
        (((coneNormalOver model.projection b).app ⟨op W⟩).toFunctor.obj
          ⟨z, show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk (𝟙 W)), ew⟩) ↔
        (saturatedImage (j b.chart).φ).prop ⟨op W⟩
          ⟨z, show (schemeStack b.chart.U).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk b.map),
            ew ≪≫ cellInv b⟩ := by
      haveI : (saturatedImage (j b.chart).φ).IsClosedUnderIsomorphisms :=
        ⟨fun T => by rw [saturatedImage_prop]; infer_instance⟩
      exact ⟨fun h => ((saturatedImage (j b.chart).φ).prop _).prop_of_iso hiso h,
        fun h => ((saturatedImage (j b.chart).φ).prop _).prop_of_iso hiso.symm h⟩
    constructor
    · intro h
      exact (saturatedImage_snd_iff (j b.chart).φ (coneNormalOver model.projection b) ⟨op W⟩
        ⟨z, show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from
          ULift.up (Discrete.mk (𝟙 W)), ew⟩).mpr (hmem.mpr h)
    · intro h
      exact hmem.mp ((saturatedImage_snd_iff (j b.chart).φ (coneNormalOver model.projection b)
        ⟨op W⟩ ⟨z, show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from
          ULift.up (Discrete.mk (𝟙 W)), ew⟩).mp h)
  rw [key b₁, key b₂]
  exact iff_of_eq (congrArg (fun P => P.prop ⟨op W⟩
    ⟨z, show (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ from ULift.up (Discrete.mk (𝟙 W)), ew⟩) hsat)

/-- Inverse image along a composite is the composite of inverse images. -/
lemma inverseImage_comp {F G H : SchPseudofunctor.{0}} (φ : F ⟶ H) (ψ : G ⟶ F)
    (P : H.ObjectProperty) :
    inverseImage (ψ ≫ φ) P = inverseImage ψ (inverseImage φ P) := by
  apply congrArg Pseudofunctor.ObjectProperty.mk
  funext T y
  apply propext
  exact Iff.rfl

/-- Inverse images along isomorphic maps agree on an isomorphism-closed property. -/
lemma inverseImage_eq_of_iso {F H : SchPseudofunctor.{0}} {φ ψ : F ⟶ H} (e : φ ≅ ψ)
    (P : H.ObjectProperty) [P.IsClosedUnderIsomorphisms] :
    inverseImage φ P = inverseImage ψ P := by
  apply congrArg Pseudofunctor.ObjectProperty.mk
  funext T y
  apply propext
  exact ⟨fun h => (P.prop T).prop_of_iso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e T)).app y) h,
    fun h => (P.prop T).prop_of_iso
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e T)).app y).symm) h⟩

/-- Pulling a saturated image back along the first projection from a normal fibre over a
refined test scheme agrees with pulling its chart restriction back along the normal-fibre
restriction map. -/
lemma inverseImage_fst_saturatedImage_eq_ambient
    {X S N : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (πN : StackInGroupoids.Hom N X)
    {C₀ : StackInGroupoids.{0}} {inclφ : C₀.toSchPseudofunctor ⟶ N.toSchPseudofunctor}
    {A Ahat : Scheme.{0}} {wA : StackInGroupoids.Hom (schemeStack A) X}
    {wAhat : StackInGroupoids.Hom (schemeStack Ahat) X}
    (b : RelativeConeChartLift (p := p) wA)
    {Q : StackInGroupoids.{0}}
    (jφ : Q.toSchPseudofunctor ⟶ (twoFibreProductStack πN b.chart.toSource).toSchPseudofunctor)
    (fAhat : Ahat ⟶ A)
    (cellAhat : (HodgeAtoms.schemeStackMap fAhat).vcomp wA ≅ wAhat)
    (hA : inverseImage (TauCeti.Stack.twoFiberProduct.fst πN b.chart.toSource)
      (saturatedImage inclφ) = saturatedImage jφ) :
    inverseImage (TauCeti.Stack.twoFiberProduct.fst πN wAhat) (saturatedImage inclφ) =
      inverseImage (normalFibreRestriction πN wA wAhat fAhat cellAhat)
        (saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} jφ
          (coneNormalOver πN b))) := by
  haveI : (saturatedImage inclφ).IsClosedUnderIsomorphisms :=
    ⟨fun T => by rw [saturatedImage_prop]; infer_instance⟩
  have hfstb : coneNormalOver πN b ≫
        TauCeti.Stack.twoFiberProduct.fst πN b.chart.toSource ≅
      TauCeti.Stack.twoFiberProduct.fst πN wA :=
    twoFibreProductLift_fstIso πN b.chart.toSource _
      (TauCeti.Stack.twoFiberProduct.snd πN wA ≫ HodgeAtoms.schemeStackMap b.map)
      (twoFibreProductComm πN wA ≪≫
        Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd πN wA) b.overSource.symm ≪≫
        (Bicategory.associator _ _ _).symm)
  have hαfst : normalFibreRestriction πN wA wAhat fAhat cellAhat ≫
        TauCeti.Stack.twoFiberProduct.fst πN wA ≅
      TauCeti.Stack.twoFiberProduct.fst πN wAhat :=
    twoFibreProductLift_fstIso πN wA _
      (TauCeti.Stack.twoFiberProduct.snd πN wAhat ≫ HodgeAtoms.schemeStackMap fAhat)
      (twoFibreProductComm πN wAhat ≪≫
        Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd πN wAhat) cellAhat.symm ≪≫
        (Bicategory.associator _ _ _).symm)
  have step2 : inverseImage (TauCeti.Stack.twoFiberProduct.fst πN wA)
        (saturatedImage inclφ) =
      saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{1, 0} jφ (coneNormalOver πN b)) := by
    exact (inverseImage_eq_of_iso hfstb _).symm.trans
      ((inverseImage_comp _ _ _).trans
        ((congrArg _ hA).trans (inverseImage_eq_saturatedImage_snd _ _)))
  exact (inverseImage_eq_of_iso hαfst _).symm.trans
    ((inverseImage_comp _ _ _).trans (congrArg _ step2))

end HodgeAtoms.Stack
