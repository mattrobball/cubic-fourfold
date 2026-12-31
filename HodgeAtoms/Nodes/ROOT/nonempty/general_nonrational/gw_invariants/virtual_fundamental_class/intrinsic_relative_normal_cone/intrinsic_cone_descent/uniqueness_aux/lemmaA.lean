module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


lemma inverseImage_fst_saturatedImage_eq_hcompat
    {X C₀ N : StackInGroupoids.{0}} {B U : Scheme.{0}}
    {πC₀ : C₀.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πN : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {baseMap : X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor}
    {actC₀ : HodgeAtoms.Cones.PointedContractingA1Action X C₀ πC₀ baseMap}
    {actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap}
    (incl₀ : HodgeAtoms.Cones.EquivariantMorphism actC₀ actN)
    (t : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ground : U ⟶ B) (overGround : t ≫ baseMap ≅ HodgeAtoms.schemeStackMap ground)
    {Q : StackInGroupoids.{0}}
    {πQ : Q.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {actQ : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U) Q πQ (HodgeAtoms.schemeStackMap ground)}
    (eqQ : HodgeAtoms.Cones.EquivariantMorphism actQ
      (actN.pullback t (HodgeAtoms.schemeStackMap ground) overGround))
    (w : EquivariantConeChartRestrictionWitness incl₀ t ground overGround eqQ)
    (hoverSource : EquivariantConeChartRestrictionWitness.overSource
      incl₀ t ground overGround eqQ w)
    {T : LocallyDiscrete Scheme.{0}ᵒᵖ}
    {r : (twoFibreProductStack πN t).toSchPseudofunctor.obj T}
    {c : C₀.toSchPseudofunctor.obj T}
    (φ : (incl₀.φ.app T).toFunctor.obj c ≅ r.fst) :
    let pIso : (πC₀.app T).toFunctor.obj c ≅ (t.app T).toFunctor.obj r.snd :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp incl₀.overX.symm T)).app c ≪≫
          (πN.app T).toFunctor.mapIso φ ≪≫ r.iso
    let p : (twoFibreProductStack πC₀ t).toSchPseudofunctor.obj T := ⟨c, r.snd, pIso⟩
    let h1 : ((w.eqC.φ.app T).toFunctor.obj p).fst ≅
            (incl₀.φ.app T).toFunctor.obj c :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.left T)).app p
    let hleft : ((w.eqC.φ.app T).toFunctor.obj p).fst ≅ r.fst := h1 ≪≫ φ
    let hright : ((w.eqC.φ.app T).toFunctor.obj p).snd ≅ r.snd :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.eqC.overX T)).app p
    (πN.app T).toFunctor.map hleft.hom ≫ r.iso.hom =
      ((w.eqC.φ.app T).toFunctor.obj p).iso.hom ≫ (t.app T).toFunctor.map hright.hom := by
  intro pIso p h1 hleft hright
  have hOver := (EquivariantConeChartRestrictionWitness.overSource_iff
    incl₀ t ground overGround eqQ w).mp hoverSource
  have hOverP := congrArg (fun α => (α.as.app T).toNatTrans.app p) hOver
  have hh1 : (πN.app T).toFunctor.map hleft.hom =
      (πN.app T).toFunctor.map ((w.left.hom.as.app T).toNatTrans.app p) ≫
        (πN.app T).toFunctor.map φ.hom := by
    have h1hom : h1.hom = (w.left.hom.as.app T).toNatTrans.app p := by
      change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.left T)).app p).hom = _
      change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.left T)).hom).app p = _
      rw [Cat.Hom.toNatIso_hom]; erw [Pseudofunctor.StrongTrans.isoApp_hom]
    show (πN.app T).toFunctor.map (h1.hom ≫ φ.hom) = _
    rw [Functor.map_comp, h1hom]
    exact rfl
  rw [hh1]
  have hrightHom : hright.hom =
      (w.eqC.overX.hom.as.app T).toNatTrans.app p := by
    change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.eqC.overX T)).app p).hom = _
    change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.eqC.overX T)).hom).app p = _
    rw [Cat.Hom.toNatIso_hom]; erw [Pseudofunctor.StrongTrans.isoApp_hom]
  rw [hrightHom]
  have step1 : ((πN.app T).toFunctor.map ((w.left.hom.as.app T).toNatTrans.app p) ≫
        (πN.app T).toFunctor.map φ.hom) ≫ r.iso.hom =
      ((w.left.hom ▷ πN ≫ (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst πC₀ t) incl₀.φ πN ≪≫
          TauCeti.Stack.twoFiberProduct.fst πC₀ t ◁ᵢ incl₀.overX ≪≫
            twoFibreProductComm πC₀ t).hom).as.app T).toNatTrans.app p := by
    try erw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    try erw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    try erw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    try erw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    try erw [Cat.Hom.toNatTrans_comp]
    try erw [Cat.Hom.toNatTrans_comp]
    try erw [Cat.Hom.toNatTrans_comp]
    simp [pIso, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      CategoryTheory.Cat.Hom₂.comp_app, Cat.Hom.toNatTrans_comp,
      Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans, Cat.whiskerLeft_app, Cat.whiskerRight_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, NatTrans.comp_app, Cat.associator_hom, Cat.associator_inv,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      HodgeAtoms.Stack.twoFibreProductComm]
    try erw [NatTrans.comp_app]
    try erw [NatTrans.comp_app]
    try erw [NatTrans.comp_app]
    try simp only [NatTrans.comp_app, Functor.whiskerRight_app, Cat.whiskerLeft_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      Category.id_comp, Category.comp_id, Category.assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app]
    try simp only [NatTrans.id_app, Functor.whiskerRight_app, Cat.whiskerLeft_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      Category.id_comp, Category.comp_id, Category.assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app]
    try simp only [NatTrans.id_app, Functor.whiskerRight_app, Cat.whiskerLeft_app, Functor.whiskerLeft_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      Category.id_comp, Category.comp_id, Category.assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app_assoc]
    change (πN.app T).toFunctor.map ((w.left.hom.as.app T).toNatTrans.app p) ≫
        (πN.app T).toFunctor.map φ.hom ≫ r.iso.hom =
      (πN.app T).toFunctor.map ((w.left.hom.as.app T).toNatTrans.app p) ≫ 𝟙 _ ≫
        (incl₀.overX.hom.as.app T).toNatTrans.app c ≫ p.iso.hom
    simp [pIso, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc]
    rw [show p.iso.hom =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp incl₀.overX.symm T)).app c).hom ≫
        (πN.app T).toFunctor.map φ.hom ≫ r.iso.hom from rfl]
    simp [Pseudofunctor.StrongTrans.isoApp_hom]
    erw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    simp only [Iso.symm_hom]
    erw [← Pseudofunctor.StrongTrans.isoApp_hom (e := incl₀.overX) (a := T),
      ← Pseudofunctor.StrongTrans.isoApp_inv (e := incl₀.overX) (a := T),
      Cat.Hom.hom_inv_id_toNatTrans_app_assoc]
    try simp only [Category.assoc]
    exact rfl
  have step3 : (((Bicategory.associator w.eqC.φ (TauCeti.Stack.twoFiberProduct.fst πN t) πN).hom ≫
        w.eqC.φ ◁ (twoFibreProductComm πN t).hom ≫
        (Bicategory.associator w.eqC.φ (TauCeti.Stack.twoFiberProduct.snd πN t) t).inv ≫
          w.eqC.overX.hom ▷ t).as.app T).toNatTrans.app p =
      ((w.eqC.φ.app T).toFunctor.obj p).iso.hom ≫
        (t.app T).toFunctor.map ((w.eqC.overX.hom.as.app T).toNatTrans.app p) := by
    try erw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    try erw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    try erw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    try erw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
    try erw [Cat.Hom.toNatTrans_comp]
    try erw [Cat.Hom.toNatTrans_comp]
    try erw [Cat.Hom.toNatTrans_comp]
    try simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      CategoryTheory.Cat.Hom₂.comp_app, Cat.Hom.toNatTrans_comp,
      Cat.whiskerLeft_toNatTrans, Cat.whiskerRight_toNatTrans,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      HodgeAtoms.Stack.twoFibreProductComm]
    try erw [Pseudofunctor.StrongTrans.associator_hom_as_app]
    try erw [Pseudofunctor.StrongTrans.associator_inv_as_app]
    try erw [Pseudofunctor.StrongTrans.whiskerLeft_as_app]
    try erw [Pseudofunctor.StrongTrans.whiskerRight_as_app]
    try erw [NatTrans.comp_app]
    try erw [NatTrans.comp_app]
    try erw [NatTrans.comp_app]
    try simp only [Cat.associator_hom, Cat.associator_inv, Category.id_comp, Category.comp_id,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, NatTrans.comp_app, Category.assoc]
    try erw [Cat.Hom₂.id_app]
    try erw [Cat.Hom₂.id_app]
    try erw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    try simp only [Cat.Hom₂.id_app, Category.id_comp, Category.comp_id, Category.assoc]
    try erw [Category.id_comp]
    try erw [Category.id_comp]
    try erw [Category.comp_id]
    try simp only [Category.id_comp, Category.comp_id]
    try exact rfl

  exact step1.trans (hOverP.trans step3)

lemma inverseImage_fst_saturatedImage_eq
    {X C₀ N : StackInGroupoids.{0}} {B U : Scheme.{0}}
    {πC₀ : C₀.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πN : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {baseMap : X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor}
    {actC₀ : HodgeAtoms.Cones.PointedContractingA1Action X C₀ πC₀ baseMap}
    {actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap}
    (incl₀ : HodgeAtoms.Cones.EquivariantMorphism actC₀ actN)
    (t : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ground : U ⟶ B) (overGround : t ≫ baseMap ≅ HodgeAtoms.schemeStackMap ground)
    {Q : StackInGroupoids.{0}}
    {πQ : Q.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {actQ : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U) Q πQ (HodgeAtoms.schemeStackMap ground)}
    (eqQ : HodgeAtoms.Cones.EquivariantMorphism actQ
      (actN.pullback t (HodgeAtoms.schemeStackMap ground) overGround))
    (h : EquivariantConeChartRestriction incl₀ t ground overGround eqQ) :
    inverseImage (TauCeti.Stack.twoFiberProduct.fst πN t) (saturatedImage incl₀.φ) =
      saturatedImage eqQ.φ := by
  rw [equivariantConeChartRestriction_iff] at h
  obtain ⟨w, hEq, hoverSource, hsquareOver, hpullZero, hpullScalar, hsqScalar⟩ := h
  have key : ∀ {F G H : SchPseudofunctor.{0}} (f : F ⟶ H) (g : G ⟶ H)
      (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (r : G.obj T),
      ((f.app T).toFunctor.essImage ((g.app T).toFunctor.obj r)) ↔
        (((TauCeti.Stack.twoFiberProduct.snd f g).app T).toFunctor.essImage r) := by
    intro F G H f g T r
    constructor
    · rintro ⟨p, ⟨φ⟩⟩
      exact ⟨⟨p, r, φ⟩, ⟨Iso.refl r⟩⟩
    · rintro ⟨w, ⟨ψ⟩⟩
      exact ⟨w.fst, ⟨w.iso ≪≫ (g.app T).toFunctor.mapIso ψ⟩⟩
  have hprop : (inverseImage (TauCeti.Stack.twoFiberProduct.fst πN t)
      (saturatedImage incl₀.φ)).prop = (saturatedImage eqQ.φ).prop := by
    funext T r
    apply propext
    rw [inverseImage_prop_iff, saturatedImage_prop_iff]
    constructor
    · rintro ⟨c, ⟨φ⟩⟩
      let pIso : (πC₀.app T).toFunctor.obj c ≅ (t.app T).toFunctor.obj r.snd :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp incl₀.overX.symm T)).app c ≪≫
          (πN.app T).toFunctor.mapIso φ ≪≫ r.iso
      let p : (twoFibreProductStack πC₀ t).toSchPseudofunctor.obj T := ⟨c, r.snd, pIso⟩
      let h1 : ((w.eqC.φ.app T).toFunctor.obj p).fst ≅
            (incl₀.φ.app T).toFunctor.obj c :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.left T)).app p
      let hleft : ((w.eqC.φ.app T).toFunctor.obj p).fst ≅ r.fst := h1 ≪≫ φ
      let hright : ((w.eqC.φ.app T).toFunctor.obj p).snd ≅ r.snd :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.eqC.overX T)).app p
      have hcompat := inverseImage_fst_saturatedImage_eq_hcompat incl₀ t ground overGround eqQ w hoverSource φ
      have hiso : (w.eqC.φ.app T).toFunctor.obj p ≅ r :=
        CategoricalPullback.mkIso hleft hright hcompat
      apply (saturatedImage_prop_iff eqQ.φ T r).mpr
      refine ⟨(w.eqLocal.φ.app T).toFunctor.obj p, ⟨?_⟩⟩
      have hsquareP := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.square T)).app p
      exact hsquareP ≪≫ hiso
    · intro hR
      obtain ⟨q, ⟨ψ⟩⟩ := (saturatedImage_prop_iff eqQ.φ T r).mp hR
      let p : (twoFibreProductStack πC₀ t).toSchPseudofunctor.obj T :=
        (w.equivalence.inv.app T).toFunctor.obj q
      have hlocal : (w.eqLocal.φ.app T).toFunctor.obj p ≅ q := by
        have hu := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          w.equivalence.counit T)).app q
        rw [hEq] at hu
        exact hu
      have hsq : (w.eqC.φ.app T).toFunctor.obj p ≅ r := by
        have hsquareP := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.square T)).app p
        have h1 : (eqQ.φ.app T).toFunctor.obj ((w.eqLocal.φ.app T).toFunctor.obj p) ≅
            (eqQ.φ.app T).toFunctor.obj q := (eqQ.φ.app T).toFunctor.mapIso hlocal
        exact hsquareP.symm ≪≫ h1 ≪≫ ψ
      have hback : (incl₀.φ.app T).toFunctor.obj p.fst ≅ r.fst := by
        have hleftP := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp w.left.symm T)).app p
        exact hleftP ≪≫ ((TauCeti.Stack.twoFiberProduct.fst πN t).app T).toFunctor.mapIso hsq
      exact ⟨p.fst, ⟨hback⟩⟩
  exact congrArg Pseudofunctor.ObjectProperty.mk hprop

end HodgeAtoms.Stack
