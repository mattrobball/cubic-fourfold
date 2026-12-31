module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_lift
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp_eval.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.forgetComparisonEdge.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api

/-! # Equivariant functoriality of `mixedCanonicalTorsorMap` -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option cleanup.letToHave false

private theorem along_chase {D : Type*} [Category* D]
    {wY wX aY bY bX cY cX d e t : D}
    {e₁ : wY ⟶ aY} {e₂ : aY ⟶ wX}
    {αY : wY ⟶ bY} {αY' : aY ⟶ cY} {αX : wX ⟶ bX}
    {qYinv : bY ⟶ d} {qYhom : d ⟶ bY}
    {uMap : bY ⟶ cY} {fComp : cY ⟶ bX}
    {qXinv : bX ⟶ cX} {θ : d ⟶ cX} {isoX : cX ⟶ e} {isoY : d ⟶ e} {toT : e ⟶ t}
    (hcomm : isoY = θ ≫ isoX)
    (hθ : θ = qYhom ≫ uMap ≫ fComp ≫ qXinv)
    (hcancel : qYinv ≫ qYhom = 𝟙 bY)
    (hnatY : αY ≫ uMap = e₁ ≫ αY')
    (hedge : αY' ≫ fComp = e₂ ≫ αX) :
    (e₁ ≫ e₂) ≫ αX ≫ qXinv ≫ isoX ≫ toT = αY ≫ qYinv ≫ isoY ≫ toT := by
  rw [hcomm, hθ]
  simp only [Category.assoc]
  rw [← Category.assoc qYinv qYhom, hcancel, Category.id_comp]
  rw [← Category.assoc αY, hnatY, Category.assoc, ← Category.assoc αY', hedge, Category.assoc]


/-- Cancel the two vertical comparison isomorphisms on the source side. -/
theorem along_chase_vertical {C D : Type*} [Category* C] [Category* D]
    (p : D ⥤ C) (v : C) {a b c d e f : D}
    (m : a ⟶ b) (i : b ⟶ c) (j : c ⟶ d) (g : a ⟶ e) (h : e ⟶ f) (k : f ⟶ d)
    [IsIso i] [IsIso j]
    (hi : p.IsHomLift (𝟙 v) i) (hj : p.IsHomLift (𝟙 v) j)
    (hg : p.IsHomLift (𝟙 v) g) (hh : p.IsHomLift (𝟙 v) h) (hk : p.IsHomLift (𝟙 v) k)
    (eq : m ≫ i ≫ j = g ≫ h ≫ k) : p.IsHomLift (𝟙 v) m := by
  have hm : m = (g ≫ h ≫ k) ≫ inv j ≫ inv i := by
    rw [← eq]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hm]
  infer_instance

/-- Fully abstract equivariant functoriality for `mixedCanonicalTorsorMapGen` along a 2-fibre
product base change `twoFibreProductLift`. -/
private theorem mixedCanonicalTorsorMapGen_along_abstract
    {C : Type*} [Category* C]
    {F_X' F_Y' B' K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (qXL : F_X' ⟶ K) (qYL : F_Y' ⟶ K) (uL : F_X' ⟶ F_Y') (cL : B' ⟶ K)
    (θf : uL ≫ qYL ≅ qXL)
    {D_X D_Y D_H T_X T_Y : Type*}
    [Category* D_X] [Category* D_Y] [Category* D_H] [Category* T_X] [Category* T_Y]
    (σX : F_X'.CoGrothendieck ⥤ D_X) (σY : F_Y'.CoGrothendieck ⥤ D_Y)
    (σH : K.CoGrothendieck ⥤ D_H)
    (M_sXY : D_X ⥤ D_Y) (MαY : D_Y ⥤ D_H) (MαX : D_X ⥤ D_H)
    (compU : Pseudofunctor.CoGrothendieck.map uL ⋙ σY ≅ σX ⋙ M_sXY)
    (compQX : Pseudofunctor.CoGrothendieck.map qXL ⋙ σH ≅ σX ⋙ MαX)
    (compQY : Pseudofunctor.CoGrothendieck.map qYL ⋙ σH ≅ σY ⋙ MαY)
    (eSlice : M_sXY ⋙ MαY ≅ MαX)
    (hθ : ∀ y : F_X'.CoGrothendieck,
      σH.map ((Pseudofunctor.CoGrothendieck.ι K y.base).map
        ((θf.hom.as.app ⟨op y.base⟩).toNatTrans.app y.fiber)) =
      compQY.hom.app ((Pseudofunctor.CoGrothendieck.map uL).obj y) ≫
        MαY.map (compU.hom.app y) ≫
        eSlice.hom.app (σX.obj y) ≫
        compQX.inv.app y)
    (E_X : D_X ⥤ T_X) (E_Y : D_Y ⥤ T_Y)
    (U_X : T_X ⥤ D_H) (U_Y : T_Y ⥤ D_H)
    (M_XY : T_X ⥤ T_Y) (hMU : M_XY ⋙ U_Y = U_X)
    (isoPresX : MαX ≅ E_X ⋙ U_X)
    (isoPresY : MαY ≅ E_Y ⋙ U_Y)
    (af : M_sXY ⋙ E_Y ≅ E_X ⋙ M_XY)
    (haf : ∀ z : D_X,
      eSlice.hom.app z ≫ isoPresX.hom.app z =
        isoPresY.hom.app (M_sXY.obj z) ≫
          U_Y.map (af.hom.app z) ≫ eqToHom (Functor.congr_obj hMU (E_X.obj z)))
    (t : D_H)
    (toT : Pseudofunctor.CoGrothendieck.map cL ⋙ σH ⟶ (Functor.const _).obj t)
    (p : D_H ⥤ C)
    (hK : ∀ {x y : K.CoGrothendieck} (m : x ⟶ y), p.IsHomLift m.base (σH.map m))
    (hX : ∀ z : F_X'.CoGrothendieck,
      p.IsHomLift (𝟙 z.base) (isoPresX.inv.app (σX.obj z)) ∧
      p.IsHomLift (𝟙 z.base) (compQX.inv.app z))
    (hY : ∀ z : F_Y'.CoGrothendieck,
      p.IsHomLift (𝟙 z.base) (isoPresY.inv.app (σY.obj z)) ∧
      p.IsHomLift (𝟙 z.base) (compQY.inv.app z))
    (x : (TauCeti.Stack.twoFiberProduct.{1, 0} qXL cL).CoGrothendieck) :
    let π₁X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} qXL cL
    let π₂X := TauCeti.Stack.twoFiberProduct.snd.{1, 0} qXL cL
    let π₁Y := TauCeti.Stack.twoFiberProduct.fst.{1, 0} qYL cL
    let θcone := (α_ π₁X uL qYL) ≪≫ (Bicategory.whiskerLeftIso π₁X θf) ≪≫
      twoFibreProductComm.{0, 1} qXL cL
    let liftL := twoFibreProductLift.{0, 1} qYL cL (π₁X ≫ uL) π₂X θcone
    let y₀ := (Pseudofunctor.CoGrothendieck.map liftL).obj x
    let WX := Pseudofunctor.CoGrothendieck.map π₁X ⋙ σX ⋙ E_X
    let WY := Pseudofunctor.CoGrothendieck.map π₁Y ⋙ σY ⋙ E_Y
    ∃ e : WY.obj y₀ ≅ M_XY.obj (WX.obj x),
      p.IsHomLift (𝟙 x.base) (U_Y.map e.hom) ∧
      U_Y.map e.hom ≫ eqToHom (Functor.congr_obj hMU (WX.obj x)) ≫
          (mixedCanonicalTorsorMapGen qXL cL σX σH MαX compQX.inv
            E_X U_X isoPresX.inv t toT).app x =
        (mixedCanonicalTorsorMapGen qYL cL σY σH MαY compQY.inv
          E_Y U_Y isoPresY.inv t toT).app y₀ := by
  intro π₁X π₂X π₁Y θcone liftL y₀ WX WY
  let cX := Pseudofunctor.CoGrothendieck.map π₁X
  let cY := Pseudofunctor.CoGrothendieck.map π₁Y
  let xS := σX.obj (cX.obj x)
  let e : WY.obj y₀ ≅ M_XY.obj (WX.obj x) := E_Y.mapIso (compU.app (cX.obj x)) ≪≫ af.app xS
  refine ⟨e, ?_⟩
  have hcomm_y :
      σH.map ((Pseudofunctor.CoGrothendieck.ι K y₀.base).map y₀.fiber.iso.hom) =
      σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map
        ((θf.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber.fst)) ≫
      σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map x.fiber.iso.hom) := by
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    have hy_iso : y₀.fiber.iso.hom =
        ((θf.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber.fst) ≫ x.fiber.iso.hom := by
      have h1 := twoFibreProductLift_app_obj_iso_hom qYL cL
        (π₁X ≫ uL) π₂X θcone ⟨op x.base⟩ x.fiber
      change y₀.fiber.iso.hom = 𝟙 _ ≫
        (𝟙 _ ≫ (θf.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber.fst ≫ x.fiber.iso.hom) ≫
        𝟙 _ at h1
      simpa only [Category.id_comp, Category.comp_id] using h1
    rw [hy_iso]
    exact (Pseudofunctor.CoGrothendieck.ι K x.base).map_comp
      ((θf.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber.fst) x.fiber.iso.hom
  have hθx := hθ (cX.obj x)
  have hedge := haf xS
  have hnatY :
      isoPresY.inv.app (σY.obj (cY.obj y₀)) ≫ MαY.map (compU.hom.app (cX.obj x)) =
      U_Y.map (E_Y.map (compU.hom.app (cX.obj x))) ≫ isoPresY.inv.app (M_sXY.obj xS) :=
    (isoPresY.inv.naturality (compU.hom.app (cX.obj x))).symm
  have hedge_inv :
      isoPresY.inv.app (M_sXY.obj xS) ≫ eSlice.hom.app xS =
      (U_Y.map (af.hom.app xS) ≫ eqToHom (Functor.congr_obj hMU (E_X.obj xS))) ≫
        isoPresX.inv.app xS := by
    let φ := eSlice.hom.app xS
    let ψ := U_Y.map (af.hom.app xS) ≫ eqToHom (Functor.congr_obj hMU (E_X.obj xS))
    calc
      isoPresY.inv.app (M_sXY.obj xS) ≫ φ
          = isoPresY.inv.app _ ≫ (φ ≫ isoPresX.hom.app xS) ≫ isoPresX.inv.app xS := by
            rw [Category.assoc, isoPresX.hom_inv_id_app xS, Category.comp_id]
      _ = isoPresY.inv.app _ ≫ (isoPresY.hom.app _ ≫ ψ) ≫ isoPresX.inv.app xS := by
            rw [hedge]
      _ = (isoPresY.inv.app _ ≫ isoPresY.hom.app _) ≫ ψ ≫ isoPresX.inv.app xS := by
            simp only [Category.assoc]
      _ = ψ ≫ isoPresX.inv.app xS := by rw [isoPresY.inv_hom_id_app _, Category.id_comp]
  have hcancel : compQY.inv.app (cY.obj y₀) ≫
      compQY.hom.app ((Pseudofunctor.CoGrothendieck.map uL).obj (cX.obj x)) = 𝟙 _ :=
    compQY.inv_hom_id_app (cY.obj y₀)
  have he_map : U_Y.map e.hom ≫ eqToHom (Functor.congr_obj hMU (WX.obj x)) =
      U_Y.map (E_Y.map (compU.hom.app (cX.obj x))) ≫
        (U_Y.map (af.hom.app xS) ≫ eqToHom (Functor.congr_obj hMU (E_X.obj xS))) := by
    change U_Y.map (E_Y.map (compU.hom.app (cX.obj x)) ≫ af.hom.app xS) ≫ _ = _
    rw [CategoryTheory.Functor.map_comp, Category.assoc]
  constructor
  · apply (IsHomLift.eqToHom_comp_lift_iff p _ _ (Functor.congr_obj hMU (WX.obj x))).mp
    refine along_chase_vertical p x.base _ _ _ _ _ _ (hX (cX.obj x)).1 (hX (cX.obj x)).2
      (hY (cY.obj y₀)).1 (hY (cY.obj y₀)).2
      (hK ((Pseudofunctor.CoGrothendieck.ι K x.base).map
        ((θf.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber.fst))) ?_
    rw [he_map]
    have hv := along_chase (isoX := 𝟙 ((Pseudofunctor.CoGrothendieck.map qXL ⋙ σH).obj (cX.obj x))) (toT := 𝟙 _) (isoY := _) (Category.comp_id _).symm
      hθx hcancel hnatY hedge_inv
    simp only [Category.comp_id] at hv
    exact hv.trans (congrArg
      (fun z => isoPresY.inv.app (σY.obj (cY.obj y₀)) ≫ compQY.inv.app (cY.obj y₀) ≫ z)
      (Category.comp_id (σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map
        ((θf.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber.fst)))))
  rw [mixedCanonicalTorsorMapGen_app, mixedCanonicalTorsorMapGen_app, ← Category.assoc, he_map]
  exact along_chase hcomm_y hθx hcancel hnatY hedge_inv

private theorem twoFibreProductBaseChange_left {S : Scheme.{0}} {X Y Z B : StackOver S}
    (qX : StackOver.Hom X Z) (qY : StackOver.Hom Y Z) (c : StackOver.Hom B Z)
    (u : StackOver.Hom X Y)
    (θf : @CategoryTheory.Iso (X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) _
      ((u.left : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≫
        (qY.left : Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor))
      (qX.left : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)) :
    let π₁X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} qX.left c.left
    let π₂X := TauCeti.Stack.twoFiberProduct.snd.{1, 0} qX.left c.left
    let θcone := (α_ π₁X u.left qY.left) ≪≫ (Bicategory.whiskerLeftIso π₁X θf) ≪≫
      twoFibreProductComm.{0, 1} qX.left c.left
    (StackOver.twoFibreProductBaseChange qX qY c u θf).left =
      twoFibreProductLift.{0, 1} qY.left c.left (π₁X ≫ u.left) π₂X θcone :=
  StackOver.twoFibreProductLiftWithCells_left qY c _ (StackOver.twoFibreProductSnd qX c) _

/-- Abstract equivariant functoriality for `mixedCanonicalTorsorMapGen` along a slice morphism
`sXY : F_X ⟶ F_Y` over `H`. -/
private theorem mixedCanonicalTorsorMapGen_along {S : Scheme.{0}}
    {F_X F_Y H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hFXG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F_X.obj ⟨U⟩))
    (hFYG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F_Y.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFXS : F_X.IsStack (Scheme.fppfTopology.over S))
    (hFYS : F_Y.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (sXY : F_X ⟶ F_Y) (αY : F_Y ⟶ H) (αX : F_X ⟶ H)
    (eSlice : Pseudofunctor.CoGrothendieck.map sXY ⋙ Pseudofunctor.CoGrothendieck.map αY ≅
      Pseudofunctor.CoGrothendieck.map αX)
    (heSlice : ∀ x : F_X.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget H).map (eSlice.hom.app x) = 𝟙 x.base)
    {T_X T_Y : Type*} [Category* T_X] [Category* T_Y]
    (E_X : F_X.CoGrothendieck ⥤ T_X) (E_Y : F_Y.CoGrothendieck ⥤ T_Y)
    (U_X : T_X ⥤ H.CoGrothendieck) (U_Y : T_Y ⥤ H.CoGrothendieck)
    (M_XY : T_X ⥤ T_Y) (hMU : M_XY ⋙ U_Y = U_X)
    (isoPresX : Pseudofunctor.CoGrothendieck.map αX ≅ E_X ⋙ U_X)
    (isoPresY : Pseudofunctor.CoGrothendieck.map αY ≅ E_Y ⋙ U_Y)
    (af : Pseudofunctor.CoGrothendieck.map sXY ⋙ E_Y ≅ E_X ⋙ M_XY)
    (haf : ∀ x : F_X.CoGrothendieck,
      eSlice.hom.app x ≫ isoPresX.hom.app x =
        isoPresY.hom.app ((Pseudofunctor.CoGrothendieck.map sXY).obj x) ≫
          U_Y.map (af.hom.app x) ≫ eqToHom (Functor.congr_obj hMU (E_X.obj x)))
    {B : StackOver S}
    (c : StackOver.Hom B (StackOver.ofSlice H hHG hHS))
    (t : H.CoGrothendieck)
    (toT : Pseudofunctor.CoGrothendieck.map c.left ⋙ sliceExtensionTotalComparison H ⟶
      (Functor.const _).obj t) :
    let qX := StackOver.ofSliceMap hFXG hHG hFXS hHS αX
    let qY := StackOver.ofSliceMap hFYG hHG hFYS hHS αY
    let compQX := StackOver.ofSliceMapComparison hFXG hHG hFXS hHS αX
    let compQY := StackOver.ofSliceMapComparison hFYG hHG hFYS hHS αY
    let WX := Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} qX.left c.left) ⋙
      sliceExtensionTotalComparison F_X ⋙ E_X
    let WY := Pseudofunctor.CoGrothendieck.map
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} qY.left c.left) ⋙
      sliceExtensionTotalComparison F_Y ⋙ E_Y
    let ε := StackOver.twoFibreProductBaseChangeOfSlice hFXG hFYG hHG hFXS hFYS hHS
      sXY αY αX eSlice heSlice c
    let p := totalProj H
    (∀ z : (sliceExtension F_X).CoGrothendieck,
      p.IsHomLift (𝟙 z.base) (isoPresX.inv.app ((sliceExtensionTotalComparison F_X).obj z)) ∧
      p.IsHomLift (𝟙 z.base) (compQX.inv.app z)) →
    (∀ z : (sliceExtension F_Y).CoGrothendieck,
      p.IsHomLift (𝟙 z.base) (isoPresY.inv.app ((sliceExtensionTotalComparison F_Y).obj z)) ∧
      p.IsHomLift (𝟙 z.base) (compQY.inv.app z)) →
    ∀ x : (StackOver.twoFibreProduct qX c).X.toSchPseudofunctor.CoGrothendieck,
      ∃ e : WY.obj ((Pseudofunctor.CoGrothendieck.map ε.left).obj x) ≅ M_XY.obj (WX.obj x),
        p.IsHomLift (𝟙 x.base) (U_Y.map e.hom) ∧
        U_Y.map e.hom ≫ eqToHom (Functor.congr_obj hMU (WX.obj x)) ≫
            (mixedCanonicalTorsorMapGen qX.left c.left
              (sliceExtensionTotalComparison F_X) (sliceExtensionTotalComparison H)
              (Pseudofunctor.CoGrothendieck.map αX) compQX.inv
              E_X U_X isoPresX.inv t toT).app x =
          (mixedCanonicalTorsorMapGen qY.left c.left
            (sliceExtensionTotalComparison F_Y) (sliceExtensionTotalComparison H)
            (Pseudofunctor.CoGrothendieck.map αY) compQY.inv
            E_Y U_Y isoPresY.inv t toT).app
            ((Pseudofunctor.CoGrothendieck.map ε.left).obj x) := by
  intro qX qY compQX compQY WX WY ε p hX hY x
  let u := StackOver.ofSliceMap hFXG hFYG hFXS hFYS sXY
  let θf := StackOver.ofSliceMapComp hFXG hFYG hHG hFXS hFYS hHS sXY αY αX eSlice heSlice
  have hε_left := twoFibreProductBaseChange_left qX qY c u θf
  have hy_eq : (Pseudofunctor.CoGrothendieck.map ε.left).obj x =
      (Pseudofunctor.CoGrothendieck.map (twoFibreProductLift.{0, 1} qY.left c.left
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} qX.left c.left ≫ u.left)
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} qX.left c.left)
        ((α_ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} qX.left c.left) u.left qY.left) ≪≫
          (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{1, 0} qX.left c.left) θf) ≪≫
          twoFibreProductComm.{0, 1} qX.left c.left))).obj x :=
    congrArg (fun M => (Pseudofunctor.CoGrothendieck.map M).obj x) hε_left
  rw [hy_eq]
  exact mixedCanonicalTorsorMapGen_along_abstract qX.left qY.left u.left c.left θf
    (sliceExtensionTotalComparison F_X) (sliceExtensionTotalComparison F_Y)
    (sliceExtensionTotalComparison H)
    (Pseudofunctor.CoGrothendieck.map sXY) (Pseudofunctor.CoGrothendieck.map αY)
    (Pseudofunctor.CoGrothendieck.map αX)
    (StackOver.ofSliceMapComparison hFXG hFYG hFXS hFYS sXY)
    compQX compQY eSlice
    (StackOver.ofSliceMapComp_totalComparison hFXG hFYG hHG hFXS hFYS hHS sXY αY αX eSlice heSlice)
    E_X E_Y U_X U_Y M_XY hMU isoPresX isoPresY af haf t toT p
    (fun {a b} φ => IsHomLift.of_fac (p := totalProj H) φ.base
      ((sliceExtensionTotalComparison H).map φ) a.fiber.2 b.fiber.2
      (sliceExtensionTotalComparison_map_base_left H φ).symm) hX hY x

/-- Postcomposition along an equivariant morphism `f : A.action ⟶ D.action` induces an isomorphism
on action-quotient total objects over `a.mixed` that intertwines the canonical torsor morphisms
to `a.pair.torsorObject`. -/
theorem mixedCanonicalTorsorMap_along_vertical {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (X Y : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) X.val)
    (D : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) Y.val)
    (f : A.action ⟶ D.action) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let qX := stackActionQuotientForget G X A
    let qY := stackActionQuotientForget G Y D
    let PX := stackActionQuotientSlicePresentation G X A
    let PY := stackActionQuotientSlicePresentation G Y D
    let WX := Pseudofunctor.CoGrothendieck.map (a.toQuotient qX).left ⋙
      sliceExtensionTotalComparison PX.1 ⋙ PX.2.val.functor
    let WY := Pseudofunctor.CoGrothendieck.map (a.toQuotient qY).left ⋙
      sliceExtensionTotalComparison PY.1 ⋙ PY.2.val.functor
    let ε := stackActionMixedQuotientMapAlong G X A a.classifying Y D f
    ∀ x : (a.mixed qX).X.toSchPseudofunctor.CoGrothendieck,
      ∃ e : WY.obj ((Pseudofunctor.CoGrothendieck.map ε.left).obj x) ≅
          (stackActionQuotientTotalMap G f).obj (WX.obj x),
        (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).IsHomLift (𝟙 x.base) e.hom.base ∧
        e.hom.base ≫ (mixedCanonicalTorsorMap a X A).app x =
          (mixedCanonicalTorsorMap a Y D).app ((Pseudofunctor.CoGrothendieck.map ε.left).obj x) := by
  intro S G qX qY PX PY WX WY ε x
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let hPX := stackActionQuotient_isStack G X A PX.1 PX.2.val PX.2.property
  let hPY := stackActionQuotient_isStack G Y D PY.1 PY.2.val PY.2.property
  let hHgrp : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩) := fun U =>
    inferInstanceAs (IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop))
  let hHs : H.IsStack (Scheme.fppfTopology.over S) := quotientSlice_isStack G.X (Over.mk (𝟙 S))
  obtain ⟨af, haf⟩ := stackActionQuotientSliceForgetComparison_edge G X Y A D f
  have hcompQX : stackActionQuotientForgetComparison (r := r) X A =
      StackOver.ofSliceMapComparison hPX.1 hHgrp hPX.2 hHs
        (stackActionQuotientSliceForget G X A) :=
    (stackActionQuotientForgetComparison_eq (r := r) X A).trans
      (ofSliceMapComparisonTransport_rfl hPX.1 hHgrp hPX.2 hHs
        (stackActionQuotientSliceForget G X A))
  have hcompQY : stackActionQuotientForgetComparison (r := r) Y D =
      StackOver.ofSliceMapComparison hPY.1 hHgrp hPY.2 hHs
        (stackActionQuotientSliceForget G Y D) :=
    (stackActionQuotientForgetComparison_eq (r := r) Y D).trans
      (ofSliceMapComparisonTransport_rfl hPY.1 hHgrp hPY.2 hHs
        (stackActionQuotientSliceForget G Y D))
  have haf' : ∀ z : PX.1.CoGrothendieck,
      (stackActionQuotientSliceForgetComparison G X Y A D f).hom.app z ≫
          (stackActionQuotientSlicePresentationForgetIso G X A).hom.app z =
        (stackActionQuotientSlicePresentationForgetIso G Y D).hom.app
          ((Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A D f)).obj z) ≫
        (Pseudofunctor.CoGrothendieck.forget _).map (af.hom.app z) ≫
          eqToHom (Functor.congr_obj (rfl : stackActionQuotientTotalMap G f ⋙
            Pseudofunctor.CoGrothendieck.forget _ = Pseudofunctor.CoGrothendieck.forget _)
            (PX.2.val.functor.obj z)) := fun z =>
    (haf z).trans (by rw [eqToHom_refl, Category.comp_id])
  have hx := mixedCanonicalComparisonLifts (r := r) X A
  have hy := mixedCanonicalComparisonLifts (r := r) Y D
  rw [hcompQX] at hx
  rw [hcompQY] at hy
  obtain ⟨e, hv, he⟩ := mixedCanonicalTorsorMapGen_along hPX.1 hPY.1 hHgrp hPX.2 hPY.2 hHs
    (stackActionQuotientSliceMap G X Y A D f)
    (stackActionQuotientSliceForget G Y D)
    (stackActionQuotientSliceForget G X A)
    (stackActionQuotientSliceForgetComparison G X Y A D f)
    (stackActionQuotientSliceForgetComparison_base G X Y A D f)
    PX.2.val.functor PY.2.val.functor
    (Pseudofunctor.CoGrothendieck.forget _) (Pseudofunctor.CoGrothendieck.forget _)
    (stackActionQuotientTotalMap G f) rfl
    (stackActionQuotientSlicePresentationForgetIso G X A)
    (stackActionQuotientSlicePresentationForgetIso G Y D)
    af haf'
    a.classifying ⟨a.pair.quotient, a.pair.torsorObject⟩ (classifyingToPairTorsor a) hx hy x
  refine ⟨e, hv, ?_⟩
  rw [mixedCanonicalTorsorMap_eq a X A, mixedCanonicalTorsorMap_eq a Y D, hcompQX, hcompQY]
  have h1 : ∀ {a b c : H.CoGrothendieck} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
      (p : b = b), f ≫ eqToHom p ≫ g = h → f ≫ g = h := by
    intro _ _ _ _ _ _ p hp
    simpa only [eqToHom_refl, Category.id_comp] using hp
  exact h1 _ he

/-- Postcomposition along an equivariant morphism `f : A.action ⟶ D.action` induces an isomorphism
on action-quotient total objects over `a.mixed` that intertwines the canonical torsor morphisms
to `a.pair.torsorObject`. -/
theorem mixedCanonicalTorsorMap_along {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (X Y : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) X.val)
    (D : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) Y.val)
    (f : A.action ⟶ D.action) :
    let _S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let qX := stackActionQuotientForget G X A
    let qY := stackActionQuotientForget G Y D
    let PX := stackActionQuotientSlicePresentation G X A
    let PY := stackActionQuotientSlicePresentation G Y D
    let WX := Pseudofunctor.CoGrothendieck.map (a.toQuotient qX).left ⋙
      sliceExtensionTotalComparison PX.1 ⋙ PX.2.val.functor
    let WY := Pseudofunctor.CoGrothendieck.map (a.toQuotient qY).left ⋙
      sliceExtensionTotalComparison PY.1 ⋙ PY.2.val.functor
    let ε := stackActionMixedQuotientMapAlong G X A a.classifying Y D f
    ∀ x : (a.mixed qX).X.toSchPseudofunctor.CoGrothendieck,
      ∃ e : WY.obj ((Pseudofunctor.CoGrothendieck.map ε.left).obj x) ≅
          (stackActionQuotientTotalMap G f).obj (WX.obj x),
        e.hom.base ≫ (mixedCanonicalTorsorMap a X A).app x =
          (mixedCanonicalTorsorMap a Y D).app ((Pseudofunctor.CoGrothendieck.map ε.left).obj x) := by
  intro _ _ _ _ _ _ _ _ _ x
  obtain ⟨e, -, he⟩ := mixedCanonicalTorsorMap_along_vertical a X Y A D f x
  exact ⟨e, he⟩

end HodgeAtoms.Stack
