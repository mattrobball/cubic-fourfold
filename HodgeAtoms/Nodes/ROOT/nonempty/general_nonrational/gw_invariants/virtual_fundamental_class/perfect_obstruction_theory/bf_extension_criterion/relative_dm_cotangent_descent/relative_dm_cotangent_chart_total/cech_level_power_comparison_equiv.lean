module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.«relative_cotangent_cech_square.relativeCechPowerMapIso»

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The power comparison from the indexed power of a 2-fibre product of stacks
in groupoids to the 2-fibre product of the indexed powers is an equivalence on
every fibre: pointwise it is the equivalence between the product of pullbacks
and the pullback of the products. -/
@[blueprint "cech_level_power_comparison_equiv"]
theorem cechLevel_powerComparison_isEquivalence {X S V : SchPseudofunctor.{u}}
    (f : X ⟶ S) (t : V ⟶ S) (I : Type) :
    ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
          (relativeCechPowerHom I f) (relativeCechPowerHom I t)
          (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t))
          (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))
          (relativeCechPowerMapIso I (twoFibreProductComm.{u, u + 1} f t))).app W).toFunctor).IsEquivalence := by
  let P := TauCeti.Stack.twoFiberProduct.{u + 1, u} f t
  let powF := relativeCechPowerHom I f
  let tBase := relativeCechPowerHom I t
  let powXB := TauCeti.Stack.twoFiberProduct.{u + 1, u} powF tBase
  let fstP := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t
  let sndP := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t
  let ePow : relativeCechPowerHom I fstP ≫ powF ≅ relativeCechPowerHom I sndP ≫ tBase :=
    relativeCechPowerMapIso I (twoFibreProductComm.{u, u + 1} f t)
  let ψ : (P.comp (catPower I)).StrongTrans powXB :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} powF tBase
      (relativeCechPowerHom I fstP) (relativeCechPowerHom I sndP) ePow
  let unpack (W : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      (powXB.obj W) ⥤ ((P.comp (catPower I)).obj W) :=
    { obj := fun y i =>
        { fst := y.fst i
          snd := y.snd i
          iso :=
            { hom := y.iso.hom i
              inv := y.iso.inv i
              hom_inv_id := congrFun y.iso.hom_inv_id i
              inv_hom_id := congrFun y.iso.inv_hom_id i } }
      map := fun {_ _} φ i =>
        { fst := φ.fst i
          snd := φ.snd i
          w := congrFun φ.w i }
      map_id := fun _ => by
        funext i
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext <;> rfl
      map_comp := fun _ _ => by
        funext i
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext <;> rfl }
  have hψapp : ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((ψ.app W).toFunctor).IsEquivalence := by
    intro W
    let hmk : ∀ (x : ((P.comp (catPower I)).obj W)) (i : I),
        x i ≅ (unpack W).obj ((ψ.app W).toFunctor.obj x) i := fun x i =>
      CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        have h1 : ((ψ.app W).toFunctor.obj x).iso =
            TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} powF tBase
              (relativeCechPowerHom I fstP) (relativeCechPowerHom I sndP) ePow W x :=
          TauCeti.Stack.twoFiberProduct.liftApp_obj_iso.{u + 1, u} powF tBase _ _ ePow W x
        have step1 : (f.app W).toFunctor.map (𝟙 ((x i).fst)) ≫
              ((unpack W).obj ((ψ.app W).toFunctor.obj x) i).iso.hom =
            (((ψ.app W).toFunctor.obj x).iso.hom) i := by
          simp only [unpack, CategoryTheory.Functor.map_id]
          erw [CategoryTheory.Category.id_comp]
        have step2 : (((ψ.app W).toFunctor.obj x).iso.hom) i = (x i).iso.hom := by
          rw [congrArg (fun e => e.hom i) h1]
          simp only [TauCeti.Stack.twoFiberProduct.liftIso_hom, ePow,
            CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app]
          exact (relativeCechPowerMapIso_hom_app I (twoFibreProductComm.{u, u + 1} f t) W x i).trans
            (TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app.{u + 1, u} f t W (x i))
        apply Eq.trans step1
        apply Eq.trans step2
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id])
    have hmk_fst : ∀ (x : ((P.comp (catPower I)).obj W)) (i : I),
        (hmk x i).hom.fst = 𝟙 ((x i).fst) := fun x i => rfl
    have hmk_snd : ∀ (x : ((P.comp (catPower I)).obj W)) (i : I),
        (hmk x i).hom.snd = 𝟙 ((x i).snd) := fun x i => rfl
    let e : CategoryTheory.Equivalence ((P.comp (catPower I)).obj W) (powXB.obj W) :=
      CategoryTheory.Equivalence.mk (ψ.app W).toFunctor (unpack W)
        (NatIso.ofComponents (fun x =>
          { hom := fun i => (hmk x i).hom
            inv := fun i => (hmk x i).inv
            hom_inv_id := funext fun i => (hmk x i).hom_inv_id
            inv_hom_id := funext fun i => (hmk x i).inv_hom_id }) (by
          intro x y φ
          funext i
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · set_option backward.isDefEq.respectTransparency false in
            change (φ i).fst ≫ (hmk y i).hom.fst =
              (hmk x i).hom.fst ≫ ((ψ.app W).toFunctor.map φ).fst i
            rw [hmk_fst x i, hmk_fst y i]
            simp only [Category.comp_id, Category.id_comp]
            have h2 : ((ψ.app W).toFunctor.map φ).fst =
                ((relativeCechPowerHom I fstP).app W).toFunctor.map φ :=
              TauCeti.Stack.twoFiberProduct.liftApp_map_fst.{u + 1, u} powF tBase _ _ ePow W φ
            exact (congrFun h2 i).symm
          · set_option backward.isDefEq.respectTransparency false in
            change (φ i).snd ≫ (hmk y i).hom.snd =
              (hmk x i).hom.snd ≫ ((ψ.app W).toFunctor.map φ).snd i
            rw [hmk_snd x i, hmk_snd y i]
            simp only [Category.comp_id, Category.id_comp]
            have h2 : ((ψ.app W).toFunctor.map φ).snd =
                ((relativeCechPowerHom I sndP).app W).toFunctor.map φ :=
              TauCeti.Stack.twoFiberProduct.liftApp_map_snd.{u + 1, u} powF tBase _ _ ePow W φ
            exact (congrFun h2 i).symm))
        (NatIso.ofComponents (fun y =>
          CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            funext i
            have h1 : ((ψ.app W).toFunctor.obj ((unpack W).obj y)).iso =
                TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} powF tBase
                  (relativeCechPowerHom I fstP) (relativeCechPowerHom I sndP) ePow W
                  ((unpack W).obj y) :=
              TauCeti.Stack.twoFiberProduct.liftApp_obj_iso.{u + 1, u} powF tBase _ _ ePow W _
            have step1 : (((powF.app W).toFunctor.map
                    (𝟙 (((unpack W ⋙ (ψ.app W).toFunctor).obj y).fst)) ≫ y.iso.hom) i) =
                y.iso.hom i := by
              rw [CategoryTheory.Functor.map_id]
              exact congrFun (CategoryTheory.Category.id_comp y.iso.hom) i
            have step2 : y.iso.hom i =
                (((ψ.app W).toFunctor.obj ((unpack W).obj y)).iso.hom) i := by
              rw [congrArg (fun e => e.hom i) h1]
              simp only [TauCeti.Stack.twoFiberProduct.liftIso_hom, ePow,
                CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app]
              exact ((relativeCechPowerMapIso_hom_app I
                  (twoFibreProductComm.{u, u + 1} f t) W
                  ((unpack W).obj y) i).trans
                (TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app.{u + 1, u} f t W
                  (((unpack W).obj y) i))).symm
            have step3 : (((ψ.app W).toFunctor.obj ((unpack W).obj y)).iso.hom) i =
                ((((unpack W ⋙ (ψ.app W).toFunctor).obj y).iso.hom ≫
                  (tBase.app W).toFunctor.map
                    (𝟙 (((unpack W ⋙ (ψ.app W).toFunctor).obj y).snd))) i) := by
              simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Pi.comp_apply,
                CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id,
                CategoryTheory.Category.id_comp]
            apply Eq.trans step1
            apply Eq.trans step2
            exact step3)) (by
          intro x y φ
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · funext i
            change ((ψ.app W).toFunctor.map ((unpack W).map φ)).fst i ≫ _ = _ ≫ φ.fst i
            change ((ψ.app W).toFunctor.map ((unpack W).map φ)).fst i ≫ 𝟙 _ = 𝟙 _ ≫ φ.fst i
            rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
            have h2 : ((ψ.app W).toFunctor.map ((unpack W).map φ)).fst =
                ((relativeCechPowerHom I fstP).app W).toFunctor.map ((unpack W).map φ) :=
              TauCeti.Stack.twoFiberProduct.liftApp_map_fst.{u + 1, u} powF tBase _ _ ePow W _
            exact congrFun h2 i
          · funext i
            change ((ψ.app W).toFunctor.map ((unpack W).map φ)).snd i ≫
                𝟙 (((ψ.app W).toFunctor.obj ((unpack W).obj y)).snd i) =
              𝟙 (((ψ.app W).toFunctor.obj ((unpack W).obj x)).snd i) ≫ φ.snd i
            erw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
            have h2 : ((ψ.app W).toFunctor.map ((unpack W).map φ)).snd =
                ((relativeCechPowerHom I sndP).app W).toFunctor.map ((unpack W).map φ) :=
              TauCeti.Stack.twoFiberProduct.liftApp_map_snd.{u + 1, u} powF tBase _ _ ePow W _
            rw [h2]
            rfl))
    exact e.isEquivalence_functor
  exact hψapp

end HodgeAtoms.Stack
