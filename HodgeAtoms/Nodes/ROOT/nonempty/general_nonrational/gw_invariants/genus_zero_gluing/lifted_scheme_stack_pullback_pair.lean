module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_id_ext
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Given strong transformations `A` and `B` from a pseudofunctor `K` into the hom-lifted stacks
`F` and `H` whose compositions into a scheme stack `schemeStack S` agree on all objects, there
exists a paired strong transformation `L` into the hom-lifted 2-fibre product `F ×_S H` whose
components on objects and morphisms are `(A, B)` and whose composites with the lifted projections
are isomorphic to `A` and `B`. -/
theorem exists_liftedSchemeStackPullbackPair
    {S : Scheme.{0}} {F H : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom F (schemeStack S)}
    {g : StackInGroupoids.Hom H (schemeStack S)}
    {K : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (A : K ⟶ F.toSchPseudofunctor.comp catULift.{1})
    (B : K ⟶ H.toSchPseudofunctor.comp catULift.{1})
    (h : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : K.obj V),
      ((f.app V).toFunctor.obj ((A.app V).toFunctor.obj x)).down.as =
        ((g.app V).toFunctor.obj ((B.app V).toFunctor.obj x)).down.as) :
    ∃ L : K ⟶ (twoFibreProductStack f g).toSchPseudofunctor.comp catULift.{1},
      (∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : K.obj V),
        ((L.app V).toFunctor.obj x).fst = (A.app V).toFunctor.obj x ∧
        ((L.app V).toFunctor.obj x).snd = (B.app V).toFunctor.obj x) ∧
      (∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) {x y : K.obj V} (k : x ⟶ y),
        HEq ((L.app V).toFunctor.map k).down.fst ((A.app V).toFunctor.map k).down ∧
        HEq ((L.app V).toFunctor.map k).down.snd ((B.app V).toFunctor.map k).down) ∧
      Nonempty (L ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g) ≅ A) ∧
      Nonempty (L ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) ≅ B) := by
  let P := twoFibreProductStack f g
  let appF (V : LocallyDiscrete Scheme.{0}ᵒᵖ) :
      K.obj V ⥤ (P.toSchPseudofunctor.comp catULift.{1}).obj V :=
    { obj := fun x =>
        (⟨(A.app V).toFunctor.obj x, (B.app V).toFunctor.obj x,
          eqToIso (ULift.ext (Discrete.ext (h V x)))⟩ :
          CategoricalPullback (f.app V).toFunctor (g.app V).toFunctor)
      map := fun {x y} k =>
        ULift.up ⟨((A.app V).toFunctor.map k).down, ((B.app V).toFunctor.map k).down,
          Discrete.hom_eq⟩
      map_id := fun x => by
        apply ULift.ext
        apply CategoricalPullback.hom_ext
        · exact congrArg ULift.down ((A.app V).toFunctor.map_id x)
        · exact congrArg ULift.down ((B.app V).toFunctor.map_id x)
      map_comp := fun k₁ k₂ => by
        apply ULift.ext
        apply CategoricalPullback.hom_ext
        · exact congrArg ULift.down ((A.app V).toFunctor.map_comp k₁ k₂)
        · exact congrArg ULift.down ((B.app V).toFunctor.map_comp k₁ k₂) }
  have hMapId_down : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (z : (P.toSchPseudofunctor.comp catULift.{1}).obj V),
      (((P.toSchPseudofunctor.comp catULift.{1}).mapId V).hom.toNatTrans.app z).down.fst =
        (((F.toSchPseudofunctor.comp catULift.{1}).mapId V).hom.toNatTrans.app z.fst).down ∧
      (((P.toSchPseudofunctor.comp catULift.{1}).mapId V).hom.toNatTrans.app z).down.snd =
        (((H.toSchPseudofunctor.comp catULift.{1}).mapId V).hom.toNatTrans.app z.snd).down := by
    rintro ⟨V⟩ z
    have hId := twoFibreProductMapId_app.{0, 1} f g V z
    refine ⟨?_, ?_⟩
    · exact (Category.comp_id _).trans (hId.1.trans (Category.comp_id _).symm)
    · exact (Category.comp_id _).trans (hId.2.1.trans (Category.comp_id _).symm)
  have hMapComp_down : ∀ {V W U : LocallyDiscrete Scheme.{0}ᵒᵖ} (v : V ⟶ W) (w : W ⟶ U)
      (z : (P.toSchPseudofunctor.comp catULift.{1}).obj V),
      (((P.toSchPseudofunctor.comp catULift.{1}).mapComp v w).hom.toNatTrans.app z).down.fst =
        (((F.toSchPseudofunctor.comp catULift.{1}).mapComp v w).hom.toNatTrans.app z.fst).down ∧
      (((P.toSchPseudofunctor.comp catULift.{1}).mapComp v w).hom.toNatTrans.app z).down.snd =
        (((H.toSchPseudofunctor.comp catULift.{1}).mapComp v w).hom.toNatTrans.app z.snd).down := by
    rintro ⟨V⟩ ⟨W⟩ ⟨U⟩ ⟨v⟩ ⟨w⟩ z
    have hComp := twoFibreProductMapComp_app.{0, 1} f g v w z
    refine ⟨?_, ?_⟩
    · exact (Category.comp_id _).trans (hComp.1.trans (Category.comp_id _).symm)
    · exact (Category.comp_id _).trans (hComp.2.1.trans (Category.comp_id _).symm)
  let mkPulledIso {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
      {z₁ z₂ : (P.toSchPseudofunctor.comp catULift.{1}).obj V}
      (e₁ : (z₁.fst : F.toSchPseudofunctor.obj V) ≅ z₂.fst)
      (e₂ : (z₁.snd : H.toSchPseudofunctor.obj V) ≅ z₂.snd) : z₁ ≅ z₂ :=
    let eC := CategoricalPullback.mkIso e₁ e₂ Discrete.hom_eq
    ⟨ULift.up eC.hom, ULift.up eC.inv, ULift.ext eC.hom_inv_id, ULift.ext eC.inv_hom_id⟩
  let L : K ⟶ P.toSchPseudofunctor.comp catULift.{1} :=
    { app := fun V => (appF V).toCatHom
      naturality := fun {V W} v => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => mkPulledIso
          (ULiftHom.down.mapIso ((Cat.Hom.toNatIso (A.naturality v)).app x))
          (ULiftHom.down.mapIso ((Cat.Hom.toNatIso (B.naturality v)).app x)))
        (fun {x y} k => ULift.ext (CategoricalPullback.hom_ext
          (congrArg ULift.down ((A.naturality v).hom.toNatTrans.naturality k))
          (congrArg ULift.down ((B.naturality v).hom.toNatTrans.naturality k)))))
      naturality_naturality := fun {V W v w} e => by
        obtain rfl := LocallyDiscrete.eq_of_hom e
        obtain rfl : e = 𝟙 _ := Subsingleton.elim _ _
        simp
      naturality_id := fun V => cat_strongTrans_nat_id_ext _ _ _ (fun x => by
        apply ULift.ext
        apply CategoricalPullback.hom_ext
        · refine (CategoricalPullback.comp_fst _ _).trans ?_
          exact (congrArg (_ ≫ ·) (hMapId_down V ((appF V).obj x)).1).trans
            (congrArg ULift.down (cat_strongTrans_nat_id_app A V x))
        · refine (CategoricalPullback.comp_snd _ _).trans ?_
          exact (congrArg (_ ≫ ·) (hMapId_down V ((appF V).obj x)).2).trans
            (congrArg ULift.down (cat_strongTrans_nat_id_app B V x)))
      naturality_comp := fun {V W U} v w => cat_strongTrans_nat_comp_ext _ _ _ _ _ (fun x => by
        apply ULift.ext
        apply CategoricalPullback.hom_ext
        · refine (CategoricalPullback.comp_fst _ _).trans ?_
          exact (congrArg (_ ≫ ·) (hMapComp_down v w ((appF V).obj x)).1).trans
            (congrArg ULift.down (cat_strongTrans_nat_comp_app A v w x))
        · refine (CategoricalPullback.comp_snd _ _).trans ?_
          exact (congrArg (_ ≫ ·) (hMapComp_down v w ((appF V).obj x)).2).trans
            (congrArg ULift.down (cat_strongTrans_nat_comp_app B v w x))) }
  have hmapComp_hom {X Y Z : Cat.{0, 1}} (p : X ⟶ Y) (q : Y ⟶ Z) :
      (catULift.{1}.mapComp p q).hom = 𝟙 (catULift.{1}.map (p ≫ q)) :=
    eqToHom_refl (catULift.{1}.map (p ≫ q)) rfl
  have hmapComp_inv {X Y Z : Cat.{0, 1}} (p : X ⟶ Y) (q : Y ⟶ Z) :
      (catULift.{1}.mapComp p q).inv = 𝟙 (catULift.{1}.map p ≫ catULift.{1}.map q) :=
    eqToHom_refl (catULift.{1}.map p ≫ catULift.{1}.map q) rfl
  have hFst : Nonempty (L ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g) ≅ A) := by
    refine ⟨Pseudofunctor.StrongTrans.isoMk
      (fun V => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun k =>
        (Category.comp_id _).trans (Category.id_comp _).symm)))
      (fun {V W} v => ?_)⟩
    apply Cat.Hom₂.ext
    ext x
    simp only [Cat.Hom₂.comp_app, Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Cat.Hom.isoMk_hom]
    apply ULift.ext
    have hfst : (((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)).naturality
        v).hom.toNatTrans.app ((L.app V).toFunctor.obj x)).down =
        𝟙 ((F.toSchPseudofunctor.map v).toFunctor.obj ((A.app V).toFunctor.obj x)) := by
      have hnat : ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)).naturality
          v).hom =
          (catULift.{1}.map₂Iso ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g).naturality v)).hom := by
        change (catULift.{1}.mapComp _ _).inv ≫
          ((catULift.{1}.map₂Iso ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g).naturality v)).hom ≫
            (catULift.{1}.mapComp _ _).hom) = _
        rw [hmapComp_inv, hmapComp_hom]
        exact (Category.id_comp _).trans (Category.comp_id _)
      exact congrArg (fun m => (m.toNatTrans.app ((L.app V).toFunctor.obj x)).down) hnat
    change (𝟙 _ ≫ (A.naturality v).hom.toNatTrans.app x).down =
      ((((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)).app W).toFunctor.map
        ((L.naturality v).hom.toNatTrans.app x) ≫
      ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)).naturality
        v).hom.toNatTrans.app ((L.app V).toFunctor.obj x)) ≫
      ((F.toSchPseudofunctor.comp catULift.{1}).map v).toFunctor.map (𝟙 _)).down
    have hL : (𝟙 ((K.map v ≫ A.app W).toFunctor.obj x) ≫
        (A.naturality v).hom.toNatTrans.app x).down =
        ((A.naturality v).hom.toNatTrans.app x).down :=
      congrArg ULift.down (Category.id_comp _)
    have hR : ((((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)).app W).toFunctor.map
          ((L.naturality v).hom.toNatTrans.app x) ≫
        ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)).naturality
          v).hom.toNatTrans.app ((L.app V).toFunctor.obj x)) ≫
        ((F.toSchPseudofunctor.comp catULift.{1}).map v).toFunctor.map
          (𝟙 (((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)).app V).toFunctor.obj
            ((L.app V).toFunctor.obj x)))).down =
        ((L.naturality v).hom.toNatTrans.app x).down.fst ≫
          (((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)).naturality
            v).hom.toNatTrans.app ((L.app V).toFunctor.obj x)).down :=
      (congrArg (fun m => ((((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)).app W).toFunctor.map
            ((L.naturality v).hom.toNatTrans.app x) ≫
          ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)).naturality
            v).hom.toNatTrans.app ((L.app V).toFunctor.obj x)) ≫ m).down)
          (CategoryTheory.Functor.map_id _ _)).trans
        (congrArg ULift.down (Category.comp_id _))
    exact hL.trans (((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hfst.symm)).trans hR.symm)
  have hSnd : Nonempty (L ≫ liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g) ≅ B) := by
    refine ⟨Pseudofunctor.StrongTrans.isoMk
      (fun V => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun k =>
        (Category.comp_id _).trans (Category.id_comp _).symm)))
      (fun {V W} v => ?_)⟩
    apply Cat.Hom₂.ext
    ext x
    simp only [Cat.Hom₂.comp_app, Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Cat.Hom.isoMk_hom]
    apply ULift.ext
    have hsnd : (((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g)).naturality
        v).hom.toNatTrans.app ((L.app V).toFunctor.obj x)).down =
        𝟙 ((H.toSchPseudofunctor.map v).toFunctor.obj ((B.app V).toFunctor.obj x)) := by
      have hnat : ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g)).naturality
          v).hom =
          (catULift.{1}.map₂Iso ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g).naturality v)).hom := by
        change (catULift.{1}.mapComp _ _).inv ≫
          ((catULift.{1}.map₂Iso ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g).naturality v)).hom ≫
            (catULift.{1}.mapComp _ _).hom) = _
        rw [hmapComp_inv, hmapComp_hom]
        exact (Category.id_comp _).trans (Category.comp_id _)
      exact congrArg (fun m => (m.toNatTrans.app ((L.app V).toFunctor.obj x)).down) hnat
    change (𝟙 _ ≫ (B.naturality v).hom.toNatTrans.app x).down =
      ((((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g)).app W).toFunctor.map
        ((L.naturality v).hom.toNatTrans.app x) ≫
      ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g)).naturality
        v).hom.toNatTrans.app ((L.app V).toFunctor.obj x)) ≫
      ((H.toSchPseudofunctor.comp catULift.{1}).map v).toFunctor.map (𝟙 _)).down
    have hL : (𝟙 ((K.map v ≫ B.app W).toFunctor.obj x) ≫
        (B.naturality v).hom.toNatTrans.app x).down =
        ((B.naturality v).hom.toNatTrans.app x).down :=
      congrArg ULift.down (Category.id_comp _)
    have hR : ((((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g)).app W).toFunctor.map
          ((L.naturality v).hom.toNatTrans.app x) ≫
        ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g)).naturality
          v).hom.toNatTrans.app ((L.app V).toFunctor.obj x)) ≫
        ((H.toSchPseudofunctor.comp catULift.{1}).map v).toFunctor.map
          (𝟙 (((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g)).app V).toFunctor.obj
            ((L.app V).toFunctor.obj x)))).down =
        ((L.naturality v).hom.toNatTrans.app x).down.snd ≫
          (((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g)).naturality
            v).hom.toNatTrans.app ((L.app V).toFunctor.obj x)).down :=
      (congrArg (fun m => ((((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g)).app W).toFunctor.map
            ((L.naturality v).hom.toNatTrans.app x) ≫
          ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g)).naturality
            v).hom.toNatTrans.app ((L.app V).toFunctor.obj x)) ≫ m).down)
          (CategoryTheory.Functor.map_id _ _)).trans
        (congrArg ULift.down (Category.comp_id _))
    exact hL.trans (((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hsnd.symm)).trans hR.symm)
  exact ⟨L, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨HEq.rfl, HEq.rfl⟩, hFst, hSnd⟩

/-- Two strong transformations into the whiskered hom-lifted 2-fibre product of stacks over a
scheme stack are isomorphic as soon as their composites with the two lifted projections are
isomorphic. -/
theorem liftedSchemeStackPullback_iso_of_proj
    {B : Type 1} [Category.{0} B] {π : LocallyDiscrete Bᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ}
    {S : Scheme.{0}} {F H : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom F (schemeStack S)}
    {g : StackInGroupoids.Hom H (schemeStack S)}
    {W : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (L₁ L₂ : W ⟶ π.comp ((twoFibreProductStack f g).toSchPseudofunctor.comp catULift.{1}))
    (e₁ : L₁ ≫ π.whiskerLeft (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)) ≅
      L₂ ≫ π.whiskerLeft (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)))
    (e₂ : L₁ ≫ π.whiskerLeft (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g)) ≅
      L₂ ≫ π.whiskerLeft (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g))) :
    Nonempty (L₁ ≅ L₂) := by
  let e1Iso (T : LocallyDiscrete Bᵒᵖ) (x : W.obj T) :
      ((L₁.app T).toFunctor.obj x).fst ≅ ((L₂.app T).toFunctor.obj x).fst :=
    { hom := ((e₁.hom.as.app T).toNatTrans.app x).down
      inv := ((e₁.inv.as.app T).toNatTrans.app x).down
      hom_inv_id := congrArg (fun m => ((m.as.app T).toNatTrans.app x).down) e₁.hom_inv_id
      inv_hom_id := congrArg (fun m => ((m.as.app T).toNatTrans.app x).down) e₁.inv_hom_id }
  let e2Iso (T : LocallyDiscrete Bᵒᵖ) (x : W.obj T) :
      ((L₁.app T).toFunctor.obj x).snd ≅ ((L₂.app T).toFunctor.obj x).snd :=
    { hom := ((e₂.hom.as.app T).toNatTrans.app x).down
      inv := ((e₂.inv.as.app T).toNatTrans.app x).down
      hom_inv_id := congrArg (fun m => ((m.as.app T).toNatTrans.app x).down) e₂.hom_inv_id
      inv_hom_id := congrArg (fun m => ((m.as.app T).toNatTrans.app x).down) e₂.inv_hom_id }
  let compIso (T : LocallyDiscrete Bᵒᵖ) (x : W.obj T) :
      (L₁.app T).toFunctor.obj x ≅ (L₂.app T).toFunctor.obj x :=
    let eC := CategoricalPullback.mkIso (e1Iso T x) (e2Iso T x) Discrete.hom_eq
    ⟨ULift.up eC.hom, ULift.up eC.inv, ULift.ext eC.hom_inv_id, ULift.ext eC.inv_hom_id⟩
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun T => Cat.Hom.isoMk (NatIso.ofComponents (compIso T) (fun {x y} k => by
      apply ULift.ext
      apply CategoricalPullback.hom_ext
      · exact congrArg ULift.down ((e₁.hom.as.app T).toNatTrans.naturality k)
      · exact congrArg ULift.down ((e₂.hom.as.app T).toNatTrans.naturality k))))
    (fun {T T'} u => ?_)⟩
  apply Cat.Hom₂.ext
  ext x
  have hmapComp_hom {X Y Z : Cat.{0, 1}} (p : X ⟶ Y) (q : Y ⟶ Z) :
      (catULift.{1}.mapComp p q).hom = 𝟙 (catULift.{1}.map (p ≫ q)) :=
    eqToHom_refl (catULift.{1}.map (p ≫ q)) rfl
  have hmapComp_inv {X Y Z : Cat.{0, 1}} (p : X ⟶ Y) (q : Y ⟶ Z) :
      (catULift.{1}.mapComp p q).inv = 𝟙 (catULift.{1}.map p ≫ catULift.{1}.map q) :=
    eqToHom_refl (catULift.{1}.map p ≫ catULift.{1}.map q) rfl
  have hfst_w : ∀ z : (π.comp ((twoFibreProductStack f g).toSchPseudofunctor.comp catULift.{1})).obj T,
      (((π.whiskerLeft (liftStrongTrans.{1}
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g))).naturality u).hom.toNatTrans.app z).down =
        𝟙 ((F.toSchPseudofunctor.map (π.map u)).toFunctor.obj z.fst) := by
    intro z
    have hnat : ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g)).naturality
        (π.map u)).hom =
        (catULift.{1}.map₂Iso ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g).naturality
          (π.map u))).hom := by
      change (catULift.{1}.mapComp _ _).inv ≫
        ((catULift.{1}.map₂Iso ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g).naturality
          (π.map u))).hom ≫ (catULift.{1}.mapComp _ _).hom) = _
      rw [hmapComp_inv, hmapComp_hom]
      exact (Category.id_comp _).trans (Category.comp_id _)
    exact congrArg (fun m => (m.toNatTrans.app z).down) hnat
  have hsnd_w : ∀ z : (π.comp ((twoFibreProductStack f g).toSchPseudofunctor.comp catULift.{1})).obj T,
      (((π.whiskerLeft (liftStrongTrans.{1}
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g))).naturality u).hom.toNatTrans.app z).down =
        𝟙 ((H.toSchPseudofunctor.map (π.map u)).toFunctor.obj z.snd) := by
    intro z
    have hnat : ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g)).naturality
        (π.map u)).hom =
        (catULift.{1}.map₂Iso ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g).naturality
          (π.map u))).hom := by
      change (catULift.{1}.mapComp _ _).inv ≫
        ((catULift.{1}.map₂Iso ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g).naturality
          (π.map u))).hom ≫ (catULift.{1}.mapComp _ _).hom) = _
      rw [hmapComp_inv, hmapComp_hom]
      exact (Category.id_comp _).trans (Category.comp_id _)
    exact congrArg (fun m => (m.toNatTrans.app z).down) hnat
  have h1' : ((e₁.hom.as.app T').toNatTrans.app ((W.map u).toFunctor.obj x)).down ≫
        ((L₂.naturality u).hom.toNatTrans.app x).down.fst =
      ((L₁.naturality u).hom.toNatTrans.app x).down.fst ≫
        ((F.toSchPseudofunctor.map (π.map u)).toFunctor.map
          ((e₁.hom.as.app T).toNatTrans.app x).down) := by
    have h1a := congrArg (fun m => m.toNatTrans.app x) (e₁.hom.as.naturality u)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h1a
    have h1b := congrArg ULift.down h1a
    change ((e₁.hom.as.app T').toNatTrans.app ((W.map u).toFunctor.obj x)).down ≫
        (((L₂.naturality u).hom.toNatTrans.app x).down.fst ≫
          (((π.whiskerLeft (liftStrongTrans.{1}
            (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g))).naturality u).hom.toNatTrans.app
              ((L₂.app T).toFunctor.obj x)).down) =
        (((L₁.naturality u).hom.toNatTrans.app x).down.fst ≫
          (((π.whiskerLeft (liftStrongTrans.{1}
            (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f g))).naturality u).hom.toNatTrans.app
              ((L₁.app T).toFunctor.obj x)).down) ≫
        ((F.toSchPseudofunctor.map (π.map u)).toFunctor.map
          ((e₁.hom.as.app T).toNatTrans.app x).down) at h1b
    have hR := congrArg (((e₁.hom.as.app T').toNatTrans.app ((W.map u).toFunctor.obj x)).down ≫ ·)
      ((Category.comp_id ((L₂.naturality u).hom.toNatTrans.app x).down.fst).symm.trans
        (congrArg (((L₂.naturality u).hom.toNatTrans.app x).down.fst ≫ ·)
          (hfst_w ((L₂.app T).toFunctor.obj x)).symm))
    have hL := congrArg (· ≫ (F.toSchPseudofunctor.map (π.map u)).toFunctor.map
        ((e₁.hom.as.app T).toNatTrans.app x).down)
      ((congrArg (((L₁.naturality u).hom.toNatTrans.app x).down.fst ≫ ·)
        (hfst_w ((L₁.app T).toFunctor.obj x))).trans (Category.comp_id _))
    exact hR.trans (h1b.trans hL)
  have h2' : ((e₂.hom.as.app T').toNatTrans.app ((W.map u).toFunctor.obj x)).down ≫
        ((L₂.naturality u).hom.toNatTrans.app x).down.snd =
      ((L₁.naturality u).hom.toNatTrans.app x).down.snd ≫
        ((H.toSchPseudofunctor.map (π.map u)).toFunctor.map
          ((e₂.hom.as.app T).toNatTrans.app x).down) := by
    have h2a := congrArg (fun m => m.toNatTrans.app x) (e₂.hom.as.naturality u)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h2a
    have h2b := congrArg ULift.down h2a
    change ((e₂.hom.as.app T').toNatTrans.app ((W.map u).toFunctor.obj x)).down ≫
        (((L₂.naturality u).hom.toNatTrans.app x).down.snd ≫
          (((π.whiskerLeft (liftStrongTrans.{1}
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g))).naturality u).hom.toNatTrans.app
              ((L₂.app T).toFunctor.obj x)).down) =
        (((L₁.naturality u).hom.toNatTrans.app x).down.snd ≫
          (((π.whiskerLeft (liftStrongTrans.{1}
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f g))).naturality u).hom.toNatTrans.app
              ((L₁.app T).toFunctor.obj x)).down) ≫
        ((H.toSchPseudofunctor.map (π.map u)).toFunctor.map
          ((e₂.hom.as.app T).toNatTrans.app x).down) at h2b
    have hR := congrArg (((e₂.hom.as.app T').toNatTrans.app ((W.map u).toFunctor.obj x)).down ≫ ·)
      ((Category.comp_id ((L₂.naturality u).hom.toNatTrans.app x).down.snd).symm.trans
        (congrArg (((L₂.naturality u).hom.toNatTrans.app x).down.snd ≫ ·)
          (hsnd_w ((L₂.app T).toFunctor.obj x)).symm))
    have hL := congrArg (· ≫ (H.toSchPseudofunctor.map (π.map u)).toFunctor.map
        ((e₂.hom.as.app T).toNatTrans.app x).down)
      ((congrArg (((L₁.naturality u).hom.toNatTrans.app x).down.snd ≫ ·)
        (hsnd_w ((L₁.app T).toFunctor.obj x))).trans (Category.comp_id _))
    exact hR.trans (h2b.trans hL)
  apply ULift.ext
  apply CategoricalPullback.hom_ext
  · exact h1'
  · exact h2'

end HodgeAtoms.Stack
