module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.equivalence
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api

public section

open CategoryTheory Limits Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- If the maps of the three factors are equivalences, `twoFiberProductCubeMap` is an equivalence,
its square over the first factor is Cartesian, and the cube of the two fibre products commutes. -/
theorem exists_twoCartesianSquareAt_cubeMap {M₁ M₂ C₁ C₂ B₁ B₂ : StackInGroupoids.{0}}
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (p₂ : StackInGroupoids.Hom M₂ B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (m : StackInGroupoids.Hom M₂ M₁) (hm : m.IsFiberwiseEquiv)
    (c : StackInGroupoids.Hom C₂ C₁) (hc : c.IsFiberwiseEquiv)
    (b : StackInGroupoids.Hom B₂ B₁) (hb : b.IsFiberwiseEquiv)
    (e : Cell(M₂, B₁; m ≫ p₁, p₂ ≫ b)) (d : Cell(C₂, B₁; c ≫ q₁, q₂ ≫ b)) :
    let θ : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (twoFibreProductStack p₁ q₁) :=
      twoFiberProductCubeMap p₁ q₁ p₂ q₂ m c b e d
    θ.IsFiberwiseEquiv ∧
    ∃ (sq : TwoCartesianSquareAt (Y := (twoFibreProductStack p₂ q₂).toSchPseudofunctor)
          (TauCeti.Stack.twoFiberProduct.fst p₁ q₁) m θ (TauCeti.Stack.twoFiberProduct.fst p₂ q₂))
      (eρ : Cell(twoFibreProductStack p₂ q₂, C₁;
        θ ≫ TauCeti.Stack.twoFiberProduct.snd p₁ q₁, TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)),
      ∀ T x,
        (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
            (e.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.fst p₂ q₂).app T).toFunctor.obj x) ≫
            (b.app T).toFunctor.map (((twoFibreProductComm p₂ q₂).hom.as.app T).toNatTrans.app x) =
          ((twoFibreProductComm p₁ q₁).hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
            (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
            (d.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app T).toFunctor.obj x) := by
  rw [twoFiberProductCubeMap_def p₁ q₁ p₂ q₂ m c b e d]
  have hmT : ∀ T : Scheme.{0}, (m.app (.mk (op T))).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff m).mp hm
  have hcT : ∀ T : Scheme.{0}, (c.app (.mk (op T))).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff c).mp hc
  have hbT : ∀ T : Scheme.{0}, (b.app (.mk (op T))).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff b).mp hb
  have key_hcell : ∀ (T : Scheme.{0}) (x : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj
        (.mk (op T))),
      ((twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d).hom.as.app (.mk (op T))).toNatTrans.app x =
        (((e.hom.as.app (.mk (op T))).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.fst p₂ q₂).app (.mk (op T))).toFunctor.obj x) ≫
            (b.app (.mk (op T))).toFunctor.map x.iso.hom) ≫
          (d.inv.as.app (.mk (op T))).toNatTrans.app
            (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app (.mk (op T))).toFunctor.obj x)) := by
    intro T x
    rw [twoFiberProductCubeCell_def]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Cat.Hom₂.comp_app, Cat.Hom₂.id_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans,
      Functor.associator_hom_app, Functor.associator_inv_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      Category.assoc]
    simp
  have hθloc : ∀ U : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift p₁ q₁
        (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ m)
        (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)
        (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d)).app U).toFunctor.IsEquivalence := by
    rintro ⟨b'⟩
    obtain ⟨T⟩ := b'
    haveI := hmT T
    haveI := hcT T
    haveI := hbT T
    have hy0 : ∀ x, ((HodgeAtoms.Stack.pullbackMap
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e (.mk (op T))))
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d (.mk (op T))))).obj x).iso.hom =
        (((e.hom.as.app (.mk (op T))).toNatTrans.app x.fst ≫
            (b.app (.mk (op T))).toFunctor.map x.iso.hom) ≫
          (d.inv.as.app (.mk (op T))).toNatTrans.app x.snd) := by
      intro x
      show (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e (.mk (op T)))).app x.fst ≪≫
            (b.app (.mk (op T))).toFunctor.mapIso x.iso ≪≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d (.mk (op T)))).app x.snd).symm).hom = _)
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv,
        Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Category.assoc]
    have hFiso : ∀ x : (TauCeti.Stack.twoFiberProduct p₂ q₂).obj (.mk (op T)),
        (((TauCeti.Stack.twoFiberProduct.lift p₁ q₁
            (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ m)
            (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)
            (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d)).app (.mk (op T))).toFunctor.obj x).iso.hom =
          ((twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d).hom.as.app (.mk (op T))).toNatTrans.app x := by
      intro x
      change ((TauCeti.Stack.twoFiberProduct.liftApp p₁ q₁
        (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ m)
        (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)
        (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d) (.mk (op T))).obj x).iso.hom =
        ((twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d).hom.as.app (.mk (op T))).toNatTrans.app x
      rw [TauCeti.Stack.twoFiberProduct.liftApp_obj_iso,
        TauCeti.Stack.twoFiberProduct.liftIso_hom]
    have keyIsoLift :
        ((TauCeti.Stack.twoFiberProduct.lift p₁ q₁
            (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ m)
            (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)
            (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d)).app (.mk (op T))).toFunctor ≅
          HodgeAtoms.Stack.pullbackMap
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e (.mk (op T))))
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d (.mk (op T)))) :=
      NatIso.ofComponents
        (fun x =>
          { hom := { fst := 𝟙 _, snd := 𝟙 _,
                     w := by
                       simp
                       rw [hFiso x]
                       change (e.hom.as.app (.mk (op T))).toNatTrans.app
                           (((TauCeti.Stack.twoFiberProduct.fst p₂ q₂).app
                             (.mk (op T))).toFunctor.obj x) ≫
                           (b.app (.mk (op T))).toFunctor.map x.iso.hom ≫
                           (d.inv.as.app (.mk (op T))).toNatTrans.app
                             (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app
                               (.mk (op T))).toFunctor.obj x) =
                         ((twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d).hom.as.app
                           (.mk (op T))).toNatTrans.app x
                       rw [← Category.assoc]
                       exact (key_hcell T x).symm }
            inv := { fst := 𝟙 _, snd := 𝟙 _,
                     w := by
                       simp
                       rw [hFiso x]
                       change ((twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d).hom.as.app
                           (.mk (op T))).toNatTrans.app x =
                         (e.hom.as.app (.mk (op T))).toNatTrans.app
                           (((TauCeti.Stack.twoFiberProduct.fst p₂ q₂).app
                             (.mk (op T))).toFunctor.obj x) ≫
                           (b.app (.mk (op T))).toFunctor.map x.iso.hom ≫
                           (d.inv.as.app (.mk (op T))).toNatTrans.app
                             (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app
                               (.mk (op T))).toFunctor.obj x)
                       rw [← Category.assoc]
                       exact key_hcell T x }
            hom_inv_id := CategoricalPullback.hom_ext (by exact Category.id_comp _)
              (by exact Category.id_comp _)
            inv_hom_id := CategoricalPullback.hom_ext (by exact Category.id_comp _)
              (by exact Category.id_comp _) })
        (fun {x y} φ => CategoricalPullback.hom_ext
          (by exact (Category.comp_id _).trans (Category.id_comp _).symm)
          (by exact (Category.comp_id _).trans (Category.id_comp _).symm))
    exact Functor.isEquivalence_iff_of_iso keyIsoLift |>.mpr
      (HodgeAtoms.Stack.pullbackMap_isEquivalence
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e (.mk (op T))) :
          ((m.app (.mk (op T))).toFunctor) ⋙ (p₁.app (.mk (op T))).toFunctor ≅
            ((p₂.app (.mk (op T))).toFunctor) ⋙ (b.app (.mk (op T))).toFunctor)
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d (.mk (op T))) :
          ((c.app (.mk (op T))).toFunctor) ⋙ (q₁.app (.mk (op T))).toFunctor ≅
            ((q₂.app (.mk (op T))).toFunctor) ⋙ (b.app (.mk (op T))).toFunctor))
  let L : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (twoFibreProductStack p₁ q₁) :=
    TauCeti.Stack.twoFiberProduct.lift p₁ q₁
      (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ m)
      (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)
      (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d)
  have hLfib : L.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff L).mpr (fun T => hθloc (.mk (op T)))
  refine ⟨hLfib, ?_⟩
  let eρ := TauCeti.Stack.twoFiberProduct.liftCompSnd p₁ q₁
    (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ m) (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)
    (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d)
  let commFst := TauCeti.Stack.twoFiberProduct.liftCompFst p₁ q₁
    (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ m) (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)
    (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d)
  let sqBody : TwoCartesianSquare (TauCeti.Stack.twoFiberProduct.fst p₁ q₁) m := {
    isGroupoidValued_source := (twoFibreProductStack p₁ q₁).isGroupoid
    isGroupoidValued_target := M₁.isGroupoid
    isGroupoidValued_base := M₂.isGroupoid
    apex := (twoFibreProductStack p₂ q₂).toSchPseudofunctor
    fst := L
    snd := TauCeti.Stack.twoFiberProduct.fst p₂ q₂
    comm := commFst
    isEquivalence := fun b' => by
      haveI : ((m.app ⟨b'⟩).toFunctor).IsEquivalence :=
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff m).mp hm b'.unop
      have hcomp :
          (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
            ((TauCeti.Stack.twoFiberProduct.fst p₁ q₁).app ⟨b'⟩).toFunctor
            (m.app ⟨b'⟩).toFunctor
            ((twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨b'⟩)).obj
            ({ fst := (L.app ⟨b'⟩).toFunctor
               snd := ((TauCeti.Stack.twoFiberProduct.fst p₂ q₂).app ⟨b'⟩).toFunctor
               iso := Cat.Hom.toNatIso
                 (Pseudofunctor.StrongTrans.isoApp commFst ⟨b'⟩) } :
              CategoricalPullback.CatCommSqOver
                ((TauCeti.Stack.twoFiberProduct.fst p₁ q₁).app ⟨b'⟩).toFunctor
                (m.app ⟨b'⟩).toFunctor
                ((twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨b'⟩))
            ⋙ CategoricalPullback.π₁
              ((TauCeti.Stack.twoFiberProduct.fst p₁ q₁).app ⟨b'⟩).toFunctor
              (m.app ⟨b'⟩).toFunctor
            = (L.app ⟨b'⟩).toFunctor := by
        rfl
      haveI : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
            ((TauCeti.Stack.twoFiberProduct.fst p₁ q₁).app ⟨b'⟩).toFunctor
            (m.app ⟨b'⟩).toFunctor
            ((twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨b'⟩)).obj
            ({ fst := (L.app ⟨b'⟩).toFunctor
               snd := ((TauCeti.Stack.twoFiberProduct.fst p₂ q₂).app ⟨b'⟩).toFunctor
               iso := Cat.Hom.toNatIso
                 (Pseudofunctor.StrongTrans.isoApp commFst ⟨b'⟩) } :
              CategoricalPullback.CatCommSqOver
                ((TauCeti.Stack.twoFiberProduct.fst p₁ q₁).app ⟨b'⟩).toFunctor
                (m.app ⟨b'⟩).toFunctor
                ((twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨b'⟩))
            ⋙ CategoricalPullback.π₁
              ((TauCeti.Stack.twoFiberProduct.fst p₁ q₁).app ⟨b'⟩).toFunctor
              (m.app ⟨b'⟩).toFunctor).IsEquivalence :=
        hcomp.symm ▸ hθloc ⟨b'⟩
      exact Functor.isEquivalence_of_comp_right _
        (CategoricalPullback.π₁ ((TauCeti.Stack.twoFiberProduct.fst p₁ q₁).app ⟨b'⟩).toFunctor
          (m.app ⟨b'⟩).toFunctor) }
  let sq : TwoCartesianSquareAt (Y := (twoFibreProductStack p₂ q₂).toSchPseudofunctor)
      (TauCeti.Stack.twoFiberProduct.fst p₁ q₁) m L
      (TauCeti.Stack.twoFiberProduct.fst p₂ q₂) :=
    HodgeAtoms.Stack.TwoCartesianSquareAt.mk sqBody rfl HEq.rfl HEq.rfl
  refine ⟨sq, eρ, fun T x => ?_⟩
  obtain ⟨u⟩ := T
  obtain ⟨T⟩ := u
  show (p₁.app (.mk (op T))).toFunctor.map (((cartesianSquareCell sq).hom.as.app (.mk (op T))).toNatTrans.app x) ≫
      (e.hom.as.app (.mk (op T))).toNatTrans.app
        (((TauCeti.Stack.twoFiberProduct.fst p₂ q₂).app (.mk (op T))).toFunctor.obj x) ≫
      (b.app (.mk (op T))).toFunctor.map (((twoFibreProductComm p₂ q₂).hom.as.app (.mk (op T))).toNatTrans.app x) =
    ((twoFibreProductComm p₁ q₁).hom.as.app (.mk (op T))).toNatTrans.app
      (((L.app (.mk (op T))).toFunctor.obj x)) ≫
      (q₁.app (.mk (op T))).toFunctor.map ((eρ.hom.as.app (.mk (op T))).toNatTrans.app x) ≫
      (d.hom.as.app (.mk (op T))).toNatTrans.app
        (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app (.mk (op T))).toFunctor.obj x)
  have h1 : ((cartesianSquareCell sq).hom.as.app (.mk (op T))).toNatTrans.app x = 𝟙 _ := by
    rw [show sq = HodgeAtoms.Stack.TwoCartesianSquareAt.mk sqBody rfl HEq.rfl HEq.rfl from rfl,
      HodgeAtoms.cartesianSquareCell_eq_comm,
      HodgeAtoms.Stack.TwoCartesianSquareAt.comm_mk_self]
    exact rfl
  have h2 : (eρ.hom.as.app (.mk (op T))).toNatTrans.app x = 𝟙 _ := rfl
  have h5 : ((twoFibreProductComm p₂ q₂).hom.as.app (.mk (op T))).toNatTrans.app x = x.iso.hom :=
    TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app p₂ q₂ (.mk (op T)) x
  have h3 : ((twoFibreProductComm p₁ q₁).hom.as.app (.mk (op T))).toNatTrans.app
        ((L.app (.mk (op T))).toFunctor.obj x) =
        ((twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d).hom.as.app (.mk (op T))).toNatTrans.app x :=
    TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app p₁ q₁ (.mk (op T))
      ((L.app (.mk (op T))).toFunctor.obj x)
  have hdi : (d.inv.as.app (.mk (op T))).toNatTrans.app
        (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app (.mk (op T))).toFunctor.obj x) ≫
        (d.hom.as.app (.mk (op T))).toNatTrans.app
        (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app (.mk (op T))).toFunctor.obj x) = 𝟙 _ :=
    congrArg (fun mm => (mm.as.app (.mk (op T))).toNatTrans.app
      (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app (.mk (op T))).toFunctor.obj x)) d.inv_hom_id
  have hmid : (d.inv.as.app { as := op T }).toNatTrans.app
        (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app { as := op T }).toFunctor.obj x) ≫
        (q₁.app { as := op T }).toFunctor.map ((eρ.hom.as.app { as := op T }).toNatTrans.app x) ≫
          (d.hom.as.app { as := op T }).toNatTrans.app
            (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app { as := op T }).toFunctor.obj x) = 𝟙 _ := by
    rw [h2,
      show ((q₁.app { as := op T }).toFunctor.map
          (𝟙 (((TauCeti.Stack.twoFiberProduct.lift p₁ q₁ (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ m)
                (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)
                (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d) ≫
              TauCeti.Stack.twoFiberProduct.snd p₁ q₁).app { as := op T }).toFunctor.obj x))) =
        𝟙 (((q₁.app { as := op T }).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.lift p₁ q₁ (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ m)
                (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)
                (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d) ≫
              TauCeti.Stack.twoFiberProduct.snd p₁ q₁).app { as := op T }).toFunctor.obj x))) from
      CategoryTheory.Functor.map_id _ _,
      show 𝟙 (((q₁.app { as := op T }).toFunctor.obj
          (((TauCeti.Stack.twoFiberProduct.lift p₁ q₁ (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ m)
                (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)
                (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d) ≫
              TauCeti.Stack.twoFiberProduct.snd p₁ q₁).app { as := op T }).toFunctor.obj x))) ≫
          (d.hom.as.app { as := op T }).toNatTrans.app
            (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app { as := op T }).toFunctor.obj x) =
        (d.hom.as.app { as := op T }).toNatTrans.app
            (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app { as := op T }).toFunctor.obj x) from
      Category.id_comp _]
    exact hdi
  simp only [h3, key_hcell T x, Category.assoc]
  rw [hmid]
  simp only [h1, h5, Category.assoc]
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact (Category.comp_id _).symm.trans (Category.assoc _ _ _)

