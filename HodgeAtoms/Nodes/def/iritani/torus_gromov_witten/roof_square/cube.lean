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
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.category
import HodgeAtoms.Nodes.def.stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.comparison

public section

open CategoryTheory Limits Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- A cartesian second leg suffices for the first projection. The second projection
cell is cartesian as well if the first leg is cartesian. -/
theorem twoCartesianSquareAt_cubeFirst {M₁ M₂ C₁ C₂ B₁ B₂ : StackInGroupoids.{0}}
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (p₂ : StackInGroupoids.Hom M₂ B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (m : StackInGroupoids.Hom M₂ M₁)
    (c : StackInGroupoids.Hom C₂ C₁)
    (b : StackInGroupoids.Hom B₂ B₁)
    (e : Cell(M₂, B₁; m ≫ p₁, p₂ ≫ b)) (d : Cell(C₂, B₁; c ≫ q₁, q₂ ≫ b))
    (hc : TwoCartesianSquareAt q₁ b c q₂) (hd : cartesianSquareCell hc = d) :
    let θ : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (twoFibreProductStack p₁ q₁) :=
      twoFiberProductCubeMap p₁ q₁ p₂ q₂ m c b e d
    ∃ (sq : TwoCartesianSquareAt (Y := (twoFibreProductStack p₂ q₂).toSchPseudofunctor)
          (TauCeti.Stack.twoFiberProduct.fst p₁ q₁) m θ (TauCeti.Stack.twoFiberProduct.fst p₂ q₂))
      (eρ : Cell(twoFibreProductStack p₂ q₂, C₁;
        θ ≫ TauCeti.Stack.twoFiberProduct.snd p₁ q₁, TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)),
      (∀ T x,
        (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
            (e.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.fst p₂ q₂).app T).toFunctor.obj x) ≫
            (b.app T).toFunctor.map (((twoFibreProductComm p₂ q₂).hom.as.app T).toNatTrans.app x) =
          ((twoFibreProductComm p₁ q₁).hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
            (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
            (d.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app T).toFunctor.obj x)) ∧
      ∀ hm : TwoCartesianSquareAt p₁ b m p₂, cartesianSquareCell hm = e →
      ∃ (sr : TwoCartesianSquareAt (Y := (twoFibreProductStack p₂ q₂).toSchPseudofunctor)
        (TauCeti.Stack.twoFiberProduct.snd p₁ q₁) c θ (TauCeti.Stack.twoFiberProduct.snd p₂ q₂)),
        cartesianSquareCell sr = eρ := by
  rw [twoFiberProductCubeMap_def p₁ q₁ p₂ q₂ m c b e d]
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
      Cat.Hom₂.comp_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans,
      Functor.associator_hom_app, Functor.associator_inv_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      Category.assoc]
    simp
  let L : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (twoFibreProductStack p₁ q₁) :=
    TauCeti.Stack.twoFiberProduct.lift p₁ q₁
      (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ m)
      (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)
      (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d)
  let eρ := TauCeti.Stack.twoFiberProduct.liftCompSnd p₁ q₁
    (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ m) (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)
    (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d)
  let commFst := TauCeti.Stack.twoFiberProduct.liftCompFst p₁ q₁
    (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ m) (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c)
    (twoFiberProductCubeCell p₁ q₁ p₂ q₂ m c b e d)
  have hpt :
      ∀ T x,
        (p₁.app T).toFunctor.map (((commFst).hom.as.app T).toNatTrans.app x) ≫
            (e.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.fst p₂ q₂).app T).toFunctor.obj x) ≫
            (b.app T).toFunctor.map (((twoFibreProductComm p₂ q₂).hom.as.app T).toNatTrans.app x) =
          ((twoFibreProductComm p₁ q₁).hom.as.app T).toNatTrans.app ((L.app T).toFunctor.obj x) ≫
            (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
            (d.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app T).toFunctor.obj x) := by
    intro T x
    obtain ⟨u⟩ := T
    obtain ⟨T⟩ := u
    show (p₁.app (.mk (op T))).toFunctor.map (((commFst).hom.as.app (.mk (op T))).toNatTrans.app x) ≫
        (e.hom.as.app (.mk (op T))).toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.fst p₂ q₂).app (.mk (op T))).toFunctor.obj x) ≫
        (b.app (.mk (op T))).toFunctor.map (((twoFibreProductComm p₂ q₂).hom.as.app (.mk (op T))).toNatTrans.app x) =
      ((twoFibreProductComm p₁ q₁).hom.as.app (.mk (op T))).toNatTrans.app
        (((L.app (.mk (op T))).toFunctor.obj x)) ≫
        (q₁.app (.mk (op T))).toFunctor.map ((eρ.hom.as.app (.mk (op T))).toNatTrans.app x) ≫
        (d.hom.as.app (.mk (op T))).toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app (.mk (op T))).toFunctor.obj x)
    have h1 : ((commFst).hom.as.app (.mk (op T))).toNatTrans.app x = 𝟙 _ := rfl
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
    simp only [h1, h5]
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.comp_id _).symm.trans (Category.assoc _ _ _)

  have heq (T : Scheme.{0}ᵒᵖ) :=
    letI := M₁.isGroupoid T.unop
    letI := M₂.isGroupoid T.unop
    letI := C₁.isGroupoid T.unop
    letI := C₂.isGroupoid T.unop
    letI := B₁.isGroupoid T.unop
    letI := B₂.isGroupoid T.unop
    categoricalPullback_cubeFirst (p₁.app ⟨T⟩).toFunctor (q₁.app ⟨T⟩).toFunctor
      (p₂.app ⟨T⟩).toFunctor (q₂.app ⟨T⟩).toFunctor
      (m.app ⟨T⟩).toFunctor (c.app ⟨T⟩).toFunctor (b.app ⟨T⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨T⟩))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d ⟨T⟩))
      (L.app ⟨T⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commFst ⟨T⟩))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eρ ⟨T⟩))
      (by
        simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        exact hpt ⟨T⟩)
      (isEquivalence_of_twoCartesianSquareAt d hc ((cartesianSquareCell_eq_comm hc).symm.trans hd) T)
  let Q : TwoCartesianSquare (TauCeti.Stack.twoFiberProduct.fst p₁ q₁) m :=
    ⟨(twoFibreProductStack p₁ q₁).isGroupoid, M₁.isGroupoid, M₂.isGroupoid, _, L,
      TauCeti.Stack.twoFiberProduct.fst p₂ q₂, commFst, fun T => heq T⟩
  refine ⟨TwoCartesianSquareAt.mk Q rfl HEq.rfl HEq.rfl, eρ, ?_, ?_⟩
  · rw [cartesianSquareCell_eq_comm, TwoCartesianSquareAt.comm_mk_self]
    exact hpt
  intro hm he
  have heq₂ (T : Scheme.{0}ᵒᵖ) :=
    letI := M₁.isGroupoid T.unop
    letI := M₂.isGroupoid T.unop
    letI := C₁.isGroupoid T.unop
    letI := C₂.isGroupoid T.unop
    letI := B₁.isGroupoid T.unop
    letI := B₂.isGroupoid T.unop
    categoricalPullback_cube (p₁.app ⟨T⟩).toFunctor (q₁.app ⟨T⟩).toFunctor
      (p₂.app ⟨T⟩).toFunctor (q₂.app ⟨T⟩).toFunctor
      (m.app ⟨T⟩).toFunctor (c.app ⟨T⟩).toFunctor (b.app ⟨T⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨T⟩))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d ⟨T⟩))
      (L.app ⟨T⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commFst ⟨T⟩))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eρ ⟨T⟩))
      (by
        simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        exact hpt ⟨T⟩)
      (isEquivalence_of_twoCartesianSquareAt e hm ((cartesianSquareCell_eq_comm hm).symm.trans he) T)
      (isEquivalence_of_twoCartesianSquareAt d hc ((cartesianSquareCell_eq_comm hc).symm.trans hd) T)
  let R : TwoCartesianSquare (TauCeti.Stack.twoFiberProduct.snd p₁ q₁) c :=
    ⟨(twoFibreProductStack p₁ q₁).isGroupoid, C₁.isGroupoid, C₂.isGroupoid, _, L,
      TauCeti.Stack.twoFiberProduct.snd p₂ q₂, eρ, fun T => (heq₂ T).2⟩
  refine ⟨TwoCartesianSquareAt.mk R rfl HEq.rfl HEq.rfl, ?_⟩
  rw [cartesianSquareCell_eq_comm, TwoCartesianSquareAt.comm_mk_self]

/-- Cartesian comparison of the two legs of a cospan gives cartesian
comparison of both projections of its fibre product, with the cube identity. -/
theorem twoCartesianSquareAt_cubeBaseChange {M₁ M₂ C₁ C₂ B₁ B₂ : StackInGroupoids.{0}}
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (p₂ : StackInGroupoids.Hom M₂ B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (m : StackInGroupoids.Hom M₂ M₁)
    (c : StackInGroupoids.Hom C₂ C₁)
    (b : StackInGroupoids.Hom B₂ B₁)
    (e : Cell(M₂, B₁; m ≫ p₁, p₂ ≫ b)) (d : Cell(C₂, B₁; c ≫ q₁, q₂ ≫ b))
    (hm : TwoCartesianSquareAt p₁ b m p₂) (he : cartesianSquareCell hm = e)
    (hc : TwoCartesianSquareAt q₁ b c q₂) (hd : cartesianSquareCell hc = d) :
    let θ : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (twoFibreProductStack p₁ q₁) :=
      twoFiberProductCubeMap p₁ q₁ p₂ q₂ m c b e d
    ∃ (sq : TwoCartesianSquareAt (Y := (twoFibreProductStack p₂ q₂).toSchPseudofunctor)
          (TauCeti.Stack.twoFiberProduct.fst p₁ q₁) m θ (TauCeti.Stack.twoFiberProduct.fst p₂ q₂))
      (eρ : Cell(twoFibreProductStack p₂ q₂, C₁;
        θ ≫ TauCeti.Stack.twoFiberProduct.snd p₁ q₁, TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ c))
      (sr : TwoCartesianSquareAt (Y := (twoFibreProductStack p₂ q₂).toSchPseudofunctor)
        (TauCeti.Stack.twoFiberProduct.snd p₁ q₁) c θ (TauCeti.Stack.twoFiberProduct.snd p₂ q₂)),
      cartesianSquareCell sr = eρ ∧
      ∀ T x,
        (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
            (e.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.fst p₂ q₂).app T).toFunctor.obj x) ≫
            (b.app T).toFunctor.map (((twoFibreProductComm p₂ q₂).hom.as.app T).toNatTrans.app x) =
          ((twoFibreProductComm p₁ q₁).hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
            (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
            (d.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app T).toFunctor.obj x) := by
  obtain ⟨sq, eρ, hpt, hr⟩ := twoCartesianSquareAt_cubeFirst p₁ q₁ p₂ q₂ m c b e d hc hd
  obtain ⟨sr, hs⟩ := hr hm he
  exact ⟨sq, eρ, sr, hs, hpt⟩

end HodgeAtoms.Stack
