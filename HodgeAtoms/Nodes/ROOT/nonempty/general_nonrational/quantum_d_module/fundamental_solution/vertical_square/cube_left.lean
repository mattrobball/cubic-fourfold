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
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonProjections
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.cartesian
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

open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison squareComparison_proj)
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

/-- Pulling back the second leg suffices to make the first projection
of the induced map of fibre products cartesian. -/
theorem verticalCubeLeft {M₁ M₂ C₁ C₂ B₁ B₂ : StackInGroupoids.{0}}
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (p₂ : StackInGroupoids.Hom M₂ B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (m : StackInGroupoids.Hom M₂ M₁)
    (c : StackInGroupoids.Hom C₂ C₁)
    (b : StackInGroupoids.Hom B₂ B₁)
    (e : Cell(M₂, B₁; m ≫ p₁, p₂ ≫ b)) (d : Cell(C₂, B₁; c ≫ q₁, q₂ ≫ b))
    (hd : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[c,T] fib[q₂,T] fib[q₁,T] fib[b,T] cell[d,T]).IsEquivalence) :
    let θ : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (twoFibreProductStack p₁ q₁) :=
      twoFiberProductCubeMap p₁ q₁ p₂ q₂ m c b e d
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

  have heq (T : Scheme.{0}ᵒᵖ) : (squareComparison fib[L,⟨T⟩]
      fib[TauCeti.Stack.twoFiberProduct.fst p₂ q₂,⟨T⟩]
      fib[TauCeti.Stack.twoFiberProduct.fst p₁ q₁,⟨T⟩] fib[m,⟨T⟩] cell[commFst,⟨T⟩]).IsEquivalence := by
    let f₁ := fib[p₁,⟨T⟩]
    let g₁ := fib[q₁,⟨T⟩]
    let f₂ := fib[p₂,⟨T⟩]
    let g₂ := fib[q₂,⟨T⟩]
    let u₁ := CategoricalPullback.π₁ f₁ g₁
    let v₁ := CategoricalPullback.π₂ f₁ g₁
    let u₂ := CategoricalPullback.π₁ f₂ g₂
    let v₂ := CategoricalPullback.π₂ f₂ g₂
    let a₁ := CatCommSq.iso u₁ v₁ f₁ g₁
    let a₂ := CatCommSq.iso u₂ v₂ f₂ g₂
    have h₁ : (squareComparison u₁ v₁ f₁ g₁ a₁).IsEquivalence := by
      have he : squareComparison u₁ v₁ f₁ g₁ a₁ = 𝟭 _ := squareComparison_proj f₁ g₁ (𝟭 _)
      rw [he]
      infer_instance
    have h₂ : (squareComparison u₂ v₂ f₂ g₂ a₂).IsEquivalence := by
      have he : squareComparison u₂ v₂ f₂ g₂ a₂ = 𝟭 _ := squareComparison_proj f₂ g₂ (𝟭 _)
      rw [he]
      infer_instance
    exact cube_leftFace_isEquivalence (θ := fib[L,⟨T⟩]) (τ := fib[m,⟨T⟩])
      (k := fib[c,⟨T⟩]) (i := fib[b,⟨T⟩]) a₁ a₂ cell[commFst,⟨T⟩] cell[eρ,⟨T⟩]
      cell[e,⟨T⟩] cell[d,⟨T⟩] (by
        simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        exact hpt ⟨T⟩) h₁ h₂ (hd ⟨T⟩)
  let Q : TwoCartesianSquare (TauCeti.Stack.twoFiberProduct.fst p₁ q₁) m :=
    ⟨(twoFibreProductStack p₁ q₁).isGroupoid, M₁.isGroupoid, M₂.isGroupoid, _, L,
      TauCeti.Stack.twoFiberProduct.fst p₂ q₂, commFst, heq⟩
  refine ⟨TwoCartesianSquareAt.mk Q rfl HEq.rfl HEq.rfl, eρ, ?_⟩
  rw [cartesianSquareCell_eq_comm, TwoCartesianSquareAt.comm_mk_self]
  exact hpt

end HodgeAtoms.Stack
