module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.api
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api

public section

open CategoryTheory Limits Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

set_option backward.isDefEq.respectTransparency false

/-- On every test scheme the 2-fibre product of two stacks is the 2-fibre product of
categories. -/
theorem twoFibreProduct_squareComparison_isEquivalence {M B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B) (Z : Scheme.{0}) :
    (squareComparison fib[TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q,⟨op Z⟩]
      fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q,⟨op Z⟩] fib[p,⟨op Z⟩] fib[q,⟨op Z⟩]
      cell[twoFibreProductComm.{0, 1} p q,⟨op Z⟩]).IsEquivalence := by
  have H := (stackTwoFibreProductCartesianCell p q).2.2.2.2.2 (op Z)
  exact (congrArg Functor.IsEquivalence H).mpr
    (CategoryTheory.Equivalence.isEquivalence_functor
      (CategoryTheory.Equivalence.refl (C := Limits.CategoricalPullback
        fib[p,⟨op Z⟩] fib[q,⟨op Z⟩])))

/-- Let `M₂ ⟶ B₂` and `C₂ ⟶ B₂` be the base changes of `M₁ ⟶ B₁` and `C₁ ⟶ B₁` along
`i : B₂ ⟶ B₁`. Then the 2-fibre product `U₂` of `M₂` and `C₂` maps to the 2-fibre product `U₁` of
`M₁` and `C₁`, it is the 2-fibre product of `U₁` with `M₂` over `M₁` and with `C₂` over `C₁`, and
the cube of these stacks commutes. -/
theorem exists_twoFibreProduct_baseChange {M₁ M₂ C₁ C₂ B₁ B₂ : StackInGroupoids.{0}}
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (p₂ : StackInGroupoids.Hom M₂ B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (τ : StackInGroupoids.Hom M₂ M₁) (k : StackInGroupoids.Hom C₂ C₁)
    (i : StackInGroupoids.Hom B₂ B₁)
    (c : Cell(M₂, B₁; τ ≫ p₁, p₂ ≫ i)) (d : Cell(C₂, B₁; k ≫ q₁, q₂ ≫ i))
    (hc : ∀ Z : Scheme.{0}, (squareComparison fib[τ,⟨op Z⟩] fib[p₂,⟨op Z⟩] fib[p₁,⟨op Z⟩]
      fib[i,⟨op Z⟩] cell[c,⟨op Z⟩]).IsEquivalence)
    (hd : ∀ Z : Scheme.{0}, (squareComparison fib[k,⟨op Z⟩] fib[q₂,⟨op Z⟩] fib[q₁,⟨op Z⟩]
      fib[i,⟨op Z⟩] cell[d,⟨op Z⟩]).IsEquivalence) :
    ∃ (θ : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (twoFibreProductStack p₁ q₁))
      (sq : TwoCartesianSquareAt (Y := (twoFibreProductStack p₂ q₂).toSchPseudofunctor)
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₁ q₁) τ θ
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₂ q₂))
      (eρ : Cell(twoFibreProductStack p₂ q₂, C₁;
        θ ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₁ q₁,
        TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₂ q₂ ≫ k)),
      (∀ Z : Scheme.{0}, (squareComparison fib[θ,⟨op Z⟩]
        fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₂ q₂,⟨op Z⟩]
        fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₁ q₁,⟨op Z⟩] fib[k,⟨op Z⟩]
        cell[eρ,⟨op Z⟩]).IsEquivalence) ∧
      ∀ T x,
        (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
            (c.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₂ q₂).app T).toFunctor.obj x) ≫
            (i.app T).toFunctor.map
              (((twoFibreProductComm.{0, 1} p₂ q₂).hom.as.app T).toNatTrans.app x) =
          ((twoFibreProductComm.{0, 1} p₁ q₁).hom.as.app T).toNatTrans.app
              ((θ.app T).toFunctor.obj x) ≫
            (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
            (d.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₂ q₂).app T).toFunctor.obj x) := by
  let f₂ := TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₂ q₂
  let s₂ := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₂ q₂
  let E := twoFiberProductCubeCell p₁ q₁ p₂ q₂ τ k i c d
  let θ : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (twoFibreProductStack p₁ q₁) :=
    TauCeti.Stack.twoFiberProduct.lift p₁ q₁ (f₂ ≫ τ) (s₂ ≫ k) E
  let α := TauCeti.Stack.twoFiberProduct.liftCompFst p₁ q₁ (f₂ ≫ τ) (s₂ ≫ k) E
  let β := TauCeti.Stack.twoFiberProduct.liftCompSnd p₁ q₁ (f₂ ≫ τ) (s₂ ≫ k) E
  have hE : ∀ T x, (E.hom.as.app T).toNatTrans.app x =
      (c.hom.as.app T).toNatTrans.app ((f₂.app T).toFunctor.obj x) ≫
        (i.app T).toFunctor.map
          (((twoFibreProductComm.{0, 1} p₂ q₂).hom.as.app T).toNatTrans.app x) ≫
        (d.inv.as.app T).toNatTrans.app ((s₂.app T).toFunctor.obj x) := by
    intro T x
    have h0 : ((twoFibreProductComm.{0, 1} p₂ q₂).hom.as.app T).toNatTrans.app x = x.iso.hom :=
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app p₂ q₂ T x
    rw [h0]
    dsimp only [E]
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
    simp [f₂, s₂]
  have point : ∀ T x,
      (p₁.app T).toFunctor.map ((α.hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((f₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map
            (((twoFibreProductComm.{0, 1} p₂ q₂).hom.as.app T).toNatTrans.app x) =
        ((twoFibreProductComm.{0, 1} p₁ q₁).hom.as.app T).toNatTrans.app
            ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((β.hom.as.app T).toNatTrans.app x) ≫
          (d.hom.as.app T).toNatTrans.app ((s₂.app T).toFunctor.obj x) := by
    intro T x
    have h1 : ((twoFibreProductComm.{0, 1} p₁ q₁).hom.as.app T).toNatTrans.app
        ((θ.app T).toFunctor.obj x) = (E.hom.as.app T).toNatTrans.app x :=
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app p₁ q₁ T
        ((θ.app T).toFunctor.obj x)
    have h2 : (p₁.app T).toFunctor.map ((α.hom.as.app T).toNatTrans.app x) = 𝟙 _ :=
      CategoryTheory.Functor.map_id (p₁.app T).toFunctor _
    have h3 : (q₁.app T).toFunctor.map ((β.hom.as.app T).toNatTrans.app x) = 𝟙 _ :=
      CategoryTheory.Functor.map_id (q₁.app T).toFunctor _
    have h4 : (d.inv.as.app T).toNatTrans.app ((s₂.app T).toFunctor.obj x) ≫
        (d.hom.as.app T).toNatTrans.app ((s₂.app T).toFunctor.obj x) = 𝟙 _ :=
      congrArg (fun m => (m.as.app T).toNatTrans.app ((s₂.app T).toFunctor.obj x)) d.inv_hom_id
    rw [h1, h2, h3, hE T x]
    refine (Category.id_comp _).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.id_comp _).symm)
    simp only [Category.assoc]
    exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) h4).trans (Category.comp_id _))).symm
  have left (Z : Scheme.{0}) : (squareComparison fib[θ,⟨op Z⟩] fib[f₂,⟨op Z⟩]
      fib[TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₁ q₁,⟨op Z⟩] fib[τ,⟨op Z⟩]
      cell[α,⟨op Z⟩]).IsEquivalence := by
    refine cube_leftFace_isEquivalence cell[twoFibreProductComm.{0, 1} p₁ q₁,⟨op Z⟩]
      cell[twoFibreProductComm.{0, 1} p₂ q₂,⟨op Z⟩] cell[α,⟨op Z⟩] cell[β,⟨op Z⟩] cell[c,⟨op Z⟩]
      cell[d,⟨op Z⟩] (fun x => ?_) (twoFibreProduct_squareComparison_isEquivalence p₁ q₁ Z)
      (twoFibreProduct_squareComparison_isEquivalence p₂ q₂ Z) (hd Z)
    simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    exact point ⟨op Z⟩ x
  have right (Z : Scheme.{0}) : (squareComparison fib[θ,⟨op Z⟩] fib[s₂,⟨op Z⟩]
      fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₁ q₁,⟨op Z⟩] fib[k,⟨op Z⟩]
      cell[β,⟨op Z⟩]).IsEquivalence := by
    refine cube_leftFace_isEquivalence cell[twoFibreProductComm.{0, 1} p₁ q₁,⟨op Z⟩].symm
      cell[twoFibreProductComm.{0, 1} p₂ q₂,⟨op Z⟩].symm cell[β,⟨op Z⟩] cell[α,⟨op Z⟩]
      cell[d,⟨op Z⟩] cell[c,⟨op Z⟩] (fun x => ?_)
      (squareComparison_symm_isEquivalence _ _ _ _ _
        (twoFibreProduct_squareComparison_isEquivalence p₁ q₁ Z))
      (squareComparison_symm_isEquivalence _ _ _ _ _
        (twoFibreProduct_squareComparison_isEquivalence p₂ q₂ Z)) (hc Z)
    have h := point ⟨op Z⟩ x
    let ε₁ := cell[twoFibreProductComm.{0, 1} p₁ q₁,⟨op Z⟩].app (fib[θ,⟨op Z⟩].obj x)
    let ε₂ := fib[i,⟨op Z⟩].mapIso (cell[twoFibreProductComm.{0, 1} p₂ q₂,⟨op Z⟩].app x)
    have h' : fib[p₁,⟨op Z⟩].map (cell[α,⟨op Z⟩].hom.app x) ≫
        cell[c,⟨op Z⟩].hom.app (fib[f₂,⟨op Z⟩].obj x) ≫ ε₂.hom =
        ε₁.hom ≫ fib[q₁,⟨op Z⟩].map (cell[β,⟨op Z⟩].hom.app x) ≫
          cell[d,⟨op Z⟩].hom.app (fib[s₂,⟨op Z⟩].obj x) := by
      simp only [ε₁, ε₂, Iso.app_hom, Functor.mapIso_hom, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom]
      exact h
    have h'' : fib[q₁,⟨op Z⟩].map (cell[β,⟨op Z⟩].hom.app x) ≫
        cell[d,⟨op Z⟩].hom.app (fib[s₂,⟨op Z⟩].obj x) ≫ ε₂.inv =
        ε₁.inv ≫ fib[p₁,⟨op Z⟩].map (cell[α,⟨op Z⟩].hom.app x) ≫
          cell[c,⟨op Z⟩].hom.app (fib[f₂,⟨op Z⟩].obj x) := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq]
      simpa only [Category.assoc] using h'.symm
    exact h''
  let Q : TwoCartesianSquare (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₁ q₁) τ := {
    isGroupoidValued_source := (twoFibreProductStack p₁ q₁).isGroupoid
    isGroupoidValued_target := M₁.isGroupoid
    isGroupoidValued_base := M₂.isGroupoid
    apex := (twoFibreProductStack p₂ q₂).toSchPseudofunctor
    fst := θ
    snd := f₂
    comm := α
    isEquivalence := fun b => left b.unop }
  have hQ : cartesianSquareCell (TwoCartesianSquareAt.mk Q rfl HEq.rfl HEq.rfl) = α := by
    rw [cartesianSquareCell_eq_comm, TwoCartesianSquareAt.comm_mk_self]
  refine ⟨θ, TwoCartesianSquareAt.mk Q rfl HEq.rfl HEq.rfl, β, right, fun T x => ?_⟩
  rw [hQ]
  exact point T x

end HodgeAtoms.Stack
