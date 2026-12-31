module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cube_geometry
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cube
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_lift_aug
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.api

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)
local notation "pr₁[" M ";" p "," q "]" => (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q :
  StackInGroupoids.Hom (twoFibreProductStack p q) M)
local notation "pr₂[" C ";" p "," q "]" => (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q :
  StackInGroupoids.Hom (twoFibreProductStack p q) C)

variable {M₁ M₂ B₁ B₂ C₁ C₂ : StackInGroupoids.{0}}

/-- Both projection squares are Cartesian and the first comparison is induced by
the strict equality of the projected maps. -/
theorem exists_strictCubeMap_squares
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (p₂ : StackInGroupoids.Hom M₂ B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (τ : StackInGroupoids.Hom M₂ M₁) (k : StackInGroupoids.Hom C₂ C₁)
    (i : StackInGroupoids.Hom B₂ B₁)
    (z : Cell(M₂, B₁; τ ≫ p₁, p₂ ≫ i)) (d : Cell(C₂, B₁; k ≫ q₁, q₂ ≫ i))
    (hz : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[τ,T] fib[p₂,T] fib[p₁,T] fib[i,T] cell[z,T]).IsEquivalence)
    (hd : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[k,T] fib[q₂,T] fib[q₁,T] fib[i,T] cell[d,T]).IsEquivalence) :
    let θ : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (twoFibreProductStack p₁ q₁) :=
      twoFiberProductCubeMap p₁ q₁ p₂ q₂ τ k i z d
    ∃ (sq : TwoCartesianSquareAt (Y := (twoFibreProductStack p₂ q₂).toSchPseudofunctor)
        pr₁[M₁; p₁, q₁] τ θ pr₁[M₂; p₂, q₂])
      (eρ : Cell(twoFibreProductStack p₂ q₂, C₁; θ ≫ pr₂[C₁; p₁, q₁], pr₂[C₂; p₂, q₂] ≫ k)),
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (squareComparison fib[θ,T] fib[pr₂[C₂; p₂, q₂],T]
        fib[pr₂[C₁; p₁, q₁],T] fib[k,T] cell[eρ,T]).IsEquivalence) ∧
      (∃ h : θ ≫ pr₁[M₁; p₁, q₁] = pr₁[M₂; p₂, q₂] ≫ τ,
        cartesianSquareCell sq = eqToIso h) ∧
      ∀ T x,
        (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
            (z.hom.as.app T).toNatTrans.app ((pr₁[M₂; p₂, q₂].app T).toFunctor.obj x) ≫
            (i.app T).toFunctor.map
              (((twoFibreProductComm.{0, 1} p₂ q₂).hom.as.app T).toNatTrans.app x) =
          ((twoFibreProductComm.{0, 1} p₁ q₁).hom.as.app T).toNatTrans.app
              ((θ.app T).toFunctor.obj x) ≫
            (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
            (d.hom.as.app T).toNatTrans.app ((pr₂[C₂; p₂, q₂].app T).toFunctor.obj x) := by
  rw [twoFiberProductCubeMap_def p₁ q₁ p₂ q₂ τ k i z d]
  have key_hcell : ∀ (T : Scheme.{0}) (x : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj
        (.mk (op T))),
      ((twoFiberProductCubeCell p₁ q₁ p₂ q₂ τ k i z d).hom.as.app (.mk (op T))).toNatTrans.app x =
        (((z.hom.as.app (.mk (op T))).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.fst p₂ q₂).app (.mk (op T))).toFunctor.obj x) ≫
            (i.app (.mk (op T))).toFunctor.map x.iso.hom) ≫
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
      (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ τ)
      (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ k)
      (twoFiberProductCubeCell p₁ q₁ p₂ q₂ τ k i z d)
  let eρ := TauCeti.Stack.twoFiberProduct.liftCompSnd p₁ q₁
    (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ τ) (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ k)
    (twoFiberProductCubeCell p₁ q₁ p₂ q₂ τ k i z d)
  let commFst := TauCeti.Stack.twoFiberProduct.liftCompFst p₁ q₁
    (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ τ) (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ k)
    (twoFiberProductCubeCell p₁ q₁ p₂ q₂ τ k i z d)
  have hpt :
      ∀ T x,
        (p₁.app T).toFunctor.map (((commFst).hom.as.app T).toNatTrans.app x) ≫
            (z.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.fst p₂ q₂).app T).toFunctor.obj x) ≫
            (i.app T).toFunctor.map (((twoFibreProductComm p₂ q₂).hom.as.app T).toNatTrans.app x) =
          ((twoFibreProductComm p₁ q₁).hom.as.app T).toNatTrans.app ((L.app T).toFunctor.obj x) ≫
            (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
            (d.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.snd p₂ q₂).app T).toFunctor.obj x) := by
    intro T x
    obtain ⟨u⟩ := T
    obtain ⟨T⟩ := u
    show (p₁.app (.mk (op T))).toFunctor.map (((commFst).hom.as.app (.mk (op T))).toNatTrans.app x) ≫
        (z.hom.as.app (.mk (op T))).toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.fst p₂ q₂).app (.mk (op T))).toFunctor.obj x) ≫
        (i.app (.mk (op T))).toFunctor.map (((twoFibreProductComm p₂ q₂).hom.as.app (.mk (op T))).toNatTrans.app x) =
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
          ((twoFiberProductCubeCell p₁ q₁ p₂ q₂ τ k i z d).hom.as.app (.mk (op T))).toNatTrans.app x :=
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
            (𝟙 (((TauCeti.Stack.twoFiberProduct.lift p₁ q₁ (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ τ)
                  (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ k)
                  (twoFiberProductCubeCell p₁ q₁ p₂ q₂ τ k i z d) ≫
                TauCeti.Stack.twoFiberProduct.snd p₁ q₁).app { as := op T }).toFunctor.obj x))) =
          𝟙 (((q₁.app { as := op T }).toFunctor.obj
            (((TauCeti.Stack.twoFiberProduct.lift p₁ q₁ (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ τ)
                  (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ k)
                  (twoFiberProductCubeCell p₁ q₁ p₂ q₂ τ k i z d) ≫
                TauCeti.Stack.twoFiberProduct.snd p₁ q₁).app { as := op T }).toFunctor.obj x))) from
        CategoryTheory.Functor.map_id _ _,
        show 𝟙 (((q₁.app { as := op T }).toFunctor.obj
            (((TauCeti.Stack.twoFiberProduct.lift p₁ q₁ (TauCeti.Stack.twoFiberProduct.fst p₂ q₂ ≫ τ)
                  (TauCeti.Stack.twoFiberProduct.snd p₂ q₂ ≫ k)
                  (twoFiberProductCubeCell p₁ q₁ p₂ q₂ τ k i z d) ≫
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

  have heq₂ (T : Scheme.{0}ᵒᵖ) :=
    letI := M₁.isGroupoid T.unop
    letI := M₂.isGroupoid T.unop
    letI := C₁.isGroupoid T.unop
    letI := C₂.isGroupoid T.unop
    letI := B₁.isGroupoid T.unop
    letI := B₂.isGroupoid T.unop
    categoricalPullback_cube (p₁.app ⟨T⟩).toFunctor (q₁.app ⟨T⟩).toFunctor
      (p₂.app ⟨T⟩).toFunctor (q₂.app ⟨T⟩).toFunctor
      (τ.app ⟨T⟩).toFunctor (k.app ⟨T⟩).toFunctor (i.app ⟨T⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp z ⟨T⟩))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d ⟨T⟩))
      (L.app ⟨T⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp commFst ⟨T⟩))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eρ ⟨T⟩))
      (by
        simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        exact hpt ⟨T⟩)
      (hz ⟨T⟩) (hd ⟨T⟩)
  obtain ⟨sq, hs⟩ := exists_squareAt_of_squareComparison
    (M₁ := twoFibreProductStack p₁ q₁) (M₂ := twoFibreProductStack p₂ q₂)
    (B₁ := M₁) (B₂ := M₂) pr₁[M₁; p₁, q₁] pr₁[M₂; p₂, q₂]
    L τ commFst (fun T => (heq₂ T.as).1)
  refine ⟨sq, eρ, fun T => (heq₂ T.as).2, ?_, ?_⟩
  · refine ⟨lift_fst_eq p₁ q₁ (pr₁[M₂; p₂, q₂] ≫ τ) (pr₂[C₂; p₂, q₂] ≫ k)
      (twoFiberProductCubeCell p₁ q₁ p₂ q₂ τ k i z d), ?_⟩
    rw [hs]
    apply Iso.ext
    ext T x
    rw [eqToIso.hom, Pseudofunctor.StrongTrans.eqToHom_as_app]
    rfl
  · rw [hs]
    exact hpt

end HodgeAtoms.Stack
