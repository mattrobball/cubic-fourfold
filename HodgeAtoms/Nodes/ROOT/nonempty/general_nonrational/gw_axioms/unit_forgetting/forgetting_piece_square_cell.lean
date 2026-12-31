module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_flat_compatibility
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import HodgeAtoms.Nodes.Concepts.relative_obstruction_flat_compatibility.api
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.two_cartesian_square_paste_exact
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section

attribute [local instance] CategoryTheory.uliftCategory

/-- Swapping a `TwoCartesianSquare` preserves its exact underlying data and inverts its 2-cell. -/
theorem twoCartesianSquare_swap_exact
    {B C D : StackInGroupoids.{u}}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (sq : TwoCartesianSquare right bottom) :
    ∃ sq' : TwoCartesianSquare bottom right,
      sq'.apex = sq.apex ∧ HEq sq'.fst sq.snd ∧ HEq sq'.snd sq.fst ∧ HEq sq'.comm sq.comm.symm := by
  refine ⟨{
      isGroupoidValued_source := sq.isGroupoidValued_base
      isGroupoidValued_target := sq.isGroupoidValued_target
      isGroupoidValued_base := sq.isGroupoidValued_source
      apex := sq.apex
      fst := sq.snd
      snd := sq.fst
      comm := sq.comm.symm
      isEquivalence := ?_ }, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  intro b
  have : (CategoricalPullback.swap ((right.app ⟨b⟩).toFunctor)
      ((bottom.app ⟨b⟩).toFunctor)).IsEquivalence :=
    CategoricalPullback.isEquivalence_swap _ _
  let Rb := (right.app ⟨b⟩).toFunctor
  let Bb := (bottom.app ⟨b⟩).toFunctor
  let Ab := sq.apex.obj ⟨b⟩
  let rightFun :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback Rb Bb Ab).obj
      { fst := (sq.fst.app ⟨b⟩).toFunctor
        snd := (sq.snd.app ⟨b⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq.comm ⟨b⟩) }
  let leftFun :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback Bb Rb Ab).obj
      { fst := (sq.snd.app ⟨b⟩).toFunctor
        snd := (sq.fst.app ⟨b⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq.comm.symm ⟨b⟩) }
  have : rightFun.IsEquivalence := sq.isEquivalence b
  let swapFun : ↑Ab ⥤ CategoricalPullback Bb Rb := {
    obj x := ⟨(rightFun.obj x).snd, (rightFun.obj x).fst, (rightFun.obj x).iso.symm⟩
    map f := ⟨(rightFun.map f).snd, (rightFun.map f).fst, (rightFun.map f).w'⟩
    map_id x := by
      apply CategoricalPullback.hom_ext <;> simp [rightFun.map_id]
    map_comp {x y z} f g := by
      apply CategoricalPullback.hom_ext <;> simp [rightFun.map_comp]
  }
  have hfun : rightFun ⋙ CategoricalPullback.swap Rb Bb = swapFun :=
    Functor.hext
      (fun x => CategoricalPullback.swap_obj Rb Bb (rightFun.obj x))
      (fun _ _ f => by
        rw [Functor.comp_map]
        exact CategoricalPullback.swap_map_heq Rb Bb (rightFun.map f))
  have hLeft : leftFun ≅ swapFun :=
    NatIso.ofComponents
      (fun x =>
        CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          show Bb.map (Iso.refl _).hom ≫
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq.comm ⟨b⟩)).inv.app x =
            (Cat.Hom.toNatIso
                (Pseudofunctor.StrongTrans.isoApp sq.comm.symm ⟨b⟩)).hom.app x ≫
              Rb.map (Iso.refl _).hom
          rw [Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom]
          simp [Pseudofunctor.StrongTrans.isoApp_hom,
            Pseudofunctor.StrongTrans.isoApp_inv, Iso.symm_hom, Iso.refl_hom]
          exact (Category.id_comp _).trans (Category.comp_id _).symm))
      (by
        intro x y f
        apply CategoricalPullback.hom_ext
        · rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
          dsimp only [CategoricalPullback.mkIso, swapFun]
          rw [Iso.refl_hom, Iso.refl_hom]
          erw [Category.comp_id, Category.id_comp]
          erw [CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_fst,
            CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_snd]
        · rw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd]
          dsimp only [CategoricalPullback.mkIso, swapFun]
          rw [Iso.refl_hom, Iso.refl_hom]
          erw [Category.comp_id, Category.id_comp]
          erw [CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_snd,
            CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_fst])
  exact Functor.isEquivalence_of_iso (hLeft ≪≫ eqToIso hfun.symm).symm

end

/-- Over a piece `j : P → M`, the pulled-back 2-Cartesian square over `(j ≫ p, π)` with apex
`P ×_M M'` and projections `(twoFibreProductFst j g, twoFibreProductSnd j g ≫ d)` has the exact
pasted 2-cell `pieceSquareCell` as its commutativity cell. -/
@[blueprint "forgetting_piece_square_cell"]
theorem forgettingPieceSquareCell {K : Type u} [Field K]
    {M M' P : StackOver (Spec (CommRingCat.of K))}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom M.X B) (π : StackInGroupoids.Hom C B)
    (g : StackOver.Hom M' M) (d : StackInGroupoids.Hom M'.X C)
    (e : (g.left ≫ p : M'.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ d ≫ π)
    (square : TwoCartesianSquare p π)
    (hapex : square.apex = M'.X.toSchPseudofunctor)
    (hfst : HEq square.fst g.left) (hsnd : HEq square.snd d) (hcomm : HEq square.comm e)
    (j : StackOver.Hom P M) :
    ∃ s : TwoCartesianSquare (j.left ≫ p) π,
      s.apex = (StackOver.twoFibreProduct j g).X.toSchPseudofunctor ∧
      HEq s.fst (StackOver.twoFibreProductFst j g).left ∧
      HEq s.snd ((StackOver.twoFibreProductSnd j g).left ≫ d) ∧
      HEq s.comm (pieceSquareCell p d g.left j.left
        (StackOver.twoFibreProductSnd j g).left
        (StackOver.twoFibreProductFst j g).left π e
        (twoFibreProductComm.{u, u + 1} j.left g.left)) := by
  let u := (StackOver.twoFibreProductFst j g).left
  let j' := (StackOver.twoFibreProductSnd j g).left
  let δ := twoFibreProductComm.{u, u + 1} j.left g.left
  obtain ⟨sqSwap, hsqA, hsqF, hsqS, hsqC⟩ := twoCartesianSquare_swap_exact square
  obtain ⟨prodSwap, hpA, hpF, hpS, hpC⟩ :=
    twoCartesianSquare_swap_exact (stackTwoFibreProductCartesianSquare j.left g.left)
  have hsqC' : HEq sqSwap.comm e.symm := by
    refine hsqC.trans ?_
    rcases square with ⟨_, _, _, A₀, f₀, s₀, c₀, _⟩
    dsimp only at hapex hfst hsnd hcomm ⊢
    subst hapex
    cases eq_of_heq hfst
    cases eq_of_heq hsnd
    cases eq_of_heq hcomm
    exact HEq.rfl
  obtain ⟨pasted, hPA, hPF, hPS, hPC⟩ :=
    twoCartesianSquare_paste_exact
      (A := M'.X) (A' := (StackOver.twoFibreProduct j g).X)
      (B := C) (C := M.X) (C' := P.X) (D := B)
      (top := d) (left := g.left) (right := π) (bottom := p)
      (mA := j') (left' := u) (mC := j.left)
      sqSwap (hsqA.trans hapex) (hsqF.trans hsnd) (hsqS.trans hfst)
      prodSwap hpA hpF hpS
      e.symm hsqC' δ.symm hpC
  obtain ⟨s, hsA, hsF, hsS, hsC⟩ := twoCartesianSquare_swap_exact pasted
  refine ⟨s, hsA.trans hPA, hsF.trans hPS, hsS.trans hPF, ?_⟩
  have hcell :
      (Pseudofunctor.StrongTrans.associator j' d π ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j' e.symm ≪≫
        (Pseudofunctor.StrongTrans.associator j' g.left p).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) δ.symm p ≪≫
        Pseudofunctor.StrongTrans.associator u j.left p).symm =
      pieceSquareCell p d g.left j.left j' u π e δ := by
    refine Eq.trans ?_ (pieceSquareCell_eq p d g.left j.left j' u π e δ).symm
    apply Iso.ext
    dsimp only [Iso.symm, Iso.trans, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso]
    erw [Category.assoc, Category.assoc, Category.assoc]
    rfl
  refine hsC.trans ?_
  rcases pasted with ⟨_, _, _, Aₚ, fₚ, sₚ, cₚ, _⟩
  dsimp only at hPA hPF hPS hPC ⊢
  subst hPA
  cases eq_of_heq hPF
  cases eq_of_heq hPS
  cases eq_of_heq hPC
  exact heq_of_eq hcell

end HodgeAtoms.Stack
