module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import all HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_geometry.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv.api
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {K : Type} [Field K]

/-- The underlying stack of `Y × A¹` is the 2-fibre product of the structure morphisms. -/
theorem arrowHomotopyProdA1_X_eq (Y : StackOver (Spec (CommRingCat.of K))) :
    (arrowHomotopyProdA1 (K := K) Y).X =
      twoFibreProductStack (toBaseHomL Y).left
        (toBaseHomL (arrowHomotopyA1Stack (K := K))).left := by
  rfl

/-- The underlying stack of `Y × A¹`, with structure morphisms written as `toBase`. -/
theorem arrowHomotopyProdA1_X_eq' (Y : StackOver (Spec (CommRingCat.of K))) :
    (arrowHomotopyProdA1 (K := K) Y).X =
      twoFibreProductStack Y.toBase (arrowHomotopyA1Stack (K := K)).toBase := by
  rw [arrowHomotopyProdA1_X_eq, toBaseHomL_left, toBaseHomL_left] <;> rfl

/-- The first projection `Y × A¹ → Y` is heterogeneously equal to the first projection of the
2-fibre product of the structure morphisms. -/
theorem arrowHomotopyProdFst_left_heq (Y : StackOver (Spec (CommRingCat.of K))) :
    HEq (arrowHomotopyProdFst (K := K) Y).left
      (TauCeti.Stack.twoFiberProduct.fst Y.toBase
        (arrowHomotopyA1Stack (K := K)).toBase) := by
  have e1 : (arrowHomotopyProdFst (K := K) Y).left =
      TauCeti.Stack.twoFiberProduct.fst (toBaseHomL Y).left
        (toBaseHomL (arrowHomotopyA1Stack (K := K))).left := rfl
  have e2 : HEq (TauCeti.Stack.twoFiberProduct.fst (toBaseHomL Y).left
        (toBaseHomL (arrowHomotopyA1Stack (K := K))).left)
      (TauCeti.Stack.twoFiberProduct.fst Y.toBase
        (arrowHomotopyA1Stack (K := K)).toBase) :=
    (toBaseHomL_left Y).symm ▸
      (toBaseHomL_left (arrowHomotopyA1Stack (K := K))).symm ▸ HEq.rfl
  exact e1 ▸ e2

/-- The product map `p × A¹` followed by the projection to `B` is the projection to `X` followed by `p`,
and it lies over `A¹`, up to invertible 2-cells. -/
theorem arrowHomotopyProdMap_cells {X B : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X B) :
    Nonempty (((arrowHomotopyProdMap (K := K) p).left ≫ (arrowHomotopyProdFst (K := K) B).left :
        (arrowHomotopyProdA1 (K := K) X).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      (arrowHomotopyProdFst (K := K) X).left ≫ p.left) ∧
    Nonempty (((arrowHomotopyProdMap (K := K) p).left ≫ (arrowHomotopyProdSnd (K := K) B).left :
        (arrowHomotopyProdA1 (K := K) X).X.toSchPseudofunctor ⟶ _) ≅
      (arrowHomotopyProdSnd (K := K) X).left) := by
  unfold arrowHomotopyProdMap
  exact ⟨⟨(StackOver.twoFibreProductLiftWithCells _ _ _ _ _).2.1⟩,
    ⟨(StackOver.twoFibreProductLiftWithCells _ _ _ _ _).2.2⟩⟩

/-- The square of the two projections of `Y × A¹` over `Spec K` is 2-cartesian. -/
theorem arrowHomotopyProd_isTwoCartesian (Y : StackOver (Spec (CommRingCat.of K))) :
    IsTwoCartesian (arrowHomotopyProdFst (K := K) Y).left (arrowHomotopyProdSnd (K := K) Y).left
      Y.toBase (arrowHomotopyA1Stack (K := K)).toBase := by
  have h : IsTwoCartesian (arrowHomotopyProdFst (K := K) Y).left
      (arrowHomotopyProdSnd (K := K) Y).left (toBaseHomL Y).left
      (toBaseHomL (arrowHomotopyA1Stack (K := K))).left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian _ _
  rw [toBaseHomL_left, toBaseHomL_left] at h
  exact h

/-- The lift to `Y × A¹` of a cone over `Spec K` from `W`, whose first leg is a given map
`f : W ⟶ Y` over `K` and whose second leg is a given map `g : W ⟶ A¹` over `K`, together with
its two projection cells. -/
theorem exists_arrowHomotopyProdA1_lift_cells {W Y : StackOver (Spec (CommRingCat.of K))}
    (f : StackOver.Hom W Y) (g : StackOver.Hom W (arrowHomotopyA1Stack (K := K)))
    (θ : @Iso (W.X.toSchPseudofunctor ⟶ (baseStackL (Spec (CommRingCat.of K))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (Pseudofunctor.StrongTrans.vcomp f.left (toBaseHomL Y).left)
      (Pseudofunctor.StrongTrans.vcomp g.left (toBaseHomL (arrowHomotopyA1Stack (K := K))).left)) :
    ∃ H : StackOver.Hom W (arrowHomotopyProdA1 (K := K) Y),
      Nonempty ((H.left ≫ (arrowHomotopyProdSnd (K := K) Y).left :
          W.X.toSchPseudofunctor ⟶ _) ≅ g.left) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (Pseudofunctor.StrongTrans.vcomp H.left (arrowHomotopyProdFst (K := K) Y).left) f.left) := by
  exact ⟨(StackOver.twoFibreProductLiftWithCells (toBaseHomL Y)
      (toBaseHomL (arrowHomotopyA1Stack (K := K))) f g θ).1,
    ⟨(StackOver.twoFibreProductLiftWithCells _ _ _ _ _).2.2⟩,
    ⟨(StackOver.twoFibreProductLiftWithCells _ _ _ _ _).2.1⟩⟩

/-- Swapping the factors gives a fibrewise equivalence from `A¹ × Y` to `Y × A¹` over `K`
exchanging the second projection of `A¹ × Y` with the first projection of `Y × A¹`. -/
theorem exists_prodA1_swap_affine (Y : StackOver (Spec (CommRingCat.of K))) :
    ∃ e : StackOver.Hom
        (StackOver.twoFibreProduct (toBaseHomL (affineSpaceStack K 1)) (toBaseHomL Y))
        (arrowHomotopyProdA1 (K := K) Y),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (arrowHomotopyProdFst (K := K) Y).left)
        (StackOver.twoFibreProductSnd (toBaseHomL (affineSpaceStack K 1))
          (toBaseHomL Y)).left) := by
  have hA1 : arrowHomotopyA1Stack (K := K) = affineSpaceStack K 1 := by
    rw [arrowHomotopyA1Stack_eq, affineSpaceStack_eq, MvPolynomial.algebraMap_eq]
  have key : ∀ (Z : StackOver (Spec (CommRingCat.of K)))
      (hZ : Z = arrowHomotopyA1Stack (K := K))
      (e : StackOver.Hom (StackOver.twoFibreProduct (toBaseHomL Z) (toBaseHomL Y))
        (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL Z))),
      e.left.IsFiberwiseEquiv →
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (StackOver.twoFibreProductFst (toBaseHomL Y) (toBaseHomL Z)).left)
        (StackOver.twoFibreProductSnd (toBaseHomL Z) (toBaseHomL Y)).left) →
      ∃ e' : StackOver.Hom (StackOver.twoFibreProduct (toBaseHomL Z) (toBaseHomL Y))
          (arrowHomotopyProdA1 (K := K) Y),
        e'.left.IsFiberwiseEquiv ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (e'.left.vcomp (arrowHomotopyProdFst (K := K) Y).left)
          (StackOver.twoFibreProductSnd (toBaseHomL Z) (toBaseHomL Y)).left) := by
    intro Z hZ e hev i1
    subst hZ
    exact ⟨e, hev, i1⟩
  obtain ⟨eS, heSiv, ⟨i1⟩, -⟩ := exists_twoFibreProduct_swap (affineSpaceStack K 1) Y
  exact key (affineSpaceStack K 1) hA1.symm eS heSiv ⟨i1⟩

end HodgeAtoms.Stack
