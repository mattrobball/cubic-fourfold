module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.indexed_relative_two_fibre_product_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.indexed_relative_two_fibre_product_data.api
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.stack_identity_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.product_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack

/-!
# The projections of a finite relative product over an algebraic stack are smooth

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…etale_product_embedding_refinement.iterated_product_smooth_projections` (stated there over
`Spec ℂ` at universe 0, with `S` also smooth and locally of finite type over `ℂ` and the `P i`
locally of finite type over `ℂ`; the claim uses none of these, so they are dropped: it is
stable-under-base-change of smooth representable maps).
-/

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Recursion underlying `iteratedProductSmoothProjections`: with the canonical enumeration, the
indexed relative 2-fibre product is an fppf stack, its map to `S` is representable by algebraic
spaces with smooth projections, and so is every projection. The `StackInGroupoids` wrapper of the
previous product, which the second-projection lemma reads its fibres off, is rebuilt at each step
from the induction hypothesis. -/
private theorem iteratedProductSmoothProjections_rec (S : StackInGroupoids.{u}) :
    ∀ (m : ℕ) (Q : Fin (m + 1) → Scheme.{u})
      (q : ∀ j, StackInGroupoids.Hom (schemeStack (Q j)) S),
      (∀ j, IsRepresentableWith (HoldsViaSome @Smooth) (q j)) →
      Pseudofunctor.IsStack
        (indexedRelativeTwoFibreProductData m (Equiv.refl (Fin (m + 1))) S.toSchPseudofunctor
          Q q).1 Scheme.fppfTopology ∧
      IsRepresentableWith (HoldsViaSome @Smooth)
        (indexedRelativeTwoFibreProductData m (Equiv.refl (Fin (m + 1))) S.toSchPseudofunctor
          Q q).2.1 ∧
      (∀ j : Fin (m + 1), IsRepresentableWith (HoldsViaSome @Smooth)
        ((indexedRelativeTwoFibreProductData m (Equiv.refl (Fin (m + 1))) S.toSchPseudofunctor
          Q q).2.2 j).1) := by
  intro m
  induction m with
  | zero =>
    intro Q q hq
    refine ⟨(schemeStack (Q 0)).isStack, hq 0, ?_⟩
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    exact stackIdentity_isRepresentableWithSmooth (schemeStack (Q 0))
  | succ m ih =>
    intro Q q hq
    obtain ⟨ihStack, ihMap, ihProj⟩ := ih (fun j => Q j.castSucc) (fun j => q j.castSucc)
      (fun j => hq j.castSucc)
    let data' := indexedRelativeTwoFibreProductData m (Equiv.refl (Fin (m + 1)))
      S.toSchPseudofunctor (fun j => Q j.castSucc) (fun j => q j.castSucc)
    let gLast := q (Fin.last (m + 1))
    have hgLast : IsRepresentableWith (HoldsViaSome @Smooth) gLast := hq _
    have hFst : IsRepresentableWith (HoldsViaSome @Smooth)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} data'.2.1 gLast) :=
      twoFibreProductFst_isRepresentableWith_of_groupoidValued (f := data'.2.1) (a := gLast)
        ihMap.1 hgLast
    have hSnd : IsRepresentableWith (HoldsViaSome @Smooth)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} data'.2.1 gLast) :=
      twoFibreProductSnd_isRepresentableWith (X := ⟨data'.1, ihMap.1, ihStack⟩) (S := S)
        (H := schemeStack (Q (Fin.last (m + 1)))) data'.2.1 gLast ihMap
    have hStack : Pseudofunctor.IsStack (TauCeti.Stack.twoFiberProduct.{u + 1, u} data'.2.1 gLast) Scheme.fppfTopology :=
      twoFibreProduct_isStack.{u, u + 1} Scheme.fppfTopology data'.2.1 gLast
    have hMap : IsRepresentableWith (HoldsViaSome @Smooth)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} data'.2.1 gLast ≫ data'.2.1) :=
      compositionRepresentableSmooth _ _ hFst ihMap
    refine ⟨hStack, hMap, ?_⟩
    have hSec : (indexedRelativeTwoFibreProductData (m + 1) (Equiv.refl (Fin (m + 1 + 1)))
        S.toSchPseudofunctor Q q).2.2 = Fin.lastCases
        (motive := fun j => Σ π : (indexedRelativeTwoFibreProductData (m + 1)
            (Equiv.refl (Fin (m + 1 + 1))) S.toSchPseudofunctor Q q).1 ⟶
          (schemeStack (Q j)).toSchPseudofunctor,
          π ≫ q j ≅ (indexedRelativeTwoFibreProductData (m + 1) (Equiv.refl (Fin (m + 1 + 1)))
            S.toSchPseudofunctor Q q).2.1)
        ⟨TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} data'.2.1 gLast,
          (twoFibreProductComm.{u, u + 1} data'.2.1 gLast).symm⟩
        (fun k => ⟨TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} data'.2.1 gLast ≫ (data'.2.2 k).1,
          (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} data'.2.1 gLast) (data'.2.2 k).1 (q k.castSucc)) ≪≫
            whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} data'.2.1 gLast) (data'.2.2 k).2⟩) := rfl
    rw [hSec]
    refine Fin.lastCases ?_ (fun k => ?_)
    · rw [Fin.lastCases_last]
      exact hSnd
    · rw [Fin.lastCases_castSucc]
      exact compositionRepresentableSmooth _ _ hFst (ihProj k)

/-- For an algebraic stack `S` and finitely many (nonempty, enumerated by `eI`) schemes `P i` with
morphisms `h_{P i} ⟶ S` representable by algebraic spaces with smooth projections, each
projection of the canonical indexed relative 2-fibre product to its factor `h_{P i}` is again
representable by algebraic spaces with smooth projections. -/
@[blueprint "def.stack_layer.users.normal_cone.iterated_product_smooth_projections"]
theorem iteratedProductSmoothProjections
    {I : Type*} (n : ℕ) (eI : Fin (n + 1) ≃ I)
    (S : StackInGroupoids.{u}) (hS : IsAlgebraicStack S)
    (P : I → Scheme.{u}) (f : ∀ i, StackInGroupoids.Hom (schemeStack (P i)) S)
    (hSmoothRepresentable : ∀ i, IsRepresentableWith (HoldsViaSome @Smooth) (f i)) :
    ∀ i, IsRepresentableWith (HoldsViaSome @Smooth)
      ((indexedRelativeTwoFibreProductData n eI S.toSchPseudofunctor P f).2.2 i).1 := by
  obtain ⟨_, _, hProj⟩ := iteratedProductSmoothProjections_rec S n
    (fun j => P (eI j)) (fun j => f (eI j)) (fun j => hSmoothRepresentable (eI j))
  exact indexedRelativeTwoFibreProductData_proj_reindex n eI S.toSchPseudofunctor P f
    hProj

end HodgeAtoms.Stack
