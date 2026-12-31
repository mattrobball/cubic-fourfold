module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- A fibrewise equivalence of stacks over `S` has a two-sided inverse over `S`. -/
theorem StackOver.exists_inverse_of_isFiberwiseEquiv {S : Scheme.{u}} {X Y : StackOver S}
    (e : StackOver.Hom X Y) (he : e.left.IsFiberwiseEquiv) :
    ∃ e' : StackOver.Hom Y X, e'.left.IsFiberwiseEquiv ∧
      Nonempty ((show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from e'.left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from e.left) ≅ 𝟙 _) ∧
      Nonempty ((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from e.left) ≫
        (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from e'.left) ≅ 𝟙 _) := by
  let f : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := e.left
  have hf : ∀ a, (f.app a).toFunctor.IsEquivalence := fun a => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 he a.as.unop
  let E := f.equivalenceOfIsEquivalence
  have hinv : ∀ (T : Scheme.{u}) (y : Y.X.toSchPseudofunctor.obj (.mk (op T))),
      X.str ((E.inv.app (.mk (op T))).toFunctor.obj y) = Y.str y := by
    intro T y
    rw [← StackOver.Hom.str_app e]
    exact StacksBridge.str_eq_of_hom Y ((E.counit.hom.as.app (.mk (op T))).toNatTrans.app y)
  refine ⟨StackOver.Hom.mk' E.inv hinv, ?_, ⟨E.counit⟩, ⟨E.unit.symm⟩⟩
  refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T => ?_
  exact Bicategory.Equivalence.isEquivalence_inv_app E _

/-- Two squares cartesian over the same morphism, with compatibly equivalent bases, have equivalent
tops. -/
theorem exists_equiv_of_isTwoCartesian_over {M₁ N₁ M₂ N₂ Q R : StackInGroupoids.{u}}
    {m₁ : StackInGroupoids.Hom M₁ N₁} {t₁ : StackInGroupoids.Hom M₁ Q}
    {b₁ : StackInGroupoids.Hom N₁ R} {q : StackInGroupoids.Hom Q R}
    (h₁ : IsTwoCartesian m₁ t₁ b₁ q)
    {m₂ : StackInGroupoids.Hom M₂ N₂} {t₂ : StackInGroupoids.Hom M₂ Q}
    {b₂ : StackInGroupoids.Hom N₂ R} (h₂ : IsTwoCartesian m₂ t₂ b₂ q)
    (e : StackInGroupoids.Hom N₂ N₁) (he : e.IsFiberwiseEquiv)
    (i : Pseudofunctor.StrongTrans.Modification (e.vcomp b₁) b₂) (hi : ∀ U, IsIso (i.app U)) :
    ∃ d : StackInGroupoids.Hom M₂ M₁, d.IsFiberwiseEquiv ∧
      ∃ j : Pseudofunctor.StrongTrans.Modification (d.vcomp m₁) (m₂.vcomp e),
        ∀ U, IsIso (j.app U) := by
  have he' : ∀ a, (e.app a).toFunctor.IsEquivalence :=
    fun a => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 he a.as.unop
  let P : StackInGroupoids.{u} := twoFibreProductStack m₁ e
  let m : M₁.toSchPseudofunctor ⟶ N₁.toSchPseudofunctor := m₁
  let f : N₂.toSchPseudofunctor ⟶ N₁.toSchPseudofunctor := e
  let p₁ : P.toSchPseudofunctor ⟶ M₁.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m₁ e
  let p₂ : P.toSchPseudofunctor ⟶ N₂.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} m₁ e
  have hcell : IsTwoCartesian (A := P) p₁ p₂ m₁ e :=
    stackTwoFibreProductCartesianCell_isTwoCartesian m₁ e
  have hpaste : IsTwoCartesian (A := P) (p₁.vcomp t₁) p₂ q (e.vcomp b₁) :=
    isTwoCartesian_paste_left (A := M₁) (A' := P) (isTwoCartesian_swap h₁) hcell rfl rfl
  have hpaste' : IsTwoCartesian (A := P) (p₁.vcomp t₁) p₂ q b₂ :=
    isTwoCartesian_of_iso_bottom
      (Pseudofunctor.StrongTrans.isoMk (fun a => asIso (i.app a)) (fun g => i.naturality g)) hpaste
  obtain ⟨e₀, he₀, ⟨k, hk⟩, -⟩ := exists_apex_equivalence_both_edges (isTwoCartesian_swap h₂) hpaste'
  let d₀ : M₂.toSchPseudofunctor ⟶ P.toSchPseudofunctor := e₀
  let n : M₂.toSchPseudofunctor ⟶ N₂.toSchPseudofunctor := m₂
  have k' : d₀ ≫ p₂ ≅ n :=
    Pseudofunctor.StrongTrans.isoMk (fun a => asIso (k.app a)) (fun g => k.naturality g)
  have hiso : p₁ ≫ m ≅ p₂ ≫ f := TauCeti.Stack.twoFiberProduct.iso m₁ e
  let θ : (d₀ ≫ p₁) ≫ m ≅ n ≫ f :=
    Bicategory.associator d₀ p₁ m ≪≫ Bicategory.whiskerLeftIso d₀ hiso ≪≫
      (Bicategory.associator d₀ p₂ f).symm ≪≫ Bicategory.whiskerRightIso k' f
  refine ⟨d₀ ≫ p₁, ?_, θ.hom.as, fun U => ⟨θ.inv.as.app U,
    congrArg (fun x => x.as.app U) θ.hom_inv_id, congrArg (fun x => x.as.app U) θ.inv_hom_id⟩⟩
  refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T => ?_
  have := he₀ (op T)
  have : (p₁.app (.mk (op T))).toFunctor.IsEquivalence :=
    TauCeti.Stack.twoFiberProduct.isEquivalence_fst_app m₁ e _
  change ((e₀.app (.mk (op T))).toFunctor ⋙ (p₁.app (.mk (op T))).toFunctor).IsEquivalence
  infer_instance

end HodgeAtoms.Stack
