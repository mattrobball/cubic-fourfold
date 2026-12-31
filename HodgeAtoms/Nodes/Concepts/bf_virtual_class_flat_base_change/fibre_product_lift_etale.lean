module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.representable_etale_cancellation

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism of stacks which is an equivalence over every scheme is representable étale. -/
theorem isRepresentableEtale_of_isFiberwiseEquiv {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (hf : f.IsFiberwiseEquiv) :
    IsRepresentableWith (HoldsViaSome @Etale) f := by
  refine IsRepresentableWith.of_fiberwiseEquiv f hf _ fun T => ?_
  refine (holdsViaSome_iff_exists _).mpr ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩
  have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by simp
  rw [hid]
  exact inferInstanceAs (Etale (𝟙 T))

/-- A representable étale morphism is representable flat. -/
theorem isRepresentableFlat_of_isRepresentableEtale {F G : SchPseudofunctor.{u}} {h : F ⟶ G}
    (etale : IsRepresentableWith (HoldsViaSome @Etale) h) :
    IsRepresentableWith (HoldsViaSome @Flat) h := by
  refine ⟨etale.1, etale.2.1, fun T t => (etale.2.2 T t).imp fun _ hR => ?_⟩
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).mp hR
  exact (holdsViaSome_iff_exists _).mpr ⟨π, inferInstance⟩

variable {X B X' B' : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X B)
  (i : StackInGroupoids.Hom B' B) (g : StackInGroupoids.Hom X' X) (p' : StackInGroupoids.Hom X' B')
  (e : (g ≫ p : X'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ p' ≫ i)

/-- In a 2-Cartesian square of stacks the map from the apex to the 2-fibre product is
representable étale. -/
theorem isRepresentableEtale_lift_of_square
    (square : TwoCartesianSquare p i) (apex : square.apex = X'.toSchPseudofunctor)
    (first : HEq square.fst g) (second : HEq square.snd p') (comm : HEq square.comm e) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p i g p' e) := by
  have key : ∀ (P : SchPseudofunctor.{u})
      (k : P ⟶ X.toSchPseudofunctor) (l : P ⟶ B'.toSchPseudofunctor) (c : k ≫ p ≅ l ≫ i)
      (sq : TwoCartesianSquare p i) (_ : sq.apex = P) (_ : HEq sq.fst k) (_ : HEq sq.snd l)
      (_ : HEq sq.comm c) (b : Scheme.{u}ᵒᵖ),
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p i k l c).app
        ⟨b⟩).toFunctor.IsEquivalence := by
    intro P k l c sq ha hf hs hc b
    subst P
    cases eq_of_heq hf
    cases eq_of_heq hs
    cases eq_of_heq hc
    have h := sq.isEquivalence b
    have hi : Pseudofunctor.StrongTrans.isoApp sq.comm ⟨b⟩ =
        Iso.mk (sq.comm.hom.as.app ⟨b⟩) (sq.comm.inv.as.app ⟨b⟩)
          (congrArg (fun m => m.as.app ⟨b⟩) sq.comm.hom_inv_id)
          (congrArg (fun m => m.as.app ⟨b⟩) sq.comm.inv_hom_id) := by
      apply Iso.ext
      exact Pseudofunctor.StrongTrans.isoApp_hom _ _
    rw [hi] at h
    exact h
  exact isRepresentableEtale_of_isFiberwiseEquiv (X := X') (Y := twoFibreProductStack p i)
    (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p i g p' e)
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun S =>
      key _ g p' e square apex first second comm (Opposite.op S))

/-- If two morphisms of stacks `g : X' ⟶ X` and `i : B' ⟶ B` are representable étale, the map from
`X'` to the 2-fibre product of `X` and `B'` over `B` is representable étale. -/
theorem isRepresentableEtale_lift_of_etale
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hi : IsRepresentableWith (HoldsViaSome @Etale) i) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p i g p' e) :=
  isRepresentableEtale_of_comp _ _ (isRepresentableEtale_twoFiberProduct_fst hi X.isGroupoid p) (by
    rw [twoFiberProductLift_fst]
    exact hg)

end HodgeAtoms.Stack
