module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app

/-!
# An equivalence of stacks over a base has an inverse over the base
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism `e : 𝒳 ⟶ 𝒴` of stacks over a scheme `B` whose component over every scheme is an
equivalence of fibre groupoids has a morphism `𝒴 ⟶ 𝒳` over `B` back, again an equivalence on every
fibre. -/
@[blueprint "def.stack_layer.users.dm_realization.equivalence_invariance.inverse"]
theorem equivalence_invariance_inverse {B : Scheme.{u}} {𝒳 𝒴 : StackOver B}
    (e : StackOver.Hom 𝒳 𝒴) (he : e.left.IsFiberwiseEquiv) :
    ∃ e' : StackOver.Hom 𝒴 𝒳, e'.left.IsFiberwiseEquiv := by
  let eF : StackInGroupoids.Hom 𝒳.X 𝒴.X := CategoryTheory.Over.Hom.left e
  have : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (eF.app a).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he T
  let eqv := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    eF
  let e' : StackOver.Hom 𝒴 𝒳 := StackOver.Hom.mk' eqv.inv fun T y => by
    rw [← e.str_app T ((eqv.inv.app (.mk (op T))).toFunctor.obj y)]
    have happ : eqv.inv.app (.mk (op T)) =
        (eF.app (.mk (op T))).toFunctor.inv.toCatHom :=
      Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app
        eF (.mk (op T))
    have hcounit : (eF.app (.mk (op T))).toFunctor.obj
        ((eqv.inv.app (.mk (op T))).toFunctor.obj y) ⟶ y := by
      rw [happ]
      exact (eF.app (.mk (op T))).toFunctor.asEquivalence.counit.app y
    exact hom_eq (yoneda.obj B) ((𝒴.toBase.app (.mk (op T))).toFunctor.map hcounit)
  have hproj : CategoryTheory.Over.Hom.left e' = eqv.inv := by
    dsimp only [e']
    rw [StackOver.Hom.toStrongTrans_mk']
  refine ⟨e', (StackInGroupoids.Hom.isFiberwiseEquiv_iff
    (CategoryTheory.Over.Hom.left e')).mpr fun T => ?_⟩
  rw [hproj, Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
  have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he T
  exact (eF.app (.mk (op T))).toFunctor.asEquivalence.symm.isEquivalence_functor

end HodgeAtoms.Stack
