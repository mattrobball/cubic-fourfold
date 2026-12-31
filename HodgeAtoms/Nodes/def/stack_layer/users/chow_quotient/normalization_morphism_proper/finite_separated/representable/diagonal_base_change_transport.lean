module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.representable.space_representation_transport

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representation of the base change of a scheme diagonal transports across an
equivalence of 2-fibre products. -/
@[blueprint "normalization_morphism_proper.finite_separated.representable.diagonal_base_change_transport"]
theorem spaceRep_of_diagonal_equiv {F G : SchPseudofunctor.{u}} (f : F ⟶ G) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ G) {U S : Scheme.{u}} (φ : U ⟶ S)
    (g : T ⟶ pullback φ φ)
    (α : TauCeti.Stack.twoFiberProduct.{u + 1, u} f t ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g)))
    (β : TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)
    (hαβ : Nonempty (α ≫ β ≅ 𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)))
    (hβα : Nonempty (β ≫ α ≅ 𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
      (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g)))))
    (hdiag : IsRepresentableWith (fun _ _ _ => True)
      (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))) :
    Nonempty (SpaceRep f t) := by
  let e : Bicategory.Equivalence
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g)))
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t) :=
    Bicategory.Equivalence.mkOfAdjointifyCounit hβα.some.symm hαβ.some
  exact spaceRep_of_representableWith_equivalence
    (F := F) (G := G)
    (F' := Pseudofunctor.ofPresheaf (yoneda.obj U))
    (G' := Pseudofunctor.ofPresheaf (yoneda.obj (pullback.diagonalObj φ)))
    (f := f)
    (f' := Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
    (T := T) (T' := T) (t := t)
    (t' := Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g))
    ⟨(hdiag.2.2 T (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g))).choose⟩ e

end HodgeAtoms.Stack
