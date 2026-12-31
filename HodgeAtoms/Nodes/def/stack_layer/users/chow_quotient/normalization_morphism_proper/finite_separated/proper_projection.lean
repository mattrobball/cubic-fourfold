module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.proper_projection.separated_scheme_diagonal
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.proper_projection.representation_transport
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.representable.canonical_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If `p` has finite representable base changes and `X` is separated over `B`, then every
algebraic-space representation of a base change of the relative diagonal has proper projection. -/
@[blueprint "normalization_morphism_proper.finite_separated.proper_projection"]
theorem coherentRelativeDiagonal_isProperHom_toBase {B : Scheme.{u}} {X Y : StackOver B}
    (hX : dmFiniteTypeProperStacks.IsSeparatedStack X) (p : StackOver.Hom X Y)
    (hp : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q)
      p.left)
    (δ : X.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
    (hcompat : eA.hom ▷ p.left =
      (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left) p.left).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} p.left p.left).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left) p.left).inv ≫ eB.hom ▷ p.left)
    (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left))
    (R : SpaceRep δ t) : IsProperHom R.toBase := by
  have hp' : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q)
      p.left := hp
  obtain ⟨U, φ, hφ, g, e, ⟨eT⟩⟩ :=
    coherentRelativeDiagonal_baseChange_finiteDiagonal p hp' δ eA eB hcompat T t
  have : IsFinite φ := hφ
  have : IsSeparated φ := inferInstance
  -- `e : product δ t ≃ product (scheme diagonal) g`; use the transport in that direction
  exact forall_isProperHom_toBase_of_equivalence
    (f := δ)
    (f' := Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (CategoryTheory.Limits.pullback.diagonal φ)))
    (t := t) (t' := Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g))
    (e := Bicategory.Equivalence.symm e)
    (eT := Bicategory.whiskerLeftIso e.inv eT.symm ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso e.counit _ ≪≫ λ_ _)
    (fun R' => separatedSchemeDiagonal_isProperHom_toBase φ
      (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g)) R') R

end HodgeAtoms.Stack
