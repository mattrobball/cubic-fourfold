module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.representable.canonical_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.representable.finite_scheme_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.representable.diagonal_base_change_transport
import HodgeAtoms.Nodes.def.stack_layer.stack_two_fibre_products.groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A coherent relative diagonal of a morphism of stacks that is representable with finite base
changes is representable by algebraic spaces. -/
@[blueprint "normalization_morphism_proper.finite_separated.representable"]
theorem coherentRelativeDiagonal_isRepresentableWith {B : Scheme.{u}} {X Y : StackOver B}
    (p : StackOver.Hom X Y)
    (hp : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left)
    (δ : X.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
    (hcompat : eA.hom ▷ p.left =
      (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left) p.left).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} p.left p.left).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left) p.left).inv ≫ eB.hom ▷ p.left) :
    IsRepresentableWith (fun _ _ _ => True) δ := by
  refine ⟨?_, ?_, ?_⟩
  · exact X.X.isGroupoid
  · intro T
    exact twoFibreProduct_isGroupoid.{u, u + 1} p.left p.left
      (fun T => X.X.isGroupoid T) (fun T => X.X.isGroupoid T) T
  · have hp' : IsRepresentableWith
        (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
          MorphismProperty.map (@IsFinite.{u}) yoneda q)
        p.left := by
      refine ⟨hp.1, hp.2.1, fun T' t' => ?_⟩
      obtain ⟨R', U, e, hfin⟩ := hp.2.2 T' t'
      exact ⟨R', U, T', yoneda.preimage (e.hom ≫ R'.toBase), hfin,
        ⟨Arrow.isoMk e (Iso.refl _) (by simp)⟩⟩
    intro T t
    obtain ⟨U, φ, hφ, g, e, -⟩ :=
      coherentRelativeDiagonal_baseChange_finiteDiagonal p hp' δ eA eB hcompat T t
    have hφ' : IsFinite φ := hφ
    have hdiag := finiteSchemeDiagonal_isRepresentableWith φ
    obtain ⟨R⟩ := spaceRep_of_diagonal_equiv δ t φ g e.hom e.inv
      ⟨e.unit.symm⟩ ⟨e.counit⟩ hdiag
    exact ⟨R, trivial⟩

end HodgeAtoms.Stack
