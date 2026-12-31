module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.representable
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.proper_projection
public import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `normalization_morphism_proper`: a morphism `p : X ⟶ Y` over `B` of separated
finite-type Deligne–Mumford stacks, representable with every base change a scheme finite over the
base-change scheme, has a relative diagonal `X ⟶ X ×_Y X` that is proper (condition (3) of
`IsProperMorphismDMStacks`). -/
@[blueprint "normalization_morphism_proper.finite_separated"]
theorem isProperMorphismDMStacks_of_representable_finite_separated {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y)
    (hp : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left) :
    (∃ (δ : X.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left)
        (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
        (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor),
        eA.hom ▷ p.left = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left) p.left).hom ≫
          δ ◁ (twoFibreProductComm.{u, u + 1} p.left p.left).hom ≫
            (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left) p.left).inv ≫ eB.hom ▷ p.left ∧
        IsProperStack δ) := by
  obtain ⟨δ, eA, eB, hcompat⟩ :=
    (twoFibreProduct_universal.{u, u + 1} p.left p.left X.X.toSchPseudofunctor).1
      (𝟙 _) (𝟙 _) (Iso.refl _)
  have hcompat' : eA.hom ▷ p.left =
      (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left) p.left).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} p.left p.left).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left) p.left).inv ≫ eB.hom ▷ p.left :=
    (Category.comp_id _).symm.trans hcompat
  refine ⟨δ, eA, eB, hcompat', ?_⟩
  have hrep : IsRepresentableWith (fun _ _ _ => True) δ :=
    coherentRelativeDiagonal_isRepresentableWith p hp δ eA eB hcompat'
  refine ⟨hrep.1, hrep.2.1, ?_⟩
  intro T t
  obtain ⟨R, -⟩ := hrep.2.2 T t
  have hp' : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q)
      p.left := by
    refine ⟨hp.1, hp.2.1, fun T' t' => ?_⟩
    obtain ⟨R', U, e, hfin⟩ := hp.2.2 T' t'
    exact ⟨R', U, T', yoneda.preimage (e.hom ≫ R'.toBase), hfin,
      ⟨Arrow.isoMk e (Iso.refl _) (by simp)⟩⟩
  have hproper : IsProperHom R.toBase :=
    coherentRelativeDiagonal_isProperHom_toBase hX.2.1 p hp' δ eA eB hcompat' T t R
  exact ⟨R, hproper⟩

end HodgeAtoms.Stack
