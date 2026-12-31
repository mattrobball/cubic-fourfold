module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_factorization
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `normalization_morphism_proper`: a morphism `p : X ⟶ Y` over `B` of separated
finite-type Deligne–Mumford stacks, representable with every base change a scheme finite over the
base-change scheme, is locally of finite type (condition (2) of `IsProperMorphismDMStacks`): for
every scheme `T`, `t : h_T ⟶ Y` and smooth scheme atlas `U ⟶ X ×_Y h_T`, the composite
`U ⟶ T` is locally of finite type. -/
@[blueprint "normalization_morphism_proper.finite_finite_type"]
theorem isProperMorphismDMStacks_of_representable_finite_lft {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y)
    (hp : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left) :
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
        (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left t)),
        LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
          (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))))) := by
  intro T t A
  obtain ⟨V, f, g, hf, hg, hfg⟩ := exists_lft_finite_factorization p hp T t A
  rw [← hfg]
  exact MorphismProperty.comp_mem _ f g hf (inferInstance : LocallyOfFiniteType g)

end HodgeAtoms.Stack
