module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Groupoid.Discrete
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

/-! # A functor sends the isomorphism given by an equality of discrete points to the identity -/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a pseudofunctor `Y` on schemes, a scheme `U`, a morphism `u : h_U ⟶ Y`, a scheme `B`,
two lifted discrete points `A = B'` of maps `B → U`, and a proof `p : A = B'`: the image under
`u_B` of the isomorphism given by `p` is (heterogeneously) the identity. -/
@[blueprint "def.stack_layer.users.dm_stacks.alpha_id_child1"]
theorem openRestriction_functorLaws_alpha_id_mapIso_id (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (u : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y) (B : Scheme.{u}ᵒᵖ)
    {A B' : ULift (Discrete (B.unop ⟶ U))} (p : A = B') :
    (u.app ⟨B⟩).toFunctor.mapIso (eqToIso p) ≍
      Iso.refl ((u.app ⟨B⟩).toFunctor.obj A) := by
  induction p
  apply heq_of_eq
  apply Iso.ext
  change (u.app ⟨B⟩).toFunctor.map (eqToIso (rfl : A = A)).hom = 𝟙 _
  simp only [CategoryTheory.eqToIso.hom, CategoryTheory.eqToHom_refl]
  exact (u.app ⟨B⟩).toFunctor.map_id A

end HodgeAtoms.Stack
